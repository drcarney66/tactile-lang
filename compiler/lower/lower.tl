//! Monomorphic Core -> MIR lowering pass `CoreToMirPass` (`compiler/lower/lower.tl`).
//!
//! Lowers monomorphized Core (`CoreD<Wo, X>`) into flat-memory 64-bit MIR (`MirD<Wo, X>`) and emits
//! a complete `ir::witness::SimWitness` certified by `machine::mir::sym::SimCoreMir<Wo, X>`:
//! - Erases linear permission tokens (`TyShape::Tok`) to `MirRegTyX::Erased` / `Placement::Erased`
//!   while binding each token's memory region into `RegionTable` and `RegionFacts`;
//! - Assigns every non-token value to a virtual register (`Placement::Reg`), stack frame slot
//!   (`Placement::Frame(off, sz)`), fat `(ptr, len)` slice (`Placement::Slice`), or caller-owned
//!   indirect aggregate pointer (`ArgPassMode::IndirectPtr`) per `LayoutTableX` and `AbiKind`,
//!   introducing ZERO copies or loops below Core ((6));
//! - Replaces `CoreOp::{Chk, Narrow, Index, Update}` and `Term::Trap` with wrapping/unchecked ops
//!   or direct jumps ONLY at sites covered by proved `NoTrap` theorems (`crate::notrap`), citing
//!   every elided site in `SimWitness.facts` (`crate::witness`);
//! - Populates the LIR-style `MirFunSpecX.reg_tys` side table (keeping `MirRegTyX::Ptr` strictly
//!   separate from `MirRegTyX::Word(W::W64)`) and computes per-function `MachIface`s.

use crate::notrap::{
    FunNoTrapSet, LoweredCheckOp, LoweredTrapTerm, NoTrapRegistry, lower_trap_terminator,
    lower_trapping_core_op,
};
use crate::witness::{
    CoreMirWitnessBuilder, compute_backward_live_sets, verify_live_post_fixpoint,
};
use derive::copy::derive;
use door::types::FunId;
use ir::dialect::{
    BitSet, CoreDX, CoreOp, Dialect, Pt, Radix, Sg, Tagged, TokPrim, Tree, TyIx, TyShape, Val, W,
    tree_entries_sorted,
};
use ir::fun::{Block, Callee, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::{BoundaryLoc, MachIface, MachIfaces, NatInf, ProgArena};
use ir::witness::{CallMap, HeadMap, Loc, Placement, SimWitness, SymOp};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use machine::mir::dialect::{
    MirD, MirDX, MirFunSpecX, MirOpX, MirRegTyX, MirValX, check_mir_reg_types,
};
use machine::mir::footprint::{CalleeFootprint, compute_prog_footprints};
use machine::mir::layout::{LayoutId, LayoutTableX, align_up_u64, layout_entries_sorted};
use machine::mir::locs::{RegionId, RegionKind};
use machine::mir::repr::{
    AAPCS64_MAX_DIRECT_BYTES, AbiCallPlan, AbiKind, CANONICAL_ABI_ID, INTERNAL_DEFAULT_ABI_ID,
    ObjOs, aapcs64_callee_saved_bitset, aapcs64_plan_call, internal_plan_call,
    plan_to_boundary_locs,
};
use machine::mir::sym::SimCoreMir;
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use tactics_api::attrs::simp;

// ---- Lowering Configuration & Per-Type Storage Assignment -------------------------------------------

/// Configuration options for the Core -> MIR lowering pass.
#[derive(Clone, Eq)]
pub struct CoreToMirConfig {
    /// Target operating system governing AAPCS64 platform rules (e.g. `x18` on `ObjOs::MacOs`).
    pub target_os: ObjOs,
    /// Calling convention used for internal non-exported functions (default `Internal(1)`).
    pub internal_abi: AbiKind,
    /// Whether proved `NoTrap` sites elide runtime overflow/bounds/narrow checks (default `true`).
    pub elide_proved_checks: bool,
    /// Whether to run `machine::mir::dialect::check_mir_reg_types` after lowering each function.
    pub verify_reg_types: bool,
}

impl Default for CoreToMirConfig {
    fn default() -> (cfg: CoreToMirConfig)
        ensures cfg.elide_proved_checks && cfg.verify_reg_types
    {
        CoreToMirConfig {
            target_os: ObjOs::Linux,
            internal_abi: AbiKind::Internal(INTERNAL_DEFAULT_ABI_ID),
            elide_proved_checks: true,
            verify_reg_types: true,
        }
    }
}

/// Storage class assigned to one Core `TyIx` during Core -> MIR lowering.
#[derive(Copy, Clone, Eq)]
pub struct SlotStoragePlan {
    /// Source Core type index in `FunSpec.types`.
    pub core_ty: TyIx,
    /// Target LIR register class recorded in `MirFunSpecX.reg_tys`.
    pub reg_ty: MirRegTyX,
    /// Corresponding entry in `LayoutTableX` (used for byte offsets and `Repr`).
    pub layout_id: LayoutId,
    /// Natural byte size from `LayoutTableX` (`0` for unit/erased tokens).
    pub byte_size: u64,
    /// Natural alignment from `LayoutTableX` (`>= 1`).
    pub byte_align: u64,
    /// Whether large by-value parameters of this type pass by caller-owned indirect pointer (`> 16B`).
    pub pass_by_caller_ptr: bool,
}

impl SlotStoragePlan {
    /// Whether this Core slot erases completely at runtime (`MirRegTyX::Erased` or `UnitTy`).
    pub open(pub) fn is_erased(self) -> (erased: bool)
        ensures erased <==> (self.reg_ty == MirRegTyX::Erased || self.reg_ty == MirRegTyX::UnitTy)
    {
        self.reg_ty == MirRegTyX::Erased || self.reg_ty == MirRegTyX::UnitTy
    }
}

// ---- `CoreToMirPass`: `Pass<CoreD, MirD>` -----------------------------------------------------------

/// Certified Core -> MIR lowering pass implementing `ir::pass::Pass<CoreD<Wo, X>, MirD<Wo, X>>`
/// with `type C = machine::mir::sym::SimCoreMir<Wo, X>;`.
pub struct CoreToMirPass {
    /// valid natural type layout table produced by `machine::mir::layout::build_layout_table`.
    pub layout_table: LayoutTableX,
    /// Proved `NoTrap` site registry enabling sound check elision (`crate::notrap`).
    pub notraps: NoTrapRegistry,
    /// Target ABI and check-elision configuration.
    pub config: CoreToMirConfig,
    /// Function ID currently being lowered (used to look up its `FunNoTrapSet`).
    pub current_fun: FunId,
    /// Whether `current_fun` is an exported symbol (forces canonical platform ABI `abi_id == 0`).
    pub current_exported: bool,
}

impl Drop for CoreToMirPass {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreToMirPass {
            layout_table,
            notraps,
            config: _,
            current_fun: _,
            current_exported: _,
        } = self;
        let _ = (layout_table, notraps);
    }
}

impl CoreToMirPass {
    /// Constructs a `CoreToMirPass` bound to `layout_table`, `notraps`, and `config`.
    pub fn new(
        layout_table: LayoutTableX,
        notraps: NoTrapRegistry,
        config: CoreToMirConfig,
        current_fun: FunId,
        current_exported: bool,
    ) -> (pass: CoreToMirPass)
        requires layout_entries_sorted(layout_table.view())
        requires tree_entries_sorted(notraps.per_fun.view())
        ensures pass.current_fun == current_fun && pass.current_exported == current_exported
    {
        CoreToMirPass {
            layout_table,
            notraps,
            config,
            current_fun,
            current_exported,
        }
    }
}

impl<Wo: Oracle, X: Exts> Pass<CoreD<Wo, X>, MirD<Wo, X>> for CoreToMirPass {
    type C = SimCoreMir<Wo, X>;

    /// Lowers monomorphic Core function `f` under callee interfaces `ifaces` into `FunArena<MirD>`
    /// and its `SimWitness` (`heads`, `calls`, `walk`, `facts`, `regions`, `live`).
    fn run(
        &self,
        f: &FunArena<CoreD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        if !tree_is_sorted(&f.blocks)
            || !tree_is_sorted(&f.sites)
            || !layout_is_sorted(&self.layout_table)
            || !tree_is_sorted(&self.notraps.per_fun)
        {
            return Result::Err(PassErr::refused(
                "compiler::lower::CoreToMirPass",
                "unsorted-input",
                "Core function, layout table, or NoTrap registry is not strictly sorted",
            ));
        }
        let dx_fun = convert_fun_dialect::<CoreD<Wo, X>, CoreDX>(f);
        let ty_to_layout = build_default_ty_layout_map(&dx_fun, &self.layout_table);
        let owned_notraps: FunNoTrapSet = match self.notraps.for_fun(self.current_fun) {
            Option::Some(s) => s.clone(),
            Option::None => FunNoTrapSet::empty(self.current_fun),
        };
        if !tree_is_sorted(&owned_notraps.sites) {
            return Result::Err(PassErr::refused(
                "compiler::lower::CoreToMirPass",
                "unsorted-notrap-set",
                "function NoTrap site set is not strictly sorted",
            ));
        }
        let (mir_dx_fun, witness, _fi) = lower_core_fun(
            self.current_fun,
            &dx_fun,
            &self.layout_table,
            ty_to_layout.as_slice(),
            &owned_notraps,
            ifaces,
            &self.config,
            self.current_exported,
        )?;
        let mir_fun = convert_fun_dialect::<MirDX, MirD<Wo, X>>(&mir_dx_fun);
        Result::Ok((mir_fun, witness))
    }
}

// ---- Ghost Specifications & Pure Lowering Helpers ---------------------------------------------------

/// Normative token-erasure rule: `TyShape::Tok` always lowers to
/// `MirRegTyX::Erased` with zero runtime bytes.
pub open(pub) ghost fn core_shape_to_mir_reg_ty_spec(
    shape: &TyShape,
    byte_size: u32,
) -> MirRegTyX {
    match shape {
        TyShape::Unit => MirRegTyX::UnitTy,
        TyShape::Bool => MirRegTyX::BoolTy,
        TyShape::Word(w) => MirRegTyX::Word(*w),
        TyShape::Ptr => MirRegTyX::Ptr,
        TyShape::Fn => MirRegTyX::FnPtr,
        TyShape::Slice(_) => MirRegTyX::Slice,
        TyShape::Agg(_) => MirRegTyX::AggSlot(byte_size),
        TyShape::Arr(_, _) => MirRegTyX::ArrSlot(byte_size),
        TyShape::Tok => MirRegTyX::Erased,
        TyShape::Param(_) => MirRegTyX::AggSlot(byte_size),
    }
}

/// Normative large-aggregate ABI rule:
/// aggregates strictly larger than `AAPCS64_MAX_DIRECT_BYTES` (`16` bytes) pass by pointer to a
/// caller-owned slot so Core->MIR never introduces copies below Core.
pub open(pub) ghost fn large_agg_passed_indirect_spec(byte_size: u64) -> bool {
    byte_size > AAPCS64_MAX_DIRECT_BYTES
}

/// Classifies one Core `TyShape` + natural byte size into its LIR `MirRegTyX` class, keeping
/// pointers (`MirRegTyX::Ptr`) strictly separate from 64-bit integers (`MirRegTyX::Word(W::W64)`).
pub open(pub) fn classify_core_ty_to_mir_reg_ty(shape: &TyShape, byte_size: u32) -> (ty: MirRegTyX)
    ensures ty == core_shape_to_mir_reg_ty_spec(shape, byte_size)
{
    match shape {
        TyShape::Unit => MirRegTyX::UnitTy,
        TyShape::Bool => MirRegTyX::BoolTy,
        TyShape::Word(w) => MirRegTyX::Word(*w),
        TyShape::Ptr => MirRegTyX::Ptr,
        TyShape::Fn => MirRegTyX::FnPtr,
        TyShape::Slice(_) => MirRegTyX::Slice,
        TyShape::Agg(_) => MirRegTyX::AggSlot(byte_size),
        TyShape::Arr(_, _) => MirRegTyX::ArrSlot(byte_size),
        TyShape::Tok => MirRegTyX::Erased,
        TyShape::Param(_) => MirRegTyX::AggSlot(byte_size),
    }
}

/// Lowers a non-trapping Core `CoreOp` directly to its matching `MirOpX` (`machine/mir/dialect.tl`).
pub open(pub) fn lower_total_core_op(op: CoreOp) -> (mir_op: MirOpX)
    requires !op.may_trap()
    ensures !mir_op.has_trap_if()
{
    match op {
        CoreOp::Wrap(b, w, pk) => MirOpX::Wrap(b, w, pk),
        CoreOp::Cmp(rel, sg, w) => MirOpX::Cmp(rel, sg, w),
        CoreOp::Widen(sg, wf, wt) => MirOpX::Widen(sg, wf, wt),
        CoreOp::Trunc(wf, wt, _) => MirOpX::Trunc(wf, wt),
        CoreOp::Not(w) => MirOpX::Not(w),
        CoreOp::BNot => MirOpX::BNot,
        CoreOp::Select => MirOpX::Select,
        CoreOp::Make(ty, tag) => MirOpX::Make(ty.index(), tag),
        CoreOp::Get(i) => MirOpX::Get(i),
        CoreOp::Take(i) => MirOpX::Take(i),
        CoreOp::Tag => MirOpX::Tag,
        CoreOp::SetField(i) => MirOpX::SetField(i),
        CoreOp::ArrSplat(n) => MirOpX::ArrSplat(n),
        CoreOp::IndexU(_) => MirOpX::IndexU,
        CoreOp::UpdateU(_) => MirOpX::UpdateU,
        CoreOp::Len => MirOpX::Len,
        CoreOp::Load(ty) => MirOpX::Load(ty.index()),
        CoreOp::Store(ty) => MirOpX::Store(ty.index()),
        CoreOp::PtrAdd(ty) => MirOpX::PtrAdd(ty.index()),
        CoreOp::TokOp(tp) => MirOpX::TokOp(tp),
        CoreOp::SliceOf(ty) => MirOpX::SliceOf(ty.index()),
        CoreOp::FnRef(fid) => MirOpX::FnRef(fid),
        CoreOp::Ext(k) => MirOpX::Ext(k),
        _ => MirOpX::Len,
    }
}

/// Checks in O(n) whether a `Tree<K, V>` satisfies `tree_entries_sorted`.
fn tree_is_sorted<K: Ord, V>(t: &Tree<K, V>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(t.view())
{
    let s = t.as_slice();
    for i in 1usize..s.len() {
        if !(s[i - 1usize].0 < s[i].0) {
            return false;
        }
    }
    true
}

/// Checks in O(n) whether `table` satisfies `layout_entries_sorted`.
fn layout_is_sorted(table: &LayoutTableX) -> (ok: bool)
    ensures ok <==> layout_entries_sorted(table.view())
{
    for i in 1usize..table.entries.len() {
        if !(table.entries[i - 1usize].0 < table.entries[i].0) {
            return false;
        }
    }
    true
}

/// Converts an `Opnd<A>` into `Opnd<B>` when `A` and `B` share identical `ValX`.
fn convert_opnd_dialect<A: Dialect, B: Dialect<ValX = A::ValX>>(o: &Opnd<A>) -> Opnd<B> with Alloc {
    match o {
        Opnd::Param(k) => Opnd::Param(*k),
        Opnd::Res(r) => Opnd::Res(*r),
        Opnd::Lit(v) => Opnd::Lit(v.clone()),
    }
}

/// Converts a slice of `Opnd<A>` into `Vec<Opnd<B>>`.
fn convert_opnds_dialect<A: Dialect, B: Dialect<ValX = A::ValX>>(
    os: &[Opnd<A>],
) -> Vec<Opnd<B>> with Alloc {
    let mut out: Vec<Opnd<B>> = Vec::with_capacity(os.len());
    for i in 0usize..os.len() {
        out.push(convert_opnd_dialect::<A, B>(&os[i]));
    }
    out
}

/// Converts an `Edge<A>` into `Edge<B>`.
fn convert_edge_dialect<A: Dialect, B: Dialect<ValX = A::ValX>>(e: &Edge<A>) -> Edge<B> with Alloc {
    Edge::new(e.to, convert_opnds_dialect::<A, B>(e.args.as_slice()))
}

/// Converts a `FunArena<A>` into `FunArena<B>` for dialects sharing identical exec mirrors.
pub fn convert_fun_dialect<
    A: Dialect,
    B: Dialect<ValX = A::ValX, OpX = A::OpX, TyX = A::TyX, SpecX = A::SpecX>,
>(
    fa: &FunArena<A>,
) -> (fb: FunArena<B>) from *fa with Alloc
    requires tree_entries_sorted(fa.blocks.view())
    requires tree_entries_sorted(fa.sites.view())
    ensures tree_entries_sorted(fb.blocks.view())
    ensures tree_entries_sorted(fb.sites.view())
{
    let mut blks: Tree<u32, Block<B>> = Tree::new();
    let b_entries = fa.blocks.as_slice();
    for bi in 0usize..b_entries.len()
        invariant tree_entries_sorted(blks.view())
    {
        let blk = &b_entries[bi].1;
        let mut body: Vec<(Inst<B>, Vec<B::TyX>)> = Vec::with_capacity(blk.body.len());
        for ii in 0usize..blk.body.len() {
            let new_inst: Inst<B> = match &blk.body[ii].0 {
                Inst::Op(op, args) => {
                    Inst::Op(*op, convert_opnds_dialect::<A, B>(args.as_slice()))
                }
                Inst::Call(c, args) => {
                    Inst::Call(*c, convert_opnds_dialect::<A, B>(args.as_slice()))
                }
                Inst::CallInd(t, args) => Inst::CallInd(
                    convert_opnd_dialect::<A, B>(t),
                    convert_opnds_dialect::<A, B>(args.as_slice()),
                ),
            };
            body.push((new_inst, blk.body[ii].1.clone()));
        }
        let term: Term<B> = match &blk.term {
            Term::Jump(e) => Term::Jump(convert_edge_dialect::<A, B>(e)),
            Term::Branch(c, t_e, f_e) => Term::Branch(
                convert_opnd_dialect::<A, B>(c),
                convert_edge_dialect::<A, B>(t_e),
                convert_edge_dialect::<A, B>(f_e),
            ),
            Term::Switch(s, cases, def_e) => {
                let mut new_cases: Tree<u64, Edge<B>> = Tree::new();
                let cs = cases.as_slice();
                for ci in 0usize..cs.len()
                    invariant tree_entries_sorted(new_cases.view())
                {
                    let _ = new_cases.insert(cs[ci].0, convert_edge_dialect::<A, B>(&cs[ci].1));
                }
                Term::Switch(
                    convert_opnd_dialect::<A, B>(s),
                    new_cases,
                    convert_edge_dialect::<A, B>(def_e),
                )
            }
            Term::TailCall(c, args) => {
                Term::TailCall(*c, convert_opnds_dialect::<A, B>(args.as_slice()))
            }
            Term::Return(vals) => Term::Return(convert_opnds_dialect::<A, B>(vals.as_slice())),
            Term::Trap(code) => Term::Trap(*code),
        };
        let _ = blks.insert(b_entries[bi].0, Block::new(blk.params.clone(), body, term));
    }
    FunArena {
        arity: fa.arity,
        blocks: blks,
        entry: fa.entry,
        sites: fa.sites.clone(),
        spec: fa.spec.clone(),
    }
}

/// Maps a lowered `MirOpX` to its canonical symbolic `SymOp` for `WalkEntry` construction.
fn mir_op_to_sym_op_x(op: MirOpX) -> SymOp {
    match op {
        MirOpX::Wrap(bin, w, pk) => {
            if bin.is_signed_sensitive() {
                SymOp::WordSg(bin, if pk.is_signed() { Sg::S } else { Sg::U }, w)
            } else {
                SymOp::Word(bin, w)
            }
        }
        MirOpX::Chk(bin, sg, w) => {
            if bin.is_signed_sensitive() {
                SymOp::WordSg(bin, sg, w)
            } else {
                SymOp::Word(bin, w)
            }
        }
        MirOpX::Cmp(rel, sg, w) => SymOp::Cmp(rel, sg, w),
        MirOpX::Widen(sg, wf, wt) => SymOp::Conv(sg, wf, wt),
        MirOpX::Trunc(wf, wt) => SymOp::Trunc(wf, wt),
        MirOpX::Narrow(sf, wf, st, wt) => SymOp::Narrow(sf, wf, st, wt),
        MirOpX::Not(w) => SymOp::BitNot(w),
        MirOpX::BNot => SymOp::BoolNot,
        MirOpX::Select => SymOp::Select,
        MirOpX::Make(ty, tag) => SymOp::Make(ty, tag),
        MirOpX::Get(i) => SymOp::Field(i),
        MirOpX::Take(i) => SymOp::Take(i),
        MirOpX::Tag => SymOp::Tag,
        MirOpX::SetField(i) => SymOp::SetField(i),
        MirOpX::ArrSplat(n) => SymOp::ArrSplat(n),
        MirOpX::Index | MirOpX::IndexU => SymOp::Elem,
        MirOpX::Update | MirOpX::UpdateU => SymOp::ElemUpd,
        MirOpX::Len => SymOp::Len,
        MirOpX::SubSlice => SymOp::SubSlice,
        MirOpX::Load(ty) => SymOp::Load(ty),
        MirOpX::Store(ty) => SymOp::Store(ty),
        MirOpX::PtrAdd(ty) => SymOp::PtrAdd(ty),
        MirOpX::TokOp(tp) => SymOp::TokOp(tp),
        MirOpX::SliceOf(ty) => SymOp::SliceOf(ty),
        MirOpX::FnRef(fid) => SymOp::FnRef(fid),
        MirOpX::Ext(k) => SymOp::Ext(k),
    }
}

/// Embeds an inline Core literal `Val` into its canonical 64-bit `MirValX` literal.
pub fn lower_core_val(v: &Val) -> (mv: MirValX) with Alloc
    ensures true
{
    match v {
        Val::Unit => MirValX::Unit,
        Val::Bool(b) => MirValX::Bool(*b),
        Val::Word(w, n) => MirValX::Word64(*w, *n),
        Val::Agg(tag, fields) => MirValX::Agg(*tag, fields.clone()),
        Val::Arr(elems) => MirValX::Arr(elems.clone()),
        Val::Ptr(addr) => MirValX::Ptr(*addr),
        Val::Fn(fid) => MirValX::Fn(*fid),
        Val::Tok(tok) => MirValX::TokRef(tok.clone()),
    }
}

/// Lowers one Core operand `Opnd<CoreDX>` into `Opnd<MirDX>`.
fn lower_core_opnd(o: &Opnd<CoreDX>) -> Opnd<MirDX> with Alloc {
    match o {
        Opnd::Param(k) => Opnd::Param(*k),
        Opnd::Res(r) => Opnd::Res(*r),
        Opnd::Lit(v) => Opnd::Lit(lower_core_val(v)),
    }
}

/// Lowers a slice of Core operands into `Vec<Opnd<MirDX>>`.
fn lower_core_opnds(os: &[Opnd<CoreDX>]) -> Vec<Opnd<MirDX>> with Alloc {
    let mut out: Vec<Opnd<MirDX>> = Vec::with_capacity(os.len());
    for i in 0usize..os.len() {
        out.push(lower_core_opnd(&os[i]));
    }
    out
}

/// Lowers an outgoing Core edge `Edge<CoreDX>` into `Edge<MirDX>`.
fn lower_core_edge(e: &Edge<CoreDX>) -> Edge<MirDX> with Alloc {
    Edge::new(e.to, lower_core_opnds(e.args.as_slice()))
}

/// Plans `SlotStoragePlan` entries for every `TyIx` in `core_fun.spec.types` against `layout_table`.
pub fn plan_fun_storage(
    core_fun: &FunArena<CoreDX>,
    layout_table: &LayoutTableX,
    ty_to_layout: &[LayoutId],
) -> (plans: Result<Vec<SlotStoragePlan>, PassErr>) with Alloc
    requires layout_entries_sorted(layout_table.view())
    requires ty_to_layout.len() == core_fun.spec.types.len()
    ensures match plans {
        Result::Ok(ps) => ps.len() == core_fun.spec.types.len(),
        Result::Err(_) => true,
    }
{
    let n = core_fun.spec.types.len();
    let mut plans: Vec<SlotStoragePlan> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant plans.len() == i
    {
        let shape = &core_fun.spec.types.slots[i];
        let layout_id = ty_to_layout[i];
        let (byte_size, byte_align): (u64, u64) = match shape {
            TyShape::Tok | TyShape::Unit => (0u64, 1u64),
            _ => match layout_table.get(layout_id) {
                Option::Some(tl) => (tl.size, if tl.align >= 1u64 { tl.align } else { 1u64 }),
                Option::None => match shape {
                    TyShape::Bool => (1u64, 1u64),
                    TyShape::Word(w) => (w.bytes() as u64, w.bytes() as u64),
                    TyShape::Ptr | TyShape::Fn => (8u64, 8u64),
                    TyShape::Slice(_) => (16u64, 8u64),
                    TyShape::Agg(_) | TyShape::Arr(_, _) | TyShape::Param(_) => {
                        return Result::Err(PassErr::refused(
                            "compiler::lower::lower",
                            "missing-type-layout",
                            "aggregate or array Core type has no entry in LayoutTableX",
                        ));
                    }
                    TyShape::Tok | TyShape::Unit => (0u64, 1u64),
                },
            },
        };
        if byte_size > (u32::MAX as u64) {
            return Result::Err(PassErr::refused(
                "compiler::lower::lower",
                "slot-size-overflow",
                "Core slot byte size exceeds u32::MAX",
            ));
        }
        let reg_ty = classify_core_ty_to_mir_reg_ty(shape, u32::truncate(byte_size));
        let pass_by_caller_ptr = byte_size > AAPCS64_MAX_DIRECT_BYTES;
        plans.push(SlotStoragePlan {
            core_ty: TyIx::new(u32::truncate(i)),
            reg_ty,
            layout_id,
            byte_size,
            byte_align,
            pass_by_caller_ptr,
        });
    }
    Result::Ok(plans)
}

/// Allocates a MIR virtual-register / frame-slot / slice / erased `Placement` for `plan`,
/// populating `mir_spec.reg_tys`, advancing `frame_cursor` for frame slots, and registering
/// token or frame-slot regions in `wb.region_table`.
fn alloc_placement_for_plan(
    plan: SlotStoragePlan,
    wb: &mut CoreMirWitnessBuilder,
    mir_spec: &mut MirFunSpecX,
    frame_cursor: &mut u64,
) -> Result<(Loc, Option<RegionId>), PassErr> with Alloc {
    if mir_spec.reg_tys.len() >= (u32::MAX as usize)
        || wb.loc_encoder.placements.len() != wb.loc_encoder.reg_tys.len()
        || wb.loc_encoder.placements.len() >= (u32::MAX as usize)
    {
        return Result::Err(PassErr::refused(
            "compiler::lower::lower",
            "vreg-capacity-overflow",
            "MIR virtual-register table exceeded u32::MAX entries",
        ));
    }
    let vreg = mir_spec.push_reg_ty(plan.reg_ty);
    let mut region_opt: Option<RegionId> = Option::None;
    let placement: Placement = match plan.reg_ty {
        MirRegTyX::Erased => {
            match wb.region_table.alloc_region(
                RegionKind::TokenCells,
                plan.layout_id.0,
                vreg,
                0u64,
                plan.byte_size,
                8u64,
                Option::None,
            ) {
                Result::Ok(rid) => {
                    region_opt = Option::Some(rid);
                }
                Result::Err(_) => {
                    return Result::Err(PassErr::refused(
                        "compiler::lower::lower",
                        "region-capacity-exceeded",
                        "token region table exceeded single-literal Nat bitset bound",
                    ));
                }
            }
            Placement::Erased
        }
        MirRegTyX::UnitTy => Placement::Erased,
        MirRegTyX::Slice => {
            if mir_spec.reg_tys.len() >= (u32::MAX as usize) {
                return Result::Err(PassErr::refused(
                    "compiler::lower::lower",
                    "vreg-capacity-overflow",
                    "MIR virtual-register table overflowed allocating slice length register",
                ));
            }
            let len_vreg = mir_spec.push_reg_ty(MirRegTyX::Word(W::W64));
            Placement::Slice(vreg, len_vreg)
        }
        MirRegTyX::AggSlot(sz) | MirRegTyX::ArrSlot(sz) => {
            let aligned_off = match align_up_u64(*frame_cursor, plan.byte_align) {
                Option::Some(off) => off,
                Option::None => {
                    return Result::Err(PassErr::refused(
                        "compiler::lower::lower",
                        "frame-offset-overflow",
                        "stack frame offset overflowed while placing aggregate slot",
                    ));
                }
            };
            if aligned_off > (u32::MAX as u64) {
                return Result::Err(PassErr::refused(
                    "compiler::lower::lower",
                    "frame-offset-overflow",
                    "stack frame offset exceeded u32::MAX",
                ));
            }
            *frame_cursor = aligned_off.saturating_add(plan.byte_size);
            match wb.region_table.alloc_region(
                RegionKind::FrameSlot,
                plan.layout_id.0,
                vreg,
                aligned_off,
                plan.byte_size,
                1u64,
                Option::None,
            ) {
                Result::Ok(rid) => {
                    region_opt = Option::Some(rid);
                }
                Result::Err(_) => {
                    return Result::Err(PassErr::refused(
                        "compiler::lower::lower",
                        "region-capacity-exceeded",
                        "frame region table exceeded single-literal Nat bitset bound",
                    ));
                }
            }
            Placement::Frame(u32::truncate(aligned_off), sz)
        }
        MirRegTyX::BoolTy | MirRegTyX::Word(_) | MirRegTyX::Ptr | MirRegTyX::FnPtr => {
            Placement::Reg(vreg)
        }
    };
    let loc = wb.loc_encoder.bind_node(placement, plan.reg_ty);
    Result::Ok((loc, region_opt))
}

/// Resolves a block-local Core operand into its `Loc` from `(param_locs, res_locs)`.
fn lookup_opnd_loc(
    opnd: &Opnd<CoreDX>,
    param_locs: &[Loc],
    res_locs: &[Loc],
) -> Loc {
    match opnd {
        Opnd::Param(k) => {
            let idx = *k as usize;
            if idx < param_locs.len() {
                param_locs[idx]
            } else {
                Loc::new(*k, Placement::Erased)
            }
        }
        Opnd::Res(r) => {
            let idx = *r as usize;
            if idx < res_locs.len() {
                res_locs[idx]
            } else {
                Loc::new(*r, Placement::Erased)
            }
        }
        Opnd::Lit(_) => Loc::new(0u32, Placement::Erased),
    }
}

/// Resolves the tracked `RegionId` (if any) carried by an operand inside the current block.
fn lookup_opnd_region(
    opnd: &Opnd<CoreDX>,
    param_regions: &[Option<RegionId>],
    res_regions: &[Option<RegionId>],
) -> Option<RegionId> {
    match opnd {
        Opnd::Param(k) => {
            let idx = *k as usize;
            if idx < param_regions.len() {
                param_regions[idx]
            } else {
                Option::None
            }
        }
        Opnd::Res(r) => {
            let idx = *r as usize;
            if idx < res_regions.len() {
                res_regions[idx]
            } else {
                Option::None
            }
        }
        Opnd::Lit(_) => Option::None,
    }
}

/// Finds the first operand carrying a tracked `RegionId` in `args`.
fn find_first_arg_region(
    args: &[Opnd<CoreDX>],
    param_regions: &[Option<RegionId>],
    res_regions: &[Option<RegionId>],
) -> Option<RegionId> {
    for i in 0usize..args.len() {
        match lookup_opnd_region(&args[i], param_regions, res_regions) {
            Option::Some(rid) => return Option::Some(rid),
            Option::None => {}
        }
    }
    Option::None
}

/// Infers return slot `TyIx`s from the first `Term::Return` in `core_fun`, if any.
fn infer_return_tys(core_fun: &FunArena<CoreDX>) -> Vec<TyIx> with Alloc {
    let blks = core_fun.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let blk = &blks[bi].1;
        match &blk.term {
            Term::Return(vals) => {
                let mut res_ty_flat: Vec<TyIx> = Vec::new();
                for ii in 0usize..blk.body.len() {
                    let rtys = &blk.body[ii].1;
                    for ri in 0usize..rtys.len() {
                        res_ty_flat.push(rtys[ri]);
                    }
                }
                let mut out: Vec<TyIx> = Vec::with_capacity(vals.len());
                for vi in 0usize..vals.len() {
                    let ty_ix: TyIx = match &vals[vi] {
                        Opnd::Param(k) => {
                            let idx = *k as usize;
                            if idx < blk.params.len() {
                                blk.params[idx]
                            } else {
                                TyIx::new(0u32)
                            }
                        }
                        Opnd::Res(r) => {
                            let idx = *r as usize;
                            if idx < res_ty_flat.len() {
                                res_ty_flat[idx]
                            } else {
                                TyIx::new(0u32)
                            }
                        }
                        Opnd::Lit(_) => TyIx::new(0u32),
                    };
                    out.push(ty_ix);
                }
                return out;
            }
            _ => {}
        }
    }
    Vec::new()
}

/// Builds a fallback `BoundaryLoc` vector directly from `plans` when `LayoutTableX` omits a type.
fn build_fallback_boundary_locs(tys: &[TyIx], plans: &[SlotStoragePlan]) -> Vec<BoundaryLoc>
    with Alloc
{
    let mut locs: Vec<BoundaryLoc> = Vec::with_capacity(tys.len());
    let mut next_reg: u32 = 0u32;
    for i in 0usize..tys.len() {
        let tidx = tys[i].index() as usize;
        if tidx < plans.len() {
            let p = plans[tidx];
            if p.is_erased() {
                locs.push(BoundaryLoc::Ghost);
            } else if p.pass_by_caller_ptr {
                locs.push(BoundaryLoc::IndPtr(next_reg, u32::truncate(p.byte_size)));
                next_reg = next_reg.saturating_add(1u32);
            } else {
                locs.push(BoundaryLoc::Reg(next_reg));
                next_reg = next_reg.saturating_add(1u32);
            }
        } else {
            locs.push(BoundaryLoc::Reg(next_reg));
            next_reg = next_reg.saturating_add(1u32);
        }
    }
    locs
}

/// Lowers one monomorphic `CoreDX` function `core_fun` into `(FunArena<MirDX>, SimWitness, MachIface)`,
/// citing proved `NoTrap` facts from `notraps`, verifying post-fixpoint `LiveSet`s, and optionally
/// running `check_mir_reg_types`.
pub fn lower_core_fun(
    fun_id: FunId,
    core_fun: &FunArena<CoreDX>,
    layout_table: &LayoutTableX,
    ty_to_layout: &[LayoutId],
    notraps: &FunNoTrapSet,
    ifaces: &MachIfaces,
    config: &CoreToMirConfig,
    exported: bool,
) -> (res: Result<(FunArena<MirDX>, SimWitness, MachIface), PassErr>) with PassRow
    requires tree_entries_sorted(core_fun.blocks.view())
    requires tree_entries_sorted(core_fun.sites.view())
    requires layout_entries_sorted(layout_table.view())
    requires tree_entries_sorted(notraps.sites.view())
    requires ty_to_layout.len() == core_fun.spec.types.len()
    ensures match res {
        Result::Ok((mir_fun, w, fi)) => tree_entries_sorted(mir_fun.blocks.view())
            && tree_entries_sorted(w.heads.view())
            && tree_entries_sorted(w.calls.view())
            && fi.exported == exported,
        Result::Err(_) => true,
    }
{
    let plans = plan_fun_storage(core_fun, layout_table, ty_to_layout)?;
    let live_sets = compute_backward_live_sets(core_fun);
    if !verify_live_post_fixpoint(core_fun, &live_sets) {
        return Result::Err(PassErr::refused(
            "compiler::lower::lower",
            "live-post-fixpoint-failed",
            "computed backward LiveSet failed post-fixpoint verification",
        ));
    }

    let ret_tys = infer_return_tys(core_fun);
    let ret_arity = u32::truncate(ret_tys.len());
    let mut mir_spec = MirFunSpecX::empty(core_fun.arity, ret_arity);
    mir_spec.pre_clauses = core_fun.spec.contract.pre.clone();

    let mut wb = CoreMirWitnessBuilder::new();
    let mut mir_blocks: Tree<u32, Block<MirDX>> = Tree::new();
    let mut mir_sites: Tree<u32, Pt> = Tree::new();
    let mut frame_cursor: u64 = 0u64;
    let mut fn_footprint = CalleeFootprint::pure();
    let heads_sorted = tree_is_sorted(&core_fun.spec.heads);

    let core_blks = core_fun.blocks.as_slice();
    for bi in 0usize..core_blks.len()
        invariant tree_entries_sorted(mir_blocks.view())
        invariant tree_entries_sorted(mir_sites.view())
        invariant tree_entries_sorted(wb.witness.heads.view())
        invariant tree_entries_sorted(wb.witness.calls.view())
        invariant wb.active_block.is_none()
    {
        let blk_id = core_blks[bi].0;
        let core_blk = &core_blks[bi].1;

        let mut mir_params: Vec<MirRegTyX> = Vec::with_capacity(core_blk.params.len());
        let mut param_nodes: Vec<u32> = Vec::with_capacity(core_blk.params.len());
        let mut param_locs: Vec<Loc> = Vec::with_capacity(core_blk.params.len());
        let mut param_regions: Vec<Option<RegionId>> = Vec::with_capacity(core_blk.params.len());
        let mut entry_mask = BitSet::empty();

        for pi in 0usize..core_blk.params.len() {
            let tidx = core_blk.params[pi].index() as usize;
            if tidx >= plans.len() {
                return Result::Err(PassErr::refused(
                    "compiler::lower::lower",
                    "param-ty-oob",
                    "block parameter TyIx exceeds FunSpec.types length",
                ));
            }
            let plan = plans[tidx];
            let (loc, rid_opt) =
                alloc_placement_for_plan(plan, &mut wb, &mut mir_spec, &mut frame_cursor)?;
            match rid_opt {
                Option::Some(rid) => entry_mask.set(rid.bit()),
                Option::None => {}
            }
            mir_params.push(plan.reg_ty);
            param_nodes.push(loc.src_node);
            param_locs.push(loc);
            param_regions.push(rid_opt);
        }

        let is_cut = if heads_sorted {
            core_fun.spec.is_cut_head(blk_id)
        } else {
            false
        };
        wb.begin_block(
            blk_id,
            HeadMap {
                src_blk: blk_id,
                param_nodes,
                param_locs: param_locs.clone(),
                is_cut,
                lockstep: true,
            },
            entry_mask,
        );

        let mut res_locs: Vec<Loc> = Vec::new();
        let mut res_regions: Vec<Option<RegionId>> = Vec::new();
        let mut mir_body: Vec<(Inst<MirDX>, Vec<MirRegTyX>)> = Vec::with_capacity(core_blk.body.len());

        for at in 0usize..core_blk.body.len()
            invariant tree_entries_sorted(mir_sites.view())
            invariant tree_entries_sorted(wb.witness.calls.view())
            invariant wb.active_block.is_some()
        {
            let src_pt = Pt::new(blk_id, u32::truncate(at));
            let tgt_pt = Pt::new(blk_id, u32::truncate(mir_body.len()));
            let core_inst = &core_blk.body[at].0;
            let core_rtys = &core_blk.body[at].1;

            let live_after_bs: BitSet = if bi < live_sets.len()
                && at < live_sets.slots[bi].inst_live_out.len()
            {
                live_sets.slots[bi].inst_live_out[at].clone()
            } else {
                BitSet::empty()
            };

            let mut mir_rtys: Vec<MirRegTyX> = Vec::with_capacity(core_rtys.len());
            let mut inst_ret_locs: Vec<Loc> = Vec::with_capacity(core_rtys.len());
            for ri in 0usize..core_rtys.len() {
                let tidx = core_rtys[ri].index() as usize;
                if tidx >= plans.len() {
                    let _ = wb.end_block();
                    return Result::Err(PassErr::refused(
                        "compiler::lower::lower",
                        "res-ty-oob",
                        "instruction output TyIx exceeds FunSpec.types length",
                    ));
                }
                let plan = plans[tidx];
                let alloc_res =
                    alloc_placement_for_plan(plan, &mut wb, &mut mir_spec, &mut frame_cursor);
                let (loc, rid_opt) = match alloc_res {
                    Result::Ok(pair) => pair,
                    Result::Err(e) => {
                        let _ = wb.end_block();
                        return Result::Err(e);
                    }
                };
                mir_rtys.push(plan.reg_ty);
                inst_ret_locs.push(loc);
                res_locs.push(loc);
                res_regions.push(rid_opt);
            }

            let out_loc: Loc = if inst_ret_locs.len() > 0usize {
                inst_ret_locs[0usize]
            } else {
                Loc::new(0u32, Placement::Erased)
            };

            match core_inst {
                Inst::Op(tagged, args) => {
                    let mir_args = lower_core_opnds(args.as_slice());
                    let mut arg_nodes: Vec<u32> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() {
                        arg_nodes.push(
                            lookup_opnd_loc(&args[ai], param_locs.as_slice(), res_locs.as_slice())
                                .src_node,
                        );
                    }
                    let op = tagged.op;
                    let mir_op: MirOpX = if op.may_trap() {
                        let site_opt = core_fun.site_of(src_pt);
                        match lower_trapping_core_op(
                            op,
                            src_pt,
                            tgt_pt,
                            site_opt,
                            notraps,
                            config.elide_proved_checks,
                        ) {
                            LoweredCheckOp::Elided { mir_op: mo, fact } => {
                                wb.cite_notrap(fact);
                                mo
                            }
                            LoweredCheckOp::KeptChecked { mir_op: mo } => {
                                match site_opt {
                                    Option::Some(sid) => {
                                        let _ = mir_sites.insert(sid, tgt_pt);
                                    }
                                    Option::None => {}
                                }
                                mo
                            }
                        }
                    } else {
                        let mo = lower_total_core_op(op);
                        match op {
                            CoreOp::Load(_) => {
                                match find_first_arg_region(
                                    args.as_slice(),
                                    param_regions.as_slice(),
                                    res_regions.as_slice(),
                                ) {
                                    Option::Some(rid) => {
                                        match wb.check_region_load(rid) {
                                            Result::Ok(()) => {}
                                            Result::Err(_) => {}
                                        }
                                        fn_footprint.add_read(rid, Option::None, Option::None);
                                    }
                                    Option::None => {}
                                }
                            }
                            CoreOp::Store(_) => {
                                match find_first_arg_region(
                                    args.as_slice(),
                                    param_regions.as_slice(),
                                    res_regions.as_slice(),
                                ) {
                                    Option::Some(rid) => {
                                        let _ = wb.record_region_store(rid, &live_after_bs);
                                        fn_footprint.add_write(rid, Option::None, Option::None);
                                    }
                                    Option::None => {}
                                }
                            }
                            CoreOp::TokOp(TokPrim::Freeze) => {
                                match find_first_arg_region(
                                    args.as_slice(),
                                    param_regions.as_slice(),
                                    res_regions.as_slice(),
                                ) {
                                    Option::Some(rid) => wb.region_table.freeze(rid),
                                    Option::None => {}
                                }
                            }
                            CoreOp::TokOp(TokPrim::Thaw) => {
                                match find_first_arg_region(
                                    args.as_slice(),
                                    param_regions.as_slice(),
                                    res_regions.as_slice(),
                                ) {
                                    Option::Some(rid) => {
                                        let _ = wb.region_table.thaw(rid, &live_after_bs);
                                    }
                                    Option::None => {}
                                }
                            }
                            CoreOp::SliceOf(_) => {
                                match find_first_arg_region(
                                    args.as_slice(),
                                    param_regions.as_slice(),
                                    res_regions.as_slice(),
                                ) {
                                    Option::Some(rid) => {
                                        wb.region_table.record_derived_slice(rid, out_loc.src_node);
                                    }
                                    Option::None => {}
                                }
                            }
                            _ => {}
                        }
                        mo
                    };
                    wb.push_walk(mir_op_to_sym_op_x(mir_op), arg_nodes, out_loc);
                    mir_body.push((Inst::Op(mir_op, mir_args), mir_rtys));
                }
                Inst::Call(callee, args) => {
                    match core_fun.site_of(src_pt) {
                        Option::Some(sid) => {
                            let _ = mir_sites.insert(sid, tgt_pt);
                        }
                        Option::None => {}
                    }
                    let mut arg_locs: Vec<Loc> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() {
                        arg_locs.push(lookup_opnd_loc(
                            &args[ai],
                            param_locs.as_slice(),
                            res_locs.as_slice(),
                        ));
                    }
                    let mut callee_fp = CalleeFootprint::pure();
                    match callee {
                        Callee::Direct(cid) => match ifaces.get(*cid) {
                            Option::Some(ci) => {
                                callee_fp.write_mask = ci.footprint.clone();
                            }
                            Option::None => {}
                        },
                        Callee::Extern(_) => {
                            callee_fp.calls_extern = true;
                        }
                    }
                    fn_footprint.merge_callee(&callee_fp);
                    wb.record_call(
                        CallMap {
                            tgt_pt,
                            src_blk: blk_id,
                            src_at: u32::truncate(at),
                            arg_locs,
                            ret_locs: inst_ret_locs,
                            saved_set: live_after_bs,
                        },
                        &callee_fp,
                    );
                    mir_body.push((Inst::Call(*callee, lower_core_opnds(args.as_slice())), mir_rtys));
                }
                Inst::CallInd(target, args) => {
                    match core_fun.site_of(src_pt) {
                        Option::Some(sid) => {
                            let _ = mir_sites.insert(sid, tgt_pt);
                        }
                        Option::None => {}
                    }
                    let mut arg_locs: Vec<Loc> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() {
                        arg_locs.push(lookup_opnd_loc(
                            &args[ai],
                            param_locs.as_slice(),
                            res_locs.as_slice(),
                        ));
                    }
                    let ind_fp = CalleeFootprint::pure();
                    wb.record_call(
                        CallMap {
                            tgt_pt,
                            src_blk: blk_id,
                            src_at: u32::truncate(at),
                            arg_locs,
                            ret_locs: inst_ret_locs,
                            saved_set: live_after_bs,
                        },
                        &ind_fp,
                    );
                    mir_body.push((
                        Inst::CallInd(lower_core_opnd(target), lower_core_opnds(args.as_slice())),
                        mir_rtys,
                    ));
                }
            }
        }

        let mir_term: Term<MirDX> = match &core_blk.term {
            Term::Jump(e) => Term::Jump(lower_core_edge(e)),
            Term::Branch(c, t_e, f_e) => Term::Branch(
                lower_core_opnd(c),
                lower_core_edge(t_e),
                lower_core_edge(f_e),
            ),
            Term::Switch(s, cases, def_e) => {
                let mut new_cases: Tree<u64, Edge<MirDX>> = Tree::new();
                let cs = cases.as_slice();
                for ci in 0usize..cs.len()
                    invariant tree_entries_sorted(new_cases.view())
                {
                    let _ = new_cases.insert(cs[ci].0, lower_core_edge(&cs[ci].1));
                }
                Term::Switch(lower_core_opnd(s), new_cases, lower_core_edge(def_e))
            }
            Term::TailCall(c, args) => Term::TailCall(*c, lower_core_opnds(args.as_slice())),
            Term::Return(vals) => Term::Return(lower_core_opnds(vals.as_slice())),
            Term::Trap(code) => {
                let term_src_pt = Pt::new(blk_id, u32::truncate(core_blk.body.len()));
                let term_tgt_pt = Pt::new(blk_id, u32::truncate(mir_body.len()));
                match lower_trap_terminator(
                    *code,
                    term_src_pt,
                    term_tgt_pt,
                    notraps,
                    config.elide_proved_checks,
                ) {
                    LoweredTrapTerm::ElidedUnreachable { fact } => {
                        wb.cite_notrap(fact);
                        Term::Trap(*code)
                    }
                    LoweredTrapTerm::KeptTrap { code: c } => {
                        let _ = mir_sites.insert(c.site, term_tgt_pt);
                        Term::Trap(c)
                    }
                }
            }
        };

        let _ = wb.end_block()?;
        let _ = mir_blocks.insert(blk_id, Block::new(mir_params, mir_body, mir_term));
    }

    mir_spec.stack_bytes = match align_up_u64(frame_cursor, 16u64) {
        Option::Some(aligned) => aligned,
        Option::None => frame_cursor,
    };
    mir_spec.footprint = fn_footprint.to_mach_iface_mask();

    let mir_fun = FunArena {
        arity: core_fun.arity,
        blocks: mir_blocks,
        entry: core_fun.entry,
        sites: mir_sites,
        spec: mir_spec,
    };

    if config.verify_reg_types {
        match check_mir_reg_types(&mir_fun) {
            Result::Ok(()) => {}
            Result::Err(_) => {
                return Result::Err(PassErr::refused(
                    "compiler::lower::lower",
                    "mir-reg-type-check-failed",
                    "lowered MIR function failed register-type side-table check",
                ));
            }
        }
    }

    let witness = wb.finish(live_sets)?;

    // Build `MachIface` according to exported AAPCS64 vs internal ABI policy.
    let mut entry_param_tys: Vec<TyIx> = Vec::new();
    match core_fun.entry_block() {
        Option::Some(eb) => {
            for pi in 0usize..eb.params.len() {
                entry_param_tys.push(eb.params[pi]);
            }
        }
        Option::None => {}
    }

    let mut param_layouts: Vec<LayoutId> = Vec::with_capacity(entry_param_tys.len());
    let mut param_tok_mask = BitSet::empty();
    let mut all_layouts_present = true;
    for pi in 0usize..entry_param_tys.len() {
        let tidx = entry_param_tys[pi].index() as usize;
        if tidx < plans.len() {
            let p = plans[tidx];
            if p.reg_ty == MirRegTyX::Erased {
                param_tok_mask.set(u32::truncate(pi));
            }
            if layout_table.get(p.layout_id).is_none() {
                all_layouts_present = false;
            }
            param_layouts.push(p.layout_id);
        } else {
            all_layouts_present = false;
            param_layouts.push(LayoutId(0u32));
        }
    }

    let mut ret_layouts: Vec<LayoutId> = Vec::with_capacity(ret_tys.len());
    let mut ret_tok_mask = BitSet::empty();
    for ri in 0usize..ret_tys.len() {
        let tidx = ret_tys[ri].index() as usize;
        if tidx < plans.len() {
            let p = plans[tidx];
            if p.reg_ty == MirRegTyX::Erased {
                ret_tok_mask.set(u32::truncate(ri));
            }
            if layout_table.get(p.layout_id).is_none() {
                all_layouts_present = false;
            }
            ret_layouts.push(p.layout_id);
        } else {
            all_layouts_present = false;
            ret_layouts.push(LayoutId(0u32));
        }
    }

    let abi_id: u64 = if exported {
        CANONICAL_ABI_ID
    } else {
        let id = config.internal_abi.abi_id();
        if id == CANONICAL_ABI_ID {
            INTERNAL_DEFAULT_ABI_ID
        } else {
            id
        }
    };

    let (arg_locs, ret_locs, callee_saved): (Vec<BoundaryLoc>, Vec<BoundaryLoc>, BitSet) =
        if all_layouts_present {
            let plan_res: Option<AbiCallPlan> = if exported {
                let ret_lid = if ret_layouts.len() > 0usize {
                    ret_layouts[0usize]
                } else {
                    LayoutId(0u32)
                };
                if layout_table.get(ret_lid).is_some() {
                    match aapcs64_plan_call(
                        config.target_os.clone(),
                        layout_table,
                        param_layouts.as_slice(),
                        ret_lid,
                    ) {
                        Result::Ok(p) => Option::Some(p),
                        Result::Err(_) => Option::None,
                    }
                } else {
                    Option::None
                }
            } else {
                match internal_plan_call(
                    abi_id,
                    layout_table,
                    param_layouts.as_slice(),
                    ret_layouts.as_slice(),
                    &param_tok_mask,
                    &ret_tok_mask,
                ) {
                    Result::Ok(p) => Option::Some(p),
                    Result::Err(_) => Option::None,
                }
            };
            match plan_res {
                Option::Some(plan) => {
                    let (al, rl) = plan_to_boundary_locs(&plan);
                    (al, rl, plan.callee_saved)
                }
                Option::None => (
                    build_fallback_boundary_locs(entry_param_tys.as_slice(), plans.as_slice()),
                    build_fallback_boundary_locs(ret_tys.as_slice(), plans.as_slice()),
                    aapcs64_callee_saved_bitset(&config.target_os),
                ),
            }
        } else {
            (
                build_fallback_boundary_locs(entry_param_tys.as_slice(), plans.as_slice()),
                build_fallback_boundary_locs(ret_tys.as_slice(), plans.as_slice()),
                aapcs64_callee_saved_bitset(&config.target_os),
            )
        };

    let fi = MachIface {
        arity: core_fun.arity,
        ret_arity,
        pre_clauses: core_fun.spec.contract.pre.clone(),
        arg_locs,
        ret_locs,
        callee_saved,
        footprint: mir_fun.spec.footprint.clone(),
        stack_bound: NatInf::Fin(mir_fun.spec.stack_bytes),
        contract_hash: fun_id.raw(),
        exported,
        abi_id,
    };

    Result::Ok((mir_fun, witness, fi))
}

/// Builds a default `TyIx -> LayoutId` mapping for `core_fun` against `layout_table`.
fn build_default_ty_layout_map(
    core_fun: &FunArena<CoreDX>,
    layout_table: &LayoutTableX,
) -> (map: Vec<LayoutId>) with Alloc
    ensures map.len() == core_fun.spec.types.len()
{
    let n = core_fun.spec.types.len();
    let tlen = layout_table.len();
    let mut map: Vec<LayoutId> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant map.len() == i
    {
        if i < tlen {
            map.push(LayoutId(layout_table.entries[i].0));
        } else {
            map.push(LayoutId(u32::truncate(i)));
        }
    }
    map
}

/// Checks whether `fid` appears in `exported_funs`.
fn is_fun_exported(exported_funs: &[FunId], fid: FunId) -> bool {
    for i in 0usize..exported_funs.len() {
        if exported_funs[i] == fid {
            return true;
        }
    }
    false
}

/// Lowers an entire monomorphized `ProgArena<CoreDX>` into `(ProgArena<MirDX>, Vec<(FunId, SimWitness)>, MachIfaces)`
/// and populates fixed-point `CalleeFootprint` masks across all functions.
pub fn lower_core_prog(
    prog: &ProgArena<CoreDX>,
    layout_table: &LayoutTableX,
    notraps: &NoTrapRegistry,
    exported_funs: &[FunId],
    config: &CoreToMirConfig,
) -> (res: Result<(ProgArena<MirDX>, Vec<(FunId, SimWitness)>, MachIfaces), PassErr>) with PassRow
    requires tree_entries_sorted(prog.funs.view())
    requires tree_entries_sorted(prog.externs.view())
    requires layout_entries_sorted(layout_table.view())
    requires tree_entries_sorted(notraps.per_fun.view())
    ensures match res {
        Result::Ok((mir_prog, ws, _ifaces)) => tree_entries_sorted(mir_prog.funs.view())
            && ws.len() == mir_prog.fun_count(),
        Result::Err(_) => true,
    }
{
    let mut mir_funs: Tree<FunId, FunArena<MirDX>> = Tree::new();
    let mut ws: Vec<(FunId, SimWitness)> = Vec::with_capacity(prog.fun_count());
    let mut ifaces = MachIfaces::new();

    let src_funs = prog.funs.as_slice();
    for fi_idx in 0usize..src_funs.len()
        invariant tree_entries_sorted(mir_funs.view())
        invariant ws.len() == mir_funs.len()
    {
        let fid = src_funs[fi_idx].0;
        let core_fun = &src_funs[fi_idx].1;
        if !tree_is_sorted(&core_fun.blocks) || !tree_is_sorted(&core_fun.sites) {
            return Result::Err(PassErr::refused(
                "compiler::lower::lower",
                "unsorted-core-fun",
                "source Core function blocks or sites tree is not strictly sorted",
            ));
        }
        let ty_to_layout = build_default_ty_layout_map(core_fun, layout_table);
        let fun_notraps: FunNoTrapSet = match notraps.for_fun(fid) {
            Option::Some(s) => s.clone(),
            Option::None => FunNoTrapSet::empty(fid),
        };
        if !tree_is_sorted(&fun_notraps.sites) {
            return Result::Err(PassErr::refused(
                "compiler::lower::lower",
                "unsorted-notrap-set",
                "function NoTrap set is not strictly sorted",
            ));
        }
        let exported = is_fun_exported(exported_funs, fid);
        let (mir_fun, witness, iface) = lower_core_fun(
            fid,
            core_fun,
            layout_table,
            ty_to_layout.as_slice(),
            &fun_notraps,
            &ifaces,
            config,
            exported,
        )?;
        let _ = mir_funs.insert(fid, mir_fun);
        let _ = ifaces.insert(fid, iface);
        ws.push((fid, witness));
    }

    let mut mir_prog = ProgArena {
        funs: mir_funs,
        externs: prog.externs.clone(),
    };

    // Populate whole-program fixed-point `CalleeFootprint` write masks across functions and ifaces.
    let fps = compute_prog_footprints(&mir_prog, &ifaces);
    let fp_entries = fps.as_slice();
    for i in 0usize..fp_entries.len()
        invariant tree_entries_sorted(mir_prog.funs.view())
        invariant ws.len() == mir_prog.fun_count()
    {
        let fid = fp_entries[i].0;
        let mask = fp_entries[i].1.to_mach_iface_mask();
        match mir_prog.funs.remove(&fid) {
            Option::Some(mut f) => {
                let spec: &mut MirFunSpecX = &mut f.spec;
                spec.footprint = mask.clone();
                let _ = mir_prog.funs.insert(fid, f);
            }
            Option::None => {}
        }
        match ifaces.get(fid) {
            Option::Some(existing) => {
                let mut updated = existing.clone();
                updated.footprint = mask;
                let _ = ifaces.insert(fid, updated);
            }
            Option::None => {}
        }
    }

    Result::Ok((mir_prog, ws, ifaces))
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Linear permission tokens (`TyShape::Tok`) always erase to `MirRegTyX::Erased` in MIR.
#[simp]
pub law tok_shape_erases_to_erased_reg_ty(sz: u32)
    ensures classify_core_ty_to_mir_reg_ty(&TyShape::Tok, sz) == MirRegTyX::Erased
        && classify_core_ty_to_mir_reg_ty(&TyShape::Tok, sz).storage_bytes() == 0u32
    by crush([classify_core_ty_to_mir_reg_ty, MirRegTyX::storage_bytes]);

/// Core pointers (`TyShape::Ptr`) lower to `MirRegTyX::Ptr`, strictly distinct from 64-bit integer
/// words (`MirRegTyX::Word(W::W64)`).
#[simp]
pub law core_ptr_never_conflated_with_u64()
    ensures classify_core_ty_to_mir_reg_ty(&TyShape::Ptr, 8u32) == MirRegTyX::Ptr
        && classify_core_ty_to_mir_reg_ty(&TyShape::Word(W::W64), 8u32) == MirRegTyX::Word(W::W64)
        && classify_core_ty_to_mir_reg_ty(&TyShape::Ptr, 8u32).is_pointer()
        && !classify_core_ty_to_mir_reg_ty(&TyShape::Word(W::W64), 8u32).is_pointer()
    by crush([classify_core_ty_to_mir_reg_ty, MirRegTyX::is_pointer]);
