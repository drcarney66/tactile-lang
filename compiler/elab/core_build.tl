//! Closed-block generic Core₀ builder (`compiler/elab/core_build.tl`).
//!
//! Constructs well-formed generic Core₀ functions (`FunArena<CoreDX>`), whole programs
//! (`ProgArena<CoreDX>`), per-function `FunSpec` metadata (contracts, loop-head `HeadSpec`s,
//! topological `Radix<TyShape>` type table, packed `BitSet` linearity mask, and `#[ext_op]`
//! extension registry), and display-only `CoreNames` side tables.
//!
//! Structural guarantees enforced during construction (matching `pcb::blk::wf`):
//! - **Closed blocks:** every block carries explicit `params: Vec<TyIx>` and references only its
//!   own parameters (`Opnd::Param`) or earlier outputs (`Opnd::Res`), never dominating SSA defs.
//! - **Components-first topological type table:** every `TyShape::Agg`, `Arr`, or `Slice` entry in
//!   `FunSpec.types` references strictly smaller `TyIx` indices, with `FunSpec.linear` recording
//!   exact `contains_token` bit positions.
//! - **Complete `@site` coverage:** every trapping op (`op.may_trap()`), `Call`, `CallInd`, and
//!   explicit `Term::Trap` receives a sequential numbered entry in `FunArena.sites` (`Tree<u32, Pt>`).
//! - **Consumed-slot & linear tracking:** `SetField`, `Update`, and `UpdateU` mark their first
//!   operand slot dead in the active block, and linear slots are tracked for exact single use.

use crate::resolve_ops::{
    ExtOpBinding, ResolvedCoreOp, copy_tcb_surf_tag, hir_type_to_operand_ty, int_kind_to_core,
    resolve_ext_op_binding, resolve_hir_as_cast, resolve_hir_binop, resolve_hir_narrow,
    resolve_hir_unop, tag_structural_op,
};
use compiler::front::hir::{
    BuiltinAttrKind, ClauseKind, EffectAtom, HirArena, HirAttrKind, HirBinOp, HirByArg, HirByStep,
    HirClause, HirClauseId, HirEffectRow, HirExprId, HirExprKind, HirFieldId, HirGenericId,
    HirGenericKind, HirItemId, HirItemKind, HirLocalId, HirLoopId, HirMode, HirPatId, HirPatKind,
    HirQuantBinder, HirStmtId, HirStmtKind, HirTyId, HirType, HirUnOp, IntKind, Linearity,
};
use compiler::front::modes::{ErasureKind, classify_erasure};
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use ir::dialect::{
    Bin, BitSet, ClauseName, CoreDX, CoreOp, ExtRef, ExternId, FunId, OpKey, PrimKey, Pt, Radix,
    Sg, SpecSpan, SurfTag, Tagged, TrapCode, TrapKind, Tree, TyIx, TyShape, Val, W,
    tree_entries_sorted,
};
use ir::fun::{
    Block, Callee, Clause, Contract, CoreExpr, CoreOpnd, Edge, FunArena, FunSpec, HeadSpec, Inst,
    Opnd, Row, SpecOp, Term,
};
use ir::pass::Diag;
use ir::prog::{ExternSig, ProgArena};
use ir::text::{BlockNames, CoreNames};
use lang::bool::bool;
use lang::char::char;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::hash::{FxHasher, Hash, Hasher};
use std::mem::replace;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher};
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Block & Local Binding Identifiers --------------------------------------------------------------

/// Handle to a closed Core₀ basic block under construction inside `CoreFunBuilder`.
pub struct BlockId(pub u32);

impl BlockId {
    /// Raw 32-bit block identifier stored in `FunArena.blocks`.
    pub open(pub) fn raw(self) -> (id: u32)
        ensures id == self.0
    {
        self.0
    }
}

impl Copy for BlockId {
    open(pub) fn copy(&self) -> (r: BlockId) ensures r == *self { BlockId(self.0) }
}
impl Clone for BlockId {
    open(pub) fn clone(&self) -> (c: BlockId) ensures c == *self { self.copy() }
}
impl Eq for BlockId {
    open(pub) fn eq(&self, other: &BlockId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([BlockId::eq]);
}
impl Ord for BlockId {
    open(pub) fn cmp(&self, other: &BlockId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([BlockId::cmp]);
    law cmp_antisym(a, b) by crush([BlockId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([BlockId::cmp]);
}
impl Hash for BlockId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Core₀ operand alias specialized to the `CoreDX` dialect.
pub type CoreOpndX = ir::fun::Opnd<CoreDX>;

/// Current block-local binding of an HIR local variable inside a closed Core₀ block.
pub struct LocalSlot {
    /// Source HIR local variable handle.
    pub hir_local: HirLocalId,
    /// Block-local operand (`Opnd::Param(k)` or `Opnd::Res(k)`) holding its current value.
    pub opnd: CoreOpndX,
    /// Core₀ slot type index in `FunSpec.types`.
    pub ty: TyIx,
    /// True when the local carries a linear permission token (`FunSpec.linear.test(ty.index())`).
    pub is_linear: bool,
    /// True when the local is a second-class `&mut T` parameter copied out on non-trap exits.
    pub is_mut_param: bool,
    /// True if the slot has already been moved or consumed by `SetField`/`Update`/`UpdateU`.
    pub consumed: bool,
}

impl Drop for LocalSlot {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LocalSlot {
            hir_local: _,
            opnd,
            ty: _,
            is_linear: _,
            is_mut_param: _,
            consumed: _,
        } = self;
        let _ = opnd;
    }
}

/// Snapshot of live HIR locals at a block boundary, used to construct explicit closed-block
/// parameter lists and outgoing `Edge<CoreDX>` argument vectors.
pub struct BlockEnv {
    /// Active bindings in deterministic declaration order.
    pub slots: Vec<LocalSlot>,
    /// Erased ghost parameter / `let ghost` bindings kept solely for `lower_spec_expr`.
    pub ghost_exprs: Vec<(HirLocalId, CoreExpr)>,
}

impl Drop for BlockEnv {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BlockEnv { slots, ghost_exprs } = self;
        let _ = (slots, ghost_exprs);
    }
}

impl BlockEnv {
    /// Constructs an empty block-local variable environment.
    pub fn empty() -> (env: BlockEnv)
        ensures env.slots.len() == 0usize
    {
        BlockEnv { slots: Vec::new(), ghost_exprs: Vec::new() }
    }

    /// Removes `hir_local` from `slots` (used for synthetic temporaries across sub-expression CFG splits).
    pub fn unbind(&mut self, hir_local: HirLocalId) with Alloc {
        let mut kept: Vec<LocalSlot> = Vec::with_capacity(self.slots.len());
        let old = replace(&mut self.slots, Vec::new());
        for s in old.into_iter() {
            if s.hir_local != hir_local {
                kept.push(s);
            }
        }
        self.slots = kept;
    }

    /// Looks up the current `LocalSlot` for `hir_local`, if live in this block.
    pub fn lookup(&self, hir_local: HirLocalId) -> (slot: Option<&LocalSlot>)
        ensures match slot {
            Option::Some(s) => s.hir_local == hir_local,
            Option::None => true,
        }
    {
        for i in 0usize..self.slots.len() {
            if self.slots[i].hir_local == hir_local {
                return Option::Some(&self.slots[i]);
            }
        }
        Option::None
    }

    /// Binds or updates `hir_local` to `(opnd, ty, is_linear, is_mut_param)`.
    pub fn bind(
        &mut self,
        hir_local: HirLocalId,
        opnd: CoreOpndX,
        ty: TyIx,
        is_linear: bool,
        is_mut_param: bool,
    ) with Alloc
        ensures self.slots.len() >= old(self).slots.len()
    {
        let mut found: Option<usize> = Option::None;
        for i in 0usize..self.slots.len() {
            if self.slots[i].hir_local == hir_local {
                found = Option::Some(i);
                break;
            }
        }
        match found {
            Option::Some(idx) => {
                self.slots.update(idx, |slot| {
                    slot.opnd = opnd;
                    slot.ty = ty;
                    slot.is_linear = is_linear;
                    slot.is_mut_param = is_mut_param;
                    slot.consumed = false;
                });
            }
            Option::None => {
                self.slots.push(LocalSlot {
                    hir_local,
                    opnd,
                    ty,
                    is_linear,
                    is_mut_param,
                    consumed: false,
                });
            }
        }
    }

    /// Marks `hir_local` as consumed (moved or updated via `SetField`/`Update`/`UpdateU`).
    pub fn mark_consumed(&mut self, hir_local: HirLocalId)
        ensures self.slots.len() == old(self).slots.len()
    {
        let mut found: Option<usize> = Option::None;
        for i in 0usize..self.slots.len() {
            if self.slots[i].hir_local == hir_local {
                found = Option::Some(i);
                break;
            }
        }
        match found {
            Option::Some(idx) => {
                self.slots.update(idx, |slot| {
                    slot.consumed = true;
                });
            }
            Option::None => {}
        }
    }

    /// Collects the ordered list of still-unconsumed `LocalSlot` types for threading into a
    /// successor block's `params: Vec<TyIx>`.
    pub fn live_param_types(&self) -> (tys: Vec<TyIx>) with Alloc
        ensures tys.len() <= self.slots.len()
    {
        let mut tys: Vec<TyIx> = Vec::with_capacity(self.slots.len());
        for i in 0usize..self.slots.len()
            invariant tys.len() <= i
        {
            if !self.slots[i].consumed {
                tys.push(self.slots[i].ty);
            }
        }
        tys
    }

    /// Collects the matching outgoing `Edge<CoreDX>` argument operands aligned with `live_param_types`.
    pub fn live_edge_args(&self) -> (args: Vec<CoreOpndX>) with Alloc
        ensures args.len() <= self.slots.len()
    {
        let mut args: Vec<CoreOpndX> = Vec::with_capacity(self.slots.len());
        for i in 0usize..self.slots.len()
            invariant args.len() <= i
        {
            if !self.slots[i].consumed {
                args.push(self.slots[i].opnd.clone());
            }
        }
        args
    }

    /// Deep-clones this `BlockEnv` for branching control-flow edges.
    pub fn clone_env(&self) -> BlockEnv with Alloc {
        let mut slots: Vec<LocalSlot> = Vec::with_capacity(self.slots.len());
        for i in 0usize..self.slots.len() {
            let s = &self.slots[i];
            slots.push(LocalSlot {
                hir_local: s.hir_local,
                opnd: s.opnd.clone(),
                ty: s.ty,
                is_linear: s.is_linear,
                is_mut_param: s.is_mut_param,
                consumed: s.consumed,
            });
        }
        let mut gexprs: Vec<(HirLocalId, CoreExpr)> = Vec::with_capacity(self.ghost_exprs.len());
        for gi in 0usize..self.ghost_exprs.len() {
            gexprs.push((self.ghost_exprs[gi].0, self.ghost_exprs[gi].1.clone()));
        }
        BlockEnv { slots, ghost_exprs: gexprs }
    }

    /// Collects the ordered `HirLocalId`s of unconsumed slots matching `live_param_types`.
    pub fn live_local_ids(&self) -> Vec<HirLocalId> with Alloc {
        let mut ids: Vec<HirLocalId> = Vec::with_capacity(self.slots.len());
        for i in 0usize..self.slots.len() {
            if !self.slots[i].consumed {
                ids.push(self.slots[i].hir_local);
            }
        }
        ids
    }

    /// Rebinds every unconsumed slot in `self` to closed-block parameters `Opnd::Param(base + k)`.
    pub fn rebind_live_to_params(&mut self, base: u32) with Alloc {
        let mut next: u32 = base;
        let mut rebuilt: Vec<LocalSlot> = Vec::with_capacity(self.slots.len());
        for i in 0usize..self.slots.len() {
            let hl = self.slots[i].hir_local;
            let ty = self.slots[i].ty;
            let is_lin = self.slots[i].is_linear;
            let is_mp = self.slots[i].is_mut_param;
            let cons = self.slots[i].consumed;
            if !cons {
                let p = next;
                next = next.wrapping_add(1u32);
                rebuilt.push(LocalSlot {
                    hir_local: hl,
                    opnd: Opnd::Param(p),
                    ty,
                    is_linear: is_lin,
                    is_mut_param: is_mp,
                    consumed: false,
                });
            } else {
                let old_opnd = self.slots[i].opnd.clone();
                rebuilt.push(LocalSlot {
                    hir_local: hl,
                    opnd: old_opnd,
                    ty,
                    is_linear: is_lin,
                    is_mut_param: is_mp,
                    consumed: true,
                });
            }
        }
        self.slots = rebuilt;
    }

    /// Collects outgoing edge arguments aligned to `targets` (preserving closed-block arity
    /// even when inner `let` bindings were pushed inside a branch or loop body).
    pub fn live_edge_args_for(&self, targets: &[HirLocalId]) -> Vec<CoreOpndX> with Alloc {
        let mut args: Vec<CoreOpndX> = Vec::with_capacity(targets.len());
        for ti in 0usize..targets.len() {
            match self.lookup(targets[ti]) {
                Option::Some(s) => args.push(s.opnd.clone()),
                Option::None => args.push(Opnd::Lit(Val::Unit)),
            }
        }
        args
    }
}

fn prepend_ty_ix(first: TyIx, rest: &[TyIx]) -> Vec<TyIx> with Alloc {
    let mut out: Vec<TyIx> = Vec::with_capacity(1usize + rest.len());
    out.push(first);
    for i in 0usize..rest.len() {
        out.push(rest[i]);
    }
    out
}

fn prepend_core_opnd(first: CoreOpndX, rest: Vec<CoreOpndX>) -> Vec<CoreOpndX> with Alloc {
    let mut out: Vec<CoreOpndX> = Vec::with_capacity(1usize + rest.len());
    out.push(first);
    for i in 0usize..rest.len() {
        out.push(rest[i].clone());
    }
    out
}

// ---- Topological `TyShape` Table & Linearity Specifications -----------------------------------------

/// Ghost predicate: `shape` references only strictly smaller `TyIx` entries (`< idx`), ensuring
/// acyclic components-first topological ordering in `FunSpec.types` (`pcb::blk::wf::wf_types`).
pub open(pub) ghost fn ty_shape_topological_spec(idx: Nat, shape: TyShape) -> Prop {
    match shape {
        TyShape::Unit
        | TyShape::Bool
        | TyShape::Word(_)
        | TyShape::Ptr
        | TyShape::Fn
        | TyShape::Tok
        | TyShape::Param(_) => true,
        TyShape::Arr(elem, _) | TyShape::Slice(elem) => (elem.index() as Nat) < idx,
        TyShape::Agg(fields) => forall i: Nat {
            i < fields.view().len() ==> (fields.view().index_at(i).index() as Nat) < idx
        },
    }
}

/// Ghost predicate: an entire `Radix<TyShape>` table is components-first topologically ordered.
pub open(pub) ghost fn ty_table_topological_spec(types: Seq<TyShape>) -> Prop {
    forall i: Nat {
        i < types.len() ==> ty_shape_topological_spec(i, types.index_at(i))
    }
}

/// Ghost helper: whether any `TyIx` element in `fields` satisfies `lin_of` (constructive `bool`
/// recursion, avoiding `Classical.choice`).
pub open(pub) ghost fn ty_fields_contain_linear_spec(
    fields: Seq<TyIx>,
    lin_of: ghost fn(TyIx) -> bool,
) -> bool
    decreases fields.len()
{
    if fields.len() == 0 {
        false
    } else {
        lin_of(fields.index_at(0))
            || ty_fields_contain_linear_spec(fields.subrange(1, fields.len()), lin_of)
    }
}

/// Ghost predicate: whether `shape` directly or transitively contains a linear permission token
/// given linearity flags `lin_of` for strictly smaller indices.
pub open(pub) ghost fn ty_shape_is_linear_spec(
    shape: TyShape,
    lin_of: ghost fn(TyIx) -> bool,
) -> bool {
    match shape {
        TyShape::Tok => true,
        TyShape::Unit
        | TyShape::Bool
        | TyShape::Word(_)
        | TyShape::Ptr
        | TyShape::Fn
        | TyShape::Param(_) => false,
        TyShape::Arr(elem, _) => lin_of(elem),
        TyShape::Slice(_) => false,
        TyShape::Agg(fields) => ty_fields_contain_linear_spec(fields.view(), lin_of),
    }
}

/// Deduplicating, components-first topological builder for `FunSpec.types` and `FunSpec.linear`.
pub struct CoreTypeBuilder {
    /// Dense components-first `TyShape` slots.
    pub types: Radix<TyShape>,
    /// Packed linearity bitset (`linear.test(i) <==> contains_token(types, i)`).
    pub linear: BitSet,
    /// Generic type parameter mapping (`HirGenericId -> Param(u32)` index).
    pub generic_params: Vec<(HirGenericId, u32)>,
    /// Optional human-readable type display names stored in `CoreNames.ty_names`.
    pub display_names: Tree<TyIx, String>,
}

impl Drop for CoreTypeBuilder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreTypeBuilder { types, linear, generic_params, display_names } = self;
        let _ = (types, linear, generic_params, display_names);
    }
}

impl CoreTypeBuilder {
    /// Creates an empty `CoreTypeBuilder` with zero registered shapes.
    pub fn new() -> (b: CoreTypeBuilder)
        ensures b.types.len() == 0usize && b.linear.view() == 0
    {
        CoreTypeBuilder {
            types: Radix::new(),
            linear: BitSet::empty(),
            generic_params: Vec::new(),
            display_names: Tree::new(),
        }
    }

    /// Interns `shape` into `self.types`, maintaining components-first topological order and
    /// updating `self.linear`.
    pub fn intern_shape(
        &mut self,
        shape: TyShape,
        param_is_linear: bool,
        display_name: Option<String>,
    ) -> (ix: TyIx) with Alloc
        requires ty_table_topological_spec(self.types.view())
        ensures ty_table_topological_spec(self.types.view())
        ensures (ix.index() as usize) < self.types.len()
    {
        let cur_len = self.types.len();
        let safe_shape: TyShape = if ty_shape_topological_exec(cur_len, &shape) {
            shape
        } else {
            TyShape::Unit
        };
        let is_lin: bool = match &safe_shape {
            TyShape::Tok => true,
            TyShape::Unit
            | TyShape::Bool
            | TyShape::Word(_)
            | TyShape::Ptr
            | TyShape::Fn
            | TyShape::Slice(_) => false,
            TyShape::Param(_) => param_is_linear,
            TyShape::Arr(elem, _) => self.linear.test(elem.index()),
            TyShape::Agg(fields) => {
                let mut any_lin = false;
                for i in 0usize..fields.len() {
                    if self.linear.test(fields.slots[i].index()) {
                        any_lin = true;
                        break;
                    }
                }
                any_lin
            }
        };
        for i in 0usize..self.types.len() {
            let idx_u32 = u32::truncate(i);
            if self.types.slots[i] == safe_shape && self.linear.test(idx_u32) == is_lin {
                let ix = TyIx::new(idx_u32);
                match display_name {
                    Option::Some(name) => {
                        ensure_tree_sorted(&mut self.display_names);
                        if !self.display_names.contains_key(&ix) {
                            let _ = self.display_names.insert(ix, name);
                        }
                    }
                    Option::None => {}
                }
                return ix;
            }
        }
        let raw_idx = self.types.push(safe_shape);
        let ix = TyIx::new(u32::truncate(raw_idx));
        if is_lin {
            self.linear.set(ix.index());
        }
        match display_name {
            Option::Some(name) => {
                ensure_tree_sorted(&mut self.display_names);
                let _ = self.display_names.insert(ix, name);
            }
            Option::None => {}
        }
        ix
    }

    /// Lowers a resolved HIR type `hir_ty` into its Core₀ `TyIx` (`Option::None` for erased
    /// non-linear ghost types, `ErasureKind::EraseGhost`).
    pub fn lower_hir_ty(
        &mut self,
        hir: &HirArena,
        hir_ty: HirTyId,
        mode: HirMode,
        linearity: Linearity,
    ) -> (ix: Option<TyIx>) with Diag + Alloc
        requires (hir_ty.index() as usize) < hir.types.len()
        requires ty_table_topological_spec(self.types.view())
        ensures ty_table_topological_spec(self.types.view())
        ensures classify_erasure(mode, linearity) == ErasureKind::EraseGhost ==> ix.is_none()
    {
        self.lower_hir_ty_bounded(hir, hir_ty, mode, linearity, 64u32)
    }

    /// Depth-bounded components-first HIR type lowering preserving `ty_table_topological_spec`.
    fn lower_hir_ty_bounded(
        &mut self,
        hir: &HirArena,
        hir_ty: HirTyId,
        mode: HirMode,
        linearity: Linearity,
        fuel: u32,
    ) -> (ix: Option<TyIx>) with Diag + Alloc
        requires (hir_ty.index() as usize) < hir.types.len()
        requires ty_table_topological_spec(self.types.view())
        ensures ty_table_topological_spec(self.types.view())
        ensures classify_erasure(mode, linearity) == ErasureKind::EraseGhost ==> ix.is_none()
        decreases fuel
    {
        if classify_erasure(mode, linearity) == ErasureKind::EraseGhost {
            return Option::None;
        }
        if fuel == 0u32 {
            let fallback = if linearity == Linearity::Linear {
                TyShape::Tok
            } else {
                TyShape::Unit
            };
            return Option::Some(self.intern_shape(fallback, linearity == Linearity::Linear, Option::None));
        }
        let ty = hir.ty(hir_ty);
        match ty {
            HirType::Unit | HirType::Never => {
                Option::Some(self.intern_shape(TyShape::Unit, false, Option::None))
            }
            HirType::Bool => {
                Option::Some(self.intern_shape(TyShape::Bool, false, Option::None))
            }
            HirType::Char => {
                Option::Some(self.intern_shape(TyShape::Word(W::W32), false, Option::Some(String::from_str("char"))))
            }
            HirType::Int(k) => match int_kind_to_core(*k) {
                Option::Some((_, w)) => Option::Some(self.intern_shape(TyShape::Word(w), false, Option::None)),
                Option::None => Option::None,
            },
            HirType::Str => {
                let byte_ix = self.intern_shape(TyShape::Word(W::W8), false, Option::None);
                Option::Some(self.intern_shape(TyShape::Slice(byte_ix), false, Option::Some(String::from_str("str"))))
            }
            HirType::Slice(elem) => {
                let elem_ix = if (elem.index() as usize) < hir.types.len() {
                    match self.lower_hir_ty_bounded(hir, *elem, HirMode::Exec, Linearity::Discardable, fuel - 1u32) {
                        Option::Some(e) => e,
                        Option::None => self.intern_shape(TyShape::Unit, false, Option::None),
                    }
                } else {
                    self.intern_shape(TyShape::Unit, false, Option::None)
                };
                Option::Some(self.intern_shape(TyShape::Slice(elem_ix), false, Option::None))
            }
            HirType::Array { elem, len } => {
                let elem_lin = if hir.is_ty_linear(*elem) {
                    Linearity::Linear
                } else {
                    Linearity::Discardable
                };
                let elem_ix = if (elem.index() as usize) < hir.types.len() {
                    match self.lower_hir_ty_bounded(hir, *elem, mode, elem_lin, fuel - 1u32) {
                        Option::Some(e) => e,
                        Option::None => self.intern_shape(TyShape::Unit, false, Option::None),
                    }
                } else {
                    self.intern_shape(TyShape::Unit, false, Option::None)
                };
                Option::Some(self.intern_shape(TyShape::Arr(elem_ix, *len), false, Option::None))
            }
            HirType::Tuple(elems) => {
                let mut fields: Vec<TyIx> = Vec::with_capacity(elems.len());
                for i in 0usize..elems.len()
                    invariant ty_table_topological_spec(self.types.view())
                {
                    let ety = elems[i];
                    if (ety.index() as usize) < hir.types.len() {
                        let elin = if hir.is_ty_linear(ety) {
                            Linearity::Linear
                        } else {
                            Linearity::Discardable
                        };
                        match self.lower_hir_ty_bounded(hir, ety, mode, elin, fuel - 1u32) {
                            Option::Some(ix) => fields.push(ix),
                            Option::None => {}
                        }
                    }
                }
                if fields.len() == 0usize {
                    let shape = if linearity == Linearity::Linear { TyShape::Tok } else { TyShape::Unit };
                    Option::Some(self.intern_shape(shape, linearity == Linearity::Linear, Option::None))
                } else {
                    Option::Some(self.intern_shape(TyShape::Agg(Radix::from_vec(fields)), false, Option::None))
                }
            }
            HirType::Ref { inner, loan_set: _ } | HirType::MutRef(inner) => {
                if (inner.index() as usize) < hir.types.len() {
                    let inner_lin = if hir.is_ty_linear(*inner) {
                        Linearity::Linear
                    } else {
                        Linearity::Discardable
                    };
                    self.lower_hir_ty_bounded(hir, *inner, mode, inner_lin, fuel - 1u32)
                } else {
                    Option::Some(self.intern_shape(TyShape::Unit, false, Option::None))
                }
            }
            HirType::RawPtr { mutable: _, inner: _ } => {
                Option::Some(self.intern_shape(TyShape::Ptr, false, Option::None))
            }
            HirType::GenericParam(gid) => {
                let mut param_idx: Option<u32> = Option::None;
                for i in 0usize..self.generic_params.len() {
                    if self.generic_params[i].0 == *gid {
                        param_idx = Option::Some(self.generic_params[i].1);
                        break;
                    }
                }
                let p = match param_idx {
                    Option::Some(existing) => existing,
                    Option::None => {
                        let next = u32::truncate(self.generic_params.len());
                        self.generic_params.push((*gid, next));
                        next
                    }
                };
                let p_lin: bool = if linearity == Linearity::Linear {
                    true
                } else if (gid.index() as usize) < hir.generics.len() {
                    match &hir.generics[gid.index() as usize].kind {
                        HirGenericKind::Type { is_discard, .. } => !(*is_discard),
                        _ => false,
                    }
                } else {
                    false
                };
                Option::Some(self.intern_shape(TyShape::Param(p), p_lin, Option::None))
            }
            HirType::Closure { .. } => {
                Option::Some(self.intern_shape(TyShape::Fn, false, Option::None))
            }
            HirType::Adt { item, args } => {
                if (item.index() as usize) >= hir.items.len() {
                    if linearity == Linearity::Linear {
                        return Option::Some(self.intern_shape(TyShape::Tok, true, Option::None));
                    }
                    return Option::Some(self.intern_shape(TyShape::Word(W::W64), false, Option::None));
                }
                let adt_item = hir.item(*item);
                let disp = format_item_path_core(hir, *item);
                if item_is_prim_token(hir, *item) {
                    return Option::Some(self.intern_shape(TyShape::Tok, true, Option::Some(disp)));
                }
                match &adt_item.kind {
                    HirItemKind::Struct { fields, is_ghost, is_linear, .. } => {
                        if *is_ghost && !(*is_linear) {
                            return Option::None;
                        }
                        let mut lowered_fields: Vec<TyIx> = Vec::with_capacity(fields.len());
                        for i in 0usize..fields.len()
                            invariant ty_table_topological_spec(self.types.view())
                        {
                            let fid = fields[i];
                            if (fid.index() as usize) < hir.fields.len() {
                                let fld = hir.field(fid);
                                if (fld.ty.index() as usize) < hir.types.len() {
                                    let mut eff_fty = fld.ty;
                                    match hir.ty(eff_fty) {
                                        HirType::GenericParam(gid) => {
                                            for gi in 0usize..adt_item.generics.len() {
                                                if adt_item.generics[gi].index() == gid.index() && gi < args.len() {
                                                    eff_fty = args[gi];
                                                    break;
                                                }
                                            }
                                        }
                                        HirType::Error => { if args.len() == 1usize { eff_fty = args[0usize]; } }
                                        _ => {}
                                    }
                                    match self.lower_hir_ty_bounded(
                                        hir,
                                        eff_fty,
                                        fld.mode,
                                        fld.linearity,
                                        fuel - 1u32,
                                    ) {
                                        Option::Some(fix) => lowered_fields.push(fix),
                                        Option::None => {}
                                    }
                                }
                            }
                        }
                        if lowered_fields.len() == 0usize {
                            let mut raw_nm = String::new();
                            format_name_core(&adt_item.name, &mut raw_nm);
                            let mut is_ext_qpath = false;
                            let rbs = raw_nm.as_bytes();
                            let mut ri: usize = 0usize;
                            while ri + 1usize < rbs.len() decreases rbs.len() - ri {
                                if rbs[ri] == b':' && rbs[ri + 1usize] == b':' { is_ext_qpath = true; break; }
                                ri += 1usize;
                            }
                            if is_ext_qpath && !(*is_linear) && linearity != Linearity::Linear {
                                return Option::Some(self.intern_shape(TyShape::Word(W::W64), false, Option::Some(disp)));
                            }
                            if !args.is_empty() && !(*is_linear) && linearity != Linearity::Linear {
                                return Option::Some(self.intern_shape(TyShape::Word(W::W64), false, Option::Some(disp)));
                            }
                            let shape = if *is_linear || linearity == Linearity::Linear {
                                TyShape::Tok
                            } else {
                                TyShape::Unit
                            };
                            Option::Some(self.intern_shape(shape, *is_linear || linearity == Linearity::Linear, Option::Some(disp)))
                        } else {
                            Option::Some(self.intern_shape(
                                TyShape::Agg(Radix::from_vec(lowered_fields)),
                                false,
                                Option::Some(disp),
                            ))
                        }
                    }
                    HirItemKind::Enum { variants, is_ghost, is_linear } => {
                        if *is_ghost && !(*is_linear) {
                            return Option::None;
                        }
                        let tag_ix = self.intern_shape(TyShape::Word(W::W64), false, Option::None);
                        let mut payload_fields: Vec<TyIx> = Vec::new();
                        payload_fields.push(tag_ix);
                        // Union payload slots by positional field index `f_i` so `Variant` projection
                        // `Get(f_i + 1)` accesses the exact same slot for every variant!
                        let mut max_fields: usize = 0usize;
                        for v_i in 0usize..variants.len() {
                            let vid = variants[v_i];
                            if (vid.index() as usize) < hir.variants.len() {
                                let nvf = hir.variant(vid).fields.len();
                                if nvf > max_fields { max_fields = nvf; }
                            }
                        }
                        for f_i in 0usize..max_fields
                            invariant ty_table_topological_spec(self.types.view())
                        {
                            let mut slot_ix: Option<TyIx> = Option::None;
                            let mut slot_words: u32 = 0u32;
                            for v_i in 0usize..variants.len()
                                invariant ty_table_topological_spec(self.types.view())
                            {
                                let vid = variants[v_i];
                                if (vid.index() as usize) < hir.variants.len() {
                                    let var = hir.variant(vid);
                                    if f_i < var.fields.len() {
                                        let fid = var.fields[f_i];
                                        if (fid.index() as usize) < hir.fields.len() {
                                            let fld = hir.field(fid);
                                            if (fld.ty.index() as usize) < hir.types.len() {
                                                let mut eff_fty = fld.ty;
                                                match hir.ty(eff_fty) {
                                                    HirType::GenericParam(gid) => {
                                                        for gi in 0usize..adt_item.generics.len() {
                                                            if adt_item.generics[gi].index() == gid.index() && gi < args.len() {
                                                                eff_fty = args[gi];
                                                                break;
                                                            }
                                                        }
                                                    }
                                                    HirType::Error => { if args.len() == 1usize { eff_fty = args[0usize]; } }
                                                    _ => {}
                                                }
                                                if let Option::Some(fix) = self.lower_hir_ty_bounded(
                                                    hir,
                                                    eff_fty,
                                                    fld.mode,
                                                    fld.linearity,
                                                    fuel - 1u32,
                                                ) {
                                                    let fw = ty_shape_words_bounded(self.types.as_slice(), fix, 16u32);
                                                    if slot_ix.is_none() || fw > slot_words {
                                                        slot_ix = Option::Some(fix);
                                                        slot_words = fw;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            let eff_ix = match slot_ix {
                                Option::Some(ix) => ix,
                                Option::None => tag_ix,
                            };
                            payload_fields.push(eff_ix);
                        }
                        Option::Some(self.intern_shape(
                            TyShape::Agg(Radix::from_vec(payload_fields)),
                            false,
                            Option::Some(disp),
                        ))
                    }
                    HirItemKind::TypeAlias { mode: alias_mode, is_linear, rhs } => match rhs {
                        Option::Some(rhs_ty) => {
                            if (rhs_ty.index() as usize) < hir.types.len() {
                                let eff_lin = if *is_linear || linearity == Linearity::Linear {
                                    Linearity::Linear
                                } else {
                                    Linearity::Discardable
                                };
                                self.lower_hir_ty_bounded(hir, *rhs_ty, *alias_mode, eff_lin, fuel - 1u32)
                            } else {
                                Option::Some(self.intern_shape(TyShape::Unit, false, Option::Some(disp)))
                            }
                        }
                        Option::None => {
                            let shape = if *is_linear || linearity == Linearity::Linear {
                                TyShape::Tok
                            } else {
                                TyShape::Unit
                            };
                            Option::Some(self.intern_shape(shape, *is_linear || linearity == Linearity::Linear, Option::Some(disp)))
                        }
                    },
                    _ => {
                        let shape = if linearity == Linearity::Linear { TyShape::Tok } else { TyShape::Unit };
                        Option::Some(self.intern_shape(shape, linearity == Linearity::Linear, Option::Some(disp)))
                    }
                }
            }
            HirType::AssocType { .. } | HirType::Error => {
                Option::Some(self.intern_shape(TyShape::Word(W::W64), false, Option::None))
            }
            HirType::GhostFn { .. } | HirType::Proof(_) | HirType::Prop => Option::None,
        }
    }

    /// Whether slot type `ix` carries a linear permission token (`self.linear.test(ix.index())`).
    pub fn is_linear(&self, ix: TyIx) -> (lin: bool)
        requires (ix.index() as usize) < self.types.len()
        ensures lin == self.linear.test(ix.index())
    {
        self.linear.test(ix.index())
    }
}

fn ty_shape_words_bounded(types: &[TyShape], ix: TyIx, fuel: u32) -> u32
    decreases fuel
{
    if fuel == 0u32 || (ix.index() as usize) >= types.len() {
        return 1u32;
    }
    match &types[ix.index() as usize] {
        TyShape::Slice(_) | TyShape::Arr(_, _) => 2u32,
        TyShape::Agg(r) => {
            let mut nw: u32 = 0u32;
            for i in 0usize..r.len() {
                match r.get(i) {
                    Option::Some(ft) => { nw += ty_shape_words_bounded(types, *ft, fuel - 1u32); }
                    Option::None => { nw += 1u32; }
                }
            }
            if nw == 0u32 { 1u32 } else { nw }
        }
        _ => 1u32,
    }
}

// ---- Closed-Block Draft & Function Builder ----------------------------------------------------------

/// Mutable draft of a single closed basic block prior to sealing its terminator.
pub struct BlockDraft {
    /// Stable block ID assigned at creation.
    pub id: BlockId,
    /// Block parameter types bound on entry.
    pub params: Vec<TyIx>,
    /// Straight-line instructions paired with their sequential output slot types.
    pub body: Vec<(Inst<CoreDX>, Vec<TyIx>)>,
    /// Flattened output slot count emitted so far (`next Opnd::Res(next_res)`).
    pub next_res: u32,
    /// Optional terminator (`Option::None` while open; `Option::Some(_)` once sealed).
    pub term: Option<Term<CoreDX>>,
    /// Display-only parameter, result, cut-label, and span comments for `CoreNames`.
    pub names: BlockNames,
}

impl Drop for BlockDraft {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BlockDraft { id: _, params, body, next_res: _, term, names } = self;
        let _ = (params, body, term, names);
    }
}

impl BlockDraft {
    /// Creates an open `BlockDraft` with explicit parameter types `params`.
    pub fn new(id: BlockId, params: Vec<TyIx>) -> (d: BlockDraft)
        ensures d.id == id && d.body.len() == 0usize && d.next_res == 0u32 && d.term.is_none()
    {
        BlockDraft {
            id,
            params,
            body: Vec::new(),
            next_res: 0u32,
            term: Option::None,
            names: BlockNames::empty(),
        }
    }

    /// Whether this block already has a terminator sealed.
    pub open(pub) fn is_sealed(&self) -> (sealed: bool)
        ensures sealed == self.term.is_some()
    {
        self.term.is_some()
    }
}

/// Ghost predicate: every trapping op and every call in `blk` is covered by `sites`.
pub open(pub) ghost fn block_sites_covered_spec(
    blk_id: u32,
    blk: &Block<CoreDX>,
    sites: Seq<(u32, Pt)>,
) -> Prop {
    forall at: Nat {
        at < blk.body.view().len() ==> {
            let inst = blk.body.view().index_at(at).0;
            let needs: bool = match inst {
                Inst::Op(t, _) => t.op.may_trap(),
                Inst::Call(_, _) | Inst::CallInd(_, _) => true,
            };
            needs ==> exists s in 0..sites.len() {
                sites.index_at(s).1.blk == blk_id
                    && (sites.index_at(s).1.at as Nat) == at
            }
        }
    }
}

/// Base `ExtRef` raw tag encoding lossless quantified `CoreExpr` nodes (`CORE_QUANT_EXT_BASE + q_id`).
pub const CORE_QUANT_EXT_BASE: u64 = 0x5155_414E_5400_0000u64;

/// Typed quantifier binder metadata attached to `CoreElabOutput` (zero changes to `ir::fun::CoreExpr`).
pub struct CoreQuantMeta {
    pub q_id: u32,
    pub is_forall: bool,
    pub binder_slots: Vec<u32>,
    pub binder_tys: Vec<HirTyId>,
}

impl Drop for CoreQuantMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreQuantMeta { q_id: _, is_forall: _, binder_slots, binder_tys } = self;
        let _ = (binder_slots, binder_tys);
    }
}

/// Point-attached ghost `assert(...)` / `by crush([...])` / lemma hint on a `Core₀` program point.
pub struct CorePointAssert {
    pub fid: FunId,
    pub pt: Pt,
    pub expr: CoreExpr,
    pub unfold_names: Vec<String>,
    pub is_lemma: bool,
}

impl Drop for CorePointAssert {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CorePointAssert { fid: _, pt: _, expr, unfold_names, is_lemma: _ } = self;
        let _ = (expr, unfold_names);
    }
}

/// Type/constructor identity attached to a `CoreOp::Make` program point.
pub struct CoreMakeMeta {
    pub fid: FunId,
    pub pt: Pt,
    pub item_opt: Option<HirItemId>,
    pub discr: u64,
    pub res_hir_ty: HirTyId,
}

/// Erased ghost call argument attached to a `Core₀` `Inst::Call` program point.
pub struct CoreGhostCallArg {
    pub fid: FunId,
    pub pt: Pt,
    pub arg_idx: usize,
    pub expr: CoreExpr,
}

impl Drop for CoreGhostCallArg {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreGhostCallArg { fid: _, pt: _, arg_idx: _, expr } = self;
        let _ = expr;
    }
}

/// Shared sink collecting quantifier binder metadata and `ExtRef -> path` names while lowering `CoreExpr`.
pub struct CoreSpecSink {
    pub quant_metas: Vec<CoreQuantMeta>,
    pub spec_ext_names: Vec<(u64, String)>,
    pub next_qslot: u32,
}

impl Drop for CoreSpecSink {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreSpecSink { quant_metas, spec_ext_names, next_qslot: _ } = self;
        let _ = (quant_metas, spec_ext_names);
    }
}

impl CoreSpecSink {
    pub fn new() -> CoreSpecSink {
        CoreSpecSink {
            quant_metas: Vec::new(),
            spec_ext_names: Vec::new(),
            next_qslot: 0u32,
        }
    }

    pub fn register_ext_name(&mut self, raw: u64, name: String) with Alloc {
        for i in 0usize..self.spec_ext_names.len() {
            if self.spec_ext_names[i].0 == raw {
                return;
            }
        }
        self.spec_ext_names.push((raw, name));
    }
}

/// Incremental builder producing one closed-block generic Core₀ `FunArena<CoreDX>` and its
/// display-only `CoreNames` side table.
pub struct CoreFunBuilder {
    /// Stable function identifier for this Core₀ function.
    pub fun_id: FunId,
    /// Source HIR item being elaborated.
    pub hir_item: HirItemId,
    /// Entry block ID (`BlockId(0)`).
    pub entry: BlockId,
    /// Currently active open block receiving emitted instructions.
    pub current: BlockId,
    /// All allocated block drafts indexed densely by `BlockId.raw()`.
    pub drafts: Vec<BlockDraft>,
    /// Next sequential `@site` index assigned to trapping ops, calls, and explicit traps.
    pub next_site: u32,
    /// Numbered site map (`site_id -> Pt { blk, at }`) quoted to `FunArena.sites`.
    pub sites: Tree<u32, Pt>,
    /// Function contract (`pre`, `post`, `exits`, `ok_if`, `rows`).
    pub contract: Contract,
    /// Loop-head `cut` specifications (`blk_id -> HeadSpec`).
    pub heads: Tree<u32, HeadSpec>,
    /// Topological type-shape and linearity builder (`FunSpec.types`, `FunSpec.linear`).
    pub ty_builder: CoreTypeBuilder,
    /// Extension operations registered during lowering (`OpKey -> ExtRef`).
    pub exts: Tree<OpKey, ExtRef>,
    /// Display-only symbol & source-name side table (`tlc show --core`).
    pub names: CoreNames,
    /// Active block-local variable environment.
    pub env: BlockEnv,
    /// Program points where `&mut` call/ref havoc produces a fresh post-mutation SSA result
    /// (`keeps_len == true` only for length-preserving element updates).
    pub mut_havoc_pts: Vec<(Pt, bool)>,
    /// Erased ghost field expressions attached to `CoreOp::Make` program points `(pt, field_idx, expr)`.
    pub ghost_field_exprs: Vec<(Pt, usize, CoreExpr)>,
    /// Point-attached ghost `assert(...)` hints inside this function.
    pub point_asserts: Vec<CorePointAssert>,
    /// Type/constructor identity for `CoreOp::Make` sites inside this function.
    pub make_metas: Vec<CoreMakeMeta>,
    /// Erased ghost call arguments attached to `Inst::Call` sites inside this function.
    pub ghost_call_args: Vec<CoreGhostCallArg>,
    /// Short-circuit `&&`/`||` constant-bool jump blocks created by `HirBinOp::And`/`Or`.
    pub short_circuit_blks: Vec<u32>,
    /// Local second-class `&mut` borrow aliases `(alias_lid, root_lid, field_path)`.
    pub mut_aliases: Vec<(HirLocalId, HirLocalId, Vec<usize>)>,
    /// Quantifier & spec-ext name sink for clauses/asserts lowered inside this function.
    pub spec_sink: CoreSpecSink,
}

impl Drop for CoreFunBuilder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreFunBuilder {
            fun_id: _,
            hir_item: _,
            entry: _,
            current: _,
            drafts,
            next_site: _,
            sites,
            contract,
            heads,
            ty_builder,
            exts,
            names,
            env,
            mut_havoc_pts,
            ghost_field_exprs,
            point_asserts,
            make_metas,
            ghost_call_args,
            short_circuit_blks,
            mut_aliases,
            spec_sink,
        } = self;
        let _ = (drafts, sites, contract, heads, ty_builder, exts, names, env, mut_havoc_pts, ghost_field_exprs, point_asserts, make_metas, ghost_call_args, short_circuit_blks, mut_aliases, spec_sink);
    }
}

impl CoreFunBuilder {
    /// Initializes a new `CoreFunBuilder` with entry block `BlockId(0)` taking `entry_params`.
    pub fn new(
        fun_id: FunId,
        hir_item: HirItemId,
        entry_params: Vec<TyIx>,
        contract: Contract,
    ) -> (b: CoreFunBuilder) with Alloc
        ensures b.fun_id == fun_id
            && b.hir_item == hir_item
            && b.entry == BlockId(0u32)
            && b.current == BlockId(0u32)
            && b.drafts.len() == 1usize
            && b.next_site == 0u32
    {
        let mut drafts: Vec<BlockDraft> = Vec::with_capacity(1usize);
        drafts.push(BlockDraft::new(BlockId(0u32), entry_params));
        CoreFunBuilder {
            fun_id,
            hir_item,
            entry: BlockId(0u32),
            current: BlockId(0u32),
            drafts,
            next_site: 0u32,
            sites: Tree::new(),
            contract,
            heads: Tree::new(),
            ty_builder: CoreTypeBuilder::new(),
            exts: Tree::new(),
            names: CoreNames::empty(),
            env: BlockEnv::empty(),
            mut_havoc_pts: Vec::new(),
            ghost_field_exprs: Vec::new(),
            point_asserts: Vec::new(),
            make_metas: Vec::new(),
            ghost_call_args: Vec::new(),
            short_circuit_blks: Vec::new(),
            mut_aliases: Vec::new(),
            spec_sink: CoreSpecSink::new(),
        }
    }

    /// Allocates a new open basic block with parameter types `params` and optional `cut` label.
    pub fn fresh_block(
        &mut self,
        params: Vec<TyIx>,
        cut_label: Option<String>,
    ) -> (id: BlockId) with Alloc
        ensures (id.raw() as usize) == old(self).drafts.len()
            && self.drafts.len() == old(self).drafts.len() + 1usize
    {
        let id = BlockId(u32::truncate(self.drafts.len()));
        let mut draft = BlockDraft::new(id, params);
        draft.names.cut_label = cut_label;
        self.drafts.push(draft);
        id
    }

    /// Switches emission focus to open block `blk`.
    pub fn switch_to(&mut self, blk: BlockId)
        requires (blk.raw() as usize) < self.drafts.len()
        ensures self.current == blk
    {
        self.current = blk;
    }

    /// Allocates the next numbered `@site` at program point `pt` and inserts it into `self.sites`.
    pub fn alloc_site(&mut self, pt: Pt) -> (site_id: u32) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures site_id == old(self).next_site
        ensures self.next_site == old(self).next_site + 1u32
        ensures self.sites.contains_key(&site_id)
    {
        let site_id = self.next_site;
        self.next_site += 1u32;
        let _ = self.sites.insert(site_id, pt);
        site_id
    }

    /// Emits a tagged Core₀ operation into `self.current`, allocating a `@site` whenever
    /// `tagged.op.may_trap()` holds, and returns its output `Opnd::Res` handles.
    pub fn emit_op(
        &mut self,
        tagged: Tagged,
        args: Vec<CoreOpndX>,
        res_tys: Vec<TyIx>,
        span: SourceSpan,
    ) -> (outs: Vec<CoreOpndX>) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures outs.len() == res_tys.len()
    {
        let n_res = res_tys.len();
        if tagged.op.consumes_target_slot() && args.len() > 0usize {
            mark_opnd_consumed_in_env(&mut self.env, &args[0usize]);
        }
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            let at = u32::truncate(self.drafts[cur_idx].body.len());
            let base_res = self.drafts[cur_idx].next_res;
            if tagged.op.may_trap() {
                let _ = self.alloc_site(Pt::new(self.current.raw(), at));
            }
            let comment = format_span_comment(span);
            self.drafts.update(cur_idx, |d| {
                d.body.push((Inst::Op(tagged, args), res_tys));
                d.next_res = d.next_res.wrapping_add(u32::truncate(n_res));
                match comment {
                    Option::Some(c) => {
                        ensure_tree_sorted(&mut d.names.inst_comments);
                        let _ = d.names.inst_comments.insert(at, c);
                    }
                    Option::None => {}
                }
            });
            make_res_opnds(base_res, n_res)
        } else {
            make_res_opnds(0u32, n_res)
        }
    }

    /// Emits a direct internal or extern call (`Inst::Call`), allocating a `@site`, and returns
    /// its sequential output operands.
    pub fn emit_call(
        &mut self,
        callee: Callee,
        args: Vec<CoreOpndX>,
        res_tys: Vec<TyIx>,
        span: SourceSpan,
    ) -> (outs: Vec<CoreOpndX>) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures outs.len() == res_tys.len()
    {
        let n_res = res_tys.len();
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            let at = u32::truncate(self.drafts[cur_idx].body.len());
            let base_res = self.drafts[cur_idx].next_res;
            let _ = self.alloc_site(Pt::new(self.current.raw(), at));
            let comment = format_span_comment(span);
            self.drafts.update(cur_idx, |d| {
                d.body.push((Inst::Call(callee, args), res_tys));
                d.next_res = d.next_res.wrapping_add(u32::truncate(n_res));
                match comment {
                    Option::Some(c) => {
                        ensure_tree_sorted(&mut d.names.inst_comments);
                        let _ = d.names.inst_comments.insert(at, c);
                    }
                    Option::None => {}
                }
            });
            make_res_opnds(base_res, n_res)
        } else {
            make_res_opnds(0u32, n_res)
        }
    }

    /// Emits an indirect call through a first-class function value (`Inst::CallInd`), allocating
    /// a `@site`, and returns its sequential output operands.
    pub fn emit_call_ind(
        &mut self,
        target: CoreOpndX,
        args: Vec<CoreOpndX>,
        res_tys: Vec<TyIx>,
        span: SourceSpan,
    ) -> (outs: Vec<CoreOpndX>) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures outs.len() == res_tys.len()
    {
        let n_res = res_tys.len();
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            let at = u32::truncate(self.drafts[cur_idx].body.len());
            let base_res = self.drafts[cur_idx].next_res;
            let _ = self.alloc_site(Pt::new(self.current.raw(), at));
            let comment = format_span_comment(span);
            self.drafts.update(cur_idx, |d| {
                d.body.push((Inst::CallInd(target, args), res_tys));
                d.next_res = d.next_res.wrapping_add(u32::truncate(n_res));
                match comment {
                    Option::Some(c) => {
                        ensure_tree_sorted(&mut d.names.inst_comments);
                        let _ = d.names.inst_comments.insert(at, c);
                    }
                    Option::None => {}
                }
            });
            make_res_opnds(base_res, n_res)
        } else {
            make_res_opnds(0u32, n_res)
        }
    }

    /// Emits a resolved `#[ext_op(def)]` call, registering `(binding.op_key, binding.ext_ref)` in
    /// `self.exts` and its display path in `self.names.ext_op_paths`.
    pub fn emit_ext_op(
        &mut self,
        binding: &ExtOpBinding,
        args: Vec<CoreOpndX>,
        res_ty: TyIx,
        span: SourceSpan,
    ) -> (out: CoreOpndX) with Alloc
        requires tree_entries_sorted(self.exts.view())
        ensures tree_entries_sorted(self.exts.view())
        ensures self.exts.contains_key(&binding.op_key)
    {
        let _ = self.exts.insert(binding.op_key, binding.ext_ref);
        ensure_tree_sorted(&mut self.names.ext_op_paths);
        let _ = self.names.register_ext_op(binding.op_key, binding.def_path.clone());
        let tagged = Tagged::new(CoreOp::Ext(binding.op_key), SurfTag::ExtCall(binding.op_key));
        let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
        res_tys.push(res_ty);
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            let at = u32::truncate(self.drafts[cur_idx].body.len());
            let base_res = self.drafts[cur_idx].next_res;
            let comment = format_span_comment(span);
            self.drafts.update(cur_idx, |d| {
                d.body.push((Inst::Op(tagged, args), res_tys));
                d.next_res = d.next_res.wrapping_add(1u32);
                match comment {
                    Option::Some(c) => {
                        ensure_tree_sorted(&mut d.names.inst_comments);
                        let _ = d.names.inst_comments.insert(at, c);
                    }
                    Option::None => {}
                }
            });
            Opnd::Res(base_res)
        } else {
            Opnd::Res(0u32)
        }
    }

    /// Attaches a loop-head `HeadSpec` (`cut` block) to `head_blk` in `self.heads`.
    pub fn set_head_spec(&mut self, head_blk: BlockId, head: HeadSpec) with Alloc
        requires (head_blk.raw() as usize) < self.drafts.len()
        requires tree_entries_sorted(self.heads.view())
        ensures tree_entries_sorted(self.heads.view())
        ensures self.heads.contains_key(&head_blk.raw())
    {
        let _ = self.heads.insert(head_blk.raw(), head);
    }

    /// Seals `self.current` with an unconditional `Term::Jump(Edge { to, args })`.
    pub fn seal_jump(&mut self, to: BlockId, args: Vec<CoreOpndX>) with Alloc
        requires (to.raw() as usize) < self.drafts.len()
        ensures true
    {
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            let edge = Edge::new(to.raw(), args);
            self.drafts.update(cur_idx, |d| {
                d.term = Option::Some(Term::Jump(edge));
            });
        }
    }

    /// Seals `self.current` with a two-way `Term::Branch(cond, then_edge, else_edge)`.
    pub fn seal_branch(
        &mut self,
        cond: CoreOpndX,
        then_edge: Edge<CoreDX>,
        else_edge: Edge<CoreDX>,
    ) with Alloc
        ensures true
    {
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            self.drafts.update(cur_idx, |d| {
                d.term = Option::Some(Term::Branch(cond, then_edge, else_edge));
            });
        }
    }

    /// Seals `self.current` with a multi-way `Term::Switch(scrut, cases, default_edge)` whose
    /// `cases` tree is strictly sorted in ascending key order.
    pub fn seal_switch(
        &mut self,
        scrut: CoreOpndX,
        cases: Tree<u64, Edge<CoreDX>>,
        default_edge: Edge<CoreDX>,
    ) with Alloc
        requires tree_entries_sorted(cases.view())
        ensures true
    {
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            self.drafts.update(cur_idx, |d| {
                d.term = Option::Some(Term::Switch(scrut, cases, default_edge));
            });
        }
    }

    /// Seals `self.current` with `Term::Return(vals)`.
    pub fn seal_return(&mut self, vals: Vec<CoreOpndX>) with Alloc
        ensures true
    {
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            self.drafts.update(cur_idx, |d| {
                d.term = Option::Some(Term::Return(vals));
            });
        }
    }

    /// Seals `self.current` with `Term::TailCall(callee, args)` and allocates its `@site`.
    pub fn seal_tail_call(&mut self, callee: Callee, args: Vec<CoreOpndX>) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
    {
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() {
            let at = u32::truncate(self.drafts[cur_idx].body.len());
            let _ = self.alloc_site(Pt::new(self.current.raw(), at));
            self.drafts.update(cur_idx, |d| {
                d.term = Option::Some(Term::TailCall(callee, args));
            });
        }
    }

    /// Seals `self.current` with `Term::Trap(TrapCode::new(kind, self.fun_id, site))` and
    /// registers `site` in `self.sites`.
    pub fn seal_trap(&mut self, kind: TrapKind) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures self.next_site == old(self).next_site + 1u32
    {
        let cur_idx = self.current.raw() as usize;
        let at = if cur_idx < self.drafts.len() {
            u32::truncate(self.drafts[cur_idx].body.len())
        } else {
            0u32
        };
        let site = self.alloc_site(Pt::new(self.current.raw(), at));
        let tc = TrapCode::new(kind, self.fun_id, site);
        if cur_idx < self.drafts.len() {
            self.drafts.update(cur_idx, |d| {
                d.term = Option::Some(Term::Trap(tc));
            });
        }
    }

    /// Finalizes all sealed drafts into a canonical `FunArena<CoreDX>` and `CoreNames` side table.
    pub fn finish(self) -> (out: (FunArena<CoreDX>, CoreNames)) with Diag + Alloc
        ensures out.0.entry == self.entry.raw()
            && tree_entries_sorted(out.0.blocks.view())
            && tree_entries_sorted(out.0.sites.view())
    {
        let CoreFunBuilder {
            fun_id,
            hir_item: _,
            entry,
            current: _,
            drafts,
            mut next_site,
            sites,
            contract,
            mut heads,
            ty_builder,
            mut exts,
            mut names,
            env: _,
            mut_havoc_pts: _,
            ghost_field_exprs: _,
            point_asserts: _,
            make_metas: _,
            ghost_call_args: _,
            short_circuit_blks: _,
            mut_aliases: _,
            spec_sink: _,
        } = self;
        let entry_raw = entry.raw();
        let entry_arity: u32 = if (entry_raw as usize) < drafts.len() {
            u32::truncate(drafts[entry_raw as usize].params.len())
        } else {
            0u32
        };
        let mut sorted_sites: Tree<u32, Pt> = Tree::new();
        for (site_k, pt_v) in sites.entries.into_iter()
            invariant tree_entries_sorted(sorted_sites.view())
        {
            let _ = sorted_sites.insert(site_k, pt_v);
        }
        ensure_tree_sorted(&mut heads);
        ensure_tree_sorted(&mut exts);
        let CoreTypeBuilder {
            types,
            linear,
            generic_params: _,
            mut display_names,
        } = ty_builder;
        ensure_tree_sorted(&mut display_names);
        names.ty_names = display_names;
        ensure_tree_sorted(&mut names.blocks);
        let mut blocks: Tree<u32, Block<CoreDX>> = Tree::new();
        for draft in drafts.into_iter()
            invariant tree_entries_sorted(blocks.view())
            invariant tree_entries_sorted(sorted_sites.view())
        {
            let BlockDraft {
                id,
                params,
                body,
                next_res: _,
                term,
                names: blk_names,
            } = draft;
            let blk_id = id.raw();
            let final_term: Term<CoreDX> = match term {
                Option::Some(t) => t,
                Option::None => {
                    Diag::report(Diagnostic {
                        code: String::from_str("unsealed-core-block"),
                        severity: DiagSeverity::Error,
                        message: String::from_str("Core0 basic block was not sealed before finish()"),
                        span: Option::None,
                        obligation: Option::None,
                        help: Option::None,
                    });
                    let fallback_site = next_site;
                    next_site = next_site.wrapping_add(1u32);
                    let at = u32::truncate(body.len());
                    let _ = sorted_sites.insert(fallback_site, Pt::new(blk_id, at));
                    Term::Trap(TrapCode::new(TrapKind::Unreachable, fun_id, fallback_site))
                }
            };
            let blk = Block::new(params, body, final_term);
            let _ = blocks.insert(blk_id, blk);
            ensure_tree_sorted(&mut names.blocks);
            let _ = names.blocks.insert(blk_id, blk_names);
        }
        let spec = FunSpec {
            contract,
            heads,
            types,
            linear,
            exts,
        };
        let arena = FunArena {
            arity: entry_arity,
            blocks,
            entry: entry_raw,
            sites: sorted_sites,
            spec,
        };
        (arena, names)
    }
}

// ---- Internal Tree, Hashing & Expression Lowering Helpers -------------------------------------------

/// Checks at runtime that every child `TyIx` in `shape` is strictly less than `idx`.
fn ty_shape_topological_exec(idx: usize, shape: &TyShape) -> (ok: bool)
    ensures ok <==> ty_shape_topological_spec(idx as Nat, *shape)
{
    match shape {
        TyShape::Unit
        | TyShape::Bool
        | TyShape::Word(_)
        | TyShape::Ptr
        | TyShape::Fn
        | TyShape::Tok
        | TyShape::Param(_) => true,
        TyShape::Arr(elem, _) | TyShape::Slice(elem) => (elem.index() as usize) < idx,
        TyShape::Agg(fields) => {
            for i in 0usize..fields.len() {
                if (fields.slots[i].index() as usize) >= idx {
                    return false;
                }
            }
            true
        }
    }
}

/// Ensures a `Tree<K, V>` satisfies `tree_entries_sorted` (fast O(n) no-op when already sorted).
pub(crate) fn ensure_tree_sorted<K: Ord, V>(tree: &mut Tree<K, V>) with Alloc + K::Drop + V::Drop
    ensures tree_entries_sorted(tree.view())
{
    let n = tree.entries.len();
    let mut sorted = true;
    for i in 1usize..n {
        if !(tree.entries[i - 1usize].0 < tree.entries[i].0) {
            sorted = false;
            break;
        }
    }
    if sorted {
        return;
    }
    let old_entries = replace(&mut tree.entries, Vec::new());
    let mut rebuilt: Tree<K, V> = Tree::new();
    for (k, v) in old_entries.into_iter()
        invariant tree_entries_sorted(rebuilt.view())
    {
        let _ = rebuilt.insert(k, v);
    }
    tree.entries = rebuilt.entries;
}

/// Marks the slot bound to `opnd` (if any) as consumed in `env`.
fn mark_opnd_consumed_in_env(env: &mut BlockEnv, opnd: &CoreOpndX) {
    let mut target_local: Option<HirLocalId> = Option::None;
    for i in 0usize..env.slots.len() {
        if !env.slots[i].consumed && env.slots[i].opnd == *opnd {
            target_local = Option::Some(env.slots[i].hir_local);
            break;
        }
    }
    match target_local {
        Option::Some(lid) => env.mark_consumed(lid),
        Option::None => {}
    }
}

/// Allocates `count` sequential `Opnd::Res(base + i)` operands.
fn make_res_opnds(base: u32, count: usize) -> (outs: Vec<CoreOpndX>) with Alloc
    ensures outs.len() == count
{
    let mut outs: Vec<CoreOpndX> = Vec::with_capacity(count);
    for i in 0usize..count
        invariant outs.len() == i
    {
        outs.push(Opnd::Res(base.wrapping_add(u32::truncate(i))));
    }
    outs
}

/// Appends decimal representation of `n` onto `out`.
fn push_u64_dec_core(out: &mut String, n: u64) with Alloc {
    if n == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: Vec<u8> = Vec::new();
    let mut cur = n;
    while cur > 0u64
        decreases cur
    {
        let rem = cur % 10u64;
        digits.push(u8::truncate(rem) + b'0');
        cur = cur / 10u64;
    }
    let mut i = digits.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        match char::from_u32(digits[i] as u32) {
            Option::Some(c) => out.push(c),
            Option::None => {}
        }
    }
}

/// Formats a `SourceSpan` as `"line:col"` when valid (`line > 0`).
fn format_span_comment(span: SourceSpan) -> Option<String> with Alloc {
    if span.line == 0u32 {
        return Option::None;
    }
    let mut s = String::new();
    push_u64_dec_core(&mut s, span.line as u64);
    s.push(':');
    push_u64_dec_core(&mut s, span.col as u64);
    Option::Some(s)
}

/// Formats a structured `Name` into `seg0::seg1::..` for display tables.
fn format_name_core(name: &Name, out: &mut String) with Alloc {
    let comps = name.components();
    for i in 0usize..comps.len() {
        if i > 0usize {
            out.push_str("::");
        }
        match &comps[i] {
            NameComponent::Str(s) => out.push_str(s.as_str()),
            NameComponent::Num(n) => push_u64_dec_core(out, *n),
        }
    }
}

/// Formats the canonical module-qualified display path of HIR item `item_id`.
pub(crate) fn format_item_path_core(hir: &HirArena, item_id: HirItemId) -> String with Alloc
    requires (item_id.index() as usize) < hir.items.len()
{
    let scope = hir.item_scope_names(item_id);
    let mut out = String::new();
    for i in 0usize..scope.len() {
        if i > 0usize {
            out.push_str("::");
        }
        format_name_core(&scope[i], &mut out);
    }
    out
}

/// Computes a deterministic 64-bit `FunId` from crate hash + canonical item path + item index.
pub(crate) fn fun_id_for_hir_item(hir: &HirArena, item_id: HirItemId) -> FunId with Alloc
    requires (item_id.index() as usize) < hir.items.len()
{
    let path = format_item_path_core(hir, item_id);
    let mut hasher = Blake3Hasher::new();
    hasher.update(b"tactile.fun_id\0");
    hasher.update(hir.crate_source_hash.as_bytes().as_slice());
    hasher.update(path.as_bytes());
    hasher.update_u32_le(item_id.index());
    let d = hasher.finalize();
    let b = d.as_bytes();
    let raw: u64 = (b[0usize] as u64)
        | ((b[1usize] as u64) << 8u32)
        | ((b[2usize] as u64) << 16u32)
        | ((b[3usize] as u64) << 24u32)
        | ((b[4usize] as u64) << 32u32)
        | ((b[5usize] as u64) << 40u32)
        | ((b[6usize] as u64) << 48u32)
        | ((b[7usize] as u64) << 56u32);
    FunId::from_raw(raw)
}

/// Computes a deterministic 64-bit `ExtRef` for a referenced HIR item.
fn ext_ref_for_hir_item(hir: &HirArena, item_id: HirItemId) -> ExtRef with Alloc {
    if (item_id.index() as usize) < hir.items.len() {
        let fid = fun_id_for_hir_item(hir, item_id);
        ExtRef::from_raw(fid.raw())
    } else {
        ExtRef::from_raw(item_id.index() as u64)
    }
}

/// Computes a deterministic 64-bit hash of a structured `Name`.
pub(crate) fn hash_name_u64(name: &Name) -> u64 {
    name.hash(FxHasher::new()).finish()
}

/// Computes a 32-bit file identifier from a `SourceSpan`'s file digest.
fn source_span_to_spec_span(span: SourceSpan) -> SpecSpan {
    let b = span.file.as_bytes();
    let file_id: u32 = (b[0usize] as u32)
        | ((b[1usize] as u32) << 8u32)
        | ((b[2usize] as u32) << 16u32)
        | ((b[3usize] as u32) << 24u32);
    let lo = span.col;
    let hi = span.col.wrapping_add(span.len);
    SpecSpan::new(file_id, lo, hi)
}

/// Whether `item_id` carries a `#[prim("tok.*")]` linear permission token attribute.
fn item_is_prim_token(hir: &HirArena, item_id: HirItemId) -> bool
    requires (item_id.index() as usize) < hir.items.len()
{
    let item = hir.item(item_id);
    for i in 0usize..item.attrs.len() {
        let aid = item.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attr(aid).kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::Prim, key: Option::Some(k), adds: _ } => {
                    let s = k.as_str();
                    if s == "tok.cell" || s == "tok.cells" || s == "tok.bytes" {
                        return true;
                    }
                }
                _ => {}
            }
        }
    }
    false
}

/// Whether `item_id` carries `#[ffi(..)]` or `#[syscall(..)]`.
fn item_is_extern_abi(hir: &HirArena, item_id: HirItemId) -> bool
    requires (item_id.index() as usize) < hir.items.len()
{
    let item = hir.item(item_id);
    for i in 0usize..item.attrs.len() {
        let aid = item.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attr(aid).kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::Ffi | BuiltinAttrKind::Syscall, .. } => {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

/// Whether `item_id` carries `#[ext_op(..)]`.
fn item_has_ext_op_attr(hir: &HirArena, item_id: HirItemId) -> bool
    requires (item_id.index() as usize) < hir.items.len()
{
    let item = hir.item(item_id);
    for i in 0usize..item.attrs.len() {
        let aid = item.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attr(aid).kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::ExtOp, .. } => return true,
                _ => {}
            }
        }
    }
    false
}

/// Converts a block-local `CoreOpndX` to a specification `CoreOpnd`.
fn core_opnd_from_exec(opnd: &CoreOpndX) -> CoreOpnd with Alloc {
    match opnd {
        Opnd::Param(k) => CoreOpnd::Param(*k),
        Opnd::Res(k) => CoreOpnd::Res(*k),
        Opnd::Lit(v) => CoreOpnd::Lit(v.clone()),
    }
}

/// Lowers an HIR effect row into the Core₀ `Row` summary stored on `Contract.rows`.
pub fn lower_hir_row(hir: &HirArena, row: &HirEffectRow) -> (r: Row) with Alloc
    ensures true
{
    let _ = hir;
    let mut has_div = false;
    let mut has_trap = false;
    let mut caps: Vec<u64> = Vec::new();
    for i in 0usize..row.atoms.len() {
        match &row.atoms[i] {
            EffectAtom::Div => {
                has_div = true;
            }
            EffectAtom::Trap => {
                has_trap = true;
            }
            EffectAtom::Named { effect_id, args } => {
                let mut h = FxHasher::new().write_u8(1u8).write_u32(effect_id.index());
                for j in 0usize..args.len() {
                    h = h.write_u32(args[j].index());
                }
                let cap_key = h.finish();
                if !caps.contains(&cap_key) {
                    caps.push(cap_key);
                }
            }
            EffectAtom::RowVar(gid) => {
                let cap_key = FxHasher::new().write_u8(2u8).write_u32(gid.index()).finish();
                if !caps.contains(&cap_key) {
                    caps.push(cap_key);
                }
            }
            EffectAtom::AssocEffect { self_ty, trait_id, assoc } => {
                let h = FxHasher::new()
                    .write_u8(3u8)
                    .write_u32(self_ty.index())
                    .write_u32(trait_id.index());
                let cap_key = assoc.hash(h).finish();
                if !caps.contains(&cap_key) {
                    caps.push(cap_key);
                }
            }
            EffectAtom::DropOf(ty) => {
                let cap_key = FxHasher::new().write_u8(4u8).write_u32(ty.index()).finish();
                if !caps.contains(&cap_key) {
                    caps.push(cap_key);
                }
            }
        }
    }
    Row { has_div, has_trap, caps }
}

/// Depth-bounded lowering of HIR ghost specification expression `expr_id` to `CoreExpr`.
fn lower_spec_expr_bounded(
    hir: &HirArena,
    expr_id: HirExprId,
    env: &BlockEnv,
    sink: &mut CoreSpecSink,
    fuel: u32,
) -> CoreExpr with Diag + Alloc
    requires (expr_id.index() as usize) < hir.exprs.len()
    decreases fuel
{
    if fuel == 0u32 {
        return CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true)));
    }
    let e = hir.expr(expr_id);
    match &e.kind {
        HirExprKind::LitBool(b) => CoreExpr::Val(CoreOpnd::Lit(Val::Bool(*b))),
        HirExprKind::LitInt { value, unsigned: _, suffixed: _ } => {
            let w: W = if (e.ty.index() as usize) < hir.types.len() {
                match hir.ty(e.ty) {
                    HirType::Int(k) => match int_kind_to_core(*k) {
                        Option::Some((_, width)) => width,
                        Option::None => W::W64,
                    },
                    _ => W::W64,
                }
            } else {
                W::W64
            };
            CoreExpr::Val(CoreOpnd::Lit(Val::Word(w, value.cast_unsigned())))
        }
        HirExprKind::LitChar(c) => {
            CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W32, (*c) as u64)))
        }
        HirExprKind::LitStr(_) => CoreExpr::Val(CoreOpnd::Lit(Val::Unit)),
        HirExprKind::Local(lid) => {
            match hir.get_local(*lid) {
                Option::Some(loc) => {
                    if loc.is_result_binder {
                        return CoreExpr::Result(lid.index());
                    }
                }
                Option::None => {}
            }
            match env.lookup(*lid) {
                Option::Some(slot) => CoreExpr::Val(core_opnd_from_exec(&slot.opnd)),
                Option::None => {
                    let mut gi = env.ghost_exprs.len();
                    while gi > 0usize decreases gi {
                        gi -= 1usize;
                        if env.ghost_exprs[gi].0 == *lid {
                            return env.ghost_exprs[gi].1.clone();
                        }
                    }
                    CoreExpr::Val(CoreOpnd::Param(lid.index()))
                }
            }
        }
        HirExprKind::Old(lid) => match env.lookup(*lid) {
            Option::Some(slot) => match slot.opnd {
                Opnd::Param(k) => CoreExpr::Old(k),
                _ => CoreExpr::Old(lid.index()),
            },
            Option::None => CoreExpr::Old(lid.index()),
        },
        HirExprKind::ItemRef { item, ty_args: _ } => {
            let eref = ext_ref_for_hir_item(hir, *item);
            if ((*item).index() as usize) < hir.items.len() {
                sink.register_ext_name(eref.raw(), format_item_path_core(hir, *item));
            }
            CoreExpr::Call(eref, Vec::new())
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag: _ } => {
            let lhs_e = if (lhs.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *lhs, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            let rhs_e = if (rhs.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *rhs, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            let mut word_w: W = W::W64;
            let mut is_signed_int = false;
            let lhs_is_var = (lhs.index() as usize) < hir.exprs.len() && match &hir.expr(*lhs).kind {
                HirExprKind::Local(_) | HirExprKind::Old(_) => true,
                _ => false,
            };
            let rhs_is_var = (rhs.index() as usize) < hir.exprs.len() && match &hir.expr(*rhs).kind {
                HirExprKind::Local(_) | HirExprKind::Old(_) => true,
                _ => false,
            };
            if (lhs.index() as usize) < hir.exprs.len() {
                let lty = hir.expr(*lhs).ty;
                if (lty.index() as usize) < hir.types.len() {
                    if let HirType::Int(k) = hir.ty(lty) {
                        match int_kind_to_core(*k) {
                            Option::Some((sg, w)) => {
                                word_w = w;
                                if sg == Sg::S { is_signed_int = true; }
                            }
                            Option::None => {
                                if *k == IntKind::Int && lhs_is_var { is_signed_int = true; }
                            }
                        }
                    }
                }
            }
            if (rhs.index() as usize) < hir.exprs.len() {
                let rty = hir.expr(*rhs).ty;
                if (rty.index() as usize) < hir.types.len() {
                    if let HirType::Int(k) = hir.ty(rty) {
                        match int_kind_to_core(*k) {
                            Option::Some((sg, w)) => {
                                if sg == Sg::S {
                                    is_signed_int = true;
                                    word_w = w;
                                }
                            }
                            Option::None => {
                                if *k == IntKind::Int && rhs_is_var { is_signed_int = true; }
                            }
                        }
                    }
                }
            }
            let op_sg = if is_signed_int { Sg::S } else { Sg::U };
            match *op {
                HirBinOp::Add => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Chk(Bin::Add, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::IntAdd, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Sub => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Chk(Bin::Sub, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::IntSub, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Mul => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Chk(Bin::Mul, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::IntMul, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Div => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Chk(Bin::TDiv, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::IntTDiv, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Rem => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Chk(Bin::TRem, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::IntTMod, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Eq => CoreExpr::Op(SpecOp::Eq, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Ne => CoreExpr::Op(SpecOp::Ne, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Lt => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Cmp(CmpRel::Lt, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::Lt, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Le => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Cmp(CmpRel::Le, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::Le, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Gt => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Cmp(CmpRel::Lt, Sg::S, word_w)), Vec::from([rhs_e, lhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::Lt, Vec::from([rhs_e, lhs_e]))
                },
                HirBinOp::Ge => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Cmp(CmpRel::Le, Sg::S, word_w)), Vec::from([rhs_e, lhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::Le, Vec::from([rhs_e, lhs_e]))
                },
                HirBinOp::And => CoreExpr::Op(SpecOp::And, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Or => CoreExpr::Op(SpecOp::Or, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Implies => CoreExpr::Op(SpecOp::Implies, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Iff => CoreExpr::Op(SpecOp::Iff, Vec::from([lhs_e, rhs_e])),
                HirBinOp::BitAnd => CoreExpr::Op(
                    SpecOp::WordOp(CoreOp::Wrap(Bin::And, word_w, PrimKey::Bitwise(Bin::And, word_w))),
                    Vec::from([lhs_e, rhs_e]),
                ),
                HirBinOp::BitOr => CoreExpr::Op(
                    SpecOp::WordOp(CoreOp::Wrap(Bin::Or, word_w, PrimKey::Bitwise(Bin::Or, word_w))),
                    Vec::from([lhs_e, rhs_e]),
                ),
                HirBinOp::BitXor => CoreExpr::Op(
                    SpecOp::WordOp(CoreOp::Wrap(Bin::Xor, word_w, PrimKey::Bitwise(Bin::Xor, word_w))),
                    Vec::from([lhs_e, rhs_e]),
                ),
                HirBinOp::Shl => CoreExpr::Op(
                    SpecOp::WordOp(CoreOp::Wrap(Bin::Shl, word_w, PrimKey::ArithWrap(Bin::Shl, op_sg, word_w))),
                    Vec::from([lhs_e, rhs_e]),
                ),
                HirBinOp::Shr => CoreExpr::Op(
                    SpecOp::WordOp(CoreOp::Wrap(Bin::Shr, word_w, PrimKey::ArithWrap(Bin::Shr, op_sg, word_w))),
                    Vec::from([lhs_e, rhs_e]),
                ),
                HirBinOp::Append => {
                    let raw_app = FxHasher::new().write(b"Seq::append").finish();
                    sink.register_ext_name(raw_app, String::from_str("Seq::append"));
                    CoreExpr::Call(ExtRef::from_raw(raw_app), Vec::from([lhs_e, rhs_e]))
                }
            }
        }
        HirExprKind::Unary { op, operand, surf_tag: _ } => {
            let inner = if (operand.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *operand, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            match *op {
                HirUnOp::Neg => CoreExpr::Op(SpecOp::IntNeg, Vec::from([inner])),
                HirUnOp::Not => CoreExpr::Op(SpecOp::Not, Vec::from([inner])),
                HirUnOp::Deref | HirUnOp::Ref | HirUnOp::MutRef => inner,
            }
        }
        HirExprKind::Call { callee, ty_args: _, args, has_token_index_arg: _ } => {
            let mut lowered_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                let arg_id = args[i].0;
                if (arg_id.index() as usize) < hir.exprs.len() {
                    lowered_args.push(lower_spec_expr_bounded(hir, arg_id, env, sink, fuel - 1u32));
                }
            }
            let eref = ext_ref_for_hir_item(hir, *callee);
            if ((*callee).index() as usize) < hir.items.len() {
                sink.register_ext_name(eref.raw(), format_item_path_core(hir, *callee));
            }
            CoreExpr::Call(eref, lowered_args)
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if (callee_expr.index() as usize) < hir.exprs.len() {
                if let HirExprKind::Field { base, field_name, .. } = &hir.expr(*callee_expr).kind {
                    if let Option::Some(fn_nm) = field_name {
                        let mut mname = String::new();
                        format_name_core(fn_nm, &mut mname);
                        let ms = mname.as_str();
                        let base_is_empty_tuple = (base.index() as usize) < hir.exprs.len() && match &hir.expr(*base).kind {
                            HirExprKind::TupleLit(es) => es.len() == 0usize,
                            _ => false,
                        };
                        if !base_is_empty_tuple {
                            let base_e = if (base.index() as usize) < hir.exprs.len() {
                                lower_spec_expr_bounded(hir, *base, env, sink, fuel - 1u32)
                            } else {
                                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
                            };
                            if ms == "len" && args.len() == 1usize {
                                return CoreExpr::Op(SpecOp::WordOp(CoreOp::Len), Vec::from([base_e]));
                            }
                            if (ms == "as_slice" || ms == "view" || ms == "cast_unsigned" || ms == "cast_signed") && args.len() == 1usize {
                                return base_e;
                            }
                            if ms == "is_empty" && args.len() == 1usize {
                                let len_e = CoreExpr::Op(SpecOp::WordOp(CoreOp::Len), Vec::from([base_e]));
                                return CoreExpr::Op(SpecOp::Eq, Vec::from([len_e, CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, 0u64)))]));
                            }
                            if ms == "index_at" && args.len() >= 2usize {
                                let idx_id = args[1usize].0;
                                let idx_e = if (idx_id.index() as usize) < hir.exprs.len() {
                                    lower_spec_expr_bounded(hir, idx_id, env, sink, fuel - 1u32)
                                } else {
                                    CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, 0u64)))
                                };
                                return CoreExpr::Op(SpecOp::WordOp(CoreOp::Index), Vec::from([base_e, idx_e]));
                            }
                            if (ms == "wrapping_add" || ms == "wrapping_sub" || ms == "wrapping_mul") && args.len() == 2usize {
                                let rhs_id = args[1usize].0;
                                let rhs_e = if (rhs_id.index() as usize) < hir.exprs.len() {
                                    lower_spec_expr_bounded(hir, rhs_id, env, sink, fuel - 1u32)
                                } else {
                                    CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, 0u64)))
                                };
                                let (wrap_sg, word_w) = if (base.index() as usize) < hir.exprs.len() {
                                    match hir.ty(hir.expr(*base).ty) {
                                        HirType::Int(k) => match int_kind_to_core(*k) {
                                            Option::Some((sg, w)) => (sg, w),
                                            Option::None => (Sg::U, W::W64),
                                        },
                                        _ => (Sg::U, W::W64),
                                    }
                                } else { (Sg::U, W::W64) };
                                let bin = if ms == "wrapping_add" { Bin::Add } else if ms == "wrapping_sub" { Bin::Sub } else { Bin::Mul };
                                return CoreExpr::Op(
                                    SpecOp::WordOp(CoreOp::Wrap(bin, word_w, PrimKey::ArithWrap(bin, wrap_sg, word_w))),
                                    Vec::from([base_e, rhs_e]),
                                );
                            }
                        }
                        let h = hash_name_u64(fn_nm);
                        sink.register_ext_name(h, mname);
                        let mut lowered_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
                        for ai in 0usize..args.len() {
                            let arg_id = args[ai].0;
                            if (arg_id.index() as usize) < hir.exprs.len() {
                                lowered_args.push(lower_spec_expr_bounded(hir, arg_id, env, sink, fuel - 1u32));
                            }
                        }
                        return CoreExpr::Call(ExtRef::from_raw(h), lowered_args);
                    }
                }
            }
            CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true)))
        }
        HirExprKind::Field { base, field_index, field_name, .. } => {
            let base_is_empty_tuple = (base.index() as usize) < hir.exprs.len() && match &hir.expr(*base).kind {
                HirExprKind::TupleLit(es) => es.len() == 0usize,
                _ => false,
            };
            if base_is_empty_tuple {
                if let Option::Some(fn_nm) = field_name {
                    let mut mname = String::new();
                    format_name_core(fn_nm, &mut mname);
                    let h = hash_name_u64(fn_nm);
                    sink.register_ext_name(h, mname);
                    return CoreExpr::Call(ExtRef::from_raw(h), Vec::new());
                }
            }
            let base_e = if (base.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *base, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            CoreExpr::Op(
                SpecOp::WordOp(CoreOp::Get(u32::truncate(*field_index))),
                Vec::from([base_e]),
            )
        }
        HirExprKind::Index { base, index } => {
            let base_e = if (base.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *base, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            let idx_e = if (index.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *index, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, 0u64)))
            };
            CoreExpr::Op(SpecOp::WordOp(CoreOp::Index), Vec::from([base_e, idx_e]))
        }
        HirExprKind::StructLit { item, fields } => {
            let mut cname = String::new();
            let mut start_f: usize = 0usize;
            if ((*item).index() as usize) < hir.items.len() {
                cname = format_item_path_core(hir, *item);
                if let HirItemKind::Enum { variants, .. } = &hir.item(*item).kind {
                    if fields.len() > 0usize {
                        let discr = fields[0usize].0;
                        start_f = 1usize;
                        if discr < variants.len() && (variants[discr].index() as usize) < hir.variants.len() {
                            cname.push_str("::");
                            format_name_core(&hir.variant(variants[discr]).name, &mut cname);
                        }
                    }
                }
            }
            let h = FxHasher::new().write(b"CoreCtor::").write(cname.as_bytes()).finish();
            sink.register_ext_name(h, cname);
            let mut lowered_args: Vec<CoreExpr> = Vec::with_capacity(fields.len());
            for fi in start_f..fields.len() {
                let fe = fields[fi].1;
                if (fe.index() as usize) < hir.exprs.len() {
                    lowered_args.push(lower_spec_expr_bounded(hir, fe, env, sink, fuel - 1u32));
                }
            }
            CoreExpr::Call(ExtRef::from_raw(h), lowered_args)
        }
        HirExprKind::Cast { expr: inner, target, .. } => {
            if (inner.index() as usize) < hir.exprs.len() {
                let ie = lower_spec_expr_bounded(hir, *inner, env, sink, fuel - 1u32);
                if (*target).index() < u32::truncate(hir.types.len()) {
                    let sty = hir.expr(*inner).ty;
                    if (sty.index() as usize) < hir.types.len() {
                        if let (HirType::Int(sk), HirType::Int(tk)) = (hir.ty(sty), hir.ty(*target)) {
                            if let (Option::Some((Sg::S, fw)), Option::Some((Sg::S, tw))) = (int_kind_to_core(*sk), int_kind_to_core(*tk)) {
                                if tw != fw {
                                    return CoreExpr::Op(SpecOp::WordOp(CoreOp::Widen(Sg::S, fw, tw)), Vec::from([ie]));
                                }
                            }
                        }
                    }
                }
                ie
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            }
        }
        HirExprKind::Narrow { expr: inner, .. }
        | HirExprKind::GhostBlock(inner) => {
            if (inner.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *inner, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            }
        }
        HirExprKind::Block { stmts, tail } => {
            let mut blk_env = env.clone_env();
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    if let HirStmtKind::Let { pat, init, .. } = &hir.stmt(sid).kind {
                        if (init.index() as usize) < hir.exprs.len() && (pat.index() as usize) < hir.pats.len() {
                            let iv = lower_spec_expr_bounded(hir, *init, &blk_env, sink, fuel - 1u32);
                            if let HirPatKind::Binding { local, .. } = &hir.pat(*pat).kind {
                                blk_env.ghost_exprs.push((*local, iv));
                            }
                        }
                    }
                }
            }
            match tail {
                Option::Some(t) => {
                    if (t.index() as usize) < hir.exprs.len() {
                        lower_spec_expr_bounded(hir, *t, &blk_env, sink, fuel - 1u32)
                    } else {
                        CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
                    }
                }
                Option::None => CoreExpr::Val(CoreOpnd::Lit(Val::Unit)),
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let c_e = if (cond.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *cond, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true)))
            };
            let t_e = if (then_branch.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *then_branch, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            let e_e = match else_branch {
                Option::Some(eb) => {
                    if (eb.index() as usize) < hir.exprs.len() {
                        lower_spec_expr_bounded(hir, *eb, env, sink, fuel - 1u32)
                    } else {
                        CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
                    }
                }
                Option::None => CoreExpr::Val(CoreOpnd::Lit(Val::Unit)),
            };
            CoreExpr::Op(SpecOp::WordOp(CoreOp::Select), Vec::from([c_e, t_e, e_e]))
        }
        HirExprKind::TupleLit(es) => {
            let mut args: Vec<CoreExpr> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                if (es[i].index() as usize) < hir.exprs.len() {
                    args.push(lower_spec_expr_bounded(hir, es[i], env, sink, fuel - 1u32));
                }
            }
            CoreExpr::Op(SpecOp::WordOp(CoreOp::Make(TyIx::new(0u32), 0u64)), args)
        }
        HirExprKind::Returns { call, expected, is_prop: _ } => {
            let call_e = if (call.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *call, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            let exp_e = if (expected.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *expected, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            CoreExpr::Op(SpecOp::Eq, Vec::from([call_e, exp_e]))
        }
        HirExprKind::Match { scrutinee, arms } => {
            if arms.len() == 0usize || (scrutinee.index() as usize) >= hir.exprs.len() {
                return CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true)));
            }
            let scrut_e = lower_spec_expr_bounded(hir, *scrutinee, env, sink, fuel - 1u32);
            let tag_e = CoreExpr::Op(SpecOp::WordOp(CoreOp::Get(0u32)), Vec::from([scrut_e.clone()]));
            let mut acc_opt: Option<CoreExpr> = Option::None;
            let mut prev_keys: Vec<u64> = Vec::new();
            for ai in 0usize..arms.len() {
                let arm = &arms[ai];
                let mut arm_env = env.clone_env();
                let mut arm_key_opt: Option<u64> = Option::None;
                if (arm.pat.index() as usize) < hir.pats.len() {
                    match &hir.pat(arm.pat).kind {
                        HirPatKind::Variant { variant, fields, .. } => {
                            arm_key_opt = Option::Some(variant.0 as u64);
                            for fi in 0usize..fields.len() {
                                let f_expr = CoreExpr::Op(
                                    SpecOp::WordOp(CoreOp::Get(u32::truncate(fi + 1usize))),
                                    Vec::from([scrut_e.clone()]),
                                );
                                let fpat = fields[fi];
                                if (fpat.index() as usize) < hir.pats.len() {
                                    match &hir.pat(fpat).kind {
                                        HirPatKind::Binding { local, .. } => {
                                            arm_env.ghost_exprs.push((*local, f_expr));
                                        }
                                        HirPatKind::Struct { fields: sfs, .. } => {
                                            for sfi in 0usize..sfs.len() {
                                                let sf_idx = sfs[sfi].0;
                                                let sf_pat = sfs[sfi].1;
                                                if (sf_pat.index() as usize) < hir.pats.len() {
                                                    if let HirPatKind::Binding { local, .. } = &hir.pat(sf_pat).kind {
                                                        let sf_expr = CoreExpr::Op(
                                                            SpecOp::WordOp(CoreOp::Get(u32::truncate(sf_idx))),
                                                            Vec::from([f_expr.clone()]),
                                                        );
                                                        arm_env.ghost_exprs.push((*local, sf_expr));
                                                    }
                                                }
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                        HirPatKind::LitInt { value, .. } => {
                            arm_key_opt = Option::Some((*value).cast_unsigned());
                        }
                        HirPatKind::LitBool(b) => {
                            arm_key_opt = Option::Some(if *b { 1u64 } else { 0u64 });
                        }
                        HirPatKind::Binding { local, .. } => {
                            arm_env.ghost_exprs.push((*local, scrut_e.clone()));
                        }
                        _ => {}
                    }
                }
                let body_e = if (arm.body.index() as usize) < hir.exprs.len() {
                    lower_spec_expr_bounded(hir, arm.body, &arm_env, sink, fuel - 1u32)
                } else {
                    CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true)))
                };
                let is_last = ai + 1usize == arms.len();
                let arm_clause = if !is_last {
                    match arm_key_opt {
                        Option::Some(k) => {
                            prev_keys.push(k);
                            let cond_e = CoreExpr::Op(
                                SpecOp::Eq,
                                Vec::from([tag_e.clone(), CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, k)))]),
                            );
                            CoreExpr::Op(SpecOp::Implies, Vec::from([cond_e, body_e]))
                        }
                        Option::None => body_e,
                    }
                } else if prev_keys.len() > 0usize {
                    let mut cur_e = body_e;
                    let mut pi = prev_keys.len();
                    while pi > 0usize decreases pi {
                        pi -= 1usize;
                        let ne_i = CoreExpr::Op(
                            SpecOp::Ne,
                            Vec::from([tag_e.clone(), CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, prev_keys[pi])))]),
                        );
                        let prev_e = cur_e;
                        cur_e = CoreExpr::Op(SpecOp::Implies, Vec::from([ne_i, prev_e]));
                    }
                    cur_e
                } else {
                    body_e
                };
                acc_opt = match acc_opt {
                    Option::None => Option::Some(arm_clause),
                    Option::Some(prev) => Option::Some(CoreExpr::Op(SpecOp::And, Vec::from([prev, arm_clause]))),
                };
            }
            match acc_opt {
                Option::Some(res) => res,
                Option::None => CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true))),
            }
        }
        HirExprKind::Quant { is_forall, binders, body, is_bounded: _ } => {
            let mut q_env = env.clone_env();
            let mut b_slots: Vec<u32> = Vec::with_capacity(binders.len());
            let mut b_tys: Vec<HirTyId> = Vec::with_capacity(binders.len());
            let mut guards: Vec<CoreExpr> = Vec::new();
            for bi in 0usize..binders.len() {
                match &binders[bi] {
                    HirQuantBinder::Typed { pat, ty } => {
                        let qslot = 2000u32 + sink.next_qslot;
                        sink.next_qslot += 1u32;
                        b_slots.push(qslot);
                        b_tys.push(*ty);
                        if (pat.index() as usize) < hir.pats.len() {
                            if let HirPatKind::Binding { local, .. } = &hir.pat(*pat).kind {
                                q_env.ghost_exprs.push((*local, CoreExpr::Val(CoreOpnd::Param(qslot))));
                            }
                        }
                    }
                    HirQuantBinder::Bounded { pat, domain, domain_is_finite: _ } => {
                        let qslot = 2000u32 + sink.next_qslot;
                        sink.next_qslot += 1u32;
                        b_slots.push(qslot);
                        let pty = if (pat.index() as usize) < hir.pats.len() { hir.pat(*pat).ty } else { HirTyId(0u32) };
                        b_tys.push(pty);
                        let qvar_e = CoreExpr::Val(CoreOpnd::Param(qslot));
                        if (pat.index() as usize) < hir.pats.len() {
                            if let HirPatKind::Binding { local, .. } = &hir.pat(*pat).kind {
                                q_env.ghost_exprs.push((*local, qvar_e.clone()));
                            }
                        }
                        if (domain.index() as usize) < hir.exprs.len() {
                            if let HirExprKind::Slice { lo, hi, inclusive, .. } = &hir.expr(*domain).kind {
                                if let Option::Some(le) = lo {
                                    if (le.index() as usize) < hir.exprs.len() {
                                        let lo_e = lower_spec_expr_bounded(hir, *le, env, sink, fuel - 1u32);
                                        let is_lit_zero = match &lo_e {
                                            CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, 0u64))) => true,
                                            _ => false,
                                        };
                                        if !is_lit_zero {
                                            guards.push(CoreExpr::Op(SpecOp::Le, Vec::from([lo_e, qvar_e.clone()])));
                                        }
                                    }
                                }
                                if let Option::Some(he) = hi {
                                    if (he.index() as usize) < hir.exprs.len() {
                                        let hi_e = lower_spec_expr_bounded(hir, *he, env, sink, fuel - 1u32);
                                        let cmp_op = if *inclusive { SpecOp::Le } else { SpecOp::Lt };
                                        guards.push(CoreExpr::Op(cmp_op, Vec::from([qvar_e, hi_e])));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut body_e = if (body.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *body, &q_env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true)))
            };
            if guards.len() > 0usize {
                let mut gi = guards.len();
                let mut g_all = guards[gi - 1usize].clone();
                gi -= 1usize;
                while gi > 0usize decreases gi {
                    gi -= 1usize;
                    let prev_g = g_all;
                    g_all = CoreExpr::Op(SpecOp::And, Vec::from([guards[gi].clone(), prev_g]));
                }
                let prev_b = body_e;
                body_e = if *is_forall {
                    CoreExpr::Op(SpecOp::Implies, Vec::from([g_all, prev_b]))
                } else {
                    CoreExpr::Op(SpecOp::And, Vec::from([g_all, prev_b]))
                };
            }
            let q_id = u32::truncate(sink.quant_metas.len());
            sink.quant_metas.push(CoreQuantMeta {
                q_id,
                is_forall: *is_forall,
                binder_slots: b_slots,
                binder_tys: b_tys,
            });
            CoreExpr::Call(ExtRef::from_raw(CORE_QUANT_EXT_BASE + (q_id as u64)), Vec::from([body_e]))
        }
        _ => CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true))),
    }
}

/// Lowers an HIR ghost specification expression `expr_id` into a Core₀ `CoreExpr` over point
/// operands (`CoreOpnd::Param`, `CoreOpnd::Res`, `CoreOpnd::Lit`), `Old(k)`, and `Result(k)`.
pub fn lower_spec_expr(
    hir: &HirArena,
    expr_id: HirExprId,
    env: &BlockEnv,
) -> (expr: CoreExpr) with Diag + Alloc
    requires (expr_id.index() as usize) < hir.exprs.len()
    ensures true
{
    let mut dummy = CoreSpecSink::new();
    lower_spec_expr_bounded(hir, expr_id, env, &mut dummy, 256u32)
}

/// Lowers an HIR ghost specification expression into `CoreExpr`, preserving typed quantifiers
/// and external symbol names in `sink`.
pub fn lower_spec_expr_with_sink(
    hir: &HirArena,
    expr_id: HirExprId,
    env: &BlockEnv,
    sink: &mut CoreSpecSink,
) -> CoreExpr with Diag + Alloc {
    if (expr_id.index() as usize) < hir.exprs.len() {
        lower_spec_expr_bounded(hir, expr_id, env, sink, 256u32)
    } else {
        CoreExpr::Val(CoreOpnd::Lit(Val::Bool(true)))
    }
}

/// Lowers a single HIR contract/invariant clause into a Core₀ `Clause` preserving its optional
/// label (`ClauseName`), `SpecSpan`, and typed quantifier metadata in `sink`.
fn lower_hir_clause_with_sink(
    hir: &HirArena,
    clause_id: HirClauseId,
    env: &BlockEnv,
    sink: &mut CoreSpecSink,
) -> Clause with Diag + Alloc {
    let c = hir.clause(clause_id);
    let name: Option<ClauseName> = match &c.label {
        Option::Some(lbl) => Option::Some(ClauseName::from_raw(hash_name_u64(lbl))),
        Option::None => Option::None,
    };
    let span = source_span_to_spec_span(c.span.copy());
    let expr = lower_spec_expr_with_sink(hir, c.expr, env, sink);
    Clause { name, span, expr }
}

/// Lowers a single HIR contract/invariant clause into a Core₀ `Clause` preserving its optional
/// label (`ClauseName`) and `SpecSpan` (never positional `#k` ordinals).
pub fn lower_hir_clause(
    hir: &HirArena,
    clause_id: HirClauseId,
    env: &BlockEnv,
) -> (clause: Clause) with Diag + Alloc
    requires (clause_id.index() as usize) < hir.clauses.len()
    ensures true
{
    let mut dummy = CoreSpecSink::new();
    lower_hir_clause_with_sink(hir, clause_id, env, &mut dummy)
}

/// Lowers `hir_ty` in `builder.ty_builder`, falling back to `TyShape::Unit` for erased types.
fn lower_or_unit_ty(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    hir_ty: HirTyId,
    mode: HirMode,
) -> TyIx with Diag + Alloc {
    if !ty_table_topological_exec_table(&builder.ty_builder.types) {
        return TyIx::new(0u32);
    }
    if (hir_ty.index() as usize) < hir.types.len() {
        let lin = if hir.is_ty_linear(hir_ty) {
            Linearity::Linear
        } else {
            Linearity::Discardable
        };
        match builder.ty_builder.lower_hir_ty(hir, hir_ty, mode, lin) {
            Option::Some(ix) => ix,
            Option::None => builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None),
        }
    } else {
        builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None)
    }
}

/// Runtime check verifying an entire `Radix<TyShape>` table is topologically ordered.
fn ty_table_topological_exec_table(types: &Radix<TyShape>) -> (ok: bool)
    ensures ok <==> ty_table_topological_spec(types.view())
{
    for i in 0usize..types.len() {
        if !ty_shape_topological_exec(i, &types.slots[i]) {
            return false;
        }
    }
    true
}

/// Binds an HIR pattern `pat_id` to `val_opnd` inside `builder.env`.
fn bind_irrefutable_pat_simple(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    pat_id: HirPatId,
    val_opnd: CoreOpndX,
    val_ty: TyIx,
    span: SourceSpan,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (pat_id.index() as usize) >= hir.pats.len() {
        return;
    }
    let pat = hir.pat(pat_id);
    match &pat.kind {
        HirPatKind::Wild | HirPatKind::Error => {}
        HirPatKind::Binding { local, is_mut: _, is_ghost: _, subpat } => {
            let is_lin = hir.is_ty_linear(pat.ty);
            let is_mut_p = if (pat.ty.index() as usize) < hir.types.len() {
                hir.ty(pat.ty).is_mut_ref()
            } else {
                false
            };
            builder.env.bind(*local, val_opnd.clone(), val_ty, is_lin, is_mut_p);
            match subpat {
                Option::Some(sp) => {
                    bind_irrefutable_pat_simple(hir, builder, *sp, val_opnd, val_ty, span, fuel - 1u32);
                }
                Option::None => {}
            }
        }
        HirPatKind::Tuple(subpats) => {
            let is_agg = match builder.ty_builder.types.get(val_ty.index() as usize) {
                Option::Some(TyShape::Agg(_)) => true,
                _ => false,
            };
            for i in 0usize..subpats.len() {
                let sp = subpats[i];
                if (sp.index() as usize) < hir.pats.len() {
                    let agg_ft: Option<TyIx> = match builder.ty_builder.types.get(val_ty.index() as usize) {
                        Option::Some(TyShape::Agg(fs)) => match fs.get(i as u64) {
                            Option::Some(ft) => Option::Some(*ft),
                            Option::None => Option::None,
                        },
                        _ => Option::None,
                    };
                    let sub_ty = match agg_ft {
                        Option::Some(ft) => ft,
                        Option::None => lower_or_unit_ty(hir, builder, hir.pat(sp).ty, hir.pat(sp).mode),
                    };
                    if is_agg {
                        let get_tag = tag_structural_op(CoreOp::Get(u32::truncate(i)));
                        ensure_tree_sorted(&mut builder.sites);
                        let outs = builder.emit_op(get_tag, Vec::from([val_opnd.clone()]), Vec::from([sub_ty]), span);
                        bind_irrefutable_pat_simple(hir, builder, sp, outs[0usize].clone(), sub_ty, span, fuel - 1u32);
                    } else {
                        bind_irrefutable_pat_simple(hir, builder, sp, val_opnd.clone(), val_ty, span, fuel - 1u32);
                    }
                }
            }
        }
        HirPatKind::Struct { item: _, fields, has_rest: _ } => {
            let is_agg = match builder.ty_builder.types.get(val_ty.index() as usize) {
                Option::Some(TyShape::Agg(_)) => true,
                _ => false,
            };
            for i in 0usize..fields.len() {
                let (f_idx, sp) = fields[i];
                if (sp.index() as usize) < hir.pats.len() {
                    let agg_ft: Option<TyIx> = match builder.ty_builder.types.get(val_ty.index() as usize) {
                        Option::Some(TyShape::Agg(fs)) => match fs.get(f_idx as u64) {
                            Option::Some(ft) => Option::Some(*ft),
                            Option::None => Option::None,
                        },
                        _ => Option::None,
                    };
                    let sub_ty = match agg_ft {
                        Option::Some(ft) => ft,
                        Option::None => lower_or_unit_ty(hir, builder, hir.pat(sp).ty, hir.pat(sp).mode),
                    };
                    if is_agg {
                        let get_tag = tag_structural_op(CoreOp::Get(u32::truncate(f_idx)));
                        ensure_tree_sorted(&mut builder.sites);
                        let outs = builder.emit_op(get_tag, Vec::from([val_opnd.clone()]), Vec::from([sub_ty]), span);
                        bind_irrefutable_pat_simple(hir, builder, sp, outs[0usize].clone(), sub_ty, span, fuel - 1u32);
                    } else {
                        bind_irrefutable_pat_simple(hir, builder, sp, val_opnd.clone(), val_ty, span, fuel - 1u32);
                    }
                }
            }
        }
        HirPatKind::Variant { item, variant, fields } => {
            let is_agg = match builder.ty_builder.types.get(val_ty.index() as usize) {
                Option::Some(TyShape::Agg(_)) => true,
                _ => false,
            };
            let mut var_fields: Vec<HirFieldId> = Vec::new();
            if ((*item).index() as usize) < hir.items.len() {
                if let HirItemKind::Enum { variants, .. } = &hir.item(*item).kind {
                    if (variant.0 as usize) < variants.len() {
                        let vid = variants[variant.0 as usize];
                        if (vid.index() as usize) < hir.variants.len() {
                            var_fields = hir.variant(vid).fields.clone();
                        }
                    }
                }
            }
            for i in 0usize..fields.len() {
                let sp = fields[i];
                if (sp.index() as usize) < hir.pats.len() {
                    let f_idx = i + 1usize;
                    let mut sub_ty: TyIx = TyIx::new(0u32);
                    let mut has_sub_ty = false;
                    let pat_hty = hir.pat(sp).ty;
                    if (pat_hty.index() as usize) < hir.types.len() {
                        let is_err_ty = match hir.ty(pat_hty) {
                            HirType::Error => true,
                            _ => false,
                        };
                        if !is_err_ty {
                            if let Option::Some(ft) = builder.ty_builder.lower_hir_ty(hir, pat_hty, hir.pat(sp).mode, Linearity::Discardable) {
                                sub_ty = ft;
                                has_sub_ty = true;
                            }
                        }
                    }
                    if !has_sub_ty && i < var_fields.len() && (var_fields[i].index() as usize) < hir.fields.len() {
                        let vf = hir.field(var_fields[i]);
                        if (vf.ty.index() as usize) < hir.types.len() {
                            if let Option::Some(ft) = builder.ty_builder.lower_hir_ty(hir, vf.ty, vf.mode, vf.linearity) {
                                sub_ty = ft;
                                has_sub_ty = true;
                            }
                        }
                    }
                    if !has_sub_ty {
                        if let Option::Some(TyShape::Agg(fs)) = builder.ty_builder.types.get(val_ty.index() as usize) {
                            if let Option::Some(ft) = fs.get(f_idx as u64) {
                                sub_ty = *ft;
                                has_sub_ty = true;
                            }
                        }
                    }
                    if !has_sub_ty {
                        sub_ty = lower_or_unit_ty(hir, builder, pat_hty, hir.pat(sp).mode);
                    }
                    if is_agg {
                        let get_tag = tag_structural_op(CoreOp::Get(u32::truncate(f_idx)));
                        ensure_tree_sorted(&mut builder.sites);
                        let outs = builder.emit_op(get_tag, Vec::from([val_opnd.clone()]), Vec::from([sub_ty]), span);
                        bind_irrefutable_pat_simple(hir, builder, sp, outs[0usize].clone(), sub_ty, span, fuel - 1u32);
                    } else {
                        bind_irrefutable_pat_simple(hir, builder, sp, val_opnd.clone(), val_ty, span, fuel - 1u32);
                    }
                }
            }
        }
        HirPatKind::Ref(inner) => {
            bind_irrefutable_pat_simple(hir, builder, *inner, val_opnd, val_ty, span, fuel - 1u32);
        }
        _ => {}
    }
}

fn cur_block_opnd_ty(builder: &mut CoreFunBuilder, opnd: &CoreOpndX) -> Option<TyIx> with Alloc {
    let cur = builder.current.raw() as usize;
    if cur >= builder.drafts.len() {
        return Option::None;
    }
    match opnd {
        Opnd::Param(k) => {
            let d = &builder.drafts[cur];
            let idx = *k as usize;
            if idx < d.params.len() { Option::Some(d.params[idx]) } else { Option::None }
        }
        Opnd::Res(r) => {
            let d = &builder.drafts[cur];
            let target = *r as usize;
            let mut cursor: usize = 0usize;
            for ii in 0usize..d.body.len() {
                let rtys = &d.body[ii].1;
                if target < cursor + rtys.len() {
                    return Option::Some(rtys[target - cursor]);
                }
                cursor += rtys.len();
            }
            Option::None
        }
        Opnd::Lit(Val::Bool(_)) => {
            if ty_table_topological_exec_table(&builder.ty_builder.types) {
                Option::Some(builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None))
            } else {
                Option::None
            }
        }
        Opnd::Lit(Val::Word(w, _)) => {
            if ty_table_topological_exec_table(&builder.ty_builder.types) {
                Option::Some(builder.ty_builder.intern_shape(TyShape::Word(*w), false, Option::None))
            } else {
                Option::None
            }
        }
        Opnd::Lit(Val::Unit) => {
            if ty_table_topological_exec_table(&builder.ty_builder.types) {
                Option::Some(builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None))
            } else {
                Option::None
            }
        }
        Opnd::Lit(_) => Option::None,
    }
}

fn opnd_word_width(builder: &mut CoreFunBuilder, opnd: &CoreOpndX) -> Option<W> with Alloc {
    match opnd {
        Opnd::Lit(Val::Word(w, _)) => Option::Some(*w),
        _ => match cur_block_opnd_ty(builder, opnd) {
            Option::Some(tix) => match builder.ty_builder.types.get(tix.index() as usize) {
                Option::Some(TyShape::Word(w)) => Option::Some(*w),
                _ => Option::None,
            },
            Option::None => Option::None,
        },
    }
}

fn coerce_opnd_to_word_w(builder: &mut CoreFunBuilder, opnd: CoreOpndX, w: W, span: SourceSpan) -> CoreOpndX with Alloc {
    match &opnd {
        Opnd::Lit(Val::Word(lw, v)) => {
            if *lw == w { return opnd; }
            return Opnd::Lit(Val::Word(w, *v));
        }
        _ => {}
    }
    if let Option::Some(ow) = opnd_word_width(builder, &opnd) {
        if ow == w { return opnd; }
        let dst_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
            builder.ty_builder.intern_shape(TyShape::Word(w), false, Option::None)
        } else {
            TyIx::new(0u32)
        };
        ensure_tree_sorted(&mut builder.sites);
        if ow.bytes() < w.bytes() {
            let outs = builder.emit_op(tag_structural_op(CoreOp::Widen(Sg::U, ow, w)), Vec::from([opnd]), Vec::from([dst_ty]), span);
            return outs[0usize].clone();
        } else {
            let outs = builder.emit_op(tag_structural_op(CoreOp::Trunc(ow, w, PrimKey::Trunc(ow, w))), Vec::from([opnd]), Vec::from([dst_ty]), span);
            return outs[0usize].clone();
        }
    }
    opnd
}

/// Extracts the root `HirLocalId` of an lvalue expression (peeling fields, indices, and refs).
fn extract_root_hir_local(hir: &HirArena, eid: HirExprId, fuel: u32) -> Option<HirLocalId>
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Local(lid) => Option::Some(*lid),
        HirExprKind::Field { base, .. } => {
            extract_root_hir_local(hir, *base, fuel - 1u32)
        }
        HirExprKind::Index { base, .. } => {
            extract_root_hir_local(hir, *base, fuel - 1u32)
        }
        HirExprKind::Unary { op: HirUnOp::Deref | HirUnOp::Ref | HirUnOp::MutRef, operand, .. } => {
            extract_root_hir_local(hir, *operand, fuel - 1u32)
        }
        _ => Option::None,
    }
}

/// Emits a `CoreOp::Select(true, cur, cur)` havoc boundary for a `&mut`-borrowed local so neither
/// the verifier nor downstream passes can assume pre-mutation values survive across `&mut`.
fn emit_mut_havoc_local(
    builder: &mut CoreFunBuilder,
    lid: HirLocalId,
    keeps_len: bool,
    span: SourceSpan,
) with Diag + Alloc {
    let slot_info: Option<(CoreOpndX, TyIx, bool, bool)> = match builder.env.lookup(lid) {
        Option::Some(s) => Option::Some((s.opnd.clone(), s.ty, s.is_linear, s.is_mut_param)),
        Option::None => Option::None,
    };
    if let Option::Some((cur_opnd, cur_ty, is_lin, is_mp)) = slot_info {
        let cur_b = builder.current.raw() as usize;
        let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
        let pt = Pt::new(builder.current.raw(), at);
        ensure_tree_sorted(&mut builder.sites);
        let outs = builder.emit_op(
            tag_structural_op(CoreOp::Select),
            Vec::from([Opnd::Lit(Val::Bool(true)), cur_opnd.clone(), cur_opnd]),
            Vec::from([cur_ty]),
            span,
        );
        builder.mut_havoc_pts.push((pt, keeps_len));
        builder.env.bind(lid, outs[0usize].clone(), cur_ty, is_lin, is_mp);
    }
}

fn lookup_mut_alias(
    builder: &CoreFunBuilder,
    lid: HirLocalId,
) -> Option<(HirLocalId, Vec<usize>)> with Alloc {
    let mut i = builder.mut_aliases.len();
    while i > 0usize decreases i {
        i -= 1usize;
        if builder.mut_aliases[i].0 == lid {
            return Option::Some((builder.mut_aliases[i].1, builder.mut_aliases[i].2.clone()));
        }
    }
    Option::None
}

fn extract_mut_alias_target(
    hir: &HirArena,
    builder: &CoreFunBuilder,
    eid: HirExprId,
    fuel: u32,
) -> Option<(HirLocalId, Vec<usize>)> with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Local(lid) => match lookup_mut_alias(builder, *lid) {
            Option::Some((root, path)) => Option::Some((root, path)),
            Option::None => Option::Some((*lid, Vec::new())),
        },
        HirExprKind::Unary { op: HirUnOp::Deref | HirUnOp::MutRef, operand, .. } => {
            extract_mut_alias_target(hir, builder, *operand, fuel - 1u32)
        }
        HirExprKind::Field { base, field_index, .. } => {
            if let Option::Some((root, mut path)) = extract_mut_alias_target(hir, builder, *base, fuel - 1u32) {
                path.push(*field_index);
                Option::Some((root, path))
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

fn read_local_field_path(
    builder: &mut CoreFunBuilder,
    root_lid: HirLocalId,
    path: &[usize],
    span: SourceSpan,
) -> CoreOpndX with Diag + Alloc {
    let mut cur: CoreOpndX = match builder.env.lookup(root_lid) {
        Option::Some(slot) => slot.opnd.clone(),
        Option::None => Opnd::Param(root_lid.index()),
    };
    for pi in 0usize..path.len() {
        let fidx = path[pi];
        let fld_ty = match cur_block_opnd_ty(builder, &cur) {
            Option::Some(btix) => match builder.ty_builder.types.get(btix.index() as usize) {
                Option::Some(TyShape::Agg(fs)) => match fs.get(fidx) {
                    Option::Some(ft) => *ft,
                    Option::None => btix,
                },
                _ => btix,
            },
            Option::None => TyIx::new(0u32),
        };
        ensure_tree_sorted(&mut builder.sites);
        let outs = builder.emit_op(tag_structural_op(CoreOp::Get(u32::truncate(fidx))), Vec::from([cur]), Vec::from([fld_ty]), span.copy());
        cur = outs[0usize].clone();
    }
    cur
}

fn write_local_field_path(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    root_lid: HirLocalId,
    path: &[usize],
    val: CoreOpndX,
    span: SourceSpan,
) with Diag + Alloc {
    if path.is_empty() {
        let (lty, is_lin, is_mp) = match builder.env.lookup(root_lid) {
            Option::Some(s) => (s.ty, s.is_linear, s.is_mut_param),
            Option::None => {
                let fall_ty = match cur_block_opnd_ty(builder, &val) {
                    Option::Some(t) => t,
                    Option::None => TyIx::new(0u32),
                };
                (fall_ty, false, false)
            }
        };
        let eff_ty = match cur_block_opnd_ty(builder, &val) {
            Option::Some(vt) => {
                let vw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), vt, 16u32);
                let lw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), lty, 16u32);
                if vw > lw { vt } else { lty }
            }
            Option::None => lty,
        };
        builder.env.bind(root_lid, val, eff_ty, is_lin, is_mp);
        return;
    }
    // Load prefix chain `v_0 = root`, `v_1 = v_0.f0`, ..., then rebuild bottom-up with `SetField`.
    let mut bases: Vec<(CoreOpndX, TyIx)> = Vec::with_capacity(path.len());
    let mut cur: CoreOpndX = match builder.env.lookup(root_lid) {
        Option::Some(slot) => slot.opnd.clone(),
        Option::None => Opnd::Param(root_lid.index()),
    };
    let mut cur_ty: TyIx = match builder.env.lookup(root_lid) {
        Option::Some(slot) => slot.ty,
        Option::None => TyIx::new(0u32),
    };
    for pi in 0usize..path.len() {
        bases.push((cur.clone(), cur_ty));
        if pi + 1usize < path.len() {
            let fidx = path[pi];
            let next_ty = match builder.ty_builder.types.get(cur_ty.index() as usize) {
                Option::Some(TyShape::Agg(fs)) => match fs.get(fidx) {
                    Option::Some(ft) => *ft,
                    Option::None => cur_ty,
                },
                _ => cur_ty,
            };
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(tag_structural_op(CoreOp::Get(u32::truncate(fidx))), Vec::from([cur]), Vec::from([next_ty]), span.copy());
            cur = outs[0usize].clone();
            cur_ty = next_ty;
        }
    }
    let mut new_v = val;
    let mut pi = path.len();
    while pi > 0usize decreases pi {
        pi -= 1usize;
        let (base_v, base_ty) = (bases[pi].0.clone(), bases[pi].1);
        ensure_tree_sorted(&mut builder.sites);
        let outs = builder.emit_op(
            tag_structural_op(CoreOp::SetField(u32::truncate(path[pi]))),
            Vec::from([base_v, new_v]),
            Vec::from([base_ty]),
            span.copy(),
        );
        new_v = outs[0usize].clone();
    }
    let _ = hir;
    let (lty, is_lin, is_mp) = match builder.env.lookup(root_lid) {
        Option::Some(s) => (s.ty, s.is_linear, s.is_mut_param),
        Option::None => (bases[0usize].1, false, false),
    };
    builder.env.bind(root_lid, new_v, lty, is_lin, is_mp);
}

fn assign_lvalue_place(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    lhs_id: HirExprId,
    final_val: CoreOpndX,
    loops: &mut Vec<ActiveLoopTarget>,
    fuel: u32,
    span: SourceSpan,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (lhs_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let lhs_expr = hir.expr(lhs_id);
    match &lhs_expr.kind {
        HirExprKind::Local(lid) => {
            if let Option::Some((root_lid, fpath)) = lookup_mut_alias(builder, *lid) {
                write_local_field_path(hir, builder, root_lid, fpath.as_slice(), final_val, span);
            } else {
                let lty = match cur_block_opnd_ty(builder, &final_val) {
                    Option::Some(vt) => vt,
                    Option::None => lower_or_unit_ty(hir, builder, lhs_expr.ty, lhs_expr.mode),
                };
                let is_lin = hir.is_ty_linear(lhs_expr.ty);
                let is_mut_p = match builder.env.lookup(*lid) {
                    Option::Some(s) => s.is_mut_param,
                    Option::None => false,
                };
                builder.env.bind(*lid, final_val, lty, is_lin, is_mut_p);
            }
        }
        HirExprKind::Unary { op: HirUnOp::Deref | HirUnOp::MutRef, operand, surf_tag: _ } => {
            assign_lvalue_place(hir, builder, *operand, final_val, loops, fuel - 1u32, span);
        }
        HirExprKind::Field { base, field_index, .. } => {
            if (base.index() as usize) < hir.exprs.len() {
                let base_e = hir.expr(*base);
                let base_v = elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32);
                let base_ty = match cur_block_opnd_ty(builder, &base_v) {
                    Option::Some(bt) => bt,
                    Option::None => lower_or_unit_ty(hir, builder, base_e.ty, base_e.mode),
                };
                ensure_tree_sorted(&mut builder.sites);
                let outs = builder.emit_op(
                    tag_structural_op(CoreOp::SetField(u32::truncate(*field_index))),
                    Vec::from([base_v, final_val]),
                    Vec::from([base_ty]),
                    span.copy(),
                );
                assign_lvalue_place(hir, builder, *base, outs[0usize].clone(), loops, fuel - 1u32, span);
            }
        }
        HirExprKind::Index { base, index } => {
            if (base.index() as usize) < hir.exprs.len() && (index.index() as usize) < hir.exprs.len() {
                let base_e = hir.expr(*base);
                let base_v = elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32);
                let base_ty = match cur_block_opnd_ty(builder, &base_v) {
                    Option::Some(bt) => bt,
                    Option::None => lower_or_unit_ty(hir, builder, base_e.ty, base_e.mode),
                };
                let idx_v = elab_hir_expr_bounded(hir, builder, *index, loops, fuel - 1u32);
                ensure_tree_sorted(&mut builder.sites);
                let outs = builder.emit_op(
                    tag_structural_op(CoreOp::Update),
                    Vec::from([base_v, idx_v, final_val]),
                    Vec::from([base_ty]),
                    span.copy(),
                );
                assign_lvalue_place(hir, builder, *base, outs[0usize].clone(), loops, fuel - 1u32, span);
            }
        }
        _ => {}
    }
}

/// Active loop target stack entry for `break` / `continue` lowering during Core₀ elaboration.
struct ActiveLoopTarget {
    loop_id: HirLoopId,
    head_blk: BlockId,
    exit_blk: BlockId,
    live_locals: Vec<HirLocalId>,
    exit_locals: Vec<HirLocalId>,
}

/// Elaborates one HIR expression into closed Core₀ instructions/blocks on `builder` (depth-bounded).
fn elab_hir_expr_bounded(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    expr_id: HirExprId,
    loops: &mut Vec<ActiveLoopTarget>,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    requires (expr_id.index() as usize) < hir.exprs.len()
    decreases fuel
{
    if fuel == 0u32 {
        return Opnd::Lit(Val::Unit);
    }
    let e = hir.expr(expr_id);
    let span = e.span.copy();
    let res_ty = lower_or_unit_ty(hir, builder, e.ty, e.mode);
    match &e.kind {
        HirExprKind::LitBool(b) => Opnd::Lit(Val::Bool(*b)),
        HirExprKind::LitInt { value, unsigned: _, suffixed: _ } => {
            let w: W = if (e.ty.index() as usize) < hir.types.len() {
                match hir.ty(e.ty) {
                    HirType::Int(k) => match int_kind_to_core(*k) {
                        Option::Some((_, width)) => width,
                        Option::None => W::W64,
                    },
                    _ => W::W64,
                }
            } else {
                W::W64
            };
            Opnd::Lit(Val::Word(w, value.cast_unsigned()))
        }
        HirExprKind::LitChar(c) => Opnd::Lit(Val::Word(W::W32, (*c) as u64)),
        HirExprKind::LitStr(s) => {
            let bytes = s.as_bytes();
            let mut vals: Vec<Val> = Vec::with_capacity(bytes.len());
            for i in 0usize..bytes.len() {
                vals.push(Val::Word(W::W8, bytes[i] as u64));
            }
            Opnd::Lit(Val::Arr(vals))
        }
        HirExprKind::Local(lid) => {
            if let Option::Some((root_lid, fpath)) = lookup_mut_alias(builder, *lid) {
                read_local_field_path(builder, root_lid, fpath.as_slice(), span)
            } else {
                match builder.env.lookup(*lid) {
                    Option::Some(slot) => slot.opnd.clone(),
                    Option::None => Opnd::Param(lid.index()),
                }
            }
        }
        HirExprKind::Old(lid) => match builder.env.lookup(*lid) {
            Option::Some(slot) => slot.opnd.clone(),
            Option::None => Opnd::Param(lid.index()),
        },
        HirExprKind::ItemRef { item, ty_args: _ } => {
            if ((*item).index() as usize) < hir.items.len() {
                let fid = fun_id_for_hir_item(hir, *item);
                match &hir.item(*item).kind {
                    HirItemKind::Fn { .. } => {
                        let tagged = tag_structural_op(CoreOp::FnRef(fid));
                        ensure_tree_sorted(&mut builder.sites);
                        let outs = builder.emit_op(tagged, Vec::new(), Vec::from([res_ty]), span);
                        outs[0usize].clone()
                    }
                    HirItemKind::Const { body: Option::Some(bid), .. } => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            let root = hir.body(*bid).root;
                            if (root.index() as usize) < hir.exprs.len() {
                                elab_hir_expr_bounded(hir, builder, root, loops, fuel - 1u32)
                            } else {
                                Opnd::Lit(Val::Unit)
                            }
                        } else {
                            Opnd::Lit(Val::Unit)
                        }
                    }
                    _ => Opnd::Lit(Val::Unit),
                }
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag } => {
            match *op {
                HirBinOp::And | HirBinOp::Or => {
                    let lhs_v = if (lhs.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *lhs, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Bool(false))
                    };
                    let entry_env = builder.env.clone_env();
                    let live_locals = entry_env.live_local_ids();
                    let live_tys = entry_env.live_param_types();
                    let live_args = entry_env.live_edge_args();
                    let bool_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                        builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                    } else {
                        res_ty
                    };
                    let join_tys = prepend_ty_ix(bool_ty, live_tys.as_slice());
                    let eval_rhs_blk = builder.fresh_block(live_tys.clone(), Option::None);
                    let short_blk = builder.fresh_block(live_tys, Option::None);
                    builder.short_circuit_blks.push(short_blk.raw());
                    let join_blk = builder.fresh_block(join_tys, Option::None);
                    let is_and = *op == HirBinOp::And;
                    if is_and {
                        builder.seal_branch(
                            lhs_v,
                            Edge::new(eval_rhs_blk.raw(), live_args.clone()),
                            Edge::new(short_blk.raw(), live_args),
                        );
                    } else {
                        builder.seal_branch(
                            lhs_v,
                            Edge::new(short_blk.raw(), live_args.clone()),
                            Edge::new(eval_rhs_blk.raw(), live_args),
                        );
                    }
                    builder.switch_to(short_blk);
                    builder.env = entry_env.clone_env();
                    builder.env.rebind_live_to_params(0u32);
                    let short_args = prepend_core_opnd(
                        Opnd::Lit(Val::Bool(!is_and)),
                        builder.env.live_edge_args_for(live_locals.as_slice()),
                    );
                    builder.seal_jump(join_blk, short_args);
                    builder.switch_to(eval_rhs_blk);
                    builder.env = entry_env.clone_env();
                    builder.env.rebind_live_to_params(0u32);
                    let rhs_v = if (rhs.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *rhs, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Bool(false))
                    };
                    let cur_rhs = builder.current.raw() as usize;
                    if cur_rhs < builder.drafts.len() && !builder.drafts[cur_rhs].is_sealed() {
                        let rhs_args = prepend_core_opnd(
                            rhs_v,
                            builder.env.live_edge_args_for(live_locals.as_slice()),
                        );
                        builder.seal_jump(join_blk, rhs_args);
                    }
                    builder.switch_to(join_blk);
                    builder.env = entry_env;
                    builder.env.rebind_live_to_params(1u32);
                    Opnd::Param(0u32)
                }
                _ => {
                    let lhs_raw = if (lhs.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *lhs, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Unit)
                    };
                    let lhs_ty_ix = match cur_block_opnd_ty(builder, &lhs_raw) {
                        Option::Some(t) => t,
                        Option::None => res_ty,
                    };
                    let tmp_lid = HirLocalId(0x7fff_0000u32 + (expr_id.index() & 0xffffu32));
                    let before_blk = builder.current;
                    builder.env.bind(tmp_lid, lhs_raw.clone(), lhs_ty_ix, false, false);
                    let rhs_v = if (rhs.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *rhs, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Unit)
                    };
                    let lhs_v = if builder.current.raw() != before_blk.raw() {
                        match builder.env.lookup(tmp_lid) {
                            Option::Some(slot) => slot.opnd.clone(),
                            Option::None => lhs_raw,
                        }
                    } else {
                        lhs_raw
                    };
                    builder.env.unbind(tmp_lid);
                    let mut op_ty_opt = if (lhs.index() as usize) < hir.exprs.len() {
                        let lty = hir.expr(*lhs).ty;
                        if (lty.index() as usize) < hir.types.len() {
                            hir_type_to_operand_ty(hir.ty(lty))
                        } else {
                            Option::None
                        }
                    } else {
                        Option::None
                    };
                    if op_ty_opt.is_none() && (rhs.index() as usize) < hir.exprs.len() {
                        let rty = hir.expr(*rhs).ty;
                        if (rty.index() as usize) < hir.types.len() {
                            op_ty_opt = hir_type_to_operand_ty(hir.ty(rty));
                        }
                    }
                    if op_ty_opt.is_none() {
                        let w_opt = match opnd_word_width(builder, &lhs_v) {
                            Option::Some(w) => Option::Some(w),
                            Option::None => opnd_word_width(builder, &rhs_v),
                        };
                        if let Option::Some(w) = w_opt {
                            op_ty_opt = Option::Some(match w {
                                W::W8 => OperandTy::U8,
                                W::W16 => OperandTy::U16,
                                W::W32 => OperandTy::U32,
                                W::W64 => OperandTy::U64,
                            });
                        }
                    }
                    match op_ty_opt {
                        Option::Some(op_ty) => {
                            let explicit = match surf_tag {
                                Option::Some(st) => Option::Some(copy_tcb_surf_tag(st)),
                                Option::None => Option::None,
                            };
                            match resolve_hir_binop(*op, &op_ty, explicit, span.copy()) {
                                Option::Some(resolved) => {
                                    let mut lv2 = lhs_v;
                                    let mut rv2 = rhs_v;
                                    match resolved.tagged.op {
                                        CoreOp::Chk(b, _, w) | CoreOp::Wrap(b, w, _) => {
                                            lv2 = coerce_opnd_to_word_w(builder, lv2, w, span.copy());
                                            if b != Bin::Shl && b != Bin::Shr {
                                                rv2 = coerce_opnd_to_word_w(builder, rv2, w, span.copy());
                                            }
                                        }
                                        CoreOp::Cmp(_, _, w) => {
                                            let is_bool_cmp = match op_ty { OperandTy::Bool => true, _ => false };
                                            if !is_bool_cmp {
                                                lv2 = coerce_opnd_to_word_w(builder, lv2, w, span.copy());
                                                rv2 = coerce_opnd_to_word_w(builder, rv2, w, span.copy());
                                            }
                                        }
                                        _ => {}
                                    }
                                    let args = if resolved.swap_operands {
                                        Vec::from([rv2, lv2])
                                    } else {
                                        Vec::from([lv2, rv2])
                                    };
                                    let out_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                        match resolved.tagged.op {
                                            CoreOp::Cmp(_, _, _) => builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None),
                                            CoreOp::Chk(_, _, w) | CoreOp::Wrap(_, w, _) => builder.ty_builder.intern_shape(TyShape::Word(w), false, Option::None),
                                            _ => res_ty,
                                        }
                                    } else {
                                        res_ty
                                    };
                                    ensure_tree_sorted(&mut builder.sites);
                                    let outs = builder.emit_op(resolved.tagged, args, Vec::from([out_ty]), span);
                                    outs[0usize].clone()
                                }
                                Option::None => Opnd::Lit(Val::Unit),
                            }
                        }
                        Option::None => {
                            if *op == HirBinOp::Eq || *op == HirBinOp::Ne {
                                let is_eq_op = *op == HirBinOp::Eq;
                                let tag_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                    builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None)
                                } else {
                                    res_ty
                                };
                                let bool_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                    builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                                } else {
                                    res_ty
                                };
                                let lhs_agg = match cur_block_opnd_ty(builder, &lhs_v) {
                                    Option::Some(tix) => match builder.ty_builder.types.get(tix.index() as usize) {
                                        Option::Some(TyShape::Agg(_)) => true,
                                        _ => false,
                                    },
                                    Option::None => false,
                                };
                                let rhs_agg = match cur_block_opnd_ty(builder, &rhs_v) {
                                    Option::Some(tix) => match builder.ty_builder.types.get(tix.index() as usize) {
                                        Option::Some(TyShape::Agg(_)) => true,
                                        _ => false,
                                    },
                                    Option::None => false,
                                };
                                let lv_cmp = if lhs_agg {
                                    ensure_tree_sorted(&mut builder.sites);
                                    let t1 = builder.emit_op(tag_structural_op(CoreOp::Tag), Vec::from([lhs_v]), Vec::from([tag_ty]), span.copy());
                                    t1[0usize].clone()
                                } else {
                                    lhs_v
                                };
                                let rv_cmp = if rhs_agg {
                                    ensure_tree_sorted(&mut builder.sites);
                                    let t2 = builder.emit_op(tag_structural_op(CoreOp::Tag), Vec::from([rhs_v]), Vec::from([tag_ty]), span.copy());
                                    t2[0usize].clone()
                                } else {
                                    rhs_v
                                };
                                ensure_tree_sorted(&mut builder.sites);
                                let outs = if is_eq_op {
                                    builder.emit_op(
                                        Tagged::new(CoreOp::Cmp(CmpRel::Eq, Sg::U, W::W64), SurfTag::OpCmp(CmpRel::Eq, Sg::U)),
                                        Vec::from([lv_cmp, rv_cmp]),
                                        Vec::from([bool_ty]),
                                        span,
                                    )
                                } else {
                                    builder.emit_op(
                                        Tagged::new(CoreOp::Cmp(CmpRel::Ne, Sg::U, W::W64), SurfTag::OpCmp(CmpRel::Ne, Sg::U)),
                                        Vec::from([lv_cmp, rv_cmp]),
                                        Vec::from([bool_ty]),
                                        span,
                                    )
                                };
                                outs[0usize].clone()
                            } else {
                                Opnd::Lit(Val::Unit)
                            }
                        }
                    }
                }
            }
        }
        HirExprKind::Unary { op, operand, surf_tag } => {
            let val = if (operand.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *operand, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            match *op {
                HirUnOp::Deref | HirUnOp::Ref => val,
                HirUnOp::MutRef => {
                    if let Option::Some(rlid) = extract_root_hir_local(hir, *operand, 16u32) {
                        emit_mut_havoc_local(builder, rlid, false, span);
                    }
                    val
                }
                HirUnOp::Neg | HirUnOp::Not => {
                    let mut op_ty_opt = if (operand.index() as usize) < hir.exprs.len() {
                        let oty = hir.expr(*operand).ty;
                        if (oty.index() as usize) < hir.types.len() {
                            hir_type_to_operand_ty(hir.ty(oty))
                        } else {
                            Option::None
                        }
                    } else {
                        Option::None
                    };
                    if let Option::Some(vtix) = cur_block_opnd_ty(builder, &val) {
                        match builder.ty_builder.types.get(vtix.index() as usize) {
                            Option::Some(TyShape::Bool) => { op_ty_opt = Option::Some(OperandTy::Bool); }
                            Option::Some(TyShape::Word(w)) => {
                                if op_ty_opt.is_none() {
                                    op_ty_opt = Option::Some(match *w {
                                        W::W8 => OperandTy::U8,
                                        W::W16 => OperandTy::U16,
                                        W::W32 => OperandTy::U32,
                                        W::W64 => OperandTy::U64,
                                    });
                                }
                            }
                            _ => {}
                        }
                    }
                    match op_ty_opt {
                        Option::Some(op_ty) => {
                            let explicit = match surf_tag {
                                Option::Some(st) => Option::Some(copy_tcb_surf_tag(st)),
                                Option::None => Option::None,
                            };
                            match resolve_hir_unop(*op, &op_ty, explicit, span) {
                            Option::Some(resolved) => {
                                let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                                match *op {
                                    HirUnOp::Neg => {
                                        let w: W = match resolved.tagged.op {
                                            CoreOp::Chk(_, _, width) => width,
                                            _ => W::W64,
                                        };
                                        args.push(Opnd::Lit(Val::Word(w, 0u64)));
                                        args.push(val);
                                    }
                                    _ => {
                                        args.push(val);
                                    }
                                }
                                ensure_tree_sorted(&mut builder.sites);
                                let u_out_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                    match resolved.tagged.op {
                                        CoreOp::BNot => builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None),
                                        CoreOp::Not(w) | CoreOp::Chk(_, _, w) => builder.ty_builder.intern_shape(TyShape::Word(w), false, Option::None),
                                        _ => res_ty,
                                    }
                                } else {
                                    res_ty
                                };
                                let outs = builder.emit_op(resolved.tagged, args, Vec::from([u_out_ty]), span);
                                outs[0usize].clone()
                            }
                            Option::None => val,
                        }
                        }
                        Option::None => val,
                    }
                }
            }
        }
        HirExprKind::Cast { expr: inner, target, lossless } => {
            let val = if (inner.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *inner, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let mut src_opt = if (inner.index() as usize) < hir.exprs.len() {
                let sty = hir.expr(*inner).ty;
                if (sty.index() as usize) < hir.types.len() {
                    hir_type_to_operand_ty(hir.ty(sty))
                } else {
                    Option::None
                }
            } else {
                Option::None
            };
            if let Option::Some(vw) = opnd_word_width(builder, &val) {
                let is_signed = match &src_opt {
                    Option::Some(OperandTy::I8) | Option::Some(OperandTy::I16)
                    | Option::Some(OperandTy::I32) | Option::Some(OperandTy::I64)
                    | Option::Some(OperandTy::Isize) => true,
                    _ => false,
                };
                src_opt = Option::Some(match (is_signed, vw) {
                    (false, W::W8) => OperandTy::U8,
                    (false, W::W16) => OperandTy::U16,
                    (false, W::W32) => OperandTy::U32,
                    (false, W::W64) => OperandTy::U64,
                    (true, W::W8) => OperandTy::I8,
                    (true, W::W16) => OperandTy::I16,
                    (true, W::W32) => OperandTy::I32,
                    (true, W::W64) => OperandTy::I64,
                });
            }
            let dst_opt = if (target.index() as usize) < hir.types.len() {
                hir_type_to_operand_ty(hir.ty(*target))
            } else {
                Option::None
            };
            if !(*lossless) {
                let sw = match opnd_word_width(builder, &val) {
                    Option::Some(w) => w,
                    Option::None => W::W64,
                };
                let dw = match &dst_opt {
                    Option::Some(OperandTy::U8) | Option::Some(OperandTy::I8) => W::W8,
                    Option::Some(OperandTy::U16) | Option::Some(OperandTy::I16) => W::W16,
                    Option::Some(OperandTy::U32) | Option::Some(OperandTy::I32) => W::W32,
                    _ => W::W64,
                };
                if sw == dw {
                    return val;
                }
                let out_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                    builder.ty_builder.intern_shape(TyShape::Word(dw), false, Option::None)
                } else {
                    res_ty
                };
                ensure_tree_sorted(&mut builder.sites);
                let mut outs: Vec<CoreOpndX> = Vec::new();
                if sw.bytes() > dw.bytes() {
                    outs = builder.emit_op(tag_structural_op(CoreOp::Trunc(sw, dw, PrimKey::Trunc(sw, dw))), Vec::from([val]), Vec::from([out_ty]), span);
                } else {
                    outs = builder.emit_op(tag_structural_op(CoreOp::Widen(Sg::U, sw, dw)), Vec::from([val]), Vec::from([out_ty]), span);
                }
                return outs[0usize].clone();
            }
            match (src_opt, dst_opt) {
                (Option::Some(src_ty), Option::Some(dst_ty)) => {
                    match resolve_hir_as_cast(&src_ty, &dst_ty, span) {
                        Option::Some(resolved) => {
                            let dw = match &dst_ty {
                                OperandTy::U8 | OperandTy::I8 => W::W8,
                                OperandTy::U16 | OperandTy::I16 => W::W16,
                                OperandTy::U32 | OperandTy::I32 => W::W32,
                                _ => W::W64,
                            };
                            let cast_out_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                builder.ty_builder.intern_shape(TyShape::Word(dw), false, Option::None)
                            } else {
                                res_ty
                            };
                            ensure_tree_sorted(&mut builder.sites);
                            let outs = builder.emit_op(resolved.tagged, Vec::from([val]), Vec::from([cast_out_ty]), span);
                            outs[0usize].clone()
                        }
                        Option::None => val,
                    }
                }
                _ => val,
            }
        }
        HirExprKind::Narrow { expr: inner, target } => {
            let val = if (inner.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *inner, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let mut src_opt = if (inner.index() as usize) < hir.exprs.len() {
                let sty = hir.expr(*inner).ty;
                if (sty.index() as usize) < hir.types.len() {
                    hir_type_to_operand_ty(hir.ty(sty))
                } else {
                    Option::None
                }
            } else {
                Option::None
            };
            if let Option::Some(vw) = opnd_word_width(builder, &val) {
                let is_signed = match &src_opt {
                    Option::Some(OperandTy::I8) | Option::Some(OperandTy::I16)
                    | Option::Some(OperandTy::I32) | Option::Some(OperandTy::I64)
                    | Option::Some(OperandTy::Isize) => true,
                    _ => false,
                };
                src_opt = Option::Some(match (is_signed, vw) {
                    (false, W::W8) => OperandTy::U8,
                    (false, W::W16) => OperandTy::U16,
                    (false, W::W32) => OperandTy::U32,
                    (false, W::W64) => OperandTy::U64,
                    (true, W::W8) => OperandTy::I8,
                    (true, W::W16) => OperandTy::I16,
                    (true, W::W32) => OperandTy::I32,
                    (true, W::W64) => OperandTy::I64,
                });
            }
            let dst_opt = if (target.index() as usize) < hir.types.len() {
                hir_type_to_operand_ty(hir.ty(*target))
            } else {
                Option::None
            };
            match (src_opt, dst_opt) {
                (Option::Some(src_ty), Option::Some(dst_ty)) => {
                    match resolve_hir_narrow(&src_ty, &dst_ty, span) {
                        Option::Some(resolved) => {
                            ensure_tree_sorted(&mut builder.sites);
                            let outs = builder.emit_op(resolved.tagged, Vec::from([val]), Vec::from([res_ty]), span);
                            outs[0usize].clone()
                        }
                        Option::None => val,
                    }
                }
                _ => val,
            }
        }
        HirExprKind::Call { callee, ty_args: _, args, has_token_index_arg: _ } => {
            let is_direct_exec_fn = (callee.index() as usize) < hir.items.len()
                && resolve_ext_op_binding(hir, *callee).is_none()
                && !item_is_extern_abi(hir, *callee);
            let mut callee_exec_is_mut: Vec<bool> = Vec::new();
            if is_direct_exec_fn {
                if let HirItemKind::Fn { params: cparams, .. } = &hir.item(*callee).kind {
                    for pi in 0usize..cparams.len() {
                        let pid = cparams[pi];
                        if (pid.index() as usize) < hir.locals.len() {
                            let loc = hir.local(pid);
                            if (loc.ty.index() as usize) < hir.types.len() {
                                let plin = if hir.is_ty_linear(loc.ty) { Linearity::Linear } else { Linearity::Discardable };
                                if classify_erasure(loc.mode, plin) != ErasureKind::EraseGhost {
                                    callee_exec_is_mut.push(hir.ty(loc.ty).is_mut_ref());
                                }
                            }
                        }
                    }
                }
            }
            let mut arg_opnds: Vec<CoreOpndX> = Vec::with_capacity(args.len());
            let mut direct_mut_args: Vec<(HirExprId, TyIx)> = Vec::new();
            let mut ghost_call_es: Vec<(usize, CoreExpr)> = Vec::new();
            for i in 0usize..args.len() {
                let (arg_id, is_ghost_arg) = args[i];
                if (arg_id.index() as usize) < hir.exprs.len() {
                    let arg_e = hir.expr(arg_id);
                    let arg_lin = if hir.is_ty_linear(arg_e.ty) {
                        Linearity::Linear
                    } else {
                        Linearity::Discardable
                    };
                    let arg_mode = if is_ghost_arg { HirMode::Ghost } else { arg_e.mode };
                    if classify_erasure(arg_mode, arg_lin) != ErasureKind::EraseGhost {
                        let exec_idx = arg_opnds.len();
                        let is_direct_mp = exec_idx < callee_exec_is_mut.len() && callee_exec_is_mut[exec_idx];
                        let eval_id = if is_direct_mp {
                            if let HirExprKind::Unary { op: HirUnOp::MutRef, operand, .. } = &arg_e.kind {
                                *operand
                            } else {
                                arg_id
                            }
                        } else {
                            arg_id
                        };
                        let av = elab_hir_expr_bounded(hir, builder, eval_id, loops, fuel - 1u32);
                        if is_direct_mp {
                            let aty = match cur_block_opnd_ty(builder, &av) {
                                Option::Some(t) => t,
                                Option::None => lower_or_unit_ty(hir, builder, hir.expr(eval_id).ty, HirMode::Exec),
                            };
                            direct_mut_args.push((eval_id, aty));
                        }
                        arg_opnds.push(av);
                    } else {
                        let ge = lower_spec_expr_with_sink(hir, arg_id, &builder.env, &mut builder.spec_sink);
                        ghost_call_es.push((i, ge));
                    }
                }
            }
            if (callee.index() as usize) < hir.items.len() {
                match resolve_ext_op_binding(hir, *callee) {
                    Option::Some(ext_binding) => {
                        ensure_tree_sorted(&mut builder.exts);
                        return builder.emit_ext_op(&ext_binding, arg_opnds, res_ty, span);
                    }
                    Option::None => {}
                }
                let callee_fid = fun_id_for_hir_item(hir, *callee);
                let callee_ref = if item_is_extern_abi(hir, *callee) {
                    ensure_tree_sorted(&mut builder.names.extern_paths);
                    let eid = ExternId::from_raw(callee_fid.raw());
                    let mut ext_path = format_item_path_core(hir, *callee);
                    if let HirItemKind::Fn { parent_impl: Option::Some(imp_id), .. } = &hir.item(*callee).kind {
                        if (imp_id.index() as usize) < hir.items.len() {
                            if let HirItemKind::Impl { self_ty, .. } = &hir.item(*imp_id).kind {
                                if (self_ty.index() as usize) < hir.types.len() {
                                    if let HirType::Adt { item: st_item, .. } = hir.ty(*self_ty) {
                                        if (st_item.index() as usize) < hir.items.len() {
                                            let mut q = format_item_path_core(hir, *st_item);
                                            q.push_str("::");
                                            q.push_str(ext_path.as_str());
                                            ext_path = q;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let _ = builder.names.register_extern(eid, ext_path);
                    Callee::Extern(eid)
                } else {
                    ensure_tree_sorted(&mut builder.names.fun_paths);
                    let _ = builder.names.register_fun(callee_fid, format_item_path_core(hir, *callee));
                    Callee::Direct(callee_fid)
                };
                let call_out_ty = match &hir.item(*callee).kind {
                    HirItemKind::Fn { ret_ty, .. } => {
                        if (*ret_ty).index() < u32::truncate(hir.types.len()) {
                            lower_or_unit_ty(hir, builder, *ret_ty, HirMode::Exec)
                        } else {
                            res_ty
                        }
                    }
                    _ => res_ty,
                };
                let cur_cb = builder.current.raw() as usize;
                let call_at = if cur_cb < builder.drafts.len() { u32::truncate(builder.drafts[cur_cb].body.len()) } else { 0u32 };
                let call_pt = Pt::new(builder.current.raw(), call_at);
                for gci in 0usize..ghost_call_es.len() {
                    builder.ghost_call_args.push(CoreGhostCallArg {
                        fid: builder.fun_id,
                        pt: call_pt,
                        arg_idx: ghost_call_es[gci].0,
                        expr: ghost_call_es[gci].1.clone(),
                    });
                }
                let mut call_out_tys: Vec<TyIx> = Vec::with_capacity(1usize + direct_mut_args.len());
                call_out_tys.push(call_out_ty);
                for mi in 0usize..direct_mut_args.len() {
                    call_out_tys.push(direct_mut_args[mi].1);
                }
                ensure_tree_sorted(&mut builder.sites);
                let outs = builder.emit_call(callee_ref, arg_opnds, call_out_tys, span.copy());
                if !direct_mut_args.is_empty() {
                    for mi in 0usize..direct_mut_args.len() {
                        if 1usize + mi < outs.len() {
                            assign_lvalue_place(hir, builder, direct_mut_args[mi].0, outs[1usize + mi].clone(), loops, fuel - 1u32, span.copy());
                        }
                    }
                } else if let HirItemKind::Fn { params: cparams, .. } = &hir.item(*callee).kind {
                    // Havoc any argument passed into an extern `&mut` formal parameter.
                    let nchk = if args.len() < cparams.len() { args.len() } else { cparams.len() };
                    for ai in 0usize..nchk {
                        let (arg_id, is_ghost_arg) = args[ai];
                        if !is_ghost_arg && (cparams[ai].index() as usize) < hir.locals.len() {
                            let pty = hir.local(cparams[ai]).ty;
                            let param_is_mut = (pty.index() as usize) < hir.types.len() && hir.ty(pty).is_mut_ref();
                            if param_is_mut {
                                if let Option::Some(rlid) = extract_root_hir_local(hir, arg_id, 16u32) {
                                    emit_mut_havoc_local(builder, rlid, false, span.copy());
                                }
                            }
                        }
                    }
                }
                outs[0usize].clone()
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if (callee_expr.index() as usize) < hir.exprs.len() {
                if let HirExprKind::Field { base, field_name: Option::Some(fn_nm), .. } = &hir.expr(*callee_expr).kind {
                    let mut mname = String::new();
                    format_name_core(fn_nm, &mut mname);
                    let ms = mname.as_str();
                    if ms == "len" && args.len() == 1usize {
                        let base_v = if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Unit)
                        };
                        let len_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                            builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None)
                        } else {
                            res_ty
                        };
                        ensure_tree_sorted(&mut builder.sites);
                        let outs = builder.emit_op(tag_structural_op(CoreOp::Len), Vec::from([base_v]), Vec::from([len_ty]), span);
                        return outs[0usize].clone();
                    }
                    if ms == "as_slice" && args.len() == 1usize {
                        return if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Unit)
                        };
                    }
                    if (ms == "wrapping_add" || ms == "wrapping_sub" || ms == "wrapping_mul" || ms == "saturating_add" || ms == "saturating_sub") && args.len() == 2usize {
                        let lhs_v = if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Word(W::W64, 0u64))
                        };
                        let (rhs_id, _) = args[1usize];
                        let rhs_v = if (rhs_id.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, rhs_id, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Word(W::W64, 0u64))
                        };
                        let w = match opnd_word_width(builder, &lhs_v) {
                            Option::Some(ww) => ww,
                            Option::None => match builder.ty_builder.types.get(res_ty.index() as usize) {
                                Option::Some(TyShape::Word(ww)) => *ww,
                                _ => W::W64,
                            },
                        };
                        let w_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                            builder.ty_builder.intern_shape(TyShape::Word(w), false, Option::None)
                        } else {
                            res_ty
                        };
                        let cl = coerce_opnd_to_word_w(builder, lhs_v, w, span.copy());
                        let cr = coerce_opnd_to_word_w(builder, rhs_v, w, span.copy());
                        ensure_tree_sorted(&mut builder.sites);
                        if ms == "wrapping_add" {
                            let outs = builder.emit_op(
                                tag_structural_op(CoreOp::Wrap(Bin::Add, w, PrimKey::ArithWrap(Bin::Add, Sg::U, w))),
                                Vec::from([cl, cr]),
                                Vec::from([w_ty]),
                                span,
                            );
                            return outs[0usize].clone();
                        } else if ms == "wrapping_sub" {
                            let outs = builder.emit_op(
                                tag_structural_op(CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, Sg::U, w))),
                                Vec::from([cl, cr]),
                                Vec::from([w_ty]),
                                span,
                            );
                            return outs[0usize].clone();
                        } else if ms == "wrapping_mul" {
                            let outs = builder.emit_op(
                                tag_structural_op(CoreOp::Wrap(Bin::Mul, w, PrimKey::ArithWrap(Bin::Mul, Sg::U, w))),
                                Vec::from([cl, cr]),
                                Vec::from([w_ty]),
                                span,
                            );
                            return outs[0usize].clone();
                        } else if ms == "saturating_add" {
                            let max_v: u64 = match w {
                                W::W8 => 255u64,
                                W::W16 => 65535u64,
                                W::W32 => 4294967295u64,
                                W::W64 => 18446744073709551615u64,
                            };
                            let bool_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                            } else {
                                res_ty
                            };
                            let room = builder.emit_op(
                                tag_structural_op(CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, Sg::U, w))),
                                Vec::from([Opnd::Lit(Val::Word(w, max_v)), cr.clone()]),
                                Vec::from([w_ty]),
                                span.copy(),
                            );
                            let fits = builder.emit_op(
                                tag_structural_op(CoreOp::Cmp(CmpRel::Le, Sg::U, w)),
                                Vec::from([cl.clone(), room[0usize].clone()]),
                                Vec::from([bool_ty]),
                                span.copy(),
                            );
                            let sum = builder.emit_op(
                                tag_structural_op(CoreOp::Wrap(Bin::Add, w, PrimKey::ArithWrap(Bin::Add, Sg::U, w))),
                                Vec::from([cl, cr]),
                                Vec::from([w_ty]),
                                span.copy(),
                            );
                            let outs = builder.emit_op(
                                tag_structural_op(CoreOp::Select),
                                Vec::from([fits[0usize].clone(), sum[0usize].clone(), Opnd::Lit(Val::Word(w, max_v))]),
                                Vec::from([w_ty]),
                                span,
                            );
                            return outs[0usize].clone();
                        } else {
                            let bool_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                            } else {
                                res_ty
                            };
                            let ok = builder.emit_op(
                                tag_structural_op(CoreOp::Cmp(CmpRel::Le, Sg::U, w)),
                                Vec::from([cr.clone(), cl.clone()]),
                                Vec::from([bool_ty]),
                                span.copy(),
                            );
                            let diff = builder.emit_op(
                                tag_structural_op(CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, Sg::U, w))),
                                Vec::from([cl, cr]),
                                Vec::from([w_ty]),
                                span.copy(),
                            );
                            let outs = builder.emit_op(
                                tag_structural_op(CoreOp::Select),
                                Vec::from([ok[0usize].clone(), diff[0usize].clone(), Opnd::Lit(Val::Word(w, 0u64))]),
                                Vec::from([w_ty]),
                                span,
                            );
                            return outs[0usize].clone();
                        }
                    }
                    if ms == "is_empty" && args.len() == 1usize {
                        let base_v = if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Unit)
                        };
                        let len_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                            builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None)
                        } else {
                            res_ty
                        };
                        ensure_tree_sorted(&mut builder.sites);
                        let louts = builder.emit_op(tag_structural_op(CoreOp::Len), Vec::from([base_v]), Vec::from([len_ty]), span.copy());
                        ensure_tree_sorted(&mut builder.sites);
                        let bool_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                            builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                        } else {
                            res_ty
                        };
                        let outs = builder.emit_op(
                            tag_structural_op(CoreOp::Cmp(CmpRel::Eq, Sg::U, W::W64)),
                            Vec::from([louts[0usize].clone(), Opnd::Lit(Val::Word(W::W64, 0u64))]),
                            Vec::from([bool_ty]),
                            span,
                        );
                        return outs[0usize].clone();
                    }
                    if (ms == "cast_unsigned" || ms == "cast_signed") && args.len() == 1usize {
                        return if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Unit)
                        };
                    }
                    // Unresolved std/extern method call (`Vec::push`, `truncate`, `clone`, `cmp`, etc.):
                    // lower as direct `Callee::Extern` call (preserving method name in `CoreNames.extern_paths`)
                    // instead of `CoreOp::Get(0)` + `CallInd` on a non-FnPtr!
                    let mut margs: Vec<CoreOpndX> = Vec::with_capacity(args.len());
                    for i in 0usize..args.len() {
                        let (arg_id, is_ghost_arg) = args[i];
                        if !is_ghost_arg && (arg_id.index() as usize) < hir.exprs.len() {
                            margs.push(elab_hir_expr_bounded(hir, builder, arg_id, loops, fuel - 1u32));
                        }
                    }
                    let is_clone = ms == "clone";
                    let is_len_mut = ms == "push" || ms == "pop" || ms == "clear" || ms == "truncate" || ms == "extend_from_slice" || ms == "push_str";
                    let is_elem_mut = ms == "update" || ms == "swap";
                    let mut recv_ext_path = String::new();
                    if (*base).index() < u32::truncate(hir.exprs.len()) {
                        let mut rt = match &hir.expr(*base).kind {
                            HirExprKind::Local(lid) => {
                                if (lid.index() as usize) < hir.locals.len() {
                                    hir.local(*lid).ty
                                } else {
                                    hir.expr(*base).ty
                                }
                            }
                            _ => hir.expr(*base).ty,
                        };
                        for _ in 0usize..4usize {
                            if (rt.index() as usize) >= hir.types.len() { break; }
                            match hir.ty(rt) {
                                HirType::Ref { inner, .. } | HirType::MutRef(inner) => { rt = *inner; }
                                _ => break,
                            }
                        }
                        if (rt.index() as usize) < hir.types.len() {
                            if let HirType::Adt { item, .. } = hir.ty(rt) {
                                if (item.index() as usize) < hir.items.len() {
                                    let it = &hir.items[item.index() as usize];
                                    if let HirItemKind::Struct { fields, .. } = &it.kind {
                                        if fields.is_empty() {
                                            format_name_core(&it.name, &mut recv_ext_path);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let reg_mname = if !recv_ext_path.is_empty() {
                        let mut qm = recv_ext_path;
                        qm.push_str("::");
                        qm.push_str(ms);
                        qm
                    } else if is_clone || ms == "copy" {
                        let mut qm = String::from_str("std::clone::Clone::");
                        qm.push_str(ms);
                        qm
                    } else {
                        mname.clone()
                    };
                    let eid = ExternId::from_raw(hash_name_u64(fn_nm));
                    ensure_tree_sorted(&mut builder.names.extern_paths);
                    let _ = builder.names.register_extern(eid, reg_mname);
                    let mut call_ret_ty = res_ty;
                    if is_clone && margs.len() == 1usize {
                        if let Option::Some(recv_ty) = cur_block_opnd_ty(builder, &margs[0usize]) {
                            call_ret_ty = recv_ty;
                        }
                    }
                    ensure_tree_sorted(&mut builder.sites);
                    let outs = builder.emit_call(Callee::Extern(eid), margs, Vec::from([call_ret_ty]), span.copy());
                    if (is_len_mut || is_elem_mut) && args.len() >= 1usize {
                        if let Option::Some(rlid) = extract_root_hir_local(hir, *base, 16u32) {
                            emit_mut_havoc_local(builder, rlid, is_elem_mut, span);
                        }
                    }
                    return outs[0usize].clone();
                }
                let ce_ty = lower_or_unit_ty(hir, builder, hir.expr(*callee_expr).ty, hir.expr(*callee_expr).mode);
                let is_fn_val = match builder.ty_builder.types.get(ce_ty.index() as usize) {
                    Option::Some(TyShape::Fn) => true,
                    _ => false,
                };
                if !is_fn_val {
                    let mut cargs: Vec<CoreOpndX> = Vec::with_capacity(args.len());
                    for i in 0usize..args.len() {
                        let (arg_id, is_ghost_arg) = args[i];
                        if !is_ghost_arg && (arg_id.index() as usize) < hir.exprs.len() {
                            cargs.push(elab_hir_expr_bounded(hir, builder, arg_id, loops, fuel - 1u32));
                        }
                    }
                    let eid = ExternId::from_raw(callee_expr.index() as u64);
                    ensure_tree_sorted(&mut builder.sites);
                    let outs = builder.emit_call(Callee::Extern(eid), cargs, Vec::from([res_ty]), span);
                    return outs[0usize].clone();
                }
            }
            let target = if (callee_expr.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *callee_expr, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let mut arg_opnds: Vec<CoreOpndX> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                let (arg_id, is_ghost_arg) = args[i];
                if !is_ghost_arg && (arg_id.index() as usize) < hir.exprs.len() {
                    arg_opnds.push(elab_hir_expr_bounded(hir, builder, arg_id, loops, fuel - 1u32));
                }
            }
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_call_ind(target, arg_opnds, Vec::from([res_ty]), span);
            outs[0usize].clone()
        }
        HirExprKind::Field { base, field_index, field_name: _, field_is_ghost } => {
            if *field_is_ghost && !hir.is_ty_linear(e.ty) {
                return Opnd::Lit(Val::Unit);
            }
            let base_v = if (base.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let op = if hir.is_ty_linear(e.ty) {
                CoreOp::Take(u32::truncate(*field_index))
            } else {
                CoreOp::Get(u32::truncate(*field_index))
            };
            let fld_out_ty = match cur_block_opnd_ty(builder, &base_v) {
                Option::Some(btix) => match builder.ty_builder.types.get(btix.index() as usize) {
                    Option::Some(TyShape::Agg(fs)) => match fs.get(*field_index) {
                        Option::Some(ft) => *ft,
                        Option::None => res_ty,
                    },
                    _ => res_ty,
                },
                Option::None => res_ty,
            };
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(tag_structural_op(op), Vec::from([base_v]), Vec::from([fld_out_ty]), span);
            outs[0usize].clone()
        }
        HirExprKind::Index { base, index } => {
            let base_v = if (base.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let idx_v = if (index.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *index, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Word(W::W64, 0u64))
            };
            let idx_out_ty = match cur_block_opnd_ty(builder, &base_v) {
                Option::Some(btix) => match builder.ty_builder.types.get(btix.index() as usize) {
                    Option::Some(TyShape::Slice(el)) | Option::Some(TyShape::Arr(el, _)) => *el,
                    _ => res_ty,
                },
                Option::None => res_ty,
            };
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::Index),
                Vec::from([base_v, idx_v]),
                Vec::from([idx_out_ty]),
                span,
            );
            outs[0usize].clone()
        }
        HirExprKind::Slice { base, lo, hi, inclusive: _ } => {
            let base_v = if (base.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let lo_v = match lo {
                Option::Some(l) => {
                    if (l.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *l, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Word(W::W64, 0u64))
                    }
                }
                Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
            };
            let hi_v = match hi {
                Option::Some(h) => {
                    if (h.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *h, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Word(W::W64, 0u64))
                    }
                }
                Option::None => {
                    let len_ty = lower_or_unit_ty(hir, builder, e.ty, HirMode::Exec);
                    ensure_tree_sorted(&mut builder.sites);
                    let len_outs = builder.emit_op(
                        tag_structural_op(CoreOp::Len),
                        Vec::from([base_v.clone()]),
                        Vec::from([len_ty]),
                        span,
                    );
                    len_outs[0usize].clone()
                }
            };
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::SubSlice),
                Vec::from([base_v, lo_v, hi_v]),
                Vec::from([res_ty]),
                span,
            );
            outs[0usize].clone()
        }
        HirExprKind::StructLit { item, fields } => {
            let is_enum = (*item).index() < u32::truncate(hir.items.len()) && match &hir.item(*item).kind {
                HirItemKind::Enum { .. } => true,
                _ => false,
            };
            let discr_val: u64 = if is_enum && fields.len() > 0usize { fields[0usize].0 as u64 } else { 0u64 };
            let mut tmp_lids: Vec<HirLocalId> = Vec::with_capacity(fields.len());
            let mut raw_args: Vec<CoreOpndX> = Vec::with_capacity(fields.len());
            let mut arg_tys: Vec<TyIx> = Vec::with_capacity(fields.len());
            let mut ghost_fs: Vec<(usize, CoreExpr)> = Vec::new();
            for i in 0usize..fields.len() {
                let (fidx, f_expr) = fields[i];
                if (f_expr.index() as usize) < hir.exprs.len() {
                    let fe = hir.expr(f_expr);
                    let is_ghost_blk = match &fe.kind { HirExprKind::GhostBlock(_) => true, _ => false };
                    let flin = if hir.is_ty_linear(fe.ty) { Linearity::Linear } else { Linearity::Discardable };
                    if !is_ghost_blk && classify_erasure(fe.mode, flin) != ErasureKind::EraseGhost {
                        let fv = elab_hir_expr_bounded(hir, builder, f_expr, loops, fuel - 1u32);
                        let fty = match cur_block_opnd_ty(builder, &fv) {
                            Option::Some(t) => t,
                            Option::None => lower_or_unit_ty(hir, builder, fe.ty, fe.mode),
                        };
                        let tlid = HirLocalId(0x7e00_0000u32 + ((expr_id.index() & 0x3fffu32) << 6u32) + u32::truncate(tmp_lids.len()));
                        builder.env.bind(tlid, fv.clone(), fty, false, false);
                        tmp_lids.push(tlid);
                        raw_args.push(fv);
                        arg_tys.push(fty);
                    } else {
                        ghost_fs.push((fidx, lower_spec_expr_with_sink(hir, f_expr, &builder.env, &mut builder.spec_sink)));
                    }
                }
            }
            let mut eff_res_ty = res_ty;
            if let Option::Some(TyShape::Agg(r)) = builder.ty_builder.types.get(res_ty.index() as usize) {
                let mut widened: Vec<TyIx> = Vec::with_capacity(r.len());
                let mut changed = false;
                for ri in 0usize..r.len() {
                    let cur_t = match r.get(ri) { Option::Some(t) => *t, Option::None => res_ty };
                    if ri < arg_tys.len() {
                        let cw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), cur_t, 16u32);
                        let aw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), arg_tys[ri], 16u32);
                        if aw > cw {
                            widened.push(arg_tys[ri]);
                            changed = true;
                        } else {
                            widened.push(cur_t);
                        }
                    } else {
                        widened.push(cur_t);
                    }
                }
                if changed {
                    eff_res_ty = builder.ty_builder.intern_shape(TyShape::Agg(Radix::from_vec(widened)), false, Option::None);
                }
            }
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(tmp_lids.len());
            for ti in 0usize..tmp_lids.len() {
                let tlid = tmp_lids[ti];
                let av = match builder.env.lookup(tlid) {
                    Option::Some(slot) => slot.opnd.clone(),
                    Option::None => raw_args[ti].clone(),
                };
                args.push(av);
                builder.env.unbind(tlid);
            }
            let cur_b = builder.current.raw() as usize;
            let make_at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
            let make_pt = Pt::new(builder.current.raw(), make_at);
            for gi in 0usize..ghost_fs.len() {
                builder.ghost_field_exprs.push((make_pt, ghost_fs[gi].0, ghost_fs[gi].1.clone()));
            }
            builder.make_metas.push(CoreMakeMeta {
                fid: builder.fun_id,
                pt: make_pt,
                item_opt: Option::Some(*item),
                discr: discr_val,
                res_hir_ty: e.ty,
            });
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::Make(eff_res_ty, discr_val)),
                args,
                Vec::from([eff_res_ty]),
                span,
            );
            outs[0usize].clone()
        }
        HirExprKind::TupleLit(es) => {
            let mut tmp_lids: Vec<HirLocalId> = Vec::with_capacity(es.len());
            let mut raw_args: Vec<CoreOpndX> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                if (es[i].index() as usize) < hir.exprs.len() {
                    let fe = hir.expr(es[i]);
                    let fv = elab_hir_expr_bounded(hir, builder, es[i], loops, fuel - 1u32);
                    let fty = match cur_block_opnd_ty(builder, &fv) {
                        Option::Some(t) => t,
                        Option::None => lower_or_unit_ty(hir, builder, fe.ty, fe.mode),
                    };
                    let tlid = HirLocalId(0x7e40_0000u32 + ((expr_id.index() & 0x3fffu32) << 6u32) + u32::truncate(tmp_lids.len()));
                    builder.env.bind(tlid, fv.clone(), fty, false, false);
                    tmp_lids.push(tlid);
                    raw_args.push(fv);
                }
            }
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(tmp_lids.len());
            for ti in 0usize..tmp_lids.len() {
                let tlid = tmp_lids[ti];
                let av = match builder.env.lookup(tlid) {
                    Option::Some(slot) => slot.opnd.clone(),
                    Option::None => raw_args[ti].clone(),
                };
                args.push(av);
                builder.env.unbind(tlid);
            }
            let cur_b = builder.current.raw() as usize;
            let make_at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
            let make_pt = Pt::new(builder.current.raw(), make_at);
            builder.make_metas.push(CoreMakeMeta {
                fid: builder.fun_id,
                pt: make_pt,
                item_opt: Option::None,
                discr: 0u64,
                res_hir_ty: e.ty,
            });
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::Make(res_ty, 0u64)),
                args,
                Vec::from([res_ty]),
                span,
            );
            outs[0usize].clone()
        }
        HirExprKind::Repeat { elem, count } => {
            let elem_v = if (elem.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *elem, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Word(W::W64, 0u64))
            };
            let arr_ty = match builder.ty_builder.types.get(res_ty.index() as usize) {
                Option::Some(TyShape::Arr(_, c)) => {
                    if *c == *count && *count > 0u64 {
                        res_ty
                    } else if ty_table_topological_exec_table(&builder.ty_builder.types) {
                        let elem_ty = match cur_block_opnd_ty(builder, &elem_v) {
                            Option::Some(et) => et,
                            Option::None => builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None),
                        };
                        builder.ty_builder.intern_shape(TyShape::Arr(elem_ty, *count), false, Option::None)
                    } else {
                        res_ty
                    }
                }
                _ => {
                    if ty_table_topological_exec_table(&builder.ty_builder.types) {
                        let elem_ty = match cur_block_opnd_ty(builder, &elem_v) {
                            Option::Some(et) => et,
                            Option::None => builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None),
                        };
                        builder.ty_builder.intern_shape(TyShape::Arr(elem_ty, *count), false, Option::None)
                    } else {
                        res_ty
                    }
                }
            };
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::ArrSplat(u32::truncate(*count))),
                Vec::from([elem_v]),
                Vec::from([arr_ty]),
                span,
            );
            outs[0usize].clone()
        }
        HirExprKind::ArrayLit(es) => {
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                if (es[i].index() as usize) < hir.exprs.len() {
                    args.push(elab_hir_expr_bounded(hir, builder, es[i], loops, fuel - 1u32));
                }
            }
            let is_arr = match builder.ty_builder.types.get(res_ty.index() as usize) {
                Option::Some(TyShape::Arr(_, _)) => true,
                _ => false,
            };
            let arr_ty = if is_arr {
                res_ty
            } else if ty_table_topological_exec_table(&builder.ty_builder.types) {
                let elem_ty = if args.len() > 0usize {
                    match cur_block_opnd_ty(builder, &args[0usize]) {
                        Option::Some(et) => et,
                        Option::None => builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None),
                    }
                } else {
                    builder.ty_builder.intern_shape(TyShape::Word(W::W32), false, Option::None)
                };
                builder.ty_builder.intern_shape(TyShape::Arr(elem_ty, args.len() as u64), false, Option::None)
            } else {
                res_ty
            };
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::Make(arr_ty, 0u64)),
                args,
                Vec::from([arr_ty]),
                span,
            );
            outs[0usize].clone()
        }
        HirExprKind::Assign { lhs, rhs, compound } => {
            let rhs_val = if (rhs.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *rhs, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            if (lhs.index() as usize) < hir.exprs.len() {
                let lhs_expr = hir.expr(*lhs);
                let final_val: CoreOpndX = match compound {
                    Option::Some(bin_op) => {
                        let cur_val = elab_hir_expr_bounded(hir, builder, *lhs, loops, fuel - 1u32);
                        let op_ty_opt = if (lhs_expr.ty.index() as usize) < hir.types.len() {
                            hir_type_to_operand_ty(hir.ty(lhs_expr.ty))
                        } else {
                            Option::None
                        };
                        match op_ty_opt {
                            Option::Some(op_ty) => match resolve_hir_binop(*bin_op, &op_ty, Option::None, span.copy()) {
                                Option::Some(resolved) => {
                                    let mut cl = cur_val;
                                    let mut cr = rhs_val;
                                    let mut out_ty = lower_or_unit_ty(hir, builder, lhs_expr.ty, lhs_expr.mode);
                                    match resolved.tagged.op {
                                        CoreOp::Chk(b, _, w) | CoreOp::Wrap(b, w, _) => {
                                            if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                                out_ty = builder.ty_builder.intern_shape(TyShape::Word(w), false, Option::None);
                                            }
                                            cl = coerce_opnd_to_word_w(builder, cl, w, span.copy());
                                            if b != Bin::Shl && b != Bin::Shr {
                                                cr = coerce_opnd_to_word_w(builder, cr, w, span.copy());
                                            }
                                        }
                                        _ => {}
                                    }
                                    ensure_tree_sorted(&mut builder.sites);
                                    let outs = builder.emit_op(
                                        resolved.tagged,
                                        Vec::from([cl, cr]),
                                        Vec::from([out_ty]),
                                        span,
                                    );
                                    outs[0usize].clone()
                                }
                                Option::None => rhs_val,
                            },
                            Option::None => rhs_val,
                        }
                    }
                    Option::None => rhs_val,
                };
                assign_lvalue_place(hir, builder, *lhs, final_val, loops, fuel - 1u32, span);
            }
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Block { stmts, tail } => {
            for i in 0usize..stmts.len() {
                let sid = stmts[i];
                if (sid.index() as usize) < hir.stmts.len() {
                    elab_hir_stmt_bounded(hir, builder, sid, loops, fuel - 1u32);
                    let cur_idx = builder.current.raw() as usize;
                    if cur_idx < builder.drafts.len() && builder.drafts[cur_idx].is_sealed() {
                        return Opnd::Lit(Val::Unit);
                    }
                }
            }
            match tail {
                Option::Some(t) => {
                    if (t.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *t, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Unit)
                    }
                }
                Option::None => Opnd::Lit(Val::Unit),
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let cond_v = if (cond.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *cond, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Bool(false))
            };
            let if_res_ty = if (e.ty.index() as usize) < hir.types.len() && hir.ty(e.ty) != &HirType::Error {
                res_ty
            } else if (then_branch.index() as usize) < hir.exprs.len() && hir.ty(hir.expr(*then_branch).ty) != &HirType::Error {
                lower_or_unit_ty(hir, builder, hir.expr(*then_branch).ty, hir.expr(*then_branch).mode)
            } else {
                match else_branch {
                    Option::Some(eb) => if (eb.index() as usize) < hir.exprs.len() && hir.ty(hir.expr(*eb).ty) != &HirType::Error {
                        lower_or_unit_ty(hir, builder, hir.expr(*eb).ty, hir.expr(*eb).mode)
                    } else {
                        res_ty
                    },
                    Option::None => res_ty,
                }
            };
            let entry_env = builder.env.clone_env();
            let live_locals = entry_env.live_local_ids();
            let live_tys = entry_env.live_param_types();
            let live_args = entry_env.live_edge_args();
            let join_tys = prepend_ty_ix(if_res_ty, live_tys.as_slice());
            let then_blk = builder.fresh_block(live_tys.clone(), Option::None);
            let else_blk = builder.fresh_block(live_tys, Option::None);
            let join_blk = builder.fresh_block(join_tys, Option::None);
            builder.seal_branch(
                cond_v,
                Edge::new(then_blk.raw(), live_args.clone()),
                Edge::new(else_blk.raw(), live_args),
            );
            builder.switch_to(then_blk);
            builder.env = entry_env.clone_env();
            builder.env.rebind_live_to_params(0u32);
            let then_v = if (then_branch.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *then_branch, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let cur_then = builder.current.raw() as usize;
            let mut inferred_join_ty: Option<TyIx> = Option::Some(if_res_ty);
            let mut inferred_join_w: u32 = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), if_res_ty, 16u32);
            if cur_then < builder.drafts.len() && !builder.drafts[cur_then].is_sealed() {
                if let Option::Some(tt) = cur_block_opnd_ty(builder, &then_v) {
                    let tw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), tt, 16u32);
                    if tw > inferred_join_w || (tw == inferred_join_w && hir.ty(e.ty) == &HirType::Error) {
                        inferred_join_ty = Option::Some(tt);
                        inferred_join_w = tw;
                    }
                }
                let t_args = prepend_core_opnd(
                    then_v,
                    builder.env.live_edge_args_for(live_locals.as_slice()),
                );
                builder.seal_jump(join_blk, t_args);
            }
            builder.switch_to(else_blk);
            builder.env = entry_env.clone_env();
            builder.env.rebind_live_to_params(0u32);
            let else_v = match else_branch {
                Option::Some(eb) => {
                    if (eb.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *eb, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Unit)
                    }
                }
                Option::None => Opnd::Lit(Val::Unit),
            };
            let cur_else = builder.current.raw() as usize;
            if cur_else < builder.drafts.len() && !builder.drafts[cur_else].is_sealed() {
                if let Option::Some(et) = cur_block_opnd_ty(builder, &else_v) {
                    let ew = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), et, 16u32);
                    if ew > inferred_join_w {
                        inferred_join_ty = Option::Some(et);
                        inferred_join_w = ew;
                    }
                }
                let e_args = prepend_core_opnd(
                    else_v,
                    builder.env.live_edge_args_for(live_locals.as_slice()),
                );
                builder.seal_jump(join_blk, e_args);
            }
            if let Option::Some(jt) = inferred_join_ty {
                let jidx = join_blk.raw() as usize;
                if jidx < builder.drafts.len() && builder.drafts[jidx].params.len() > 0usize {
                    builder.drafts.update(jidx, |d| {
                        d.params.update(0usize, |p| *p = jt);
                    });
                }
            }
            builder.switch_to(join_blk);
            builder.env = entry_env;
            builder.env.rebind_live_to_params(1u32);
            Opnd::Param(0u32)
        }
        HirExprKind::While { loop_id, label, cond, invariants, decreases, body } => {
            let entry_env = builder.env.clone_env();
            let live_locals = entry_env.live_local_ids();
            let live_tys = entry_env.live_param_types();
            let live_args = entry_env.live_edge_args();
            let exit_tys = prepend_ty_ix(res_ty, live_tys.as_slice());
            let cut_lbl = match label {
                Option::Some(n) => {
                    let mut s = String::new();
                    format_name_core(n, &mut s);
                    Option::Some(s)
                }
                Option::None => Option::None,
            };
            let head_blk = builder.fresh_block(live_tys.clone(), cut_lbl);
            let body_blk = builder.fresh_block(live_tys, Option::None);
            let exit_blk = builder.fresh_block(exit_tys, Option::None);
            let mut head_spec_env = entry_env.clone_env();
            head_spec_env.rebind_live_to_params(0u32);
            let mut inv_clauses: Vec<Clause> = Vec::with_capacity(invariants.len());
            for i in 0usize..invariants.len() {
                let cid = invariants[i];
                if (cid.index() as usize) < hir.clauses.len() {
                    inv_clauses.push(lower_hir_clause_with_sink(hir, cid, &head_spec_env, &mut builder.spec_sink));
                }
            }
            let dec_expr: Option<CoreExpr> = match decreases {
                Option::Some(dcid) => {
                    if (dcid.index() as usize) < hir.clauses.len() {
                        let de = hir.clause(*dcid).expr;
                        if (de.index() as usize) < hir.exprs.len() {
                            Option::Some(lower_spec_expr_with_sink(hir, de, &head_spec_env, &mut builder.spec_sink))
                        } else {
                            Option::None
                        }
                    } else {
                        Option::None
                    }
                }
                Option::None => Option::None,
            };
            ensure_tree_sorted(&mut builder.heads);
            builder.set_head_spec(
                head_blk,
                HeadSpec { inv: inv_clauses, framed: Vec::new(), decreases: dec_expr },
            );
            builder.seal_jump(head_blk, live_args);
            builder.switch_to(head_blk);
            builder.env = head_spec_env.clone_env();
            let cond_v = if (cond.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *cond, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Bool(false))
            };
            let head_out_args = builder.env.live_edge_args_for(live_locals.as_slice());
            let exit_out_args = prepend_core_opnd(Opnd::Lit(Val::Unit), head_out_args.clone());
            builder.seal_branch(
                cond_v,
                Edge::new(body_blk.raw(), head_out_args),
                Edge::new(exit_blk.raw(), exit_out_args),
            );
            loops.push(ActiveLoopTarget {
                loop_id: *loop_id,
                head_blk,
                exit_blk,
                live_locals: live_locals.clone(),
                exit_locals: live_locals.clone(),
            });
            builder.switch_to(body_blk);
            builder.env = head_spec_env;
            if (body.index() as usize) < hir.exprs.len() {
                let _ = elab_hir_expr_bounded(hir, builder, *body, loops, fuel - 1u32);
            }
            let cur_b = builder.current.raw() as usize;
            if cur_b < builder.drafts.len() && !builder.drafts[cur_b].is_sealed() {
                let back_args = builder.env.live_edge_args_for(live_locals.as_slice());
                builder.seal_jump(head_blk, back_args);
            }
            let _ = loops.pop();
            builder.switch_to(exit_blk);
            builder.env = entry_env;
            builder.env.rebind_live_to_params(1u32);
            Opnd::Param(0u32)
        }
        HirExprKind::Loop { loop_id, label, invariants, decreases, body } => {
            let entry_env = builder.env.clone_env();
            let live_locals = entry_env.live_local_ids();
            let live_tys = entry_env.live_param_types();
            let live_args = entry_env.live_edge_args();
            let exit_tys = prepend_ty_ix(res_ty, live_tys.as_slice());
            let cut_lbl = match label {
                Option::Some(n) => {
                    let mut s = String::new();
                    format_name_core(n, &mut s);
                    Option::Some(s)
                }
                Option::None => Option::None,
            };
            let head_blk = builder.fresh_block(live_tys, cut_lbl);
            let exit_blk = builder.fresh_block(exit_tys, Option::None);
            let mut head_spec_env = entry_env.clone_env();
            head_spec_env.rebind_live_to_params(0u32);
            let mut inv_clauses: Vec<Clause> = Vec::with_capacity(invariants.len());
            for i in 0usize..invariants.len() {
                let cid = invariants[i];
                if (cid.index() as usize) < hir.clauses.len() {
                    inv_clauses.push(lower_hir_clause_with_sink(hir, cid, &head_spec_env, &mut builder.spec_sink));
                }
            }
            let dec_expr: Option<CoreExpr> = match decreases {
                Option::Some(dcid) => {
                    if (dcid.index() as usize) < hir.clauses.len() {
                        let de = hir.clause(*dcid).expr;
                        if (de.index() as usize) < hir.exprs.len() {
                            Option::Some(lower_spec_expr_with_sink(hir, de, &head_spec_env, &mut builder.spec_sink))
                        } else {
                            Option::None
                        }
                    } else {
                        Option::None
                    }
                }
                Option::None => Option::None,
            };
            ensure_tree_sorted(&mut builder.heads);
            builder.set_head_spec(
                head_blk,
                HeadSpec { inv: inv_clauses, framed: Vec::new(), decreases: dec_expr },
            );
            builder.seal_jump(head_blk, live_args);
            loops.push(ActiveLoopTarget {
                loop_id: *loop_id,
                head_blk,
                exit_blk,
                live_locals: live_locals.clone(),
                exit_locals: live_locals.clone(),
            });
            builder.switch_to(head_blk);
            builder.env = head_spec_env;
            if (body.index() as usize) < hir.exprs.len() {
                let _ = elab_hir_expr_bounded(hir, builder, *body, loops, fuel - 1u32);
            }
            let cur_b = builder.current.raw() as usize;
            if cur_b < builder.drafts.len() && !builder.drafts[cur_b].is_sealed() {
                let back_args = builder.env.live_edge_args_for(live_locals.as_slice());
                builder.seal_jump(head_blk, back_args);
            }
            let _ = loops.pop();
            builder.switch_to(exit_blk);
            builder.env = entry_env;
            builder.env.rebind_live_to_params(1u32);
            Opnd::Param(0u32)
        }
        HirExprKind::For { loop_id, label, pat, iter_expr, invariants, decreases, body } => {
            let iter_var_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None)
            } else {
                res_ty
            };
            let bool_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
            } else {
                res_ty
            };
            let mut lo_v: CoreOpndX = Opnd::Lit(Val::Word(W::W64, 0u64));
            let mut hi_v_opt: Option<CoreOpndX> = Option::None;
            let mut is_incl = false;
            if (iter_expr.index() as usize) < hir.exprs.len() {
                if let HirExprKind::Slice { base: _, lo, hi, inclusive } = &hir.expr(*iter_expr).kind {
                    is_incl = *inclusive;
                    if let Option::Some(le) = lo {
                        if (le.index() as usize) < hir.exprs.len() {
                            lo_v = coerce_opnd_to_word_w(builder, elab_hir_expr_bounded(hir, builder, *le, loops, fuel - 1u32), W::W64, span.copy());
                        }
                    }
                    if let Option::Some(he) = hi {
                        if (he.index() as usize) < hir.exprs.len() {
                            hi_v_opt = Option::Some(coerce_opnd_to_word_w(builder, elab_hir_expr_bounded(hir, builder, *he, loops, fuel - 1u32), W::W64, span.copy()));
                        }
                    }
                } else {
                    let _ = elab_hir_expr_bounded(hir, builder, *iter_expr, loops, fuel - 1u32);
                }
            }
            let hi_v = match hi_v_opt {
                Option::Some(hv) => hv,
                Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
            };
            let outer_env = builder.env.clone_env();
            let outer_locals = outer_env.live_local_ids();
            let outer_tys = outer_env.live_param_types();
            let outer_args = outer_env.live_edge_args();
            // Head block carries `[iter_var, hi_bound, ...outer_locals]`.
            let mut head_tys: Vec<TyIx> = Vec::with_capacity(2usize + outer_tys.len());
            head_tys.push(iter_var_ty);
            head_tys.push(iter_var_ty);
            for oi in 0usize..outer_tys.len() { head_tys.push(outer_tys[oi]); }
            let mut head_init_args: Vec<CoreOpndX> = Vec::with_capacity(2usize + outer_args.len());
            head_init_args.push(lo_v);
            head_init_args.push(hi_v);
            for oi in 0usize..outer_args.len() { head_init_args.push(outer_args[oi].clone()); }
            let exit_tys = prepend_ty_ix(res_ty, outer_tys.as_slice());
            let cut_lbl = match label {
                Option::Some(n) => {
                    let mut s = String::new();
                    format_name_core(n, &mut s);
                    Option::Some(s)
                }
                Option::None => Option::None,
            };
            let head_blk = builder.fresh_block(head_tys.clone(), cut_lbl);
            let body_blk = builder.fresh_block(head_tys.clone(), Option::None);
            let step_blk = builder.fresh_block(head_tys, Option::None);
            let exit_blk = builder.fresh_block(exit_tys, Option::None);
            let iter_synth_id = HirLocalId(0x7000_0000u32 + loop_id.index() * 2u32);
            let hi_synth_id = HirLocalId(0x7000_0000u32 + loop_id.index() * 2u32 + 1u32);
            let mut head_spec_env = outer_env.clone_env();
            head_spec_env.rebind_live_to_params(2u32);
            let mut head_clause_env = head_spec_env.clone_env();
            if (pat.index() as usize) < hir.pats.len() {
                if let HirPatKind::Binding { local, .. } = &hir.pat(*pat).kind {
                    head_clause_env.bind(*local, Opnd::Param(0u32), iter_var_ty, false, false);
                }
            }
            let mut inv_clauses: Vec<Clause> = Vec::with_capacity(invariants.len());
            for i in 0usize..invariants.len() {
                let cid = invariants[i];
                if (cid.index() as usize) < hir.clauses.len() {
                    inv_clauses.push(lower_hir_clause_with_sink(hir, cid, &head_clause_env, &mut builder.spec_sink));
                }
            }
            let dec_expr: Option<CoreExpr> = match decreases {
                Option::Some(dcid) => {
                    if (dcid.index() as usize) < hir.clauses.len() {
                        let de = hir.clause(*dcid).expr;
                        if (de.index() as usize) < hir.exprs.len() {
                            Option::Some(lower_spec_expr_with_sink(hir, de, &head_clause_env, &mut builder.spec_sink))
                        } else {
                            Option::None
                        }
                    } else {
                        Option::None
                    }
                }
                Option::None => Option::None,
            };
            ensure_tree_sorted(&mut builder.heads);
            builder.set_head_spec(
                head_blk,
                HeadSpec { inv: inv_clauses, framed: Vec::new(), decreases: dec_expr },
            );
            builder.seal_jump(head_blk, head_init_args);
            builder.switch_to(head_blk);
            builder.env = head_spec_env.clone_env();
            ensure_tree_sorted(&mut builder.sites);
            let mut cmp_opnd: CoreOpndX = Opnd::Lit(Val::Bool(false));
            if is_incl {
                let cmp_outs = builder.emit_op(
                    tag_structural_op(CoreOp::Cmp(CmpRel::Le, Sg::U, W::W64)),
                    Vec::from([Opnd::Param(0u32), Opnd::Param(1u32)]),
                    Vec::from([bool_ty]),
                    span.copy(),
                );
                cmp_opnd = cmp_outs[0usize].clone();
            } else {
                let cmp_outs = builder.emit_op(
                    tag_structural_op(CoreOp::Cmp(CmpRel::Lt, Sg::U, W::W64)),
                    Vec::from([Opnd::Param(0u32), Opnd::Param(1u32)]),
                    Vec::from([bool_ty]),
                    span.copy(),
                );
                cmp_opnd = cmp_outs[0usize].clone();
            }
            let mut body_args: Vec<CoreOpndX> = Vec::with_capacity(2usize + outer_locals.len());
            body_args.push(Opnd::Param(0u32));
            body_args.push(Opnd::Param(1u32));
            let outer_cur = builder.env.live_edge_args_for(outer_locals.as_slice());
            for oi in 0usize..outer_cur.len() { body_args.push(outer_cur[oi].clone()); }
            let exit_args = prepend_core_opnd(Opnd::Lit(Val::Unit), outer_cur);
            builder.seal_branch(
                cmp_opnd,
                Edge::new(body_blk.raw(), body_args),
                Edge::new(exit_blk.raw(), exit_args),
            );
            // Step block: increment `Param(0)` and jump back to `head_blk`.
            builder.switch_to(step_blk);
            ensure_tree_sorted(&mut builder.sites);
            let inc_op = if inclusive {
                CoreOp::Wrap(Bin::Add, W::W64, PrimKey::ArithWrap(Bin::Add, Sg::U, W::W64))
            } else {
                CoreOp::Chk(Bin::Add, Sg::U, W::W64)
            };
            let inc_outs = builder.emit_op(
                tag_structural_op(inc_op),
                Vec::from([Opnd::Param(0u32), Opnd::Lit(Val::Word(W::W64, 1u64))]),
                Vec::from([iter_var_ty]),
                span.copy(),
            );
            let mut step_to_head: Vec<CoreOpndX> = Vec::with_capacity(2usize + outer_locals.len());
            step_to_head.push(inc_outs[0usize].clone());
            step_to_head.push(Opnd::Param(1u32));
            for oi in 0usize..outer_locals.len() {
                step_to_head.push(Opnd::Param(u32::truncate(2usize + oi)));
            }
            builder.seal_jump(head_blk, step_to_head);
            let mut cont_locals: Vec<HirLocalId> = Vec::with_capacity(2usize + outer_locals.len());
            cont_locals.push(iter_synth_id.clone());
            cont_locals.push(hi_synth_id.clone());
            for oi in 0usize..outer_locals.len() { cont_locals.push(outer_locals[oi]); }
            loops.push(ActiveLoopTarget {
                loop_id: *loop_id,
                head_blk: step_blk,
                exit_blk,
                live_locals: cont_locals.clone(),
                exit_locals: outer_locals.clone(),
            });
            builder.switch_to(body_blk);
            builder.env = head_spec_env;
            builder.env.bind(iter_synth_id, Opnd::Param(0u32), iter_var_ty, false, false);
            builder.env.bind(hi_synth_id, Opnd::Param(1u32), iter_var_ty, false, false);
            bind_irrefutable_pat_simple(hir, builder, *pat, Opnd::Param(0u32), iter_var_ty, span.copy(), 32u32);
            if (body.index() as usize) < hir.exprs.len() {
                let _ = elab_hir_expr_bounded(hir, builder, *body, loops, fuel - 1u32);
            }
            let cur_b = builder.current.raw() as usize;
            if cur_b < builder.drafts.len() && !builder.drafts[cur_b].is_sealed() {
                let back_args = builder.env.live_edge_args_for(cont_locals.as_slice());
                builder.seal_jump(step_blk, back_args);
            }
            let _ = loops.pop();
            builder.switch_to(exit_blk);
            builder.env = outer_env;
            builder.env.rebind_live_to_params(1u32);
            Opnd::Param(0u32)
        }
        HirExprKind::Match { scrutinee, arms } => {
            let scrut_v = if (scrutinee.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *scrutinee, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            let scrut_ty = match cur_block_opnd_ty(builder, &scrut_v) {
                Option::Some(st) => st,
                Option::None => if (scrutinee.index() as usize) < hir.exprs.len() {
                    lower_or_unit_ty(hir, builder, hir.expr(*scrutinee).ty, hir.expr(*scrutinee).mode)
                } else {
                    res_ty
                },
            };
            if arms.len() == 0usize {
                ensure_tree_sorted(&mut builder.sites);
                builder.seal_trap(TrapKind::Unreachable);
                return Opnd::Lit(Val::Unit);
            }
            let tag_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None)
            } else {
                TyIx::new(0u32)
            };
            ensure_tree_sorted(&mut builder.sites);
            let tag_outs = builder.emit_op(
                tag_structural_op(CoreOp::Tag),
                Vec::from([scrut_v.clone()]),
                Vec::from([tag_ty]),
                span,
            );
            let tag_opnd = tag_outs[0usize].clone();
            let entry_env = builder.env.clone_env();
            let live_locals = entry_env.live_local_ids();
            let live_tys = entry_env.live_param_types();
            let live_args = entry_env.live_edge_args();
            let arm_tys = prepend_ty_ix(scrut_ty, live_tys.as_slice());
            let arm_in_args = prepend_core_opnd(scrut_v, live_args);
            let join_tys = prepend_ty_ix(res_ty, live_tys.as_slice());
            let join_blk = builder.fresh_block(join_tys, Option::None);
            let mut arm_blks: Vec<BlockId> = Vec::with_capacity(arms.len());
            for _ in 0usize..arms.len() {
                arm_blks.push(builder.fresh_block(arm_tys.clone(), Option::None));
            }
            let mut default_arm_idx: usize = arms.len() - 1usize;
            for i in 0usize..arms.len() {
                if (arms[i].pat.index() as usize) < hir.pats.len() {
                    match &hir.pat(arms[i].pat).kind {
                        HirPatKind::Wild | HirPatKind::Binding { .. } => {
                            default_arm_idx = i;
                            break;
                        }
                        _ => {}
                    }
                }
            }
            let mut cases: Tree<u64, Edge<CoreDX>> = Tree::new();
            for i in 0usize..arms.len()
                invariant tree_entries_sorted(cases.view())
            {
                if i == default_arm_idx { continue; }
                let mut key: u64 = i as u64;
                if (arms[i].pat.index() as usize) < hir.pats.len() {
                    match &hir.pat(arms[i].pat).kind {
                        HirPatKind::Variant { variant, .. } => { key = variant.0 as u64; }
                        HirPatKind::LitInt { value, .. } => { key = (*value).cast_unsigned(); }
                        HirPatKind::LitBool(b) => { key = if *b { 1u64 } else { 0u64 }; }
                        _ => {}
                    }
                }
                let _ = cases.insert(key, Edge::new(arm_blks[i].raw(), arm_in_args.clone()));
            }
            let default_blk = arm_blks[default_arm_idx];
            builder.seal_switch(tag_opnd, cases, Edge::new(default_blk.raw(), arm_in_args));
            let mut inferred_match_ty: Option<TyIx> = Option::Some(res_ty);
            let mut inferred_match_w: u32 = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), res_ty, 16u32);
            for i in 0usize..arms.len() {
                builder.switch_to(arm_blks[i]);
                builder.env = entry_env.clone_env();
                builder.env.rebind_live_to_params(1u32);
                bind_irrefutable_pat_simple(
                    hir,
                    builder,
                    arms[i].pat,
                    Opnd::Param(0u32),
                    scrut_ty,
                    arms[i].span.copy(),
                    32u32,
                );
                let arm_v = if (arms[i].body.index() as usize) < hir.exprs.len() {
                    elab_hir_expr_bounded(hir, builder, arms[i].body, loops, fuel - 1u32)
                } else {
                    Opnd::Lit(Val::Unit)
                };
                let cur_a = builder.current.raw() as usize;
                if cur_a < builder.drafts.len() && !builder.drafts[cur_a].is_sealed() {
                    if let Option::Some(at) = cur_block_opnd_ty(builder, &arm_v) {
                        let aw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), at, 16u32);
                        if aw > inferred_match_w || (aw == inferred_match_w && hir.ty(e.ty) == &HirType::Error) {
                            inferred_match_ty = Option::Some(at);
                            inferred_match_w = aw;
                        }
                    }
                    let j_args = prepend_core_opnd(
                        arm_v,
                        builder.env.live_edge_args_for(live_locals.as_slice()),
                    );
                    builder.seal_jump(join_blk, j_args);
                }
            }
            if let Option::Some(mt) = inferred_match_ty {
                let jidx = join_blk.raw() as usize;
                if jidx < builder.drafts.len() && builder.drafts[jidx].params.len() > 0usize {
                    builder.drafts.update(jidx, |d| {
                        d.params.update(0usize, |p| *p = mt);
                    });
                }
            }
            builder.switch_to(join_blk);
            builder.env = entry_env;
            builder.env.rebind_live_to_params(1u32);
            Opnd::Param(0u32)
        }
        HirExprKind::Return { value } => {
            let mut ret_vals: Vec<CoreOpndX> = Vec::new();
            match value {
                Option::Some(v_id) => {
                    if (v_id.index() as usize) < hir.exprs.len() {
                        ret_vals.push(elab_hir_expr_bounded(hir, builder, *v_id, loops, fuel - 1u32));
                    }
                }
                Option::None => {
                    ret_vals.push(Opnd::Lit(Val::Unit));
                }
            }
            for i in 0usize..builder.env.slots.len() {
                if builder.env.slots[i].is_mut_param && !builder.env.slots[i].consumed {
                    ret_vals.push(builder.env.slots[i].opnd.clone());
                }
            }
            builder.seal_return(ret_vals);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Break { target, value } => {
            let val_v = match value {
                Option::Some(v_id) => {
                    if (v_id.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, builder, *v_id, loops, fuel - 1u32)
                    } else {
                        Opnd::Lit(Val::Unit)
                    }
                }
                Option::None => Opnd::Lit(Val::Unit),
            };
            let mut dst: Option<usize> = Option::None;
            let mut i = loops.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                match target {
                    Option::Some(lid) => {
                        if loops[i].loop_id == *lid {
                            dst = Option::Some(i);
                            break;
                        }
                    }
                    Option::None => {
                        dst = Option::Some(i);
                        break;
                    }
                }
            }
            match dst {
                Option::Some(li) => {
                    let exit_blk = loops[li].exit_blk;
                    if (exit_blk.raw() as usize) < builder.drafts.len() {
                        let exit_args = prepend_core_opnd(
                            val_v,
                            builder.env.live_edge_args_for(loops[li].exit_locals.as_slice()),
                        );
                        builder.seal_jump(exit_blk, exit_args);
                    }
                }
                Option::None => {}
            }
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Continue { target } => {
            let mut dst: Option<usize> = Option::None;
            let mut i = loops.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                match target {
                    Option::Some(lid) => {
                        if loops[i].loop_id == *lid {
                            dst = Option::Some(i);
                            break;
                        }
                    }
                    Option::None => {
                        dst = Option::Some(i);
                        break;
                    }
                }
            }
            match dst {
                Option::Some(li) => {
                    let head_blk = loops[li].head_blk;
                    if (head_blk.raw() as usize) < builder.drafts.len() {
                        let back_args = builder.env.live_edge_args_for(loops[li].live_locals.as_slice());
                        builder.seal_jump(head_blk, back_args);
                    }
                }
                Option::None => {}
            }
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Trap(kind) => {
            ensure_tree_sorted(&mut builder.sites);
            builder.seal_trap(*kind);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Unreachable => {
            ensure_tree_sorted(&mut builder.sites);
            builder.seal_trap(TrapKind::Unreachable);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Todo => {
            ensure_tree_sorted(&mut builder.sites);
            builder.seal_trap(TrapKind::Unreachable);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::GhostBlock(inner) => {
            if hir.is_ty_linear(e.ty) && (inner.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *inner, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::TryOp { expr: inner, lower: _ } => {
            if (inner.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *inner, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::Handle { scrutinee, .. } => {
            if (scrutinee.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *scrutinee, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::Resume { value } => match value {
            Option::Some(v) => {
                if (v.index() as usize) < hir.exprs.len() {
                    elab_hir_expr_bounded(hir, builder, *v, loops, fuel - 1u32)
                } else {
                    Opnd::Lit(Val::Unit)
                }
            }
            Option::None => Opnd::Lit(Val::Unit),
        },
        _ => Opnd::Lit(Val::Unit),
    }
}

fn promote_entry_params_to_old(e: CoreExpr, fuel: u32) -> CoreExpr with Alloc decreases fuel {
    if fuel == 0u32 { return e; }
    match e {
        CoreExpr::Val(CoreOpnd::Param(k)) => if k < 1000u32 { CoreExpr::Old(k) } else { CoreExpr::Val(CoreOpnd::Param(k)) },
        CoreExpr::Op(op, args) => {
            let mut out = Vec::<CoreExpr>::with_capacity(args.len());
            for a in args.into_iter() { out.push(promote_entry_params_to_old(a, fuel - 1u32)); }
            CoreExpr::Op(op, out)
        }
        CoreExpr::Call(ext, args) => {
            let mut out = Vec::<CoreExpr>::with_capacity(args.len());
            for a in args.into_iter() { out.push(promote_entry_params_to_old(a, fuel - 1u32)); }
            CoreExpr::Call(ext, out)
        }
        other => other,
    }
}

/// Elaborates one HIR statement onto `builder`.
fn elab_hir_stmt_bounded(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    stmt_id: HirStmtId,
    loops: &mut Vec<ActiveLoopTarget>,
    fuel: u32,
) with Diag + Alloc
    requires (stmt_id.index() as usize) < hir.stmts.len()
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    let st = hir.stmt(stmt_id);
    match &st.kind {
        HirStmtKind::Let { pat, ascribed_ty, init, is_ghost, is_mut: _, else_block } => {
            if (init.index() as usize) < hir.exprs.len() {
                let init_e = hir.expr(*init);
                let lin = if hir.is_ty_linear(init_e.ty) { Linearity::Linear } else { Linearity::Discardable };
                let mode = if *is_ghost { HirMode::Ghost } else { init_e.mode };
                if classify_erasure(mode, lin) == ErasureKind::EraseGhost {
                    if (pat.index() as usize) < hir.pats.len() {
                        if let HirPatKind::Binding { local, .. } = &hir.pat(*pat).kind {
                            let ge_raw = lower_spec_expr_with_sink(hir, *init, &builder.env, &mut builder.spec_sink);
                            let ge = if builder.current == builder.entry {
                                promote_entry_params_to_old(ge_raw, 32u32)
                            } else {
                                ge_raw
                            };
                            builder.env.ghost_exprs.push((*local, ge));
                        }
                    }
                    return;
                }
                if else_block.is_none() && (pat.index() as usize) < hir.pats.len() {
                    if let HirPatKind::Binding { local: p_lid, .. } = &hir.pat(*pat).kind {
                        if let HirExprKind::Unary { op: HirUnOp::MutRef, operand, .. } = &init_e.kind {
                            if let Option::Some((root_lid, fpath)) = extract_mut_alias_target(hir, builder, *operand, 16u32) {
                                emit_mut_havoc_local(builder, root_lid, false, st.span.copy());
                                builder.mut_aliases.push((*p_lid, root_lid, fpath));
                                return;
                            }
                        }
                    }
                }
                let val = elab_hir_expr_bounded(hir, builder, *init, loops, fuel - 1u32);
                let mut ty = match cur_block_opnd_ty(builder, &val) {
                    Option::Some(vt) => vt,
                    Option::None => lower_or_unit_ty(hir, builder, init_e.ty, mode),
                };
                if let Option::Some(at) = ascribed_ty {
                    if (at.index() as usize) < hir.types.len() && hir.ty(*at) != &HirType::Error {
                        if let Opnd::Res(r) = val {
                            let cur = builder.current.raw() as usize;
                            if cur < builder.drafts.len() {
                                let target_r = r as usize;
                                let mut cursor: usize = 0usize;
                                let blen = builder.drafts[cur].body.len();
                                for ii in 0usize..blen {
                                    let rlen = builder.drafts[cur].body[ii].1.len();
                                    if target_r >= cursor && target_r < cursor + rlen {
                                        builder.make_metas.push(CoreMakeMeta {
                                            fid: builder.fun_id,
                                            pt: Pt::new(builder.current.raw(), u32::truncate(ii)),
                                            item_opt: Option::None,
                                            discr: 0u64,
                                            res_hir_ty: *at,
                                        });
                                        break;
                                    }
                                    cursor += rlen;
                                }
                            }
                        }
                        let at_ix = lower_or_unit_ty(hir, builder, *at, mode);
                        let at_is_container = match builder.ty_builder.types.get(at_ix.index() as usize) {
                            Option::Some(TyShape::Slice(_)) | Option::Some(TyShape::Arr(_, _)) | Option::Some(TyShape::Agg(_)) => true,
                            _ => false,
                        };
                        let existing_is_arr = match builder.ty_builder.types.get(ty.index() as usize) {
                            Option::Some(TyShape::Arr(_, _)) => true,
                            _ => false,
                        };
                        let at_is_slice = match builder.ty_builder.types.get(at_ix.index() as usize) {
                            Option::Some(TyShape::Slice(_)) => true,
                            _ => false,
                        };
                        if at_is_container && !(existing_is_arr && at_is_slice) {
                            ty = at_ix;
                            if let Opnd::Res(r) = val {
                                let cur = builder.current.raw() as usize;
                                if cur < builder.drafts.len() {
                                    let target_r = r as usize;
                                    let mut cursor: usize = 0usize;
                                    let blen = builder.drafts[cur].body.len();
                                    for ii in 0usize..blen {
                                        let rlen = builder.drafts[cur].body[ii].1.len();
                                        if target_r >= cursor && target_r < cursor + rlen {
                                            let off = target_r - cursor;
                                            builder.drafts.update(cur, |d| {
                                                d.body.update(ii, |entry| {
                                                    entry.1.update(off, |t| *t = at_ix);
                                                });
                                            });
                                            break;
                                        }
                                        cursor += rlen;
                                    }
                                }
                            }
                        }
                    }
                }
                if let Option::Some(eb) = else_block {
                    let mut refut_key: Option<(u64, bool)> = Option::None;
                    if (pat.index() as usize) < hir.pats.len() {
                        match &hir.pat(*pat).kind {
                            HirPatKind::Variant { variant, .. } => {
                                refut_key = Option::Some((variant.0 as u64, true));
                            }
                            HirPatKind::LitInt { value, .. } => {
                                refut_key = Option::Some(((*value).cast_unsigned(), false));
                            }
                            HirPatKind::LitBool(b) => {
                                refut_key = Option::Some((if *b { 1u64 } else { 0u64 }, false));
                            }
                            _ => {}
                        }
                    }
                    if let Option::Some((key, use_tag)) = refut_key {
                        let scrut_opnd = if use_tag {
                            let tag_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None)
                            } else {
                                TyIx::new(0u32)
                            };
                            ensure_tree_sorted(&mut builder.sites);
                            let tag_outs = builder.emit_op(
                                tag_structural_op(CoreOp::Tag),
                                Vec::from([val.clone()]),
                                Vec::from([tag_ty]),
                                st.span.copy(),
                            );
                            tag_outs[0usize].clone()
                        } else {
                            val.clone()
                        };
                        let entry_env = builder.env.clone_env();
                        let live_tys = entry_env.live_param_types();
                        let live_args = entry_env.live_edge_args();
                        let ok_tys = prepend_ty_ix(ty, live_tys.as_slice());
                        let ok_args = prepend_core_opnd(val, live_args.clone());
                        let ok_blk = builder.fresh_block(ok_tys, Option::None);
                        let else_blk = builder.fresh_block(live_tys, Option::None);
                        let mut cases: Tree<u64, Edge<CoreDX>> = Tree::new();
                        let _ = cases.insert(key, Edge::new(ok_blk.raw(), ok_args));
                        builder.seal_switch(scrut_opnd, cases, Edge::new(else_blk.raw(), live_args));
                        builder.switch_to(else_blk);
                        builder.env = entry_env.clone_env();
                        builder.env.rebind_live_to_params(0u32);
                        if (eb.index() as usize) < hir.exprs.len() {
                            let _ = elab_hir_expr_bounded(hir, builder, *eb, loops, fuel - 1u32);
                        }
                        let cur_e = builder.current.raw() as usize;
                        if cur_e < builder.drafts.len() && !builder.drafts[cur_e].is_sealed() {
                            ensure_tree_sorted(&mut builder.sites);
                            builder.seal_trap(TrapKind::Unreachable);
                        }
                        builder.switch_to(ok_blk);
                        builder.env = entry_env;
                        builder.env.rebind_live_to_params(1u32);
                        bind_irrefutable_pat_simple(hir, builder, *pat, Opnd::Param(0u32), ty, st.span.copy(), 32u32);
                        return;
                    }
                }
                bind_irrefutable_pat_simple(hir, builder, *pat, val, ty, st.span.copy(), 32u32);
            }
        }
        HirStmtKind::Expr { expr, has_semi: _ } => {
            if (expr.index() as usize) < hir.exprs.len() {
                let ex = hir.expr(*expr);
                let lin = if hir.is_ty_linear(ex.ty) { Linearity::Linear } else { Linearity::Discardable };
                if classify_erasure(ex.mode, lin) != ErasureKind::EraseGhost {
                    let _ = elab_hir_expr_bounded(hir, builder, *expr, loops, fuel - 1u32);
                }
            }
        }
        HirStmtKind::GhostStmt(expr) => {
            if (expr.index() as usize) < hir.exprs.len() {
                let ex = hir.expr(*expr);
                if hir.is_ty_linear(ex.ty) {
                    let _ = elab_hir_expr_bounded(hir, builder, *expr, loops, fuel - 1u32);
                } else {
                    record_ghost_hints_at_cur_pt(hir, builder, *expr, 16u32);
                }
            }
        }
        HirStmtKind::Assert { label: _, prop, by_step } => {
            record_assert_at_cur_pt(hir, builder, *prop, by_step, 16u32);
        }
        HirStmtKind::Defer(_) | HirStmtKind::LocalItem(_) => {}
    }
}

fn collect_unfold_names_from_by_step(hir: &HirArena, step: &HirByStep, out: &mut Vec<String>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    match step {
        HirByStep::TacticCall { args, .. } => {
            for i in 0usize..args.len() {
                match &args[i] {
                    HirByArg::HintArg { target_item, .. } => {
                        if let Option::Some(ti) = target_item {
                            if (ti.index() as usize) < hir.items.len() {
                                out.push(format_item_path_core(hir, *ti));
                            }
                        }
                    }
                    HirByArg::TacArg(sub) => {
                        collect_unfold_names_from_by_step(hir, sub, out, fuel - 1u32);
                    }
                    _ => {}
                }
            }
        }
        HirByStep::LawCall { law_item, .. } => {
            if (law_item.index() as usize) < hir.items.len() {
                out.push(format_item_path_core(hir, *law_item));
            }
        }
        _ => {}
    }
}

fn record_ghost_hints_at_cur_pt(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    eid: HirExprId,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() { return; }
    let next = fuel - 1u32;
    let cur_b = builder.current.raw() as usize;
    let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
    let pt = Pt::new(builder.current.raw(), at);
    match &hir.expr(eid).kind {
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Assert { prop, by_step, .. } => {
                            record_assert_at_cur_pt(hir, builder, *prop, by_step, next);
                        }
                        HirStmtKind::GhostStmt(ge) | HirStmtKind::Expr { expr: ge, .. } => {
                            record_ghost_hints_at_cur_pt(hir, builder, *ge, next);
                        }
                        _ => {}
                    }
                }
            }
            if let Option::Some(te) = tail {
                record_ghost_hints_at_cur_pt(hir, builder, *te, next);
            }
        }
        HirExprKind::GhostBlock(inner) => {
            record_ghost_hints_at_cur_pt(hir, builder, *inner, next);
        }
        HirExprKind::Call { .. } | HirExprKind::CallValue { .. } => {
            let ce = lower_spec_expr_with_sink(hir, eid, &builder.env, &mut builder.spec_sink);
            builder.point_asserts.push(CorePointAssert {
                fid: builder.fun_id,
                pt,
                expr: ce,
                unfold_names: Vec::new(),
                is_lemma: true,
            });
        }
        _ => {}
    }
}

fn record_assert_at_cur_pt(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    prop: HirExprId,
    by_step: &Option<HirByStep>,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (prop.index() as usize) >= hir.exprs.len() { return; }
    let mut unfolds: Vec<String> = Vec::new();
    if let Option::Some(bs) = by_step {
        collect_unfold_names_from_by_step(hir, bs, &mut unfolds, 8u32);
        if let HirByStep::ProofExpr(pe) = bs {
            record_ghost_hints_at_cur_pt(hir, builder, *pe, fuel - 1u32);
        }
    }
    let cur_b = builder.current.raw() as usize;
    let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
    let pt = Pt::new(builder.current.raw(), at);
    let ce = lower_spec_expr_with_sink(hir, prop, &builder.env, &mut builder.spec_sink);
    builder.point_asserts.push(CorePointAssert {
        fid: builder.fun_id,
        pt,
        expr: ce,
        unfold_names: unfolds,
        is_lemma: false,
    });
}

/// Crate-internal entry point for elaborating a single HIR expression onto `builder` (used by `defer.tl`).
pub(crate) fn elab_hir_expr_into_builder(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    expr_id: HirExprId,
) -> (opnd: CoreOpndX) with Diag + Alloc
    requires (expr_id.index() as usize) < hir.exprs.len()
    ensures true
{
    let mut loops: Vec<ActiveLoopTarget> = Vec::new();
    elab_hir_expr_bounded(hir, builder, expr_id, &mut loops, 256u32)
}

/// Whole-crate elaboration output pairing the generic Core₀ `ProgArena<CoreDX>` with its
/// display-only per-function `CoreNames` side tables and auxiliary lowered function IDs (closures,
/// handler arms, and drop glue).
pub struct CoreElabOutput {
    /// Generic Core₀ program arena (`funs` and `externs`).
    pub prog: ProgArena<CoreDX>,
    /// Display-only side tables keyed by `FunId` (excluded from every content hash).
    pub names: Tree<FunId, CoreNames>,
    /// Mapping from HIR function/const items to their elaborated `FunId`.
    pub item_funs: Vec<(HirItemId, FunId)>,
    /// Mapping from `ExtRef` raw IDs of ghost/kernel specification functions to their short names.
    pub spec_ext_names: Vec<(u64, String)>,
    /// Per-function return binder name and lowered return `TyIx` inside `fun.spec.types`.
    pub fn_ret_meta: Vec<(FunId, String, TyIx)>,
    /// Per-function exec parameter indices that are second-class `&mut` (copy-in/copy-out ptr ABI).
    pub fn_mut_params: Vec<(FunId, Vec<usize>)>,
    /// Program points where `&mut` call/ref havoc occurs (`(fid, pt, keeps_len)`).
    pub mut_havoc_pts: Vec<(FunId, Pt, bool)>,
    /// Erased ghost field expressions attached to `CoreOp::Make` sites (`(fid, pt, field_idx, expr)`).
    pub ghost_field_exprs: Vec<(FunId, Pt, usize, CoreExpr)>,
    /// Typed quantifier binder tables for `CoreExpr` nodes (`CORE_QUANT_EXT_BASE + q_id`).
    pub quant_metas: Vec<CoreQuantMeta>,
    /// Point-attached ghost `assert(...)` / `by crush([...])` / lemma hints across all functions.
    pub point_asserts: Vec<CorePointAssert>,
    /// Type/constructor identity for `CoreOp::Make` sites across all functions.
    pub make_metas: Vec<CoreMakeMeta>,
    /// Erased ghost call arguments attached to `Inst::Call` sites across all functions.
    pub ghost_call_args: Vec<CoreGhostCallArg>,
    /// Short-circuit `&&`/`||` constant-bool jump blocks `(fid, blk_id)`.
    pub short_circuit_blks: Vec<(FunId, u32)>,
    /// Count of elaboration errors emitted via `Diag`.
    pub error_count: usize,
}

impl Drop for CoreElabOutput {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreElabOutput {
            prog,
            names,
            item_funs,
            spec_ext_names,
            fn_ret_meta,
            fn_mut_params,
            mut_havoc_pts,
            ghost_field_exprs,
            quant_metas,
            point_asserts,
            make_metas,
            ghost_call_args,
            short_circuit_blks,
            error_count: _,
        } = self;
        let _ = (prog, names, item_funs, spec_ext_names, fn_ret_meta, fn_mut_params, mut_havoc_pts, ghost_field_exprs, quant_metas, point_asserts, make_metas, ghost_call_args, short_circuit_blks);
    }
}

/// Elaborates an entire checked `HirArena` into generic Core₀ (`ProgArena<CoreDX>`) with all
/// effects, handlers, closures, patterns, loops, framing, drops, defers, explicit copies, place
/// sugar, and surface tags resolved.
pub fn elaborate_crate_to_core0(
    hir: &HirArena,
) -> (out: CoreElabOutput) with Diag + Alloc + Steps + div
    ensures tree_entries_sorted(out.prog.funs.view())
        && tree_entries_sorted(out.prog.externs.view())
        && tree_entries_sorted(out.names.view())
{
    let mut prog: ProgArena<CoreDX> = ProgArena::new();
    let mut names: Tree<FunId, CoreNames> = Tree::new();
    let mut item_funs: Vec<(HirItemId, FunId)> = Vec::new();
    let mut fn_ret_meta: Vec<(FunId, String, TyIx)> = Vec::new();
    let mut fn_mut_params: Vec<(FunId, Vec<usize>)> = Vec::new();
    let mut mut_havoc_pts: Vec<(FunId, Pt, bool)> = Vec::new();
    let mut ghost_field_exprs: Vec<(FunId, Pt, usize, CoreExpr)> = Vec::new();
    let mut point_asserts: Vec<CorePointAssert> = Vec::new();
    let mut make_metas: Vec<CoreMakeMeta> = Vec::new();
    let mut ghost_call_args: Vec<CoreGhostCallArg> = Vec::new();
    let mut short_circuit_blks: Vec<(FunId, u32)> = Vec::new();
    let mut crate_sink = CoreSpecSink::new();
    let mut error_count: usize = 0usize;

    for idx in 0usize..hir.items.len()
        invariant tree_entries_sorted(prog.funs.view())
        invariant tree_entries_sorted(prog.externs.view())
        invariant tree_entries_sorted(names.view())
    {
        Steps::tick(1u64);
        let item = &hir.items[idx];
        match &item.kind {
            HirItemKind::Fn {
                mode,
                is_asm: _,
                open_scope: _,
                had_bare_open_on_ghost: _,
                is_local: _,
                params,
                ret_parts,
                ret_ty,
                exec_ret_ty: _,
                row,
                clauses,
                body,
                parent_impl: _,
            } => {
                let fun_id = fun_id_for_hir_item(hir, item.id);
                if *mode == HirMode::Ghost || item_has_ext_op_attr(hir, item.id) {
                    let mut gnm = String::new();
                    format_name_core(&item.name, &mut gnm);
                    crate_sink.register_ext_name(fun_id.raw(), gnm);
                    continue;
                }
                let mut ty_builder = CoreTypeBuilder::new();
                let mut entry_params: Vec<TyIx> = Vec::with_capacity(params.len());
                let mut entry_param_names: Vec<String> = Vec::with_capacity(params.len());
                let mut cur_mut_params: Vec<usize> = Vec::new();
                let mut entry_env = BlockEnv::empty();
                let mut ghost_param_idx: u32 = 0u32;
                for p_i in 0usize..params.len()
                    invariant ty_table_topological_spec(ty_builder.types.view())
                {
                    let pid = params[p_i];
                    if (pid.index() as usize) < hir.locals.len() {
                        let loc = hir.local(pid);
                        if (loc.ty.index() as usize) < hir.types.len() {
                            match ty_builder.lower_hir_ty(hir, loc.ty, loc.mode, loc.linearity) {
                                Option::Some(ty_ix) => {
                                    let slot_idx = u32::truncate(entry_params.len());
                                    let is_lin = ty_builder.is_linear(ty_ix);
                                    let is_mut_p = hir.ty(loc.ty).is_mut_ref();
                                    if is_mut_p { cur_mut_params.push(slot_idx as usize); }
                                    entry_params.push(ty_ix);
                                    let mut pname = String::new();
                                    format_name_core(&loc.name, &mut pname);
                                    entry_param_names.push(pname);
                                    entry_env.bind(pid, Opnd::Param(slot_idx), ty_ix, is_lin, is_mut_p);
                                }
                                Option::None => {
                                    if loc.mode == HirMode::Ghost {
                                        let gslot = 1000u32 + ghost_param_idx;
                                        ghost_param_idx += 1u32;
                                        entry_env.ghost_exprs.push((pid, CoreExpr::Val(CoreOpnd::Param(gslot))));
                                    }
                                }
                            }
                        }
                    }
                }
                let core_row: Row = if (row.index() as usize) < hir.rows.len() {
                    lower_hir_row(hir, hir.row(*row))
                } else {
                    Row::pure()
                };
                let mut contract = Contract {
                    pre: Vec::new(),
                    post: Vec::new(),
                    exits: Vec::new(),
                    ok_if: Vec::new(),
                    rows: core_row,
                };
                let mut clause_name_map: Tree<ClauseName, String> = Tree::new();
                for c_i in 0usize..clauses.len()
                    invariant tree_entries_sorted(clause_name_map.view())
                {
                    let cid = clauses[c_i];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let hc = hir.clause(cid);
                        let cl = lower_hir_clause_with_sink(hir, cid, &entry_env, &mut crate_sink);
                        match (&hc.label, cl.name) {
                            (Option::Some(lbl), Option::Some(cname)) => {
                                let mut s = String::new();
                                format_name_core(lbl, &mut s);
                                let _ = clause_name_map.insert(cname, s);
                            }
                            _ => {}
                        }
                        match hc.kind {
                            ClauseKind::Requires => contract.pre.push(cl),
                            ClauseKind::Ensures => contract.post.push(cl),
                            ClauseKind::Exits => contract.exits.push(cl),
                            ClauseKind::OkIf => contract.ok_if.push(cl),
                            ClauseKind::Decreases | ClauseKind::Invariant => {}
                        }
                    }
                }
                if item_is_extern_abi(hir, item.id) || body.is_none() {
                    let eid = ExternId::from_raw(fun_id.raw());
                    let ret_lin = hir.is_ty_linear(*ret_ty);
                    let sig = ExternSig::new(
                        u32::truncate(entry_params.len()),
                        ret_lin,
                        contract,
                        ExtRef::from_raw(fun_id.raw()),
                    );
                    let _ = prog.insert_extern(eid, sig);
                    continue;
                }
                let body_id = match body {
                    Option::Some(bid) => *bid,
                    Option::None => continue,
                };
                if (body_id.index() as usize) >= hir.bodies.len() {
                    continue;
                }
                let mut ret_binder_name = String::from_str("r");
                if ret_parts.len() == 1usize {
                    if let Option::Some(rbid) = ret_parts[0usize].binder {
                        if (rbid.index() as usize) < hir.locals.len() {
                            let mut rns = String::new();
                            format_name_core(&hir.local(rbid).name, &mut rns);
                            if !rns.is_empty() {
                                ret_binder_name = rns;
                            }
                        }
                    }
                }
                let lowered_ret_ty: TyIx = if (ret_ty.index() as usize) < hir.types.len() {
                    let rlin = if hir.is_ty_linear(*ret_ty) { Linearity::Linear } else { Linearity::Discardable };
                    match ty_builder.lower_hir_ty(hir, *ret_ty, HirMode::Exec, rlin) {
                        Option::Some(tix) => tix,
                        Option::None => ty_builder.intern_shape(TyShape::Unit, false, Option::None),
                    }
                } else {
                    ty_builder.intern_shape(TyShape::Unit, false, Option::None)
                };
                let mut builder = CoreFunBuilder::new(fun_id, item.id, entry_params, contract);
                builder.ty_builder = ty_builder;
                builder.env = entry_env;
                builder.spec_sink = crate_sink;
                builder.names.fn_header = Option::Some(format_item_path_core(hir, item.id));
                builder.names.clause_names = clause_name_map;
                builder.drafts.update(0usize, |d| {
                    d.names.param_names = entry_param_names;
                });
                let root_expr = hir.body(body_id).root;
                let mut loop_stack: Vec<ActiveLoopTarget> = Vec::new();
                let mut fn_had_error = false;
                let ret_opnd = handle {
                    if (root_expr.index() as usize) < hir.exprs.len() {
                        elab_hir_expr_bounded(hir, &mut builder, root_expr, &mut loop_stack, 256u32)
                    } else {
                        Opnd::Lit(Val::Unit)
                    }
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error {
                            fn_had_error = true;
                            error_count += 1usize;
                        }
                        Diag::report(d);
                        resume
                    }
                };
                let _ = fn_had_error;
                let cur_idx = builder.current.raw() as usize;
                if cur_idx < builder.drafts.len() && !builder.drafts[cur_idx].is_sealed() {
                    let mut ret_vals: Vec<CoreOpndX> = Vec::new();
                    ret_vals.push(ret_opnd);
                    for s_i in 0usize..builder.env.slots.len() {
                        if builder.env.slots[s_i].is_mut_param && !builder.env.slots[s_i].consumed {
                            ret_vals.push(builder.env.slots[s_i].opnd.clone());
                        }
                    }
                    builder.seal_return(ret_vals);
                }
                for hi in 0usize..builder.mut_havoc_pts.len() {
                    mut_havoc_pts.push((fun_id, builder.mut_havoc_pts[hi].0, builder.mut_havoc_pts[hi].1));
                }
                for sci in 0usize..builder.short_circuit_blks.len() {
                    short_circuit_blks.push((fun_id, builder.short_circuit_blks[sci]));
                }
                for gi in 0usize..builder.ghost_field_exprs.len() {
                    ghost_field_exprs.push((
                        fun_id,
                        builder.ghost_field_exprs[gi].0,
                        builder.ghost_field_exprs[gi].1,
                        builder.ghost_field_exprs[gi].2.clone(),
                    ));
                }
                let mut fn_asserts = replace(&mut builder.point_asserts, Vec::new());
                for pa in fn_asserts.into_iter() { point_asserts.push(pa); }
                let mut fn_makes = replace(&mut builder.make_metas, Vec::new());
                for mm in fn_makes.into_iter() { make_metas.push(mm); }
                let mut fn_gcalls = replace(&mut builder.ghost_call_args, Vec::new());
                for gc in fn_gcalls.into_iter() { ghost_call_args.push(gc); }
                crate_sink = replace(&mut builder.spec_sink, CoreSpecSink::new());
                let (fun_arena, core_names) = builder.finish();
                let _ = prog.insert_fun(fun_id, fun_arena);
                let _ = names.insert(fun_id, core_names);
                item_funs.push((item.id, fun_id));
                fn_ret_meta.push((fun_id, ret_binder_name, lowered_ret_ty));
                if !cur_mut_params.is_empty() {
                    fn_mut_params.push((fun_id, cur_mut_params));
                }
            }
            HirItemKind::Const { .. } => {
                let cid = fun_id_for_hir_item(hir, item.id);
                let mut cnm = String::new();
                format_name_core(&item.name, &mut cnm);
                crate_sink.register_ext_name(cid.raw(), cnm);
            }
            _ => {}
        }
    }

    let CoreSpecSink { quant_metas, spec_ext_names, next_qslot: _ } = crate_sink;
    CoreElabOutput {
        prog,
        names,
        item_funs,
        spec_ext_names,
        fn_ret_meta,
        fn_mut_params,
        mut_havoc_pts,
        ghost_field_exprs,
        quant_metas,
        point_asserts,
        make_metas,
        ghost_call_args,
        short_circuit_blks,
        error_count,
    }
}

/// Lowers declared `ensures` clauses from an imported dependency signature's minimal `HirArena`
/// via `lower_spec_expr` and registers the resulting `ExternSig` into `co.prog.externs`
/// (reusing the exact Core₀ spec lowerer — zero duplicate AST->CoreExpr lowering).
pub fn register_extern_post_from_hir(
    co: &mut CoreElabOutput,
    eid: ExternId,
    arity: u32,
    hir: &HirArena,
    ens_exprs: &[HirExprId],
    param_lids: &[HirLocalId],
) with Diag + Alloc {
    let mut env = BlockEnv::empty();
    for pi in 0usize..param_lids.len() {
        env.bind(param_lids[pi], Opnd::Param(u32::truncate(pi)), TyIx::new(0u32), false, false);
    }
    let mut post_clauses: Vec<Clause> = Vec::with_capacity(ens_exprs.len());
    for ei in 0usize..ens_exprs.len() {
        let ex = ens_exprs[ei];
        if (ex.index() as usize) < hir.exprs.len() {
            let ce = lower_spec_expr(hir, ex, &env);
            post_clauses.push(Clause {
                name: Option::None,
                span: SpecSpan::ZERO,
                expr: ce,
            });
        }
    }
    if post_clauses.len() == 0usize {
        return;
    }
    let esig = ExternSig {
        arity,
        returns_token: false,
        contract: Contract {
            pre: Vec::new(),
            post: post_clauses,
            exits: Vec::new(),
            ok_if: Vec::new(),
            rows: Row::PURE,
        },
        answer: ExtRef::from_raw(eid.raw()),
    };
    let _ = co.prog.insert_extern(eid, esig);
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// An empty `TyShape` table is trivially components-first topologically ordered.
#[simp]
pub law empty_ty_table_is_topological()
    ensures ty_table_topological_spec(Seq::empty())
    by crush([ty_table_topological_spec, Seq::empty]);

/// Leaf scalar, pointer, function, token, and type-parameter shapes are always topological at
/// every slot index `idx`.
pub law leaf_shapes_always_topological(idx: Nat, w: W, p: u32)
    ensures ty_shape_topological_spec(idx, TyShape::Unit)
        && ty_shape_topological_spec(idx, TyShape::Bool)
        && ty_shape_topological_spec(idx, TyShape::Word(w))
        && ty_shape_topological_spec(idx, TyShape::Ptr)
        && ty_shape_topological_spec(idx, TyShape::Fn)
        && ty_shape_topological_spec(idx, TyShape::Tok)
        && ty_shape_topological_spec(idx, TyShape::Param(p))
    by crush([ty_shape_topological_spec]);

/// `TyShape::Tok` is always linear and frozen `TyShape::Slice(_)` is never linear.
pub law tok_is_linear_and_slice_is_nonlinear(elem: TyIx, lin_of: ghost fn(TyIx) -> bool)
    ensures ty_shape_is_linear_spec(TyShape::Tok, lin_of)
        && !ty_shape_is_linear_spec(TyShape::Slice(elem), lin_of)
    by crush([ty_shape_is_linear_spec]);
