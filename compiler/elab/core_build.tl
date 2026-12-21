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
    resolve_hir_unop, tag_structural_op, operand_ty_width,
};
use compiler::front::const_int::{int_binop, int_canon, int_fits, int_method};
use compiler::front::hir::{
    ARRAY_LEN_UNKNOWN, BuiltinAttrKind, FIELD_UNRESOLVED, ClauseKind, EffectAtom, HirArena, HirAttrKind, HirBinOp, HirByArg, HirByStep,
    HirClause, HirClauseId, HirEffectRow, HirExprId, HirExprKind, HirFieldId, HirGenericId,
    HirGenericKind, HirItemId, HirItemKind, HirLocalId, HirLoopId, HirMatchArm, HirMode, HirPatId, HirPatKind,
    HirQuantBinder, HirStmtId, HirStmtKind, HirTyId, HirType, HirUnOp, HirVariantId, IntKind, Linearity,
    LinkedCallee, TryLowerKind,
};
use compiler::front::modes::{ErasureKind, classify_erasure};
use compiler::front::parse::BinOp;
use compiler::front::resolve::DefId;
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use tcb::spec::tags::{OperandTy, is_lossless_as_pair};
use ir::dialect::{
    Bin, BitSet, ClauseName, CmpRel, CoreDX, CoreOp, ExtRef, ExternId, FunId, OpKey, PrimKey, Pt, Radix,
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
        let old: Vec<LocalSlot> = replace(&mut self.slots, Vec::new());
        for s in old.into_iter() {
            let s: LocalSlot = s;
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

    /// `agg` with each field that `arg_tys` gives a wider type taking that type. An enum slot's
    /// replaced type stays in its type list.
    fn widen_agg(&mut self, agg: TyIx, arg_tys: &[TyIx], is_enum: bool) -> (res: TyIx) with Alloc
        requires ty_table_topological_spec(self.types.view())
        ensures ty_table_topological_spec(self.types.view())
    {
        let listed = if is_enum { ty_enum_type_list(self.types.as_slice(), agg) } else { Option::None };
        let Option::Some(TyShape::Agg(r)) = self.types.get(agg.index() as usize) else { return agg; };
        let n = if listed.is_some() { r.len() - 1usize } else { r.len() };
        let mut widened: Vec<TyIx> = Vec::with_capacity(n + 1usize);
        for ri in 0usize..n {
            let Option::Some(t) = r.get(ri) else { return agg; };
            widened.push(*t);
        }
        // Replaced enum slot types, which the widened slots no longer show.
        let mut hidden: Vec<(usize, TyIx)> = Vec::new();
        for ri in 0usize..n {
            if ri >= arg_tys.len() { continue; }
            let cur_t = widened[ri];
            let cw = ty_shape_words_bounded(self.types.as_slice(), cur_t, 16u32);
            let aw = ty_shape_words_bounded(self.types.as_slice(), arg_tys[ri], 16u32);
            if aw > cw {
                widened[ri] = arg_tys[ri];
                hidden.push((ri, cur_t));
            }
        }
        if hidden.is_empty() {
            return agg;
        }
        if is_enum {
            // The types each payload slot holds besides its own.
            let mut others: Vec<Vec<TyIx>> = Vec::new();
            for i in 1usize..n {
                let mut rest: Vec<TyIx> = Vec::new();
                if let Option::Some(m) = listed {
                    if let Option::Some(TyShape::Agg(lists)) = self.types.get(m.index() as usize) {
                        if let Option::Some(l) = lists.get(i) {
                            if let Option::Some(TyShape::Agg(ts)) = self.types.get(l.index() as usize) {
                                for k in 1usize..ts.len() {
                                    if let Option::Some(t) = ts.get(k) { add_distinct_ty(&mut rest, *t); }
                                }
                            }
                        }
                    }
                }
                for h in 0usize..hidden.len() {
                    if hidden[h].0 == i { add_distinct_ty(&mut rest, hidden[h].1); }
                }
                others.push(rest);
            }
            self.push_type_list(&mut widened, &others);
        }
        self.intern_shape(TyShape::Agg(Radix::from_vec(widened)), false, Option::None)
    }

    /// Appends to `fields` (an enum's tag and payload slots) the type list (see `ty_is_type_list`)
    /// of the types `others[i]` that slot `i + 1` holds besides its own. Appends nothing when every
    /// slot holds one type.
    fn push_type_list(&mut self, fields: &mut Vec<TyIx>, others: &Vec<Vec<TyIx>>) with Alloc
        requires ty_table_topological_spec(self.types.view())
        ensures ty_table_topological_spec(self.types.view())
    {
        let mut mixed = false;
        for i in 0usize..others.len() {
            if others[i].len() > 0usize { mixed = true; }
        }
        if !mixed { return; }
        let empty = self.intern_shape(TyShape::Agg(Radix::from_vec(Vec::new())), false, Option::None);
        let mut lists: Vec<TyIx> = Vec::with_capacity(others.len() + 1usize);
        lists.push(empty);
        for i in 0usize..others.len()
            invariant ty_table_topological_spec(self.types.view())
        {
            let mut list = empty;
            if others[i].len() > 0usize {
                let mut entries: Vec<TyIx> = Vec::with_capacity(others[i].len() + 1usize);
                entries.push(empty);
                for k in 0usize..others[i].len() { entries.push(others[i][k]); }
                list = self.intern_shape(TyShape::Agg(Radix::from_vec(entries)), false, Option::None);
            }
            lists.push(list);
        }
        fields.push(self.intern_shape(TyShape::Agg(Radix::from_vec(lists)), false, Option::None));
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
                // An unknown (generic) length is modeled like a slice: nothing about it is assumed.
                let shape = if *len == ARRAY_LEN_UNKNOWN { TyShape::Slice(elem_ix) } else { TyShape::Arr(elem_ix, *len) };
                Option::Some(self.intern_shape(shape, false, Option::None))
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
                        // Ghost fields are erased; they follow all executable fields, so every
                        // executable field keeps its HIR index (a `Unit` holds an erased type).
                        let mut lowered_fields: Vec<TyIx> = Vec::with_capacity(fields.len());
                        let mut n_real: usize = 0usize;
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
                                        Option::Some(fix) => {
                                            lowered_fields.push(fix);
                                            n_real += 1usize;
                                        }
                                        Option::None => {
                                            if fld.mode != HirMode::Ghost {
                                                lowered_fields.push(self.intern_shape(TyShape::Unit, false, Option::None));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if n_real == 0usize {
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
                        // The types each slot holds besides its own (see `ty_is_type_list`).
                        let mut others: Vec<Vec<TyIx>> = Vec::with_capacity(max_fields);
                        for f_i in 0usize..max_fields
                            invariant ty_table_topological_spec(self.types.view())
                        {
                            let mut slot_ix: Option<TyIx> = Option::None;
                            let mut slot_words: u32 = 0u32;
                            let mut seen: Vec<TyIx> = Vec::new();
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
                                                    add_distinct_ty(&mut seen, fix);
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
                            let mut rest: Vec<TyIx> = Vec::new();
                            for k in 0usize..seen.len() {
                                if seen[k] != eff_ix { rest.push(seen[k]); }
                            }
                            others.push(rest);
                        }
                        self.push_type_list(&mut payload_fields, &others);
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

// An enum's union payload slot takes the type of its widest variant field, so another variant's
// type there is not a field type of the enum. Such an enum carries one more field after its slots,
// a zero-sized type list, so that a question asked of an enum's fields (does it hold a slice, an
// array, a token) is asked of every variant's payload:
//
//     E   = Agg([])                  no source type lowers to an empty aggregate
//     L_i = E, or Agg([E, T_1, ..])  the types slot `i` holds besides its own
//     M   = Agg([E, L_1, .., L_m])   the enum is `Agg([tag, slot_1, .., slot_m, M])`
//
// A type list is an empty aggregate, or an aggregate whose first field is one. It has no bytes.

/// Whether `ix` is a type list.
pub fn ty_is_type_list(types: &[TyShape], ix: TyIx) -> bool {
    if (ix.index() as usize) >= types.len() {
        return false;
    }
    match &types[ix.index() as usize] {
        TyShape::Agg(r) => match r.get(0usize) {
            Option::None => true,
            Option::Some(f) => (f.index() as usize) < types.len() && match &types[f.index() as usize] {
                TyShape::Agg(e) => e.len() == 0usize,
                _ => false,
            },
        },
        _ => false,
    }
}

/// The type list `M` of the enum type `agg`, when some slot of it holds values of several types.
pub fn ty_enum_type_list(types: &[TyShape], agg: TyIx) -> Option<TyIx> {
    if (agg.index() as usize) >= types.len() {
        return Option::None;
    }
    let TyShape::Agg(r) = &types[agg.index() as usize] else { return Option::None; };
    if r.len() < 2usize {
        return Option::None;
    }
    match r.get(r.len() - 1usize) {
        Option::Some(m) => if ty_is_type_list(types, *m) { Option::Some(*m) } else { Option::None },
        Option::None => Option::None,
    }
}

/// Whether field `i` of type `agg` is a union payload slot holding values of several types. Its own
/// type says nothing about the value there: a reader knows the variant, and so the type.
pub fn ty_is_union_slot(types: &[TyShape], agg: TyIx, i: usize) -> bool {
    let Option::Some(m) = ty_enum_type_list(types, agg) else { return false; };
    let TyShape::Agg(lists) = &types[m.index() as usize] else { return false; };
    let Option::Some(l) = lists.get(i) else { return false; };
    i > 0usize && (l.index() as usize) < types.len() && match &types[l.index() as usize] {
        TyShape::Agg(ts) => ts.len() > 1usize,
        _ => false,
    }
}

fn add_distinct_ty(tys: &mut Vec<TyIx>, t: TyIx) with Alloc {
    for k in 0usize..tys.len() {
        if tys[k] == t {
            return;
        }
    }
    tys.push(t);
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
            if ty_is_type_list(types, ix) {
                return 0u32;
            }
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

/// `ExtRef` raw tag, never given a name, marking a specification construct with no faithful `Core₀`
/// form. No translator can lower it, so obligations fail closed and it is never assumed.
pub const CORE_UNSUPPORTED_EXT: u64 = 0x554E_5355_5000_0000u64;

fn core_unsupported() -> CoreExpr with Alloc {
    CoreExpr::Call(ExtRef::from_raw(CORE_UNSUPPORTED_EXT), Vec::new())
}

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
    /// The HIR expression of a lemma call, which names what the call owes in `lemma_pres`.
    pub call_id: u32,
    /// Byte offset of the `assert` or lemma call in its source file, for failure messages.
    pub src_at: u32,
}

impl Drop for CorePointAssert {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CorePointAssert { fid: _, pt: _, expr, unfold_names, is_lemma: _, call_id: _, src_at: _ } = self;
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

/// First spec slot naming a ghost snapshot (`Param(k)` with `k >= 3000`). Slots below 1000 are
/// block parameters, `1000..2000` ghost parameters, and `2000..3000` quantifier binders.
pub const CORE_GHOST_SNAPSHOT_BASE: u32 = 3000u32;

/// A ghost `let` whose value mentions block-relative operands (`Param(k)` or `Res(r)`). Those
/// operands mean something else in any other block, so the verifier evaluates `expr` at `pt` and
/// binds it to the stable slot `slot`.
pub struct CoreGhostDef {
    pub fid: FunId,
    pub pt: Pt,
    pub slot: u32,
    pub expr: CoreExpr,
}

impl Drop for CoreGhostDef {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreGhostDef { fid: _, pt: _, slot: _, expr } = self;
        let _ = expr;
    }
}

/// True when `e` reads a block parameter or instruction result of the block it was lowered in.
fn core_expr_is_block_relative(e: &CoreExpr, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 {
        return true;
    }
    match e {
        CoreExpr::Val(CoreOpnd::Param(k)) => *k < 1000u32,
        CoreExpr::Val(CoreOpnd::Res(_)) => true,
        CoreExpr::Val(CoreOpnd::Lit(_)) | CoreExpr::Old(_) | CoreExpr::Result(_) => false,
        CoreExpr::Op(_, args) | CoreExpr::Call(_, args) => {
            for i in 0usize..args.len() {
                if core_expr_is_block_relative(&args[i], fuel - 1u32) {
                    return true;
                }
            }
            false
        }
    }
}

/// True when the place `eid` is rooted at a ghost local.
fn ghost_place_root(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Local(lid) => {
            (lid.index() as usize) < hir.locals.len() && hir.local(*lid).mode == HirMode::Ghost
        }
        HirExprKind::Unary { operand, .. } => ghost_place_root(hir, *operand, fuel - 1u32),
        HirExprKind::Field { base, .. } | HirExprKind::Index { base, .. } => ghost_place_root(hir, *base, fuel - 1u32),
        _ => false,
    }
}

/// What lowering would silently drop from an expression tree.
struct HirScan {
    /// Every `assert` statement's proposition. Closure bodies are excluded: an executable closure is
    /// rejected or holds no `assert`, and `ghost_closure_owes` reads a ghost one.
    asserts: Vec<HirExprId>,
    /// Every call, those of loop clauses too.
    calls: Vec<HirExprId>,
    /// Closures, names used as values and indexings, which nothing checks in ghost code.
    closures: Vec<HirExprId>,
    values: Vec<HirExprId>,
    indexes: Vec<HirExprId>,
    /// An assignment or `&mut` borrow of a ghost place, or a tree too deep to scan.
    mutates_ghost: bool,
    /// A proof block (`calc`, `induction`, `by`) or a failed node: nothing checks its claims here.
    opaque: bool,
    /// The code being scanned is ghost or erased, which Core0 does not lower.
    dropped: bool,
    /// Writes that may change ghost state: assignments, `&mut` borrows and `&mut` calls in code
    /// Core0 does not lower. Each must be one it models (see [`model_ghost_field_write`]).
    ghost_writes: Vec<HirExprId>,
}

impl Drop for HirScan {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirScan { asserts, calls, closures, values, indexes, mutates_ghost: _, opaque: _, dropped: _, ghost_writes } = self;
        let _ = (asserts, calls, closures, values, indexes, ghost_writes);
    }
}

fn new_hir_scan() -> HirScan {
    HirScan {
        asserts: Vec::new(), calls: Vec::new(), closures: Vec::new(), values: Vec::new(), indexes: Vec::new(),
        mutates_ghost: false, opaque: false, dropped: false, ghost_writes: Vec::new(),
    }
}

fn scan_hir_tree(hir: &HirArena, root: HirExprId) -> HirScan with Alloc {
    let mut scan = new_hir_scan();
    scan_hir(hir, root, &mut scan, 4096u32);
    scan
}

/// Whether Core0 drops the value of `eid` at mode `mode`: a ghost one that is not linear.
fn erased_value(hir: &HirArena, eid: HirExprId, mode: HirMode) -> bool {
    if (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let lin = if hir.is_ty_linear(hir.expr(eid).ty) { Linearity::Linear } else { Linearity::Discardable };
    classify_erasure(mode, lin) == ErasureKind::EraseGhost
}

/// The field `idx` of the struct type `ty`, references stripped: whether it is ghost, and its type
/// with the struct's type arguments put in.
fn struct_field(hir: &HirArena, ty: HirTyId, idx: usize) -> Option<(bool, HirTyId)> {
    let t = peel_ref_ty(hir, ty);
    if (t.index() as usize) >= hir.types.len() {
        return Option::None;
    }
    let HirType::Adt { item, args } = hir.ty(t) else { return Option::None; };
    if (item.index() as usize) >= hir.items.len() {
        return Option::None;
    }
    let it = hir.item(*item);
    let HirItemKind::Struct { fields, .. } = &it.kind else { return Option::None; };
    if idx >= fields.len() || (fields[idx].index() as usize) >= hir.fields.len() {
        return Option::None;
    }
    let fld = hir.field(fields[idx]);
    let mut fty = fld.ty;
    if (fty.index() as usize) < hir.types.len() {
        if let HirType::GenericParam(gid) = hir.ty(fty) {
            for gi in 0usize..it.generics.len() {
                if it.generics[gi].index() == gid.index() && gi < args.len() {
                    fty = args[gi];
                    break;
                }
            }
        }
    }
    Option::Some((fld.mode == HirMode::Ghost, fty))
}

/// The declared type of a local receiver or base, else the expression's.
fn place_ty(hir: &HirArena, eid: HirExprId) -> HirTyId {
    if (eid.index() as usize) >= hir.exprs.len() {
        return HirTyId(u32::MAX);
    }
    match &hir.expr(eid).kind {
        HirExprKind::Local(lid) => {
            if (lid.index() as usize) < hir.locals.len() { hir.local(*lid).ty } else { hir.expr(eid).ty }
        }
        _ => hir.expr(eid).ty,
    }
}

/// Whether the place `eid` holds only executable data: a machine integer, `bool` or `char` that is
/// a non-ghost local, or sits in non-ghost fields and elements below one. Writing it in ghost code
/// changes nothing the proof keeps.
fn exec_scalar_place(hir: &HirArena, eid: HirExprId) -> bool {
    if (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let ty = hir.expr(eid).ty;
    if (ty.index() as usize) >= hir.types.len() {
        return false;
    }
    let scalar = match hir.ty(ty) {
        HirType::Int(k) => int_kind_to_core(*k).is_some(),
        HirType::Bool | HirType::Char => true,
        _ => false,
    };
    if !scalar {
        return false;
    }
    let mut cur = eid;
    for _step in 0usize..64usize {
        if (cur.index() as usize) >= hir.exprs.len() {
            return false;
        }
        match &hir.expr(cur).kind {
            HirExprKind::Local(lid) => {
                return (lid.index() as usize) < hir.locals.len() && hir.local(*lid).mode != HirMode::Ghost;
            }
            HirExprKind::Field { base, field_index, .. } => {
                match struct_field(hir, place_ty(hir, *base), *field_index) {
                    Option::Some((false, _)) => cur = *base,
                    _ => return false,
                }
            }
            HirExprKind::Index { base, .. } => cur = *base,
            _ => return false,
        }
    }
    false
}

/// Whether a `&mut self` method on a value of type `ty` could change it: not a primitive, and not
/// a primitive ghost type such as `Seq`, whose methods return new values.
fn has_mutable_state(hir: &HirArena, ty: HirTyId) -> bool {
    let t = peel_ref_ty(hir, ty);
    if (t.index() as usize) >= hir.types.len() {
        return true;
    }
    match hir.ty(t) {
        HirType::Int(_) | HirType::Bool | HirType::Char | HirType::Str | HirType::Unit | HirType::Never => false,
        HirType::Adt { item, .. } => {
            if (item.index() as usize) >= hir.items.len() {
                return true;
            }
            match &hir.item(*item).kind {
                HirItemKind::Struct { fields, is_ghost, .. } => !(*is_ghost && fields.is_empty()),
                _ => true,
            }
        }
        _ => true,
    }
}

/// Whether the `k`th parameter of the function item `callee` is `&mut`.
fn takes_by_mut(hir: &HirArena, callee: HirItemId, k: usize) -> bool {
    if (callee.index() as usize) >= hir.items.len() {
        return false;
    }
    let HirItemKind::Fn { params, .. } = &hir.item(callee).kind else { return false; };
    if k >= params.len() || (params[k].index() as usize) >= hir.locals.len() {
        return false;
    }
    let pty = hir.local(params[k]).ty;
    (pty.index() as usize) < hir.types.len() && hir.ty(pty).is_mut_ref()
}

/// Records the write `eid` to the place `target`, unless it cannot change ghost state. Writes to
/// ghost locals are flagged by `mutates_ghost`.
fn note_ghost_write(hir: &HirArena, scan: &mut HirScan, eid: HirExprId, target: HirExprId) with Alloc {
    let mut place = target;
    if (place.index() as usize) < hir.exprs.len() {
        if let HirExprKind::Unary { op: HirUnOp::MutRef, operand, .. } = &hir.expr(place).kind {
            place = *operand;
        }
    }
    if !ghost_place_root(hir, place, 16u32) && !exec_scalar_place(hir, place) {
        scan.ghost_writes.push(eid);
    }
}

/// Scans `eid`, as code Core0 drops when `erased`.
fn scan_hir_erased(hir: &HirArena, eid: HirExprId, scan: &mut HirScan, fuel: u32, erased: bool) with Alloc
    decreases (fuel, 1u32)
{
    let was = scan.dropped;
    scan.dropped = was || erased;
    scan_hir(hir, eid, scan, fuel);
    scan.dropped = was;
}

fn scan_hir_opt(hir: &HirArena, eid: &Option<HirExprId>, scan: &mut HirScan, fuel: u32) with Alloc
    decreases (fuel, 1u32)
{
    if let Option::Some(e) = eid {
        scan_hir(hir, *e, scan, fuel);
    }
}

fn scan_hir_by_step(hir: &HirArena, step: &HirByStep, scan: &mut HirScan, fuel: u32) with Alloc
    decreases (fuel, 1u32)
{
    if fuel == 0u32 {
        scan.mutates_ghost = true;
        return;
    }
    let next = fuel - 1u32;
    match step {
        HirByStep::TacticCall { args, .. } => {
            for i in 0usize..args.len() {
                match &args[i] {
                    HirByArg::TermArg(e) | HirByArg::ComptimeVal(e) => scan_hir_named(hir, *e, scan, next),
                    HirByArg::TacArg(sub) => scan_hir_by_step(hir, sub, scan, next),
                    HirByArg::HintArg { .. } => {}
                }
            }
        }
        HirByStep::LawCall { args, .. } => {
            for i in 0usize..args.len() {
                scan_hir_opt(hir, &args[i], scan, next);
            }
        }
        HirByStep::HypRef { args, .. } => {
            for i in 0usize..args.len() {
                scan_hir(hir, args[i], scan, next);
            }
        }
        HirByStep::ProofExpr(e) => scan_hir_named(hir, *e, scan, next),
    }
}

/// Visits an argument of a `by` step, where a name alone names a lemma or a hypothesis.
fn scan_hir_named(hir: &HirArena, eid: HirExprId, scan: &mut HirScan, fuel: u32) with Alloc
    decreases (fuel, 0u32)
{
    if (eid.index() as usize) < hir.exprs.len() {
        if let HirExprKind::ItemRef { .. } = &hir.expr(eid).kind { return; }
    }
    scan_hir(hir, eid, scan, fuel);
}

/// Visits one statement, collecting the propositions of its `assert`s.
fn scan_hir_stmt(hir: &HirArena, sid: HirStmtId, scan: &mut HirScan, fuel: u32) with Alloc
    decreases (fuel, 1u32)
{
    if (sid.index() as usize) >= hir.stmts.len() {
        return;
    }
    match &hir.stmt(sid).kind {
        HirStmtKind::Let { init, else_block, is_ghost, .. } => {
            let mode = if *is_ghost { HirMode::Ghost }
                else if (init.index() as usize) < hir.exprs.len() { hir.expr(*init).mode }
                else { HirMode::Exec };
            scan_hir_erased(hir, *init, scan, fuel, erased_value(hir, *init, mode));
            scan_hir_opt(hir, else_block, scan, fuel);
        }
        HirStmtKind::Assert { prop, by_step, .. } => {
            scan.asserts.push(*prop);
            let was = scan.dropped;
            scan.dropped = true;
            scan_hir(hir, *prop, scan, fuel);
            if let Option::Some(b) = by_step {
                scan_hir_by_step(hir, b, scan, fuel);
            }
            scan.dropped = was;
        }
        HirStmtKind::GhostStmt(e) => {
            let lin = (e.index() as usize) < hir.exprs.len() && hir.is_ty_linear(hir.expr(*e).ty);
            scan_hir_erased(hir, *e, scan, fuel, !lin);
        }
        HirStmtKind::Defer(e) => scan_hir(hir, *e, scan, fuel),
        HirStmtKind::Expr { expr, .. } => {
            let mode = if (expr.index() as usize) < hir.exprs.len() { hir.expr(*expr).mode } else { HirMode::Exec };
            scan_hir_erased(hir, *expr, scan, fuel, erased_value(hir, *expr, mode));
        }
        HirStmtKind::LocalItem(_) => {}
    }
}

/// Statements after a terminator are not lowered because they never run, so their `assert`s hold
/// vacuously and their writes change nothing.
fn mark_dead_asserts(hir: &HirArena, builder: &mut CoreFunBuilder, stmts: &Vec<HirStmtId>, from: usize, tail: &Option<HirExprId>) with Alloc {
    let mut scan = new_hir_scan();
    for i in from..stmts.len() {
        scan_hir_stmt(hir, stmts[i], &mut scan, 4096u32);
    }
    scan_hir_opt(hir, tail, &mut scan, 4096u32);
    for i in 0usize..scan.asserts.len() {
        builder.checked_asserts.push(scan.asserts[i]);
    }
    for i in 0usize..scan.ghost_writes.len() {
        builder.modeled_writes.push(scan.ghost_writes[i]);
    }
    for i in 0usize..scan.calls.len() {
        builder.spec_sink.seen_calls.push(scan.calls[i]);
        builder.spec_sink.accounted.push(scan.calls[i]);
    }
}

fn scan_hir_clause(hir: &HirArena, cid: HirClauseId, scan: &mut HirScan, fuel: u32) with Alloc
    decreases (fuel, 1u32)
{
    if (cid.index() as usize) < hir.clauses.len() {
        scan_hir(hir, hir.clause(cid).expr, scan, fuel);
    }
}

fn scan_hir_loop_clauses(hir: &HirArena, invariants: &Vec<HirClauseId>, decreases: &Option<HirClauseId>,
    scan: &mut HirScan, fuel: u32) with Alloc
    decreases (fuel, 2u32)
{
    for i in 0usize..invariants.len() {
        scan_hir_clause(hir, invariants[i], scan, fuel);
    }
    if let Option::Some(d) = decreases {
        scan_hir_clause(hir, *d, scan, fuel);
    }
}

/// Visits every subexpression and statement of `eid`. The match is exhaustive so that a new
/// expression form cannot hide an `assert` or a ghost assignment.
fn scan_hir(hir: &HirArena, eid: HirExprId, scan: &mut HirScan, fuel: u32) with Alloc
    decreases (fuel, 0u32)
{
    if fuel == 0u32 {
        scan.mutates_ghost = true;
        return;
    }
    if (eid.index() as usize) >= hir.exprs.len() {
        return;
    }
    let next = fuel - 1u32;
    match &hir.expr(eid).kind {
        HirExprKind::LitInt { .. }
        | HirExprKind::LitBool(_)
        | HirExprKind::LitChar(_)
        | HirExprKind::LitStr(_)
        | HirExprKind::Local(_)
        | HirExprKind::Old(_)
        | HirExprKind::Continue { .. }
        | HirExprKind::Trap(_)
        | HirExprKind::Unreachable
        | HirExprKind::Todo => {}
        HirExprKind::ItemRef { .. } => scan.values.push(eid),
        HirExprKind::Closure { .. } => scan.closures.push(eid),
        HirExprKind::Error => scan.opaque = true,
        HirExprKind::Call { callee, args, .. } => {
            scan.calls.push(eid);
            for i in 0usize..args.len() {
                let (a, is_ghost_arg) = args[i];
                let erased = erased_call_arg(hir, a, is_ghost_arg);
                // The callee writes a `&mut` parameter; a dropped call or argument loses that.
                if (scan.dropped || erased) && takes_by_mut(hir, *callee, i) {
                    note_ghost_write(hir, scan, eid, a);
                }
                scan_hir_erased(hir, a, scan, next, erased);
            }
        }
        HirExprKind::Perform { args, .. } => {
            for i in 0usize..args.len() {
                let (a, is_ghost_arg) = args[i];
                scan_hir_erased(hir, a, scan, next, erased_call_arg(hir, a, is_ghost_arg));
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            scan.calls.push(eid);
            if !hir.callee_is_field_of_receiver(*callee_expr, args) {
                scan_hir(hir, *callee_expr, scan, next);
            } else if scan.dropped && (callee_expr.index() as usize) < hir.exprs.len() {
                if let HirExprKind::Field { base, field_name: Option::Some(nm), .. } = &hir.expr(*callee_expr).kind {
                    let mut ms = String::new();
                    format_name_core(nm, &mut ms);
                    if names_contain(&hir.mut_methods, ms.as_str()) && has_mutable_state(hir, place_ty(hir, *base)) {
                        note_ghost_write(hir, scan, eid, *base);
                    }
                }
            }
            for i in 0usize..args.len() {
                let (a, is_ghost_arg) = args[i];
                scan_hir_erased(hir, a, scan, next, erased_call_arg(hir, a, is_ghost_arg));
            }
        }
        HirExprKind::GhostBlock(expr) => {
            let lin = hir.is_ty_linear(hir.expr(eid).ty);
            scan_hir_erased(hir, *expr, scan, next, !lin);
        }
        HirExprKind::TryOp { expr, .. }
        | HirExprKind::Cast { expr, .. }
        | HirExprKind::Narrow { expr, .. }
        | HirExprKind::Repeat { elem: expr, .. } => scan_hir(hir, *expr, scan, next),
        HirExprKind::Field { base, .. } => {
            if spec_is_unit_tuple(hir, *base) { scan.values.push(eid); }
            scan_hir(hir, *base, scan, next);
        }
        HirExprKind::Index { base, index } => {
            scan.indexes.push(eid);
            scan_hir(hir, *base, scan, next);
            scan_hir(hir, *index, scan, next);
        }
        HirExprKind::Binary { lhs, rhs, .. }
        | HirExprKind::Returns { call: lhs, expected: rhs, .. } => {
            scan_hir(hir, *lhs, scan, next);
            scan_hir(hir, *rhs, scan, next);
        }
        HirExprKind::Loop { body, invariants, decreases, .. } => {
            scan_hir_loop_clauses(hir, invariants, decreases, scan, next);
            scan_hir(hir, *body, scan, next);
        }
        HirExprKind::While { cond, body, invariants, decreases, .. } => {
            scan_hir_loop_clauses(hir, invariants, decreases, scan, next);
            scan_hir(hir, *cond, scan, next);
            scan_hir(hir, *body, scan, next);
        }
        HirExprKind::For { iter_expr, body, invariants, decreases, .. } => {
            scan_hir_loop_clauses(hir, invariants, decreases, scan, next);
            scan_hir(hir, *iter_expr, scan, next);
            scan_hir(hir, *body, scan, next);
        }
        HirExprKind::Unary { op, operand, .. } => {
            if *op == HirUnOp::MutRef {
                if ghost_place_root(hir, *operand, 16u32) {
                    scan.mutates_ghost = true;
                }
                if scan.dropped {
                    note_ghost_write(hir, scan, eid, *operand);
                }
            }
            scan_hir(hir, *operand, scan, next);
        }
        HirExprKind::Assign { lhs, rhs, .. } => {
            if ghost_place_root(hir, *lhs, 16u32) {
                scan.mutates_ghost = true;
            }
            if scan.dropped || hir.expr(eid).mode == HirMode::Ghost {
                note_ghost_write(hir, scan, eid, *lhs);
            }
            scan_hir(hir, *lhs, scan, next);
            scan_hir(hir, *rhs, scan, next);
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            scan_hir(hir, *base, scan, next);
            scan_hir_opt(hir, lo, scan, next);
            scan_hir_opt(hir, hi, scan, next);
        }
        HirExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() {
                let (_, f) = fields[i];
                let erased = (f.index() as usize) < hir.exprs.len() && match &hir.expr(f).kind {
                    HirExprKind::GhostBlock(_) => true,
                    _ => erased_value(hir, f, hir.expr(f).mode),
                };
                scan_hir_erased(hir, f, scan, next, erased);
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) | HirExprKind::Quote { splices: es, .. } => {
            for i in 0usize..es.len() {
                scan_hir(hir, es[i], scan, next);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for i in 0usize..stmts.len() {
                scan_hir_stmt(hir, stmts[i], scan, next);
            }
            scan_hir_opt(hir, tail, scan, next);
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            scan_hir(hir, *cond, scan, next);
            scan_hir(hir, *then_branch, scan, next);
            scan_hir_opt(hir, else_branch, scan, next);
        }
        HirExprKind::Match { scrutinee, arms } => {
            scan_hir(hir, *scrutinee, scan, next);
            for i in 0usize..arms.len() {
                // Guards are not lowered.
                if let Option::Some(g) = arms[i].guard {
                    scan_hir_erased(hir, g, scan, next, true);
                }
                scan_hir(hir, arms[i].body, scan, next);
            }
        }
        HirExprKind::Handle { scrutinee, arms, .. } => {
            scan_hir(hir, *scrutinee, scan, next);
            for i in 0usize..arms.len() {
                scan_hir(hir, arms[i].body, scan, next);
            }
        }
        HirExprKind::Resume { value } | HirExprKind::Return { value } | HirExprKind::Break { value, .. } => {
            scan_hir_opt(hir, value, scan, next);
        }
        HirExprKind::Quant { binders, body, .. } => {
            for i in 0usize..binders.len() {
                if let HirQuantBinder::Bounded { domain, .. } = &binders[i] {
                    scan_hir(hir, *domain, scan, next);
                }
            }
            scan_hir(hir, *body, scan, next);
        }
        HirExprKind::Calc { .. } | HirExprKind::Induction { .. } => scan.opaque = true,
        HirExprKind::ByExpr(b) => {
            let was = scan.dropped;
            scan.dropped = true;
            scan_hir_by_step(hir, b, scan, next);
            scan.dropped = was;
        }
    }
}

/// Whether Core0 drops the call argument `eid`.
fn erased_call_arg(hir: &HirArena, eid: HirExprId, is_ghost_arg: bool) -> bool {
    let mode = if is_ghost_arg { HirMode::Ghost }
        else if (eid.index() as usize) < hir.exprs.len() { hir.expr(eid).mode }
        else { HirMode::Exec };
    erased_value(hir, eid, mode)
}

/// True when an erased (ghost) expression assigns or mutably borrows a ghost local. Such updates
/// are not lowered, so every fact about that local would be stale.
fn erased_expr_mutates_ghost(hir: &HirArena, eid: HirExprId) -> bool with Alloc {
    scan_hir_tree(hir, eid).mutates_ghost
}

fn expr_id_listed(list: &Vec<HirExprId>, id: HirExprId) -> bool {
    for i in 0usize..list.len() {
        if list[i].index() == id.index() {
            return true;
        }
    }
    false
}

/// Shared sink collecting quantifier binder metadata and `ExtRef -> path` names while lowering `CoreExpr`.
pub struct CoreSpecSink {
    pub quant_metas: Vec<CoreQuantMeta>,
    pub spec_ext_names: Vec<(u64, String)>,
    pub next_qslot: u32,
    /// Result binder local -> return part index of the function whose clauses are being lowered.
    pub result_lids: Vec<(HirLocalId, u32)>,
    /// Parameter local -> entry slot (`old(x)` reads the value at function entry, never the
    /// current value of `x`).
    pub entry_slots: Vec<(HirLocalId, u32)>,
    /// While lowering a struct `invariant`, the value `self` stands for.
    pub self_subst: Option<CoreExpr>,
    /// The path condition of what is being lowered: the left operand of `&&` or `==>` around it,
    /// the negated one of `||`, the branch of an `if` or `match` and the `assert`s before it in a
    /// block.
    pub guards: Vec<CoreExpr>,
    /// What the calls lowered since the last take owe (`spec_owe_call`), each under its path
    /// condition. Whoever lowers a clause or statement proves them where it stands.
    pub owed: Vec<CoreExpr>,
    /// Set while lowering ghost statements: what a `law` call owes goes to `lemma_owed`.
    pub split_lemmas: bool,
    /// What the `law` calls of ghost statements owe, by the call's expression: proved by the
    /// function model, which applies them, or else by the safety walk.
    pub lemma_owed: Vec<(u32, CoreExpr)>,
    /// Calls lowered, so none of them escapes the accounting of `pcc_owes_unmet`.
    pub seen_calls: Vec<HirExprId>,
    /// Calls of methods by name whose `requires` the lowering owes, and those that never run.
    pub accounted: Vec<HirExprId>,
    /// Set while lowering a callee's `requires` at a call: the callee proves what they owe.
    pub quiet: bool,
    /// Functions of other files called in specification positions, whose `requires` nothing here
    /// checks.
    pub foreign_calls: Vec<String>,
}

impl Drop for CoreSpecSink {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreSpecSink { quant_metas, spec_ext_names, next_qslot: _, result_lids, entry_slots, self_subst,
            guards, owed, split_lemmas: _, lemma_owed, seen_calls, accounted, quiet: _, foreign_calls } = self;
        let _ = (quant_metas, spec_ext_names, result_lids, entry_slots, self_subst);
        let _ = (guards, owed, lemma_owed, seen_calls, accounted, foreign_calls);
    }
}

impl CoreSpecSink {
    pub fn new() -> CoreSpecSink {
        CoreSpecSink {
            quant_metas: Vec::new(),
            spec_ext_names: Vec::new(),
            next_qslot: 0u32,
            result_lids: Vec::new(),
            entry_slots: Vec::new(),
            self_subst: Option::None,
            guards: Vec::new(),
            owed: Vec::new(),
            split_lemmas: false,
            lemma_owed: Vec::new(),
            seen_calls: Vec::new(),
            accounted: Vec::new(),
            quiet: false,
            foreign_calls: Vec::new(),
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
    /// Loop-head blocks of `for x in lo..hi` loops.
    pub range_for_heads: Vec<u32>,
    /// Constructs in this function that have no faithful Core0 model (verification fails).
    pub unverified: Vec<String>,
    /// Propositions of the `assert` statements recorded as obligations.
    pub checked_asserts: Vec<HirExprId>,
    /// Writes Core0 lowers or models, or that never run (see [`HirScan::ghost_writes`]).
    pub modeled_writes: Vec<HirExprId>,
    /// Locals written so far, in lowering order: a call argument read before a later argument
    /// wrote its local is stale.
    pub write_log: Vec<HirLocalId>,
    /// Struct `invariant` obligations at construction and field-update points `(pt, expr)`, with
    /// `Result(0)` standing for the value the instruction at `pt` produces.
    pub make_invariants: Vec<(Pt, CoreExpr)>,
    /// Preconditions owed by calls in ghost code, proved at `pt`.
    pub point_pres: Vec<(Pt, CoreExpr)>,
    /// Preconditions owed by the `law` calls of ghost statements at `pt`, by call expression.
    pub lemma_pres: Vec<(Pt, u32, CoreExpr)>,
    /// Ghost snapshot definitions `(pt, slot, expr)` (see [`CoreGhostDef`]).
    pub ghost_defs: Vec<(Pt, u32, CoreExpr)>,
    /// Quantifier & spec-ext name sink for clauses/asserts lowered inside this function.
    pub spec_sink: CoreSpecSink,
    /// Deferred blocks of the enclosing lexical scopes, outermost first.
    pub defers: Vec<HirExprId>,
    /// Loop depth at which the deferred block being lowered sits (`usize::MAX` outside one):
    /// it may not leave a loop outside itself.
    pub defer_barrier: usize,
    /// Next synthetic local id for held temporaries.
    pub next_tmp: u32,
    /// Locals bound by reference into another value; writing them would not write the original.
    pub mut_ref_binds: Vec<HirLocalId>,
    /// `&` locals made from a `&mut` value. Each holds the value it borrows: re-pointing it binds
    /// it anew, and nothing may write through it.
    pub shared_views: Vec<HirLocalId>,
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
            range_for_heads,
            unverified,
            checked_asserts,
            modeled_writes,
            write_log,
            make_invariants,
            point_pres,
            lemma_pres,
            ghost_defs,
            spec_sink,
            defers,
            defer_barrier: _,
            next_tmp: _,
            mut_ref_binds,
            shared_views,
        } = self;
        let _ = (drafts, sites, contract, heads, ty_builder, exts, names, env, mut_havoc_pts, ghost_field_exprs, point_asserts, make_metas, ghost_call_args, short_circuit_blks, mut_aliases, spec_sink, defers, mut_ref_binds, shared_views);
        let _ = (range_for_heads, unverified, checked_asserts, modeled_writes, write_log, make_invariants, ghost_defs, point_pres, lemma_pres);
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
            range_for_heads: Vec::new(),
            unverified: Vec::new(),
            checked_asserts: Vec::new(),
            modeled_writes: Vec::new(),
            write_log: Vec::new(),
            make_invariants: Vec::new(),
            point_pres: Vec::new(),
            lemma_pres: Vec::new(),
            ghost_defs: Vec::new(),
            spec_sink: CoreSpecSink::new(),
            defers: Vec::new(),
            defer_barrier: 0xffff_ffff_ffff_ffffusize,
            next_tmp: 0u32,
            mut_ref_binds: Vec::new(),
            shared_views: Vec::new(),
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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

    /// Whether the block receiving instructions is already terminated (the code being lowered is
    /// unreachable).
    pub fn is_cur_sealed(&self) -> bool {
        let cur_idx = self.current.raw() as usize;
        cur_idx < self.drafts.len() && self.drafts[cur_idx].is_sealed()
    }

    /// Seals `self.current` with an unconditional `Term::Jump(Edge { to, args })`.
    pub fn seal_jump(&mut self, to: BlockId, args: Vec<CoreOpndX>) with Alloc
        requires (to.raw() as usize) < self.drafts.len()
        ensures true
    {
        let cur_idx = self.current.raw() as usize;
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
        if cur_idx < self.drafts.len() && !self.drafts[cur_idx].is_sealed() {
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
/// Marks the local holding `opnd` as consumed by a `SetField`/`Update`.  Only linear values are
/// consumed: every other value is an SSA value that stays valid, and several locals may hold the
/// same one (`let t = s;`), so dropping one of them from the live set would lose its value.
fn mark_opnd_consumed_in_env(env: &mut BlockEnv, opnd: &CoreOpndX) {
    let mut target_local: Option<HirLocalId> = Option::None;
    for i in 0usize..env.slots.len() {
        if !env.slots[i].consumed && env.slots[i].is_linear && env.slots[i].opnd == *opnd {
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
pub fn push_u64_dec_core(out: &mut String, n: u64) with Alloc {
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

/// `(Sg, W)` of a machine integer HIR type (through references), `Some(None)` for `Nat`/`Int`, and
/// `None` for every other type.
fn spec_ty_int_kind(hir: &HirArena, ty: HirTyId) -> Option<Option<(Sg, W)>> {
    let mut cur = ty;
    let mut peel: u32 = 0u32;
    while peel < 4u32 decreases 4u32 - peel {
        peel += 1u32;
        if (cur.index() as usize) >= hir.types.len() {
            return Option::None;
        }
        match hir.ty(cur) {
            HirType::Int(k) => return Option::Some(int_kind_to_core(*k)),
            HirType::Ref { inner, .. } | HirType::MutRef(inner) => { cur = *inner; }
            _ => return Option::None,
        }
    }
    Option::None
}

fn spec_expr_int_kind(hir: &HirArena, eid: HirExprId) -> Option<Option<(Sg, W)>> {
    if (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    spec_ty_int_kind(hir, hir.expr(eid).ty)
}

/// Element kind of a sequence: a slice, array, `Vec` or `Seq`, or a view or update of one.
fn spec_elem_kind(hir: &HirArena, eid: HirExprId, fuel: u32) -> Option<Option<(Sg, W)>> with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    if let HirExprKind::CallValue { callee_expr, args: _ } = &hir.expr(eid).kind {
        if (callee_expr.index() as usize) < hir.exprs.len() {
            if let HirExprKind::Field { base, field_name, .. } = &hir.expr(*callee_expr).kind {
                if let Option::Some(fn_nm) = field_name {
                    let mut ms = String::new();
                    format_name_core(fn_nm, &mut ms);
                    if ms.as_str() == "view" || ms.as_str() == "as_slice" || ms.as_str() == "subrange"
                        || ms.as_str() == "push" || ms.as_str() == "set" || ms.as_str() == "swap" || ms.as_str() == "append"
                    {
                        return spec_elem_kind(hir, *base, fuel - 1u32);
                    }
                }
            }
        }
    }
    spec_ty_elem_kind(hir, hir.expr(eid).ty)
}

/// Element kind of a sequence type: a slice, array, `Vec` or `Seq`.
fn spec_ty_elem_kind(hir: &HirArena, ty: HirTyId) -> Option<Option<(Sg, W)>> {
    let mut cur = ty;
    let mut peel: u32 = 0u32;
    while peel < 4u32 decreases 4u32 - peel {
        peel += 1u32;
        if (cur.index() as usize) >= hir.types.len() {
            return Option::None;
        }
        match hir.ty(cur) {
            HirType::Slice(e) => return spec_ty_int_kind(hir, *e),
            HirType::Array { elem, .. } => return spec_ty_int_kind(hir, *elem),
            HirType::Adt { args, .. } => {
                if args.len() >= 1usize {
                    return spec_ty_int_kind(hir, args[0usize]);
                }
                return Option::None;
            }
            HirType::Ref { inner, .. } | HirType::MutRef(inner) => { cur = *inner; }
            _ => return Option::None,
        }
    }
    Option::None
}

/// `true` for a model `view`, or a sequence built from one. Anything else is taken for a machine
/// container, so an unrecognised sequence length owes the machine's no-trap proof.
fn spec_is_model_seq(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let HirExprKind::CallValue { callee_expr, args: _ } = &hir.expr(eid).kind else {
        return false;
    };
    if (callee_expr.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let HirExprKind::Field { base, field_name, .. } = &hir.expr(*callee_expr).kind else {
        return false;
    };
    let Option::Some(fn_nm) = field_name else {
        return false;
    };
    let mut ms = String::new();
    format_name_core(fn_nm, &mut ms);
    if ms.as_str() == "view" {
        return true;
    }
    (ms.as_str() == "push" || ms.as_str() == "set" || ms.as_str() == "swap" || ms.as_str() == "append"
        || ms.as_str() == "subrange") && spec_is_model_seq(hir, *base, fuel - 1u32)
}

/// `spec_expr_int_kind`, reading the kind of an integer method call off its receiver (the recorded
/// type of such a call inside a specification is not always the method's result type), and deriving
/// it from the parts of an expression the checker recorded no type for.
fn spec_value_kind(hir: &HirArena, eid: HirExprId, fuel: u32) -> Option<Option<(Sg, W)>> with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    if let HirExprKind::CallValue { callee_expr, args: _ } = &hir.expr(eid).kind {
        if (callee_expr.index() as usize) < hir.exprs.len() {
            if let HirExprKind::Field { base, field_name, .. } = &hir.expr(*callee_expr).kind {
                // A unit base is an unresolved path call such as `crate::m::f(..)`, not a method.
                let is_path = (base.index() as usize) < hir.exprs.len()
                    && match &hir.expr(*base).kind { HirExprKind::TupleLit(es) => es.len() == 0usize, _ => false };
                if let Option::Some(fn_nm) = field_name {
                    let mut ms = String::new();
                    if !is_path { format_name_core(fn_nm, &mut ms); }
                    if ms.as_str() == "index_at" {
                        return spec_elem_kind(hir, *base, fuel - 1u32);
                    }
                    if ms.as_str() == "len" {
                        // A sequence's length is a `Nat`; a machine container's is a `usize`.
                        if spec_is_model_seq(hir, *base, fuel - 1u32) {
                            return Option::Some(Option::None);
                        }
                        return Option::Some(Option::Some((Sg::U, W::W64)));
                    }
                    let sign = if ms.as_str() == "cast_unsigned" {
                        Option::Some(Sg::U)
                    } else if ms.as_str() == "cast_signed" {
                        Option::Some(Sg::S)
                    } else {
                        Option::None
                    };
                    let same = ms.as_str() == "wrapping_add" || ms.as_str() == "wrapping_sub" || ms.as_str() == "wrapping_mul"
                        || ms.as_str() == "wrapping_neg" || ms.as_str() == "wrapping_shl" || ms.as_str() == "wrapping_shr"
                        || ms.as_str() == "saturating_add" || ms.as_str() == "saturating_sub" || ms.as_str() == "saturating_mul";
                    if same || sign.is_some() {
                        let recv = spec_value_kind(hir, *base, fuel - 1u32);
                        if let Option::Some(Option::Some((sg, w))) = recv {
                            let rsg = match sign { Option::Some(s) => s, Option::None => sg };
                            return Option::Some(Option::Some((rsg, w)));
                        }
                        return Option::None;
                    }
                }
            }
        }
    }
    let next = fuel - 1u32;
    if let Option::Some(k) = spec_op_kind(hir, eid, next) {
        return Option::Some(Option::Some(k));
    }
    if !spec_ty_unrecorded(hir, eid) {
        return spec_expr_int_kind(hir, eid);
    }
    match &hir.expr(eid).kind {
        HirExprKind::If { cond: _, then_branch, else_branch: Option::Some(e) } => spec_join_kind(hir, *then_branch, *e, next),
        HirExprKind::Block { stmts: _, tail: Option::Some(t) } => spec_value_kind(hir, *t, next),
        HirExprKind::Match { scrutinee: _, arms } => {
            if arms.len() == 0usize {
                return Option::None;
            }
            let first = arms[0usize].body;
            let mut kind = spec_value_kind(hir, first, next);
            for i in 1usize..arms.len() {
                kind = match (kind, spec_join_kind(hir, first, arms[i].body, next)) {
                    (Option::Some(_), Option::Some(k)) => Option::Some(k),
                    _ => Option::None,
                };
            }
            kind
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag: _ } => match *op {
            HirBinOp::Add | HirBinOp::Sub | HirBinOp::Mul | HirBinOp::Div | HirBinOp::Rem
            | HirBinOp::BitAnd | HirBinOp::BitOr | HirBinOp::BitXor => spec_join_kind(hir, *lhs, *rhs, next),
            HirBinOp::Shl | HirBinOp::Shr => spec_value_kind(hir, *lhs, next),
            _ => Option::None,
        },
        HirExprKind::Unary { op, operand, surf_tag: _ } => match *op {
            HirUnOp::Neg | HirUnOp::Not | HirUnOp::Deref | HirUnOp::Ref | HirUnOp::MutRef => spec_value_kind(hir, *operand, next),
        },
        HirExprKind::Index { base, index: _ } => spec_elem_kind(hir, *base, next),
        HirExprKind::Call { callee, .. } => {
            if ((*callee).index() as usize) >= hir.items.len() {
                return Option::None;
            }
            match &hir.item(*callee).kind {
                HirItemKind::Fn { ret_ty, .. } => spec_ty_int_kind(hir, *ret_ty),
                _ => Option::None,
            }
        }
        HirExprKind::ItemRef { item, ty_args: _ } => {
            if ((*item).index() as usize) >= hir.items.len() {
                return Option::None;
            }
            match &hir.item(*item).kind {
                HirItemKind::Const { ty, .. } => spec_ty_int_kind(hir, *ty),
                _ => Option::None,
            }
        }
        _ => Option::None,
    }
}

/// `true` when the checker recorded no type for `eid`, looking through references.
fn spec_ty_unrecorded(hir: &HirArena, eid: HirExprId) -> bool {
    if (eid.index() as usize) >= hir.exprs.len() {
        return true;
    }
    let mut cur = hir.expr(eid).ty;
    let mut peel: u32 = 0u32;
    while peel < 4u32 decreases 4u32 - peel {
        peel += 1u32;
        if (cur.index() as usize) >= hir.types.len() {
            return true;
        }
        match hir.ty(cur) {
            HirType::Error => return true,
            HirType::Ref { inner, .. } | HirType::MutRef(inner) => { cur = *inner; }
            _ => return false,
        }
    }
    true
}

/// `true` for an integer literal, possibly negated or wrapped in a block.
fn spec_is_int_literal(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(eid).kind {
        HirExprKind::LitInt { .. } => true,
        HirExprKind::Block { stmts: _, tail: Option::Some(t) } => spec_is_int_literal(hir, *t, fuel - 1u32),
        HirExprKind::Unary { op: HirUnOp::Neg, operand, surf_tag: _ } => spec_is_int_literal(hir, *operand, fuel - 1u32),
        _ => false,
    }
}

/// The kind of a value that is `a` or `b`; a literal takes the other side's kind.
fn spec_join_kind(hir: &HirArena, a: HirExprId, b: HirExprId, fuel: u32) -> Option<Option<(Sg, W)>> with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return Option::None;
    }
    let ka = spec_value_kind(hir, a, fuel - 1u32);
    let kb = spec_value_kind(hir, b, fuel - 1u32);
    if kb.is_some() && spec_is_int_literal(hir, a, fuel) {
        return kb;
    }
    if ka.is_some() && spec_is_int_literal(hir, b, fuel) {
        return ka;
    }
    match (ka, kb) {
        (Option::Some(Option::Some((sa, wa))), Option::Some(Option::Some((sb, wb)))) => {
            if sa == sb && wa == wb { Option::Some(Option::Some((sa, wa))) } else { Option::None }
        }
        (Option::Some(Option::None), Option::Some(Option::None)) => Option::Some(Option::None),
        _ => Option::None,
    }
}

/// What `lhs op rhs` is computed on: `Some(Some(kind))` a machine integer of that kind,
/// `Some(None)` `Nat`/`Int`, and `None` when the operands do not say or mix the two. A literal
/// takes the other operand's kind.
fn spec_arith_kind(hir: &HirArena, lhs: HirExprId, rhs: HirExprId) -> Option<Option<(Sg, W)>> with Alloc {
    let kl = spec_value_kind(hir, lhs, 8u32);
    let kr = spec_value_kind(hir, rhs, 8u32);
    let ll = spec_is_int_literal(hir, lhs, 8u32);
    let rl = spec_is_int_literal(hir, rhs, 8u32);
    if ll && !rl {
        return kr;
    }
    if rl && !ll {
        return kl;
    }
    match (kl, kr) {
        (Option::Some(Option::Some((sa, wa))), Option::Some(Option::Some((sb, wb)))) => {
            if sa == sb && wa == wb { kl } else { Option::None }
        }
        (Option::Some(Option::None), Option::Some(Option::None)) => kl,
        _ => Option::None,
    }
}

/// `e`, meaningful only when it fits `w` unsigned bits (the machine traps otherwise).
fn spec_fits(w: W, e: CoreExpr) -> CoreExpr with Alloc {
    CoreExpr::Op(SpecOp::WordOp(CoreOp::Narrow(Sg::U, W::W64, Sg::U, w)), Vec::from([e]))
}

/// A cast operand that has to fit `w`. A bare difference is kept apart, so that it does not pass
/// for a machine subtraction, which owes no fit of its own.
fn spec_cast_fits(w: W, e: CoreExpr) -> CoreExpr with Alloc {
    let is_sub = match &e {
        CoreExpr::Op(o, _) => *o == SpecOp::IntSub,
        _ => false,
    };
    spec_fits(w, if is_sub { spec_fits(W::W64, e) } else { e })
}

/// `true` when nothing records what kind of value `eid` is, so its signedness is unknown.
fn spec_kind_unknown(hir: &HirArena, eid: HirExprId) -> bool with Alloc {
    spec_value_kind(hir, eid, 8u32).is_none() && spec_ty_unrecorded(hir, eid)
}

fn spec_width_max(w: W) -> u64 {
    match w {
        W::W8 => 0xffu64,
        W::W16 => 0xffffu64,
        W::W32 => 0xffff_ffffu64,
        W::W64 => 0xffff_ffff_ffff_ffffu64,
    }
}

fn spec_width_bits(w: W) -> u64 {
    match w {
        W::W8 => 8u64,
        W::W16 => 16u64,
        W::W32 => 32u64,
        W::W64 => 64u64,
    }
}

fn spec_word(w: W, v: u64) -> CoreExpr {
    CoreExpr::Val(CoreOpnd::Lit(Val::Word(w, v)))
}

/// `ExtRef` marker of a definedness condition quantified over the binders of quantifier `q_id`.
pub const CORE_DEF_FORALL_EXT_BASE: u64 = 0x4445_4651_0000_0000u64;

fn spec_lit(e: &CoreExpr) -> Option<u64> {
    match e {
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, n))) => Option::Some(*n),
        _ => Option::None,
    }
}

fn spec_op2(op: SpecOp, a: CoreExpr, b: CoreExpr) -> CoreExpr with Alloc {
    CoreExpr::Op(op, Vec::from([a, b]))
}

fn spec_not(c: &CoreExpr) -> CoreExpr with Alloc {
    CoreExpr::Op(SpecOp::Not, Vec::from([c.clone()]))
}

fn spec_and_def(a: Option<CoreExpr>, b: Option<CoreExpr>) -> Option<CoreExpr> with Alloc {
    match (a, b) {
        (Option::Some(x), Option::Some(y)) => Option::Some(spec_op2(SpecOp::And, x, y)),
        (Option::Some(x), Option::None) => Option::Some(x),
        (Option::None, y) => y,
    }
}

fn spec_imp_def(cond: CoreExpr, d: Option<CoreExpr>) -> Option<CoreExpr> with Alloc {
    match d {
        Option::Some(x) => Option::Some(spec_op2(SpecOp::Implies, cond, x)),
        Option::None => Option::None,
    }
}

/// `true` when the value of `e` is within `0..2^w` whenever `e` is defined.
fn spec_in_range(e: &CoreExpr, w: W, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 {
        return false;
    }
    let next = fuel - 1u32;
    match e {
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, n))) => *n <= spec_width_max(w),
        CoreExpr::Val(_) | CoreExpr::Old(_) | CoreExpr::Result(_) | CoreExpr::Call(_, _) => true,
        CoreExpr::Op(op, args) => match op {
            SpecOp::WordOp(CoreOp::Wrap(_, rw, _)) => spec_width_bits(*rw) <= spec_width_bits(w),
            SpecOp::WordOp(CoreOp::Trunc(_, tw, _)) => spec_width_bits(*tw) <= spec_width_bits(w),
            SpecOp::WordOp(CoreOp::Narrow(_, _, Sg::U, tw)) => spec_width_bits(*tw) <= spec_width_bits(w),
            SpecOp::WordOp(CoreOp::Not(rw)) => spec_width_bits(*rw) <= spec_width_bits(w),
            SpecOp::WordOp(CoreOp::Get(_)) | SpecOp::WordOp(CoreOp::Index) => true,
            SpecOp::WordOp(CoreOp::Select) => args.len() == 3usize && spec_in_range(&args[1usize], w, next) && spec_in_range(&args[2usize], w, next),
            SpecOp::IntSub | SpecOp::IntTDiv | SpecOp::IntEDiv | SpecOp::IntTMod | SpecOp::IntEMod => args.len() == 2usize && spec_in_range(&args[0usize], w, next),
            _ => false,
        },
    }
}

/// The side condition that makes the translation of the operator `op` itself exact.
fn spec_op_defined(op: SpecOp, args: &[CoreExpr]) -> Option<CoreExpr> with Alloc {
    match op {
        SpecOp::IntSub => {
            if args.len() != 2usize {
                return Option::Some(core_unsupported());
            }
            let b = spec_lit(&args[1usize]);
            if b == Option::Some(0u64) {
                return Option::None;
            }
            if let (Option::Some(x), Option::Some(y)) = (spec_lit(&args[0usize]), b) {
                if y <= x {
                    return Option::None;
                }
            }
            Option::Some(spec_op2(SpecOp::Le, args[1usize].clone(), args[0usize].clone()))
        }
        SpecOp::IntTDiv | SpecOp::IntEDiv | SpecOp::IntTMod | SpecOp::IntEMod => {
            if args.len() != 2usize {
                return Option::Some(core_unsupported());
            }
            if let Option::Some(d) = spec_lit(&args[1usize]) {
                if d > 0u64 {
                    return Option::None;
                }
            }
            Option::Some(spec_op2(SpecOp::Lt, spec_word(W::W64, 0u64), args[1usize].clone()))
        }
        SpecOp::WordOp(CoreOp::Wrap(Bin::Shl, w, _)) | SpecOp::WordOp(CoreOp::Wrap(Bin::Shr, w, _)) => {
            if args.len() != 2usize {
                return Option::Some(core_unsupported());
            }
            let bits = spec_width_bits(w);
            if let Option::Some(k) = spec_lit(&args[1usize]) {
                if k < bits {
                    return Option::None;
                }
            }
            if let CoreExpr::Op(SpecOp::WordOp(CoreOp::Wrap(Bin::And, _, _)), m) = &args[1usize] {
                if m.len() == 2usize {
                    if let Option::Some(k) = spec_lit(&m[1usize]) {
                        if k < bits {
                            return Option::None;
                        }
                    }
                }
            }
            Option::Some(spec_op2(SpecOp::Lt, args[1usize].clone(), spec_word(W::W64, bits)))
        }
        // `a + 2^w - b` is only the modular difference when the subtrahend fits.
        SpecOp::WordOp(CoreOp::Wrap(Bin::Sub, w, _)) => {
            if args.len() != 2usize {
                return Option::Some(core_unsupported());
            }
            if spec_in_range(&args[1usize], w, 32u32) {
                return Option::None;
            }
            Option::Some(spec_op2(SpecOp::Le, args[1usize].clone(), spec_word(w, spec_width_max(w))))
        }
        // A signed value used as a number is its bit pattern only when non-negative.
        SpecOp::WordOp(CoreOp::Narrow(Sg::S, fw, _, _)) => {
            if args.len() != 1usize {
                return Option::Some(core_unsupported());
            }
            let half = 1u64 << u32::truncate(spec_width_bits(fw) - 1u64);
            if let Option::Some(v) = spec_lit(&args[0usize]) {
                if v < half {
                    return Option::None;
                }
            }
            Option::Some(spec_op2(SpecOp::Lt, args[0usize].clone(), spec_word(W::W64, half)))
        }
        SpecOp::WordOp(CoreOp::Narrow(Sg::U, _, sg_t, tw)) => {
            if args.len() != 1usize {
                return Option::Some(core_unsupported());
            }
            let max = if sg_t == Sg::S { spec_width_max(tw) >> 1u32 } else { spec_width_max(tw) };
            if let Option::Some(v) = spec_lit(&args[0usize]) {
                if v <= max {
                    return Option::None;
                }
            }
            // A difference of machine values fits their type: it owes only `b <= a`.
            if let CoreExpr::Op(SpecOp::IntSub, sub) = &args[0usize] {
                if sg_t == Sg::U && sub.len() == 2usize {
                    let minuend_fits = match spec_lit(&sub[0usize]) { Option::Some(a) => a <= max, Option::None => true };
                    if minuend_fits {
                        return Option::None;
                    }
                }
            }
            Option::Some(spec_op2(SpecOp::Le, args[0usize].clone(), spec_word(W::W64, max)))
        }
        _ => Option::None,
    }
}

/// The condition under which the `Nat`/`Prop` translation of `e` means what the source clause says,
/// or `Option::None` when it always does. The translators are total (`Nat` subtraction truncates,
/// `x / 0` has a value, shifts have no width), so a clause that has to be proved is proved together
/// with this condition, and a clause nothing proves is assumed only under it. Connectives guard the
/// right operand with the left one.
pub fn core_spec_defined(e: &CoreExpr, fuel: u32) -> Option<CoreExpr> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return Option::Some(core_unsupported());
    }
    let next = fuel - 1u32;
    match e {
        CoreExpr::Val(_) | CoreExpr::Old(_) | CoreExpr::Result(_) => Option::None,
        CoreExpr::Call(ext, args) => {
            let raw = ext.raw();
            if raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE <= 0xffff_ffffu64 && args.len() == 1usize {
                // A quantified body has to be defined for every value of the binders.
                return match core_spec_defined(&args[0usize], next) {
                    Option::Some(d) => {
                        let marker = ExtRef::from_raw(CORE_DEF_FORALL_EXT_BASE + (raw - CORE_QUANT_EXT_BASE));
                        Option::Some(CoreExpr::Call(marker, Vec::from([d])))
                    }
                    Option::None => Option::None,
                };
            }
            let mut acc: Option<CoreExpr> = Option::None;
            for i in 0usize..args.len() {
                acc = spec_and_def(acc, core_spec_defined(&args[i], next));
            }
            acc
        }
        CoreExpr::Op(op, args) => {
            let n = args.len();
            let o = *op;
            if n == 2usize && (o == SpecOp::And || o == SpecOp::Implies || o == SpecOp::Or) {
                let cond = if o == SpecOp::Or { spec_not(&args[0usize]) } else { args[0usize].clone() };
                let right = spec_imp_def(cond, core_spec_defined(&args[1usize], next));
                return spec_and_def(core_spec_defined(&args[0usize], next), right);
            }
            if n == 3usize && o == SpecOp::WordOp(CoreOp::Select) {
                let then_d = spec_imp_def(args[0usize].clone(), core_spec_defined(&args[1usize], next));
                let else_d = spec_imp_def(spec_not(&args[0usize]), core_spec_defined(&args[2usize], next));
                return spec_and_def(core_spec_defined(&args[0usize], next), spec_and_def(then_d, else_d));
            }
            // `x < a - b` and `a - b <= y` hold exactly when they do with truncated subtraction.
            if n == 2usize && o == SpecOp::Lt {
                if let CoreExpr::Op(SpecOp::IntSub, sub) = &args[1usize] {
                    if sub.len() == 2usize {
                        let d = spec_and_def(core_spec_defined(&sub[0usize], next), core_spec_defined(&sub[1usize], next));
                        return spec_and_def(core_spec_defined(&args[0usize], next), d);
                    }
                }
            }
            if n == 2usize && o == SpecOp::Le {
                if let CoreExpr::Op(SpecOp::IntSub, sub) = &args[0usize] {
                    if sub.len() == 2usize {
                        let d = spec_and_def(core_spec_defined(&sub[0usize], next), core_spec_defined(&sub[1usize], next));
                        return spec_and_def(d, core_spec_defined(&args[1usize], next));
                    }
                }
            }
            let mut acc: Option<CoreExpr> = Option::None;
            for i in 0usize..n {
                acc = spec_and_def(acc, core_spec_defined(&args[i], next));
            }
            spec_and_def(acc, spec_op_defined(o, args.as_slice()))
        }
    }
}

// `core_spec_defined` is what a proof of a clause owes. A clause that is only assumed (a
// `requires` or `ok_if` at entry) may not assume all of it: truth on the machine says that every
// operation the clause evaluates is defined, never that the translation is exact. A math
// difference may be negative, a signed value read as a number is its bit pattern only when
// non-negative, and an existential needs only one instance to be defined.

fn spec_guard_def(guard: Option<CoreExpr>, d: Option<CoreExpr>) -> Option<CoreExpr> with Alloc {
    match guard {
        Option::Some(g) => spec_imp_def(g, d),
        Option::None => d,
    }
}

/// Operators whose side condition says that the translation is exact, not that the source
/// operation is defined.
fn spec_op_exactness(op: SpecOp) -> bool {
    match op {
        SpecOp::IntSub
        | SpecOp::WordOp(CoreOp::Narrow(Sg::S, _, _, _))
        | SpecOp::WordOp(CoreOp::Wrap(Bin::Sub, _, _)) => true,
        _ => false,
    }
}

/// `core_spec_defined(e)` split into `(m, x)`: `m` holds wherever `e` is true on the machine, and
/// `x` says that the translation of `e` is exact.
fn spec_split_def(e: &CoreExpr, fuel: u32) -> (Option<CoreExpr>, Option<CoreExpr>) with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return (Option::None, Option::Some(core_unsupported()));
    }
    let next = fuel - 1u32;
    let mut m: Option<CoreExpr> = Option::None;
    let mut x: Option<CoreExpr> = Option::None;
    match e {
        CoreExpr::Val(_) | CoreExpr::Old(_) | CoreExpr::Result(_) => {}
        CoreExpr::Call(ext, args) => {
            let raw = ext.raw();
            if raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE <= 0xffff_ffffu64 && args.len() == 1usize {
                // A quantifier inside a term: nothing of its body's definedness is assumed.
                let (bm, bx) = spec_split_def(&args[0usize], next);
                if let Option::Some(d) = spec_and_def(bm, bx) {
                    let marker = ExtRef::from_raw(CORE_DEF_FORALL_EXT_BASE + (raw - CORE_QUANT_EXT_BASE));
                    x = Option::Some(CoreExpr::Call(marker, Vec::from([d])));
                }
                return (m, x);
            }
            for i in 0usize..args.len() {
                let (am, ax) = spec_split_def(&args[i], next);
                m = spec_and_def(m, am);
                x = spec_and_def(x, ax);
            }
        }
        CoreExpr::Op(op, args) => {
            let n = args.len();
            let o = *op;
            if n == 2usize && (o == SpecOp::And || o == SpecOp::Implies || o == SpecOp::Or) {
                let cond = if o == SpecOp::Or { spec_not(&args[0usize]) } else { args[0usize].clone() };
                let (am, ax) = spec_split_def(&args[0usize], next);
                let (bm, bx) = spec_split_def(&args[1usize], next);
                // The right operand is evaluated under `cond`, which says so when `ax` holds.
                let bm = spec_guard_def(ax.clone(), spec_imp_def(cond.clone(), bm));
                return (spec_and_def(am, bm), spec_and_def(ax, spec_imp_def(cond, bx)));
            }
            if n == 3usize && o == SpecOp::WordOp(CoreOp::Select) {
                let (cm, cx) = spec_split_def(&args[0usize], next);
                let (tm, tx) = spec_split_def(&args[1usize], next);
                let (em, ex) = spec_split_def(&args[2usize], next);
                let no = spec_not(&args[0usize]);
                let tm = spec_guard_def(cx.clone(), spec_imp_def(args[0usize].clone(), tm));
                let em = spec_guard_def(cx.clone(), spec_imp_def(no.clone(), em));
                let tx = spec_imp_def(args[0usize].clone(), tx);
                let ex = spec_imp_def(no, ex);
                return (spec_and_def(cm, spec_and_def(tm, em)), spec_and_def(cx, spec_and_def(tx, ex)));
            }
            // `x < a - b` and `a - b <= y` are exact with truncated subtraction.
            if n == 2usize && (o == SpecOp::Lt || o == SpecOp::Le) {
                let (side, other) = if o == SpecOp::Lt { (1usize, 0usize) } else { (0usize, 1usize) };
                if let CoreExpr::Op(SpecOp::IntSub, sub) = &args[side] {
                    if sub.len() == 2usize {
                        let (am, ax) = spec_split_def(&args[other], next);
                        let (pm, px) = spec_split_def(&sub[0usize], next);
                        let (qm, qx) = spec_split_def(&sub[1usize], next);
                        return (spec_and_def(am, spec_and_def(pm, qm)), spec_and_def(ax, spec_and_def(px, qx)));
                    }
                }
            }
            let own = spec_op_defined(o, args.as_slice());
            // A difference that has to fit an unsigned type is a machine or cast subtraction: the
            // machine traps below zero, so `b <= a` holds wherever the clause is true.
            let mut checked_sub = false;
            if let SpecOp::WordOp(CoreOp::Narrow(Sg::U, _, _, _)) = o {
                if n == 1usize {
                    if let CoreExpr::Op(SpecOp::IntSub, sub) = &args[0usize] {
                        if sub.len() == 2usize {
                            checked_sub = true;
                            let (pm, px) = spec_split_def(&sub[0usize], next);
                            let (qm, qx) = spec_split_def(&sub[1usize], next);
                            x = spec_and_def(px, qx);
                            let fits = spec_guard_def(x.clone(), spec_op_defined(SpecOp::IntSub, sub.as_slice()));
                            m = spec_and_def(spec_and_def(pm, qm), fits);
                        }
                    }
                }
            }
            if !checked_sub {
                for i in 0usize..n {
                    let (am, ax) = spec_split_def(&args[i], next);
                    m = spec_and_def(m, am);
                    x = spec_and_def(x, ax);
                }
            }
            if spec_op_exactness(o) {
                x = spec_and_def(x, own);
            } else {
                m = spec_and_def(m, spec_guard_def(x.clone(), own));
            }
        }
    }
    (m, x)
}

/// Whether `e` is a difference or a signed value read as a number with exact operands, so that it is
/// inexact only below zero.
fn spec_sign_inexact(e: &CoreExpr, fuel: u32) -> bool with Alloc + div {
    if let CoreExpr::Op(op, args) = e {
        let parts: usize = match *op {
            SpecOp::IntSub => 2usize,
            SpecOp::WordOp(CoreOp::Narrow(Sg::S, _, _, _)) => 1usize,
            _ => return false,
        };
        if args.len() != parts {
            return false;
        }
        for i in 0usize..parts {
            let (_, x) = spec_split_def(&args[i], fuel);
            if x.is_some() {
                return false;
            }
        }
        return true;
    }
    false
}

/// Whether `c <= t`, `c < t` or `t == c` with these `c` and `t` can hold only where `t` is exact: an
/// exact `c` is not negative.
fn spec_bounds_below(c: &CoreExpr, t: &CoreExpr, fuel: u32) -> bool with Alloc + div {
    let (_, x) = spec_split_def(c, fuel);
    x.is_none() && spec_sign_inexact(t, fuel)
}

fn spec_quant_is_forall(metas: &Vec<CoreQuantMeta>, q_id: u32) -> Option<bool> {
    for i in 0usize..metas.len() {
        if metas[i].q_id == q_id {
            return Option::Some(metas[i].is_forall);
        }
    }
    Option::None
}

/// Whether assuming that `e` holds, or that it fails, together with all of its definedness would
/// assume more than the machine says: `(where it holds, where it fails)`.
fn spec_needs_weakening(e: &CoreExpr, metas: &Vec<CoreQuantMeta>, fuel: u32) -> (bool, bool) with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return (true, true);
    }
    let next = fuel - 1u32;
    // Whether `e` can hold only where it is exact (`spec_bounds_below`).
    let mut bounded = false;
    match e {
        CoreExpr::Val(_) | CoreExpr::Old(_) | CoreExpr::Result(_) => return (false, false),
        CoreExpr::Call(ext, args) => {
            let raw = ext.raw();
            if raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE <= 0xffff_ffffu64 && args.len() == 1usize {
                if core_spec_defined(&args[0usize], next).is_none() {
                    return (false, false);
                }
                // Only a universal that holds, or an existential that fails, speaks of every value.
                let (holds, fails) = spec_needs_weakening(&args[0usize], metas, next);
                return match spec_quant_is_forall(metas, u32::truncate(raw - CORE_QUANT_EXT_BASE)) {
                    Option::Some(true) => (holds, true),
                    Option::Some(false) => (true, fails),
                    Option::None => (true, true),
                };
            }
        }
        CoreExpr::Op(op, args) => {
            let n = args.len();
            let o = *op;
            if n == 1usize && o == SpecOp::Not {
                let (holds, fails) = spec_needs_weakening(&args[0usize], metas, next);
                return (fails, holds);
            }
            if n == 2usize && (o == SpecOp::And || o == SpecOp::Or || o == SpecOp::Implies) {
                let (ah, af) = spec_needs_weakening(&args[0usize], metas, next);
                let (bh, bf) = spec_needs_weakening(&args[1usize], metas, next);
                // A conjunction fails, and a disjunction or an implication holds, with the left
                // operand either way, so then its definedness may not be assumed from one of them.
                let either = ah || af;
                return match o {
                    SpecOp::And => (ah || bh, either || bf),
                    SpecOp::Or => (either || bh, af || bf),
                    _ => (either || bh, ah || bf),
                };
            }
            if n == 2usize && (o == SpecOp::Le || o == SpecOp::Lt) {
                bounded = spec_bounds_below(&args[0usize], &args[1usize], next);
            }
            if n == 2usize && o == SpecOp::Eq {
                bounded = spec_bounds_below(&args[0usize], &args[1usize], next) || spec_bounds_below(&args[1usize], &args[0usize], next);
            }
        }
    }
    let (_, x) = spec_split_def(e, next);
    (x.is_some() && !bounded, x.is_some())
}

/// `e` (or its negation) where its translation is exact, and `x -> e` where it is exact only under
/// `x`, with what definedness truth implies.
fn spec_over_atom(e: &CoreExpr, positive: bool, fuel: u32) -> CoreExpr with Alloc + div {
    let (m, x) = spec_split_def(e, fuel);
    let mut p = if positive { e.clone() } else { spec_not(e) };
    if let Option::Some(x) = x {
        p = spec_op2(SpecOp::Implies, x, p);
    }
    if let Option::Some(m) = m {
        p = spec_op2(SpecOp::And, m, p);
    }
    p
}

/// A proposition that holds wherever `e` is true on the machine (`positive`), or wherever it is
/// false.
fn spec_over(e: &CoreExpr, positive: bool, metas: &Vec<CoreQuantMeta>, fuel: u32) -> CoreExpr with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return core_unsupported();
    }
    let next = fuel - 1u32;
    let (holds, fails) = spec_needs_weakening(e, metas, next);
    if !(if positive { holds } else { fails }) {
        let p = if positive { e.clone() } else { spec_not(e) };
        return match core_spec_defined(e, next) {
            Option::Some(d) => spec_op2(SpecOp::And, p, d),
            Option::None => p,
        };
    }
    match e {
        CoreExpr::Call(ext, args) => {
            let raw = ext.raw();
            if positive && raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE <= 0xffff_ffffu64 && args.len() == 1usize {
                let body = spec_over(&args[0usize], true, metas, next);
                return CoreExpr::Call(ExtRef::from_raw(raw), Vec::from([body]));
            }
        }
        CoreExpr::Op(op, args) => {
            let n = args.len();
            let o = *op;
            if n == 1usize && o == SpecOp::Not {
                return spec_over(&args[0usize], !positive, metas, next);
            }
            if n == 2usize && (o == SpecOp::And || o == SpecOp::Or) {
                let conj = (o == SpecOp::And) == positive;
                let a = spec_over(&args[0usize], positive, metas, next);
                let b = spec_over(&args[1usize], positive, metas, next);
                return spec_op2(if conj { SpecOp::And } else { SpecOp::Or }, a, b);
            }
            if n == 2usize && o == SpecOp::Implies {
                if positive {
                    let (_, ax) = spec_split_def(&args[0usize], next);
                    if ax.is_none() {
                        // An exact antecedent keeps the arrow.
                        let b = spec_over(&args[1usize], true, metas, next);
                        let arrow = spec_op2(SpecOp::Implies, args[0usize].clone(), b);
                        return match core_spec_defined(&args[0usize], next) {
                            Option::Some(d) => spec_op2(SpecOp::And, d, arrow),
                            Option::None => arrow,
                        };
                    }
                }
                let a = spec_over(&args[0usize], !positive, metas, next);
                let b = spec_over(&args[1usize], positive, metas, next);
                return spec_op2(if positive { SpecOp::Or } else { SpecOp::And }, a, b);
            }
        }
        _ => {}
    }
    spec_over_atom(e, positive, next)
}

/// `Option::None` where the clause `e`, when assumed, holds together with all of
/// `core_spec_defined`; otherwise the weaker proposition to assume, which truth on the machine
/// implies.
pub fn core_spec_assumable(e: &CoreExpr, metas: &Vec<CoreQuantMeta>, fuel: u32) -> Option<CoreExpr> with Alloc + div {
    let (holds, _) = spec_needs_weakening(e, metas, fuel);
    if !holds {
        return Option::None;
    }
    Option::Some(spec_over(e, true, metas, fuel))
}

/// The condition under which the translation of `e` is exact, apart from what truth implies.
pub fn core_spec_exactness(e: &CoreExpr, fuel: u32) -> Option<CoreExpr> with Alloc + div {
    let (_, x) = spec_split_def(e, fuel);
    x
}

fn spec_wrap(bin: Bin, w: W, a: CoreExpr, b: CoreExpr) -> CoreExpr with Alloc {
    CoreExpr::Op(SpecOp::WordOp(CoreOp::Wrap(bin, w, PrimKey::ArithWrap(bin, Sg::U, w))), Vec::from([a, b]))
}

/// `e as T`: truncation to the target width, sign extension from a signed source, and the checked
/// (non-negative) view `Narrow(S, ..)` of a signed value as an unbounded integer.
fn spec_int_cast(src: Option<(Sg, W)>, tgt: Option<(Sg, W)>, e: CoreExpr) -> CoreExpr with Alloc {
    match (src, tgt) {
        (Option::Some((ssg, sw)), Option::Some((_, tw))) => {
            if spec_width_bits(tw) < spec_width_bits(sw) {
                CoreExpr::Op(SpecOp::WordOp(CoreOp::Trunc(sw, tw, PrimKey::Trunc(sw, tw))), Vec::from([e]))
            } else if spec_width_bits(tw) > spec_width_bits(sw) && ssg == Sg::S {
                CoreExpr::Op(SpecOp::WordOp(CoreOp::Widen(Sg::S, sw, tw)), Vec::from([e]))
            } else {
                e
            }
        }
        (Option::Some((ssg, sw)), Option::None) => {
            if ssg == Sg::S {
                CoreExpr::Op(SpecOp::WordOp(CoreOp::Narrow(Sg::S, sw, Sg::U, W::W64)), Vec::from([e]))
            } else {
                e
            }
        }
        (Option::None, Option::Some((_, tw))) => {
            CoreExpr::Op(SpecOp::WordOp(CoreOp::Trunc(W::W64, tw, PrimKey::Trunc(W::W64, tw))), Vec::from([e]))
        }
        (Option::None, Option::None) => e,
    }
}

/// `true` when `e as T` keeps every value of its source type, so it cannot mean a truncation.
fn spec_cast_keeps(src: Option<(Sg, W)>, tgt: Option<(Sg, W)>) -> bool {
    match (src, tgt) {
        (Option::Some((ssg, sw)), Option::Some((tsg, tw))) => {
            (ssg == tsg && spec_width_bits(sw) <= spec_width_bits(tw))
                || (ssg == Sg::U && spec_width_bits(sw) < spec_width_bits(tw))
        }
        (_, Option::None) => true,
        (Option::None, Option::Some(_)) => false,
    }
}

/// Exact semantics of the binary integer methods on a machine receiver. Anything else fails
/// closed: an integer method never resolves by name.
fn spec_int_method(ms: &str, sg: Sg, w: W, a: CoreExpr, b: CoreExpr) -> CoreExpr with Alloc {
    if ms == "wrapping_add" { return spec_wrap(Bin::Add, w, a, b); }
    if ms == "wrapping_sub" { return spec_wrap(Bin::Sub, w, a, b); }
    if ms == "wrapping_mul" { return spec_wrap(Bin::Mul, w, a, b); }
    if ms == "wrapping_shl" || ms == "wrapping_shr" {
        let bin = if ms == "wrapping_shl" { Bin::Shl } else { Bin::Shr };
        let amt = CoreExpr::Op(
            SpecOp::WordOp(CoreOp::Wrap(Bin::And, W::W32, PrimKey::Bitwise(Bin::And, W::W32))),
            Vec::from([b, spec_word(W::W32, spec_width_bits(w) - 1u64)]),
        );
        return spec_shift(bin, sg, w, a, amt);
    }
    if sg == Sg::S {
        return core_unsupported();
    }
    if ms == "wrapping_div" { return CoreExpr::Op(SpecOp::IntTDiv, Vec::from([a, b])); }
    if ms == "wrapping_rem" { return CoreExpr::Op(SpecOp::IntTMod, Vec::from([a, b])); }
    if ms == "saturating_add" || ms == "saturating_mul" {
        let op = if ms == "saturating_add" { SpecOp::IntAdd } else { SpecOp::IntMul };
        let exact = CoreExpr::Op(op, Vec::from([a, b]));
        let fits = CoreExpr::Op(SpecOp::Le, Vec::from([exact.clone(), spec_word(w, spec_width_max(w))]));
        return CoreExpr::Op(SpecOp::WordOp(CoreOp::Select), Vec::from([fits, exact, spec_word(w, spec_width_max(w))]));
    }
    if ms == "saturating_sub" {
        let ok = CoreExpr::Op(SpecOp::Le, Vec::from([b.clone(), a.clone()]));
        let diff = CoreExpr::Op(SpecOp::IntSub, Vec::from([a, b]));
        return CoreExpr::Op(SpecOp::WordOp(CoreOp::Select), Vec::from([ok, diff, spec_word(w, 0u64)]));
    }
    core_unsupported()
}

/// The kind of a `match` in a clause, from its arms.
fn spec_arms_kind(hir: &HirArena, arms: &[HirMatchArm], fuel: u32) -> Option<Option<(Sg, W)>> with Alloc
    decreases fuel
{
    if fuel == 0u32 || arms.len() == 0usize {
        return Option::None;
    }
    let first = arms[0usize].body;
    let mut kind = spec_value_kind(hir, first, fuel - 1u32);
    for i in 1usize..arms.len() {
        kind = match (kind, spec_join_kind(hir, first, arms[i].body, fuel - 1u32)) {
            (Option::Some(_), Option::Some(k)) => Option::Some(k),
            _ => Option::None,
        };
    }
    kind
}

/// The machine kind of an operator's result where the recorded type does not say it: a signed
/// operation (ghost arithmetic is typed `Int`, so `-3i8` is too), or a complement. A merge of
/// values keeps the machine type recorded for it, if any.
fn spec_op_kind(hir: &HirArena, eid: HirExprId, fuel: u32) -> Option<(Sg, W)> with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    let next = fuel - 1u32;
    let mut any_sign = false;
    let kind = match &hir.expr(eid).kind {
        HirExprKind::Unary { op, operand, surf_tag: _ } => {
            any_sign = *op == HirUnOp::Not;
            spec_value_kind(hir, *operand, next)
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag: _ } => match *op {
            HirBinOp::Shl | HirBinOp::Shr => spec_value_kind(hir, *lhs, next),
            HirBinOp::Add | HirBinOp::Sub | HirBinOp::Mul | HirBinOp::Div | HirBinOp::Rem
            | HirBinOp::BitAnd | HirBinOp::BitOr | HirBinOp::BitXor => spec_join_kind(hir, *lhs, *rhs, next),
            _ => Option::None,
        },
        HirExprKind::Block { stmts: _, tail: Option::Some(t) } => match spec_expr_int_kind(hir, eid) {
            Option::Some(Option::Some(k)) => Option::Some(Option::Some(k)),
            _ => spec_value_kind(hir, *t, next),
        },
        HirExprKind::If { cond: _, then_branch, else_branch: Option::Some(e) } => match spec_expr_int_kind(hir, eid) {
            Option::Some(Option::Some(k)) => Option::Some(Option::Some(k)),
            _ => spec_join_kind(hir, *then_branch, *e, next),
        },
        HirExprKind::Match { scrutinee: _, arms } => match spec_expr_int_kind(hir, eid) {
            Option::Some(Option::Some(k)) => Option::Some(Option::Some(k)),
            _ => spec_arms_kind(hir, arms.as_slice(), next),
        },
        _ => Option::None,
    };
    match kind {
        Option::Some(Option::Some((sg, w))) => if sg == Sg::S || any_sign { Option::Some((sg, w)) } else { Option::None },
        _ => Option::None,
    }
}

/// The kind a merge of values (`if`, `match`, a block) is computed at.
fn spec_merge_kind(hir: &HirArena, eid: HirExprId) -> Option<Option<(Sg, W)>> with Alloc {
    match spec_expr_int_kind(hir, eid) {
        Option::Some(Option::Some(k)) => Option::Some(Option::Some(k)),
        _ => spec_value_kind(hir, eid, 8u32),
    }
}

fn spec_is_ghost_fn(hir: &HirArena, item: HirItemId) -> bool {
    if (item.index() as usize) >= hir.items.len() {
        return false;
    }
    match &hir.item(item).kind {
        HirItemKind::Fn { mode, .. } => *mode == HirMode::Ghost,
        _ => false,
    }
}

/// Whether the lowering of `eid` is a constant or a ghost function call, whose signed value is the
/// integer itself rather than a word.
fn spec_is_int_valued(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(eid).kind {
        HirExprKind::ItemRef { .. } => true,
        HirExprKind::Call { callee, .. } => spec_is_ghost_fn(hir, *callee),
        HirExprKind::Block { stmts: _, tail: Option::Some(t) } => spec_is_int_valued(hir, *t, fuel - 1u32),
        _ => false,
    }
}

/// `e`, the lowering of `eid`, where a value of kind `want` is meant (`None` where nothing says
/// which). A signed machine value is carried as the two's complement of its own width, so at
/// another width it is sign-extended, and it is an unsigned or unbounded value only where it is
/// not negative.
fn spec_retype(hir: &HirArena, eid: HirExprId, e: CoreExpr, want: Option<Option<(Sg, W)>>) -> CoreExpr with Alloc {
    let Option::Some(Option::Some((Sg::S, from))) = spec_value_kind(hir, eid, 8u32) else { return e; };
    if let CoreExpr::Call(_, _) = &e {
        if spec_is_int_valued(hir, eid, 8u32) {
            return e;
        }
    }
    let lit = spec_lit(&e);
    let min = 1u64 << u32::truncate(spec_width_bits(from) - 1u64);
    let negative = match lit { Option::Some(v) => v >= min, Option::None => false };
    match want {
        Option::Some(Option::Some((Sg::S, to))) => {
            if to == from {
                return e;
            }
            if spec_width_bits(to) > spec_width_bits(from) {
                return match lit {
                    Option::Some(v) => spec_word(to, if negative { v | (spec_width_max(to) ^ spec_width_max(from)) } else { v }),
                    Option::None => CoreExpr::Op(SpecOp::WordOp(CoreOp::Widen(Sg::S, from, to)), Vec::from([e])),
                };
            }
            // Narrower: only a constant known to fit.
            let top = spec_width_max(to) >> 1u32;
            match lit {
                Option::Some(v) => if !negative && v <= top {
                    spec_word(to, v)
                } else if negative && spec_width_max(from) - v <= top {
                    spec_word(to, v & spec_width_max(to))
                } else {
                    core_unsupported()
                },
                Option::None => core_unsupported(),
            }
        }
        Option::Some(Option::Some((Sg::U, to))) => match lit {
            Option::Some(v) => if !negative && v <= spec_width_max(to) { spec_word(to, v) } else { core_unsupported() },
            Option::None => spec_fits(to, CoreExpr::Op(SpecOp::WordOp(CoreOp::Narrow(Sg::S, from, Sg::U, W::W64)), Vec::from([e]))),
        },
        Option::Some(Option::None) => match lit {
            Option::Some(_) => if negative { core_unsupported() } else { e },
            Option::None => CoreExpr::Op(SpecOp::WordOp(CoreOp::Narrow(Sg::S, from, Sg::U, W::W64)), Vec::from([e])),
        },
        Option::None => if negative { core_unsupported() } else { e },
    }
}

/// The signed constant `eid` names, as the bits of its value.
fn spec_signed_const(hir: &HirArena, eid: HirExprId, fuel: u32) -> Option<CoreExpr>
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Block { stmts, tail: Option::Some(t) } => {
            if stmts.len() != 0usize {
                return Option::None;
            }
            spec_signed_const(hir, *t, fuel - 1u32)
        }
        HirExprKind::Unary { op, operand, surf_tag: _ } => match *op {
            HirUnOp::Deref | HirUnOp::Ref => spec_signed_const(hir, *operand, fuel - 1u32),
            _ => Option::None,
        },
        HirExprKind::ItemRef { item: _, ty_args: _ } => {
            for i in 0usize..hir.signed_const_refs.len() {
                let (at, bits) = hir.signed_const_refs[i];
                if at == eid {
                    let Option::Some(Option::Some((_, w))) = spec_expr_int_kind(hir, eid) else { return Option::None; };
                    return Option::Some(spec_word(w, bits & spec_width_max(w)));
                }
            }
            Option::None
        }
        _ => Option::None,
    }
}

/// `e`, the lowering of `eid`, where a machine operation takes it as a word.
fn spec_as_word(hir: &HirArena, eid: HirExprId, e: CoreExpr) -> CoreExpr with Alloc {
    match spec_signed_const(hir, eid, 8u32) {
        Option::Some(w) => w,
        Option::None => e,
    }
}

/// `e`, the lowering of `eid`, as an operand of kind `want`: a signed constant is its word where
/// machine code takes it, and a signed value is converted.
fn spec_operand(hir: &HirArena, eid: HirExprId, e: CoreExpr, want: Option<Option<(Sg, W)>>) -> CoreExpr with Alloc {
    let e = match want {
        Option::Some(Option::Some(_)) => spec_as_word(hir, eid, e),
        _ => e,
    };
    spec_retype(hir, eid, e, want)
}

/// A branch of a merge of kind `want`: `words` says every branch is a machine value.
fn spec_branch(hir: &HirArena, eid: HirExprId, e: CoreExpr, words: bool, want: Option<Option<(Sg, W)>>) -> CoreExpr with Alloc {
    let e = if words { spec_as_word(hir, eid, e) } else { e };
    spec_retype(hir, eid, e, want)
}

/// Whether `eid` is computed by the machine operations of a clause, so that a signed constant it
/// meets is a word rather than the mathematical integer a specification function returns.
fn spec_is_word_value(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let next = fuel - 1u32;
    match &hir.expr(eid).kind {
        HirExprKind::Local(_) | HirExprKind::Old(_) | HirExprKind::LitInt { .. } | HirExprKind::Cast { .. } => true,
        HirExprKind::ItemRef { .. } => match spec_value_kind(hir, eid, next) {
            Option::Some(Option::Some(_)) => true,
            _ => false,
        },
        HirExprKind::Call { callee, .. } => !spec_is_ghost_fn(hir, *callee),
        HirExprKind::Unary { op: _, operand, surf_tag: _ } => spec_is_word_value(hir, *operand, next),
        HirExprKind::Binary { op: _, lhs, rhs, surf_tag: _ } => {
            spec_is_word_value(hir, *lhs, next) || spec_is_word_value(hir, *rhs, next)
        }
        HirExprKind::Field { base, .. } => spec_is_word_value(hir, *base, next),
        HirExprKind::Index { base, index: _ } => spec_is_word_value(hir, *base, next),
        HirExprKind::Block { stmts: _, tail: Option::Some(t) } => spec_is_word_value(hir, *t, next),
        HirExprKind::If { cond: _, then_branch, else_branch: Option::Some(e) } => {
            spec_is_word_value(hir, *then_branch, next) && spec_is_word_value(hir, *e, next)
        }
        HirExprKind::CallValue { callee_expr, args: _ } => {
            if (callee_expr.index() as usize) >= hir.exprs.len() {
                return false;
            }
            let HirExprKind::Field { base, field_name: Option::Some(fn_nm), .. } = &hir.expr(*callee_expr).kind else { return false; };
            let mut ms = String::new();
            format_name_core(fn_nm, &mut ms);
            (ms.as_str().starts_with("wrapping_") || ms.as_str().starts_with("cast_") || ms.as_str().starts_with("saturating_")
                || ms.as_str() == "index_at")
                && spec_is_word_value(hir, *base, next)
        }
        _ => false,
    }
}

/// `a op b` on two constant words of kind `(sg, w)`: the machine's value, or unexpressible where it
/// traps. `None` where either is not a constant.
fn spec_fold(op: BinOp, sg: Sg, w: W, a: &CoreExpr, b: &CoreExpr) -> Option<CoreExpr> with Alloc {
    let Option::Some(x) = spec_lit(a) else { return Option::None; };
    let Option::Some(y) = spec_lit(b) else { return Option::None; };
    let bits = u32::truncate(spec_width_bits(w));
    let signed = sg == Sg::S;
    let y = if op == BinOp::Shl || op == BinOp::Shr { y } else { int_canon(y, bits, signed) };
    Option::Some(match int_binop(op, int_canon(x, bits, signed), y, bits, signed) {
        Option::Some(v) => spec_word(w, v & spec_width_max(w)),
        Option::None => core_unsupported(),
    })
}

/// A wrapping method on a constant signed `w`-bit receiver.
fn spec_fold_method(ms: &str, w: W, a: &CoreExpr, b: &CoreExpr) -> Option<CoreExpr> with Alloc {
    let Option::Some(x) = spec_lit(a) else { return Option::None; };
    let Option::Some(y) = spec_lit(b) else { return Option::None; };
    let bits = u32::truncate(spec_width_bits(w));
    match int_method(ms, int_canon(x, bits, true), int_canon(y, bits, true), bits, true) {
        Option::Some((r, _)) => Option::Some(spec_word(w, r & spec_width_max(w))),
        Option::None => Option::None,
    }
}

/// The value of a constant word of kind `kind`, as (negative, its 64-bit two's complement).
fn spec_const_value(kind: Option<Option<(Sg, W)>>, v: u64) -> (bool, u64) {
    match kind {
        Option::Some(Option::Some((Sg::S, w))) => {
            let x = int_canon(v, u32::truncate(spec_width_bits(w)), true);
            ((x >> 63u32) != 0u64, x)
        }
        _ => (false, v),
    }
}

/// A comparison of two constant words, one of them signed, as values of their own types.
fn spec_fold_cmp(op: HirBinOp, ka: Option<Option<(Sg, W)>>, a: &CoreExpr, kb: Option<Option<(Sg, W)>>, b: &CoreExpr) -> Option<CoreExpr> {
    let signed = match (ka, kb) {
        (Option::Some(Option::Some((Sg::S, _))), _) | (_, Option::Some(Option::Some((Sg::S, _)))) => true,
        _ => false,
    };
    if !signed {
        return Option::None;
    }
    let Option::Some(x) = spec_lit(a) else { return Option::None; };
    let Option::Some(y) = spec_lit(b) else { return Option::None; };
    let (xneg, xv) = spec_const_value(ka, x);
    let (yneg, yv) = spec_const_value(kb, y);
    let eq = xneg == yneg && xv == yv;
    let lt = if xneg != yneg { xneg } else { xv < yv };
    let r = match op {
        HirBinOp::Eq => eq,
        HirBinOp::Ne => !eq,
        HirBinOp::Lt => lt,
        HirBinOp::Le => lt || eq,
        HirBinOp::Gt => !lt && !eq,
        HirBinOp::Ge => !lt,
        _ => return Option::None,
    };
    Option::Some(CoreExpr::Val(CoreOpnd::Lit(Val::Bool(r))))
}

fn spec_int_op(op: HirBinOp) -> BinOp {
    match op {
        HirBinOp::Add => BinOp::Add,
        HirBinOp::Sub => BinOp::Sub,
        HirBinOp::Mul => BinOp::Mul,
        HirBinOp::Div => BinOp::Div,
        HirBinOp::Rem => BinOp::Rem,
        HirBinOp::BitAnd => BinOp::BitAnd,
        HirBinOp::BitOr => BinOp::BitOr,
        HirBinOp::Shl => BinOp::Shl,
        HirBinOp::Shr => BinOp::Shr,
        HirBinOp::Eq => BinOp::Eq,
        HirBinOp::Ne => BinOp::Ne,
        HirBinOp::Lt => BinOp::Lt,
        HirBinOp::Le => BinOp::Le,
        HirBinOp::Gt => BinOp::Gt,
        HirBinOp::Ge => BinOp::Ge,
        _ => BinOp::BitXor,
    }
}

/// `a << k` or `a >> k` on a `w`-bit left operand, defined where `k < w`. `>>` of a signed value
/// copies its sign bit.
fn spec_shift(bin: Bin, sg: Sg, w: W, a: CoreExpr, k: CoreExpr) -> CoreExpr with Alloc {
    if sg == Sg::S {
        let op = if bin == Bin::Shl { BinOp::Shl } else { BinOp::Shr };
        if let Option::Some(v) = spec_fold(op, sg, w, &a, &k) {
            return v;
        }
    }
    if sg == Sg::U || bin == Bin::Shl {
        // The low bits of a left shift do not depend on the sign.
        return spec_wrap(bin, w, a, k);
    }
    // Of a negative value: complement, shift, complement.
    let min = 1u64 << u32::truncate(spec_width_bits(w) - 1u64);
    let non_negative = CoreExpr::Op(SpecOp::Lt, Vec::from([a.clone(), spec_word(w, min)]));
    let flipped = CoreExpr::Op(SpecOp::WordOp(CoreOp::Not(w)), Vec::from([a.clone()]));
    let negative = CoreExpr::Op(SpecOp::WordOp(CoreOp::Not(w)), Vec::from([spec_wrap(bin, w, flipped, k.clone())]));
    CoreExpr::Op(SpecOp::WordOp(CoreOp::Select), Vec::from([non_negative, spec_wrap(bin, w, a, k), negative]))
}

/// Whether `eid` is a literal written in the source, as `128` is in `-128i8`, not a constant.
fn spec_is_written_literal(hir: &HirArena, eid: HirExprId) -> bool {
    if (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(eid).kind {
        HirExprKind::LitInt { .. } => {
            for i in 0usize..hir.signed_const_refs.len() {
                if hir.signed_const_refs[i].0 == eid {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

/// `-v` for a `w`-bit signed constant. Negating `MIN` traps, except where it is the literal that
/// writes `MIN`.
fn spec_neg_word(hir: &HirArena, operand: HirExprId, v: u64, w: W) -> CoreExpr with Alloc {
    let min = 1u64 << u32::truncate(spec_width_bits(w) - 1u64);
    if v == min && !spec_is_written_literal(hir, operand) {
        return core_unsupported();
    }
    spec_word(w, 0u64.wrapping_sub(v) & spec_width_max(w))
}

/// The kind of the `i`th parameter of `callee`, when the call passes one argument for each.
fn spec_param_kind(hir: &HirArena, callee: HirItemId, i: usize, args: usize) -> Option<Option<(Sg, W)>> {
    if (callee.index() as usize) >= hir.items.len() {
        return Option::None;
    }
    let HirItemKind::Fn { params, .. } = &hir.item(callee).kind else { return Option::None; };
    if params.len() != args || i >= params.len() {
        return Option::None;
    }
    match hir.get_local(params[i]) {
        Option::Some(l) => spec_ty_int_kind(hir, l.ty),
        Option::None => Option::None,
    }
}

/// The type arguments of `ty`'s constructor, through references.
fn spec_ty_args(hir: &HirArena, ty: HirTyId) -> (out: HirTyId) {
    let mut cur = ty;
    let mut peel: u32 = 0u32;
    while peel < 4u32 decreases 4u32 - peel {
        peel += 1u32;
        if (cur.index() as usize) >= hir.types.len() {
            break;
        }
        match hir.ty(cur) {
            HirType::Ref { inner, .. } | HirType::MutRef(inner) => { cur = *inner; }
            _ => break,
        }
    }
    cur
}

/// The kind the `pos`th field of the constructed value `lit` holds. A generic field takes the
/// type argument of the value.
fn spec_field_kind(hir: &HirArena, lit: HirExprId, item: HirItemId, variant: Option<usize>, pos: usize) -> Option<Option<(Sg, W)>> {
    if (item.index() as usize) >= hir.items.len() {
        return Option::None;
    }
    let decls: &Vec<HirFieldId> = match &hir.item(item).kind {
        HirItemKind::Struct { fields, .. } => fields,
        HirItemKind::Enum { variants, .. } => {
            let Option::Some(v) = variant else { return Option::None; };
            if v >= variants.len() || (variants[v].index() as usize) >= hir.variants.len() {
                return Option::None;
            }
            &hir.variant(variants[v]).fields
        }
        _ => return Option::None,
    };
    for i in 0usize..decls.len() {
        let fid = decls[i];
        if (fid.index() as usize) >= hir.fields.len() || hir.field(fid).index != pos {
            continue;
        }
        let fty = hir.field(fid).ty;
        if (fty.index() as usize) >= hir.types.len() {
            return Option::None;
        }
        let HirType::GenericParam(g) = hir.ty(fty) else { return spec_ty_int_kind(hir, fty); };
        let generics = &hir.item(item).generics;
        let value_ty = spec_ty_args(hir, hir.expr(lit).ty);
        if (value_ty.index() as usize) >= hir.types.len() {
            return Option::None;
        }
        let HirType::Adt { args, .. } = hir.ty(value_ty) else { return Option::None; };
        for gi in 0usize..generics.len() {
            if generics[gi] == *g && gi < args.len() {
                return spec_ty_int_kind(hir, args[gi]);
            }
        }
        return Option::None;
    }
    Option::None
}

/// The kind of the `i`th element of the tuple `eid`.
fn spec_tuple_kind(hir: &HirArena, eid: HirExprId, i: usize) -> Option<Option<(Sg, W)>> {
    if (eid.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    let ty = spec_ty_args(hir, hir.expr(eid).ty);
    if (ty.index() as usize) >= hir.types.len() {
        return Option::None;
    }
    let HirType::Tuple(tys) = hir.ty(ty) else { return Option::None; };
    if i >= tys.len() {
        return Option::None;
    }
    spec_ty_int_kind(hir, tys[i])
}

/// The kind the `i`th argument of a sequence operation called by name has: an element, or an index.
fn spec_seq_arg_kind(ms: &str, elem: Option<Option<(Sg, W)>>, i: usize) -> Option<Option<(Sg, W)>> {
    let index: Option<Option<(Sg, W)>> = Option::Some(Option::Some((Sg::U, W::W64)));
    if ms == "singleton" && i == 0usize {
        return elem;
    }
    if (ms == "push" || ms == "contains") && i == 1usize {
        return elem;
    }
    if ms == "set" || ms == "update" {
        if i == 1usize {
            return index;
        }
        if i == 2usize {
            return elem;
        }
    }
    if (ms == "subrange" || ms == "take" || ms == "skip") && i >= 1usize {
        return index;
    }
    Option::None
}

/// The operands of a comparison: a signed constant that meets a machine value is its word.
fn spec_words(hir: &HirArena, lhs: HirExprId, a: CoreExpr, rhs: HirExprId, b: CoreExpr) -> (out: (CoreExpr, CoreExpr)) with Alloc {
    let a = if spec_is_word_value(hir, rhs, 8u32) { spec_as_word(hir, lhs, a) } else { a };
    let b = if spec_is_word_value(hir, lhs, 8u32) { spec_as_word(hir, rhs, b) } else { b };
    (a, b)
}

/// The kind a bit operation with a signed operand is computed at.
fn spec_bit_kind(a: Option<Option<(Sg, W)>>, b: Option<Option<(Sg, W)>>) -> Option<(Sg, W)> {
    match (a, b) {
        (Option::Some(Option::Some((Sg::S, wa))), Option::Some(Option::Some((Sg::S, wb)))) => {
            Option::Some((Sg::S, if spec_width_bits(wa) < spec_width_bits(wb) { wb } else { wa }))
        }
        (Option::Some(Option::Some((Sg::S, _))), Option::Some(Option::Some((Sg::U, w)))) => Option::Some((Sg::U, w)),
        (Option::Some(Option::Some((Sg::U, w))), Option::Some(Option::Some((Sg::S, _)))) => Option::Some((Sg::U, w)),
        (Option::Some(Option::Some((Sg::S, w))), _) => Option::Some((Sg::S, w)),
        (_, Option::Some(Option::Some((Sg::S, w)))) => Option::Some((Sg::S, w)),
        _ => Option::None,
    }
}

/// `==`/`!=` with exactly one signed machine operand compares values, not bit patterns: a literal
/// becomes its two's complement, anything else requires the signed value to be non-negative. Two
/// signed operands of different widths compare sign-extended.
fn spec_coerce_signed_eq(
    hir: &HirArena,
    side: CoreExpr,
    side_id: HirExprId,
    other: CoreExpr,
    other_id: HirExprId,
) -> (out: (CoreExpr, CoreExpr)) with Alloc {
    let Option::Some(Option::Some((Sg::S, w))) = spec_value_kind(hir, side_id, 8u32) else {
        return (side, other);
    };
    if let Option::Some(Option::Some((Sg::S, ow))) = spec_value_kind(hir, other_id, 8u32) {
        if spec_width_bits(w) < spec_width_bits(ow) {
            return (spec_retype(hir, side_id, side, Option::Some(Option::Some((Sg::S, ow)))), other);
        }
        return (side, other);
    }
    let half = 1u64 << u32::truncate(spec_width_bits(w) - 1u64);
    if (other_id.index() as usize) < hir.exprs.len() {
        if let HirExprKind::LitInt { value, unsigned, .. } = &hir.expr(other_id).kind {
            let v = value.cast_unsigned();
            if !*unsigned && *value < 0i64 {
                if 0u64.wrapping_sub(v) <= half {
                    return (side, spec_word(w, v & spec_width_max(w)));
                }
                return (side, core_unsupported());
            }
            if v < half {
                return (side, other);
            }
            return (side, core_unsupported());
        }
    }
    let checked = CoreExpr::Op(SpecOp::WordOp(CoreOp::Narrow(Sg::S, w, Sg::U, W::W64)), Vec::from([side]));
    (checked, other)
}
/// Whether a contract `match` means what its lowering says: no guard, each arm but the last a
/// different variant with parts the lowering binds, and the last such a variant or a catch-all. An
/// enum with one variant takes one arm: the model reads such a value as its fields, with no tag.
fn spec_match_modelled(hir: &HirArena, arms: &[HirMatchArm]) -> bool with Alloc + div {
    let mut keys: Vec<u64> = Vec::new();
    for a in 0usize..arms.len() {
        if arms[a].guard.is_some() || (arms[a].pat.index() as usize) >= hir.pats.len() {
            return false;
        }
        match &hir.pat(arms[a].pat).kind {
            HirPatKind::Variant { item, variant, fields } => {
                if arms.len() > 1usize && enum_variant_count(hir, *item) < 2usize {
                    return false;
                }
                let key = variant.0 as u64;
                for j in 0usize..keys.len() {
                    if keys[j] == key { return false; }
                }
                keys.push(key);
                for f in 0usize..fields.len() {
                    if !spec_part_bound(hir, fields[f]) { return false; }
                }
            }
            HirPatKind::Wild | HirPatKind::Binding { subpat: Option::None, .. } => {
                if a + 1usize != arms.len() { return false; }
            }
            _ => { return false; }
        }
    }
    true
}

/// A part of a variant pattern the contract lowering binds: a name, `_`, or a struct of those.
fn spec_part_bound(hir: &HirArena, p: HirPatId) -> bool with div {
    if (p.index() as usize) >= hir.pats.len() {
        return false;
    }
    match &hir.pat(p).kind {
        HirPatKind::Wild | HirPatKind::Binding { subpat: Option::None, .. } => true,
        HirPatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() {
                let sp = fields[i].1;
                if (sp.index() as usize) >= hir.pats.len() { return false; }
                match &hir.pat(sp).kind {
                    HirPatKind::Wild | HirPatKind::Binding { subpat: Option::None, .. } => {}
                    _ => { return false; }
                }
            }
            true
        }
        _ => false,
    }
}

/// The parameters and `requires` clauses of the function or law `item`.
fn spec_callee_requires(hir: &HirArena, item: HirItemId) -> (Vec<HirLocalId>, Vec<HirClauseId>) with Alloc {
    let mut params: Vec<HirLocalId> = Vec::new();
    let mut reqs: Vec<HirClauseId> = Vec::new();
    if (item.index() as usize) >= hir.items.len() { return (params, reqs); }
    match &hir.item(item).kind {
        HirItemKind::Fn { params: ps, clauses, .. } => {
            for i in 0usize..ps.len() { params.push(ps[i]); }
            for i in 0usize..clauses.len() {
                let c = clauses[i];
                if (c.index() as usize) < hir.clauses.len() && hir.clause(c).kind == ClauseKind::Requires { reqs.push(c); }
            }
        }
        HirItemKind::Law { params: ps, clauses, .. } => {
            for i in 0usize..ps.len() { params.push(ps[i]); }
            for i in 0usize..clauses.len() {
                let c = clauses[i];
                if (c.index() as usize) < hir.clauses.len() && hir.clause(c).kind == ClauseKind::Requires { reqs.push(c); }
            }
        }
        _ => {}
    }
    (params, reqs)
}

/// The `requires` of `item` at the arguments of a call, under the path condition of the call, is
/// owed by whoever states the clause or statement that holds the call.
fn spec_owe_call(hir: &HirArena, at: HirExprId, item: HirItemId, args: &Vec<CoreExpr>, sink: &mut CoreSpecSink, fuel: u32)
    with Diag + Alloc
    decreases (fuel, 1u32)
{
    if sink.quiet { return; }
    let (params, reqs) = spec_callee_requires(hir, item);
    if reqs.len() == 0usize { return; }
    let mut pre: Option<CoreExpr> = Option::None;
    if args.len() != params.len() {
        pre = Option::Some(core_unsupported());
    } else {
        let mut env = BlockEnv::empty();
        for i in 0usize..params.len() { env.ghost_exprs.push((params[i], args[i].clone())); }
        let outer_self = replace(&mut sink.self_subst, Option::None);
        sink.quiet = true;
        for i in 0usize..reqs.len() {
            let ex = hir.clause(reqs[i]).expr;
            let r = if (ex.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, ex, &env, sink, fuel)
            } else {
                core_unsupported()
            };
            pre = match pre {
                Option::None => Option::Some(r),
                Option::Some(p) => Option::Some(spec_op2(SpecOp::And, p, r)),
            };
        }
        sink.quiet = false;
        sink.self_subst = outer_self;
    }
    let Option::Some(mut owed) = pre else { return; };
    let mut gi = sink.guards.len();
    while gi > 0usize decreases gi {
        gi -= 1usize;
        owed = spec_op2(SpecOp::Implies, sink.guards[gi].clone(), owed);
    }
    let lemma = (item.index() as usize) < hir.items.len()
        && match &hir.item(item).kind { HirItemKind::Law { .. } => true, _ => false };
    if sink.split_lemmas && lemma {
        sink.lemma_owed.push((at.index(), owed));
    } else {
        sink.owed.push(owed);
    }
}

/// Lowers the `by` block of an `assert`, whose own `assert`s then guard the proposition it proves.
fn spec_guard_by_asserts(hir: &HirArena, pe: HirExprId, env: &BlockEnv, sink: &mut CoreSpecSink, fuel: u32)
    with Diag + Alloc
    decreases (fuel, 1u32)
{
    if fuel == 0u32 || (pe.index() as usize) >= hir.exprs.len() { return; }
    let _ = lower_spec_expr_bounded(hir, pe, env, sink, fuel);
    let mut block = pe;
    if let HirExprKind::GhostBlock(inner) = &hir.expr(pe).kind {
        if (inner.index() as usize) < hir.exprs.len() { block = *inner; }
    }
    let HirExprKind::Block { stmts, .. } = &hir.expr(block).kind else { return; };
    // The block was lowered above; this second reading only collects what its `assert`s say.
    let was_quiet = sink.quiet;
    sink.quiet = true;
    let mut blk_env = env.clone_env();
    for si in 0usize..stmts.len() {
        let sid = stmts[si];
        if (sid.index() as usize) >= hir.stmts.len() { continue; }
        match &hir.stmt(sid).kind {
            HirStmtKind::Let { pat, init, .. } => {
                if (init.index() as usize) < hir.exprs.len() && (pat.index() as usize) < hir.pats.len() {
                    if let HirPatKind::Binding { local, .. } = &hir.pat(*pat).kind {
                        let iv = lower_spec_expr_bounded(hir, *init, &blk_env, sink, fuel - 1u32);
                        blk_env.ghost_exprs.push((*local, iv));
                    }
                }
            }
            HirStmtKind::Assert { prop, .. } => {
                if (prop.index() as usize) < hir.exprs.len() {
                    let p = lower_spec_expr_bounded(hir, *prop, &blk_env, sink, fuel - 1u32);
                    sink.guards.push(p);
                }
            }
            _ => {}
        }
    }
    sink.quiet = was_quiet;
}

fn hir_is_ghost_callee(hir: &HirArena, item: HirItemId) -> bool {
    if (item.index() as usize) >= hir.items.len() { return false; }
    match &hir.item(item).kind {
        HirItemKind::Fn { mode, .. } => *mode == HirMode::Ghost,
        HirItemKind::Law { .. } => true,
        _ => false,
    }
}

/// Does the direct call `eid` owe a `requires`?
fn hir_call_owes(hir: &HirArena, eid: HirExprId) -> bool with Alloc {
    if (eid.index() as usize) >= hir.exprs.len() { return false; }
    match &hir.expr(eid).kind {
        HirExprKind::Call { callee, .. } => {
            let (_, reqs) = spec_callee_requires(hir, *callee);
            reqs.len() > 0usize
        }
        _ => false,
    }
}

/// The path of a call `eid` of a function of another file.
fn hir_call_foreign_path(hir: &HirArena, eid: HirExprId) -> Option<String> with Alloc {
    if (eid.index() as usize) >= hir.exprs.len() { return Option::None; }
    let HirExprKind::CallValue { callee_expr, .. } = &hir.expr(eid).kind else { return Option::None; };
    if (callee_expr.index() as usize) >= hir.exprs.len() { return Option::None; }
    let HirExprKind::Field { base, field_name: Option::Some(fn_nm), .. } = &hir.expr(*callee_expr).kind else {
        return Option::None;
    };
    if !spec_is_unit_tuple(hir, *base) { return Option::None; }
    let mut mname = String::new();
    format_name_core(fn_nm, &mut mname);
    Option::Some(mname)
}

/// Owes `cond` where the code stands, under its path condition.
fn spec_owe(sink: &mut CoreSpecSink, cond: CoreExpr) with Alloc {
    let mut owed = cond;
    let mut gi = sink.guards.len();
    while gi > 0usize decreases gi {
        gi -= 1usize;
        owed = spec_op2(SpecOp::Implies, sink.guards[gi].clone(), owed);
    }
    sink.owed.push(owed);
}

/// Whether the call `base.ms(..)` of `nargs` arguments is one a spec reads as a total operation,
/// which owes nothing.
fn spec_method_is_total(hir: &HirArena, base: HirExprId, ms: &str, nargs: usize) -> bool with Alloc {
    if spec_reads_by_name(ms) && !spec_method_may_be_own(hir, base, ms, 8u32) { return true; }
    let int_op = (nargs == 2usize && (ms == "wrapping_add" || ms == "wrapping_sub" || ms == "wrapping_mul"
        || ms == "wrapping_shl" || ms == "wrapping_shr" || ms == "saturating_add" || ms == "saturating_sub"
        || ms == "saturating_mul")) || (nargs == 1usize && ms == "wrapping_neg");
    if !int_op { return false; }
    match spec_value_kind(hir, base, 8u32) {
        Option::Some(Option::Some(_)) => true,
        _ => false,
    }
}

/// The names a ghost call of the method `ms` on `base` is recorded by for `pcc_cli` to refuse:
/// with the receiver's type where no method of another type can be meant.
fn spec_record_method(hir: &HirArena, base: HirExprId, ms: &str, out: &mut Vec<String>) with Alloc {
    let t = spec_recv_ty(hir, base, 8u32);
    let mut ty = String::new();
    if ty_is_known(hir, t) {
        match hir.ty(t) {
            HirType::Int(k) => ty.push_str(spec_int_name(*k)),
            HirType::Bool => ty.push_str("bool"),
            HirType::Char => ty.push_str("char"),
            HirType::Str => ty.push_str("str"),
            HirType::Adt { item, .. } => {
                if (item.index() as usize) < hir.items.len() {
                    let mut full = String::new();
                    format_name_core(&hir.item(*item).name, &mut full);
                    let f = full.as_str();
                    let library = f.starts_with("std::") || f.starts_with("lang::") || f == "Seq";
                    // `Box` and `FmtBuf` also have the methods of what they dereference to.
                    if library && !spec_ends_with_segment(f, "Box") && !spec_ends_with_segment(f, "FmtBuf") {
                        let b = f.as_bytes();
                        let mut at = 0usize;
                        for i in 0usize..b.len() {
                            if b[i] == b':' { at = i + 1usize; }
                        }
                        for i in at..b.len() { ty.push(b[i] as char); }
                    }
                    // `String` dereferences to `str`, whose methods it also has.
                    if ty.as_str() == "String" {
                        let mut s = String::from_str("str::");
                        s.push_str(ms);
                        out.push(s);
                    }
                }
            }
            _ => {}
        }
    }
    if !ty.is_empty() { ty.push_str("::"); }
    ty.push_str(ms);
    out.push(ty);
}

fn spec_int_name(k: IntKind) -> &'static str {
    match k {
        IntKind::U8 => "u8", IntKind::U16 => "u16", IntKind::U32 => "u32", IntKind::U64 => "u64",
        IntKind::Usize => "usize", IntKind::I8 => "i8", IntKind::I16 => "i16", IntKind::I32 => "i32",
        IntKind::I64 => "i64", IntKind::Isize => "isize", IntKind::Nat => "Nat", IntKind::Int => "Int",
    }
}

fn spec_ends_with_segment(path: &str, seg: &str) -> bool {
    if path == seg { return true; }
    let p = path.as_bytes();
    let s = seg.as_bytes();
    if p.len() < s.len() + 2usize { return false; }
    let at = p.len() - s.len();
    if p[at - 1usize] != b':' || p[at - 2usize] != b':' { return false; }
    for i in 0usize..s.len() {
        if p[at + i] != s[i] { return false; }
    }
    true
}

/// Whether `base[..]` in ghost code is the indexing of a sequence, array or `std` collection, not a
/// method of an `Index` impl.
fn spec_index_is_builtin(hir: &HirArena, base: HirExprId) -> bool with Alloc {
    let bt = spec_recv_ty(hir, base, 8u32);
    if ty_is_known(hir, bt) {
        let seq = match hir.ty(bt) {
            HirType::Slice(_) | HirType::Array { .. } | HirType::Str => true,
            HirType::Adt { item, .. } => (item.index() as usize) < hir.items.len() && {
                let mut full = String::new();
                format_name_core(&hir.item(*item).name, &mut full);
                let f = full.as_str();
                is_std_vec(&hir.item(*item).name) || f == "std::alloc::string::String"
                    || f == "Seq" || f == "lang::seq::Seq"
            },
            _ => false,
        };
        return seq && !trait_impl_gives(hir, Option::Some(bt), "index");
    }
    spec_is_std_seq_result(hir, base, 8u32) || !names_contain(&hir.own_methods, "index")
}

/// Whether the ghost closure `eid` holds something that owes: a contract of its own, an `assert`,
/// a call with a `requires`, or what `ghost_unchecked` refuses. Nothing lowers its body, so what it
/// calls must owe nothing; the names it calls are added to `foreign`.
fn ghost_closure_owes(hir: &HirArena, eid: HirExprId, foreign: &mut Vec<String>, fuel: u32) -> bool with Alloc
    decreases (fuel, 0u32)
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() { return true; }
    let HirExprKind::Closure { body, clauses, .. } = &hir.expr(eid).kind else { return true; };
    if clauses.len() > 0usize || (body.index() as usize) >= hir.bodies.len() { return true; }
    let scan = scan_hir_tree(hir, hir.body(*body).root);
    if scan.asserts.len() > 0usize || scan.opaque || scan.mutates_ghost { return true; }
    for i in 0usize..scan.calls.len() {
        if hir_call_owes(hir, scan.calls[i]) { return true; }
        if let Option::Some(path) = hir_call_foreign_path(hir, scan.calls[i]) { foreign.push(path); }
    }
    let none: Vec<HirExprId> = Vec::new();
    !ghost_unchecked(hir, &scan, true, &none, foreign, fuel - 1u32).is_empty()
}

/// Why the ghost code of `scan` holds something whose obligations nothing checks, or empty: a
/// closure that owes, a function with a `requires` used as a value, an application of a function
/// value other than a `ghost fn`, or an indexing through an `Index` impl. The methods it calls by
/// name, and the paths it uses as values, are added to `foreign`, unless `accounted` lists the
/// call. All of a clause's code is ghost.
fn ghost_unchecked(hir: &HirArena, scan: &HirScan, clause: bool, accounted: &Vec<HirExprId>, foreign: &mut Vec<String>, fuel: u32) -> String with Alloc
    decreases (fuel, 1u32)
{
    for i in 0usize..scan.closures.len() {
        let e = scan.closures[i];
        if (e.index() as usize) >= hir.exprs.len() || !(clause || hir.expr(e).mode == HirMode::Ghost) { continue; }
        if ghost_closure_owes(hir, e, foreign, fuel) {
            return String::from_str("a closure in ghost code is not checked");
        }
    }
    for i in 0usize..scan.values.len() {
        let e = scan.values[i];
        if (e.index() as usize) >= hir.exprs.len() || !(clause || hir.expr(e).mode == HirMode::Ghost) { continue; }
        match &hir.expr(e).kind {
            HirExprKind::ItemRef { item, .. } => {
                let (_, reqs) = spec_callee_requires(hir, *item);
                if reqs.len() > 0usize {
                    return String::from_str("a function with a `requires` used as a value in ghost code is not checked");
                }
            }
            HirExprKind::Field { field_name: Option::Some(nm), .. } => {
                let mut path = String::new();
                format_name_core(nm, &mut path);
                foreign.push(path);
            }
            _ => {}
        }
    }
    for i in 0usize..scan.indexes.len() {
        let e = scan.indexes[i];
        if (e.index() as usize) >= hir.exprs.len() || !(clause || hir.expr(e).mode == HirMode::Ghost) { continue; }
        let HirExprKind::Index { base, .. } = &hir.expr(e).kind else { continue; };
        if !spec_index_is_builtin(hir, *base) {
            return String::from_str("indexing through an `Index` impl in ghost code is not checked");
        }
    }
    for i in 0usize..scan.calls.len() {
        let e = scan.calls[i];
        if (e.index() as usize) >= hir.exprs.len() || !(clause || hir.expr(e).mode == HirMode::Ghost) { continue; }
        let HirExprKind::CallValue { callee_expr, args } = &hir.expr(e).kind else { continue; };
        if expr_id_listed(&hir.unchecked_applies, e) {
            return String::from_str("a function value applied in ghost code is not checked");
        }
        if (callee_expr.index() as usize) >= hir.exprs.len() { continue; }
        if hir.callee_is_field_of_receiver(*callee_expr, args) {
            if expr_id_listed(accounted, e) { continue; }
            let HirExprKind::Field { base, field_name: Option::Some(nm), .. } = &hir.expr(*callee_expr).kind else {
                return String::from_str("a method call in ghost code is not checked");
            };
            if spec_is_unit_tuple(hir, *base) { continue; }
            let mut ms = String::new();
            format_name_core(nm, &mut ms);
            if spec_method_is_total(hir, *base, ms.as_str(), args.len()) { continue; }
            spec_record_method(hir, *base, ms.as_str(), foreign);
        }
    }
    String::new()
}

/// The receiver a resolver leaves on a call of a path: `()`.
fn spec_is_unit_tuple(hir: &HirArena, e: HirExprId) -> bool {
    (e.index() as usize) < hir.exprs.len() && match &hir.expr(e).kind {
        HirExprKind::TupleLit(es) => es.len() == 0usize,
        _ => false,
    }
}

/// The preconditions owed since the last take, in the order their calls are made.
fn spec_take_owed(sink: &mut CoreSpecSink) -> Option<CoreExpr> with Alloc {
    let mut acc: Option<CoreExpr> = Option::None;
    let owed = replace(&mut sink.owed, Vec::new());
    for i in 0usize..owed.len() {
        acc = spec_and_def(acc, Option::Some(owed[i].clone()));
    }
    acc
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
    decreases (fuel, 0u32)
{
    if fuel == 0u32 {
        return core_unsupported();
    }
    let e = hir.expr(expr_id);
    match &e.kind {
        HirExprKind::LitBool(b) => CoreExpr::Val(CoreOpnd::Lit(Val::Bool(*b))),
        HirExprKind::LitInt { value, unsigned, suffixed: _ } => {
            let (sg, w) = match spec_expr_int_kind(hir, expr_id) {
                Option::Some(Option::Some(p)) => p,
                _ => (Sg::U, W::W64),
            };
            // A negative literal only exists as the two's complement of a signed machine type.
            if !*unsigned && *value < 0i64 {
                if sg != Sg::S {
                    return core_unsupported();
                }
                return spec_word(w, value.cast_unsigned() & spec_width_max(w));
            }
            CoreExpr::Val(CoreOpnd::Lit(Val::Word(w, value.cast_unsigned())))
        }
        HirExprKind::LitChar(c) => {
            CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W32, (*c) as u64)))
        }
        HirExprKind::Local(lid) => {
            match hir.get_local(*lid) {
                Option::Some(loc) => {
                    if loc.is_result_binder {
                        for ri in 0usize..sink.result_lids.len() {
                            if sink.result_lids[ri].0 == *lid {
                                return CoreExpr::Result(sink.result_lids[ri].1);
                            }
                        }
                        // Only a dependency signature has no result table; it names one result.
                        return if sink.result_lids.is_empty() { CoreExpr::Result(0u32) } else { core_unsupported() };
                    }
                    if let Option::Some(se) = &sink.self_subst {
                        let mut nm = String::new();
                        format_name_core(&loc.name, &mut nm);
                        if nm.as_str() == "self" {
                            return se.clone();
                        }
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
                    // A local with no value (one the machine code may have changed) is unknown.
                    core_unsupported()
                }
            }
        }
        HirExprKind::Old(lid) => {
            // The value at function entry: by parameter, never by the block slot `x` occupies now.
            for ei in 0usize..sink.entry_slots.len() {
                if sink.entry_slots[ei].0 == *lid {
                    return CoreExpr::Old(sink.entry_slots[ei].1);
                }
            }
            core_unsupported()
        }
        HirExprKind::ItemRef { item, ty_args: _ } => {
            let eref = ext_ref_for_hir_item(hir, *item);
            if ((*item).index() as usize) < hir.items.len() {
                sink.register_ext_name(eref.raw(), format_item_path_core(hir, *item));
            }
            CoreExpr::Call(eref, Vec::new())
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag: _ } => {
            let mut lhs_e = if (lhs.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *lhs, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            let guard = match *op {
                HirBinOp::And | HirBinOp::Implies => Option::Some(lhs_e.clone()),
                HirBinOp::Or => Option::Some(spec_not(&lhs_e)),
                _ => Option::None,
            };
            let guarded = guard.is_some();
            if let Option::Some(g) = guard { sink.guards.push(g); }
            let mut rhs_e = if (rhs.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *rhs, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            if guarded { let _ = sink.guards.pop(); }
            let mut word_w: W = W::W64;
            let mut is_signed_int = false;
            let signedness_matters = match *op {
                HirBinOp::Add | HirBinOp::Sub | HirBinOp::Mul | HirBinOp::Div | HirBinOp::Rem
                | HirBinOp::Lt | HirBinOp::Le | HirBinOp::Gt | HirBinOp::Ge => true,
                _ => false,
            };
            if signedness_matters && (spec_kind_unknown(hir, *lhs) || spec_kind_unknown(hir, *rhs)) {
                return core_unsupported();
            }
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
            let lhs_kind = spec_value_kind(hir, *lhs, 8u32);
            let rhs_kind = spec_value_kind(hir, *rhs, 8u32);
            if let Option::Some(Option::Some((sg, w))) = lhs_kind {
                word_w = w;
                if sg == Sg::S { is_signed_int = true; }
            }
            if let Option::Some(Option::Some((Sg::S, w))) = rhs_kind {
                is_signed_int = true;
                word_w = w;
            }
            // Arithmetic on machine values is the machine operation, which traps rather than
            // leave its type: the clause means something only where it would not.
            let is_arith = match *op {
                HirBinOp::Add | HirBinOp::Sub | HirBinOp::Mul | HirBinOp::Div | HirBinOp::Rem => true,
                _ => false,
            };
            let arith = if is_arith { spec_arith_kind(hir, *lhs, *rhs) } else { Option::Some(Option::None) };
            let Option::Some(machine) = arith else {
                return core_unsupported();
            };
            match machine {
                Option::Some((Sg::U, w)) => {
                    let want: Option<Option<(Sg, W)>> = Option::Some(Option::Some((Sg::U, w)));
                    let a = spec_operand(hir, *lhs, lhs_e, want);
                    let b = spec_operand(hir, *rhs, rhs_e, want);
                    return match *op {
                        HirBinOp::Add => spec_fits(w, CoreExpr::Op(SpecOp::IntAdd, Vec::from([a, b]))),
                        HirBinOp::Sub => spec_fits(w, CoreExpr::Op(SpecOp::IntSub, Vec::from([a, b]))),
                        HirBinOp::Mul => spec_fits(w, CoreExpr::Op(SpecOp::IntMul, Vec::from([a, b]))),
                        HirBinOp::Div => CoreExpr::Op(SpecOp::IntTDiv, Vec::from([a, b])),
                        HirBinOp::Rem => CoreExpr::Op(SpecOp::IntTMod, Vec::from([a, b])),
                        _ => core_unsupported(),
                    };
                }
                Option::Some((Sg::S, w)) => {
                    word_w = w;
                    is_signed_int = true;
                    let want: Option<Option<(Sg, W)>> = Option::Some(Option::Some((Sg::S, w)));
                    lhs_e = spec_operand(hir, *lhs, lhs_e, want);
                    rhs_e = spec_operand(hir, *rhs, rhs_e, want);
                    if let Option::Some(v) = spec_fold(spec_int_op(*op), Sg::S, w, &lhs_e, &rhs_e) {
                        return v;
                    }
                }
                Option::None => {
                    if is_arith {
                        lhs_e = spec_retype(hir, *lhs, lhs_e, Option::Some(Option::None));
                        rhs_e = spec_retype(hir, *rhs, rhs_e, Option::Some(Option::None));
                    }
                }
            }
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
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Chk(Bin::Div, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::IntTDiv, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Rem => if is_signed_int {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Chk(Bin::Rem, Sg::S, word_w)), Vec::from([lhs_e, rhs_e]))
                } else {
                    CoreExpr::Op(SpecOp::IntTMod, Vec::from([lhs_e, rhs_e]))
                },
                HirBinOp::Eq | HirBinOp::Ne => {
                    let (a, b) = spec_words(hir, *lhs, lhs_e, *rhs, rhs_e);
                    if let Option::Some(v) = spec_fold_cmp(*op, lhs_kind, &a, rhs_kind, &b) {
                        return v;
                    }
                    let (l1, r1) = spec_coerce_signed_eq(hir, a, *lhs, b, *rhs);
                    let (r2, l2) = spec_coerce_signed_eq(hir, r1, *rhs, l1, *lhs);
                    CoreExpr::Op(if *op == HirBinOp::Eq { SpecOp::Eq } else { SpecOp::Ne }, Vec::from([l2, r2]))
                }
                HirBinOp::Lt | HirBinOp::Le | HirBinOp::Gt | HirBinOp::Ge => {
                    let (a, b) = spec_words(hir, *lhs, lhs_e, *rhs, rhs_e);
                    let mut a = a;
                    let mut b = b;
                    if let (Option::Some(Option::Some((Sg::S, wa))), Option::Some(Option::Some((Sg::S, wb)))) = (lhs_kind, rhs_kind) {
                        word_w = if spec_width_bits(wa) < spec_width_bits(wb) { wb } else { wa };
                        let want: Option<Option<(Sg, W)>> = Option::Some(Option::Some((Sg::S, word_w)));
                        a = spec_retype(hir, *lhs, a, want);
                        b = spec_retype(hir, *rhs, b, want);
                    }
                    if let Option::Some(v) = spec_fold_cmp(*op, lhs_kind, &a, rhs_kind, &b) {
                        return v;
                    }
                    // `>` and `>=` are `<` and `<=` with the operands swapped.
                    let strict = *op == HirBinOp::Lt || *op == HirBinOp::Gt;
                    let (x, y) = if *op == HirBinOp::Lt || *op == HirBinOp::Le { (a, b) } else { (b, a) };
                    if is_signed_int {
                        let rel = if strict { CmpRel::Lt } else { CmpRel::Le };
                        CoreExpr::Op(SpecOp::WordOp(CoreOp::Cmp(rel, Sg::S, word_w)), Vec::from([x, y]))
                    } else {
                        CoreExpr::Op(if strict { SpecOp::Lt } else { SpecOp::Le }, Vec::from([x, y]))
                    }
                }
                HirBinOp::And => CoreExpr::Op(SpecOp::And, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Or => CoreExpr::Op(SpecOp::Or, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Implies => CoreExpr::Op(SpecOp::Implies, Vec::from([lhs_e, rhs_e])),
                HirBinOp::Iff => CoreExpr::Op(SpecOp::Iff, Vec::from([lhs_e, rhs_e])),
                HirBinOp::BitAnd | HirBinOp::BitOr | HirBinOp::BitXor => {
                    let bin = match *op {
                        HirBinOp::BitAnd => Bin::And,
                        HirBinOp::BitOr => Bin::Or,
                        _ => Bin::Xor,
                    };
                    let mut sg = Sg::U;
                    if let Option::Some(k) = spec_bit_kind(lhs_kind, rhs_kind) {
                        sg = k.0;
                        word_w = k.1;
                        let want: Option<Option<(Sg, W)>> = Option::Some(Option::Some(k));
                        lhs_e = spec_operand(hir, *lhs, lhs_e, want);
                        rhs_e = spec_operand(hir, *rhs, rhs_e, want);
                    }
                    if lhs_kind.is_some() || rhs_kind.is_some() {
                        if let Option::Some(v) = spec_fold(spec_int_op(*op), sg, word_w, &lhs_e, &rhs_e) {
                            return v;
                        }
                    }
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Wrap(bin, word_w, PrimKey::Bitwise(bin, word_w))), Vec::from([lhs_e, rhs_e]))
                }
                HirBinOp::Shl | HirBinOp::Shr => {
                    let bin = if *op == HirBinOp::Shl { Bin::Shl } else { Bin::Shr };
                    if let Option::Some(Option::Some((sg, w))) = lhs_kind {
                        let a = spec_as_word(hir, *lhs, lhs_e);
                        let k = spec_operand(hir, *rhs, rhs_e, Option::Some(Option::Some((Sg::U, W::W32))));
                        return spec_shift(bin, sg, w, a, k);
                    }
                    // `Nat`/`Int` shifts have no width: only constants that fit 64 bits are kept.
                    if let (CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, a))), CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, k)))) = (&lhs_e, &rhs_e) {
                        if *k < 64u64 {
                            let amt = u32::truncate(*k);
                            if *op == HirBinOp::Shr {
                                return spec_word(W::W64, *a >> amt);
                            }
                            if (*a << amt) >> amt == *a {
                                return spec_word(W::W64, *a << amt);
                            }
                        }
                    }
                    core_unsupported()
                }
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
                // Negating a machine value is the machine operation, which traps on `MIN`: only a
                // constant or a `Nat`/`Int` value negates here.
                HirUnOp::Neg => match spec_value_kind(hir, *operand, 8u32) {
                    Option::Some(Option::Some((Sg::S, w))) => {
                        let word = spec_as_word(hir, *operand, inner);
                        match spec_lit(&word) {
                            Option::Some(v) => spec_neg_word(hir, *operand, v, w),
                            Option::None => core_unsupported(),
                        }
                    }
                    kind => {
                        let math = spec_is_int_literal(hir, *operand, 8u32) || match kind {
                            Option::Some(Option::None) => true,
                            _ => false,
                        };
                        if math { CoreExpr::Op(SpecOp::IntNeg, Vec::from([inner])) } else { core_unsupported() }
                    }
                },
                // The complement of a machine integer is taken at its width; of a `bool`, negation.
                HirUnOp::Not => match spec_value_kind(hir, *operand, 8u32) {
                    Option::Some(Option::Some((_, w))) => {
                        let word = spec_as_word(hir, *operand, inner);
                        match spec_lit(&word) {
                            Option::Some(v) => spec_word(w, (v ^ u64::MAX) & spec_width_max(w)),
                            Option::None => CoreExpr::Op(SpecOp::WordOp(CoreOp::Not(w)), Vec::from([word])),
                        }
                    }
                    Option::Some(Option::None) => core_unsupported(),
                    Option::None => CoreExpr::Op(SpecOp::Not, Vec::from([inner])),
                },
                HirUnOp::Deref | HirUnOp::Ref | HirUnOp::MutRef => inner,
            }
        }
        HirExprKind::Call { callee, ty_args: _, args, has_token_index_arg: _ } => {
            let ghost_callee = spec_is_ghost_fn(hir, *callee);
            let mut lowered_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                let arg_id = args[i].0;
                if (arg_id.index() as usize) < hir.exprs.len() {
                    let a = lower_spec_expr_bounded(hir, arg_id, env, sink, fuel - 1u32);
                    let want = spec_param_kind(hir, *callee, i, args.len());
                    // A ghost function's signed parameter is the integer itself, not a word.
                    lowered_args.push(if ghost_callee { spec_retype(hir, arg_id, a, want) } else { spec_operand(hir, arg_id, a, want) });
                }
            }
            let eref = ext_ref_for_hir_item(hir, *callee);
            if ((*callee).index() as usize) < hir.items.len() {
                sink.register_ext_name(eref.raw(), format_item_path_core(hir, *callee));
            }
            if !sink.quiet {
                sink.seen_calls.push(expr_id);
                spec_owe_call(hir, expr_id, *callee, &lowered_args, sink, fuel - 1u32);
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
                            if !sink.quiet { sink.seen_calls.push(expr_id); }
                            if spec_reads_by_name(ms) && spec_method_may_be_own(hir, *base, ms, 8u32) {
                                if !sink.quiet { spec_record_method(hir, *base, ms, &mut sink.foreign_calls); }
                                return core_unsupported();
                            }
                            let base_e = if (base.index() as usize) < hir.exprs.len() {
                                lower_spec_expr_bounded(hir, *base, env, sink, fuel - 1u32)
                            } else {
                                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
                            };
                            if ms == "len" && args.len() == 1usize {
                                return CoreExpr::Op(SpecOp::WordOp(CoreOp::Len), Vec::from([base_e]));
                            }
                            if (ms == "cast_unsigned" || ms == "cast_signed") && args.len() == 1usize {
                                return spec_as_word(hir, *base, base_e);
                            }
                            if (ms == "as_slice" || ms == "view") && args.len() == 1usize {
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
                                let idx_e = spec_operand(hir, idx_id, idx_e, Option::Some(Option::Some((Sg::U, W::W64))));
                                return CoreExpr::Op(SpecOp::WordOp(CoreOp::Index), Vec::from([base_e, idx_e]));
                            }
                            if let Option::Some(Option::Some((bsg, bw))) = spec_value_kind(hir, *base, 8u32) {
                                let base_w = spec_as_word(hir, *base, base_e);
                                if ms == "wrapping_neg" && args.len() == 1usize {
                                    let zero = spec_word(bw, 0u64);
                                    if bsg == Sg::S {
                                        if let Option::Some(v) = spec_fold_method(ms, bw, &base_w, &zero) {
                                            return v;
                                        }
                                    }
                                    return spec_wrap(Bin::Sub, bw, zero, base_w);
                                }
                                if args.len() != 2usize || (args[1usize].0.index() as usize) >= hir.exprs.len() {
                                    return core_unsupported();
                                }
                                // The checker lets a ghost value of another integer type through here, and the
                                // translations assume the argument fits the receiver's type.
                                let arg_id = args[1usize].0;
                                let is_lit = match &hir.expr(arg_id).kind { HirExprKind::LitInt { .. } => true, _ => false };
                                let shift = ms == "wrapping_shl" || ms == "wrapping_shr";
                                let arg_ok = if shift {
                                    spec_value_kind(hir, arg_id, 8u32).is_some()
                                } else {
                                    is_lit || match spec_value_kind(hir, arg_id, 8u32) {
                                        Option::Some(Option::Some((asg, aw))) => asg == bsg && aw == bw,
                                        _ => false,
                                    }
                                };
                                if !arg_ok {
                                    return core_unsupported();
                                }
                                let rhs_e = lower_spec_expr_bounded(hir, arg_id, env, sink, fuel - 1u32);
                                let want: Option<Option<(Sg, W)>> = if shift {
                                    Option::Some(Option::Some((Sg::U, W::W32)))
                                } else {
                                    Option::Some(Option::Some((bsg, bw)))
                                };
                                let rhs_e = spec_operand(hir, arg_id, rhs_e, want);
                                if !sink.quiet && (ms == "wrapping_div" || ms == "wrapping_rem") {
                                    spec_owe(sink, spec_op2(SpecOp::Ne, rhs_e.clone(), spec_word(bw, 0u64)));
                                    sink.accounted.push(expr_id);
                                }
                                if bsg == Sg::S {
                                    if let Option::Some(v) = spec_fold_method(ms, bw, &base_w, &rhs_e) {
                                        return v;
                                    }
                                }
                                return spec_int_method(ms, bsg, bw, base_w, rhs_e);
                            }
                        }
                        let h = hash_name_u64(fn_nm);
                        let called = String::from_str(ms);
                        sink.register_ext_name(h, String::from_str(ms));
                        let elem = if !base_is_empty_tuple {
                            spec_elem_kind(hir, *base, 8u32)
                        } else if ms == "singleton" {
                            spec_ty_elem_kind(hir, e.ty)
                        } else if args.len() > 0usize {
                            spec_elem_kind(hir, args[0usize].0, 8u32)
                        } else {
                            Option::None
                        };
                        let mut lowered_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
                        for ai in 0usize..args.len() {
                            let arg_id = args[ai].0;
                            if (arg_id.index() as usize) < hir.exprs.len() {
                                let a = lower_spec_expr_bounded(hir, arg_id, env, sink, fuel - 1u32);
                                lowered_args.push(spec_operand(hir, arg_id, a, spec_seq_arg_kind(ms, elem, ai)));
                            }
                        }
                        if !sink.quiet {
                            if base_is_empty_tuple {
                                sink.seen_calls.push(expr_id);
                                sink.foreign_calls.push(called);
                            } else {
                                let divides = called.as_str() == "div_euclid" || called.as_str() == "rem_euclid"
                                    || called.as_str() == "tdiv" || called.as_str() == "tmod";
                                let math = match spec_value_kind(hir, *base, 8u32) { Option::Some(Option::None) => true, _ => false };
                                if divides && math && lowered_args.len() == 2usize {
                                    let zero = CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, 0u64)));
                                    spec_owe(sink, spec_op2(SpecOp::Ne, lowered_args[1usize].clone(), zero));
                                    sink.accounted.push(expr_id);
                                } else if !spec_method_is_total(hir, *base, called.as_str(), args.len()) {
                                    spec_record_method(hir, *base, called.as_str(), &mut sink.foreign_calls);
                                }
                            }
                        }
                        return CoreExpr::Call(ExtRef::from_raw(h), lowered_args);
                    }
                }
            }
            core_unsupported()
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
            // A field of a struct declared elsewhere, at its declared position. An unknown one
            // must not stand for some other field of the struct.
            let mut pos = *field_index;
            if pos == FIELD_UNRESOLVED {
                for i in 0usize..hir.extern_field_reads.len() {
                    if hir.extern_field_reads[i].0.index() == expr_id.index() { pos = hir.extern_field_reads[i].1 as usize; }
                }
            }
            if pos == FIELD_UNRESOLVED { return core_unsupported(); }
            CoreExpr::Op(
                SpecOp::WordOp(CoreOp::Get(u32::truncate(pos))),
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
            let idx_e = spec_operand(hir, *index, idx_e, Option::Some(Option::Some((Sg::U, W::W64))));
            CoreExpr::Op(SpecOp::WordOp(CoreOp::Index), Vec::from([base_e, idx_e]))
        }
        HirExprKind::StructLit { item, fields } => {
            for i in 0usize..hir.unplaced_lits.len() {
                if hir.unplaced_lits[i] == expr_id { return core_unsupported(); }
            }
            let mut cname = String::new();
            let mut start_f: usize = 0usize;
            let mut is_enum = false;
            let mut variant: Option<usize> = Option::None;
            if ((*item).index() as usize) < hir.items.len() {
                cname = format_item_path_core(hir, *item);
                if let HirItemKind::Enum { variants, .. } = &hir.item(*item).kind {
                    is_enum = true;
                    if fields.len() > 0usize {
                        let discr = fields[0usize].0;
                        start_f = 1usize;
                        variant = Option::Some(discr);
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
            // Arguments go in field order, whatever order the source writes them in.
            let mut keys: Vec<usize> = Vec::with_capacity(fields.len());
            for fi in start_f..fields.len() {
                let fe = fields[fi].1;
                if (fe.index() as usize) < hir.exprs.len() {
                    let mut at = keys.len();
                    while at > 0usize && keys[at - 1usize] > fields[fi].0 decreases at { at -= 1usize; }
                    keys.insert(at, fields[fi].0);
                    let v = lower_spec_expr_bounded(hir, fe, env, sink, fuel - 1u32);
                    // A variant's literal numbers its payload from 1, after the tag.
                    let pos = if is_enum && fields[fi].0 > 0usize { fields[fi].0 - 1usize } else { fields[fi].0 };
                    let want = spec_field_kind(hir, expr_id, *item, variant, pos);
                    lowered_args.insert(at, spec_operand(hir, fe, v, want));
                }
            }
            CoreExpr::Call(ExtRef::from_raw(h), lowered_args)
        }
        HirExprKind::Cast { expr: inner, target, lossless } => {
            if (inner.index() as usize) >= hir.exprs.len() || (target.index() as usize) >= hir.types.len() {
                return core_unsupported();
            }
            let ie = lower_spec_expr_bounded(hir, *inner, env, sink, fuel - 1u32);
            let sty = hir.expr(*inner).ty;
            if (sty.index() as usize) >= hir.types.len() {
                return core_unsupported();
            }
            if let Option::Some(tk) = spec_ty_int_kind(hir, *target) {
                let ie = spec_as_word(hir, *inner, ie);
                if let Option::Some(sk) = spec_value_kind(hir, *inner, 8u32) {
                    // `as` never truncates: where the types alone do not keep the value, it has to
                    // fit (`T::truncate` is the operation that drops bits).
                    if *lossless && !spec_cast_keeps(sk, tk) {
                        return match tk {
                            Option::Some((Sg::U, tw)) => match sk {
                                Option::Some((Sg::S, _)) => core_unsupported(),
                                _ => spec_cast_fits(tw, ie),
                            },
                            _ => core_unsupported(),
                        };
                    }
                    // A constant converts outright: its low bits, after sign extension.
                    if let (Option::Some((ssg, sw)), Option::Some((_, tw))) = (sk, tk) {
                        if let Option::Some(v) = spec_lit(&ie) {
                            let x = int_canon(v, u32::truncate(spec_width_bits(sw)), ssg == Sg::S);
                            return spec_word(tw, x & spec_width_max(tw));
                        }
                    }
                    return spec_int_cast(sk, tk, ie);
                }
                match hir.ty(sty) {
                    HirType::Char => return spec_int_cast(Option::Some((Sg::U, W::W32)), tk, ie),
                    HirType::Adt { .. } | HirType::Error => return core_unsupported(),
                    _ => {}
                }
                return ie;
            }
            ie
        }
        HirExprKind::Narrow { expr: inner, target } => {
            if (inner.index() as usize) >= hir.exprs.len() {
                return core_unsupported();
            }
            let ie = lower_spec_expr_bounded(hir, *inner, env, sink, fuel - 1u32);
            // Checked narrowing is exact only when the value fits, which the definedness condition
            // of `Narrow` demands; signed sources or targets are only expressible for constants.
            let sk = spec_value_kind(hir, *inner, 8u32);
            let tk = spec_ty_int_kind(hir, *target);
            if let (Option::Some(Option::Some((ssg, sw))), Option::Some(Option::Some((tsg, tw)))) = (sk, tk) {
                let word = spec_as_word(hir, *inner, ie.clone());
                if let Option::Some(v) = spec_lit(&word) {
                    let x = int_canon(v, u32::truncate(spec_width_bits(sw)), ssg == Sg::S);
                    let fits = int_fits(x, ssg == Sg::S, u32::truncate(spec_width_bits(tw)), tsg == Sg::S);
                    return if fits { spec_word(tw, x & spec_width_max(tw)) } else { core_unsupported() };
                }
            }
            match (sk, tk) {
                (Option::Some(Option::Some((Sg::U, sw))), Option::Some(Option::Some((Sg::U, tw)))) => {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Narrow(Sg::U, sw, Sg::U, tw)), Vec::from([ie]))
                }
                (Option::Some(Option::None), Option::Some(Option::Some((Sg::U, tw)))) => {
                    CoreExpr::Op(SpecOp::WordOp(CoreOp::Narrow(Sg::U, W::W64, Sg::U, tw)), Vec::from([ie]))
                }
                _ => core_unsupported(),
            }
        }
        HirExprKind::GhostBlock(inner) => {
            if (inner.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *inner, env, sink, fuel - 1u32)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            }
        }
        HirExprKind::Block { stmts, tail } => {
            let mut blk_env = env.clone_env();
            // An `assert` of the block guards what follows it: the `assert` is itself proven.
            let outer_guards = sink.guards.len();
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { pat, init, .. } => {
                            if (init.index() as usize) < hir.exprs.len() && (pat.index() as usize) < hir.pats.len() {
                                let iv = lower_spec_expr_bounded(hir, *init, &blk_env, sink, fuel - 1u32);
                                if let HirPatKind::Binding { local, .. } = &hir.pat(*pat).kind {
                                    // A bound value is a value of the local's type.
                                    let kind = match hir.get_local(*local) {
                                        Option::Some(l) => spec_ty_int_kind(hir, l.ty),
                                        Option::None => Option::None,
                                    };
                                    blk_env.ghost_exprs.push((*local, spec_operand(hir, *init, iv, kind)));
                                }
                            }
                        }
                        HirStmtKind::Assert { prop, by_step, .. } => {
                            if (prop.index() as usize) < hir.exprs.len() {
                                let by_guards = sink.guards.len();
                                if let Option::Some(HirByStep::ProofExpr(pe)) = by_step {
                                    spec_guard_by_asserts(hir, *pe, &blk_env, sink, fuel - 1u32);
                                }
                                let p = lower_spec_expr_bounded(hir, *prop, &blk_env, sink, fuel - 1u32);
                                sink.guards.truncate(by_guards);
                                sink.guards.push(p);
                            }
                        }
                        HirStmtKind::Expr { expr, .. } | HirStmtKind::GhostStmt(expr) => {
                            if (expr.index() as usize) < hir.exprs.len() {
                                let _ = lower_spec_expr_bounded(hir, *expr, &blk_env, sink, fuel - 1u32);
                            }
                        }
                        _ => {}
                    }
                }
            }
            let value = match tail {
                Option::Some(t) => {
                    if (t.index() as usize) < hir.exprs.len() {
                        let v = lower_spec_expr_bounded(hir, *t, &blk_env, sink, fuel - 1u32);
                        let words = spec_is_word_value(hir, expr_id, 8u32);
                        spec_branch(hir, *t, v, words, spec_merge_kind(hir, expr_id))
                    } else {
                        CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
                    }
                }
                Option::None => CoreExpr::Val(CoreOpnd::Lit(Val::Unit)),
            };
            sink.guards.truncate(outer_guards);
            value
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let c_e = if (cond.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *cond, env, sink, fuel - 1u32)
            } else {
                core_unsupported()
            };
            let words = spec_is_word_value(hir, expr_id, 8u32);
            let kind = spec_merge_kind(hir, expr_id);
            sink.guards.push(c_e.clone());
            let t_e = if (then_branch.index() as usize) < hir.exprs.len() {
                let v = lower_spec_expr_bounded(hir, *then_branch, env, sink, fuel - 1u32);
                spec_branch(hir, *then_branch, v, words, kind)
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            let _ = sink.guards.pop();
            sink.guards.push(spec_not(&c_e));
            let e_e = match else_branch {
                Option::Some(eb) => {
                    if (eb.index() as usize) < hir.exprs.len() {
                        let v = lower_spec_expr_bounded(hir, *eb, env, sink, fuel - 1u32);
                        spec_branch(hir, *eb, v, words, kind)
                    } else {
                        CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
                    }
                }
                Option::None => CoreExpr::Val(CoreOpnd::Lit(Val::Unit)),
            };
            let _ = sink.guards.pop();
            CoreExpr::Op(SpecOp::WordOp(CoreOp::Select), Vec::from([c_e, t_e, e_e]))
        }
        HirExprKind::TupleLit(es) => {
            let mut args: Vec<CoreExpr> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                if (es[i].index() as usize) < hir.exprs.len() {
                    let v = lower_spec_expr_bounded(hir, es[i], env, sink, fuel - 1u32);
                    args.push(spec_operand(hir, es[i], v, spec_tuple_kind(hir, expr_id, i)));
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
                let v = lower_spec_expr_bounded(hir, *expected, env, sink, fuel - 1u32);
                let words = spec_is_word_value(hir, *call, 8u32);
                spec_branch(hir, *expected, v, words, spec_value_kind(hir, *call, 8u32))
            } else {
                CoreExpr::Val(CoreOpnd::Lit(Val::Unit))
            };
            CoreExpr::Op(SpecOp::Eq, Vec::from([call_e, exp_e]))
        }
        HirExprKind::Match { scrutinee, arms } => {
            if arms.len() == 0usize || (scrutinee.index() as usize) >= hir.exprs.len() || !spec_match_modelled(hir, arms.as_slice()) {
                return core_unsupported();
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
                let is_last = ai + 1usize == arms.len();
                let arm_guards = sink.guards.len();
                if !is_last {
                    if let Option::Some(k) = arm_key_opt {
                        sink.guards.push(spec_op2(SpecOp::Eq, tag_e.clone(), CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, k)))));
                    }
                } else {
                    for pi in 0usize..prev_keys.len() {
                        sink.guards.push(spec_op2(SpecOp::Ne, tag_e.clone(), CoreExpr::Val(CoreOpnd::Lit(Val::Word(W::W64, prev_keys[pi])))));
                    }
                }
                let body_e = if (arm.body.index() as usize) < hir.exprs.len() {
                    lower_spec_expr_bounded(hir, arm.body, &arm_env, sink, fuel - 1u32)
                } else {
                    core_unsupported()
                };
                sink.guards.truncate(arm_guards);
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
                Option::None => core_unsupported(),
            }
        }
        HirExprKind::Quant { is_forall, binders, body, is_bounded: _ } => {
            let outer_owed = replace(&mut sink.owed, Vec::new());
            let outer_split = replace(&mut sink.split_lemmas, false);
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
                        if let Option::Some(Option::Some((_, bw))) = spec_ty_int_kind(hir, *ty) {
                            let q_e = CoreExpr::Val(CoreOpnd::Param(qslot));
                            guards.push(CoreExpr::Op(SpecOp::Le, Vec::from([q_e, spec_word(bw, spec_width_max(bw))])));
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
                        let is_range = (domain.index() as usize) < hir.exprs.len() && match &hir.expr(*domain).kind {
                            HirExprKind::Slice { .. } => true,
                            _ => false,
                        };
                        if !is_range {
                            // Membership in a sequence domain has no `Core₀` form.
                            guards.push(core_unsupported());
                        }
                        if (domain.index() as usize) < hir.exprs.len() {
                            if let HirExprKind::Slice { lo, hi, inclusive, .. } = &hir.expr(*domain).kind {
                                // A range over signed values is a range of words only between
                                // non-negative constants.
                                let bkind = spec_ty_int_kind(hir, pty);
                                let mut signed: Option<W> = match bkind {
                                    Option::Some(Option::Some((Sg::S, w))) => Option::Some(w),
                                    _ => Option::None,
                                };
                                let mut lo_lit: Option<u64> = Option::None;
                                let mut hi_lit: Option<u64> = Option::None;
                                if let Option::Some(le) = lo {
                                    if (le.index() as usize) < hir.exprs.len() {
                                        let lo_e = lower_spec_expr_bounded(hir, *le, &q_env, sink, fuel - 1u32);
                                        let lo_e = spec_operand(hir, *le, lo_e, bkind);
                                        if bkind.is_none() {
                                            if let Option::Some(Option::Some((Sg::S, w))) = spec_value_kind(hir, *le, 8u32) { signed = Option::Some(w); }
                                        }
                                        lo_lit = spec_lit(&lo_e);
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
                                        let hi_e = lower_spec_expr_bounded(hir, *he, &q_env, sink, fuel - 1u32);
                                        let hi_e = spec_operand(hir, *he, hi_e, bkind);
                                        if bkind.is_none() {
                                            if let Option::Some(Option::Some((Sg::S, w))) = spec_value_kind(hir, *he, 8u32) { signed = Option::Some(w); }
                                        }
                                        hi_lit = spec_lit(&hi_e);
                                        let cmp_op = if *inclusive { SpecOp::Le } else { SpecOp::Lt };
                                        guards.push(CoreExpr::Op(cmp_op, Vec::from([qvar_e, hi_e])));
                                    }
                                }
                                if let Option::Some(w) = signed {
                                    let half = 1u64 << u32::truncate(spec_width_bits(w) - 1u64);
                                    let low_ok = match lo_lit { Option::Some(v) => v < half, Option::None => false };
                                    let high_ok = match hi_lit { Option::Some(v) => v < half, Option::None => false };
                                    if !(low_ok && high_ok) {
                                        guards.push(core_unsupported());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut g_opt: Option<CoreExpr> = Option::None;
            if guards.len() > 0usize {
                let mut gi = guards.len();
                let mut g_all = guards[gi - 1usize].clone();
                gi -= 1usize;
                while gi > 0usize decreases gi {
                    gi -= 1usize;
                    let prev_g = g_all;
                    g_all = CoreExpr::Op(SpecOp::And, Vec::from([guards[gi].clone(), prev_g]));
                }
                g_opt = Option::Some(g_all);
            }
            let body_guards = sink.guards.len();
            if let Option::Some(g) = &g_opt { sink.guards.push(g.clone()); }
            let mut body_e = if (body.index() as usize) < hir.exprs.len() {
                lower_spec_expr_bounded(hir, *body, &q_env, sink, fuel - 1u32)
            } else {
                core_unsupported()
            };
            sink.guards.truncate(body_guards);
            if let Option::Some(g_all) = g_opt {
                let prev_b = body_e;
                body_e = if *is_forall {
                    CoreExpr::Op(SpecOp::Implies, Vec::from([g_all, prev_b]))
                } else {
                    CoreExpr::Op(SpecOp::And, Vec::from([g_all, prev_b]))
                };
            }
            let q_id = u32::truncate(sink.quant_metas.len());
            // What the calls under the binders owe is owed for every value of them.
            let inner = replace(&mut sink.owed, outer_owed);
            sink.split_lemmas = outer_split;
            for i in 0usize..inner.len() {
                let marker = ExtRef::from_raw(CORE_DEF_FORALL_EXT_BASE + (q_id as u64));
                sink.owed.push(CoreExpr::Call(marker, Vec::from([inner[i].clone()])));
            }
            sink.quant_metas.push(CoreQuantMeta {
                q_id,
                is_forall: *is_forall,
                binder_slots: b_slots,
                binder_tys: b_tys,
            });
            CoreExpr::Call(ExtRef::from_raw(CORE_QUANT_EXT_BASE + (q_id as u64)), Vec::from([body_e]))
        }
        _ => core_unsupported(),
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
        core_unsupported()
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

fn width_bits(w: W) -> u32 {
    match w {
        W::W8 => 8u32,
        W::W16 => 16u32,
        W::W32 => 32u32,
        W::W64 => 64u32,
    }
}

/// How a pattern binds: which branch of each or-pattern matched, whether the value is still held
/// elsewhere (so arrays in it need their own copy), and whether the bindings are references into
/// that owner.
struct BindCtx {
    choice: Vec<(u32, usize)>,
    copy_values: bool,
    through_mut: bool,
}

impl Drop for BindCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let BindCtx { choice, copy_values: _, through_mut: _ } = self;
        let _ = choice;
    }
}

impl BindCtx {
    /// Bindings of a value no one else holds.
    fn fresh() -> BindCtx with Alloc {
        BindCtx { choice: Vec::new(), copy_values: false, through_mut: false }
    }

    fn chosen(&self, pat: HirPatId) -> usize {
        for i in 0usize..self.choice.len() {
            if self.choice[i].0 == pat.index() {
                return self.choice[i].1;
            }
        }
        0usize
    }
}

/// Whether `ty` is a shared reference to a slice: `&[T]`, or a reference to one.
pub fn is_slice_ref_ty(hir: &HirArena, ty: HirTyId) -> bool {
    let mut t = ty;
    let mut behind_ref = false;
    for _k in 0usize..8usize {
        if (t.index() as usize) >= hir.types.len() {
            return false;
        }
        match hir.ty(t) {
            HirType::Ref { inner, .. } => {
                t = *inner;
                behind_ref = true;
            }
            HirType::Slice(_) => return behind_ref,
            _ => return false,
        }
    }
    false
}

/// `val`, of type `ty`, made a slice if it is an array: the whole of it as a fat pointer.
pub fn array_as_slice(
    builder: &mut CoreFunBuilder,
    val: CoreOpndX,
    ty: TyIx,
    span: SourceSpan,
) -> (CoreOpndX, TyIx) with Alloc {
    let elem = match builder.ty_builder.types.get(ty.index() as usize) {
        Option::Some(TyShape::Arr(el, _)) => *el,
        _ => return (val, ty),
    };
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let slice_ty = intern_core_shape(builder, TyShape::Slice(elem));
    let len = emit1(builder, tag_structural_op(CoreOp::Len), Vec::from([val.clone()]), word_ty, span.copy());
    let lo: CoreOpndX = Opnd::Lit(Val::Word(W::W64, 0u64));
    let slice = emit1(builder, tag_structural_op(CoreOp::SubSlice), Vec::from([val, lo, len]), slice_ty, span);
    (slice, slice_ty)
}

/// A `mut` local of type `&[T]` holds a slice from where it is bound, whatever array it was made
/// from: a later assignment, a `&mut` borrow of it and a loop's join all take the local's shape,
/// and none of them converts what it already holds.
pub fn bound_value(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    local: HirLocalId,
    val: CoreOpndX,
    ty: TyIx,
    span: SourceSpan,
) -> (CoreOpndX, TyIx) with Alloc {
    let held_as_slice = match hir.get_local(local) {
        Option::Some(l) => l.is_mut && is_slice_ref_ty(hir, l.ty),
        Option::None => false,
    };
    if held_as_slice {
        array_as_slice(builder, val, ty, span)
    } else {
        (val, ty)
    }
}

/// Binds an HIR pattern `pat_id` to `val_opnd` inside `builder.env`.
fn bind_irrefutable_pat_simple(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    pat_id: HirPatId,
    val_opnd: CoreOpndX,
    val_ty: TyIx,
    ctx: &BindCtx,
    span: SourceSpan,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (pat_id.index() as usize) >= hir.pats.len() {
        report_unsupported("pattern nested too deeply to model", span);
        return;
    }
    let pat = hir.pat(pat_id);
    match &pat.kind {
        HirPatKind::Wild | HirPatKind::Error => {}
        HirPatKind::Binding { local, is_mut: _, is_ghost: _, subpat } => {
            let is_lin = hir.is_ty_linear(pat.ty);
            let bound = if ctx.copy_values {
                copy_for_new_owner(hir, builder, val_opnd.clone(), Option::None, pat.ty, span.copy())
            } else {
                val_opnd.clone()
            };
            let (bound, bound_ty) = bound_value(hir, builder, *local, bound, val_ty, span.copy());
            builder.env.bind(*local, bound, bound_ty, is_lin, false);
            let is_mut_ref = (pat.ty.index() as usize) < hir.types.len() && hir.ty(pat.ty).is_mut_ref();
            if ctx.through_mut || is_mut_ref {
                // Writing through it would not write the value it borrows from.
                builder.mut_ref_binds.push(*local);
            }
            match subpat {
                Option::Some(sp) => {
                    bind_irrefutable_pat_simple(hir, builder, *sp, val_opnd, val_ty, ctx, span, fuel - 1u32);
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
                        Option::Some(TyShape::Agg(fs)) => match fs.get(i) {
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
                        bind_irrefutable_pat_simple(hir, builder, sp, outs[0usize].clone(), sub_ty, ctx, span, fuel - 1u32);
                    } else {
                        bind_irrefutable_pat_simple(hir, builder, sp, val_opnd.clone(), val_ty, ctx, span, fuel - 1u32);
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
                        Option::Some(TyShape::Agg(fs)) => match fs.get(f_idx) {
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
                        bind_irrefutable_pat_simple(hir, builder, sp, outs[0usize].clone(), sub_ty, ctx, span, fuel - 1u32);
                    } else {
                        bind_irrefutable_pat_simple(hir, builder, sp, val_opnd.clone(), val_ty, ctx, span, fuel - 1u32);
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
                            if let Option::Some(ft) = fs.get(f_idx) {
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
                        bind_irrefutable_pat_simple(hir, builder, sp, outs[0usize].clone(), sub_ty, ctx, span, fuel - 1u32);
                    } else {
                        bind_irrefutable_pat_simple(hir, builder, sp, val_opnd.clone(), val_ty, ctx, span, fuel - 1u32);
                    }
                }
            }
        }
        HirPatKind::Ref(inner) => {
            bind_irrefutable_pat_simple(hir, builder, *inner, val_opnd, val_ty, ctx, span, fuel - 1u32);
        }
        HirPatKind::Slice { prefix, .. } => {
            for i in 0usize..prefix.len() {
                let sp = prefix[i];
                if pat_has_binding(hir, sp, 32u32) {
                    let (e, ety) = project_elem(builder, val_opnd.clone(), i, span.copy());
                    bind_irrefutable_pat_simple(hir, builder, sp, e, ety, ctx, span.copy(), fuel - 1u32);
                }
            }
        }
        HirPatKind::Or(alts) => {
            let k = ctx.chosen(pat_id);
            if k < alts.len() {
                bind_irrefutable_pat_simple(hir, builder, alts[k], val_opnd, val_ty, ctx, span, fuel - 1u32);
            }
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

fn opnd_is_agg(builder: &mut CoreFunBuilder, opnd: &CoreOpndX) -> bool with Alloc {
    match cur_block_opnd_ty(builder, opnd) {
        Option::Some(tix) => match builder.ty_builder.types.get(tix.index() as usize) {
            Option::Some(TyShape::Agg(_)) => true,
            _ => false,
        },
        Option::None => false,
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

/// Signed `saturating_add`/`saturating_sub` over two's complement words: overflow happens exactly
/// when the operand signs allow it and the wrapped result has the wrong sign.
fn emit_signed_saturating(
    builder: &mut CoreFunBuilder,
    is_add: bool,
    w: W,
    w_ty: TyIx,
    bool_ty: TyIx,
    a: CoreOpndX,
    b: CoreOpndX,
    span: SourceSpan,
) -> CoreOpndX with Alloc {
    let min_v = 1u64 << u32::truncate(spec_width_bits(w) - 1u64);
    // The annotations matter: without them the constructor is laid out before `D` of `Opnd<D>`
    // is known, and the backend drops the literal.
    let min: CoreOpndX = Opnd::Lit(Val::Word(w, min_v));
    let max: CoreOpndX = Opnd::Lit(Val::Word(w, min_v - 1u64));
    let bin = if is_add { Bin::Add } else { Bin::Sub };
    let res = builder.emit_op(
        tag_structural_op(CoreOp::Wrap(bin, w, PrimKey::ArithWrap(bin, Sg::U, w))),
        Vec::from([a.clone(), b.clone()]),
        Vec::from([w_ty]),
        span.copy(),
    )[0usize].clone();
    let a_neg = builder.emit_op(tag_structural_op(CoreOp::Cmp(CmpRel::Le, Sg::U, w)), Vec::from([min.clone(), a]), Vec::from([bool_ty]), span.copy())[0usize].clone();
    let a_neg_b = builder.emit_op(tag_structural_op(CoreOp::Cmp(CmpRel::Le, Sg::U, w)), Vec::from([min.clone(), b]), Vec::from([bool_ty]), span.copy())[0usize].clone();
    let r_neg = builder.emit_op(tag_structural_op(CoreOp::Cmp(CmpRel::Le, Sg::U, w)), Vec::from([min.clone(), res.clone()]), Vec::from([bool_ty]), span.copy())[0usize].clone();
    // Negative left operand: only a result that turned non-negative can have overflowed.
    let neg_checked = emit_select(builder, r_neg.clone(), res.clone(), min, w_ty, span.copy());
    let (neg_t, neg_e) = if is_add { (neg_checked, res.clone()) } else { (res.clone(), neg_checked) };
    let when_neg = emit_select(builder, a_neg_b.clone(), neg_t, neg_e, w_ty, span.copy());
    // Non-negative left operand: only a result that turned negative can have overflowed.
    let pos_checked = emit_select(builder, r_neg, max, res.clone(), w_ty, span.copy());
    let (pos_t, pos_e) = if is_add { (res, pos_checked) } else { (pos_checked, res) };
    let when_pos = emit_select(builder, a_neg_b, pos_t, pos_e, w_ty, span.copy());
    emit_select(builder, a_neg, when_neg, when_pos, w_ty, span)
}

fn emit_select(builder: &mut CoreFunBuilder, c: CoreOpndX, t: CoreOpndX, e: CoreOpndX, w_ty: TyIx, span: SourceSpan) -> CoreOpndX with Alloc {
    builder.emit_op(tag_structural_op(CoreOp::Select), Vec::from([c, t, e]), Vec::from([w_ty]), span)[0usize].clone()
}

/// `&`, `|` and `^` on two `bool`s, both already evaluated. The only `Wrap` operators that resolve
/// for `bool` are those three, and `Wrap` takes words, so they are a select or a comparison.
fn emit_bool_bitwise(builder: &mut CoreFunBuilder, bin: Bin, a: CoreOpndX, b: CoreOpndX, span: SourceSpan) -> CoreOpndX with Alloc {
    let bool_ty = intern_core_shape(builder, TyShape::Bool);
    let (op, args) = match bin {
        Bin::And => (CoreOp::Select, Vec::from([a, b, Opnd::Lit(Val::Bool(false))])),
        Bin::Or => (CoreOp::Select, Vec::from([a, Opnd::Lit(Val::Bool(true)), b])),
        _ => (CoreOp::Cmp(CmpRel::Ne, Sg::U, W::W8), Vec::from([a, b])),
    };
    ensure_tree_sorted(&mut builder.sites);
    builder.emit_op(tag_structural_op(op), args, Vec::from([bool_ty]), span)[0usize].clone()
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
        HirExprKind::Slice { base, .. } => {
            extract_root_hir_local(hir, *base, fuel - 1u32)
        }
        HirExprKind::Unary { op: HirUnOp::Deref | HirUnOp::Ref | HirUnOp::MutRef, operand, .. } => {
            extract_root_hir_local(hir, *operand, fuel - 1u32)
        }
        _ => Option::None,
    }
}

/// The value of `cur` after a `&mut` borrow of it: unknown, of the same length if `keeps_len`.
/// Marked by a `CoreOp::Select(true, cur, cur)` at a havoc point.
fn emit_mut_havoc(
    builder: &mut CoreFunBuilder,
    cur: CoreOpndX,
    ty: TyIx,
    keeps_len: bool,
    span: SourceSpan,
) -> CoreOpndX with Diag + Alloc {
    let cur_b = builder.current.raw() as usize;
    let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
    let pt = Pt::new(builder.current.raw(), at);
    ensure_tree_sorted(&mut builder.sites);
    let outs = builder.emit_op(
        tag_structural_op(CoreOp::Select),
        Vec::from([Opnd::Lit(Val::Bool(true)), cur.clone(), cur]),
        Vec::from([ty]),
        span,
    );
    builder.mut_havoc_pts.push((pt, keeps_len));
    outs[0usize].clone()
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
        let now = emit_mut_havoc(builder, cur_opnd, cur_ty, keeps_len, span);
        builder.write_log.push(lid);
        builder.env.bind(lid, now, cur_ty, is_lin, is_mp);
    }
}

/// Whether `root` was written after the first `since` entries of the write log.
fn written_since(builder: &CoreFunBuilder, since: usize, root: HirLocalId) -> bool {
    for i in since..builder.write_log.len() {
        if builder.write_log[i] == root {
            return true;
        }
    }
    false
}

/// The local that the place `base` is part of, through `&mut` aliases.
fn root_local(hir: &HirArena, builder: &CoreFunBuilder, base: HirExprId) -> Option<HirLocalId> with Alloc {
    let Option::Some(lid) = extract_root_hir_local(hir, base, 16u32) else { return Option::None; };
    match lookup_mut_alias(builder, lid) {
        Option::Some((r, _)) => Option::Some(r),
        Option::None => Option::Some(lid),
    }
}

/// Whether writing the place `place` back would use another index than the borrow did: an index of
/// it reads a local written after the first `since` entries of the write log. An index that cannot
/// be evaluated twice at all is refused where the place is written.
fn index_inputs_written(hir: &HirArena, builder: &CoreFunBuilder, place: HirExprId, since: usize) -> bool with Alloc {
    let mut cur = place;
    for _step in 0usize..64usize {
        if (cur.index() as usize) >= hir.exprs.len() {
            return false;
        }
        match &hir.expr(cur).kind {
            HirExprKind::Index { base, index } => {
                if reads_written_local(hir, builder, *index, since, 32u32) {
                    return true;
                }
                cur = *base;
            }
            HirExprKind::Field { base, .. } => cur = *base,
            HirExprKind::Unary { operand, .. } => cur = *operand,
            _ => return false,
        }
    }
    true
}

/// Whether the repeatable expression `e` (see [`expr_is_repeatable`]) reads a local written after
/// the first `since` entries of the write log.
fn reads_written_local(hir: &HirArena, builder: &CoreFunBuilder, e: HirExprId, since: usize, depth: u32) -> bool
    with Alloc
    decreases depth
{
    if depth == 0u32 || (e.index() as usize) >= hir.exprs.len() {
        return true;
    }
    let d = depth - 1u32;
    match &hir.expr(e).kind {
        HirExprKind::Local(lid) => {
            let root = match lookup_mut_alias(builder, *lid) {
                Option::Some((r, _)) => r,
                Option::None => *lid,
            };
            written_since(builder, since, *lid) || written_since(builder, since, root)
        }
        HirExprKind::Field { base, .. } => reads_written_local(hir, builder, *base, since, d),
        HirExprKind::Index { base, index } => {
            reads_written_local(hir, builder, *base, since, d) || reads_written_local(hir, builder, *index, since, d)
        }
        HirExprKind::Unary { operand, .. } => reads_written_local(hir, builder, *operand, since, d),
        HirExprKind::Binary { lhs, rhs, .. } => {
            reads_written_local(hir, builder, *lhs, since, d) || reads_written_local(hir, builder, *rhs, since, d)
        }
        HirExprKind::Cast { expr, .. } => reads_written_local(hir, builder, *expr, since, d),
        HirExprKind::Narrow { expr, .. } => reads_written_local(hir, builder, *expr, since, d),
        HirExprKind::CallValue { args, .. } => {
            args.len() == 1usize && reads_written_local(hir, builder, args[0usize].0, since, d)
        }
        _ => false,
    }
}

/// Whether evaluating `e` a second time gives the same value and has no effect.
pub fn expr_is_repeatable(hir: &HirArena, e: HirExprId, depth: u32) -> bool
    with trap
    decreases depth
{
    if depth == 0u32 || (e.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let d = depth - 1u32;
    match &hir.exprs[e.index() as usize].kind {
        HirExprKind::LitInt { .. } => true,
        HirExprKind::LitChar(_) => true,
        HirExprKind::Local(_) => true,
        HirExprKind::ItemRef { .. } => true,
        HirExprKind::Field { base, .. } => expr_is_repeatable(hir, *base, d),
        HirExprKind::Index { base, index } => expr_is_repeatable(hir, *base, d) && expr_is_repeatable(hir, *index, d),
        HirExprKind::Unary { op, operand, .. } => *op != HirUnOp::MutRef && expr_is_repeatable(hir, *operand, d),
        HirExprKind::Binary { lhs, rhs, .. } => expr_is_repeatable(hir, *lhs, d) && expr_is_repeatable(hir, *rhs, d),
        HirExprKind::Cast { expr, .. } => expr_is_repeatable(hir, *expr, d),
        HirExprKind::Narrow { expr, .. } => expr_is_repeatable(hir, *expr, d),
        HirExprKind::CallValue { callee_expr, args } => {
            args.len() == 1usize && is_len_callee(hir, *callee_expr) && expr_is_repeatable(hir, args[0usize].0, d)
        }
        _ => false,
    }
}

/// Whether `e` is the callee of `x.len()`.
fn is_len_callee(hir: &HirArena, e: HirExprId) -> bool with trap {
    if (e.index() as usize) >= hir.exprs.len() {
        return false;
    }
    if let HirExprKind::Field { field_name, .. } = &hir.exprs[e.index() as usize].kind {
        if let Option::Some(name) = field_name {
            let parts = name.components();
            if parts.len() == 1usize {
                if let NameComponent::Str(text) = &parts[0usize] {
                    return text.as_str() == "len";
                }
            }
        }
    }
    false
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

/// The struct with an `invariant` named by the (reference-stripped) type `ty`, if it declares one.
fn invariant_struct_of_ty(hir: &HirArena, ty: HirTyId) -> Option<HirItemId> with Alloc {
    let t = peel_ref_ty(hir, ty);
    if (t.index() as usize) >= hir.types.len() {
        return Option::None;
    }
    let HirType::Adt { item, .. } = hir.ty(t) else {
        return Option::None;
    };
    if (item.index() as usize) >= hir.items.len() {
        return Option::None;
    }
    match &hir.item(*item).kind {
        HirItemKind::Struct { invariants, .. } => if invariants.len() > 0usize { Option::Some(*item) } else { Option::None },
        _ => Option::None,
    }
}

/// True when writing the field path `path` below a value of type `ty` passes through a struct
/// that declares an `invariant`, or through a type whose fields are not known here.
fn path_crosses_invariant_struct(hir: &HirArena, ty: HirTyId, path: &[usize]) -> bool with Alloc {
    let mut t = ty;
    for pi in 0usize..path.len() {
        if invariant_struct_of_ty(hir, t).is_some() {
            return true;
        }
        let pt = peel_ref_ty(hir, t);
        if (pt.index() as usize) >= hir.types.len() {
            return true;
        }
        let HirType::Adt { item, .. } = hir.ty(pt) else {
            return false;
        };
        if (item.index() as usize) >= hir.items.len() {
            return true;
        }
        let HirItemKind::Struct { fields, .. } = &hir.item(*item).kind else {
            return true;
        };
        let fidx = path[pi];
        if fidx >= fields.len() {
            return true;
        }
        t = hir.field(fields[fidx]).ty;
    }
    false
}

/// Records the `invariant` obligations of struct `item` for `value`, the result of the
/// instruction just emitted: construction and every tracked field write re-establish it.
fn record_struct_invariants(hir: &HirArena, builder: &mut CoreFunBuilder, item: HirItemId, value: &CoreOpndX) with Diag + Alloc {
    if (item.index() as usize) >= hir.items.len() {
        return;
    }
    if let HirItemKind::Struct { invariants, .. } = &hir.item(item).kind {
        let cur_b = builder.current.raw() as usize;
        let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
        let pt = Pt::new(builder.current.raw(), at);
        for i in 0usize..invariants.len() {
            let cid = invariants[i];
            if (cid.index() as usize) >= hir.clauses.len() {
                continue;
            }
            let ex = hir.clause(cid).expr;
            builder.spec_sink.self_subst = Option::Some(CoreExpr::Val(core_opnd_from_exec(value)));
            let env = BlockEnv::empty();
            let ce = lower_spec_expr_with_sink(hir, ex, &env, &mut builder.spec_sink);
            builder.spec_sink.self_subst = Option::None;
            owe_here(builder);
            builder.make_invariants.push((pt, ce));
        }
    }
}

fn write_local_field_path(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    root_lid: HirLocalId,
    path: &[usize],
    val: CoreOpndX,
    span: SourceSpan,
) with Diag + Alloc {
    if (root_lid.index() as usize) < hir.locals.len()
        && path_crosses_invariant_struct(hir, hir.local(root_lid).ty, path)
    {
        builder.unverified.push(String::from_str("a write through a `&mut` alias into a struct with an `invariant` is not checked"));
    }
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
        builder.write_log.push(root_lid);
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
    builder.write_log.push(root_lid);
    builder.env.bind(root_lid, new_v, lty, is_lin, is_mp);
}

/// Name of the uninterpreted projection used for a field whose position is unknown.
fn unknown_field_name(field_name: &Option<Name>) -> String with Alloc {
    let mut mname = String::from_str("CoreField::");
    if let Option::Some(fn_nm) = field_name {
        format_name_core(fn_nm, &mut mname);
    }
    mname
}

/// Writes `final_val` to the place `lhs_id`. `again` says the place may have been evaluated
/// already (a `&mut` copy-back, a compound assignment or an inner write of the same assignment),
/// so evaluating it once more must have no effect.
fn assign_lvalue_place(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    lhs_id: HirExprId,
    final_val: CoreOpndX,
    loops: &mut Vec<ActiveLoopTarget>,
    again: bool,
    fuel: u32,
    span: SourceSpan,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (lhs_id.index() as usize) >= hir.exprs.len() {
        report_unsupported("assignment to a place nested too deeply to model", span);
        return;
    }
    let lhs_expr = hir.expr(lhs_id);
    match &lhs_expr.kind {
        HirExprKind::Local(lid) => {
            let target = match lookup_mut_alias(builder, *lid) {
                Option::Some((root, _)) => root,
                Option::None => *lid,
            };
            if is_shared_view(builder, target) {
                report_unsupported("writing through a `&` reference made from a `&mut` one", span);
                return;
            }
            if is_mut_ref_bind(builder, target) {
                report_unsupported("writing through a `&mut` binding into another value", span);
                return;
            }
            if let Option::Some((root_lid, fpath)) = lookup_mut_alias(builder, *lid) {
                write_local_field_path(hir, builder, root_lid, fpath.as_slice(), final_val, span);
            } else {
                builder.write_log.push(*lid);
                bind_assigned_local(hir, builder, *lid, lhs_expr.ty, lhs_expr.mode, final_val);
            }
        }
        HirExprKind::Unary { op: HirUnOp::Deref | HirUnOp::MutRef, operand, surf_tag: _ } => {
            assign_lvalue_place(hir, builder, *operand, final_val, loops, again, fuel - 1u32, span);
        }
        HirExprKind::Field { base, field_index, field_name, .. } => {
            if *field_index == FIELD_UNRESOLVED {
                let mut msg = String::from_str("cannot write a field whose position is unknown: ");
                let fname = unknown_field_name(field_name);
                msg.push_str(fname.as_str());
                Diag::report(Diagnostic {
                    code: String::from_str("unsupported-construct"),
                    severity: DiagSeverity::Error,
                    message: msg,
                    span: Option::Some(span.copy()),
                    obligation: Option::None,
                    help: Option::None,
                });
                return;
            }
            if (base.index() as usize) < hir.exprs.len() {
                // Writing the base back elaborates it again, which runs a call in it twice.
                if extract_root_hir_local(hir, *base, 64u32).is_none() {
                    report_unsupported("writing into a temporary value is not modelled", span);
                    return;
                }
                let base_e = hir.expr(*base);
                if erased_ghost_field(hir, base_e.ty, *field_index) {
                    report_unsupported("writing a ghost field outside a ghost statement is not modelled", span);
                    return;
                }
                let val_ty = intern_core_shape(builder, TyShape::Word(W::W64));
                let held_val = hold_opnd(builder, &final_val, val_ty);
                let base_v = elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32);
                let final_val = release_opnd(builder, held_val, final_val);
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
                if let Option::Some(st) = invariant_struct_of_ty(hir, base_e.ty) {
                    record_struct_invariants(hir, builder, st, &outs[0usize]);
                }
                assign_lvalue_place(hir, builder, *base, outs[0usize].clone(), loops, true, fuel - 1u32, span);
            }
        }
        HirExprKind::Index { base, index } => {
            if (base.index() as usize) < hir.exprs.len() && (index.index() as usize) < hir.exprs.len() {
                if let HirExprKind::Slice { base: dummy, .. } = &hir.expr(*index).kind {
                    if (dummy.index() as usize) < hir.exprs.len() {
                        if let HirExprKind::LitBool(_) = &hir.expr(*dummy).kind {
                            // A `&mut base[lo..hi]` was written through: forget the elements (and,
                            // if `base` is itself the sequence, keep its length).
                            let t = peel_ref_ty(hir, hir.expr(*base).ty);
                            let is_seq = (t.index() as usize) < hir.types.len() && (match hir.ty(t) {
                                HirType::Array { .. } | HirType::Slice(_) => true,
                                _ => false,
                            });
                            let is_local = match &hir.expr(*base).kind {
                                HirExprKind::Local(_) => true,
                                _ => false,
                            };
                            havoc_place(hir, builder, *base, is_seq && is_local, span);
                            return;
                        }
                    }
                }
                if extract_root_hir_local(hir, *base, 64u32).is_none() {
                    report_unsupported("writing into a temporary value is not modelled", span);
                    return;
                }
                if again && !expr_is_repeatable(hir, *index, 32u32) {
                    report_unsupported("an index with side effects in a place that is written back", span);
                    return;
                }
                let base_e = hir.expr(*base);
                let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
                let held_val = hold_opnd(builder, &final_val, word_ty);
                let base_v = elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32);
                let base_ty = match cur_block_opnd_ty(builder, &base_v) {
                    Option::Some(bt) => bt,
                    Option::None => lower_or_unit_ty(hir, builder, base_e.ty, base_e.mode),
                };
                let held_base = hold_opnd(builder, &base_v, base_ty);
                let mark = builder.write_log.len();
                let idx_v = elab_hir_expr_bounded(hir, builder, *index, loops, fuel - 1u32);
                if let Option::Some(root) = root_local(hir, builder, *base) {
                    if written_since(builder, mark, root) {
                        report_unsupported("an index that writes the place it indexes", span.copy());
                    }
                }
                let base_v = release_opnd(builder, held_base, base_v);
                let final_val = release_opnd(builder, held_val, final_val);
                ensure_tree_sorted(&mut builder.sites);
                let outs = builder.emit_op(
                    tag_structural_op(CoreOp::Update),
                    Vec::from([base_v, idx_v, final_val]),
                    Vec::from([base_ty]),
                    span.copy(),
                );
                assign_lvalue_place(hir, builder, *base, outs[0usize].clone(), loops, true, fuel - 1u32, span);
            }
        }
        _ => {
            if !expr_is_temporary(hir, lhs_id) {
                report_unsupported("writing to this place is not modelled", span);
            }
        }
    }
}

/// Whether field `idx` of `ty` is erased ghost state, which no executable write can reach.
fn erased_ghost_field(hir: &HirArena, ty: HirTyId, idx: usize) -> bool {
    match struct_field(hir, ty, idx) {
        Option::Some((is_ghost, fty)) => is_ghost && (fty.index() as usize) < hir.types.len() && !hir.is_ty_linear(fty),
        Option::None => false,
    }
}

// --- Lowering helpers: diagnostics, emission, held temporaries and block plumbing. ---

/// Reports a construct that Core₀ cannot model faithfully.  The error keeps the program from
/// being accepted: no `verdict=pass` and no object code on the proving path.
fn report_unsupported(what: &str, span: SourceSpan) with Diag + Alloc {
    Diag::report(Diagnostic {
        code: String::from_str("unsupported-construct"),
        severity: DiagSeverity::Error,
        message: String::from_str(what),
        span: Option::Some(span.copy()),
        obligation: Option::None,
        help: Option::None,
    });
}

fn intern_core_shape(builder: &mut CoreFunBuilder, shape: TyShape) -> TyIx with Alloc {
    if !ty_table_topological_exec_table(&builder.ty_builder.types) {
        return TyIx::new(0u32);
    }
    builder.ty_builder.intern_shape(shape, false, Option::None)
}

/// Emits a single-result operation.
fn emit1(
    builder: &mut CoreFunBuilder,
    tagged: Tagged,
    args: Vec<CoreOpndX>,
    res_ty: TyIx,
    span: SourceSpan,
) -> CoreOpndX with Alloc {
    ensure_tree_sorted(&mut builder.sites);
    let outs = builder.emit_op(tagged, args, Vec::from([res_ty]), span);
    outs[0usize].clone()
}

/// Emits a `Make` and records which constructor it builds.
fn emit_make(
    builder: &mut CoreFunBuilder,
    ty: TyIx,
    discr: u64,
    args: Vec<CoreOpndX>,
    item_opt: Option<HirItemId>,
    res_hir_ty: HirTyId,
    span: SourceSpan,
) -> CoreOpndX with Alloc {
    let cur_b = builder.current.raw() as usize;
    if cur_b < builder.drafts.len() && !builder.drafts[cur_b].is_sealed() {
        let pt = Pt::new(builder.current.raw(), u32::truncate(builder.drafts[cur_b].body.len()));
        builder.make_metas.push(CoreMakeMeta {
            fid: builder.fun_id,
            pt,
            item_opt,
            discr,
            res_hir_ty,
        });
    }
    emit1(builder, tag_structural_op(CoreOp::Make(ty, discr)), args, ty, span)
}

/// Allocates a synthetic local id that names no source binding.
fn fresh_tmp(builder: &mut CoreFunBuilder) -> HirLocalId {
    let id = HirLocalId(0x7d00_0000u32.wrapping_add(builder.next_tmp));
    builder.next_tmp = builder.next_tmp.wrapping_add(1u32);
    id
}

/// Holds `v` in a synthetic local so that a block split while evaluating a later sibling
/// (`if`, `match`, a loop) passes it on as a block parameter.  Literals need no holding.
fn hold_opnd(builder: &mut CoreFunBuilder, v: &CoreOpndX, ty_hint: TyIx) -> Option<HirLocalId> with Alloc {
    match v {
        Opnd::Lit(_) => Option::None,
        _ => {
            let ty = match cur_block_opnd_ty(builder, v) {
                Option::Some(t) => t,
                Option::None => ty_hint,
            };
            let t = fresh_tmp(builder);
            builder.env.bind(t, v.clone(), ty, false, false);
            Option::Some(t)
        }
    }
}

/// The current operand of a held value; drops the synthetic local.
fn release_opnd(builder: &mut CoreFunBuilder, held: Option<HirLocalId>, orig: CoreOpndX) -> CoreOpndX with Alloc {
    match held {
        Option::Some(t) => {
            let v = match builder.env.lookup(t) {
                Option::Some(slot) => slot.opnd.clone(),
                Option::None => orig,
            };
            builder.env.unbind(t);
            v
        }
        Option::None => orig,
    }
}

/// The current operand of `lid`, or `Unit`.
fn local_value(builder: &CoreFunBuilder, lid: HirLocalId) -> CoreOpndX with Alloc {
    match builder.env.lookup(lid) {
        Option::Some(slot) => slot.opnd.clone(),
        Option::None => Opnd::Lit(Val::Unit),
    }
}

/// Makes `blk` current.  Its parameters are `n_extra` leading values followed by the live
/// locals of `base`.
fn enter_block(builder: &mut CoreFunBuilder, blk: BlockId, base: &BlockEnv, n_extra: u32) with Alloc {
    if (blk.raw() as usize) < builder.drafts.len() {
        builder.switch_to(blk);
    }
    builder.env = base.clone_env();
    builder.env.rebind_live_to_params(n_extra);
}

/// Jumps to `target` with `extra` leading arguments followed by the current operands of the
/// locals named in `ids`.
fn jump_live(
    builder: &mut CoreFunBuilder,
    target: BlockId,
    extra: Vec<CoreOpndX>,
    ids: &[HirLocalId],
) with Alloc {
    let live = builder.env.live_edge_args_for(ids);
    let mut args: Vec<CoreOpndX> = extra;
    for i in 0usize..live.len() {
        args.push(live[i].clone());
    }
    if (target.raw() as usize) < builder.drafts.len() {
        builder.seal_jump(target, args);
    }
}

/// Ends the current block: `cond == ok_when` continues in a fresh block (which becomes
/// current), otherwise control goes to `fail` with the locals named in `fail_ids`.
fn branch_or_fail(
    builder: &mut CoreFunBuilder,
    cond: CoreOpndX,
    ok_when: bool,
    fail: BlockId,
    fail_ids: &[HirLocalId],
) with Alloc {
    if builder.is_cur_sealed() {
        return;
    }
    let entry = builder.env.clone_env();
    let next = builder.fresh_block(entry.live_param_types(), Option::None);
    let ok_edge = Edge::new(next.raw(), entry.live_edge_args());
    let fail_edge = Edge::new(fail.raw(), entry.live_edge_args_for(fail_ids));
    if ok_when {
        builder.seal_branch(cond, ok_edge, fail_edge);
    } else {
        builder.seal_branch(cond, fail_edge, ok_edge);
    }
    enter_block(builder, next, &entry, 0u32);
}

/// Ends the current block with a switch on `tag`: `variant` continues in a fresh block (which
/// becomes current), every other value goes to `fail`.  An enum with a single variant has no
/// other value.
fn switch_variant_or_fail(
    builder: &mut CoreFunBuilder,
    tag: CoreOpndX,
    variant: u64,
    n_variants: usize,
    fail: BlockId,
    fail_ids: &[HirLocalId],
) with Alloc {
    if builder.is_cur_sealed() {
        return;
    }
    let entry = builder.env.clone_env();
    let next = builder.fresh_block(entry.live_param_types(), Option::None);
    if n_variants <= 1usize {
        builder.seal_jump(next, entry.live_edge_args());
    } else {
        let mut cases: Tree<u64, Edge<CoreDX>> = Tree::new();
        let _ = cases.insert(variant, Edge::new(next.raw(), entry.live_edge_args()));
        builder.seal_switch(tag, cases, Edge::new(fail.raw(), entry.live_edge_args_for(fail_ids)));
    }
    enter_block(builder, next, &entry, 0u32);
}

// --- Equality on aggregates. ---

/// Strips `&`/`&mut` from a HIR type.
fn peel_ref_ty(hir: &HirArena, ty: HirTyId) -> HirTyId {
    let mut t = ty;
    for _k in 0usize..8usize {
        if (t.index() as usize) >= hir.types.len() {
            break;
        }
        match hir.ty(t) {
            HirType::Ref { inner, .. } => { t = *inner; }
            HirType::MutRef(inner) => { t = *inner; }
            _ => { break; }
        }
    }
    t
}

/// Follows generic parameters through `subst`.
fn resolve_generic_ty(hir: &HirArena, subst: &Vec<(HirGenericId, HirTyId)>, ty: HirTyId) -> HirTyId {
    let mut t = ty;
    for _k in 0usize..8usize {
        if (t.index() as usize) >= hir.types.len() {
            break;
        }
        let mut next: Option<HirTyId> = Option::None;
        if let HirType::GenericParam(g) = hir.ty(t) {
            for i in 0usize..subst.len() {
                if subst[i].0.index() == g.index() && subst[i].1.index() != t.index() {
                    next = Option::Some(subst[i].1);
                }
            }
        }
        match next {
            Option::Some(n) => { t = n; }
            Option::None => { break; }
        }
    }
    t
}

/// Adds the generic arguments of `item<args>` to `subst`.
fn push_generic_args(
    hir: &HirArena,
    subst: &mut Vec<(HirGenericId, HirTyId)>,
    item: HirItemId,
    args: &Vec<HirTyId>,
) with Alloc {
    if (item.index() as usize) >= hir.items.len() {
        return;
    }
    let mut resolved: Vec<HirTyId> = Vec::new();
    for i in 0usize..args.len() {
        resolved.push(resolve_generic_ty(hir, subst, args[i]));
    }
    let it = hir.item(item);
    for i in 0usize..it.generics.len() {
        if i < resolved.len() {
            subst.push((it.generics[i], resolved[i]));
        }
    }
}

/// Whether some `impl` gives `item` its own `eq`, which `==` calls instead of comparing parts.
fn item_has_hand_written_eq(hir: &HirArena, item: HirItemId) -> bool {
    for i in 0usize..hir.hand_eq_items.len() {
        if hir.hand_eq_items[i].index() == item.index() {
            return true;
        }
    }
    false
}

/// The `lang` enums whose own `eq` compares variant and payload.
fn eq_is_structural_in_lang(hir: &HirArena, item: HirItemId) -> bool with Alloc {
    if (item.index() as usize) >= hir.items.len() {
        return false;
    }
    let p = format_item_path_core(hir, item);
    let s = p.as_str();
    s == "lang::option::Option" || s == "lang::result::Result" || s == "lang::ordering::Ordering"
}

/// Why exec `==`/`!=` on a value of type `ty` is refused, if it is. An aggregate is compared by
/// its first word, which the A64 back end checks is the whole value. An `eq` written by hand, at
/// any depth, is what the C back end calls instead, and a type parameter hides which applies.
fn unmodelled_eq(
    hir: &HirArena,
    ty: HirTyId,
    subst: &mut Vec<(HirGenericId, HirTyId)>,
    fuel: u32,
) -> Option<String> with Alloc
    decreases fuel
{
    let t = peel_ref_ty(hir, resolve_generic_ty(hir, subst, peel_ref_ty(hir, ty)));
    // Only a recursive type runs out of fuel. It is not one word, so the A64 back end compares
    // such a value by its variant alone or refuses it.
    if fuel == 0u32 || (t.index() as usize) >= hir.types.len() {
        return Option::None;
    }
    let mut parts: Vec<HirTyId> = Vec::new();
    let n_subst = subst.len();
    match hir.ty(t) {
        HirType::GenericParam(_) | HirType::AssocType { .. } => {
            return Option::Some(String::from_str("`==` on a value of a type parameter is not modelled"));
        }
        HirType::Tuple(tys) => {
            for i in 0usize..tys.len() {
                parts.push(tys[i]);
            }
        }
        HirType::Adt { item, args } => {
            if (item.index() as usize) >= hir.items.len() {
                return Option::None;
            }
            if !eq_is_structural_in_lang(hir, *item) && item_has_hand_written_eq(hir, *item) {
                return Option::Some(String::from_str("`==` on a type with a hand-written `eq`; call `eq` instead"));
            }
            push_generic_args(hir, subst, *item, args);
            match &hir.item(*item).kind {
                HirItemKind::Struct { fields, .. } => {
                    for i in 0usize..fields.len() {
                        let fid = fields[i];
                        if (fid.index() as usize) < hir.fields.len() && hir.field(fid).mode != HirMode::Ghost {
                            parts.push(hir.field(fid).ty);
                        }
                    }
                }
                HirItemKind::Enum { variants, .. } => {
                    for v in 0usize..variants.len() {
                        let vid = variants[v];
                        if (vid.index() as usize) < hir.variants.len() {
                            let var = hir.variant(vid);
                            for f in 0usize..var.fields.len() {
                                let fid = var.fields[f];
                                if (fid.index() as usize) < hir.fields.len() {
                                    parts.push(hir.field(fid).ty);
                                }
                            }
                        }
                    }
                }
                HirItemKind::TypeAlias { rhs, .. } => {
                    if let Option::Some(r) = rhs {
                        parts.push(*r);
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
    let mut why: Option<String> = Option::None;
    for i in 0usize..parts.len() {
        if why.is_none() {
            why = unmodelled_eq(hir, parts[i], subst, fuel - 1u32);
        }
    }
    while subst.len() > n_subst decreases subst.len() {
        let _ = subst.pop();
    }
    why
}

/// The type of slot `i` of the aggregate held in `v`.
fn agg_slot_ty(builder: &mut CoreFunBuilder, v: &CoreOpndX, i: usize) -> Option<TyIx> with Alloc {
    match cur_block_opnd_ty(builder, v) {
        Option::Some(t) => match builder.ty_builder.types.get(t.index() as usize) {
            Option::Some(TyShape::Agg(fields)) => {
                if i < fields.len() {
                    Option::Some(fields.slots[i])
                } else {
                    Option::None
                }
            }
            _ => Option::None,
        },
        Option::None => Option::None,
    }
}

fn held_value(builder: &CoreFunBuilder, held: Option<HirLocalId>, orig: &CoreOpndX) -> CoreOpndX with Alloc {
    match held {
        Option::Some(t) => match builder.env.lookup(t) {
            Option::Some(slot) => slot.opnd.clone(),
            Option::None => orig.clone(),
        },
        Option::None => orig.clone(),
    }
}

fn drop_held(builder: &mut CoreFunBuilder, held: Option<HirLocalId>) with Alloc {
    if let Option::Some(t) = held {
        builder.env.unbind(t);
    }
}

// --- Value semantics for arrays. ---
//
// Core₀ arrays are values, but the backend represents one as a pointer to its elements, so a
// second owner of the same elements would see writes made through the first.  Every new owner
// of an existing array therefore gets its own copy.

/// Whether an owned value of `ty` holds arrays: `0` none, `1` arrays that can be copied
/// element by element, `2` arrays that cannot (unknown or large length, or inside an enum).
fn array_ownership(hir: &HirArena, ty: HirTyId, subst: &mut Vec<(HirGenericId, HirTyId)>, fuel: u32) -> u8 with Alloc
    decreases fuel
{
    let t = resolve_generic_ty(hir, subst, ty);
    if fuel == 0u32 || (t.index() as usize) >= hir.types.len() {
        return 0u8;
    }
    match hir.ty(t) {
        HirType::Array { elem, len } => {
            let n = *len;
            if n == ARRAY_LEN_UNKNOWN || n > 256u64 || array_ownership(hir, *elem, subst, fuel - 1u32) == 2u8 {
                2u8
            } else {
                1u8
            }
        }
        HirType::Tuple(tys) => {
            let mut worst: u8 = 0u8;
            for i in 0usize..tys.len() {
                let o = array_ownership(hir, tys[i], subst, fuel - 1u32);
                if o > worst { worst = o; }
            }
            worst
        }
        HirType::Adt { item, args } => {
            if (item.index() as usize) >= hir.items.len() {
                return 0u8;
            }
            let n_subst = subst.len();
            push_generic_args(hir, subst, *item, args);
            let mut worst: u8 = 0u8;
            match &hir.item(*item).kind {
                HirItemKind::Struct { fields, .. } => {
                    for i in 0usize..fields.len() {
                        let fid = fields[i];
                        if (fid.index() as usize) < hir.fields.len() && hir.field(fid).mode != HirMode::Ghost {
                            let o = array_ownership(hir, hir.field(fid).ty, subst, fuel - 1u32);
                            if o > worst { worst = o; }
                        }
                    }
                }
                HirItemKind::Enum { variants, .. } => {
                    for v in 0usize..variants.len() {
                        let vid = variants[v];
                        if (vid.index() as usize) < hir.variants.len() {
                            let var = hir.variant(vid);
                            for f in 0usize..var.fields.len() {
                                let fid = var.fields[f];
                                if (fid.index() as usize) < hir.fields.len()
                                    && array_ownership(hir, hir.field(fid).ty, subst, fuel - 1u32) != 0u8
                                {
                                    worst = 2u8;
                                }
                            }
                        }
                    }
                }
                HirItemKind::TypeAlias { rhs, .. } => {
                    if let Option::Some(r) = rhs {
                        worst = array_ownership(hir, *r, subst, fuel - 1u32);
                    }
                }
                _ => {}
            }
            while subst.len() > n_subst decreases subst.len() {
                let _ = subst.pop();
            }
            worst
        }
        _ => 0u8,
    }
}

/// A copy of `v : ty` that shares no array elements with it.
fn emit_value_copy(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    ty: HirTyId,
    subst: &mut Vec<(HirGenericId, HirTyId)>,
    v: CoreOpndX,
    span: SourceSpan,
    budget: &mut u64,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    let t = resolve_generic_ty(hir, subst, ty);
    if fuel == 0u32 || (t.index() as usize) >= hir.types.len() {
        report_unsupported("copying a value of unknown layout", span);
        return v;
    }
    if array_ownership(hir, t, subst, 16u32) == 0u8 {
        return v;
    }
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    match hir.ty(t) {
        HirType::Array { elem, len } => {
            let n = *len;
            if n > *budget {
                report_unsupported("copying this array value needs more than 256 element copies", span);
                return v;
            }
            *budget = *budget - n;
            let arr_ty = match cur_block_opnd_ty(builder, &v) {
                Option::Some(a) => a,
                Option::None => lower_or_unit_ty(hir, builder, t, HirMode::Exec),
            };
            let elem_ty = match builder.ty_builder.types.get(arr_ty.index() as usize) {
                Option::Some(TyShape::Arr(e, _)) => *e,
                _ => {
                    report_unsupported("copying an array whose layout is not known", span);
                    return v;
                }
            };
            let mut elems: Vec<CoreOpndX> = Vec::new();
            let mut i: u64 = 0u64;
            while i < n decreases n - i {
                let idx: CoreOpndX = Opnd::Lit(Val::Word(W::W64, i));
                let e = emit1(builder, tag_structural_op(CoreOp::Index), Vec::from([v.clone(), idx]), elem_ty, span.copy());
                let e2 = emit_value_copy(hir, builder, *elem, subst, e, span.copy(), budget, fuel - 1u32);
                elems.push(e2);
                i = i + 1u64;
            }
            emit_make(builder, arr_ty, 0u64, elems, Option::None, t, span)
        }
        HirType::Tuple(tys) => {
            let mut cur = v;
            for i in 0usize..tys.len() {
                cur = emit_field_copy(hir, builder, tys[i], subst, cur, i, span.copy(), budget, fuel - 1u32);
            }
            cur
        }
        HirType::Adt { item, args } => {
            if (item.index() as usize) >= hir.items.len() {
                return v;
            }
            let n_subst = subst.len();
            push_generic_args(hir, subst, *item, args);
            let mut cur = v;
            match &hir.item(*item).kind {
                HirItemKind::Struct { fields, .. } => {
                    for i in 0usize..fields.len() {
                        let fid = fields[i];
                        if (fid.index() as usize) < hir.fields.len() && hir.field(fid).mode != HirMode::Ghost {
                            cur = emit_field_copy(hir, builder, hir.field(fid).ty, subst, cur, i, span.copy(), budget, fuel - 1u32);
                        }
                    }
                }
                HirItemKind::TypeAlias { rhs, .. } => {
                    if let Option::Some(r) = rhs {
                        cur = emit_value_copy(hir, builder, *r, subst, cur, span.copy(), budget, fuel - 1u32);
                    }
                }
                _ => {
                    report_unsupported("copying a value that holds arrays", span);
                }
            }
            while subst.len() > n_subst decreases subst.len() {
                let _ = subst.pop();
            }
            cur
        }
        _ => v,
    }
}

/// `v` with field `i` replaced by its own copy.
fn emit_field_copy(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    fty: HirTyId,
    subst: &mut Vec<(HirGenericId, HirTyId)>,
    v: CoreOpndX,
    i: usize,
    span: SourceSpan,
    budget: &mut u64,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || array_ownership(hir, fty, subst, 16u32) == 0u8 {
        return v;
    }
    let agg_ty = cur_block_opnd_ty(builder, &v);
    let slot = match agg_slot_ty(builder, &v, i) {
        Option::Some(s) => s,
        Option::None => {
            report_unsupported("copying a field whose layout is not known", span);
            return v;
        }
    };
    let f = emit1(builder, tag_structural_op(CoreOp::Get(u32::truncate(i))), Vec::from([v.clone()]), slot, span.copy());
    let f2 = emit_value_copy(hir, builder, fty, subst, f, span.copy(), budget, fuel - 1u32);
    let res_ty = match agg_ty {
        Option::Some(a) => a,
        Option::None => slot,
    };
    emit1(builder, tag_structural_op(CoreOp::SetField(u32::truncate(i))), Vec::from([v, f2]), res_ty, span)
}

/// Whether `eid` produces a value no one else holds: a literal, a constructor, a reference, or
/// a choice between such values.  Calls are not fresh: a function may return one of its
/// arguments.
fn expr_is_fresh(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(eid).kind {
        HirExprKind::LitInt { .. }
        | HirExprKind::LitBool(_)
        | HirExprKind::LitChar(_)
        | HirExprKind::LitStr(_)
        | HirExprKind::ArrayLit(_)
        | HirExprKind::Repeat { .. }
        | HirExprKind::TupleLit(_)
        | HirExprKind::StructLit { .. }
        | HirExprKind::Unary { op: HirUnOp::Ref | HirUnOp::MutRef, .. }
        | HirExprKind::Return { .. }
        | HirExprKind::Break { .. }
        | HirExprKind::Continue { .. }
        | HirExprKind::Trap(_)
        | HirExprKind::Unreachable
        | HirExprKind::Todo => true,
        HirExprKind::Block { tail, .. } => match tail {
            Option::Some(t) => expr_is_fresh(hir, *t, fuel - 1u32),
            Option::None => true,
        },
        HirExprKind::If { then_branch, else_branch, .. } => {
            expr_is_fresh(hir, *then_branch, fuel - 1u32)
                && (match else_branch {
                    Option::Some(e) => expr_is_fresh(hir, *e, fuel - 1u32),
                    Option::None => true,
                })
        }
        HirExprKind::Match { arms, .. } => {
            let mut all = true;
            for i in 0usize..arms.len() {
                if !expr_is_fresh(hir, arms[i].body, fuel - 1u32) {
                    all = false;
                }
            }
            all
        }
        HirExprKind::ItemRef { item, ty_args: _ } => {
            let it = *item;
            if (it.index() as usize) < hir.items.len() {
                match &hir.item(it).kind {
                    HirItemKind::Const { body, .. } => match body {
                        Option::Some(b) => {
                            (b.index() as usize) < hir.bodies.len()
                                && expr_is_fresh(hir, hir.body(*b).root, fuel - 1u32)
                        }
                        Option::None => false,
                    },
                    _ => true,
                }
            } else {
                false
            }
        }
        _ => false,
    }
}

/// `v`, the value of `src`, as held by a new owner of type `owner_ty`.
fn copy_for_new_owner(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    v: CoreOpndX,
    src: Option<HirExprId>,
    owner_ty: HirTyId,
    span: SourceSpan,
) -> CoreOpndX with Diag + Alloc {
    if let Option::Some(s) = src {
        if expr_is_fresh(hir, s, 64u32) {
            return v;
        }
    }
    if (owner_ty.index() as usize) >= hir.types.len() {
        return v;
    }
    match hir.ty(owner_ty) {
        HirType::Ref { .. } | HirType::MutRef(_) => { return v; }
        HirType::Error => {
            let is_arr = match cur_block_opnd_ty(builder, &v) {
                Option::Some(t) => match builder.ty_builder.types.get(t.index() as usize) {
                    Option::Some(TyShape::Arr(_, _)) => true,
                    _ => false,
                },
                Option::None => false,
            };
            if is_arr {
                report_unsupported("copying an array whose type is not known", span);
            }
            return v;
        }
        _ => {}
    }
    let mut subst: Vec<(HirGenericId, HirTyId)> = Vec::new();
    match array_ownership(hir, owner_ty, &mut subst, 16u32) {
        0u8 => v,
        1u8 => {
            let mut budget: u64 = 256u64;
            emit_value_copy(hir, builder, owner_ty, &mut subst, v, span, &mut budget, 16u32)
        }
        _ => {
            report_unsupported("copying an array of unknown or large size by value", span);
            v
        }
    }
}

// --- `match`. ---

/// Elaborates `eid`, or `Unit` if it is out of range.
fn elab_or_unit(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    eid: HirExprId,
    loops: &mut Vec<ActiveLoopTarget>,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if (eid.index() as usize) >= hir.exprs.len() {
        Opnd::Lit(Val::Unit)
    } else if fuel == 0u32 {
        report_unsupported("expression nested too deeply to model", hir.expr(eid).span.copy());
        Opnd::Lit(Val::Unit)
    } else {
        elab_hir_expr_bounded(hir, builder, eid, loops, fuel - 1u32)
    }
}

fn enum_variant_count(hir: &HirArena, item: HirItemId) -> usize {
    if (item.index() as usize) >= hir.items.len() {
        return 0usize;
    }
    match &hir.item(item).kind {
        HirItemKind::Enum { variants, .. } => variants.len(),
        _ => 1usize,
    }
}

/// Whether `pid` matches every value of its type without choosing between or-alternatives
/// (`direct`), or at least matches every value (`!direct`).
fn pat_matches_all(hir: &HirArena, pid: HirPatId, direct: bool, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (pid.index() as usize) >= hir.pats.len() {
        return false;
    }
    match &hir.pat(pid).kind {
        HirPatKind::Wild => true,
        HirPatKind::Binding { subpat, .. } => match subpat {
            Option::Some(s) => pat_matches_all(hir, *s, direct, fuel - 1u32),
            Option::None => true,
        },
        HirPatKind::Tuple(ps) => {
            let mut all = true;
            for i in 0usize..ps.len() {
                if !pat_matches_all(hir, ps[i], direct, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Struct { fields, .. } => {
            let mut all = true;
            for i in 0usize..fields.len() {
                if !pat_matches_all(hir, fields[i].1, direct, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Variant { item, fields, .. } => {
            let mut all = enum_variant_count(hir, *item) == 1usize;
            for i in 0usize..fields.len() {
                if !pat_matches_all(hir, fields[i], direct, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Ref(p) => pat_matches_all(hir, *p, direct, fuel - 1u32),
        HirPatKind::Slice { prefix, rest, suffix } => {
            let mut all = slice_pat_fits_array(hir, pid, prefix.len(), rest.is_some()) && suffix.len() == 0usize;
            for i in 0usize..prefix.len() {
                if !pat_matches_all(hir, prefix[i], direct, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Or(ps) => {
            if direct {
                return false;
            }
            let mut any = false;
            for i in 0usize..ps.len() {
                if pat_matches_all(hir, ps[i], direct, fuel - 1u32) { any = true; }
            }
            any
        }
        _ => false,
    }
}

/// Whether `pid`, taking the or-branches in `ctx`, matches every value of its type.
fn pat_needs_no_test(hir: &HirArena, pid: HirPatId, ctx: &BindCtx, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (pid.index() as usize) >= hir.pats.len() {
        return false;
    }
    match &hir.pat(pid).kind {
        HirPatKind::Or(ps) => {
            let k = ctx.chosen(pid);
            k < ps.len() && pat_needs_no_test(hir, ps[k], ctx, fuel - 1u32)
        }
        HirPatKind::Binding { subpat, .. } => match subpat {
            Option::Some(s) => pat_needs_no_test(hir, *s, ctx, fuel - 1u32),
            Option::None => true,
        },
        HirPatKind::Tuple(ps) => {
            let mut all = true;
            for i in 0usize..ps.len() {
                if !pat_needs_no_test(hir, ps[i], ctx, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Struct { fields, .. } => {
            let mut all = true;
            for i in 0usize..fields.len() {
                if !pat_needs_no_test(hir, fields[i].1, ctx, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Variant { item, fields, .. } => {
            let mut all = enum_variant_count(hir, *item) == 1usize;
            for i in 0usize..fields.len() {
                if !pat_needs_no_test(hir, fields[i], ctx, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Ref(p) => pat_needs_no_test(hir, *p, ctx, fuel - 1u32),
        HirPatKind::Slice { prefix, rest, suffix } => {
            let mut all = slice_pat_fits_array(hir, pid, prefix.len(), rest.is_some()) && suffix.len() == 0usize;
            for i in 0usize..prefix.len() {
                if !pat_needs_no_test(hir, prefix[i], ctx, fuel - 1u32) { all = false; }
            }
            all
        }
        HirPatKind::Wild => true,
        _ => false,
    }
}

fn pat_has_binding(hir: &HirArena, pid: HirPatId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (pid.index() as usize) >= hir.pats.len() {
        return true;
    }
    match &hir.pat(pid).kind {
        HirPatKind::Binding { .. } => true,
        HirPatKind::Tuple(ps) | HirPatKind::Or(ps) => {
            let mut any = false;
            for i in 0usize..ps.len() {
                if pat_has_binding(hir, ps[i], fuel - 1u32) { any = true; }
            }
            any
        }
        HirPatKind::Struct { fields, .. } => {
            let mut any = false;
            for i in 0usize..fields.len() {
                if pat_has_binding(hir, fields[i].1, fuel - 1u32) { any = true; }
            }
            any
        }
        HirPatKind::Variant { fields, .. } => {
            let mut any = false;
            for i in 0usize..fields.len() {
                if pat_has_binding(hir, fields[i], fuel - 1u32) { any = true; }
            }
            any
        }
        HirPatKind::Ref(p) => pat_has_binding(hir, *p, fuel - 1u32),
        HirPatKind::Slice { prefix, rest: _, suffix } => {
            let mut any = suffix.len() > 0usize;
            for i in 0usize..prefix.len() {
                if pat_has_binding(hir, prefix[i], fuel - 1u32) { any = true; }
            }
            any
        }
        HirPatKind::Wild
        | HirPatKind::LitInt { .. }
        | HirPatKind::LitBool(_)
        | HirPatKind::LitChar(_)
        | HirPatKind::Range { .. } => false,
        _ => true,
    }
}

/// Every way of choosing one branch of each or-pattern in `pid`; empty when there are more than
/// `16` (or the pattern is too deep to enumerate).
fn pat_choices(hir: &HirArena, pid: HirPatId, fuel: u32) -> Vec<Vec<(u32, usize)>> with Alloc
    decreases fuel
{
    let mut one: Vec<Vec<(u32, usize)>> = Vec::new();
    if fuel == 0u32 || (pid.index() as usize) >= hir.pats.len() {
        return one;
    }
    let mut subs: Vec<HirPatId> = Vec::new();
    match &hir.pat(pid).kind {
        HirPatKind::Or(ps) => {
            for k in 0usize..ps.len() {
                let cs = pat_choices(hir, ps[k], fuel - 1u32);
                if cs.len() == 0usize {
                    return Vec::new();
                }
                for i in 0usize..cs.len() {
                    let mut c: Vec<(u32, usize)> = Vec::new();
                    c.push((pid.index(), k));
                    for j in 0usize..cs[i].len() {
                        c.push(cs[i][j]);
                    }
                    one.push(c);
                }
                if one.len() > 16usize {
                    return Vec::new();
                }
            }
            return one;
        }
        HirPatKind::Tuple(ps) => {
            for i in 0usize..ps.len() { subs.push(ps[i]); }
        }
        HirPatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() { subs.push(fields[i].1); }
        }
        HirPatKind::Variant { fields, .. } => {
            for i in 0usize..fields.len() { subs.push(fields[i]); }
        }
        HirPatKind::Binding { subpat, .. } => {
            if let Option::Some(s) = subpat { subs.push(*s); }
        }
        HirPatKind::Ref(p) => { subs.push(*p); }
        HirPatKind::Slice { prefix, .. } => {
            for i in 0usize..prefix.len() { subs.push(prefix[i]); }
        }
        _ => {}
    }
    one.push(Vec::new());
    for s in 0usize..subs.len() {
        let cs = pat_choices(hir, subs[s], fuel - 1u32);
        let mut next: Vec<Vec<(u32, usize)>> = Vec::new();
        for i in 0usize..one.len() {
            for j in 0usize..cs.len() {
                let mut c: Vec<(u32, usize)> = Vec::new();
                for k in 0usize..one[i].len() { c.push(one[i][k]); }
                for k in 0usize..cs[j].len() { c.push(cs[j][k]); }
                next.push(c);
            }
        }
        if next.len() == 0usize || next.len() > 16usize {
            return Vec::new();
        }
        one = next;
    }
    one
}

/// The pattern under any bindings and references; `None` for a wildcard.
fn pat_head(hir: &HirArena, pid: HirPatId) -> Option<HirPatId> {
    let mut p = pid;
    for _k in 0usize..32usize {
        if (p.index() as usize) >= hir.pats.len() {
            return Option::Some(p);
        }
        match &hir.pat(p).kind {
            HirPatKind::Wild => { return Option::None; }
            HirPatKind::Binding { subpat, .. } => match subpat {
                Option::Some(s) => { p = *s; }
                Option::None => { return Option::None; }
            },
            HirPatKind::Ref(s) => { p = *s; }
            _ => { return Option::Some(p); }
        }
    }
    Option::Some(p)
}

fn push_row_tail(row: &mut Vec<Option<HirPatId>>, from: &Vec<Option<HirPatId>>) with Alloc {
    for k in 1usize..from.len() {
        row.push(from[k]);
    }
}

/// Whether some vector of `width` values is matched by none of `rows` (`None` entries are
/// wildcards).  `true` when in doubt.
fn rows_leave_values(hir: &HirArena, rows: &Vec<Vec<Option<HirPatId>>>, width: usize, fuel: u32) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 || rows.len() > 256usize {
        return true;
    }
    if rows.len() == 0usize {
        return true;
    }
    if width == 0usize {
        return false;
    }
    // Column 0 with bindings and references stripped and or-patterns split into rows.
    let mut norm: Vec<Vec<Option<HirPatId>>> = Vec::new();
    let mut work: Vec<Vec<Option<HirPatId>>> = Vec::new();
    for i in 0usize..rows.len() {
        let mut r: Vec<Option<HirPatId>> = Vec::new();
        for k in 0usize..rows[i].len() { r.push(rows[i][k]); }
        work.push(r);
    }
    let mut steps: u32 = 0u32;
    while work.len() > 0usize && steps < 1024u32 decreases 1024u32 - steps {
        steps = steps + 1u32;
        let Option::Some(mut r) = work.pop() else { break; };
        let head = match r[0usize] {
            Option::Some(p) => pat_head(hir, p),
            Option::None => Option::None,
        };
        let mut split = false;
        if let Option::Some(h) = head {
            if (h.index() as usize) < hir.pats.len() {
                if let HirPatKind::Or(alts) = &hir.pat(h).kind {
                    for a in 0usize..alts.len() {
                        let mut r2: Vec<Option<HirPatId>> = Vec::new();
                        r2.push(Option::Some(alts[a]));
                        push_row_tail(&mut r2, &r);
                        work.push(r2);
                    }
                    split = true;
                }
            }
        }
        if !split {
            r[0usize] = head;
            norm.push(r);
        }
    }
    if work.len() > 0usize {
        return true;
    }
    // The constructors in column 0: 1 = variants of an enum, 2 = booleans, 3 = a product.
    let mut kind: u8 = 0u8;
    let mut arity: usize = 0usize;
    let mut n_ctors: usize = 0usize;
    for i in 0usize..norm.len() {
        let Option::Some(h) = norm[i][0usize] else { continue; };
        if (h.index() as usize) >= hir.pats.len() {
            return true;
        }
        match &hir.pat(h).kind {
            HirPatKind::Variant { item, .. } => {
                kind = 1u8;
                n_ctors = enum_variant_count(hir, *item);
            }
            HirPatKind::LitBool(_) => { kind = 2u8; n_ctors = 2usize; }
            HirPatKind::Tuple(ps) => { kind = 3u8; n_ctors = 1usize; arity = ps.len(); }
            HirPatKind::Struct { item, .. } => {
                if (item.index() as usize) >= hir.items.len() {
                    return true;
                }
                match &hir.item(*item).kind {
                    HirItemKind::Struct { fields, .. } => { arity = fields.len(); }
                    _ => { return true; }
                }
                kind = 3u8;
                n_ctors = 1usize;
            }
            _ => { kind = 4u8; }
        }
    }
    let mut complete = kind == 1u8 || kind == 2u8 || kind == 3u8;
    if kind == 1u8 || kind == 2u8 {
        for c in 0usize..n_ctors {
            let mut present = false;
            for i in 0usize..norm.len() {
                let Option::Some(h) = norm[i][0usize] else { continue; };
                match &hir.pat(h).kind {
                    HirPatKind::Variant { variant, .. } => {
                        if kind == 1u8 && (variant.0 as usize) == c { present = true; }
                    }
                    HirPatKind::LitBool(b) => {
                        if kind == 2u8 && ((*b && c == 1usize) || (!*b && c == 0usize)) { present = true; }
                    }
                    _ => {}
                }
            }
            if !present { complete = false; }
        }
    }
    if !complete {
        let mut defaults: Vec<Vec<Option<HirPatId>>> = Vec::new();
        for i in 0usize..norm.len() {
            if norm[i][0usize].is_none() {
                let mut r: Vec<Option<HirPatId>> = Vec::new();
                push_row_tail(&mut r, &norm[i]);
                defaults.push(r);
            }
        }
        return rows_leave_values(hir, &defaults, width - 1usize, fuel - 1u32);
    }
    for c in 0usize..n_ctors {
        let mut c_arity = arity;
        if kind == 1u8 {
            c_arity = 0usize;
            for i in 0usize..norm.len() {
                let Option::Some(h) = norm[i][0usize] else { continue; };
                if let HirPatKind::Variant { variant, fields, .. } = &hir.pat(h).kind {
                    if (variant.0 as usize) == c { c_arity = fields.len(); }
                }
            }
        }
        if kind == 2u8 {
            c_arity = 0usize;
        }
        let mut spec: Vec<Vec<Option<HirPatId>>> = Vec::new();
        for i in 0usize..norm.len() {
            let mut r: Vec<Option<HirPatId>> = Vec::new();
            for _k in 0usize..c_arity { r.push(Option::None); }
            match norm[i][0usize] {
                Option::None => {}
                Option::Some(h) => match &hir.pat(h).kind {
                    HirPatKind::Variant { variant, fields, .. } => {
                        if kind != 1u8 || (variant.0 as usize) != c { continue; }
                        if fields.len() != c_arity { return true; }
                        for k in 0usize..fields.len() { r[k] = Option::Some(fields[k]); }
                    }
                    HirPatKind::LitBool(b) => {
                        if kind != 2u8 || (*b && c == 0usize) || (!*b && c == 1usize) { continue; }
                    }
                    HirPatKind::Tuple(ps) => {
                        if ps.len() != c_arity { return true; }
                        for k in 0usize..ps.len() { r[k] = Option::Some(ps[k]); }
                    }
                    HirPatKind::Struct { fields, .. } => {
                        for k in 0usize..fields.len() {
                            if fields[k].0 >= c_arity { return true; }
                            r[fields[k].0] = Option::Some(fields[k].1);
                        }
                    }
                    _ => { return true; }
                },
            }
            push_row_tail(&mut r, &norm[i]);
            spec.push(r);
        }
        if rows_leave_values(hir, &spec, width - 1usize + c_arity, fuel - 1u32) {
            return true;
        }
    }
    false
}

/// Whether the unguarded arms among the first `n` match every value.
fn arms_are_exhaustive(hir: &HirArena, arms: &Vec<HirMatchArm>, n: usize) -> bool with Alloc {
    let mut rows: Vec<Vec<Option<HirPatId>>> = Vec::new();
    for i in 0usize..n {
        if i < arms.len() && arms[i].guard.is_none() {
            let mut r: Vec<Option<HirPatId>> = Vec::new();
            r.push(Option::Some(arms[i].pat));
            rows.push(r);
        }
    }
    !rows_leave_values(hir, &rows, 1usize, 64u32)
}

/// Appends the switch keys of a pattern that one switch on the scrutinee's tag decides; `false`
/// for any other pattern.
fn pat_switch_keys(hir: &HirArena, pid: HirPatId, keys: &mut Vec<u64>, fuel: u32) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 || (pid.index() as usize) >= hir.pats.len() {
        return false;
    }
    match &hir.pat(pid).kind {
        HirPatKind::Variant { variant, fields, .. } => {
            for i in 0usize..fields.len() {
                if !pat_matches_all(hir, fields[i], true, 32u32) {
                    return false;
                }
            }
            keys.push(variant.0 as u64);
            true
        }
        HirPatKind::LitInt { value, .. } => {
            if *value < 0i64 {
                return false;
            }
            keys.push((*value).cast_unsigned());
            true
        }
        HirPatKind::LitBool(b) => {
            keys.push(if *b { 1u64 } else { 0u64 });
            true
        }
        HirPatKind::LitChar(c) => {
            keys.push((*c as u32) as u64);
            true
        }
        HirPatKind::Or(ps) => {
            for i in 0usize..ps.len() {
                if pat_has_binding(hir, ps[i], 32u32) || !pat_switch_keys(hir, ps[i], keys, fuel - 1u32) {
                    return false;
                }
            }
            true
        }
        HirPatKind::Ref(p) => pat_switch_keys(hir, *p, keys, fuel - 1u32),
        _ => false,
    }
}

/// Field `i` of the aggregate `v`, typed as the sub-pattern `sub` expects (a value that is not
/// an aggregate is its own only field).
fn project_field(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    v: CoreOpndX,
    i: usize,
    sub: HirPatId,
    span: SourceSpan,
) -> (CoreOpndX, TyIx) with Diag + Alloc {
    let v_ty = match cur_block_opnd_ty(builder, &v) {
        Option::Some(t) => t,
        Option::None => TyIx::new(0u32),
    };
    let slot = agg_slot_ty(builder, &v, i);
    if slot.is_none() {
        // Ignored and ghost fields need no value; anything else would silently bind the whole.
        if (sub.index() as usize) < hir.pats.len() && hir.pat(sub).mode != HirMode::Ghost {
            match &hir.pat(sub).kind {
                HirPatKind::Wild => {}
                _ => report_unsupported("destructuring a value whose layout is not known", span.copy()),
            }
        }
        return (v, v_ty);
    }
    let pat_hty = if (sub.index() as usize) < hir.pats.len() { hir.pat(sub).ty } else { HirTyId(0u32) };
    let known = (pat_hty.index() as usize) < hir.types.len() && hir.ty(pat_hty) != &HirType::Error;
    let ty = if known {
        lower_or_unit_ty(hir, builder, pat_hty, hir.pat(sub).mode)
    } else {
        match slot {
            Option::Some(s) => s,
            Option::None => v_ty,
        }
    };
    let f = emit1(builder, tag_structural_op(CoreOp::Get(u32::truncate(i))), Vec::from([v]), ty, span);
    (f, ty)
}

/// Whether a slice pattern's length test always succeeds: the value is a fixed array of a
/// fitting length.
fn slice_pat_fits_array(hir: &HirArena, pid: HirPatId, fixed: usize, has_rest: bool) -> bool {
    if (pid.index() as usize) >= hir.pats.len() {
        return false;
    }
    let t = peel_ref_ty(hir, hir.pat(pid).ty);
    if (t.index() as usize) >= hir.types.len() {
        return false;
    }
    match hir.ty(t) {
        HirType::Array { elem: _, len } => {
            let n = fixed as u64;
            *len != ARRAY_LEN_UNKNOWN && (if has_rest { *len >= n } else { *len == n })
        }
        _ => false,
    }
}

/// Element `i` of the slice or array `v`, which the length test of a slice pattern proved to
/// exist.
fn project_elem(
    builder: &mut CoreFunBuilder,
    v: CoreOpndX,
    i: usize,
    span: SourceSpan,
) -> (CoreOpndX, TyIx) with Diag + Alloc {
    let mut ety: Option<TyIx> = Option::None;
    if let Option::Some(t) = cur_block_opnd_ty(builder, &v) {
        match builder.ty_builder.types.get(t.index() as usize) {
            Option::Some(TyShape::Slice(el)) => { ety = Option::Some(*el); }
            Option::Some(TyShape::Arr(el, _)) => { ety = Option::Some(*el); }
            _ => {}
        }
    }
    let Option::Some(ty) = ety else {
        report_unsupported("a slice pattern on a value whose layout is not known", span);
        return (v, TyIx::new(0u32));
    };
    let idx = word_lit(W::W64, i as u64);
    let e = emit1(builder, tag_structural_op(CoreOp::Index), Vec::from([v, idx]), ty, span);
    (e, ty)
}

/// The width in which to compare `v` (a `char` is 32 bits).
fn scalar_width(hir: &HirArena, builder: &mut CoreFunBuilder, v: &CoreOpndX, pid: HirPatId) -> W with Alloc {
    if let Option::Some(w) = opnd_word_width(builder, v) {
        return w;
    }
    if (pid.index() as usize) < hir.pats.len() {
        let t = peel_ref_ty(hir, hir.pat(pid).ty);
        if (t.index() as usize) < hir.types.len() {
            if let Option::Some(op_ty) = hir_type_to_operand_ty(hir.ty(t)) {
                return match op_ty {
                    OperandTy::U8 | OperandTy::I8 => W::W8,
                    OperandTy::U16 | OperandTy::I16 => W::W16,
                    OperandTy::U32 | OperandTy::I32 | OperandTy::Char => W::W32,
                    _ => W::W64,
                };
            }
        }
    }
    W::W64
}

fn word_lit(w: W, bits: u64) -> CoreOpndX with Alloc {
    let mask: u64 = match w {
        W::W8 => 0xffu64,
        W::W16 => 0xffffu64,
        W::W32 => 0xffff_ffffu64,
        W::W64 => 0xffff_ffff_ffff_ffffu64,
    };
    Opnd::Lit(Val::Word(w, bits & mask))
}

fn cmp_tagged(rel: CmpRel, sg: Sg, w: W) -> Tagged {
    Tagged::new(CoreOp::Cmp(rel, sg, w), SurfTag::OpCmp(rel, sg))
}

/// Tests that `val` matches `pid` (taking the or-branches in `ctx`); a mismatch goes to `fail`
/// with the locals `fail_ids`.  `false` for a pattern that cannot be tested.
fn emit_pat_tests(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    pid: HirPatId,
    ctx: &BindCtx,
    val: CoreOpndX,
    fail: BlockId,
    fail_ids: &[HirLocalId],
    span: SourceSpan,
    fuel: u32,
) -> bool with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (pid.index() as usize) >= hir.pats.len() {
        report_unsupported("pattern nested too deeply", span);
        return false;
    }
    if pat_needs_no_test(hir, pid, ctx, 32u32) || builder.is_cur_sealed() {
        return true;
    }
    let bool_ty = intern_core_shape(builder, TyShape::Bool);
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    match &hir.pat(pid).kind {
        HirPatKind::Binding { subpat, .. } => match subpat {
            Option::Some(s) => emit_pat_tests(hir, builder, *s, ctx, val, fail, fail_ids, span, fuel - 1u32),
            Option::None => true,
        },
        HirPatKind::Ref(p) => emit_pat_tests(hir, builder, *p, ctx, val, fail, fail_ids, span, fuel - 1u32),
        HirPatKind::Or(ps) => {
            let k = ctx.chosen(pid);
            if k < ps.len() {
                emit_pat_tests(hir, builder, ps[k], ctx, val, fail, fail_ids, span, fuel - 1u32)
            } else {
                true
            }
        }
        HirPatKind::LitInt { value, .. } => {
            let w = scalar_width(hir, builder, &val, pid);
            let lit = word_lit(w, (*value).cast_unsigned());
            let c = emit1(builder, cmp_tagged(CmpRel::Eq, Sg::U, w), Vec::from([val, lit]), bool_ty, span);
            branch_or_fail(builder, c, true, fail, fail_ids);
            true
        }
        HirPatKind::LitChar(ch) => {
            let lit = word_lit(W::W32, (*ch as u32) as u64);
            let c = emit1(builder, cmp_tagged(CmpRel::Eq, Sg::U, W::W32), Vec::from([val, lit]), bool_ty, span);
            branch_or_fail(builder, c, true, fail, fail_ids);
            true
        }
        HirPatKind::LitBool(b) => {
            branch_or_fail(builder, val, *b, fail, fail_ids);
            true
        }
        HirPatKind::Range { lo, hi, inclusive, unsigned } => {
            let w = scalar_width(hir, builder, &val, pid);
            let sg = if *unsigned { Sg::U } else { Sg::S };
            let held = hold_opnd(builder, &val, word_ty);
            if let Option::Some(l) = lo {
                let v = held_value(builder, held, &val);
                let lit = word_lit(w, (*l).cast_unsigned());
                let c = emit1(builder, cmp_tagged(CmpRel::Le, sg, w), Vec::from([lit, v]), bool_ty, span.copy());
                branch_or_fail(builder, c, true, fail, fail_ids);
            }
            if let Option::Some(h) = hi {
                let v = held_value(builder, held, &val);
                let lit = word_lit(w, (*h).cast_unsigned());
                let rel = if *inclusive { CmpRel::Le } else { CmpRel::Lt };
                let c = emit1(builder, cmp_tagged(rel, sg, w), Vec::from([v, lit]), bool_ty, span.copy());
                branch_or_fail(builder, c, true, fail, fail_ids);
            }
            drop_held(builder, held);
            true
        }
        HirPatKind::Tuple(ps) => {
            let held = hold_opnd(builder, &val, word_ty);
            let mut ok = true;
            for i in 0usize..ps.len() {
                if !pat_needs_no_test(hir, ps[i], ctx, 32u32) {
                    let v = held_value(builder, held, &val);
                    let (f, _ty) = project_field(hir, builder, v, i, ps[i], span.copy());
                    if !emit_pat_tests(hir, builder, ps[i], ctx, f, fail, fail_ids, span.copy(), fuel - 1u32) {
                        ok = false;
                    }
                }
            }
            drop_held(builder, held);
            ok
        }
        HirPatKind::Struct { fields, .. } => {
            let held = hold_opnd(builder, &val, word_ty);
            let mut ok = true;
            for i in 0usize..fields.len() {
                let (fidx, sp) = fields[i];
                if !pat_needs_no_test(hir, sp, ctx, 32u32) {
                    let v = held_value(builder, held, &val);
                    let (f, _ty) = project_field(hir, builder, v, fidx, sp, span.copy());
                    if !emit_pat_tests(hir, builder, sp, ctx, f, fail, fail_ids, span.copy(), fuel - 1u32) {
                        ok = false;
                    }
                }
            }
            drop_held(builder, held);
            ok
        }
        HirPatKind::Variant { item, variant, fields } => {
            let is_agg = agg_slot_ty(builder, &val, 0usize).is_some();
            let held = hold_opnd(builder, &val, word_ty);
            let tag = if is_agg {
                emit1(builder, tag_structural_op(CoreOp::Tag), Vec::from([val.clone()]), word_ty, span.copy())
            } else {
                val.clone()
            };
            switch_variant_or_fail(builder, tag, variant.0 as u64, enum_variant_count(hir, *item), fail, fail_ids);
            let mut ok = true;
            for i in 0usize..fields.len() {
                if !pat_needs_no_test(hir, fields[i], ctx, 32u32) {
                    let v = held_value(builder, held, &val);
                    let (f, _ty) = project_field(hir, builder, v, i + 1usize, fields[i], span.copy());
                    if !emit_pat_tests(hir, builder, fields[i], ctx, f, fail, fail_ids, span.copy(), fuel - 1u32) {
                        ok = false;
                    }
                }
            }
            drop_held(builder, held);
            ok
        }
        HirPatKind::Slice { prefix, rest, suffix } => {
            if suffix.len() > 0usize {
                report_unsupported("elements after `..` in a slice pattern", span);
                return false;
            }
            let held = hold_opnd(builder, &val, word_ty);
            if !slice_pat_fits_array(hir, pid, prefix.len(), rest.is_some()) {
                let v = held_value(builder, held, &val);
                let len = emit1(builder, tag_structural_op(CoreOp::Len), Vec::from([v]), word_ty, span.copy());
                let lit = word_lit(W::W64, prefix.len() as u64);
                let c = if rest.is_some() {
                    emit1(builder, cmp_tagged(CmpRel::Le, Sg::U, W::W64), Vec::from([lit, len]), bool_ty, span.copy())
                } else {
                    emit1(builder, cmp_tagged(CmpRel::Eq, Sg::U, W::W64), Vec::from([len, lit]), bool_ty, span.copy())
                };
                branch_or_fail(builder, c, true, fail, fail_ids);
            }
            let mut ok = true;
            for i in 0usize..prefix.len() {
                if !pat_needs_no_test(hir, prefix[i], ctx, 32u32) && !builder.is_cur_sealed() {
                    let v = held_value(builder, held, &val);
                    let (e, _ty) = project_elem(builder, v, i, span.copy());
                    if !emit_pat_tests(hir, builder, prefix[i], ctx, e, fail, fail_ids, span.copy(), fuel - 1u32) {
                        ok = false;
                    }
                }
            }
            drop_held(builder, held);
            ok
        }
        HirPatKind::Wild => true,
        _ => {
            report_unsupported("this pattern cannot be matched on the proving path", span);
            false
        }
    }
}

/// Whether the scrutinee is a `&mut` borrow, so bindings are references into it.
fn scrutinee_through_mut(hir: &HirArena, eid: HirExprId) -> bool {
    if (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let e = hir.expr(eid);
    if let HirExprKind::Unary { op: HirUnOp::MutRef, .. } = &e.kind {
        return true;
    }
    (e.ty.index() as usize) < hir.types.len() && hir.ty(e.ty).is_mut_ref()
}

/// The type of a join parameter that receives arm values: the widest arm type.
fn widen_join_ty(builder: &mut CoreFunBuilder, v: &CoreOpndX, cur: &mut TyIx, unknown: bool) with Alloc {
    if let Option::Some(at) = cur_block_opnd_ty(builder, v) {
        let aw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), at, 16u32);
        let cw = ty_shape_words_bounded(builder.ty_builder.types.as_slice(), *cur, 16u32);
        if aw > cw || (aw == cw && unknown) {
            *cur = at;
        }
    }
}

fn set_first_param_ty(builder: &mut CoreFunBuilder, blk: BlockId, ty: TyIx) with Alloc {
    let jidx = blk.raw() as usize;
    if jidx < builder.drafts.len() && builder.drafts[jidx].params.len() > 0usize {
        builder.drafts.update(jidx, |d| {
            d.params.update(0usize, |p| *p = ty);
        });
    }
}

/// Lowers a `match` expression: the arms are tried in order, and each runs only for values its
/// pattern (and guard) accept.
fn lower_match(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    e_ty: HirTyId,
    res_ty: TyIx,
    scrutinee: HirExprId,
    arms: &Vec<HirMatchArm>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("`match` nested too deeply", span);
        return Opnd::Lit(Val::Unit);
    }
    let scrut_v = elab_or_unit(hir, builder, scrutinee, loops, fuel - 1u32);
    if builder.is_cur_sealed() {
        return Opnd::Lit(Val::Unit);
    }
    let scrut_ty = match cur_block_opnd_ty(builder, &scrut_v) {
        Option::Some(st) => st,
        Option::None => if (scrutinee.index() as usize) < hir.exprs.len() {
            lower_or_unit_ty(hir, builder, hir.expr(scrutinee).ty, hir.expr(scrutinee).mode)
        } else {
            res_ty
        },
    };
    if arms.len() == 0usize {
        ensure_tree_sorted(&mut builder.sites);
        builder.seal_trap(TrapKind::Unreachable);
        return Opnd::Lit(Val::Unit);
    }
    let through_mut = scrutinee_through_mut(hir, scrutinee);
    let copy_values = !through_mut && !expr_is_fresh(hir, scrutinee, 64u32);
    let unknown_res = (e_ty.index() as usize) >= hir.types.len() || hir.ty(e_ty) == &HirType::Error;
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));

    // One arm whose pattern always matches: just bind.
    if arms.len() == 1usize && arms[0usize].guard.is_none() && pat_matches_all(hir, arms[0usize].pat, true, 32u32) {
        let mut ctx = BindCtx::fresh();
        ctx.copy_values = copy_values;
        ctx.through_mut = through_mut;
        bind_irrefutable_pat_simple(hir, builder, arms[0usize].pat, scrut_v, scrut_ty, &ctx, arms[0usize].span.copy(), 32u32);
        return elab_or_unit(hir, builder, arms[0usize].body, loops, fuel - 1u32);
    }

    // Arms decided by one switch on the tag, optionally ending in a catch-all.
    let mut simple = true;
    let mut catch_all: Option<usize> = Option::None;
    let mut arm_keys: Vec<Vec<u64>> = Vec::new();
    for i in 0usize..arms.len() {
        let mut keys: Vec<u64> = Vec::new();
        if arms[i].guard.is_some() {
            simple = false;
        } else if pat_matches_all(hir, arms[i].pat, true, 32u32) {
            catch_all = Option::Some(i);
            arm_keys.push(keys);
            break;
        } else if !pat_switch_keys(hir, arms[i].pat, &mut keys, 32u32) {
            simple = false;
        }
        arm_keys.push(keys);
    }
    if simple {
        return lower_switch_match(hir, builder, scrutinee, arms, &arm_keys, catch_all, scrut_v, scrut_ty, res_ty, unknown_res, copy_values, through_mut, loops, span, fuel - 1u32);
    }

    // The general case: try each arm in order.
    let held = hold_opnd(builder, &scrut_v, scrut_ty);
    let entry_env = builder.env.clone_env();
    let live_locals = entry_env.live_local_ids();
    let join_blk = builder.fresh_block(prepend_ty_ix(res_ty, entry_env.live_param_types().as_slice()), Option::None);
    let mut join_ty = res_ty;
    let mut closed = false;
    for i in 0usize..arms.len() {
        if closed || builder.is_cur_sealed() {
            break;
        }
        let closes = arms[i].guard.is_none() && arms_are_exhaustive(hir, arms, i + 1usize);
        let choices = pat_choices(hir, arms[i].pat, 32u32);
        if choices.len() == 0usize {
            report_unsupported("pattern with too many alternatives", arms[i].span.copy());
            break;
        }
        // Several alternatives that bind nothing share one copy of the body.
        let shared = if choices.len() > 1usize && arms[i].guard.is_none() && !pat_has_binding(hir, arms[i].pat, 32u32) {
            let base = builder.env.clone_env();
            let blk = builder.fresh_block(base.live_param_types(), Option::None);
            Option::Some((blk, base))
        } else {
            Option::None
        };
        for c in 0usize..choices.len() {
            if builder.is_cur_sealed() {
                break;
            }
            let mut ctx = BindCtx::fresh();
            ctx.copy_values = copy_values;
            ctx.through_mut = through_mut;
            for k in 0usize..choices[c].len() {
                ctx.choice.push(choices[c][k]);
            }
            let last = closes && c + 1usize == choices.len();
            let need_tests = !last && !pat_needs_no_test(hir, arms[i].pat, &ctx, 32u32);
            let need_fail = need_tests || arms[i].guard.is_some();
            let fail_base = builder.env.clone_env();
            let fail_ids = fail_base.live_local_ids();
            let fail_blk = if need_fail {
                Option::Some(builder.fresh_block(fail_base.live_param_types(), Option::None))
            } else {
                Option::None
            };
            if need_tests {
                if let Option::Some(f) = fail_blk {
                    let v = held_value(builder, held, &scrut_v);
                    let _ = emit_pat_tests(hir, builder, arms[i].pat, &ctx, v, f, fail_ids.as_slice(), arms[i].span.copy(), 32u32);
                }
            }
            match &shared {
                Option::Some((blk, base)) => {
                    let ids = base.live_local_ids();
                    jump_live(builder, *blk, Vec::new(), ids.as_slice());
                }
                Option::None => {
                    let v = held_value(builder, held, &scrut_v);
                    bind_irrefutable_pat_simple(hir, builder, arms[i].pat, v, scrut_ty, &ctx, arms[i].span.copy(), 32u32);
                    if let Option::Some(g) = arms[i].guard {
                        let gv = elab_or_unit(hir, builder, g, loops, fuel - 1u32);
                        if let Option::Some(f) = fail_blk {
                            branch_or_fail(builder, gv, true, f, fail_ids.as_slice());
                        }
                    }
                    if !builder.is_cur_sealed() {
                        let bv = elab_or_unit(hir, builder, arms[i].body, loops, fuel - 1u32);
                        if !builder.is_cur_sealed() {
                            widen_join_ty(builder, &bv, &mut join_ty, unknown_res);
                            jump_live(builder, join_blk, Vec::from([bv]), live_locals.as_slice());
                        }
                    }
                }
            }
            match fail_blk {
                Option::Some(f) => enter_block(builder, f, &fail_base, 0u32),
                Option::None => {
                    closed = true;
                    break;
                }
            }
        }
        if let Option::Some((blk, base)) = &shared {
            let next_blk = builder.current;
            let next_env = builder.env.clone_env();
            enter_block(builder, *blk, base, 0u32);
            let bv = elab_or_unit(hir, builder, arms[i].body, loops, fuel - 1u32);
            if !builder.is_cur_sealed() {
                widen_join_ty(builder, &bv, &mut join_ty, unknown_res);
                jump_live(builder, join_blk, Vec::from([bv]), live_locals.as_slice());
            }
            if (next_blk.raw() as usize) < builder.drafts.len() {
                builder.switch_to(next_blk);
            }
            builder.env = next_env;
        }
    }
    if !builder.is_cur_sealed() {
        // No arm matched: this must be unreachable.
        ensure_tree_sorted(&mut builder.sites);
        builder.seal_trap(TrapKind::Unreachable);
    }
    set_first_param_ty(builder, join_blk, join_ty);
    enter_block(builder, join_blk, &entry_env, 1u32);
    drop_held(builder, held);
    Opnd::Param(0u32)
}

/// A `match` whose arms one switch on the scrutinee's tag decides.
fn lower_switch_match(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    scrutinee: HirExprId,
    arms: &Vec<HirMatchArm>,
    arm_keys: &Vec<Vec<u64>>,
    catch_all: Option<usize>,
    scrut_v: CoreOpndX,
    scrut_ty: TyIx,
    res_ty: TyIx,
    unknown_res: bool,
    copy_values: bool,
    through_mut: bool,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let is_word = match builder.ty_builder.types.get(scrut_ty.index() as usize) {
        Option::Some(TyShape::Word(_)) => true,
        _ => false,
    };
    let tag_opnd = if is_word {
        scrut_v.clone()
    } else {
        emit1(builder, tag_structural_op(CoreOp::Tag), Vec::from([scrut_v.clone()]), word_ty, span.copy())
    };
    // Arms that can run: each must add a key no earlier arm took.
    let mut used: Vec<(u64, usize)> = Vec::new();
    let mut runs: Vec<bool> = Vec::new();
    for i in 0usize..arm_keys.len() {
        let mut fresh_key = catch_all == Option::Some(i);
        for k in 0usize..arm_keys[i].len() {
            let key = arm_keys[i][k];
            let mut seen = false;
            for u in 0usize..used.len() {
                if used[u].0 == key { seen = true; }
            }
            if !seen {
                used.push((key, i));
                fresh_key = true;
            }
        }
        runs.push(fresh_key);
    }
    let entry_env = builder.env.clone_env();
    let live_locals = entry_env.live_local_ids();
    let live_args = entry_env.live_edge_args();
    let arm_tys = prepend_ty_ix(scrut_ty, entry_env.live_param_types().as_slice());
    let arm_in_args = prepend_core_opnd(scrut_v, live_args);
    let join_blk = builder.fresh_block(prepend_ty_ix(res_ty, entry_env.live_param_types().as_slice()), Option::None);
    let mut arm_blks: Vec<Option<BlockId>> = Vec::with_capacity(runs.len());
    for i in 0usize..runs.len() {
        arm_blks.push(if runs[i] {
            Option::Some(builder.fresh_block(arm_tys.clone(), Option::None))
        } else {
            Option::None
        });
    }
    // Without a catch-all, the last arm takes the default edge when the keys cover every value.
    let default_arm: Option<usize> = match catch_all {
        Option::Some(i) => Option::Some(i),
        Option::None => {
            if arms_are_exhaustive(hir, arms, runs.len()) {
                let mut last: Option<usize> = Option::None;
                for i in 0usize..runs.len() {
                    if runs[i] { last = Option::Some(i); }
                }
                last
            } else {
                Option::None
            }
        }
    };
    let mut cases: Tree<u64, Edge<CoreDX>> = Tree::new();
    for u in 0usize..used.len()
        invariant tree_entries_sorted(cases.view())
    {
        let (key, i) = used[u];
        if default_arm == Option::Some(i) {
            continue;
        }
        if i < arm_blks.len() {
            if let Option::Some(b) = arm_blks[i] {
                let _ = cases.insert(key, Edge::new(b.raw(), arm_in_args.clone()));
            }
        }
    }
    let default_blk = match default_arm {
        Option::Some(i) => match arm_blks[i] {
            Option::Some(b) => b,
            Option::None => builder.fresh_block(arm_tys.clone(), Option::None),
        },
        Option::None => builder.fresh_block(arm_tys.clone(), Option::None),
    };
    builder.seal_switch(tag_opnd, cases, Edge::new(default_blk.raw(), arm_in_args));
    if default_arm.is_none() {
        builder.switch_to(default_blk);
        ensure_tree_sorted(&mut builder.sites);
        builder.seal_trap(TrapKind::Unreachable);
    }
    let mut join_ty = res_ty;
    for i in 0usize..runs.len() {
        let Option::Some(blk) = arm_blks[i] else {
            continue;
        };
        builder.switch_to(blk);
        builder.env = entry_env.clone_env();
        builder.env.rebind_live_to_params(1u32);
        let mut ctx = BindCtx::fresh();
        ctx.copy_values = copy_values;
        ctx.through_mut = through_mut;
        bind_irrefutable_pat_simple(hir, builder, arms[i].pat, Opnd::Param(0u32), scrut_ty, &ctx, arms[i].span.copy(), 32u32);
        let arm_v = elab_or_unit(hir, builder, arms[i].body, loops, fuel - 1u32);
        if !builder.is_cur_sealed() {
            widen_join_ty(builder, &arm_v, &mut join_ty, unknown_res);
            jump_live(builder, join_blk, Vec::from([arm_v]), live_locals.as_slice());
        }
    }
    set_first_param_ty(builder, join_blk, join_ty);
    enter_block(builder, join_blk, &entry_env, 1u32);
    Opnd::Param(0u32)
}

// --- `let` patterns. ---

/// Binds a `let` pattern to `val`, the value of `init`.  With an `else` block the pattern is
/// tested first, and only a match falls through.
fn lower_let_pattern(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    pat: HirPatId,
    init: HirExprId,
    val: CoreOpndX,
    ty: TyIx,
    else_block: Option<HirExprId>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("`let` nested too deeply", span);
        return;
    }
    if builder.is_cur_sealed() || (pat.index() as usize) >= hir.pats.len() {
        return;
    }
    let mut ctx = BindCtx::fresh();
    ctx.copy_values = !expr_is_fresh(hir, init, 64u32);
    if pat_matches_all(hir, pat, true, 32u32) {
        bind_irrefutable_pat_simple(hir, builder, pat, val, ty, &ctx, span, 32u32);
        return;
    }
    let Option::Some(eb) = else_block else {
        report_unsupported("a `let` pattern that can fail to match needs an `else` block", span);
        return;
    };
    if pat_choices(hir, pat, 32u32).len() != 1usize {
        report_unsupported("or-patterns in `let ... else`", span);
        return;
    }
    // A single variant or literal test can be one switch.
    let mut key: Option<(u64, bool)> = Option::None;
    match &hir.pat(pat).kind {
        HirPatKind::Variant { variant, fields, .. } => {
            let mut direct = true;
            for i in 0usize..fields.len() {
                if !pat_matches_all(hir, fields[i], true, 32u32) { direct = false; }
            }
            if direct {
                key = Option::Some((variant.0 as u64, true));
            }
        }
        HirPatKind::LitInt { value, .. } => {
            if *value >= 0i64 {
                key = Option::Some(((*value).cast_unsigned(), false));
            }
        }
        HirPatKind::LitBool(b) => {
            key = Option::Some((if *b { 1u64 } else { 0u64 }, false));
        }
        _ => {}
    }
    if let Option::Some((k, use_tag)) = key {
        let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
        let scrut = if use_tag {
            emit1(builder, tag_structural_op(CoreOp::Tag), Vec::from([val.clone()]), word_ty, span.copy())
        } else {
            val.clone()
        };
        let entry_env = builder.env.clone_env();
        let ok_blk = builder.fresh_block(prepend_ty_ix(ty, entry_env.live_param_types().as_slice()), Option::None);
        let else_blk = builder.fresh_block(entry_env.live_param_types(), Option::None);
        let mut cases: Tree<u64, Edge<CoreDX>> = Tree::new();
        let _ = cases.insert(k, Edge::new(ok_blk.raw(), prepend_core_opnd(val, entry_env.live_edge_args())));
        builder.seal_switch(scrut, cases, Edge::new(else_blk.raw(), entry_env.live_edge_args()));
        enter_block(builder, else_blk, &entry_env, 0u32);
        lower_diverging_else(hir, builder, eb, loops, fuel - 1u32);
        enter_block(builder, ok_blk, &entry_env, 1u32);
        bind_irrefutable_pat_simple(hir, builder, pat, Opnd::Param(0u32), ty, &ctx, span, 32u32);
        return;
    }
    let held = hold_opnd(builder, &val, ty);
    let fail_base = builder.env.clone_env();
    let fail_ids = fail_base.live_local_ids();
    let else_blk = builder.fresh_block(fail_base.live_param_types(), Option::None);
    let v = held_value(builder, held, &val);
    let _ = emit_pat_tests(hir, builder, pat, &ctx, v, else_blk, fail_ids.as_slice(), span.copy(), 32u32);
    let v2 = held_value(builder, held, &val);
    bind_irrefutable_pat_simple(hir, builder, pat, v2, ty, &ctx, span, 32u32);
    drop_held(builder, held);
    let ok_blk = builder.current;
    let ok_env = builder.env.clone_env();
    enter_block(builder, else_blk, &fail_base, 0u32);
    lower_diverging_else(hir, builder, eb, loops, fuel - 1u32);
    if (ok_blk.raw() as usize) < builder.drafts.len() {
        builder.switch_to(ok_blk);
    }
    builder.env = ok_env;
}

/// The `else` block of a `let ... else`, which must not fall through.
fn lower_diverging_else(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    eb: HirExprId,
    loops: &mut Vec<ActiveLoopTarget>,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    let _ = elab_or_unit(hir, builder, eb, loops, fuel - 1u32);
    if !builder.is_cur_sealed() {
        ensure_tree_sorted(&mut builder.sites);
        builder.seal_trap(TrapKind::Unreachable);
    }
}

// --- Assignment. ---

/// Binds the local `lid`, used at type `ty`, to the value assigned to it.
fn bind_assigned_local(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    lid: HirLocalId,
    ty: HirTyId,
    mode: HirMode,
    val: CoreOpndX,
) with Diag + Alloc {
    let lty = match cur_block_opnd_ty(builder, &val) {
        Option::Some(vt) => vt,
        Option::None => lower_or_unit_ty(hir, builder, ty, mode),
    };
    let is_lin = hir.is_ty_linear(ty);
    let is_mut_p = match builder.env.lookup(lid) {
        Option::Some(s) => s.is_mut_param,
        Option::None => false,
    };
    builder.env.bind(lid, val, lty, is_lin, is_mut_p);
}

/// Whether `lid` is a `&` local made from a `&mut` value.
fn is_shared_view(builder: &CoreFunBuilder, lid: HirLocalId) -> bool {
    for i in 0usize..builder.shared_views.len() {
        if builder.shared_views[i] == lid {
            return true;
        }
    }
    false
}

/// Where a `let` of the initialiser `init` takes a `&mut` reference from: `place` of `&mut place`,
/// or `init` itself when it is a local holding a `&mut`.
fn mut_ref_source(hir: &HirArena, init: HirExprId) -> Option<HirExprId> {
    if (init.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    let e = hir.expr(init);
    match &e.kind {
        HirExprKind::Unary { op: HirUnOp::MutRef, operand, .. } => Option::Some(*operand),
        HirExprKind::Local(_) => {
            if (e.ty.index() as usize) < hir.types.len() && hir.ty(e.ty).is_mut_ref() {
                Option::Some(init)
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

/// Whether `lid` is bound by reference into a value that writes through it would not reach.
fn is_mut_ref_bind(builder: &CoreFunBuilder, lid: HirLocalId) -> bool {
    for i in 0usize..builder.mut_ref_binds.len() {
        if builder.mut_ref_binds[i] == lid {
            return true;
        }
    }
    false
}

/// Whether evaluating the place `eid` again could have a different effect or value.
fn expr_has_effects(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return true;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Local(_)
        | HirExprKind::ItemRef { .. }
        | HirExprKind::LitInt { .. }
        | HirExprKind::LitBool(_)
        | HirExprKind::LitChar(_) => false,
        HirExprKind::Field { base, .. } => expr_has_effects(hir, *base, fuel - 1u32),
        HirExprKind::Index { base, index } => {
            expr_has_effects(hir, *base, fuel - 1u32) || expr_has_effects(hir, *index, fuel - 1u32)
        }
        HirExprKind::Unary { operand, .. } => expr_has_effects(hir, *operand, fuel - 1u32),
        HirExprKind::Cast { expr, .. } => expr_has_effects(hir, *expr, fuel - 1u32),
        HirExprKind::Binary { lhs, rhs, .. } => {
            expr_has_effects(hir, *lhs, fuel - 1u32) || expr_has_effects(hir, *rhs, fuel - 1u32)
        }
        _ => true,
    }
}

/// Whether `eid` is a temporary, so writes to it can be discarded.
fn expr_is_temporary(hir: &HirArena, eid: HirExprId) -> bool {
    if (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let e = hir.expr(eid);
    let is_ref = (e.ty.index() as usize) < hir.types.len()
        && (match hir.ty(e.ty) {
            HirType::Ref { .. } | HirType::MutRef(_) | HirType::Slice(_) => true,
            _ => false,
        });
    match &e.kind {
        HirExprKind::LitInt { .. }
        | HirExprKind::LitBool(_)
        | HirExprKind::LitChar(_)
        | HirExprKind::StructLit { .. }
        | HirExprKind::TupleLit(_)
        | HirExprKind::ArrayLit(_)
        | HirExprKind::Repeat { .. } => true,
        HirExprKind::Call { .. } | HirExprKind::CallValue { .. } => !is_ref,
        _ => false,
    }
}

/// Whether the place `eid` is a local, possibly behind `*`.
fn writes_local(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Local(_) => true,
        HirExprKind::Unary { op: HirUnOp::Deref | HirUnOp::MutRef, operand, surf_tag: _ } => {
            writes_local(hir, *operand, fuel - 1u32)
        }
        _ => false,
    }
}

fn lower_assign(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    lhs: HirExprId,
    rhs: HirExprId,
    compound: &Option<HirBinOp>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (lhs.index() as usize) >= hir.exprs.len() {
        report_unsupported("assignment nested too deeply to model", span);
        return;
    }
    let lhs_expr = hir.expr(lhs);
    if let HirExprKind::Local(lid) = &lhs_expr.kind {
        // Re-pointing an alias would write into what it borrows.
        let is_mut_ref = (lhs_expr.ty.index() as usize) < hir.types.len() && hir.ty(lhs_expr.ty).is_mut_ref();
        if is_mut_ref || lookup_mut_alias(builder, *lid).is_some() {
            report_unsupported("reassigning a `&mut` binding", span);
            return;
        }
    }
    // A write into a temporary would elaborate it again to write it back, running its calls
    // twice, or never evaluate it at all.
    if extract_root_hir_local(hir, lhs, 64u32).is_none() {
        report_unsupported("writing to this place is not modelled", span);
        return;
    }
    let rhs_val = elab_or_unit(hir, builder, rhs, loops, fuel - 1u32);
    if builder.is_cur_sealed() {
        return;
    }
    let Option::Some(bin_op) = compound else {
        let mut v = copy_for_new_owner(hir, builder, rhs_val, Option::Some(rhs), lhs_expr.ty, span.copy());
        // A local takes the shape of what is written to it, so an array written to a `&[T]`
        // one is made a slice here.
        if is_slice_ref_ty(hir, lhs_expr.ty) && writes_local(hir, lhs, 16u32) {
            if let Option::Some(vt) = cur_block_opnd_ty(builder, &v) {
                let (slice, _) = array_as_slice(builder, v, vt, span.copy());
                v = slice;
            }
        }
        // Re-pointing a downgraded reference binds it anew and writes nothing through it.
        if let HirExprKind::Local(lid) = &lhs_expr.kind {
            if is_shared_view(builder, *lid) {
                builder.write_log.push(*lid);
                bind_assigned_local(hir, builder, *lid, lhs_expr.ty, lhs_expr.mode, v);
                return;
            }
        }
        assign_lvalue_place(hir, builder, lhs, v, loops, false, fuel - 1u32, span);
        return;
    };
    if expr_has_effects(hir, lhs, 32u32) {
        report_unsupported("compound assignment to a place with effects", span);
        return;
    }
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let held = hold_opnd(builder, &rhs_val, word_ty);
    let cur_val = elab_or_unit(hir, builder, lhs, loops, fuel - 1u32);
    let rhs_val = release_opnd(builder, held, rhs_val);
    let lty = peel_ref_ty(hir, lhs_expr.ty);
    let op_ty_opt = if (lty.index() as usize) < hir.types.len() {
        hir_type_to_operand_ty(hir.ty(lty))
    } else {
        Option::None
    };
    let Option::Some(op_ty) = op_ty_opt else {
        report_unsupported("compound assignment on a value whose type is not known", span);
        return;
    };
    let Option::Some(resolved) = resolve_hir_binop(*bin_op, &op_ty, Option::None, span.copy()) else {
        return;
    };
    let is_bool = match op_ty { OperandTy::Bool => true, _ => false };
    if is_bool {
        if let CoreOp::Wrap(bin, _, _) = resolved.tagged.op {
            let result = emit_bool_bitwise(builder, bin, cur_val, rhs_val, span.copy());
            assign_lvalue_place(hir, builder, lhs, result, loops, true, fuel - 1u32, span);
            return;
        }
    }
    let mut cl = cur_val;
    let mut cr = rhs_val;
    let mut out_ty = lower_or_unit_ty(hir, builder, lty, lhs_expr.mode);
    match resolved.tagged.op {
        CoreOp::Chk(b, _, w) | CoreOp::Wrap(b, w, _) => {
            out_ty = intern_core_shape(builder, TyShape::Word(w));
            cl = coerce_opnd_to_word_w(builder, cl, w, span.copy());
            if b != Bin::Shl && b != Bin::Shr {
                cr = coerce_opnd_to_word_w(builder, cr, w, span.copy());
            }
        }
        _ => {}
    }
    let result = emit1(builder, resolved.tagged, Vec::from([cl, cr]), out_ty, span.copy());
    assign_lvalue_place(hir, builder, lhs, result, loops, true, fuel - 1u32, span);
}

// --- Calls. ---

/// Whether a value of HIR type `ty` passed by value is a new owner (not a reference).
fn passes_by_value(hir: &HirArena, ty: HirTyId) -> bool {
    if (ty.index() as usize) >= hir.types.len() {
        return true;
    }
    match hir.ty(ty) {
        HirType::Ref { .. } | HirType::MutRef(_) => false,
        _ => true,
    }
}

/// Evaluates call arguments left to right, carrying each across the blocks later ones create
/// and giving by-value array arguments (`copy[i]`) their own copy.
fn elab_args(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    ids: &Vec<HirExprId>,
    copy: &Vec<bool>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> Vec<CoreOpndX> with Diag + Alloc
    decreases fuel
{
    let mut vals: Vec<CoreOpndX> = Vec::with_capacity(ids.len());
    let mut held: Vec<Option<HirLocalId>> = Vec::with_capacity(ids.len());
    if fuel == 0u32 {
        report_unsupported("call nested too deeply", span);
        return vals;
    }
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    for i in 0usize..ids.len() {
        let mut v = elab_or_unit(hir, builder, ids[i], loops, fuel - 1u32);
        if i < copy.len() && copy[i] && (ids[i].index() as usize) < hir.exprs.len() {
            v = copy_for_new_owner(hir, builder, v, Option::Some(ids[i]), hir.expr(ids[i]).ty, span.copy());
        }
        held.push(hold_opnd(builder, &v, word_ty));
        vals.push(v);
    }
    let mut out: Vec<CoreOpndX> = Vec::with_capacity(ids.len());
    for i in 0usize..vals.len() {
        out.push(release_opnd(builder, held[i], vals[i].clone()));
    }
    out
}

/// True when the place `eid`, or a place containing it, is a struct with an `invariant`.
fn place_crosses_invariant(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return true;
    }
    if invariant_struct_of_ty(hir, hir.expr(eid).ty).is_some() {
        return true;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Field { base, .. } | HirExprKind::Index { base, .. } | HirExprKind::Slice { base, .. } => {
            place_crosses_invariant(hir, *base, fuel - 1u32)
        }
        HirExprKind::Unary { operand, .. } => place_crosses_invariant(hir, *operand, fuel - 1u32),
        _ => false,
    }
}

/// The local whose value changes when the place `eid` is passed by `&mut`, once the change is
/// known to be trackable.
fn havoc_root(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    eid: HirExprId,
    span: &SourceSpan,
) -> Option<HirLocalId> with Diag + Alloc {
    match extract_root_hir_local(hir, eid, 16u32) {
        Option::Some(lid) => {
            let root = match lookup_mut_alias(builder, lid) {
                Option::Some((r, _)) => r,
                Option::None => lid,
            };
            if is_shared_view(builder, root) {
                report_unsupported("mutating through a `&` reference made from a `&mut` one", span.copy());
                return Option::None;
            }
            if is_mut_ref_bind(builder, root) {
                report_unsupported("mutating through a `&mut` binding into another value", span.copy());
                return Option::None;
            }
            if place_crosses_invariant(hir, eid, 16u32)
                || ((root.index() as usize) < hir.locals.len()
                    && invariant_struct_of_ty(hir, hir.local(root).ty).is_some())
            {
                builder.unverified.push(String::from_str("a write the verifier cannot see into a struct with an `invariant` is not checked"));
            }
            Option::Some(root)
        }
        Option::None => {
            if !expr_is_temporary(hir, eid) {
                report_unsupported("mutating a place that cannot be tracked", span.copy());
            }
            Option::None
        }
    }
}

/// Forgets the value of the place `eid` after it was passed by `&mut`.
fn havoc_place(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    eid: HirExprId,
    keeps_len: bool,
    span: SourceSpan,
) with Diag + Alloc {
    if let Option::Some(root) = havoc_root(hir, builder, eid, &span) {
        emit_mut_havoc_local(builder, root, keeps_len, span);
    }
}

/// Whether `eid` is `root.f`, `root.f.g`, and so on, through struct fields that hold their value:
/// a `&mut` borrow of it then changes nothing else that `root` holds.
fn is_field_of_local(hir: &HirArena, eid: HirExprId, root: HirLocalId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let HirExprKind::Field { base, field_index, .. } = &hir.expr(eid).kind else { return false; };
    let fty = hir.expr(eid).ty;
    if *field_index == FIELD_UNRESOLVED || (fty.index() as usize) >= hir.types.len()
        || (base.index() as usize) >= hir.exprs.len()
    {
        return false;
    }
    match hir.ty(fty) {
        HirType::Ref { .. } | HirType::MutRef(_) | HirType::Error => return false,
        _ => {}
    }
    let mut b = *base;
    if let HirExprKind::Unary { op: HirUnOp::Deref, operand, .. } = &hir.expr(b).kind {
        b = *operand;
    }
    if (b.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(b).kind {
        HirExprKind::Local(lid) => (*lid).index() == root.index(),
        HirExprKind::Field { .. } => is_field_of_local(hir, b, root, fuel - 1u32),
        _ => false,
    }
}

/// The current value of the local that the place `base` is part of.
fn root_value(hir: &HirArena, builder: &CoreFunBuilder, base: HirExprId) -> Option<CoreOpndX> with Alloc {
    let Option::Some(lid) = extract_root_hir_local(hir, base, 16u32) else { return Option::None; };
    let root = match lookup_mut_alias(builder, lid) { Option::Some((r, _)) => r, Option::None => lid };
    match builder.env.lookup(root) {
        Option::Some(s) => Option::Some(s.opnd.clone()),
        Option::None => Option::None,
    }
}

/// Forgets what a method could change through its `&mut` receiver `base`, whose value was `was`.
/// A struct field of a local is forgotten alone, so the local's other fields keep their values;
/// without `was` the whole local is forgotten.
/// Must follow the call at once: the walk reads the call to learn what `push` did.
fn havoc_receiver(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    base: HirExprId,
    was: &Option<CoreOpndX>,
    keeps_len: bool,
    span: SourceSpan,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    let Option::Some(root) = havoc_root(hir, builder, base, &span) else { return; };
    if let Option::Some(v) = was {
        if fuel > 0u32 && is_field_of_local(hir, base, root, 16u32) {
            if let Option::Some(ty) = cur_block_opnd_ty(builder, v) {
                let now = emit_mut_havoc(builder, v.clone(), ty, keeps_len, span.copy());
                let mut no_loops: Vec<ActiveLoopTarget> = Vec::new();
                assign_lvalue_place(hir, builder, base, now, &mut no_loops, true, fuel - 1u32, span);
                return;
            }
        }
    }
    emit_mut_havoc_local(builder, root, keeps_len, span);
}

/// Havocs every place passed by mutable reference to a callee whose signature is not known here.
fn havoc_mut_ref_args(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    args: &Vec<(HirExprId, bool)>,
    span: SourceSpan,
) with Diag + Alloc {
    for ai in 0usize..args.len() {
        let (arg_id, is_ghost_arg) = args[ai];
        if !is_ghost_arg {
            havoc_if_passed_mut(hir, builder, arg_id, span.copy());
        }
    }
}

/// Havocs the place `arg_id` passes if it is a `&mut` borrow or a value of `&mut` type: a
/// `&mut` variable handed on as it is can be written through as much as `&mut x` can.
fn havoc_if_passed_mut(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    arg_id: HirExprId,
    span: SourceSpan,
) with Diag + Alloc {
    if (arg_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let ae = hir.expr(arg_id);
    let is_mut_borrow = match &ae.kind {
        HirExprKind::Unary { op: HirUnOp::MutRef, .. } => true,
        _ => false,
    };
    let aty = match &ae.kind {
        HirExprKind::Local(lid) => if (lid.index() as usize) < hir.locals.len() { hir.local(*lid).ty } else { ae.ty },
        _ => ae.ty,
    };
    let is_mut_ty = (aty.index() as usize) < hir.types.len() && hir.ty(aty).is_mut_ref();
    if is_mut_borrow || is_mut_ty {
        havoc_place(hir, builder, arg_id, false, span);
    }
}

/// Havocs the places passed to the `&mut` parameters of `callee`.
fn havoc_mut_params(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    callee: HirItemId,
    args: &Vec<(HirExprId, bool)>,
    span: SourceSpan,
) with Diag + Alloc {
    if (callee.index() as usize) >= hir.items.len() {
        return;
    }
    if let HirItemKind::Fn { params: cparams, .. } = &hir.item(callee).kind {
        let n = if args.len() < cparams.len() { args.len() } else { cparams.len() };
        for i in 0usize..n {
            let (arg_id, is_ghost_arg) = args[i];
            if !is_ghost_arg && (cparams[i].index() as usize) < hir.locals.len() {
                let pty = hir.local(cparams[i]).ty;
                if (pty.index() as usize) < hir.types.len() && hir.ty(pty).is_mut_ref() {
                    havoc_place(hir, builder, arg_id, false, span.copy());
                }
            }
        }
    }
}

/// Whether the item `id` is named `ms`, under any path.
fn item_is_named(hir: &HirArena, id: HirItemId, ms: &str) -> bool with Alloc {
    if (id.index() as usize) >= hir.items.len() { return false; }
    let mut full = String::new();
    format_name_core(&hir.items[id.index() as usize].name, &mut full);
    let mut tail = String::from_str("::");
    tail.push_str(ms);
    full.as_str() == ms || full.as_str().ends_with(tail.as_str())
}

fn names_contain(names: &Vec<String>, ms: &str) -> bool {
    for i in 0usize..names.len() {
        if names[i].as_str() == ms { return true; }
    }
    false
}

/// A trait impl of this unit gives a method `ms` to the type at the head of `recv`, or to every
/// type. `recv` of `None` asks about any type.
pub fn trait_impl_gives(hir: &HirArena, recv: Option<HirTyId>, ms: &str) -> bool with Alloc {
    for i in 0usize..hir.impl_self_names.len() {
        let id = hir.impl_self_names[i].0;
        if hir.impl_self_names[i].1.as_str() != "__trait__" || !item_is_named(hir, id, ms) { continue; }
        let HirItemKind::Fn { params, .. } = &hir.items[id.index() as usize].kind else { continue; };
        if params.len() == 0usize || (params[0usize].index() as usize) >= hir.locals.len() { continue; }
        let Option::Some(rt) = recv else { return true; };
        let st = peel_ref_ty(hir, hir.local(params[0usize]).ty);
        if (st.index() as usize) >= hir.types.len() || (rt.index() as usize) >= hir.types.len() { return true; }
        let same = match hir.ty(st) {
            HirType::GenericParam(_) => true,
            HirType::Int(k) => if let HirType::Int(r) = hir.ty(rt) {
                match (int_kind_to_core(*k), int_kind_to_core(*r)) {
                    (Option::Some((a, b)), Option::Some((c, d))) => a == c && b == d,
                    _ => false,
                }
            } else { false },
            HirType::Bool => if let HirType::Bool = hir.ty(rt) { true } else { false },
            HirType::Char => if let HirType::Char = hir.ty(rt) { true } else { false },
            HirType::Str => if let HirType::Str = hir.ty(rt) { true } else { false },
            HirType::Slice(_) | HirType::Array { .. } => match hir.ty(rt) { HirType::Slice(_) | HirType::Array { .. } => true, _ => false },
            HirType::Adt { item, .. } => if let HirType::Adt { item: r, .. } = hir.ty(rt) { item.index() == r.index() } else { false },
            _ => false,
        };
        if same { return true; }
    }
    false
}

/// Whether `ms` on `base` is the built-in method of that name, which is modelled by its name. A
/// method of any other type, or one a trait impl gives this type, is a call.
fn is_builtin_method(hir: &HirArena, base: HirExprId, ms: &str) -> bool with Alloc {
    let of_seq = ms == "len" || ms == "is_empty" || ms == "as_slice";
    // A receiver of no known type may be another crate's, with its own method of the name.
    let rt = written_recv_ty(hir, base, 8u32);
    if (rt.index() as usize) >= hir.types.len() {
        return of_seq && from_vec_ctor(hir, base, 8u32) && !trait_impl_gives(hir, Option::None, ms);
    }
    let kind_has_it = match hir.ty(rt) {
        HirType::Int(_) | HirType::Bool | HirType::Char => !of_seq,
        HirType::Str | HirType::Slice(_) | HirType::Array { .. } => of_seq,
        HirType::Adt { item, .. } => of_seq && (item.index() as usize) < hir.items.len() && is_std_collection(&hir.item(*item).name),
        _ => false,
    };
    kind_has_it && !trait_impl_gives(hir, Option::Some(rt), ms)
}

fn ty_is_known(hir: &HirArena, t: HirTyId) -> bool {
    (t.index() as usize) < hir.types.len() && (match hir.ty(t) { HirType::Error => false, _ => true })
}

/// The type of the receiver `e`, without its references. The front end leaves many `let`s and
/// element reads untyped, so this follows the written type or the initializer.
pub fn written_recv_ty(hir: &HirArena, e: HirExprId, depth: u32) -> HirTyId with Alloc
    decreases depth
{
    let none = HirTyId(u32::MAX);
    if depth == 0u32 || (e.index() as usize) >= hir.exprs.len() {
        return none;
    }
    let t = method_recv_hir_ty(hir, e);
    if ty_is_known(hir, t) {
        return t;
    }
    let u = peel_ref_ty(hir, hir.expr(e).ty);
    if ty_is_known(hir, u) {
        return u;
    }
    match &hir.expr(e).kind {
        HirExprKind::Unary { op, operand, .. } => match *op {
            HirUnOp::Ref | HirUnOp::MutRef | HirUnOp::Deref => written_recv_ty(hir, *operand, depth - 1u32),
            _ => none,
        },
        HirExprKind::Local(lid) => {
            for i in 0usize..hir.stmts.len() {
                let HirStmtKind::Let { pat, ascribed_ty, init, .. } = &hir.stmts[i].kind else { continue; };
                if (pat.index() as usize) >= hir.pats.len() { continue; }
                let HirPatKind::Binding { local, .. } = &hir.pats[pat.index() as usize].kind else { continue; };
                if local.index() != lid.index() { continue; }
                if let Option::Some(a) = ascribed_ty {
                    let w = peel_ref_ty(hir, *a);
                    if ty_is_known(hir, w) { return w; }
                }
                return written_recv_ty(hir, *init, depth - 1u32);
            }
            none
        }
        HirExprKind::Index { base, .. } => {
            let bt = written_recv_ty(hir, *base, depth - 1u32);
            if !ty_is_known(hir, bt) { return none; }
            match hir.ty(bt) {
                HirType::Slice(el) => peel_ref_ty(hir, *el),
                HirType::Array { elem, .. } => peel_ref_ty(hir, *elem),
                HirType::Adt { item, args } => if (item.index() as usize) < hir.items.len() && args.len() > 0usize && is_std_vec(&hir.item(*item).name) {
                    peel_ref_ty(hir, args[0usize])
                } else {
                    none
                },
                _ => none,
            }
        }
        _ => none,
    }
}

/// Whether `e` is, or is a `let` of, what a `Vec::` or `String::` function returned.
fn from_vec_ctor(hir: &HirArena, e: HirExprId, depth: u32) -> bool with Alloc
    decreases depth
{
    if depth == 0u32 || (e.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(e).kind {
        HirExprKind::Unary { op, operand, .. } => match *op {
            HirUnOp::Ref | HirUnOp::MutRef | HirUnOp::Deref => from_vec_ctor(hir, *operand, depth - 1u32),
            _ => false,
        },
        HirExprKind::Local(lid) => match let_init_of(hir, *lid) {
            Option::Some(init) => from_vec_ctor(hir, init, depth - 1u32),
            Option::None => false,
        },
        HirExprKind::CallValue { callee_expr, .. } => {
            if (callee_expr.index() as usize) >= hir.exprs.len() { return false; }
            let HirExprKind::Field { field_name: Option::Some(nm), .. } = &hir.expr(*callee_expr).kind else { return false; };
            let mut full = String::new();
            format_name_core(nm, &mut full);
            full.as_str().starts_with("Vec::") || full.as_str().starts_with("String::")
        }
        _ => false,
    }
}

/// The initializer of the `let` that binds `local` alone.
pub fn let_init_of(hir: &HirArena, local: HirLocalId) -> Option<HirExprId> {
    match let_of(hir, local) {
        Option::Some((_, init)) => Option::Some(init),
        Option::None => Option::None,
    }
}

/// The written or inferred type and the initializer of the `let` that binds `local` alone.
fn let_of(hir: &HirArena, local: HirLocalId) -> Option<(Option<HirTyId>, HirExprId)> {
    for i in 0usize..hir.stmts.len() {
        let HirStmtKind::Let { pat, ascribed_ty, init, .. } = &hir.stmts[i].kind else { continue; };
        if (pat.index() as usize) >= hir.pats.len() { continue; }
        let HirPatKind::Binding { local: l, .. } = &hir.pats[pat.index() as usize].kind else { continue; };
        if l.index() == local.index() {
            let t = match ascribed_ty {
                Option::Some(t) => Option::Some(*t),
                Option::None => Option::None,
            };
            return Option::Some((t, *init));
        }
    }
    Option::None
}

/// Whether the type item `name` is `path`: an imported type's stub is named by the path it was
/// imported by, and `pcc_cli` lets only the toolchain's own `std` and `lang` answer to those heads.
/// The end of the name is not enough: `MyHashMap` or a dependency's `Vec` is not std's.
fn is_std_type(name: &Name, path: &str) -> bool with Alloc {
    let mut full = String::new();
    format_name_core(name, &mut full);
    full.as_str() == path
}

fn is_std_vec(name: &Name) -> bool with Alloc {
    is_std_type(name, "std::alloc::vec::Vec")
}

fn is_std_collection(name: &Name) -> bool with Alloc {
    is_std_vec(name) || is_std_type(name, "std::alloc::string::String")
        || is_std_type(name, "std::alloc::hashmap::HashMap")
}

/// The method names a spec reads as `std`'s own, whatever the receiver.
fn spec_reads_by_name(ms: &str) -> bool {
    ms == "len" || ms == "is_empty" || ms == "view" || ms == "as_slice" || ms == "index_at"
        || ms == "cast_unsigned" || ms == "cast_signed" || ms == "push" || ms == "set" || ms == "swap"
        || ms == "append" || ms == "subrange"
}

/// Whether the method `ms` on `base` in a spec may be one of the program's own, which is not the
/// `std` method of its name.
fn spec_method_may_be_own(hir: &HirArena, base: HirExprId, ms: &str, depth: u32) -> bool with Alloc
    decreases depth
{
    if depth > 0u32 && spec_is_std_seq_result(hir, base, depth - 1u32) { return false; }
    for i in 0usize..hir.std_results.len() { if hir.std_results[i].index() == base.index() { return false; } }
    let rt = spec_recv_ty(hir, base, 8u32);
    if ty_is_known(hir, rt) {
        match hir.ty(rt) {
            HirType::Adt { item, .. } => {
                if (item.index() as usize) < hir.items.len() {
                    let mut nm = String::new();
                    format_name_core(&hir.item(*item).name, &mut nm);
                    if nm.as_str().starts_with("std::") || nm.as_str().starts_with("lang::") { return false; }
                }
            }
            HirType::Int(_) | HirType::Bool | HirType::Char | HirType::Str | HirType::Slice(_) | HirType::Array { .. } => {
                return trait_impl_gives(hir, Option::Some(rt), ms);
            }
            _ => {}
        }
    }
    names_contain(&hir.own_methods, ms)
}

/// Whether `e` is what `std`'s or `lang`'s sequence functions return: a `Seq::` path call, or a
/// sequence method (`view`, `push`, ..) that is read as `std`'s. Such a call has no recorded type.
fn spec_is_std_seq_result(hir: &HirArena, e: HirExprId, depth: u32) -> bool with Alloc
    decreases depth
{
    if (e.index() as usize) >= hir.exprs.len() { return false; }
    let HirExprKind::CallValue { callee_expr, args: _ } = &hir.expr(e).kind else { return false; };
    if (callee_expr.index() as usize) >= hir.exprs.len() { return false; }
    let HirExprKind::Field { base, field_name: Option::Some(n), .. } = &hir.expr(*callee_expr).kind else { return false; };
    let mut ms = String::new();
    format_name_core(n, &mut ms);
    let s = ms.as_str();
    if (base.index() as usize) < hir.exprs.len() {
        if let HirExprKind::TupleLit(es) = &hir.expr(*base).kind {
            // `pcc_cli` refuses a bare `Seq` that a `use` may give another meaning.
            if es.len() == 0usize { return s.starts_with("Seq::") || s.starts_with("lang::seq::Seq::"); }
        }
    }
    (s == "view" || s == "as_slice" || s == "subrange" || s == "push" || s == "set" || s == "swap" || s == "append")
        && !spec_method_may_be_own(hir, *base, s, depth)
}

/// `written_recv_ty`, also following `old(..)` and fields, whose types specs may leave unrecorded.
fn spec_recv_ty(hir: &HirArena, e: HirExprId, depth: u32) -> HirTyId with Alloc
    decreases depth
{
    let none = HirTyId(u32::MAX);
    if depth == 0u32 || (e.index() as usize) >= hir.exprs.len() { return none; }
    let t = written_recv_ty(hir, e, 8u32);
    if ty_is_known(hir, t) { return t; }
    match &hir.expr(e).kind {
        HirExprKind::Old(lid) => {
            if (lid.index() as usize) < hir.locals.len() { peel_ref_ty(hir, hir.local(*lid).ty) } else { none }
        }
        HirExprKind::Local(lid) => match let_of(hir, *lid) {
            Option::Some((_, init)) => spec_recv_ty(hir, init, depth - 1u32),
            Option::None => none,
        },
        HirExprKind::Field { base, field_name: Option::Some(f), .. } => {
            let bt = spec_recv_ty(hir, *base, depth - 1u32);
            if !ty_is_known(hir, bt) { return none; }
            if let HirType::Tuple(ts) = hir.ty(bt) {
                let mut k = String::new();
                format_name_core(f, &mut k);
                for i in 0usize..ts.len() {
                    let mut at = String::new();
                    push_u64_dec_core(&mut at, i as u64);
                    if at.as_str() == k.as_str() { return spec_tuple_elem_ty(hir, *base, i, depth - 1u32); }
                }
                return none;
            }
            let HirType::Adt { item, .. } = hir.ty(bt) else { return none; };
            if (item.index() as usize) >= hir.items.len() { return none; }
            let HirItemKind::Struct { fields, .. } = &hir.item(*item).kind else { return none; };
            let mut want = String::new();
            format_name_core(f, &mut want);
            for i in 0usize..fields.len() {
                if (fields[i].index() as usize) >= hir.fields.len() { continue; }
                let Option::Some(n) = &hir.field(fields[i]).name else { continue; };
                let mut have = String::new();
                format_name_core(n, &mut have);
                if have.as_str() == want.as_str() { return peel_ref_ty(hir, hir.field(fields[i]).ty); }
            }
            none
        }
        HirExprKind::Field { base, field_index, field_name: Option::None, .. } => {
            spec_tuple_elem_ty(hir, *base, *field_index, depth - 1u32)
        }
        HirExprKind::CallValue { callee_expr, args: _ } => {
            let Option::Some((base, s)) = spec_method_call(hir, *callee_expr) else { return none; };
            if s.as_str() != "index_at" || spec_method_may_be_own(hir, base, s.as_str(), depth - 1u32) { return none; }
            spec_seq_elem_ty(hir, base, depth - 1u32)
        }
        _ => none,
    }
}

/// The type of element `k` of the tuple `e`. The front end may leave the elements of an inferred
/// tuple unknown, so this also follows `let`s and the declared result of a called function.
fn spec_tuple_elem_ty(hir: &HirArena, e: HirExprId, k: usize, depth: u32) -> HirTyId with Alloc
    decreases depth
{
    let none = HirTyId(u32::MAX);
    if depth == 0u32 || (e.index() as usize) >= hir.exprs.len() { return none; }
    let el = tuple_elem_of(hir, spec_recv_ty(hir, e, depth - 1u32), k);
    if ty_is_known(hir, el) { return el; }
    match &hir.expr(e).kind {
        HirExprKind::Local(lid) => {
            let Option::Some((ascribed, init)) = let_of(hir, *lid) else { return none; };
            if let Option::Some(a) = ascribed {
                let el = tuple_elem_of(hir, peel_ref_ty(hir, a), k);
                if ty_is_known(hir, el) { return el; }
            }
            spec_tuple_elem_ty(hir, init, k, depth - 1u32)
        }
        HirExprKind::Call { callee, .. } => {
            if (callee.index() as usize) >= hir.items.len() { return none; }
            let HirItemKind::Fn { ret_parts, ret_ty, .. } = &hir.item(*callee).kind else { return none; };
            if ret_parts.len() > 1usize { return none; }
            tuple_elem_of(hir, peel_ref_ty(hir, *ret_ty), k)
        }
        _ => none,
    }
}

fn tuple_elem_of(hir: &HirArena, t: HirTyId, k: usize) -> HirTyId {
    if !ty_is_known(hir, t) { return HirTyId(u32::MAX); }
    match hir.ty(t) {
        HirType::Tuple(ts) => if k < ts.len() { peel_ref_ty(hir, ts[k]) } else { HirTyId(u32::MAX) },
        _ => HirTyId(u32::MAX),
    }
}

/// The receiver and name of the method `callee` calls.
fn spec_method_call(hir: &HirArena, callee: HirExprId) -> Option<(HirExprId, String)> with Alloc {
    if (callee.index() as usize) >= hir.exprs.len() { return Option::None; }
    let HirExprKind::Field { base, field_name: Option::Some(n), .. } = &hir.expr(callee).kind else { return Option::None; };
    let mut ms = String::new();
    format_name_core(n, &mut ms);
    Option::Some((*base, ms))
}

/// The element type of `e` when it is a `std` vector, sequence, slice or array, or what `view`,
/// `as_slice` or `subrange` of one returns.
fn spec_seq_elem_ty(hir: &HirArena, e: HirExprId, depth: u32) -> HirTyId with Alloc
    decreases depth
{
    let none = HirTyId(u32::MAX);
    if depth == 0u32 || (e.index() as usize) >= hir.exprs.len() { return none; }
    let t = spec_recv_ty(hir, e, depth - 1u32);
    if ty_is_known(hir, t) {
        match hir.ty(t) {
            HirType::Slice(el) => return peel_ref_ty(hir, *el),
            HirType::Array { elem, .. } => return peel_ref_ty(hir, *elem),
            HirType::Adt { item, args } => {
                if args.len() == 0usize || (item.index() as usize) >= hir.items.len() { return none; }
                let mut nm = String::new();
                format_name_core(&hir.item(*item).name, &mut nm);
                if nm.as_str() != "std::alloc::vec::Vec" && nm.as_str() != "lang::seq::Seq" { return none; }
                return peel_ref_ty(hir, args[0usize]);
            }
            _ => return none,
        }
    }
    let HirExprKind::CallValue { callee_expr, args: _ } = &hir.expr(e).kind else { return none; };
    let Option::Some((base, s)) = spec_method_call(hir, *callee_expr) else { return none; };
    if (s.as_str() != "view" && s.as_str() != "as_slice" && s.as_str() != "subrange")
        || spec_method_may_be_own(hir, base, s.as_str(), depth - 1u32)
    {
        return none;
    }
    spec_seq_elem_ty(hir, base, depth - 1u32)
}

/// Whether the method `ms` on the receiver `base` is known not to change it.
fn method_only_reads(hir: &HirArena, base: HirExprId, ms: &str) -> bool with Alloc {
    // Some trait or impl of this unit declares a `&mut self` method of the name.
    if names_contain(&hir.mut_methods, ms) {
        return false;
    }
    if ms == "clone" || ms == "copy" || ms == "eq" || ms == "ne" || ms == "cmp" || ms == "partial_cmp"
        || ms == "hash" || ms == "lt" || ms == "le" || ms == "gt" || ms == "ge"
    {
        return true;
    }
    if (base.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let t = peel_ref_ty(hir, hir.expr(base).ty);
    if (t.index() as usize) >= hir.types.len() {
        return false;
    }
    let std_recv = match hir.ty(t) {
        HirType::Str | HirType::Slice(_) | HirType::Array { .. } | HirType::Int(_) | HirType::Bool | HirType::Char => true,
        HirType::Adt { item, .. } => {
            if (item.index() as usize) < hir.items.len() {
                let nm = &hir.item(*item).name;
                // An imported enum's stub is named `Option` or `Result` alone.
                is_std_collection(nm) || is_std_type(nm, "std::alloc::box::Box")
                    || is_std_type(nm, "Option") || is_std_type(nm, "lang::option::Option")
                    || is_std_type(nm, "Result") || is_std_type(nm, "lang::result::Result")
            } else {
                false
            }
        }
        _ => false,
    };
    if !std_recv {
        return false;
    }
    ms == "len" || ms == "is_empty" || ms == "get" || ms == "contains" || ms == "contains_key"
        || ms == "as_bytes" || ms == "as_str" || ms == "as_slice" || ms == "iter" || ms == "first"
        || ms == "last" || ms == "starts_with" || ms == "ends_with" || ms == "is_some" || ms == "is_none"
        || ms == "is_ok" || ms == "is_err" || ms == "capacity" || ms == "to_vec" || ms == "to_string"
        || ms == "to_owned" || ms == "rem_euclid" || ms == "div_euclid" || ms == "count_ones"
        || ms == "leading_zeros" || ms == "trailing_zeros" || ms == "pow" || ms == "min" || ms == "max"
        || ms == "abs" || ms.starts_with("checked_") || ms.starts_with("wrapping_")
        || ms.starts_with("saturating_") || ms.starts_with("cast_") || ms.starts_with("is_ascii_")
}


/// A call of a function item.
/// The executable arguments of a direct call, evaluated, with the positions the callee takes by
/// `&mut` and the ghost arguments. `None` where the arguments diverge.
fn elab_call_args(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    args: &Vec<(HirExprId, bool)>,
    callee_exec_is_mut: &Vec<bool>,
    callee_exec_by_value: &Vec<bool>,
    is_direct_exec_fn: bool,
    callee: Option<HirItemId>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> Option<(Vec<HirExprId>, Vec<CoreOpndX>, Vec<usize>, Vec<(usize, CoreExpr)>)> with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("call to an unknown function", span);
        return Option::None;
    }
    let mut arg_ids: Vec<HirExprId> = Vec::with_capacity(args.len());
    let mut copy: Vec<bool> = Vec::with_capacity(args.len());
    let mut direct_mut: Vec<usize> = Vec::new();
    let mut ghost_call_es: Vec<(usize, CoreExpr)> = Vec::new();
    for i in 0usize..args.len() {
        let (arg_id, is_ghost_arg) = args[i];
        if (arg_id.index() as usize) < hir.exprs.len() {
            let arg_e = hir.expr(arg_id);
            let arg_lin = if hir.is_ty_linear(arg_e.ty) { Linearity::Linear } else { Linearity::Discardable };
            let arg_mode = if is_ghost_arg { HirMode::Ghost } else { arg_e.mode };
            if classify_erasure(arg_mode, arg_lin) != ErasureKind::EraseGhost {
                let exec_idx = arg_ids.len();
                let is_direct_mp = is_direct_exec_fn && exec_idx < callee_exec_is_mut.len() && callee_exec_is_mut[exec_idx];
                let mut eval_id = arg_id;
                if is_direct_mp {
                    if let HirExprKind::Unary { op: HirUnOp::MutRef, operand, .. } = &arg_e.kind {
                        eval_id = *operand;
                    }
                    direct_mut.push(exec_idx);
                }
                let by_value = if exec_idx < callee_exec_by_value.len() {
                    callee_exec_by_value[exec_idx]
                } else {
                    passes_by_value(hir, arg_e.ty)
                };
                arg_ids.push(eval_id);
                copy.push(by_value && !is_direct_mp);
            } else {
                let ge = lower_spec_expr_with_sink(hir, arg_id, &builder.env, &mut builder.spec_sink);
                // A ghost parameter of an executable function is a word.
                let want = match callee {
                    Option::Some(c) => spec_param_kind(hir, c, i, args.len()),
                    Option::None => Option::None,
                };
                let ge = spec_as_word(hir, arg_id, ge);
                owe_here(builder);
                ghost_call_es.push((i, spec_retype(hir, arg_id, ge, want)));
            }
        }
    }
    let mark = builder.write_log.len();
    let mut vals = elab_args(hir, builder, &arg_ids, &copy, loops, span.copy(), fuel - 1u32);
    if builder.is_cur_sealed() {
        return Option::None;
    }
    // An argument whose local the arguments wrote may have been read before the write. The
    // callee's contract is about its value at the call, so the old reading becomes an unknown.
    // Operands cannot tell: each block numbers its parameters anew.
    for k in 0usize..arg_ids.len() {
        if k >= vals.len() { break; }
        let Option::Some(root) = root_local(hir, builder, arg_ids[k]) else { continue; };
        if !written_since(builder, mark, root) { continue; }
        if let Option::Some(ty) = cur_block_opnd_ty(builder, &vals[k]) {
            vals[k] = emit_mut_havoc(builder, vals[k].clone(), ty, false, span.copy());
        } else {
            report_unsupported("an argument is written while the call's arguments run", span.copy());
        }
    }
    Option::Some((arg_ids, vals, direct_mut, ghost_call_es))
}

/// Emits a direct call and copies the `&mut` results back into their places. `since` is the write
/// log's length before the arguments ran. The flag says whether there were any.
fn emit_direct_call(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    callee_ref: Callee,
    arg_ids: &Vec<HirExprId>,
    vals: Vec<CoreOpndX>,
    direct_mut: &Vec<usize>,
    ghost_call_es: &Vec<(usize, CoreExpr)>,
    call_out_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    since: usize,
    span: SourceSpan,
    fuel: u32,
) -> (CoreOpndX, bool) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("call to an unknown function", span);
        return (Opnd::Lit(Val::Unit), true);
    }
    let mut direct_mut_args: Vec<(HirExprId, TyIx)> = Vec::new();
    for m in 0usize..direct_mut.len() {
        let k = direct_mut[m];
        if k < arg_ids.len() {
            let eid = arg_ids[k];
            let aty = match cur_block_opnd_ty(builder, &vals[k]) {
                Option::Some(t) => t,
                Option::None => lower_or_unit_ty(hir, builder, hir.expr(eid).ty, HirMode::Exec),
            };
            direct_mut_args.push((eid, aty));
        }
    }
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
    let outs = builder.emit_call(callee_ref, vals, call_out_tys, span.copy());
    if direct_mut_args.is_empty() {
        return (outs[0usize].clone(), false);
    }
    // Copy the `&mut` results back into their places, keeping the other results across it.
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let mut held: Vec<Option<HirLocalId>> = Vec::new();
    for k in 0usize..outs.len() {
        held.push(hold_opnd(builder, &outs[k], word_ty));
    }
    for mi in 0usize..direct_mut_args.len() {
        if 1usize + mi < outs.len() {
            let v = release_opnd(builder, held[1usize + mi], outs[1usize + mi].clone());
            // A later argument or an earlier copy-back may have changed what the place's index reads.
            if index_inputs_written(hir, builder, direct_mut_args[mi].0, since) {
                report_unsupported("an index of a place passed by `&mut` changes before it is written back", span.copy());
            }
            assign_lvalue_place(hir, builder, direct_mut_args[mi].0, v, loops, true, fuel - 1u32, span.copy());
        }
    }
    (release_opnd(builder, held[0usize], outs[0usize].clone()), true)
}

/// A call to a function of another file of the run: a direct call, whose contract the walk
/// takes from that file's program.
fn lower_linked_call(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    linked: &LinkedCallee,
    args: &Vec<(HirExprId, bool)>,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("call to an unknown function", span);
        return Opnd::Lit(Val::Unit);
    }
    let since = builder.write_log.len();
    let Option::Some((arg_ids, vals, direct_mut, ghost_call_es)) =
        elab_call_args(hir, builder, args, &linked.is_mut, &linked.by_value, true, Option::None, loops, span.copy(), fuel - 1u32)
    else {
        return Opnd::Lit(Val::Unit);
    };
    if arg_ids.len() != linked.is_mut.len() {
        report_unsupported("a call whose arguments do not match the function it names", span);
        return Opnd::Lit(Val::Unit);
    }
    let fid = FunId::from_raw(linked.fid);
    ensure_tree_sorted(&mut builder.names.fun_paths);
    let _ = builder.names.register_fun(fid, linked.path.clone());
    let (out, _) = emit_direct_call(hir, builder, Callee::Direct(fid), &arg_ids, vals, &direct_mut, &ghost_call_es, res_ty, loops, since, span, fuel - 1u32);
    out
}

/// Links the calls between the files of a `--file` run, `hirs[i]` being file `i`. `sites` names
/// each file's functions: the id callers resolve them to, the file's index and the byte offset of
/// the name. A call that names a function of no such file is marked, so no name binds it.
pub fn link_file_calls(hirs: &mut Vec<HirArena>, sites: &Vec<(DefId, usize, u32)>) with Alloc {
    let mut linked: Vec<Vec<(HirExprId, LinkedCallee)>> = Vec::new();
    let mut foreign: Vec<Vec<u64>> = Vec::new();
    for i in 0usize..hirs.len() {
        let mut mine: Vec<(HirExprId, LinkedCallee)> = Vec::new();
        let mut names: Vec<u64> = Vec::new();
        for c in 0usize..hirs[i].cross_calls.len() {
            let (e, def) = hirs[i].cross_calls[c];
            if (e.index() as usize) >= hirs[i].exprs.len() { continue; }
            let mut site: Option<(usize, u32)> = Option::None;
            for k in 0usize..sites.len() {
                if sites[k].0 == def && sites[k].1 < hirs.len() { site = Option::Some((sites[k].1, sites[k].2)); break; }
            }
            let Option::Some((j, lo)) = site else {
                if let HirExprKind::CallValue { callee_expr, .. } = &hirs[i].expr(e).kind {
                    if (callee_expr.index() as usize) < hirs[i].exprs.len() {
                        if let HirExprKind::Field { field_name: Option::Some(nm), .. } = &hirs[i].expr(*callee_expr).kind {
                            names.push(hash_name_u64(nm));
                        }
                    }
                }
                continue;
            };
            // Two files of one content would share their `FunId`s.
            if j == i || hirs[i].expr(e).mode != HirMode::Exec || hirs[j].crate_source_hash == hirs[i].crate_source_hash {
                continue;
            }
            let mut found: usize = 0usize;
            let mut item = HirItemId(u32::MAX);
            for k in 0usize..hirs[j].fn_name_sites.len() {
                if hirs[j].fn_name_sites[k].0 == lo { found += 1usize; item = hirs[j].fn_name_sites[k].1; }
            }
            if found != 1usize { continue; }
            if let Option::Some(l) = linked_callee(&hirs[j], item) { mine.push((e, l)); }
        }
        linked.push(mine);
        foreign.push(names);
    }
    for i in 0usize..hirs.len() {
        hirs[i].linked_calls = replace(&mut linked[i], Vec::new());
        hirs[i].foreign_names = replace(&mut foreign[i], Vec::new());
        hirs[i].file_scoped = true;
    }
}

/// How a call to the function `item` is lowered from another file, or `None` when such a call
/// cannot be linked to it.
pub fn linked_callee(hir: &HirArena, item: HirItemId) -> Option<LinkedCallee> with Alloc {
    if (item.index() as usize) >= hir.items.len() { return Option::None; }
    if hir.item(item).generics.len() != 0usize { return Option::None; }
    let HirItemKind::Fn { mode, is_asm, params, body, .. } = &hir.item(item).kind else { return Option::None; };
    if *mode != HirMode::Exec || *is_asm || body.is_none() { return Option::None; }
    if item_has_ext_op_attr(hir, item) || item_is_extern_abi(hir, item) {
        return Option::None;
    }
    let mut is_mut: Vec<bool> = Vec::new();
    let mut by_value: Vec<bool> = Vec::new();
    for pi in 0usize..params.len() {
        let pid = params[pi];
        if (pid.index() as usize) >= hir.locals.len() { return Option::None; }
        let loc = hir.local(pid);
        if (loc.ty.index() as usize) >= hir.types.len() { return Option::None; }
        let plin = if hir.is_ty_linear(loc.ty) { Linearity::Linear } else { Linearity::Discardable };
        if classify_erasure(loc.mode, plin) != ErasureKind::EraseGhost {
            is_mut.push(hir.ty(loc.ty).is_mut_ref());
            by_value.push(passes_by_value(hir, loc.ty));
        }
    }
    Option::Some(LinkedCallee {
        fid: fun_id_for_hir_item(hir, item).raw(),
        path: format_item_path_core(hir, item),
        is_mut,
        by_value,
    })
}

fn lower_call(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    callee: HirItemId,
    args: &Vec<(HirExprId, bool)>,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (callee.index() as usize) >= hir.items.len() {
        report_unsupported("call to an unknown function", span);
        return Opnd::Lit(Val::Unit);
    }
    let is_direct_exec_fn = resolve_ext_op_binding(hir, callee).is_none() && !item_is_extern_abi(hir, callee);
    let mut callee_exec_is_mut: Vec<bool> = Vec::new();
    let mut callee_exec_by_value: Vec<bool> = Vec::new();
    if let HirItemKind::Fn { params: cparams, .. } = &hir.item(callee).kind {
        for pi in 0usize..cparams.len() {
            let pid = cparams[pi];
            if (pid.index() as usize) < hir.locals.len() {
                let loc = hir.local(pid);
                if (loc.ty.index() as usize) < hir.types.len() {
                    let plin = if hir.is_ty_linear(loc.ty) { Linearity::Linear } else { Linearity::Discardable };
                    if classify_erasure(loc.mode, plin) != ErasureKind::EraseGhost {
                        callee_exec_is_mut.push(hir.ty(loc.ty).is_mut_ref());
                        callee_exec_by_value.push(passes_by_value(hir, loc.ty));
                    }
                }
            }
        }
    }
    let since = builder.write_log.len();
    let Option::Some((arg_ids, vals, direct_mut, ghost_call_es)) =
        elab_call_args(hir, builder, args, &callee_exec_is_mut, &callee_exec_by_value, is_direct_exec_fn, Option::Some(callee), loops, span.copy(), fuel)
    else {
        return Opnd::Lit(Val::Unit);
    };
    if let Option::Some(ext_binding) = resolve_ext_op_binding(hir, callee) {
        ensure_tree_sorted(&mut builder.exts);
        let out = builder.emit_ext_op(&ext_binding, vals, res_ty, span.copy());
        let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
        let held = hold_opnd(builder, &out, word_ty);
        havoc_mut_params(hir, builder, callee, args, span);
        return release_opnd(builder, held, out);
    }
    let callee_fid = fun_id_for_hir_item(hir, callee);
    let callee_ref = if item_is_extern_abi(hir, callee) {
        ensure_tree_sorted(&mut builder.names.extern_paths);
        let eid = ExternId::from_raw(callee_fid.raw());
        let mut ext_path = format_item_path_core(hir, callee);
        if let HirItemKind::Fn { parent_impl: Option::Some(imp_id), .. } = &hir.item(callee).kind {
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
        let _ = builder.names.register_fun(callee_fid, format_item_path_core(hir, callee));
        Callee::Direct(callee_fid)
    };
    let call_out_ty = match &hir.item(callee).kind {
        HirItemKind::Fn { ret_ty, .. } => {
            if (*ret_ty).index() < u32::truncate(hir.types.len()) {
                lower_or_unit_ty(hir, builder, *ret_ty, HirMode::Exec)
            } else {
                res_ty
            }
        }
        _ => res_ty,
    };
    let (out, wrote_back) = emit_direct_call(hir, builder, callee_ref, &arg_ids, vals, &direct_mut, &ghost_call_es, call_out_ty, loops, since, span.copy(), fuel);
    if wrote_back {
        return out;
    }
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let held = hold_opnd(builder, &out, word_ty);
    if hir.item(callee).parent_mod.0 == u32::MAX {
        havoc_mut_ref_args(hir, builder, args, span.copy());
    }
    havoc_mut_params(hir, builder, callee, args, span);
    release_opnd(builder, held, out)
}

/// The type a method call dispatches on: the declared type of a local receiver, without references.
fn method_recv_hir_ty(hir: &HirArena, base: HirExprId) -> HirTyId {
    if (base.index() as usize) >= hir.exprs.len() {
        return HirTyId(u32::MAX);
    }
    let rt = match &hir.expr(base).kind {
        HirExprKind::Local(lid) => {
            if (lid.index() as usize) < hir.locals.len() {
                hir.local(*lid).ty
            } else {
                hir.expr(base).ty
            }
        }
        _ => hir.expr(base).ty,
    };
    peel_ref_ty(hir, rt)
}

/// The operator traits of `lang`'s integer and `bool` impls, whose methods are compiler builtins.
fn is_operator_method(ms: &str) -> bool {
    ms == "add" || ms == "sub" || ms == "mul" || ms == "div" || ms == "rem" || ms == "neg" || ms == "not"
        || ms == "bitand" || ms == "bitor" || ms == "bitxor" || ms == "shl" || ms == "shr"
}

/// The `#[prim]` methods of integers, `bool` and `char` that are not lowered elsewhere.  `lang` has
/// no code for them, so they are operations here or errors, never calls.  `None` for other methods.
fn lower_prim_method(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    base: HirExprId,
    ms: &str,
    args: &Vec<(HirExprId, bool)>,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> Option<CoreOpndX> with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return Option::None;
    }
    let shift = ms == "wrapping_shl" || ms == "wrapping_shr";
    let divides = ms == "wrapping_div" || ms == "wrapping_rem";
    let compares = ms == "eq" || ms == "ne";
    let copies = ms == "copy" || ms == "clone";
    let int_only = shift || divides || ms == "wrapping_neg";
    let rt = method_recv_hir_ty(hir, base);
    let mut int_ty: Option<(Sg, W)> = Option::None;
    let mut scalar = false;
    let mut op_ty: Option<OperandTy> = Option::None;
    if (rt.index() as usize) < hir.types.len() {
        match hir.ty(rt) {
            HirType::Int(k) => {
                int_ty = int_kind_to_core(*k);
                scalar = int_ty.is_some();
                op_ty = hir_type_to_operand_ty(hir.ty(rt));
            }
            HirType::Bool | HirType::Char => {
                scalar = true;
                op_ty = hir_type_to_operand_ty(hir.ty(rt));
            }
            _ => {}
        }
    }
    if scalar && is_operator_method(ms) {
        report_unsupported("operator trait methods on primitives are not supported; use the operator", span);
        return Option::Some(Opnd::Lit(Val::Unit));
    }
    // `wrapping_*` exist on integers only, so the name tells even when the receiver's type is not known.
    if !(int_only || (scalar && (compares || copies))) {
        return Option::None;
    }
    let nargs: usize = if shift || divides || compares { 2usize } else { 1usize };
    if args.len() != nargs {
        report_unsupported("wrong number of arguments to a builtin method", span);
        return Option::Some(Opnd::Lit(Val::Unit));
    }
    let lhs_v = if (base.index() as usize) < hir.exprs.len() {
        elab_hir_expr_bounded(hir, builder, base, loops, fuel - 1u32)
    } else {
        Opnd::Lit(Val::Unit)
    };
    if copies {
        return Option::Some(lhs_v);
    }
    let held_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let held = hold_opnd(builder, &lhs_v, held_ty);
    let mut rhs_v: CoreOpndX = Opnd::Lit(Val::Word(W::W64, 0u64));
    if nargs == 2usize {
        let (rhs_id, _) = args[1usize];
        if (rhs_id.index() as usize) < hir.exprs.len() {
            rhs_v = elab_hir_expr_bounded(hir, builder, rhs_id, loops, fuel - 1u32);
        }
    }
    let lhs_v = release_opnd(builder, held, lhs_v);
    if builder.is_cur_sealed() {
        return Option::Some(Opnd::Lit(Val::Unit));
    }
    if compares {
        let Option::Some(oty) = op_ty else {
            report_unsupported("comparison on a value whose type is not known", span);
            return Option::Some(Opnd::Lit(Val::Unit));
        };
        let bop: HirBinOp = if ms == "eq" { HirBinOp::Eq } else { HirBinOp::Ne };
        let Option::Some(resolved) = resolve_hir_binop(bop, &oty, Option::None, span.copy()) else {
            return Option::Some(Opnd::Lit(Val::Unit));
        };
        let mut a = lhs_v;
        let mut b = rhs_v;
        if let CoreOp::Cmp(_, _, w) = resolved.tagged.op {
            let is_bool = match oty { OperandTy::Bool => true, _ => false };
            if !is_bool {
                a = coerce_opnd_to_word_w(builder, a, w, span.copy());
                b = coerce_opnd_to_word_w(builder, b, w, span.copy());
            }
        }
        let bool_ty: TyIx = intern_core_shape(builder, TyShape::Bool);
        ensure_tree_sorted(&mut builder.sites);
        let outs = builder.emit_op(resolved.tagged, Vec::from([a, b]), Vec::from([bool_ty]), span);
        return Option::Some(outs[0usize].clone());
    }
    let w: W = match int_ty {
        Option::Some((_, ww)) => ww,
        Option::None => match opnd_word_width(builder, &lhs_v) {
            Option::Some(ww) => ww,
            Option::None => match builder.ty_builder.types.get(res_ty.index() as usize) {
                Option::Some(TyShape::Word(ww)) => *ww,
                _ => W::W64,
            },
        },
    };
    let signed: Option<bool> = match int_ty {
        Option::Some((Sg::S, _)) => Option::Some(true),
        Option::Some((Sg::U, _)) => Option::Some(false),
        Option::None => Option::None,
    };
    let w_ty = intern_core_shape(builder, TyShape::Word(w));
    let a = coerce_opnd_to_word_w(builder, lhs_v, w, span.copy());
    ensure_tree_sorted(&mut builder.sites);
    if ms == "wrapping_neg" {
        let outs = builder.emit_op(
            tag_structural_op(CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, Sg::U, w))),
            Vec::from([Opnd::Lit(Val::Word(w, 0u64)), a]),
            Vec::from([w_ty]),
            span,
        );
        return Option::Some(outs[0usize].clone());
    }
    let b = coerce_opnd_to_word_w(builder, rhs_v, w, span.copy());
    ensure_tree_sorted(&mut builder.sites);
    if shift {
        let sg = match signed {
            Option::Some(true) => Sg::S,
            Option::Some(false) => Sg::U,
            Option::None => {
                if ms == "wrapping_shr" {
                    report_unsupported("`wrapping_shr` on a value whose signedness is not known", span);
                    return Option::Some(Opnd::Lit(Val::Unit));
                }
                Sg::U
            }
        };
        let mask: u64 = match w {
            W::W8 => 7u64,
            W::W16 => 15u64,
            W::W32 => 31u64,
            W::W64 => 63u64,
        };
        let amt = builder.emit_op(
            tag_structural_op(CoreOp::Wrap(Bin::And, w, PrimKey::Bitwise(Bin::And, w))),
            Vec::from([b, Opnd::Lit(Val::Word(w, mask))]),
            Vec::from([w_ty]),
            span.copy(),
        );
        ensure_tree_sorted(&mut builder.sites);
        let bin: Bin = if ms == "wrapping_shl" { Bin::Shl } else { Bin::Shr };
        let outs = builder.emit_op(
            tag_structural_op(CoreOp::Wrap(bin, w, PrimKey::ArithWrap(bin, sg, w))),
            Vec::from([a, amt[0usize].clone()]),
            Vec::from([w_ty]),
            span,
        );
        return Option::Some(outs[0usize].clone());
    }
    let Option::Some(is_signed) = signed else {
        report_unsupported("wrapping division of a value whose signedness is not known", span);
        return Option::Some(Opnd::Lit(Val::Unit));
    };
    let Option::Some(oty) = op_ty else {
        return Option::Some(Opnd::Lit(Val::Unit));
    };
    let bop: HirBinOp = if ms == "wrapping_div" { HirBinOp::Div } else { HirBinOp::Rem };
    let Option::Some(resolved) = resolve_hir_binop(bop, &oty, Option::None, span.copy()) else {
        return Option::Some(Opnd::Lit(Val::Unit));
    };
    if !is_signed {
        let outs = builder.emit_op(resolved.tagged, Vec::from([a, b]), Vec::from([w_ty]), span);
        return Option::Some(outs[0usize].clone());
    }
    Option::Some(emit_signed_wrapping_div(builder, ms == "wrapping_div", w, w_ty, resolved.tagged, a, b, span))
}

/// Signed `wrapping_div`/`wrapping_rem`. They differ from `/` and `%` only at a divisor of -1,
/// where `MIN` over it has no checked quotient: divide by 1 there, which leaves the remainder 0,
/// and negate the quotient with wrap-around. A zero divisor still traps in the division.
fn emit_signed_wrapping_div(
    builder: &mut CoreFunBuilder,
    is_div: bool,
    w: W,
    w_ty: TyIx,
    checked: Tagged,
    a: CoreOpndX,
    b: CoreOpndX,
    span: SourceSpan,
) -> CoreOpndX with Alloc {
    let bool_ty = intern_core_shape(builder, TyShape::Bool);
    let minus_one: CoreOpndX = Opnd::Lit(Val::Word(w, spec_width_max(w)));
    let one: CoreOpndX = Opnd::Lit(Val::Word(w, 1u64));
    ensure_tree_sorted(&mut builder.sites);
    let by_minus_one = builder.emit_op(tag_structural_op(CoreOp::Cmp(CmpRel::Eq, Sg::S, w)), Vec::from([b.clone(), minus_one]), Vec::from([bool_ty]), span.copy())[0usize].clone();
    let divisor = emit_select(builder, by_minus_one.clone(), one, b, w_ty, span.copy());
    ensure_tree_sorted(&mut builder.sites);
    let out = builder.emit_op(checked, Vec::from([a.clone(), divisor]), Vec::from([w_ty]), span.copy())[0usize].clone();
    if !is_div {
        return out;
    }
    let negated = builder.emit_op(
        tag_structural_op(CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, Sg::U, w))),
        Vec::from([Opnd::Lit(Val::Word(w, 0u64)), a]),
        Vec::from([w_ty]),
        span.copy(),
    )[0usize].clone();
    emit_select(builder, by_minus_one, negated, out, w_ty, span)
}

/// A method call that no function item implements: the receiver (and every `&mut` argument) is
/// forgotten unless the method is known only to read it.
fn lower_unresolved_method(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    base: HirExprId,
    fn_nm: &Name,
    args: &Vec<(HirExprId, bool)>,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("call nested too deeply", span);
        return Opnd::Lit(Val::Unit);
    }
    let mut mname = String::new();
    format_name_core(fn_nm, &mut mname);
    let ms = mname.as_str();
    let mut ids: Vec<HirExprId> = Vec::with_capacity(args.len());
    let mut copy: Vec<bool> = Vec::with_capacity(args.len());
    for i in 0usize..args.len() {
        let (arg_id, is_ghost_arg) = args[i];
        if !is_ghost_arg && (arg_id.index() as usize) < hir.exprs.len() {
            // The receiver (first argument) is borrowed; the others are owned by the callee.
            ids.push(arg_id);
            copy.push(i > 0usize && passes_by_value(hir, hir.expr(arg_id).ty));
        }
    }
    let mark = builder.write_log.len();
    let margs = elab_args(hir, builder, &ids, &copy, loops, span.copy(), fuel - 1u32);
    // The receiver is read before the other arguments run. If one of them writes its local, that
    // value is stale.
    let fresh = root_value(hir, builder, base).is_some() && match root_local(hir, builder, base) {
        Option::Some(root) => !written_since(builder, mark, root),
        Option::None => false,
    };
    if builder.is_cur_sealed() {
        return Opnd::Lit(Val::Unit);
    }
    let mut recv_ext_path = String::new();
    if (base.index() as usize) < hir.exprs.len() {
        let mut rt = match &hir.expr(base).kind {
            HirExprKind::Local(lid) => {
                if (lid.index() as usize) < hir.locals.len() {
                    hir.local(*lid).ty
                } else {
                    hir.expr(base).ty
                }
            }
            _ => hir.expr(base).ty,
        };
        rt = peel_ref_ty(hir, rt);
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
    let is_clone = ms == "clone";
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
    let was: Option<CoreOpndX> = if fresh && margs.len() > 0usize { Option::Some(margs[0usize].clone()) } else { Option::None };
    let outs = builder.emit_call(Callee::Extern(eid), margs, Vec::from([call_ret_ty]), span.copy());
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let held = hold_opnd(builder, &outs[0usize], word_ty);
    // Static methods (`Type::f`) and path calls, whose base is `()`, have no receiver.
    let path_call = (base.index() as usize) < hir.exprs.len()
        && match &hir.expr(base).kind {
            HirExprKind::TupleLit(es) => es.len() == 0usize,
            _ => false,
        };
    let has_receiver = !path_call && !ms.contains_str("::") && args.len() >= 1usize;
    if has_receiver && !method_only_reads(hir, base, ms) {
        let keeps_len = ms == "update" || ms == "swap";
        havoc_receiver(hir, builder, base, &was, keeps_len, span.copy(), fuel - 1u32);
    }
    for i in 0usize..args.len() {
        let (arg_id, is_ghost_arg) = args[i];
        if (i > 0usize || !has_receiver) && !is_ghost_arg {
            havoc_if_passed_mut(hir, builder, arg_id, span.copy());
        }
    }
    release_opnd(builder, held, outs[0usize].clone())
}

// --- Dereferencing. ---

/// Whether some `impl` outside `std` and `lang` writes a `deref`.
fn has_user_deref(hir: &HirArena) -> bool with Alloc {
    for i in 0usize..hir.trait_impl_methods.len() {
        if hir.trait_impl_methods[i].1.as_str() == "deref" {
            let p = format_item_path_core(hir, hir.trait_impl_methods[i].0);
            if !p.as_str().starts_with("std::") && !p.as_str().starts_with("lang::") {
                return true;
            }
        }
    }
    false
}

/// Refuse `*operand` where it may call a user-written `deref`. Lowering takes
/// `*` as the value itself, which is right for a reference, a raw pointer and the
/// `std`/`lang` types; a user impl would be skipped, with its recursion. Some
/// pattern bindings are typed without their `&`, so a unit with no such impl is
/// left alone.
pub(crate) fn refuse_user_deref(hir: &HirArena, operand: HirExprId, span: &SourceSpan) with Diag + Alloc {
    if (operand.index() as usize) >= hir.exprs.len() {
        return;
    }
    let t = hir.expr(operand).ty;
    if (t.index() as usize) >= hir.types.len() {
        return;
    }
    let modelled = match hir.ty(t) {
        HirType::Ref { .. } | HirType::MutRef(_) | HirType::RawPtr { .. } => true,
        HirType::Adt { item, .. } => {
            let p = format_item_path_core(hir, *item);
            p.as_str().starts_with("std::") || p.as_str().starts_with("lang::")
        }
        _ => false,
    };
    if !modelled && has_user_deref(hir) {
        report_unsupported("`*` on a value that is not a reference (a user-written `Deref` impl)", span.copy());
    }
}

// --- Indexing and slicing. ---

/// Whether `base[..]` calls a user-written `index` method instead of indexing elements.
fn indexes_by_user_method(hir: &HirArena, base: HirExprId) -> bool with Alloc {
    if (base.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let t = peel_ref_ty(hir, hir.expr(base).ty);
    if (t.index() as usize) >= hir.types.len() {
        return false;
    }
    let HirType::Adt { item, .. } = hir.ty(t) else {
        return false;
    };
    if (item.index() as usize) >= hir.items.len() {
        return false;
    }
    let p = format_item_path_core(hir, *item);
    if p.as_str().starts_with("std::") || p.as_str().starts_with("lang::") {
        return false;
    }
    match &hir.item(*item).kind {
        HirItemKind::Struct { fields, .. } => fields.len() > 0usize,
        HirItemKind::Enum { .. } => true,
        _ => false,
    }
}

fn lower_index(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    base: HirExprId,
    index: HirExprId,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("index nested too deeply", span);
        return Opnd::Lit(Val::Unit);
    }
    // `base[lo..hi]` is a sub-slice, not an element.
    if (index.index() as usize) < hir.exprs.len() {
        if let HirExprKind::Slice { base: dummy, lo, hi, inclusive } = &hir.expr(index).kind {
            if (dummy.index() as usize) < hir.exprs.len() {
                if let HirExprKind::LitBool(_) = &hir.expr(*dummy).kind {
                    return lower_slice(hir, builder, base, *lo, *hi, *inclusive, res_ty, loops, span, fuel - 1u32);
                }
            }
        }
    }
    if indexes_by_user_method(hir, base) {
        report_unsupported("indexing through a user-defined `Index` impl", span.copy());
    }
    let base_v = elab_or_unit(hir, builder, base, loops, fuel - 1u32);
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let held = hold_opnd(builder, &base_v, word_ty);
    let idx_v = elab_or_unit(hir, builder, index, loops, fuel - 1u32);
    let base_v = release_opnd(builder, held, base_v);
    let idx_out_ty = match cur_block_opnd_ty(builder, &base_v) {
        Option::Some(btix) => match builder.ty_builder.types.get(btix.index() as usize) {
            Option::Some(TyShape::Slice(el)) | Option::Some(TyShape::Arr(el, _)) => *el,
            _ => res_ty,
        },
        Option::None => res_ty,
    };
    emit1(builder, tag_structural_op(CoreOp::Index), Vec::from([base_v, idx_v]), idx_out_ty, span)
}

fn lower_slice(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    base: HirExprId,
    lo: Option<HirExprId>,
    hi: Option<HirExprId>,
    inclusive: bool,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (base.index() as usize) >= hir.exprs.len() {
        report_unsupported("slice nested too deeply", span);
        return Opnd::Lit(Val::Unit);
    }
    if let HirExprKind::LitBool(_) = &hir.expr(base).kind {
        report_unsupported("a range used as a value", span);
        return Opnd::Lit(Val::Unit);
    }
    if indexes_by_user_method(hir, base) {
        report_unsupported("slicing through a user-defined `Index` impl", span.copy());
    }
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let base_v = elab_or_unit(hir, builder, base, loops, fuel - 1u32);
    let held_base = hold_opnd(builder, &base_v, word_ty);
    let lo_v = match lo {
        Option::Some(l) => elab_or_unit(hir, builder, l, loops, fuel - 1u32),
        Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
    };
    let held_lo = hold_opnd(builder, &lo_v, word_ty);
    let hi_v = match hi {
        Option::Some(h) => {
            let mut v = elab_or_unit(hir, builder, h, loops, fuel - 1u32);
            if inclusive {
                if let Option::Some(resolved) = resolve_hir_binop(HirBinOp::Add, &OperandTy::U64, Option::None, span.copy()) {
                    let one: CoreOpndX = Opnd::Lit(Val::Word(W::W64, 1u64));
                    let wv = coerce_opnd_to_word_w(builder, v, W::W64, span.copy());
                    v = emit1(builder, resolved.tagged, Vec::from([wv, one]), word_ty, span.copy());
                }
            }
            v
        }
        Option::None => {
            let b = held_value(builder, held_base, &base_v);
            emit1(builder, tag_structural_op(CoreOp::Len), Vec::from([b]), word_ty, span.copy())
        }
    };
    let lo_v = release_opnd(builder, held_lo, lo_v);
    let base_v = release_opnd(builder, held_base, base_v);
    // The result is a slice of the base's elements (the HIR type of `base[lo..hi]` may name the
    // element type).
    let out_ty = match cur_block_opnd_ty(builder, &base_v) {
        Option::Some(btix) => match builder.ty_builder.types.get(btix.index() as usize) {
            Option::Some(TyShape::Slice(el)) | Option::Some(TyShape::Arr(el, _)) => {
                let elem = *el;
                intern_core_shape(builder, TyShape::Slice(elem))
            }
            _ => res_ty,
        },
        Option::None => res_ty,
    };
    emit1(builder, tag_structural_op(CoreOp::SubSlice), Vec::from([base_v, lo_v, hi_v]), out_ty, span)
}

// --- Scope exits and `defer`. ---

/// Runs the deferred blocks registered since `down_to`, innermost first.  `value` (a result
/// leaving the scope, from `src`) keeps the value it had before they ran.
fn run_defers(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    down_to: usize,
    value: CoreOpndX,
    src: Option<HirExprId>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if builder.defers.len() <= down_to || builder.is_cur_sealed() {
        return value;
    }
    if fuel == 0u32 {
        report_unsupported("`defer` nested too deeply", span);
        return value;
    }
    let value = match src {
        Option::Some(s) => {
            if (s.index() as usize) < hir.exprs.len() {
                copy_for_new_owner(hir, builder, value, Option::Some(s), hir.expr(s).ty, span.copy())
            } else {
                value
            }
        }
        Option::None => value,
    };
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let held = hold_opnd(builder, &value, word_ty);
    let saved_barrier = builder.defer_barrier;
    let mut i = builder.defers.len();
    while i > down_to decreases i {
        i = i - 1usize;
        if builder.is_cur_sealed() {
            break;
        }
        builder.defer_barrier = loops.len();
        let d = builder.defers[i];
        let _ = elab_or_unit(hir, builder, d, loops, fuel - 1u32);
        builder.defer_barrier = saved_barrier;
    }
    release_opnd(builder, held, value)
}

/// Returns `v` from the function, with the final values of the `&mut` parameters.
fn emit_return(builder: &mut CoreFunBuilder, v: CoreOpndX) with Alloc {
    let mut ret_vals: Vec<CoreOpndX> = Vec::new();
    ret_vals.push(v);
    for i in 0usize..builder.env.slots.len() {
        if builder.env.slots[i].is_mut_param && !builder.env.slots[i].consumed {
            ret_vals.push(builder.env.slots[i].opnd.clone());
        }
    }
    builder.seal_return(ret_vals);
}

fn lower_return(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    value: Option<HirExprId>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("`return` nested too deeply", span);
        return;
    }
    if builder.defer_barrier != 0xffff_ffff_ffff_ffffusize {
        report_unsupported("`return` or `?` inside `defer`", span);
        return;
    }
    let v = match value {
        Option::Some(v_id) => elab_or_unit(hir, builder, v_id, loops, fuel - 1u32),
        Option::None => Opnd::Lit(Val::Unit),
    };
    if builder.is_cur_sealed() {
        return;
    }
    let v = run_defers(hir, builder, 0usize, v, value, loops, span, fuel - 1u32);
    if !builder.is_cur_sealed() {
        emit_return(builder, v);
    }
}

/// The index in `loops` of the loop a `break`/`continue` leaves or repeats.
fn loop_target_index(loops: &Vec<ActiveLoopTarget>, target: Option<HirLoopId>) -> Option<usize> {
    let mut i = loops.len();
    while i > 0usize
        decreases i
    {
        i = i - 1usize;
        match target {
            Option::Some(lid) => {
                if loops[i].loop_id == lid {
                    return Option::Some(i);
                }
            }
            Option::None => {
                return Option::Some(i);
            }
        }
    }
    Option::None
}

/// `break` (`value` is the loop's result) or `continue`.
fn lower_loop_exit(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    is_break: bool,
    target: Option<HirLoopId>,
    value: Option<HirExprId>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("`break` nested too deeply", span);
        return;
    }
    let v = match value {
        Option::Some(v_id) => elab_or_unit(hir, builder, v_id, loops, fuel - 1u32),
        Option::None => Opnd::Lit(Val::Unit),
    };
    if builder.is_cur_sealed() {
        return;
    }
    let Option::Some(li) = loop_target_index(loops, target) else {
        report_unsupported("`break` or `continue` with no enclosing loop", span);
        return;
    };
    if builder.defer_barrier != 0xffff_ffff_ffff_ffffusize && li < builder.defer_barrier {
        report_unsupported("`break` or `continue` out of a `defer`", span);
        return;
    }
    let depth = loops[li].defer_depth;
    let v = run_defers(hir, builder, depth, v, value, loops, span, fuel - 1u32);
    if builder.is_cur_sealed() || li >= loops.len() {
        return;
    }
    if is_break {
        let exit_blk = loops[li].exit_blk;
        if (exit_blk.raw() as usize) < builder.drafts.len() {
            let exit_args = prepend_core_opnd(v, builder.env.live_edge_args_for(loops[li].exit_locals.as_slice()));
            builder.seal_jump(exit_blk, exit_args);
        }
    } else {
        let head_blk = loops[li].head_blk;
        if (head_blk.raw() as usize) < builder.drafts.len() {
            let back_args = builder.env.live_edge_args_for(loops[li].live_locals.as_slice());
            builder.seal_jump(head_blk, back_args);
        }
    }
}

/// A block's statements and tail, running its deferred blocks on the way out.
fn lower_block(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    stmts: &Vec<HirStmtId>,
    tail: Option<HirExprId>,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 {
        report_unsupported("block nested too deeply", span);
        return Opnd::Lit(Val::Unit);
    }
    let mark = builder.defers.len();
    let mut exited = false;
    for i in 0usize..stmts.len() {
        let sid = stmts[i];
        if (sid.index() as usize) < hir.stmts.len() {
            elab_hir_stmt_bounded(hir, builder, sid, loops, fuel - 1u32);
            if builder.is_cur_sealed() {
                mark_dead_asserts(hir, builder, stmts, i + 1usize, &tail);
                exited = true;
                break;
            }
        }
    }
    let mut v: CoreOpndX = Opnd::Lit(Val::Unit);
    if !exited {
        if let Option::Some(t) = tail {
            v = elab_or_unit(hir, builder, t, loops, fuel - 1u32);
        }
        v = run_defers(hir, builder, mark, v, tail, loops, span, fuel - 1u32);
    }
    while builder.defers.len() > mark decreases builder.defers.len() {
        let _ = builder.defers.pop();
    }
    v
}

// --- `for` loops over integer ranges, arrays and slices. ---

/// A code for the machine integer type of `ty`, if it is one.
fn int_code_of(hir: &HirArena, ty: HirTyId) -> Option<(Sg, W)> {
    let t = peel_ref_ty(hir, ty);
    if (t.index() as usize) >= hir.types.len() {
        return Option::None;
    }
    match hir.ty(t) {
        HirType::Int(k) => int_kind_to_core(*k),
        _ => Option::None,
    }
}

fn same_int_code(a: (Sg, W), b: (Sg, W)) -> bool {
    let (asg, aw) = a;
    let (bsg, bw) = b;
    (asg == Sg::S) == (bsg == Sg::S) && aw.bytes() == bw.bytes()
}

/// The one integer type of a range's bounds and loop variable.
fn range_int_kind(hir: &HirArena, pat: HirPatId, lo: HirExprId, hi: HirExprId) -> Option<(Sg, W)> with Alloc {
    let mut tys: Vec<HirTyId> = Vec::new();
    tys.push(hir.pat(pat).ty);
    tys.push(hir.expr(lo).ty);
    tys.push(hir.expr(hi).ty);
    let mut found: Option<(Sg, W)> = Option::None;
    for i in 0usize..tys.len() {
        if let Option::Some(c) = int_code_of(hir, tys[i]) {
            match found {
                Option::Some(f) => {
                    if !same_int_code(f, c) {
                        return Option::None;
                    }
                }
                Option::None => {
                    found = Option::Some(c);
                }
            }
        }
    }
    found
}

/// Whether iterating `iter` with `pat` gives `&mut` access to the elements.
fn iterates_mutably(hir: &HirArena, pat: HirPatId, iter: HirExprId) -> bool {
    let e = hir.expr(iter);
    if let HirExprKind::Unary { op: HirUnOp::MutRef, .. } = &e.kind {
        return true;
    }
    let pt = hir.pat(pat).ty;
    ((e.ty.index() as usize) < hir.types.len() && hir.ty(e.ty).is_mut_ref())
        || ((pt.index() as usize) < hir.types.len() && hir.ty(pt).is_mut_ref())
}

/// The element type and length of a value `for` visits element by element: an array, a slice or a
/// `std` vector.
fn sequence_elem(hir: &HirArena, ty: HirTyId) -> Option<(HirTyId, u64)> with Alloc {
    let t = peel_ref_ty(hir, ty);
    if (t.index() as usize) >= hir.types.len() {
        return Option::None;
    }
    match hir.ty(t) {
        HirType::Array { elem, len } => Option::Some((*elem, *len)),
        HirType::Slice(elem) => Option::Some((*elem, ARRAY_LEN_UNKNOWN)),
        HirType::Adt { item, args } => {
            if (item.index() as usize) >= hir.items.len() || args.len() != 1usize {
                return Option::None;
            }
            let fieldless = match &hir.item(*item).kind {
                HirItemKind::Struct { fields, .. } => fields.len() == 0usize,
                _ => false,
            };
            let mut nm = String::new();
            format_name_core(&hir.item(*item).name, &mut nm);
            if fieldless && nm.as_str() == "std::alloc::vec::Vec" {
                Option::Some((args[0usize], ARRAY_LEN_UNKNOWN))
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

/// `xs` for an iterator expression `xs.iter()` over an array, slice or vector.
fn iter_receiver(hir: &HirArena, iter: HirExprId) -> Option<HirExprId> with Alloc {
    if let HirExprKind::CallValue { callee_expr, args } = &hir.expr(iter).kind {
        if args.len() == 1usize && (callee_expr.index() as usize) < hir.exprs.len() {
            if let HirExprKind::Field { base, field_name: Option::Some(fn_nm), .. } = &hir.expr(*callee_expr).kind {
                let mut mname = String::new();
                format_name_core(fn_nm, &mut mname);
                if mname.as_str() == "iter" && (base.index() as usize) < hir.exprs.len()
                    && sequence_elem(hir, hir.expr(*base).ty).is_some()
                {
                    return Option::Some(*base);
                }
            }
        }
    }
    Option::None
}

/// `for pat in iter body`, over an integer range or the elements of an array, slice or vector.  The
/// head block's parameters are the counter, the bound and the live locals.
fn lower_for(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loop_id: HirLoopId,
    cut_lbl: Option<String>,
    pat: HirPatId,
    iter_expr: HirExprId,
    invariants: &Vec<HirClauseId>,
    decreases: Option<HirClauseId>,
    body: HirExprId,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (iter_expr.index() as usize) >= hir.exprs.len() || (pat.index() as usize) >= hir.pats.len() {
        report_unsupported("`for` loop nested too deeply", span);
        return Opnd::Lit(Val::Unit);
    }
    if !pat_needs_no_test(hir, pat, &BindCtx::fresh(), 32u32) {
        report_unsupported("`for` pattern that can fail to match", span);
        return Opnd::Lit(Val::Unit);
    }
    let it = hir.expr(iter_expr);
    let mut is_range = false;
    let mut range_lo: Option<HirExprId> = Option::None;
    let mut range_hi: Option<HirExprId> = Option::None;
    let mut inclusive = false;
    if let HirExprKind::Slice { base, lo, hi, inclusive: incl } = &it.kind {
        if (base.index() as usize) < hir.exprs.len() {
            if let HirExprKind::LitBool(_) = &hir.expr(*base).kind {
                is_range = true;
                range_lo = *lo;
                range_hi = *hi;
                inclusive = *incl;
            }
        }
    }
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let mut sg = Sg::U;
    let mut w = W::W64;
    let mut start: CoreOpndX = Opnd::Lit(Val::Word(W::W64, 0u64));
    let mut bound: CoreOpndX = Opnd::Lit(Val::Word(W::W64, 0u64));
    let mut seq: CoreOpndX = Opnd::Lit(Val::Unit);
    let mut seq_held: Option<HirLocalId> = Option::None;
    let mut elem_ty = word_ty;
    if is_range {
        let Option::Some(lo_e) = range_lo else {
            report_unsupported("`for` over a range without a start", span);
            return Opnd::Lit(Val::Unit);
        };
        let Option::Some(hi_e) = range_hi else {
            report_unsupported("`for` over a range without an end", span);
            return Opnd::Lit(Val::Unit);
        };
        let Option::Some(code) = range_int_kind(hir, pat, lo_e, hi_e) else {
            report_unsupported("`for` over a range that is not of one machine integer type", span);
            return Opnd::Lit(Val::Unit);
        };
        let (rsg, rw) = code;
        sg = rsg;
        w = rw;
        let lo_v = elab_or_unit(hir, builder, lo_e, loops, fuel - 1u32);
        if builder.is_cur_sealed() {
            return Opnd::Lit(Val::Unit);
        }
        let lo_w = coerce_opnd_to_word_w(builder, lo_v, w, span.copy());
        let held = hold_opnd(builder, &lo_w, word_ty);
        let hi_v = elab_or_unit(hir, builder, hi_e, loops, fuel - 1u32);
        if builder.is_cur_sealed() {
            drop_held(builder, held);
            return Opnd::Lit(Val::Unit);
        }
        bound = coerce_opnd_to_word_w(builder, hi_v, w, span.copy());
        start = release_opnd(builder, held, lo_w);
    } else {
        // `xs.iter()` visits the elements of `xs` by reference.
        let seq_expr = match iter_receiver(hir, iter_expr) {
            Option::Some(r) => r,
            Option::None => iter_expr,
        };
        let seq_ty = hir.expr(seq_expr).ty;
        let Option::Some((elem, fixed_len)) = sequence_elem(hir, seq_ty) else {
            report_unsupported("`for` over something other than a range, an array, a slice or a vector", span);
            return Opnd::Lit(Val::Unit);
        };
        if iterates_mutably(hir, pat, iter_expr) {
            report_unsupported("`for` over `&mut` elements", span);
            return Opnd::Lit(Val::Unit);
        }
        let v = elab_or_unit(hir, builder, seq_expr, loops, fuel - 1u32);
        if builder.is_cur_sealed() {
            return Opnd::Lit(Val::Unit);
        }
        seq = copy_for_new_owner(hir, builder, v, Option::Some(seq_expr), seq_ty, span.copy());
        elem_ty = match cur_block_opnd_ty(builder, &seq) {
            Option::Some(a) => match builder.ty_builder.types.get(a.index() as usize) {
                Option::Some(TyShape::Arr(e, _)) => *e,
                Option::Some(TyShape::Slice(e)) => *e,
                _ => lower_or_unit_ty(hir, builder, elem, HirMode::Exec),
            },
            Option::None => lower_or_unit_ty(hir, builder, elem, HirMode::Exec),
        };
        if fixed_len != ARRAY_LEN_UNKNOWN {
            bound = Opnd::Lit(Val::Word(W::W64, fixed_len));
        } else {
            ensure_tree_sorted(&mut builder.sites);
            bound = emit1(builder, tag_structural_op(CoreOp::Len), Vec::from([seq.clone()]), word_ty, span.copy());
        }
        seq_held = hold_opnd(builder, &seq, word_ty);
    }
    if builder.is_cur_sealed() {
        drop_held(builder, seq_held);
        return Opnd::Lit(Val::Unit);
    }

    let counter_ty = intern_core_shape(builder, TyShape::Word(w));
    let bool_ty = intern_core_shape(builder, TyShape::Bool);
    let outer_env = builder.env.clone_env();
    let outer_locals = outer_env.live_local_ids();
    let outer_tys = outer_env.live_param_types();
    let outer_args = outer_env.live_edge_args();
    let mut head_tys: Vec<TyIx> = Vec::with_capacity(2usize + outer_tys.len());
    head_tys.push(counter_ty);
    head_tys.push(counter_ty);
    for oi in 0usize..outer_tys.len() { head_tys.push(outer_tys[oi]); }
    let mut head_init_args: Vec<CoreOpndX> = Vec::with_capacity(2usize + outer_args.len());
    head_init_args.push(start);
    head_init_args.push(bound);
    for oi in 0usize..outer_args.len() { head_init_args.push(outer_args[oi].clone()); }
    let exit_tys = prepend_ty_ix(res_ty, outer_tys.as_slice());
    let head_blk = builder.fresh_block(head_tys.clone(), cut_lbl);
    let body_blk = builder.fresh_block(head_tys.clone(), Option::None);
    let step_blk = builder.fresh_block(head_tys.clone(), Option::None);
    let exit_blk = builder.fresh_block(exit_tys, Option::None);
    let iter_synth_id = HirLocalId(0x7000_0000u32 + loop_id.index() * 2u32);
    let hi_synth_id = HirLocalId(0x7000_0000u32 + loop_id.index() * 2u32 + 1u32);
    let mut head_spec_env = outer_env.clone_env();
    head_spec_env.rebind_live_to_params(2u32);
    let mut head_clause_env = head_spec_env.clone_env();
    if is_range {
        if let HirPatKind::Binding { local, .. } = &hir.pat(pat).kind {
            head_clause_env.bind(*local, Opnd::Param(0u32), counter_ty, false, false);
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
                let de = hir.clause(dcid).expr;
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
    if let Option::Some(p) = spec_take_owed(&mut builder.spec_sink) {
        builder.point_pres.push((Pt::new(head_blk.raw(), 0u32), p));
    }
    ensure_tree_sorted(&mut builder.heads);
    builder.set_head_spec(head_blk, HeadSpec { inv: inv_clauses, framed: Vec::new(), decreases: dec_expr });
    builder.seal_jump(head_blk, head_init_args);
    // The counter only increases, so the verifier may assume it is at least its initial value.
    if sg == Sg::U {
        builder.range_for_heads.push(head_blk.raw());
    }

    builder.switch_to(head_blk);
    builder.env = head_spec_env.clone_env();
    ensure_tree_sorted(&mut builder.sites);
    let rel = if inclusive { CmpRel::Le } else { CmpRel::Lt };
    let more = emit1(builder, cmp_tagged(rel, sg, w), Vec::from([Opnd::Param(0u32), Opnd::Param(1u32)]), bool_ty, span.copy());
    let outer_cur = builder.env.live_edge_args_for(outer_locals.as_slice());
    let mut body_args: Vec<CoreOpndX> = Vec::with_capacity(2usize + outer_cur.len());
    body_args.push(Opnd::Param(0u32));
    body_args.push(Opnd::Param(1u32));
    for oi in 0usize..outer_cur.len() { body_args.push(outer_cur[oi].clone()); }
    let exit_args = prepend_core_opnd(Opnd::Lit(Val::Unit), outer_cur);
    builder.seal_branch(more, Edge::new(body_blk.raw(), body_args), Edge::new(exit_blk.raw(), exit_args));

    // The step increments the counter.  An inclusive range whose end is the type's maximum
    // exits here instead, so that the increment cannot overflow.
    builder.switch_to(step_blk);
    ensure_tree_sorted(&mut builder.sites);
    let n_params = 2usize + outer_locals.len();
    if inclusive {
        let max: u64 = match w {
            W::W8 => 0xffu64,
            W::W16 => 0xffffu64,
            W::W32 => 0xffff_ffffu64,
            W::W64 => 0xffff_ffff_ffff_ffffu64,
        };
        let top = if sg == Sg::S { max / 2u64 } else { max };
        let below = emit1(builder, cmp_tagged(CmpRel::Lt, sg, w), Vec::from([Opnd::Param(0u32), word_lit(w, top)]), bool_ty, span.copy());
        let inc_blk = builder.fresh_block(head_tys.clone(), Option::None);
        let mut inc_args: Vec<CoreOpndX> = Vec::with_capacity(n_params);
        for k in 0usize..n_params {
            inc_args.push(Opnd::Param(u32::truncate(k)));
        }
        let mut done_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + outer_locals.len());
        done_args.push(Opnd::Lit(Val::Unit));
        for oi in 0usize..outer_locals.len() {
            done_args.push(Opnd::Param(u32::truncate(2usize + oi)));
        }
        builder.seal_branch(below, Edge::new(inc_blk.raw(), inc_args), Edge::new(exit_blk.raw(), done_args));
        builder.switch_to(inc_blk);
        ensure_tree_sorted(&mut builder.sites);
    }
    let next = emit1(
        builder,
        tag_structural_op(CoreOp::Chk(Bin::Add, sg, w)),
        Vec::from([Opnd::Param(0u32), word_lit(w, 1u64)]),
        counter_ty,
        span.copy(),
    );
    let mut step_args: Vec<CoreOpndX> = Vec::with_capacity(n_params);
    step_args.push(next);
    step_args.push(Opnd::Param(1u32));
    for oi in 0usize..outer_locals.len() {
        step_args.push(Opnd::Param(u32::truncate(2usize + oi)));
    }
    builder.seal_jump(head_blk, step_args);

    let mut cont_locals: Vec<HirLocalId> = Vec::with_capacity(n_params);
    cont_locals.push(iter_synth_id);
    cont_locals.push(hi_synth_id);
    for oi in 0usize..outer_locals.len() { cont_locals.push(outer_locals[oi]); }
    loops.push(ActiveLoopTarget {
        loop_id,
        head_blk: step_blk,
        exit_blk,
        live_locals: cont_locals.clone(),
        exit_locals: outer_locals.clone(),
        defer_depth: builder.defers.len(),
    });
    builder.switch_to(body_blk);
    builder.env = head_spec_env;
    builder.env.bind(iter_synth_id, Opnd::Param(0u32), counter_ty, false, false);
    builder.env.bind(hi_synth_id, Opnd::Param(1u32), counter_ty, false, false);
    if is_range {
        bind_irrefutable_pat_simple(hir, builder, pat, Opnd::Param(0u32), counter_ty, &BindCtx::fresh(), span.copy(), 32u32);
    } else {
        let seq_now = held_value(builder, seq_held, &seq);
        ensure_tree_sorted(&mut builder.sites);
        let elem = emit1(builder, tag_structural_op(CoreOp::Index), Vec::from([seq_now, Opnd::Param(0u32)]), elem_ty, span.copy());
        bind_irrefutable_pat_simple(hir, builder, pat, elem, elem_ty, &BindCtx::fresh(), span.copy(), 32u32);
    }
    let _ = elab_or_unit(hir, builder, body, loops, fuel - 1u32);
    if !builder.is_cur_sealed() {
        let back_args = builder.env.live_edge_args_for(cont_locals.as_slice());
        builder.seal_jump(step_blk, back_args);
    }
    let _ = loops.pop();
    builder.switch_to(exit_blk);
    builder.env = outer_env;
    builder.env.rebind_live_to_params(1u32);
    drop_held(builder, seq_held);
    Opnd::Param(0u32)
}

// --- The `?` operator. ---

/// Whether two exec types are certainly the same.
fn same_exec_ty(hir: &HirArena, a: HirTyId, b: HirTyId, fuel: u32) -> bool
    decreases fuel
{
    if a == b {
        return true;
    }
    if fuel == 0u32 || (a.index() as usize) >= hir.types.len() || (b.index() as usize) >= hir.types.len() {
        return false;
    }
    match hir.ty(a) {
        HirType::Unit => match hir.ty(b) { HirType::Unit => true, _ => false },
        HirType::Bool => match hir.ty(b) { HirType::Bool => true, _ => false },
        HirType::Char => match hir.ty(b) { HirType::Char => true, _ => false },
        HirType::Str => match hir.ty(b) { HirType::Str => true, _ => false },
        HirType::Int(_) => match (int_code_of(hir, a), int_code_of(hir, b)) {
            (Option::Some(x), Option::Some(y)) => same_int_code(x, y),
            _ => false,
        },
        HirType::Adt { item: ai, args: aargs } => match hir.ty(b) {
            HirType::Adt { item: bi, args: bargs } => {
                if *ai != *bi || aargs.len() != bargs.len() {
                    return false;
                }
                let mut same = true;
                for i in 0usize..aargs.len() {
                    if !same_exec_ty(hir, aargs[i], bargs[i], fuel - 1u32) { same = false; }
                }
                same
            }
            _ => false,
        },
        HirType::Tuple(at) => match hir.ty(b) {
            HirType::Tuple(bt) => {
                if at.len() != bt.len() {
                    return false;
                }
                let mut same = true;
                for i in 0usize..at.len() {
                    if !same_exec_ty(hir, at[i], bt[i], fuel - 1u32) { same = false; }
                }
                same
            }
            _ => false,
        },
        HirType::Ref { inner: ar, .. } => match hir.ty(b) {
            HirType::Ref { inner: br, .. } => same_exec_ty(hir, *ar, *br, fuel - 1u32),
            _ => false,
        },
        HirType::GenericParam(ag) => match hir.ty(b) {
            HirType::GenericParam(bg) => ag.index() == bg.index(),
            _ => false,
        },
        _ => false,
    }
}

/// Whether the enum `item` is named `name` and has exactly the variants `v0` (with `n0` fields)
/// and `v1` (with one field), in that order.
fn enum_has_shape(hir: &HirArena, item: HirItemId, name: &str, v0: &str, n0: usize, v1: &str) -> bool with Alloc {
    if (item.index() as usize) >= hir.items.len() {
        return false;
    }
    let mut nm = String::new();
    format_name_core(&hir.item(item).name, &mut nm);
    let s = nm.as_str();
    if !(s == name || (s.ends_with(name) && s.contains_str("::"))) {
        return false;
    }
    let HirItemKind::Enum { variants, .. } = &hir.item(item).kind else {
        return false;
    };
    if variants.len() != 2usize {
        return false;
    }
    let a = variants[0usize];
    let b = variants[1usize];
    if (a.index() as usize) >= hir.variants.len() || (b.index() as usize) >= hir.variants.len() {
        return false;
    }
    let mut an = String::new();
    format_name_core(&hir.variant(a).name, &mut an);
    let mut bn = String::new();
    format_name_core(&hir.variant(b).name, &mut bn);
    // A variant of an external enum that the file never names is called `v`.
    (an.as_str() == v0 || an.as_str() == "v") && (bn.as_str() == v1 || bn.as_str() == "v")
        && hir.variant(a).fields.len() == n0 && hir.variant(b).fields.len() == 1usize
}

/// `inner?` in a function returning the same `Option`, or a `Result` with the same error type:
/// an early return on `None`/`Err`.
fn lower_try(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    inner: HirExprId,
    lower: &TryLowerKind,
    res_ty: TyIx,
    loops: &mut Vec<ActiveLoopTarget>,
    span: SourceSpan,
    fuel: u32,
) -> CoreOpndX with Diag + Alloc
    decreases fuel
{
    if fuel == 0u32 || (inner.index() as usize) >= hir.exprs.len() {
        report_unsupported("`?` nested too deeply", span);
        return Opnd::Lit(Val::Unit);
    }
    if builder.defer_barrier != 0xffff_ffff_ffff_ffffusize {
        report_unsupported("`return` or `?` inside `defer`", span);
        return Opnd::Lit(Val::Unit);
    }
    match lower {
        TryLowerKind::EarlyReturn { .. } => {}
        _ => {
            report_unsupported("`?` that performs `Fail::fail`", span);
            return Opnd::Lit(Val::Unit);
        }
    }
    let v = elab_or_unit(hir, builder, inner, loops, fuel - 1u32);
    if builder.is_cur_sealed() {
        return Opnd::Lit(Val::Unit);
    }
    let mut in_ty = peel_ref_ty(hir, hir.expr(inner).ty);
    // A direct call's declared return type is exact where the inferred type lost a part.
    if let HirExprKind::Call { callee, .. } = &hir.expr(inner).kind {
        if (callee.index() as usize) < hir.items.len() && hir.item(*callee).generics.len() == 0usize {
            if let HirItemKind::Fn { exec_ret_ty, .. } = &hir.item(*callee).kind {
                in_ty = peel_ref_ty(hir, *exec_ret_ty);
            }
        }
    }
    let mut ret_ty: Option<HirTyId> = Option::None;
    if (builder.hir_item.index() as usize) < hir.items.len() {
        if let HirItemKind::Fn { exec_ret_ty, .. } = &hir.item(builder.hir_item).kind {
            ret_ty = Option::Some(*exec_ret_ty);
        }
    }
    let Option::Some(ret_ty) = ret_ty else {
        report_unsupported("`?` outside a function", span);
        return Opnd::Lit(Val::Unit);
    };
    if (in_ty.index() as usize) >= hir.types.len() || (ret_ty.index() as usize) >= hir.types.len() {
        report_unsupported("`?` on a value whose type is not known", span);
        return Opnd::Lit(Val::Unit);
    }
    let mut ok_ty: Option<HirTyId> = Option::None;
    let mut err_ty: Option<HirTyId> = Option::None;
    let mut ok_variant: u64 = 0u64;
    let mut err_variant: u64 = 0u64;
    let mut ret_item: Option<HirItemId> = Option::None;
    match hir.ty(in_ty) {
        HirType::Adt { item: in_item, args: in_args } => {
            match hir.ty(ret_ty) {
                HirType::Adt { item: out_item, args: out_args } => {
                    // Two items may stand for the same `lang` enum, so they are compared by shape.
                    {
                        if in_args.len() == 1usize && out_args.len() == 1usize
                            && enum_has_shape(hir, *in_item, "Option", "None", 0usize, "Some")
                            && enum_has_shape(hir, *out_item, "Option", "None", 0usize, "Some")
                        {
                            ok_ty = Option::Some(in_args[0usize]);
                            ok_variant = 1u64;
                            err_variant = 0u64;
                            ret_item = Option::Some(*out_item);
                        } else if in_args.len() == 2usize && out_args.len() == 2usize
                            && same_exec_ty(hir, in_args[1usize], out_args[1usize], 16u32)
                            && enum_has_shape(hir, *in_item, "Result", "Ok", 1usize, "Err")
                            && enum_has_shape(hir, *out_item, "Result", "Ok", 1usize, "Err")
                        {
                            ok_ty = Option::Some(in_args[0usize]);
                            err_ty = Option::Some(in_args[1usize]);
                            ok_variant = 0u64;
                            err_variant = 1u64;
                            ret_item = Option::Some(*out_item);
                        }
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
    let Option::Some(ok_ty) = ok_ty else {
        report_unsupported("`?` other than on `Option`, or on `Result` with the function's error type", span);
        return Opnd::Lit(Val::Unit);
    };
    if agg_slot_ty(builder, &v, 0usize).is_none() {
        report_unsupported("`?` on a value whose layout is not known", span);
        return Opnd::Lit(Val::Unit);
    }
    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
    let held = hold_opnd(builder, &v, word_ty);
    let tag = emit1(builder, tag_structural_op(CoreOp::Tag), Vec::from([v.clone()]), word_ty, span.copy());
    let entry = builder.env.clone_env();
    let entry_ids = entry.live_local_ids();
    let fail_blk = builder.fresh_block(entry.live_param_types(), Option::None);
    switch_variant_or_fail(builder, tag, ok_variant, 2usize, fail_blk, entry_ids.as_slice());
    let ok_blk = builder.current;
    let ok_env = builder.env.clone_env();

    enter_block(builder, fail_blk, &entry, 0u32);
    // An enum `Make` takes the tag first, then the payload.
    let mut args: Vec<CoreOpndX> = Vec::new();
    args.push(Opnd::Lit(Val::Word(W::W64, err_variant)));
    if let Option::Some(et) = err_ty {
        let fv = held_value(builder, held, &v);
        let e_core = lower_or_unit_ty(hir, builder, et, HirMode::Exec);
        args.push(emit1(builder, tag_structural_op(CoreOp::Get(1u32)), Vec::from([fv]), e_core, span.copy()));
    }
    drop_held(builder, held);
    let ret_core = lower_or_unit_ty(hir, builder, ret_ty, HirMode::Exec);
    let r = emit_make(builder, ret_core, err_variant, args, ret_item, ret_ty, span.copy());
    let r = run_defers(hir, builder, 0usize, r, Option::None, loops, span.copy(), fuel - 1u32);
    if !builder.is_cur_sealed() {
        emit_return(builder, r);
    }

    builder.switch_to(ok_blk);
    builder.env = ok_env;
    let okv = held_value(builder, held, &v);
    drop_held(builder, held);
    let ok_core = if (ok_ty.index() as usize) < hir.types.len() && hir.ty(ok_ty) != &HirType::Error {
        lower_or_unit_ty(hir, builder, ok_ty, HirMode::Exec)
    } else {
        res_ty
    };
    emit1(builder, tag_structural_op(CoreOp::Get(1u32)), Vec::from([okv]), ok_core, span)
}

/// Whether `eid` (in a closure with parameters `params`) is a place reached from a parameter.
fn closure_param_place(hir: &HirArena, eid: HirExprId, params: &Vec<HirLocalId>, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(eid).kind {
        HirExprKind::Local(l) => params.contains(l),
        HirExprKind::Unary { op: HirUnOp::Deref, operand, .. } => closure_param_place(hir, *operand, params, fuel - 1u32),
        HirExprKind::Field { base, .. } => closure_param_place(hir, *base, params, fuel - 1u32),
        _ => false,
    }
}

/// Whether running `eid` inside a closure with parameters `params` can only read values and store
/// them through the parameters: nothing that could trap, call, or change captured state.  Core0
/// does not model closure bodies, so only such a closure may be passed on as an opaque value.
fn closure_body_inert(hir: &HirArena, eid: HirExprId, params: &Vec<HirLocalId>, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let next = fuel - 1u32;
    match &hir.expr(eid).kind {
        HirExprKind::LitInt { .. } | HirExprKind::LitBool(_) | HirExprKind::LitChar(_) | HirExprKind::LitStr(_)
        | HirExprKind::Local(_) | HirExprKind::ItemRef { .. } => true,
        HirExprKind::Unary { op, operand, .. } => match *op {
            HirUnOp::Deref | HirUnOp::Ref | HirUnOp::Not => closure_body_inert(hir, *operand, params, next),
            _ => false,
        },
        HirExprKind::Binary { op, lhs, rhs, .. } => {
            let trap_free = match *op {
                HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le | HirBinOp::Gt | HirBinOp::Ge
                | HirBinOp::And | HirBinOp::Or | HirBinOp::BitAnd | HirBinOp::BitOr | HirBinOp::BitXor => true,
                HirBinOp::Shl | HirBinOp::Shr => closure_literal_shift(hir, *lhs, *rhs),
                _ => false,
            };
            trap_free
                && (lhs.index() as usize) < hir.exprs.len()
                && closure_scalar_ty(hir, hir.expr(*lhs).ty)
                && closure_body_inert(hir, *lhs, params, next)
                && closure_body_inert(hir, *rhs, params, next)
        }
        HirExprKind::Cast { expr: inner, .. } => closure_body_inert(hir, *inner, params, next),
        HirExprKind::Field { base, field_is_ghost, .. } => !(*field_is_ghost) && closure_body_inert(hir, *base, params, next),
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            let mut all = true;
            for i in 0usize..es.len() {
                if !closure_body_inert(hir, es[i], params, next) { all = false; }
            }
            all
        }
        HirExprKind::StructLit { fields, .. } => {
            let mut all = true;
            for i in 0usize..fields.len() {
                if !closure_body_inert(hir, fields[i].1, params, next) { all = false; }
            }
            all
        }
        HirExprKind::Assign { lhs, rhs, compound } => {
            compound.is_none()
                && closure_param_place(hir, *lhs, params, next)
                && closure_body_inert(hir, *rhs, params, next)
        }
        HirExprKind::Block { stmts, tail } => {
            let mut all = true;
            for i in 0usize..stmts.len() {
                let sid = stmts[i];
                if (sid.index() as usize) >= hir.stmts.len() {
                    all = false;
                } else {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Expr { expr, .. } => {
                            if !closure_body_inert(hir, *expr, params, next) { all = false; }
                        }
                        _ => all = false,
                    }
                }
            }
            match tail {
                Option::Some(t) => all && closure_body_inert(hir, *t, params, next),
                Option::None => all,
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            closure_body_inert(hir, *cond, params, next)
                && closure_body_inert(hir, *then_branch, params, next)
                && match else_branch {
                    Option::Some(e) => closure_body_inert(hir, *e, params, next),
                    Option::None => true,
                }
        }
        _ => false,
    }
}

/// Whether `lhs << rhs` (or `>>`) shifts by a literal amount below the width, so cannot fail.
fn closure_literal_shift(hir: &HirArena, lhs: HirExprId, rhs: HirExprId) -> bool {
    if (lhs.index() as usize) >= hir.exprs.len() || (rhs.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let t = peel_ref_ty(hir, hir.expr(lhs).ty);
    if (t.index() as usize) >= hir.types.len() {
        return false;
    }
    if let HirType::Int(k) = hir.ty(t) {
        if let HirExprKind::LitInt { value, .. } = &hir.expr(rhs).kind {
            if let Option::Some((_, w)) = int_kind_to_core(*k) {
                return *value >= 0i64 && *value < (width_bits(w) as i64);
            }
        }
    }
    false
}

fn closure_scalar_ty(hir: &HirArena, ty: HirTyId) -> bool {
    let t = peel_ref_ty(hir, ty);
    if (t.index() as usize) >= hir.types.len() {
        return false;
    }
    match hir.ty(t) {
        HirType::Int(_) | HirType::Bool | HirType::Char => true,
        _ => false,
    }
}

/// Active loop target stack entry for `break` / `continue` lowering during Core₀ elaboration.
struct ActiveLoopTarget {
    loop_id: HirLoopId,
    head_blk: BlockId,
    exit_blk: BlockId,
    live_locals: Vec<HirLocalId>,
    exit_locals: Vec<HirLocalId>,
    /// Number of `defer`s registered outside the loop body.
    defer_depth: usize,
}

/// Reports an operator with no Core0 form for its operand type: the caller emits a placeholder,
/// which this diagnostic keeps from being verified.
///
/// Comparisons of slices, arrays, strings, and ordering on user types are not reported: the type
/// checker accepts them, and their `Unit` placeholder already fails any proof that reads it.
fn report_unmodelled_operator(mode: HirMode, span: &SourceSpan) with Diag + Alloc {
    if mode != HirMode::Ghost {
        Diag::report(Diagnostic {
            code: String::from_str("t12-invalid-operand-type"),
            severity: DiagSeverity::Error,
            message: String::from_str("operator is not defined for this operand type in the operator table"),
            span: Option::Some(span.copy()),
            obligation: Option::None,
            help: Option::None,
        });
    }
}

/// Whether `operand` is the integer literal whose negation is its signed type's `MIN`. Its bits are
/// already those of `MIN`, while `0 - x` would overflow.
/// The value of a signed operation on two constant words (`None` if it traps, or otherwise).
fn exec_fold_signed(hir: &HirArena, op: HirBinOp, lhs: HirExprId, a: &CoreOpndX, rhs: HirExprId, b: &CoreOpndX) -> Option<CoreOpndX> with Alloc {
    let shift = op == HirBinOp::Shl || op == HirBinOp::Shr;
    let Option::Some(Option::Some((Sg::S, w))) = spec_expr_int_kind(hir, lhs) else { return Option::None; };
    if !shift {
        match spec_expr_int_kind(hir, rhs) {
            Option::Some(Option::Some((Sg::S, v))) if v == w => {}
            _ => return Option::None,
        }
    }
    let (x, y) = match (a, b) {
        (Opnd::Lit(Val::Word(_, x)), Opnd::Lit(Val::Word(_, y))) => (*x, *y),
        _ => return Option::None,
    };
    let bits = u32::truncate(spec_width_bits(w));
    let amt = if shift { y } else { int_canon(y, bits, true) };
    let Option::Some(r) = int_binop(spec_int_op(op), int_canon(x, bits, true), amt, bits, true) else { return Option::None; };
    Option::Some(match op {
        HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le | HirBinOp::Gt | HirBinOp::Ge => Opnd::Lit(Val::Bool(r != 0u64)),
        _ => word_lit(w, r),
    })
}

fn is_signed_min_magnitude(hir: &HirArena, operand: HirExprId) -> bool {
    if (operand.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let HirExprKind::LitInt { value, .. } = &hir.expr(operand).kind else {
        return false;
    };
    match spec_expr_int_kind(hir, operand) {
        Option::Some(Option::Some((Sg::S, w))) => (*value).cast_unsigned() == (spec_width_max(w) >> 1u32) + 1u64,
        _ => false,
    }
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
        report_unsupported("expression nested too deeply to model", hir.expr(expr_id).span.copy());
        return Opnd::Lit(Val::Unit);
    }
    let e = hir.expr(expr_id);
    let span = e.span.copy();
    let res_ty = lower_or_unit_ty(hir, builder, e.ty, e.mode);
    match &e.kind {
        HirExprKind::LitBool(b) => Opnd::Lit(Val::Bool(*b)),
        HirExprKind::LitInt { value, unsigned, suffixed: _ } => {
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
            // A negative literal (`i8::MIN`) is sign-extended to 64 bits; the word keeps `w` of them.
            if !*unsigned && *value < 0i64 {
                return word_lit(w, value.cast_unsigned());
            }
            Opnd::Lit(Val::Word(w, value.cast_unsigned()))
        }
        HirExprKind::LitChar(c) => Opnd::Lit(Val::Word(W::W32, (*c) as u64)),
        HirExprKind::LitStr(s) => {
            let bytes = s.as_bytes();
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(bytes.len());
            for i in 0usize..bytes.len() {
                args.push(Opnd::Lit(Val::Word(W::W8, bytes[i] as u64)));
            }
            let u8_ty = intern_core_shape(builder, TyShape::Word(W::W8));
            let arr_ty = intern_core_shape(builder, TyShape::Arr(u8_ty, bytes.len() as u64));
            emit1(builder, tag_structural_op(CoreOp::Make(arr_ty, 0u64)), args, arr_ty, span)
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
        // Code has no entry values: the block slot of `x` holds its current one.
        HirExprKind::Old(_) => {
            report_unsupported("`old(p)` is only supported in specifications", span);
            Opnd::Lit(Val::Unit)
        }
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
                        if (bid.index() as usize) < hir.bodies.len() && (hir.body(*bid).root.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, hir.body(*bid).root, loops, fuel - 1u32)
                        } else {
                            report_unsupported("a constant without a known value", span);
                            Opnd::Lit(Val::Unit)
                        }
                    }
                    // A unit struct is the only other item that is a value.
                    HirItemKind::Struct { fields, .. } => {
                        if fields.len() != 0usize {
                            report_unsupported("a struct constructor cannot be used as a value on the proving path", span);
                        }
                        Opnd::Lit(Val::Unit)
                    }
                    _ => {
                        report_unsupported("this item cannot be used as a value on the proving path", span);
                        Opnd::Lit(Val::Unit)
                    }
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
                    let tmp_lid = fresh_tmp(builder);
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
                    if *op == HirBinOp::Eq || *op == HirBinOp::Ne {
                        let mut why: Option<String> = Option::None;
                        if (lhs.index() as usize) < hir.exprs.len() {
                            let mut subst: Vec<(HirGenericId, HirTyId)> = Vec::new();
                            why = unmodelled_eq(hir, hir.expr(*lhs).ty, &mut subst, 32u32);
                        }
                        if why.is_none() && (rhs.index() as usize) < hir.exprs.len() {
                            let mut subst: Vec<(HirGenericId, HirTyId)> = Vec::new();
                            why = unmodelled_eq(hir, hir.expr(*rhs).ty, &mut subst, 32u32);
                        }
                        if let Option::Some(w) = why {
                            report_unsupported(w.as_str(), span.copy());
                            return Opnd::Lit(Val::Unit);
                        }
                    }
                    let mut op_ty_opt = if (lhs.index() as usize) < hir.exprs.len() {
                        let lty = peel_ref_ty(hir, hir.expr(*lhs).ty);
                        if (lty.index() as usize) < hir.types.len() {
                            hir_type_to_operand_ty(hir.ty(lty))
                        } else {
                            Option::None
                        }
                    } else {
                        Option::None
                    };
                    if op_ty_opt.is_none() && (rhs.index() as usize) < hir.exprs.len() {
                        let rty = peel_ref_ty(hir, hir.expr(*rhs).ty);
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
                    let is_cmp = match *op {
                        HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le | HirBinOp::Gt | HirBinOp::Ge => true,
                        _ => false,
                    };
                    let seq_cmp = is_cmp && match &op_ty_opt {
                        Option::Some(OperandTy::Str | OperandTy::Slice | OperandTy::Array) => true,
                        _ => false,
                    };
                    if seq_cmp {
                        if e.mode != HirMode::Ghost {
                            report_unsupported("non-decidable eq: comparing a str, slice or array is not modelled", span);
                        }
                        return Opnd::Lit(Val::Unit);
                    }
                    match op_ty_opt {
                        Option::Some(op_ty) => {
                            let explicit = match surf_tag {
                                Option::Some(st) => Option::Some(copy_tcb_surf_tag(st)),
                                Option::None => Option::None,
                            };
                            match resolve_hir_binop(*op, &op_ty, explicit, span.copy()) {
                                Option::Some(resolved) => {
                                    let is_bool = match op_ty { OperandTy::Bool => true, _ => false };
                                    if is_bool {
                                        if let CoreOp::Wrap(bin, _, _) = resolved.tagged.op {
                                            return emit_bool_bitwise(builder, bin, lhs_v, rhs_v, span);
                                        }
                                    }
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
                                    // Signed arithmetic on two constants is computed here, as the
                                    // machine computes it; an operation that traps is not folded.
                                    if e.mode != HirMode::Ghost {
                                        if let Option::Some(folded) = exec_fold_signed(hir, *op, *lhs, &lv2, *rhs, &rv2) {
                                            return folded;
                                        }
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
                            // HEAD of an aggregate is its variant or first word; the A64 back end
                            // refuses the comparisons where that is not the whole value.
                            let lhs_agg = opnd_is_agg(builder, &lhs_v);
                            let rhs_agg = opnd_is_agg(builder, &rhs_v);
                            if (*op == HirBinOp::Eq || *op == HirBinOp::Ne) && (lhs_agg || rhs_agg) {
                                let tag_ty = intern_core_shape(builder, TyShape::Word(W::W64));
                                let bool_ty = intern_core_shape(builder, TyShape::Bool);
                                let lv_cmp = if lhs_agg {
                                    emit1(builder, tag_structural_op(CoreOp::Tag), Vec::from([lhs_v]), tag_ty, span.copy())
                                } else {
                                    lhs_v
                                };
                                let rv_cmp = if rhs_agg {
                                    emit1(builder, tag_structural_op(CoreOp::Tag), Vec::from([rhs_v]), tag_ty, span.copy())
                                } else {
                                    rhs_v
                                };
                                let rel = if *op == HirBinOp::Eq { CmpRel::Eq } else { CmpRel::Ne };
                                emit1(
                                    builder,
                                    Tagged::new(CoreOp::Cmp(rel, Sg::U, W::W64), SurfTag::OpCmp(rel, Sg::U)),
                                    Vec::from([lv_cmp, rv_cmp]),
                                    bool_ty,
                                    span,
                                )
                            } else {
                                // Operands of unknown type: comparing or computing on them would
                                // model something other than the program.
                                report_unsupported("operator on a value whose type is not known", span);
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
                HirUnOp::Deref => {
                    refuse_user_deref(hir, *operand, &span);
                    val
                }
                HirUnOp::Ref => val,
                HirUnOp::MutRef => {
                    // The borrowed place may change behind the model's back.
                    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
                    let held = hold_opnd(builder, &val, word_ty);
                    havoc_place(hir, builder, *operand, false, span);
                    release_opnd(builder, held, val)
                }
                HirUnOp::Neg | HirUnOp::Not => {
                    let is_neg = match *op { HirUnOp::Neg => true, _ => false };
                    if is_neg && is_signed_min_magnitude(hir, *operand) {
                        return val;
                    }
                    // A negated signed constant is its two's complement; negating `MIN` traps.
                    if is_neg {
                        if let Opnd::Lit(Val::Word(_, v)) = &val {
                            if let Option::Some(Option::Some((Sg::S, w))) = spec_expr_int_kind(hir, *operand) {
                                if *v != (spec_width_max(w) >> 1u32) + 1u64 {
                                    return word_lit(w, 0u64.wrapping_sub(*v));
                                }
                            }
                        }
                    }
                    let mut op_ty_opt = if (operand.index() as usize) < hir.exprs.len() {
                        let oty = peel_ref_ty(hir, hir.expr(*operand).ty);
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
                        Option::None => {
                            report_unsupported("operator on a value whose type is not known", span);
                            val
                        }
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
            if (inner.index() as usize) < hir.exprs.len() {
                let sty = peel_ref_ty(hir, hir.expr(*inner).ty);
                let is_adt = (sty.index() as usize) < hir.types.len() && (match hir.ty(sty) {
                    HirType::Adt { .. } => true,
                    _ => false,
                });
                if is_adt {
                    // Discriminant values are not represented; only variant positions are.
                    report_unsupported("casting an enum or struct value", span);
                    return val;
                }
            }
            let mut src_opt = if (inner.index() as usize) < hir.exprs.len() {
                let sty = peel_ref_ty(hir, hir.expr(*inner).ty);
                if (sty.index() as usize) < hir.types.len() {
                    hir_type_to_operand_ty(hir.ty(sty))
                } else {
                    Option::None
                }
            } else {
                Option::None
            };
            let src_unknown = src_opt.is_none();
            // The source's static type: the model width of an untracked value defaults to 64 bits.
            let static_known = src_opt.is_some();
            let static_signed_w = match &src_opt {
                Option::Some(OperandTy::I8) => Option::Some(W::W8),
                Option::Some(OperandTy::I16) => Option::Some(W::W16),
                Option::Some(OperandTy::I32) => Option::Some(W::W32),
                Option::Some(OperandTy::I64) | Option::Some(OperandTy::Isize) => Option::Some(W::W64),
                _ => Option::None,
            };
            let static_lossy = if (target.index() as usize) < hir.types.len() {
                match (&src_opt, &hir_type_to_operand_ty(hir.ty(*target))) {
                    (Option::Some(s), Option::Some(d)) => !is_lossless_as_pair(s, d),
                    _ => false,
                }
            } else {
                false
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
            // Only the layout of the operand is known: a cast that looks lossy from it cannot be
            // judged.
            if src_unknown && *lossless {
                if let (Option::Some(s), Option::Some(d)) = (&src_opt, &dst_opt) {
                    if !is_lossless_as_pair(s, d) {
                        report_unsupported("`as` on a value whose type is not known", span.copy());
                        return val;
                    }
                }
            }
            // A `bool` as an integer: the register types allow `Widen` and `Trunc` on words only.
            if let (Option::Some(OperandTy::Bool), Option::Some(d)) = (&src_opt, &dst_opt) {
                if let Option::Some(dw) = operand_ty_width(d) {
                    let word_ty = intern_core_shape(builder, TyShape::Word(dw));
                    ensure_tree_sorted(&mut builder.sites);
                    return emit_select(builder, val, Opnd::Lit(Val::Word(dw, 1u64)), Opnd::Lit(Val::Word(dw, 0u64)), word_ty, span);
                }
            }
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
                // `u32::truncate(x)` of a signed `x` sign-extends, as the compiled code does.
                let sext_from = match static_signed_w {
                    Option::Some(fw) => if dw.bytes() > fw.bytes() { Option::Some(fw) } else { Option::None },
                    Option::None => Option::None,
                };
                if !static_known && dw.bytes() > sw.bytes() {
                    report_unmodelled_operator(e.mode, &e.span);
                }
                if sw == dw && sext_from.is_none() {
                    return val;
                }
                let out_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                    builder.ty_builder.intern_shape(TyShape::Word(dw), false, Option::None)
                } else {
                    res_ty
                };
                ensure_tree_sorted(&mut builder.sites);
                let op = match sext_from {
                    Option::Some(fw) => CoreOp::Widen(Sg::S, fw, dw),
                    Option::None => if sw.bytes() > dw.bytes() {
                        CoreOp::Trunc(sw, dw, PrimKey::Trunc(sw, dw))
                    } else {
                        CoreOp::Widen(Sg::U, sw, dw)
                    },
                };
                let outs = builder.emit_op(tag_structural_op(op), Vec::from([val]), Vec::from([out_ty]), span);
                return outs[0usize].clone();
            }
            // The type checker rejects lossy `as`, so `t12-lossy-as-cast` below is only the model
            // width of an untracked value. A cast lossy for the static types was never checked.
            if static_lossy {
                report_unmodelled_operator(e.mode, &e.span);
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
            // The walk proves what an executable call owes; a call of ghost code is proved here.
            builder.spec_sink.seen_calls.push(expr_id);
            if hir_is_ghost_callee(hir, *callee) {
                owe_ghost_code_here(hir, builder, expr_id);
            }
            lower_call(hir, builder, *callee, args, res_ty, loops, span, fuel - 1u32)
        }
        HirExprKind::CallValue { callee_expr, args } => {
            builder.spec_sink.seen_calls.push(expr_id);
            if (callee_expr.index() as usize) < hir.exprs.len() {
                if let HirExprKind::Field { base, field_name: Option::Some(fn_nm), .. } = &hir.expr(*callee_expr).kind {
                    let mut mname = String::new();
                    format_name_core(fn_nm, &mut mname);
                    let ms = mname.as_str();
                    let builtin = is_builtin_method(hir, *base, ms);
                    if builtin && ms == "len" && args.len() == 1usize {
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
                    if builtin && ms == "as_slice" && args.len() == 1usize {
                        return if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Unit)
                        };
                    }
                    if builtin && (ms == "wrapping_add" || ms == "wrapping_sub" || ms == "wrapping_mul" || ms == "saturating_add" || ms == "saturating_sub") && args.len() == 2usize {
                        let lhs_v = if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Word(W::W64, 0u64))
                        };
                        let held_ty = intern_core_shape(builder, TyShape::Word(W::W64));
                        let held_lhs = hold_opnd(builder, &lhs_v, held_ty);
                        let (rhs_id, _) = args[1usize];
                        let rhs_v = if (rhs_id.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, rhs_id, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Word(W::W64, 0u64))
                        };
                        let lhs_v = release_opnd(builder, held_lhs, lhs_v);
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
                        let signed = match spec_expr_int_kind(hir, *base) {
                            Option::Some(Option::Some((Sg::S, _))) => true,
                            _ => false,
                        };
                        if signed && (ms == "saturating_add" || ms == "saturating_sub") {
                            let bool_ty = if ty_table_topological_exec_table(&builder.ty_builder.types) {
                                builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                            } else {
                                res_ty
                            };
                            return emit_signed_saturating(builder, ms == "saturating_add", w, w_ty, bool_ty, cl, cr, span);
                        }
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
                    if builtin && ms == "is_empty" && args.len() == 1usize {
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
                    if builtin && (ms == "cast_unsigned" || ms == "cast_signed") && args.len() == 1usize {
                        return if (base.index() as usize) < hir.exprs.len() {
                            elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
                        } else {
                            Opnd::Lit(Val::Unit)
                        };
                    }
                    if builtin {
                        if let Option::Some(v) = lower_prim_method(hir, builder, *base, ms, args, res_ty, loops, span.copy(), fuel - 1u32) {
                            return v;
                        }
                    }
                    if let Option::Some(linked) = hir.linked_call(expr_id) {
                        return lower_linked_call(hir, builder, linked, args, res_ty, loops, span, fuel - 1u32);
                    }
                    return lower_unresolved_method(hir, builder, *base, fn_nm, args, res_ty, loops, span, fuel - 1u32);
                }
                let ce_ty = lower_or_unit_ty(hir, builder, hir.expr(*callee_expr).ty, hir.expr(*callee_expr).mode);
                let is_fn_val = match builder.ty_builder.types.get(ce_ty.index() as usize) {
                    Option::Some(TyShape::Fn) => true,
                    _ => false,
                };
                if !is_fn_val {
                    let mut ids: Vec<HirExprId> = Vec::with_capacity(args.len());
                    let mut copy: Vec<bool> = Vec::with_capacity(args.len());
                    for i in 0usize..args.len() {
                        let (arg_id, is_ghost_arg) = args[i];
                        if !is_ghost_arg && (arg_id.index() as usize) < hir.exprs.len() {
                            ids.push(arg_id);
                            copy.push(passes_by_value(hir, hir.expr(arg_id).ty));
                        }
                    }
                    let cargs = elab_args(hir, builder, &ids, &copy, loops, span.copy(), fuel - 1u32);
                    let eid = ExternId::from_raw(callee_expr.index() as u64);
                    ensure_tree_sorted(&mut builder.sites);
                    let outs = builder.emit_call(Callee::Extern(eid), cargs, Vec::from([res_ty]), span.copy());
                    let word_ty = intern_core_shape(builder, TyShape::Word(W::W64));
                    let held = hold_opnd(builder, &outs[0usize], word_ty);
                    for i in 0usize..ids.len() {
                        havoc_if_passed_mut(hir, builder, ids[i], span.copy());
                    }
                    return release_opnd(builder, held, outs[0usize].clone());
                }
            }
            let mut ids: Vec<HirExprId> = Vec::with_capacity(args.len() + 1usize);
            let mut copy: Vec<bool> = Vec::with_capacity(args.len() + 1usize);
            ids.push(*callee_expr);
            copy.push(false);
            for i in 0usize..args.len() {
                let (arg_id, is_ghost_arg) = args[i];
                if !is_ghost_arg && (arg_id.index() as usize) < hir.exprs.len() {
                    ids.push(arg_id);
                    copy.push(passes_by_value(hir, hir.expr(arg_id).ty));
                }
            }
            let vals = elab_args(hir, builder, &ids, &copy, loops, span.copy(), fuel - 1u32);
            if vals.len() == 0usize || builder.is_cur_sealed() {
                return Opnd::Lit(Val::Unit);
            }
            let target = vals[0usize].clone();
            let mut arg_opnds: Vec<CoreOpndX> = Vec::with_capacity(vals.len());
            for i in 1usize..vals.len() {
                arg_opnds.push(vals[i].clone());
            }
            ensure_tree_sorted(&mut builder.sites);
            let outs = builder.emit_call_ind(target, arg_opnds, Vec::from([res_ty]), span);
            outs[0usize].clone()
        }
        HirExprKind::Field { base, field_index, field_name, field_is_ghost } => {
            if *field_is_ghost && !hir.is_ty_linear(e.ty) {
                return Opnd::Lit(Val::Unit);
            }
            let base_v = if (base.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *base, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            };
            if *field_index == FIELD_UNRESOLVED {
                // An external struct: nothing is known about the value of the projection.  The
                // back end cannot know the layout either; the registered name keeps the program
                // from being compiled.
                let mname = unknown_field_name(field_name);
                let eid = ExternId::from_raw(FxHasher::new().write(mname.as_bytes()).finish());
                ensure_tree_sorted(&mut builder.names.extern_paths);
                let _ = builder.names.register_extern(eid, mname);
                ensure_tree_sorted(&mut builder.sites);
                // With the declared position, two reads of the same field still give one value.
                for i in 0usize..hir.extern_field_reads.len() {
                    if hir.extern_field_reads[i].0.index() == expr_id.index() {
                        let pos = hir.extern_field_reads[i].1;
                        let get = if hir.is_ty_linear(e.ty) { CoreOp::Take(pos) } else { CoreOp::Get(pos) };
                        let outs = builder.emit_op(tag_structural_op(get), Vec::from([base_v]), Vec::from([res_ty]), span);
                        return outs[0usize].clone();
                    }
                }
                let outs = builder.emit_call(Callee::Extern(eid), Vec::from([base_v]), Vec::from([res_ty]), span);
                return outs[0usize].clone();
            }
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
            lower_index(hir, builder, *base, *index, res_ty, loops, span, fuel - 1u32)
        }
        HirExprKind::Slice { base, lo, hi, inclusive } => {
            lower_slice(hir, builder, *base, *lo, *hi, *inclusive, res_ty, loops, span, fuel - 1u32)
        }
        HirExprKind::StructLit { item, fields } => {
            let is_enum = (*item).index() < u32::truncate(hir.items.len()) && match &hir.item(*item).kind {
                HirItemKind::Enum { .. } => true,
                _ => false,
            };
            let discr_val: u64 = if is_enum && fields.len() > 0usize { fields[0usize].0 as u64 } else { 0u64 };
            // Fields are evaluated in source order; `Make` operands are ordered by field index
            // (an enum literal lists its tag first, then payload slot `k` with index `k + 1`).
            let mut tmp_lids: Vec<HirLocalId> = Vec::with_capacity(fields.len());
            let mut raw_args: Vec<CoreOpndX> = Vec::with_capacity(fields.len());
            let mut src_tys: Vec<TyIx> = Vec::with_capacity(fields.len());
            let mut arg_slots: Vec<usize> = Vec::with_capacity(fields.len());
            let mut ghost_fs: Vec<(usize, CoreExpr)> = Vec::new();
            for i in 0usize..fields.len() {
                let (fidx, f_expr) = fields[i];
                if (f_expr.index() as usize) < hir.exprs.len() {
                    let fe = hir.expr(f_expr);
                    let is_ghost_blk = match &fe.kind { HirExprKind::GhostBlock(_) => true, _ => false };
                    let flin = if hir.is_ty_linear(fe.ty) { Linearity::Linear } else { Linearity::Discardable };
                    if !is_ghost_blk && classify_erasure(fe.mode, flin) != ErasureKind::EraseGhost {
                        let fv = elab_hir_expr_bounded(hir, builder, f_expr, loops, fuel - 1u32);
                        let fv = copy_for_new_owner(hir, builder, fv, Option::Some(f_expr), fe.ty, span.copy());
                        let fty = match cur_block_opnd_ty(builder, &fv) {
                            Option::Some(t) => t,
                            Option::None => lower_or_unit_ty(hir, builder, fe.ty, fe.mode),
                        };
                        let tlid = fresh_tmp(builder);
                        builder.env.bind(tlid, fv.clone(), fty, false, false);
                        tmp_lids.push(tlid);
                        raw_args.push(fv);
                        src_tys.push(fty);
                        arg_slots.push(if is_enum && i == 0usize { 0usize } else { fidx });
                    } else {
                        // The kernel model numbers ghost fields like the constructor fields.
                        let gidx = if is_enum && fidx > 0usize { fidx - 1usize } else { fidx };
                        let ge = lower_spec_expr_with_sink(hir, f_expr, &builder.env, &mut builder.spec_sink);
                        // A ghost field holds a word, like an executable one.
                        let variant = if is_enum { Option::Some(discr_val as usize) } else { Option::None };
                        let want = spec_field_kind(hir, expr_id, *item, variant, gidx);
                        let ge = spec_as_word(hir, f_expr, ge);
                        ghost_fs.push((gidx, spec_retype(hir, f_expr, ge, want)));
                        owe_here(builder);
                    }
                }
            }
            let mut max_slot: usize = 0usize;
            for ti in 0usize..arg_slots.len() {
                if arg_slots[ti] > max_slot { max_slot = arg_slots[ti]; }
            }
            let mut order: Vec<usize> = Vec::with_capacity(arg_slots.len());
            if !arg_slots.is_empty() {
                for slot in 0usize..max_slot.wrapping_add(1usize) {
                    for ti in 0usize..arg_slots.len() {
                        if arg_slots[ti] == slot { order.push(ti); }
                    }
                }
            }
            let mut arg_tys: Vec<TyIx> = Vec::with_capacity(order.len());
            for oi in 0usize..order.len() {
                arg_tys.push(src_tys[order[oi]]);
            }
            let eff_res_ty = builder.ty_builder.widen_agg(res_ty, arg_tys.as_slice(), is_enum);
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(order.len());
            for oi in 0usize..order.len() {
                let ti = order[oi];
                let av = match builder.env.lookup(tmp_lids[ti]) {
                    Option::Some(slot) => slot.opnd.clone(),
                    Option::None => raw_args[ti].clone(),
                };
                args.push(av);
            }
            for ti in 0usize..tmp_lids.len() {
                builder.env.unbind(tmp_lids[ti]);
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
            if !is_enum {
                record_struct_invariants(hir, builder, *item, &outs[0usize]);
            }
            outs[0usize].clone()
        }
        HirExprKind::TupleLit(es) => {
            let mut tmp_lids: Vec<HirLocalId> = Vec::with_capacity(es.len());
            let mut raw_args: Vec<CoreOpndX> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                if (es[i].index() as usize) < hir.exprs.len() {
                    let fe = hir.expr(es[i]);
                    let fv = elab_hir_expr_bounded(hir, builder, es[i], loops, fuel - 1u32);
                    let fv = copy_for_new_owner(hir, builder, fv, Option::Some(es[i]), fe.ty, span.copy());
                    let fty = match cur_block_opnd_ty(builder, &fv) {
                        Option::Some(t) => t,
                        Option::None => lower_or_unit_ty(hir, builder, fe.ty, fe.mode),
                    };
                    let tlid = fresh_tmp(builder);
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
            // `ArrSplat` holds a `u32`: a longer count would give the model another length.
            if *count > 0xffff_ffffu64 {
                report_unsupported("repeating a value 2^32 or more times", span);
                return elem_v;
            }
            let mut elem_subst: Vec<(HirGenericId, HirTyId)> = Vec::new();
            let elem_owns_arrays = (elem.index() as usize) < hir.exprs.len()
                && array_ownership(hir, hir.expr(*elem).ty, &mut elem_subst, 16u32) != 0u8;
            if elem_owns_arrays && *count > 1u64 {
                // Each element needs its own arrays, so the splat is a literal of copies.
                if *count > 64u64 {
                    report_unsupported("repeating a value that holds arrays more than 64 times", span);
                    return elem_v;
                }
                let elem_hty = hir.expr(*elem).ty;
                let mut copies: Vec<CoreOpndX> = Vec::new();
                let mut k: u64 = 0u64;
                while k < *count decreases *count - k {
                    let c = copy_for_new_owner(hir, builder, elem_v.clone(), Option::None, elem_hty, span.copy());
                    copies.push(c);
                    k = k + 1u64;
                }
                return emit_make(builder, arr_ty, 0u64, copies, Option::None, e.ty, span);
            }
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::ArrSplat(u32::truncate(*count))),
                Vec::from([elem_v]),
                Vec::from([arr_ty]),
                span,
            );
            outs[0usize].clone()
        }
        HirExprKind::ArrayLit(es) => {
            let mut ids: Vec<HirExprId> = Vec::with_capacity(es.len());
            let mut copy: Vec<bool> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                if (es[i].index() as usize) < hir.exprs.len() {
                    ids.push(es[i]);
                    copy.push(true);
                }
            }
            let args = elab_args(hir, builder, &ids, &copy, loops, span.copy(), fuel - 1u32);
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
            builder.modeled_writes.push(expr_id);
            lower_assign(hir, builder, *lhs, *rhs, compound, loops, span, fuel - 1u32);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Block { stmts, tail } => {
            lower_block(hir, builder, stmts, *tail, loops, span, fuel - 1u32)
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
            if let Option::Some(p) = spec_take_owed(&mut builder.spec_sink) {
                builder.point_pres.push((Pt::new(head_blk.raw(), 0u32), p));
            }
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
                defer_depth: builder.defers.len(),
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
            if let Option::Some(p) = spec_take_owed(&mut builder.spec_sink) {
                builder.point_pres.push((Pt::new(head_blk.raw(), 0u32), p));
            }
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
                defer_depth: builder.defers.len(),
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
            let cut_lbl = match label {
                Option::Some(n) => {
                    let mut s = String::new();
                    format_name_core(n, &mut s);
                    Option::Some(s)
                }
                Option::None => Option::None,
            };
            lower_for(hir, builder, *loop_id, cut_lbl, *pat, *iter_expr, invariants, *decreases, *body, res_ty, loops, span, fuel - 1u32)
        }
        HirExprKind::Match { scrutinee, arms } => {
            lower_match(hir, builder, e.ty, res_ty, *scrutinee, arms, loops, span, fuel - 1u32)
        }
        HirExprKind::Return { value } => {
            lower_return(hir, builder, *value, loops, span, fuel - 1u32);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Break { target, value } => {
            lower_loop_exit(hir, builder, true, *target, *value, loops, span, fuel - 1u32);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Continue { target } => {
            lower_loop_exit(hir, builder, false, *target, Option::None, loops, span, fuel - 1u32);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Trap(kind) => {
            if !builder.is_cur_sealed() {
                ensure_tree_sorted(&mut builder.sites);
                builder.seal_trap(*kind);
            }
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Unreachable | HirExprKind::Todo => {
            if !builder.is_cur_sealed() {
                ensure_tree_sorted(&mut builder.sites);
                builder.seal_trap(TrapKind::Unreachable);
            }
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::GhostBlock(inner) => {
            if hir.is_ty_linear(e.ty) && (inner.index() as usize) < hir.exprs.len() {
                elab_hir_expr_bounded(hir, builder, *inner, loops, fuel - 1u32)
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::TryOp { expr: inner, lower } => {
            lower_try(hir, builder, *inner, lower, res_ty, loops, span, fuel - 1u32)
        }
        HirExprKind::Closure { body, .. } => {
            let inert = (body.index() as usize) < hir.bodies.len() && {
                let b = hir.body(*body);
                closure_body_inert(hir, b.root, &b.params, 64u32)
            };
            if !inert {
                report_unsupported("a closure that does more than read values and store them through its parameters", span);
            }
            Opnd::Lit(Val::Unit)
        }
        // Proof terms have no run-time value.
        HirExprKind::ByExpr(_) | HirExprKind::Calc { .. } | HirExprKind::Induction { .. } => Opnd::Lit(Val::Unit),
        _ => {
            report_unsupported("this construct is not supported on the proving path", span);
            Opnd::Lit(Val::Unit)
        }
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
        report_unsupported("statement nested too deeply to model", hir.stmt(stmt_id).span.copy());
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
                            // A bound value is a value of the local's type.
                            let kind = match hir.get_local(*local) {
                                Option::Some(l) => spec_ty_int_kind(hir, l.ty),
                                Option::None => Option::None,
                            };
                            let ge_raw = spec_operand(hir, *init, ge_raw, kind);
                            owe_here(builder);
                            let ge0 = if builder.current == builder.entry {
                                promote_entry_params_to_old(ge_raw, 32u32)
                            } else {
                                ge_raw
                            };
                            let ge = if core_expr_is_block_relative(&ge0, 64u32) {
                                let slot = CORE_GHOST_SNAPSHOT_BASE.wrapping_add(u32::truncate(builder.ghost_defs.len()));
                                let cur_b = builder.current.raw() as usize;
                                let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
                                builder.ghost_defs.push((Pt::new(builder.current.raw(), at), slot, ge0));
                                CoreExpr::Val(CoreOpnd::Param(slot))
                            } else {
                                ge0
                            };
                            builder.env.ghost_exprs.push((*local, ge));
                        }
                    }
                    return;
                }
                // What the binding takes its value from: the borrowed place where a `&mut` is
                // bound as a `&`.
                let mut src = *init;
                if else_block.is_none() && (pat.index() as usize) < hir.pats.len() {
                    if let HirPatKind::Binding { local: p_lid, .. } = &hir.pat(*pat).kind {
                        if let Option::Some(place) = mut_ref_source(hir, *init) {
                            let declared = match hir.get_local(*p_lid) {
                                Option::Some(l) => hir.get_ty(l.ty),
                                Option::None => Option::None,
                            };
                            match declared {
                                // The `&mut` is downgraded: the binding is a shared reference to
                                // the value it borrows and no alias of it.
                                Option::Some(HirType::Ref { .. }) => {
                                    builder.shared_views.push(*p_lid);
                                    src = place;
                                }
                                // A binding of no known type takes the `&mut` type it is given.
                                Option::Some(HirType::MutRef(_)) | Option::Some(HirType::Error) => {
                                    if let Option::Some((root_lid, fpath)) = extract_mut_alias_target(hir, builder, place, 16u32) {
                                        // `let r = p;` with `p: &mut T` reborrows the same place.
                                        if let HirExprKind::Unary { .. } = &init_e.kind {
                                            emit_mut_havoc_local(builder, root_lid, false, st.span.copy());
                                        }
                                        builder.mut_aliases.push((*p_lid, root_lid, fpath));
                                        return;
                                    }
                                }
                                _ => {
                                    report_unsupported("a `&mut` bound as neither `&mut` nor `&`", st.span.copy());
                                }
                            }
                        }
                    }
                }
                let val = elab_hir_expr_bounded(hir, builder, src, loops, fuel - 1u32);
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
                lower_let_pattern(hir, builder, *pat, *init, val, ty, *else_block, loops, st.span.copy(), fuel - 1u32);
            }
        }
        HirStmtKind::Expr { expr, has_semi: _ } => {
            if (expr.index() as usize) < hir.exprs.len() {
                let ex = hir.expr(*expr);
                let lin = if hir.is_ty_linear(ex.ty) { Linearity::Linear } else { Linearity::Discardable };
                if classify_erasure(ex.mode, lin) != ErasureKind::EraseGhost {
                    let _ = elab_hir_expr_bounded(hir, builder, *expr, loops, fuel - 1u32);
                } else {
                    owe_ghost_code_here(hir, builder, *expr);
                }
            }
        }
        HirStmtKind::GhostStmt(expr) => {
            if (expr.index() as usize) < hir.exprs.len() {
                let ex = hir.expr(*expr);
                if hir.is_ty_linear(ex.ty) {
                    let _ = elab_hir_expr_bounded(hir, builder, *expr, loops, fuel - 1u32);
                } else {
                    record_ghost_hints_at_cur_pt(hir, builder, *expr, true, 16u32);
                    owe_ghost_code_here(hir, builder, *expr);
                }
            }
        }
        HirStmtKind::Assert { label: _, prop, by_step } => {
            owe_assert_here(hir, builder, *prop, by_step);
            record_assert_at_cur_pt(hir, builder, *prop, by_step, 16u32);
        }
        HirStmtKind::Defer(body) => {
            builder.defers.push(*body);
        }
        HirStmtKind::LocalItem(_) => {}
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

fn builder_point(builder: &CoreFunBuilder) -> Pt {
    let cur_b = builder.current.raw() as usize;
    let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
    Pt::new(builder.current.raw(), at)
}

/// What the calls lowered since the last take owe is proved at the current point.
fn owe_here(builder: &mut CoreFunBuilder) with Alloc {
    if let Option::Some(p) = spec_take_owed(&mut builder.spec_sink) {
        let pt = builder_point(builder);
        builder.point_pres.push((pt, p));
    }
    let lemmas = replace(&mut builder.spec_sink.lemma_owed, Vec::new());
    for i in 0usize..lemmas.len() {
        let pt = builder_point(builder);
        builder.lemma_pres.push((pt, lemmas[i].0, lemmas[i].1.clone()));
    }
}

/// Lowers ghost code no value is taken from, proving here what its calls owe.
fn owe_ghost_code_here(hir: &HirArena, builder: &mut CoreFunBuilder, eid: HirExprId) with Diag + Alloc {
    if (eid.index() as usize) >= hir.exprs.len() { return; }
    let outer_split = replace(&mut builder.spec_sink.split_lemmas, true);
    let _ = lower_spec_expr_with_sink(hir, eid, &builder.env, &mut builder.spec_sink);
    builder.spec_sink.split_lemmas = outer_split;
    owe_here(builder);
}

/// What the calls of an `assert` statement and its `by` block owe, proved before the `assert`.
fn owe_assert_here(hir: &HirArena, builder: &mut CoreFunBuilder, prop: HirExprId, by_step: &Option<HirByStep>) with Diag + Alloc {
    let outer = builder.spec_sink.guards.len();
    let outer_split = replace(&mut builder.spec_sink.split_lemmas, true);
    if let Option::Some(HirByStep::ProofExpr(pe)) = by_step {
        spec_guard_by_asserts(hir, *pe, &builder.env, &mut builder.spec_sink, 256u32);
    }
    owe_ghost_code_here(hir, builder, prop);
    builder.spec_sink.split_lemmas = outer_split;
    builder.spec_sink.guards.truncate(outer);
}

/// Records what ghost code contributes at the current point: its `assert`s, its lemma calls, and,
/// where `writes` says its writes happen, its writes to ghost fields.
fn record_ghost_hints_at_cur_pt(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    eid: HirExprId,
    writes: bool,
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
            let mut writes_here = writes;
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Assert { prop, by_step, .. } => {
                            record_assert_at_cur_pt(hir, builder, *prop, by_step, next);
                        }
                        HirStmtKind::GhostStmt(ge) | HirStmtKind::Expr { expr: ge, .. } => {
                            record_ghost_hints_at_cur_pt(hir, builder, *ge, writes_here, next);
                        }
                        // A later write could name the binding, which is not bound here.
                        HirStmtKind::Let { .. } => { writes_here = false; }
                        _ => {}
                    }
                }
            }
            if let Option::Some(te) = tail {
                record_ghost_hints_at_cur_pt(hir, builder, *te, writes_here, next);
            }
        }
        HirExprKind::GhostBlock(inner) => {
            record_ghost_hints_at_cur_pt(hir, builder, *inner, writes, next);
        }
        HirExprKind::Assign { lhs, rhs, compound: Option::None } => {
            if writes && model_ghost_field_write(hir, builder, *lhs, *rhs, hir.expr(eid).span.copy()) {
                builder.modeled_writes.push(eid);
            }
        }
        HirExprKind::Call { .. } | HirExprKind::CallValue { .. } => {
            // What the call owes is proved with the whole statement it sits in.
            let owed = builder.spec_sink.owed.len();
            let ce = lower_spec_expr_with_sink(hir, eid, &builder.env, &mut builder.spec_sink);
            builder.spec_sink.owed.truncate(owed);
            builder.point_asserts.push(CorePointAssert {
                fid: builder.fun_id,
                pt,
                expr: ce,
                unfold_names: Vec::new(),
                is_lemma: true,
                call_id: eid.index(),
                src_at: hir.expr(eid).span.col,
            });
        }
        _ => {}
    }
}

/// Models `ghost p.g = e`, where `p` is a local or a field path below one and `g` a ghost field of
/// the struct at `p`: the struct is rebuilt with `Make`, its executable fields read back unchanged
/// and `g` holding `e`, and written back like any other struct value. False where this is not
/// modelled, and then nothing is written.
fn model_ghost_field_write(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    lhs: HirExprId,
    rhs: HirExprId,
    span: SourceSpan,
) -> bool with Diag + Alloc {
    if builder.is_cur_sealed() {
        return true;
    }
    if (lhs.index() as usize) >= hir.exprs.len() || (rhs.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let HirExprKind::Field { base, field_index, .. } = &hir.expr(lhs).kind else { return false; };
    let g = *field_index;
    if g == FIELD_UNRESOLVED || (base.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let Option::Some((root, path)) = extract_mut_alias_target(hir, builder, *base, 16u32) else { return false; };
    if (root.index() as usize) >= hir.locals.len() || is_mut_ref_bind(builder, root) || builder.env.lookup(root).is_none() {
        return false;
    }
    let loc = hir.local(root);
    let shared = (loc.ty.index() as usize) < hir.types.len() && match hir.ty(loc.ty) {
        HirType::Ref { .. } => true,
        _ => false,
    };
    if loc.mode == HirMode::Ghost || shared {
        return false;
    }
    // The path holds executable struct values, not references into other ones.
    let mut t = loc.ty;
    for pi in 0usize..path.len() {
        let Option::Some((is_ghost, fty)) = struct_field(hir, t, path[pi]) else { return false; };
        if is_ghost || (fty.index() as usize) >= hir.types.len() {
            return false;
        }
        match hir.ty(fty) {
            HirType::Ref { .. } | HirType::MutRef(_) | HirType::RawPtr { .. } => return false,
            _ => {}
        }
        t = fty;
    }
    let st = peel_ref_ty(hir, t);
    let bst = peel_ref_ty(hir, place_ty(hir, *base));
    if (st.index() as usize) >= hir.types.len() || (bst.index() as usize) >= hir.types.len() || hir.is_ty_linear(st) {
        return false;
    }
    let HirType::Adt { item, .. } = hir.ty(st) else { return false; };
    let same = match hir.ty(bst) {
        HirType::Adt { item: b, .. } => b.index() == item.index(),
        _ => false,
    };
    if !same || (item.index() as usize) >= hir.items.len() {
        return false;
    }
    let HirItemKind::Struct { fields, .. } = &hir.item(*item).kind else { return false; };
    // Executable fields come first and are the value's shape; erased ghost ones follow.
    let mut n_exec: usize = 0usize;
    for i in 0usize..fields.len() {
        let Option::Some((is_ghost, fty)) = struct_field(hir, st, i) else { return false; };
        if (fty.index() as usize) >= hir.types.len() || hir.is_ty_linear(fty)
            || hir.field(fields[i]).linearity == Linearity::Linear
        {
            return false;
        }
        if !is_ghost {
            if n_exec != i {
                return false;
            }
            n_exec += 1usize;
        }
    }
    if g < n_exec || g >= fields.len() {
        return false;
    }
    let old = read_local_field_path(builder, root, path.as_slice(), span.copy());
    let Option::Some(sty) = cur_block_opnd_ty(builder, &old) else { return false; };
    let mut exec_tys: Vec<TyIx> = Vec::with_capacity(n_exec);
    match builder.ty_builder.types.get(sty.index() as usize) {
        Option::Some(TyShape::Agg(fs)) => {
            for i in 0usize..fs.len() {
                if let Option::Some(ft) = fs.get(i) {
                    exec_tys.push(*ft);
                }
            }
        }
        _ => return false,
    }
    if exec_tys.len() != n_exec {
        return false;
    }
    let mut args: Vec<CoreOpndX> = Vec::with_capacity(n_exec);
    for i in 0usize..n_exec {
        args.push(emit1(builder, tag_structural_op(CoreOp::Get(u32::truncate(i))), Vec::from([old.clone()]), exec_tys[i], span.copy()));
    }
    let value = lower_spec_expr_with_sink(hir, rhs, &builder.env, &mut builder.spec_sink);
    let cur_b = builder.current.raw() as usize;
    let make_at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
    let make_pt = Pt::new(builder.current.raw(), make_at);
    for j in n_exec..fields.len() {
        let field_value = if j == g {
            value.clone()
        } else {
            CoreExpr::Op(SpecOp::WordOp(CoreOp::Get(u32::truncate(j))), Vec::from([CoreExpr::Val(core_opnd_from_exec(&old))]))
        };
        builder.ghost_field_exprs.push((make_pt, j, field_value));
    }
    builder.make_metas.push(CoreMakeMeta {
        fid: builder.fun_id,
        pt: make_pt,
        item_opt: Option::Some(*item),
        discr: 0u64,
        res_hir_ty: st,
    });
    let new = emit1(builder, tag_structural_op(CoreOp::Make(sty, 0u64)), args, sty, span.copy());
    record_struct_invariants(hir, builder, *item, &new);
    write_local_field_path(hir, builder, root, path.as_slice(), new, span);
    true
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
            record_ghost_hints_at_cur_pt(hir, builder, *pe, false, fuel - 1u32);
        }
    }
    let cur_b = builder.current.raw() as usize;
    let at = if cur_b < builder.drafts.len() { u32::truncate(builder.drafts[cur_b].body.len()) } else { 0u32 };
    let pt = Pt::new(builder.current.raw(), at);
    // What its calls owe is proved with the whole statement (`owe_assert_here`).
    let owed = builder.spec_sink.owed.len();
    let ce = lower_spec_expr_with_sink(hir, prop, &builder.env, &mut builder.spec_sink);
    builder.spec_sink.owed.truncate(owed);
    builder.point_asserts.push(CorePointAssert {
        fid: builder.fun_id,
        pt,
        expr: ce,
        unfold_names: unfolds,
        is_lemma: false,
        call_id: 0xffff_ffffu32,
        src_at: hir.expr(prop).span.col,
    });
    builder.checked_asserts.push(prop);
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
    elab_hir_expr_bounded(hir, builder, expr_id, &mut loops, 1024u32)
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
    /// Function-level `decreases` components per function, over entry parameters.
    pub fn_decreases: Vec<(FunId, Vec<CoreExpr>)>,
    /// Source parameter indices of erased ghost parameters, in ghost slot order (`1000 + g`).
    pub fn_ghost_params: Vec<(FunId, Vec<usize>)>,
    /// Loop-head blocks of `for x in lo..hi` loops.
    pub range_for_heads: Vec<(FunId, u32)>,
    /// Constructs with no faithful Core0 model; a verified function containing one fails.
    pub unverified_sites: Vec<(FunId, String)>,
    /// Struct `invariant` obligations `(fid, pt, expr)`, evaluated at `pt`.
    pub make_invariants: Vec<(FunId, Pt, CoreExpr)>,
    /// What the calls in a function's `requires` and `decreases` owe `(fid, clause, expr)`: proved
    /// before `requires` number `clause` is assumed, or after all of them.
    pub entry_pres: Vec<(FunId, usize, CoreExpr)>,
    /// What the calls in a function's `ensures` owe, proved at each return.
    pub return_pres: Vec<(FunId, CoreExpr)>,
    /// What the calls in ghost code and loop clauses owe, proved at `pt`.
    pub point_pres: Vec<(FunId, Pt, CoreExpr)>,
    /// What the `law` calls of ghost statements owe at `pt`, by call expression.
    pub lemma_pres: Vec<(FunId, Pt, u32, CoreExpr)>,
    /// Functions of other files called in specification positions.
    pub foreign_spec_calls: Vec<String>,
    /// Ghost snapshot definitions, evaluated at their point before anything else there.
    pub ghost_defs: Vec<CoreGhostDef>,
    /// Functions of other files of a `--file` run, called from here, that write through `&mut`
    /// or call one that does: they have no model.
    pub linked_misreads: Vec<u64>,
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
            fn_decreases,
            fn_ghost_params,
            range_for_heads,
            unverified_sites,
            make_invariants,
            entry_pres,
            return_pres,
            point_pres,
            lemma_pres,
            foreign_spec_calls,
            ghost_defs,
            linked_misreads,
            error_count: _,
        } = self;
        let _ = (prog, names, item_funs, spec_ext_names, fn_ret_meta, fn_mut_params, mut_havoc_pts, ghost_field_exprs, quant_metas, point_asserts, make_metas, ghost_call_args, short_circuit_blks);
        let _ = (fn_decreases, fn_ghost_params, range_for_heads, unverified_sites, make_invariants, ghost_defs, linked_misreads);
        let _ = (entry_pres, return_pres, point_pres, lemma_pres, foreign_spec_calls);
    }
}

/// The components of a function `decreases` clause over the entry parameters.
fn lower_fn_decreases(
    hir: &HirArena,
    cid: HirClauseId,
    env: &BlockEnv,
    sink: &mut CoreSpecSink,
) -> Vec<CoreExpr> with Diag + Alloc {
    let mut out: Vec<CoreExpr> = Vec::new();
    if (cid.index() as usize) >= hir.clauses.len() {
        return out;
    }
    let ex = hir.clause(cid).expr;
    if (ex.index() as usize) >= hir.exprs.len() {
        out.push(core_unsupported());
        return out;
    }
    match &hir.expr(ex).kind {
        HirExprKind::TupleLit(es) => {
            for i in 0usize..es.len() {
                out.push(lower_spec_expr_with_sink(hir, es[i], env, sink));
            }
        }
        _ => out.push(lower_spec_expr_with_sink(hir, ex, env, sink)),
    }
    out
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
    let mut fn_decreases: Vec<(FunId, Vec<CoreExpr>)> = Vec::new();
    let mut fn_ghost_params: Vec<(FunId, Vec<usize>)> = Vec::new();
    let mut range_for_heads: Vec<(FunId, u32)> = Vec::new();
    let mut unverified_sites: Vec<(FunId, String)> = Vec::new();
    let mut make_invariants: Vec<(FunId, Pt, CoreExpr)> = Vec::new();
    let mut ghost_defs: Vec<CoreGhostDef> = Vec::new();
    let mut checked_asserts: Vec<HirExprId> = Vec::new();
    let mut entry_pres: Vec<(FunId, usize, CoreExpr)> = Vec::new();
    let mut return_pres: Vec<(FunId, CoreExpr)> = Vec::new();
    let mut point_pres: Vec<(FunId, Pt, CoreExpr)> = Vec::new();
    let mut lemma_pres: Vec<(FunId, Pt, u32, CoreExpr)> = Vec::new();
    let mut foreign_spec_calls: Vec<String> = Vec::new();
    let mut crate_sink = CoreSpecSink::new();
    let mut error_count: usize = 0usize;

    // Constructs HIR lowering could not represent faithfully: nothing built from them is proved
    // or compiled.
    for ui in 0usize..hir.unsupported.len() {
        let u = &hir.unsupported[ui];
        if u.ghost_item {
            continue;
        }
        error_count += 1usize;
        Diag::report(Diagnostic {
            code: String::from_str("unsupported-construct"),
            severity: DiagSeverity::Error,
            message: u.msg.clone(),
            span: Option::Some(u.span.copy()),
            obligation: Option::None,
            help: Option::None,
        });
    }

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
                let mut ghost_param_srcs: Vec<usize> = Vec::new();
                crate_sink.entry_slots.clear();
                crate_sink.result_lids.clear();
                crate_sink.guards.clear();
                crate_sink.owed.clear();
                crate_sink.seen_calls.clear();
                crate_sink.accounted.clear();
                crate_sink.foreign_calls.clear();
                for ri in 0usize..ret_parts.len() {
                    if let Option::Some(rbid) = ret_parts[ri].binder {
                        crate_sink.result_lids.push((rbid, u32::truncate(ri)));
                    }
                }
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
                                    crate_sink.entry_slots.push((pid, slot_idx));
                                }
                                Option::None => {
                                    if loc.mode == HirMode::Ghost {
                                        let gslot = 1000u32 + ghost_param_idx;
                                        ghost_param_idx += 1u32;
                                        entry_env.ghost_exprs.push((pid, CoreExpr::Val(CoreOpnd::Param(gslot))));
                                        crate_sink.entry_slots.push((pid, gslot));
                                        ghost_param_srcs.push(p_i);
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
                let mut fn_dec: Vec<CoreExpr> = Vec::new();
                // What the calls in each clause owe, proved where the clause stands.
                let mut fn_entry_pres: Vec<(usize, CoreExpr)> = Vec::new();
                let mut fn_return_pres: Vec<CoreExpr> = Vec::new();
                for c_i in 0usize..clauses.len()
                    invariant tree_entries_sorted(clause_name_map.view())
                {
                    let cid = clauses[c_i];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let hc = hir.clause(cid);
                        if hc.kind == ClauseKind::Decreases {
                            fn_dec = lower_fn_decreases(hir, cid, &entry_env, &mut crate_sink);
                            if let Option::Some(p) = spec_take_owed(&mut crate_sink) {
                                fn_entry_pres.push((0xffff_ffff_ffff_ffffusize, p));
                            }
                            continue;
                        }
                        let cl = lower_hir_clause_with_sink(hir, cid, &entry_env, &mut crate_sink);
                        if let Option::Some(p) = spec_take_owed(&mut crate_sink) {
                            match hc.kind {
                                ClauseKind::Requires => fn_entry_pres.push((contract.pre.len(), p)),
                                ClauseKind::Ensures | ClauseKind::Exits => fn_return_pres.push(p),
                                _ => fn_entry_pres.push((0xffff_ffff_ffff_ffffusize, p)),
                            }
                        }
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
                        elab_hir_expr_bounded(hir, &mut builder, root_expr, &mut loop_stack, 1024u32)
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
                for ri in 0usize..builder.range_for_heads.len() {
                    range_for_heads.push((fun_id, builder.range_for_heads[ri]));
                }
                for i in 0usize..fn_entry_pres.len() {
                    entry_pres.push((fun_id, fn_entry_pres[i].0, fn_entry_pres[i].1.clone()));
                }
                for i in 0usize..fn_return_pres.len() {
                    return_pres.push((fun_id, fn_return_pres[i].clone()));
                }
                for i in 0usize..builder.point_pres.len() {
                    point_pres.push((fun_id, builder.point_pres[i].0, builder.point_pres[i].1.clone()));
                }
                for i in 0usize..builder.lemma_pres.len() {
                    lemma_pres.push((fun_id, builder.lemma_pres[i].0, builder.lemma_pres[i].1, builder.lemma_pres[i].2.clone()));
                }
                // Constructs lowering drops would otherwise be accepted unchecked.
                let scan = scan_hir_tree(hir, root_expr);
                if scan.opaque {
                    builder.unverified.push(String::from_str("`calc` and `induction` blocks in executable code are not checked"));
                }
                if scan.mutates_ghost {
                    builder.unverified.push(String::from_str("an update of a ghost local is not modelled"));
                }
                for i in 0usize..scan.asserts.len() {
                    if !expr_id_listed(&builder.checked_asserts, scan.asserts[i]) {
                        builder.unverified.push(String::from_str("`assert` is not checked where it sits (in a ghost `if`, `match` or loop)"));
                        break;
                    }
                }
                for i in 0usize..scan.ghost_writes.len() {
                    if !expr_id_listed(&builder.modeled_writes, scan.ghost_writes[i]) {
                        builder.unverified.push(String::from_str("an update of ghost state is not modelled here (only `ghost p.g = e` on a ghost field `g` is)"));
                        break;
                    }
                }
                let mut clause_scan = new_hir_scan();
                for c_i in 0usize..clauses.len() {
                    scan_hir_clause(hir, clauses[c_i], &mut clause_scan, 4096u32);
                }
                for i in 0usize..clause_scan.asserts.len() {
                    if !expr_id_listed(&builder.checked_asserts, clause_scan.asserts[i]) {
                        builder.unverified.push(String::from_str("`assert` in a contract clause is not checked"));
                        break;
                    }
                }
                // A call whose `requires` no proof point holds would pass without it.
                let mut unmet = false;
                let ncalls = scan.calls.len() + clause_scan.calls.len();
                for i in 0usize..ncalls {
                    let c = if i < scan.calls.len() { scan.calls[i] } else { clause_scan.calls[i - scan.calls.len()] };
                    if expr_id_listed(&builder.spec_sink.seen_calls, c) { continue; }
                    if hir_call_owes(hir, c) {
                        unmet = true;
                    } else if let Option::Some(path) = hir_call_foreign_path(hir, c) {
                        builder.spec_sink.foreign_calls.push(path);
                    }
                }
                if unmet {
                    builder.unverified.push(String::from_str("a call in ghost code whose `requires` is not checked"));
                }
                let mut by_name: Vec<String> = Vec::new();
                let in_body = ghost_unchecked(hir, &scan, false, &builder.spec_sink.accounted, &mut by_name, 16u32);
                let in_clauses = ghost_unchecked(hir, &clause_scan, true, &builder.spec_sink.accounted, &mut by_name, 16u32);
                if !in_body.is_empty() { builder.unverified.push(in_body); }
                if !in_clauses.is_empty() { builder.unverified.push(in_clauses); }
                for i in 0usize..by_name.len() { builder.spec_sink.foreign_calls.push(by_name[i].clone()); }
                for i in 0usize..builder.spec_sink.foreign_calls.len() {
                    let f = builder.spec_sink.foreign_calls[i].clone();
                    let mut known = false;
                    for k in 0usize..foreign_spec_calls.len() {
                        if foreign_spec_calls[k].as_str() == f.as_str() { known = true; break; }
                    }
                    if !known { foreign_spec_calls.push(f); }
                }
                for i in 0usize..builder.checked_asserts.len() { checked_asserts.push(builder.checked_asserts[i]); }
                let mut fn_unverified = replace(&mut builder.unverified, Vec::new());
                for u in fn_unverified.into_iter() { unverified_sites.push((fun_id, u)); }
                for mi in 0usize..builder.make_invariants.len() {
                    make_invariants.push((fun_id, builder.make_invariants[mi].0, builder.make_invariants[mi].1.clone()));
                }
                for gi in 0usize..builder.ghost_defs.len() {
                    ghost_defs.push(CoreGhostDef {
                        fid: fun_id,
                        pt: builder.ghost_defs[gi].0,
                        slot: builder.ghost_defs[gi].1,
                        expr: builder.ghost_defs[gi].2.clone(),
                    });
                }
                crate_sink = replace(&mut builder.spec_sink, CoreSpecSink::new());
                crate_sink.entry_slots.clear();
                crate_sink.result_lids.clear();
                let (fun_arena, core_names) = builder.finish();
                let _ = prog.insert_fun(fun_id, fun_arena);
                let _ = names.insert(fun_id, core_names);
                item_funs.push((item.id, fun_id));
                fn_ret_meta.push((fun_id, ret_binder_name, lowered_ret_ty));
                if !cur_mut_params.is_empty() {
                    fn_mut_params.push((fun_id, cur_mut_params));
                }
                if !fn_dec.is_empty() {
                    fn_decreases.push((fun_id, fn_dec));
                }
                if !ghost_param_srcs.is_empty() {
                    fn_ghost_params.push((fun_id, ghost_param_srcs));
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

    // A constant's initializer is lowered where the constant is used.
    for idx in 0usize..hir.items.len() {
        if let HirItemKind::Const { body: Option::Some(bid), .. } = &hir.items[idx].kind {
            if (bid.index() as usize) < hir.bodies.len() {
                let scan = scan_hir_tree(hir, hir.body(*bid).root);
                for i in 0usize..scan.asserts.len() {
                    if !expr_id_listed(&checked_asserts, scan.asserts[i]) {
                        let fid = fun_id_for_hir_item(hir, hir.items[idx].id);
                        unverified_sites.push((fid, String::from_str("`assert` in the initializer of an unused constant is not checked")));
                        break;
                    }
                }
                if !scan.ghost_writes.is_empty() {
                    let fid = fun_id_for_hir_item(hir, hir.items[idx].id);
                    unverified_sites.push((fid, String::from_str("an update of ghost state in a constant's initializer is not modelled")));
                }
            }
        }
    }

    let CoreSpecSink { quant_metas, spec_ext_names, next_qslot: _, result_lids: _, entry_slots: _, self_subst: _,
        guards: _, owed: _, split_lemmas: _, lemma_owed: _, seen_calls: _, accounted: _, quiet: _, foreign_calls: _ } = crate_sink;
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
        fn_decreases,
        fn_ghost_params,
        range_for_heads,
        unverified_sites,
        make_invariants,
        entry_pres,
        return_pres,
        point_pres,
        lemma_pres,
        foreign_spec_calls,
        ghost_defs,
        linked_misreads: Vec::new(),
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
    let mut sink = CoreSpecSink::new();
    for pi in 0usize..param_lids.len() {
        env.bind(param_lids[pi], Opnd::Param(u32::truncate(pi)), TyIx::new(0u32), false, false);
        sink.entry_slots.push((param_lids[pi], u32::truncate(pi)));
    }
    let mut post_clauses: Vec<Clause> = Vec::with_capacity(ens_exprs.len());
    for ei in 0usize..ens_exprs.len() {
        let ex = ens_exprs[ei];
        if (ex.index() as usize) < hir.exprs.len() {
            let ce = lower_spec_expr_with_sink(hir, ex, &env, &mut sink);
            post_clauses.push(Clause {
                name: Option::None,
                span: SpecSpan::new(0u32, 0u32, 0u32),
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
            rows: Row::pure(),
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
