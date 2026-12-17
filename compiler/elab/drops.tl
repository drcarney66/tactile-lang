//! Reverse-order scope-exit drops, `&mut` copy-out, and module-boundary `S::invariant` packing
//! (`compiler/elab/drops.tl`).:
//!
//! - **Reverse-order cleanup:** on every non-trap exit edge (`NormalFallthrough`, `Return`,
//!   `Break`, `Continue`, and **`CtlAbort`**), every live owned non-`Copy` local (`Discard`)
//!   emits an explicit `Drop::drop(x)` call in Core₀, interleaved in exact reverse declaration
//!   order with `defer` blocks from `defer.tl`, threading `T::Drop` (via direct drop glue or the
//!   type parameter's dictionary drop slot) and anchoring any drop obligation at `Drop::drop(x)`
//!   rather than `}`.
//! - **Linear exclusion:** `linear` (`?Discard`) values are never implicitly dropped (already
//!   verified consumed on every path by `compiler/front/borrow.tl` and `pcb::blk::wf`).
//! - **`&mut` copy-out:** every `&mut T` / `&mut [T]` parameter copies out its current value on
//!   both normal `Term::Return` and `ctl` abort exit edges.
//! - **Module-boundary `S::invariant` packing:** for every `pub` or `pub(crate)` item
//!   or trait `impl` member of struct `S`'s defining module, unpacks `S::invariant(&self)` on
//!   entry (`Contract.pre`) and re-packs `<scope>.invariant(S)` on normal returns (`Contract.post`),
//!   outgoing boundary calls, and **`ctl` abort exits** (`Contract.exits`) for `&mut S` params.

use crate::core_build::{
    BlockEnv, CoreFunBuilder, CoreOpndX, ensure_tree_sorted, fun_id_for_hir_item, hash_name_u64,
    lower_hir_clause,
};
use crate::defer::{
    DeferEntry, DeferStack, ScopeExitKind, cleanup_order_is_reverse_spec, emit_defer_entry,
    exit_runs_defer, exit_runs_defer_spec,
};
use crate::resolve_ops::tag_structural_op;
use compiler::front::hir::{
    HirArena, HirGenericKind, HirItemId, HirItemKind, HirLocalId, HirLoopId, HirModId, HirTyId,
    HirType, Linearity, Visibility,
};
use compiler::front::modes::{
    InvariantEdgeKind, InvariantPackSite, StructInvariantMeta, is_struct_invariant_boundary,
};
use door::types::{ObLabel, SourceSpan};
use ir::dialect::{ClauseName, CoreOp, FunId, TyIx, TyShape};
use ir::fun::{Callee, Clause, Contract, Opnd};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::{FxHasher, Hash, Hasher};
use tactics_api::attrs::simp;

// ---- Drop Eligibility, Copy-Out & Invariant Repack Specifications -----------------------------------

/// Normative implicit-drop eligibility rule:
/// an implicit `Drop::drop(x)` is emitted on exit `exit` iff `exit` is non-trap, the binding
/// is still initialized (not moved), is `Linearity::Discardable` (never `Linear`), and is
/// non-trivial (`needs_drop == true`, i.e., not `Copy` / trivial-drop).
pub open(pub) ghost fn emits_implicit_drop_spec(
    exit: ScopeExitKind,
    is_live: bool,
    linearity: Linearity,
    needs_drop: bool,
) -> bool {
    exit_runs_defer_spec(exit)
        && is_live
        && linearity == Linearity::Discardable
        && needs_drop
}

/// Normative `&mut` copy-out rule:
/// `&mut` parameters copy out their current value on normal function `Return` AND on `CtlAbort`
/// exits (never on `Trap`; intra-function `Break`/`Continue`/`NormalFallthrough` keep `&mut`
/// slots threaded through block parameters instead of returning them).
pub open(pub) ghost fn exit_copies_out_mut_params_spec(exit: ScopeExitKind) -> bool {
    match exit {
        ScopeExitKind::Return | ScopeExitKind::CtlAbort(_) => true,
        ScopeExitKind::NormalFallthrough
        | ScopeExitKind::Break(_)
        | ScopeExitKind::Continue(_)
        | ScopeExitKind::Trap => false,
    }
}

/// Normative module-boundary `S::invariant` repack rule:
/// a `&mut S` parameter must re-pack `S::invariant` on `Return` and `CtlAbort` exits whenever
/// the enclosing item crosses `S`'s module boundary.
pub open(pub) ghost fn mut_param_repacks_invariant_spec(
    item_mod: HirModId,
    struct_mod: HirModId,
    vis: Visibility,
    is_trait_impl_member: bool,
    exit: ScopeExitKind,
) -> bool {
    is_struct_invariant_boundary(item_mod, struct_mod, vis, is_trait_impl_member)
        && exit_copies_out_mut_params_spec(exit)
}

// ---- Cleanup Schedule & Drop Glue Descriptors -------------------------------------------------------

/// How `Drop::drop(x)` is invoked in generic Core₀ for one live local.
pub enum DropGlueDispatch {
    /// Concrete `T` with `Drop` impl or non-trivial field drops: direct call to drop glue `FunId`.
    DirectDropGlue(FunId),
    /// Generic type parameter `T: Discard`: indirect call through `T`'s dictionary `drop` slot,
    /// threading `T::Drop` capabilities.
    DictDropSlot {
        dict_opnd: CoreOpndX,
        slot_index: u32,
    },
}

impl Drop for DropGlueDispatch {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            DropGlueDispatch::DictDropSlot { dict_opnd, slot_index: _ } => {
                let _ = dict_opnd;
            }
            DropGlueDispatch::DirectDropGlue(_) => {}
        }
    }
}

/// One live owned local binding registered for reverse-order scope-exit dropping.
pub struct DropSlot {
    /// Monotonic declaration sequence number shared with `DeferEntry.decl_seq`.
    pub decl_seq: u32,
    /// Local variable handle in `HirArena.locals`.
    pub hir_local: HirLocalId,
    /// Core₀ slot type of the binding.
    pub ty: TyIx,
    /// Linearity (`Discardable` only; `Linear` bindings are never pushed onto `DropScope`).
    pub linearity: Linearity,
    /// True when the type has non-trivial drop glue (`T::Drop` or `impl Drop`).
    pub needs_drop: bool,
    /// True while the binding is still initialized (cleared upon move).
    pub is_live: bool,
    /// Anchor span for diagnostics and `--leaves` (`Drop::drop(x)` site, never `}`).
    pub anchor_span: SourceSpan,
}

impl Copy for DropSlot {
    open(pub) fn copy(&self) -> (r: DropSlot)
        ensures r == *self
    {
        DropSlot {
            decl_seq: self.decl_seq,
            hir_local: self.hir_local,
            ty: self.ty,
            linearity: self.linearity,
            needs_drop: self.needs_drop,
            is_live: self.is_live,
            anchor_span: self.anchor_span.copy(),
        }
    }
}

impl Clone for DropSlot {
    open(pub) fn clone(&self) -> (c: DropSlot)
        ensures c == *self
    {
        self.copy()
    }
}

/// Unified cleanup action interleaved in exact reverse `decl_seq` order on a non-trap exit edge.
pub enum ExitCleanupAction {
    /// Invoke `Drop::drop(slot.hir_local)` threading `T::Drop`.
    DropLocal(DropSlot),
    /// Execute deferred block `entry`.
    RunDefer(DeferEntry),
}

impl Copy for ExitCleanupAction {
    open(pub) fn copy(&self) -> (r: ExitCleanupAction)
        ensures r == *self
    {
        match self {
            ExitCleanupAction::DropLocal(s) => ExitCleanupAction::DropLocal(s.copy()),
            ExitCleanupAction::RunDefer(d) => ExitCleanupAction::RunDefer(d.copy()),
        }
    }
}

impl Clone for ExitCleanupAction {
    open(pub) fn clone(&self) -> (c: ExitCleanupAction)
        ensures c == *self
    {
        self.copy()
    }
}

impl ExitCleanupAction {
    /// Declaration sequence number used to sort interleaved drops and `defer`s in reverse order.
    pub open(pub) fn decl_seq(self) -> (seq: u32)
        ensures match self {
            ExitCleanupAction::DropLocal(s) => seq == s.decl_seq,
            ExitCleanupAction::RunDefer(d) => seq == d.decl_seq,
        }
    {
        match self {
            ExitCleanupAction::DropLocal(s) => s.decl_seq,
            ExitCleanupAction::RunDefer(d) => d.decl_seq,
        }
    }
}

/// One lexical scope frame tracking owned locals for reverse-order drop emission.
pub struct DropScope {
    /// Lexical nesting level (`0` = function root).
    pub scope_level: u32,
    /// Optional loop or labelled-block handle attached to this scope.
    pub loop_id: Option<HirLoopId>,
    /// Owned locals declared in this scope, in declaration order.
    pub slots: Vec<DropSlot>,
}

impl Drop for DropScope {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DropScope { scope_level: _, loop_id: _, slots } = self;
        let _ = slots;
    }
}

/// Active stack of lexical `DropScope`s paired with `&mut` copy-out parameter descriptors and
/// module-boundary `S::invariant` packing metadata.
pub struct DropScopeStack {
    /// Nested lexical scopes from outermost (`0`) to innermost.
    pub scopes: Vec<DropScope>,
    /// Ordered list of `&mut` parameters of the current function that must copy out on `Return`
    /// and `CtlAbort` exits.
    pub mut_params: Vec<(HirLocalId, TyIx)>,
    /// Boundary `S::invariant` unpack/re-pack sites planned for the current item.
    pub pack_sites: Vec<InvariantPackSite>,
    /// Monotonic declaration sequence counter shared with `DeferStack`.
    pub next_decl_seq: u32,
}

impl Drop for DropScopeStack {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DropScopeStack { scopes, mut_params, pack_sites, next_decl_seq: _ } = self;
        let _ = (scopes, mut_params, pack_sites);
    }
}

impl DropScopeStack {
    /// Creates an empty `DropScopeStack` for a function with `&mut` parameters `mut_params` and
    /// module-boundary invariant pack sites `pack_sites`.
    pub fn new(
        mut_params: Vec<(HirLocalId, TyIx)>,
        pack_sites: Vec<InvariantPackSite>,
    ) -> (s: DropScopeStack)
        ensures s.scopes.len() == 0usize && s.next_decl_seq == 0u32
    {
        DropScopeStack {
            scopes: Vec::new(),
            mut_params,
            pack_sites,
            next_decl_seq: 0u32,
        }
    }

    /// Pushes a new lexical scope frame.
    pub fn push_scope(&mut self, loop_id: Option<HirLoopId>) with Alloc
        ensures self.scopes.len() == old(self).scopes.len() + 1usize
    {
        let level = u32::truncate(self.scopes.len());
        self.scopes.push(DropScope {
            scope_level: level,
            loop_id,
            slots: Vec::new(),
        });
    }

    /// Pops the innermost lexical scope frame.
    pub fn pop_scope(&mut self) -> (popped: Option<DropScope>) with Alloc
        ensures old(self).scopes.len() > 0usize ==> (
            popped.is_some() && self.scopes.len() + 1usize == old(self).scopes.len()
        )
    {
        self.scopes.pop()
    }

    /// Registers an initialized local binding on the innermost scope and returns its `decl_seq`.
    pub fn register_local(
        &mut self,
        hir_local: HirLocalId,
        ty: TyIx,
        linearity: Linearity,
        needs_drop: bool,
        anchor_span: SourceSpan,
    ) -> (decl_seq: u32) with Alloc
        requires self.scopes.len() > 0usize
        ensures decl_seq == old(self).next_decl_seq
            && self.next_decl_seq == old(self).next_decl_seq + 1u32
    {
        let decl_seq = self.next_decl_seq;
        self.next_decl_seq += 1u32;
        if linearity == Linearity::Discardable {
            let top_idx = self.scopes.len() - 1usize;
            let slot = DropSlot {
                decl_seq,
                hir_local,
                ty,
                linearity,
                needs_drop,
                is_live: true,
                anchor_span,
            };
            self.scopes.update(top_idx, |sc| {
                sc.slots.push(slot);
            });
        }
        decl_seq
    }

    /// Marks local `hir_local` as moved so no implicit `Drop::drop` runs for it on scope exit.
    pub fn mark_moved(&mut self, hir_local: HirLocalId)
        ensures self.scopes.len() == old(self).scopes.len()
    {
        let mut found: Option<(usize, usize)> = Option::None;
        let mut sc_i = self.scopes.len();
        while sc_i > 0usize
            decreases sc_i
        {
            sc_i -= 1usize;
            let slots = &self.scopes[sc_i].slots;
            let mut sl_i = slots.len();
            while sl_i > 0usize
                decreases sl_i
            {
                sl_i -= 1usize;
                if slots[sl_i].hir_local == hir_local && slots[sl_i].is_live {
                    found = Option::Some((sc_i, sl_i));
                    break;
                }
            }
            if found.is_some() {
                break;
            }
        }
        match found {
            Option::Some((sc_idx, sl_idx)) => {
                self.scopes.update(sc_idx, |sc| {
                    sc.slots.update(sl_idx, |sl| {
                        sl.is_live = false;
                    });
                });
            }
            Option::None => {}
        }
    }
}

/// Complete cleanup, copy-out, and invariant-repack plan synthesized for one exit edge.
pub struct ExitEdgePlan {
    /// Exit classification (`NormalFallthrough`, `Return`, `Break`, `Continue`, `CtlAbort`, `Trap`).
    pub exit: ScopeExitKind,
    /// Interleaved `DropLocal` and `RunDefer` actions in strictly descending `decl_seq` order.
    pub actions: Vec<ExitCleanupAction>,
    /// Ordered `&mut` parameter locals copied out on `Return` or `CtlAbort`.
    pub copy_out_locals: Vec<HirLocalId>,
    /// Module-boundary `S::invariant` re-pack obligations (`<scope>.invariant(S)`) owed on this edge.
    pub repack_obligations: Vec<ObLabel>,
}

impl Drop for ExitEdgePlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExitEdgePlan { exit: _, actions, copy_out_locals, repack_obligations } = self;
        let _ = (actions, copy_out_locals, repack_obligations);
    }
}

// ---- Cleanup Schedule Builder & Core₀ Emission ------------------------------------------------------

/// Executable mirror of `exit_copies_out_mut_params_spec`.
fn exit_copies_out_mut_params(exit: ScopeExitKind) -> (copies: bool)
    ensures copies == exit_copies_out_mut_params_spec(exit)
{
    match exit {
        ScopeExitKind::Return | ScopeExitKind::CtlAbort(_) => true,
        ScopeExitKind::NormalFallthrough
        | ScopeExitKind::Break(_)
        | ScopeExitKind::Continue(_)
        | ScopeExitKind::Trap => false,
    }
}

/// Synthesizes a deterministic structural drop-glue `FunId` for HIR type `hir_ty`.
fn synth_drop_glue_fun_id(tag: &[u8], id_raw: u32) -> FunId {
    let raw = FxHasher::new().write(tag).write_u32(id_raw).finish();
    FunId::from_raw(raw)
}

/// Finds an explicit `impl Drop for adt_item` method `FunId` in `hir`, if declared.
fn find_explicit_drop_impl(hir: &HirArena, adt_item: HirItemId) -> Option<FunId> with Alloc {
    for i in 0usize..hir.items.len() {
        match &hir.items[i].kind {
            HirItemKind::Impl { is_drop_impl: true, self_ty, members, .. } => {
                if (self_ty.index() as usize) < hir.types.len() {
                    let matches_adt: bool = match hir.ty(*self_ty) {
                        HirType::Adt { item, args: _ } => *item == adt_item,
                        _ => false,
                    };
                    if matches_adt {
                        for m_i in 0usize..members.len() {
                            let mid = members[m_i];
                            if (mid.index() as usize) < hir.items.len() {
                                match &hir.item(mid).kind {
                                    HirItemKind::Fn { .. } => {
                                        return Option::Some(fun_id_for_hir_item(hir, mid));
                                    }
                                    _ => {}
                                }
                            }
                        }
                        if (adt_item.index() as usize) < hir.items.len() {
                            return Option::Some(fun_id_for_hir_item(hir, adt_item));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Option::None
}

/// Depth-bounded check for whether HIR type `hir_ty` requires non-trivial drop glue.
fn ty_needs_drop_glue_bounded(hir: &HirArena, hir_ty: HirTyId, fuel: u32) -> bool with Alloc
    requires (hir_ty.index() as usize) < hir.types.len()
    decreases fuel
{
    if fuel == 0u32 || hir.is_ty_linear(hir_ty) {
        return false;
    }
    match hir.ty(hir_ty) {
        HirType::Int(_)
        | HirType::Bool
        | HirType::Char
        | HirType::Unit
        | HirType::Never
        | HirType::RawPtr { .. }
        | HirType::Ref { .. }
        | HirType::MutRef(_)
        | HirType::Str
        | HirType::Slice(_)
        | HirType::GhostFn { .. }
        | HirType::Proof(_)
        | HirType::Prop
        | HirType::Error => false,
        HirType::GenericParam(gid) => {
            if (gid.index() as usize) < hir.generics.len() {
                match &hir.generics[gid.index() as usize].kind {
                    HirGenericKind::Type { is_discard, .. } => *is_discard,
                    _ => false,
                }
            } else {
                false
            }
        }
        HirType::Array { elem, len: _ } => {
            (elem.index() as usize) < hir.types.len()
                && ty_needs_drop_glue_bounded(hir, *elem, fuel - 1u32)
        }
        HirType::Tuple(elems) => {
            for i in 0usize..elems.len() {
                if (elems[i].index() as usize) < hir.types.len()
                    && ty_needs_drop_glue_bounded(hir, elems[i], fuel - 1u32)
                {
                    return true;
                }
            }
            false
        }
        HirType::Adt { item, args: _ } => {
            if find_explicit_drop_impl(hir, *item).is_some() {
                return true;
            }
            if (item.index() as usize) >= hir.items.len() {
                return false;
            }
            match &hir.item(*item).kind {
                HirItemKind::Struct { fields, is_ghost, is_linear, .. } => {
                    if *is_ghost || *is_linear {
                        return false;
                    }
                    for i in 0usize..fields.len() {
                        let fid = fields[i];
                        if (fid.index() as usize) < hir.fields.len() {
                            let fty = hir.field(fid).ty;
                            if (fty.index() as usize) < hir.types.len()
                                && ty_needs_drop_glue_bounded(hir, fty, fuel - 1u32)
                            {
                                return true;
                            }
                        }
                    }
                    false
                }
                HirItemKind::Enum { variants, is_ghost, is_linear } => {
                    if *is_ghost || *is_linear {
                        return false;
                    }
                    for v_i in 0usize..variants.len() {
                        let vid = variants[v_i];
                        if (vid.index() as usize) < hir.variants.len() {
                            let var = hir.variant(vid);
                            for f_i in 0usize..var.fields.len() {
                                let fid = var.fields[f_i];
                                if (fid.index() as usize) < hir.fields.len() {
                                    let fty = hir.field(fid).ty;
                                    if (fty.index() as usize) < hir.types.len()
                                        && ty_needs_drop_glue_bounded(hir, fty, fuel - 1u32)
                                    {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                    false
                }
                HirItemKind::TypeAlias { rhs: Option::Some(rhs_ty), .. } => {
                    (rhs_ty.index() as usize) < hir.types.len()
                        && ty_needs_drop_glue_bounded(hir, *rhs_ty, fuel - 1u32)
                }
                _ => false,
            }
        }
        HirType::Closure { .. } | HirType::AssocType { .. } => false,
    }
}

/// Finds or allocates `TyShape::Fn` in `builder.ty_builder.types`.
fn get_or_push_fn_ty_drops(builder: &mut CoreFunBuilder) -> TyIx with Alloc {
    for i in 0usize..builder.ty_builder.types.len() {
        if builder.ty_builder.types.slots[i] == TyShape::Fn {
            return TyIx::new(u32::truncate(i));
        }
    }
    let idx = builder.ty_builder.types.push(TyShape::Fn);
    TyIx::new(u32::truncate(idx))
}

/// Clones an optional `CoreOpndX`.
fn clone_opt_opnd(opt: &Option<CoreOpndX>) -> Option<CoreOpndX> with Alloc {
    match opt {
        Option::Some(v) => Option::Some(v.clone()),
        Option::None => Option::None,
    }
}

/// Computes a deterministic `ClauseName` from an `ObLabel` for boundary invariant clauses.
fn clause_name_from_ob_label(lbl: &ObLabel) -> ClauseName {
    let mut h = FxHasher::new().write(b"tactile.inv_label");
    for i in 0usize..lbl.scope.len() {
        h = h.write_u64(hash_name_u64(&lbl.scope[i]));
    }
    h = lbl.kind.hash(h);
    match &lbl.clause_name {
        Option::Some(cn) => {
            h = h.write_u64(hash_name_u64(cn));
        }
        Option::None => {}
    }
    h = h.write(lbl.anchor.as_bytes());
    ClauseName::from_raw(h.finish())
}

/// Builds the merged reverse-declaration-order `ExitEdgePlan` combining live owned locals from
/// `drops` and deferred blocks from `defers` down to `stop_depth`.
pub fn plan_exit_edge(
    drops: &DropScopeStack,
    defers: &DeferStack,
    exit: ScopeExitKind,
    stop_depth: u32,
) -> (plan: ExitEdgePlan) with Alloc
    ensures plan.exit == exit
        && (!exit_runs_defer_spec(exit) ==> plan.actions.len() == 0usize)
        && (!exit_copies_out_mut_params_spec(exit) ==> plan.copy_out_locals.len() == 0usize)
{
    if !exit_runs_defer(exit) {
        return ExitEdgePlan {
            exit,
            actions: Vec::new(),
            copy_out_locals: Vec::new(),
            repack_obligations: Vec::new(),
        };
    }
    let min_stop: usize = stop_depth as usize;
    let drop_stop_idx: usize = match exit {
        ScopeExitKind::Break(target_loop) | ScopeExitKind::Continue(target_loop) => {
            let mut found = min_stop;
            let mut idx = drops.scopes.len();
            while idx > 0usize
                decreases idx
            {
                idx -= 1usize;
                if drops.scopes[idx].loop_id == Option::Some(target_loop) {
                    found = if idx >= min_stop { idx } else { min_stop };
                    break;
                }
            }
            found
        }
        ScopeExitKind::NormalFallthrough
        | ScopeExitKind::Return
        | ScopeExitKind::CtlAbort(_)
        | ScopeExitKind::Trap => min_stop,
    };
    let mut actions: Vec<ExitCleanupAction> = Vec::new();
    if drop_stop_idx < drops.scopes.len() {
        let mut sc_i = drops.scopes.len();
        while sc_i > drop_stop_idx
            decreases sc_i
        {
            sc_i -= 1usize;
            let slots = &drops.scopes[sc_i].slots;
            let mut sl_i = slots.len();
            while sl_i > 0usize
                decreases sl_i
            {
                sl_i -= 1usize;
                let sl = &slots[sl_i];
                if sl.is_live && sl.linearity == Linearity::Discardable && sl.needs_drop {
                    actions.push(ExitCleanupAction::DropLocal(sl.copy()));
                }
            }
        }
    }
    let defer_entries = defers.collect_for_exit(exit, stop_depth);
    for i in 0usize..defer_entries.len() {
        actions.push(ExitCleanupAction::RunDefer(defer_entries[i].copy()));
    }
    // Sort interleaved drops and defers in strictly descending `decl_seq` order.
    for i in 1usize..actions.len() {
        let mut j = i;
        while j > 0usize && actions[j - 1usize].decl_seq() < actions[j].decl_seq()
            decreases j
        {
            actions.swap(j - 1usize, j);
            j -= 1usize;
        }
    }
    let mut copy_out_locals: Vec<HirLocalId> = Vec::new();
    if exit_copies_out_mut_params(exit) {
        for i in 0usize..drops.mut_params.len() {
            copy_out_locals.push(drops.mut_params[i].0);
        }
    }
    let mut repack_obligations: Vec<ObLabel> = Vec::new();
    match exit {
        ScopeExitKind::Return => {
            for i in 0usize..drops.pack_sites.len() {
                if drops.pack_sites[i].edge == InvariantEdgeKind::RepackOnReturn {
                    repack_obligations.push(drops.pack_sites[i].label.clone());
                }
            }
        }
        ScopeExitKind::CtlAbort(_) => {
            for i in 0usize..drops.pack_sites.len() {
                if drops.pack_sites[i].edge == InvariantEdgeKind::RepackOnCtlAbort {
                    repack_obligations.push(drops.pack_sites[i].label.clone());
                }
            }
        }
        _ => {}
    }
    ExitEdgePlan {
        exit,
        actions,
        copy_out_locals,
        repack_obligations,
    }
}

/// Resolves the `DropGlueDispatch` (`DirectDropGlue` or `DictDropSlot`) for a type `hir_ty`
/// threading `T::Drop` capabilities.
pub fn resolve_drop_glue(
    hir: &HirArena,
    hir_ty: HirTyId,
    ev_ptr: Option<CoreOpndX>,
) -> (glue: Option<DropGlueDispatch>) with Diag + Alloc
    requires (hir_ty.index() as usize) < hir.types.len()
    ensures true
{
    if hir.is_ty_linear(hir_ty) {
        return Option::None;
    }
    match hir.ty(hir_ty) {
        HirType::Int(_)
        | HirType::Bool
        | HirType::Char
        | HirType::Unit
        | HirType::Never
        | HirType::RawPtr { .. }
        | HirType::Ref { .. }
        | HirType::MutRef(_)
        | HirType::Str
        | HirType::Slice(_)
        | HirType::GhostFn { .. }
        | HirType::Proof(_)
        | HirType::Prop
        | HirType::Error => Option::None,
        HirType::GenericParam(gid) => {
            if (gid.index() as usize) < hir.generics.len() {
                match &hir.generics[gid.index() as usize].kind {
                    HirGenericKind::Type { is_discard: true, .. } => {
                        let dict_opnd = match ev_ptr {
                            Option::Some(ev) => ev,
                            Option::None => Opnd::Param(gid.index()),
                        };
                        Option::Some(DropGlueDispatch::DictDropSlot {
                            dict_opnd,
                            slot_index: 1u32,
                        })
                    }
                    _ => Option::None,
                }
            } else {
                Option::None
            }
        }
        HirType::Adt { item, args: _ } => match find_explicit_drop_impl(hir, *item) {
            Option::Some(fid) => Option::Some(DropGlueDispatch::DirectDropGlue(fid)),
            Option::None => {
                if ty_needs_drop_glue_bounded(hir, hir_ty, 64u32) {
                    Option::Some(DropGlueDispatch::DirectDropGlue(synth_drop_glue_fun_id(
                        b"tactile.drop_glue.adt",
                        item.index(),
                    )))
                } else {
                    Option::None
                }
            }
        },
        HirType::Array { .. } | HirType::Tuple(_) => {
            if ty_needs_drop_glue_bounded(hir, hir_ty, 64u32) {
                Option::Some(DropGlueDispatch::DirectDropGlue(synth_drop_glue_fun_id(
                    b"tactile.drop_glue.agg",
                    hir_ty.index(),
                )))
            } else {
                Option::None
            }
        }
        HirType::Closure { .. } | HirType::AssocType { .. } => Option::None,
    }
}

/// Emits every `DropLocal` and `RunDefer` action in `plan.actions` onto the active block in
/// `builder`, threading the current evidence pointer `ev_ptr` for `T::Drop`, and collects the
/// current values of every `&mut` parameter in `plan.copy_out_locals` for copy-out.
pub fn emit_exit_cleanup_and_copy_out(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    plan: &ExitEdgePlan,
    ev_ptr: Option<CoreOpndX>,
) -> (copy_outs: Vec<CoreOpndX>) with Diag + Alloc
    ensures copy_outs.len() == plan.copy_out_locals.len()
{
    if exit_runs_defer(plan.exit) {
        for i in 0usize..plan.actions.len() {
            match &plan.actions[i] {
                ExitCleanupAction::RunDefer(entry) => {
                    if (entry.body.index() as usize) < hir.exprs.len() {
                        emit_defer_entry(hir, builder, entry);
                    }
                }
                ExitCleanupAction::DropLocal(slot) => {
                    let live_val_opt: Option<CoreOpndX> = match builder.env.lookup(slot.hir_local) {
                        Option::Some(local_slot) => {
                            if local_slot.consumed {
                                Option::None
                            } else {
                                Option::Some(local_slot.opnd.clone())
                            }
                        }
                        Option::None => Option::None,
                    };
                    match live_val_opt {
                        Option::Some(val_opnd) => {
                            let glue_opt: Option<DropGlueDispatch> = match hir.get_local(slot.hir_local) {
                                Option::Some(loc) => {
                                    if (loc.ty.index() as usize) < hir.types.len() {
                                        resolve_drop_glue(hir, loc.ty, clone_opt_opnd(&ev_ptr))
                                    } else {
                                        Option::None
                                    }
                                }
                                Option::None => Option::None,
                            };
                            match glue_opt {
                                Option::Some(DropGlueDispatch::DirectDropGlue(glue_fid)) => {
                                    let mut args: Vec<CoreOpndX> = Vec::new();
                                    args.push(val_opnd);
                                    match &ev_ptr {
                                        Option::Some(ev) => args.push(ev.clone()),
                                        Option::None => {}
                                    }
                                    ensure_tree_sorted(&mut builder.sites);
                                    let _ = builder.emit_call(
                                        Callee::Direct(glue_fid),
                                        args,
                                        Vec::new(),
                                        slot.anchor_span.copy(),
                                    );
                                }
                                Option::Some(DropGlueDispatch::DictDropSlot { dict_opnd, slot_index }) => {
                                    let fn_ty = get_or_push_fn_ty_drops(builder);
                                    ensure_tree_sorted(&mut builder.sites);
                                    let fn_outs = builder.emit_op(
                                        tag_structural_op(CoreOp::Get(slot_index)),
                                        Vec::from([dict_opnd]),
                                        Vec::from([fn_ty]),
                                        slot.anchor_span.copy(),
                                    );
                                    let mut args: Vec<CoreOpndX> = Vec::new();
                                    args.push(val_opnd);
                                    match &ev_ptr {
                                        Option::Some(ev) => args.push(ev.clone()),
                                        Option::None => {}
                                    }
                                    let _ = builder.emit_call_ind(
                                        fn_outs[0usize].clone(),
                                        args,
                                        Vec::new(),
                                        slot.anchor_span.copy(),
                                    );
                                }
                                Option::None => {}
                            }
                            builder.env.mark_consumed(slot.hir_local);
                        }
                        Option::None => {}
                    }
                }
            }
        }
    }
    let mut copy_outs: Vec<CoreOpndX> = Vec::with_capacity(plan.copy_out_locals.len());
    for i in 0usize..plan.copy_out_locals.len()
        invariant copy_outs.len() == i
    {
        let lid = plan.copy_out_locals[i];
        match builder.env.lookup(lid) {
            Option::Some(slot) => copy_outs.push(slot.opnd.clone()),
            Option::None => copy_outs.push(Opnd::Param(lid.index())),
        }
    }
    copy_outs
}

/// Appends module-boundary `S::invariant` unpack clauses to `contract.pre` and re-pack clauses
/// (`<scope>.invariant(S)`) to `contract.post` (normal return) and `contract.exits` (`ctl` abort
/// exit for `&mut S` parameters).
pub fn attach_boundary_invariant_clauses(
    hir: &HirArena,
    contract: &mut Contract,
    struct_invs: &[StructInvariantMeta],
    pack_sites: &[InvariantPackSite],
    env: &BlockEnv,
) with Diag + Alloc
    ensures contract.pre.len() >= old(contract).pre.len()
        && contract.post.len() >= old(contract).post.len()
        && contract.exits.len() >= old(contract).exits.len()
{
    for s_i in 0usize..pack_sites.len()
        invariant contract.pre.len() >= old(contract).pre.len()
        invariant contract.post.len() >= old(contract).post.len()
        invariant contract.exits.len() >= old(contract).exits.len()
    {
        let site = &pack_sites[s_i];
        let mut meta_idx: Option<usize> = Option::None;
        for m_i in 0usize..struct_invs.len() {
            if struct_invs[m_i].struct_item == site.struct_item {
                meta_idx = Option::Some(m_i);
                break;
            }
        }
        match meta_idx {
            Option::Some(mi) => {
                let cids = &struct_invs[mi].clause_ids;
                for c_i in 0usize..cids.len()
                    invariant contract.pre.len() >= old(contract).pre.len()
                    invariant contract.post.len() >= old(contract).post.len()
                    invariant contract.exits.len() >= old(contract).exits.len()
                {
                    let cid = cids[c_i];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let mut cl = lower_hir_clause(hir, cid, env);
                        if cl.name.is_none() {
                            cl.name = Option::Some(clause_name_from_ob_label(&site.label));
                        }
                        match site.edge {
                            InvariantEdgeKind::UnpackOnEntry => contract.pre.push(cl),
                            InvariantEdgeKind::RepackOnReturn => contract.post.push(cl),
                            InvariantEdgeKind::RepackOnCtlAbort => contract.exits.push(cl),
                            InvariantEdgeKind::RepackOnBoundaryCall => {}
                        }
                    }
                }
            }
            Option::None => {}
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Linear (`?Discard`) bindings are NEVER implicitly dropped on any exit edge.
#[simp]
pub law linear_values_never_implicitly_dropped(
    exit: ScopeExitKind,
    is_live: bool,
    needs_drop: bool,
)
    ensures !emits_implicit_drop_spec(exit, is_live, Linearity::Linear, needs_drop)
    by crush([emits_implicit_drop_spec]);

/// Traps skip every implicit drop and every `&mut` copy-out; `ctl` abort exits run BOTH drops
/// and `&mut` copy-outs.
pub law ctl_abort_runs_drops_and_copy_out_while_trap_skips(eff: HirItemId)
    ensures emits_implicit_drop_spec(ScopeExitKind::CtlAbort(eff), true, Linearity::Discardable, true)
        && exit_copies_out_mut_params_spec(ScopeExitKind::CtlAbort(eff))
        && !emits_implicit_drop_spec(ScopeExitKind::Trap, true, Linearity::Discardable, true)
        && !exit_copies_out_mut_params_spec(ScopeExitKind::Trap)
    by crush([emits_implicit_drop_spec, exit_runs_defer_spec, exit_copies_out_mut_params_spec]);

/// Every module-boundary item (`pub`, `pub(crate)`, or trait `impl` member) re-packs `&mut S`
/// invariants on both normal `Return` and `CtlAbort` exits.
pub law boundary_repacks_mut_struct_on_return_and_abort(m: HirModId, eff: HirItemId)
    ensures mut_param_repacks_invariant_spec(m, m, Visibility::Pub, false, ScopeExitKind::Return)
        && mut_param_repacks_invariant_spec(m, m, Visibility::Pub, false, ScopeExitKind::CtlAbort(eff))
        && mut_param_repacks_invariant_spec(m, m, Visibility::Crate, false, ScopeExitKind::CtlAbort(eff))
        && mut_param_repacks_invariant_spec(m, m, Visibility::Private, true, ScopeExitKind::CtlAbort(eff))
        && !mut_param_repacks_invariant_spec(m, m, Visibility::Private, false, ScopeExitKind::Return)
    by crush([
        mut_param_repacks_invariant_spec,
        is_struct_invariant_boundary,
        Visibility::is_module_visible,
        exit_copies_out_mut_params_spec,
    ]);
