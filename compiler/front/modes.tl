//! Quantity-0 `exec` vs `ghost` mode isolation, linear token pass-through, `#[ext_op(def)]` target
//! validation, and `S::invariant` boundary packing (`compiler/front/modes.tl`).:
//!
//! - Two modes (`HirMode::Exec`, `HirMode::Ghost`) with strict quantity-0 non-interference: exec
//!   code never reads ghost values (`error[ghost-in-exec]`), while ghost code reads non-linear
//!   (`Discard`) exec values freely without moving or requiring `Copy` (refusing reads of already-
//!   moved exec locals with `error[exec-move-before-ghost]`).
//! - `linear` (`?Discard`) values (memory tokens `PointsTo<T>`, `PointsToArray<T>`,
//!   `PointsToBytes`, or `linear struct`s) remain strictly move-checked in both modes and pass
//!   through pre-Core₀ erasure into Core (`ErasureKind::KeepLinearToken`), erasing at Core→MIR.
//! - Rejects redundant `ghost` markers inside ghost contexts (except `ghost fn(A) -> B`), pure
//!   non-`()` non-`Proof` ghost values discarded by `;` (`error[pure-ghost-discarded]`), invalid
//!   `old(p)` placements (`error[invalid-old-param]`), and contract result binders referenced in
//!   bodies (`error[result-in-body]`).
//! - Validates `#[ext_op(def)]` targets: only legal on a bodiless exec `fn` bound to a total
//!   `open(pub) ghost fn`.
//! - Synthesizes module-private `open` `S::invariant(&self)` for private-field structs carrying
//!   trailing `invariant [name:] { P }` blocks, and computes the exact unpack/re-pack plan for
//!   every module-boundary item (`pub`, `pub(crate)` `fn`, `ghost fn`, `law`) and every trait
//!   `impl` member — including `&mut S` re-packing on **`ctl` abort exits**.

use crate::hir::{
    BuiltinAttrKind, ClauseKind, FrontDiagCode, HirArena, HirAttrKind, HirBodyId, HirClauseId,
    HirExprId, HirExprKind, HirItemId, HirItemKind, HirLocalId, HirMode, HirModId, HirPatId,
    HirPatKind, HirStmtKind, HirTyId, HirType, Linearity, OpenScope, Visibility, make_front_diag,
};
use door::types::{DiagSeverity, ObKind, ObLabel, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Erasure Classification & Mode-Read Rules -------------------------------------------------------

/// Fate of an HIR binding, parameter, field, or expression during pre-Core₀ ghost erasure.
pub enum ErasureKind {
    /// Executable value or computation surviving all the way to native codegen.
    KeepExec,
    /// `linear` ghost token value carried into Core₀ for `wf` linearity checking and erased at Core→MIR.
    KeepLinearToken,
    /// Non-linear ghost value, proof witness, or pure ghost computation erased before Core₀.
    EraseGhost,
}

impl Copy for ErasureKind {
    open(pub) fn copy(&self) -> (r: ErasureKind) ensures r == *self {
        match self {
            ErasureKind::KeepExec => ErasureKind::KeepExec,
            ErasureKind::KeepLinearToken => ErasureKind::KeepLinearToken,
            ErasureKind::EraseGhost => ErasureKind::EraseGhost,
        }
    }
}
impl Clone for ErasureKind { open(pub) fn clone(&self) -> (c: ErasureKind) ensures c == *self { self.copy() } }
impl Eq for ErasureKind {
    open(pub) fn eq(&self, other: &ErasureKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (ErasureKind::KeepExec, ErasureKind::KeepExec)
            | (ErasureKind::KeepLinearToken, ErasureKind::KeepLinearToken)
            | (ErasureKind::EraseGhost, ErasureKind::EraseGhost) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ErasureKind::eq]);
}

/// Normative pre-Core₀ erasure decision from `(mode, linearity)`.
pub open(pub) fn classify_erasure(mode: HirMode, linearity: Linearity) -> (k: ErasureKind)
    ensures match (mode, linearity) {
        (HirMode::Exec, _) => k == ErasureKind::KeepExec,
        (HirMode::Ghost, Linearity::Linear) => k == ErasureKind::KeepLinearToken,
        (HirMode::Ghost, Linearity::Discardable) => k == ErasureKind::EraseGhost,
    }
{
    match (mode, linearity) {
        (HirMode::Exec, _) => ErasureKind::KeepExec,
        (HirMode::Ghost, Linearity::Linear) => ErasureKind::KeepLinearToken,
        (HirMode::Ghost, Linearity::Discardable) => ErasureKind::EraseGhost,
    }
}

/// Quantity-0 mode-crossing rule: may code in `reader_mode` read a binding of `value_mode`?
pub open(pub) fn mode_read_allowed(reader_mode: HirMode, value_mode: HirMode) -> (ok: bool)
    ensures ok <==> (reader_mode == HirMode::Ghost || value_mode == HirMode::Exec)
{
    match (reader_mode, value_mode) {
        (HirMode::Exec, HirMode::Ghost) => false,
        _ => true,
    }
}

/// Clause/body position where `old(p)` may appear.
pub enum OldPosition {
    RequiresClause,
    OkIfClause,
    EnsuresClause,
    ExitsClause,
    FnDecreasesClause,
    LoopOrHandlerInvariant,
    LoopDecreasesClause,
    GhostBodyCode,
    LawClauseOrBody,
}

impl Copy for OldPosition {
    open(pub) fn copy(&self) -> (r: OldPosition) ensures r == *self {
        match self {
            OldPosition::RequiresClause => OldPosition::RequiresClause,
            OldPosition::OkIfClause => OldPosition::OkIfClause,
            OldPosition::EnsuresClause => OldPosition::EnsuresClause,
            OldPosition::ExitsClause => OldPosition::ExitsClause,
            OldPosition::FnDecreasesClause => OldPosition::FnDecreasesClause,
            OldPosition::LoopOrHandlerInvariant => OldPosition::LoopOrHandlerInvariant,
            OldPosition::LoopDecreasesClause => OldPosition::LoopDecreasesClause,
            OldPosition::GhostBodyCode => OldPosition::GhostBodyCode,
            OldPosition::LawClauseOrBody => OldPosition::LawClauseOrBody,
        }
    }
}
impl Clone for OldPosition { open(pub) fn clone(&self) -> (c: OldPosition) ensures c == *self { self.copy() } }

/// Normative predicate: is `old(p)` permitted at `pos` (assuming `p` is a `&mut` parameter)?
pub open(pub) fn old_allowed_at(pos: OldPosition) -> (ok: bool)
    ensures ok <==> (match pos {
        OldPosition::EnsuresClause
        | OldPosition::ExitsClause
        | OldPosition::LoopOrHandlerInvariant
        | OldPosition::LoopDecreasesClause
        | OldPosition::GhostBodyCode => true,
        OldPosition::RequiresClause
        | OldPosition::OkIfClause
        | OldPosition::FnDecreasesClause
        | OldPosition::LawClauseOrBody => false,
    })
{
    match pos {
        OldPosition::EnsuresClause
        | OldPosition::ExitsClause
        | OldPosition::LoopOrHandlerInvariant
        | OldPosition::LoopDecreasesClause
        | OldPosition::GhostBodyCode => true,
        OldPosition::RequiresClause
        | OldPosition::OkIfClause
        | OldPosition::FnDecreasesClause
        | OldPosition::LawClauseOrBody => false,
    }
}

/// Normative predicate: is a contract result binder `-> (m: T)` in scope at `kind`?
pub open(pub) fn result_binder_in_scope(kind: ClauseKind) -> (ok: bool)
    ensures ok <==> (kind == ClauseKind::Ensures)
{
    match kind {
        ClauseKind::Ensures => true,
        _ => false,
    }
}

// ---- Mode Environment & Local State Tracking --------------------------------------------------------

/// Flow-sensitive move state of a local during mode checking.
pub struct LocalModeState {
    pub local: HirLocalId,
    pub mode: HirMode,
    pub linearity: Linearity,
    pub is_mut_param: bool,
    pub is_result_binder: bool,
    pub moved_in_exec: bool,
    pub moved_in_ghost: bool,
}

impl Copy for LocalModeState {
    open(pub) fn copy(&self) -> (r: LocalModeState) ensures r == *self {
        LocalModeState {
            local: self.local,
            mode: self.mode,
            linearity: self.linearity,
            is_mut_param: self.is_mut_param,
            is_result_binder: self.is_result_binder,
            moved_in_exec: self.moved_in_exec,
            moved_in_ghost: self.moved_in_ghost,
        }
    }
}
impl Clone for LocalModeState { open(pub) fn clone(&self) -> (c: LocalModeState) ensures c == *self { self.copy() } }

/// Active mode-checking context for a single function, law, or closure body.
pub struct ModeEnv {
    /// Active evaluation mode (`Exec` inside exec body; `Ghost` inside ghost items, clauses, `ghost { .. }`).
    pub active_mode: HirMode,
    /// True when the enclosing declaration itself is already ghost (redundant `ghost` markers refused).
    pub in_ghost_decl: bool,
    /// Flow-sensitive local states indexed by slot within the active body.
    pub locals: Vec<LocalModeState>,
}

impl Drop for ModeEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ModeEnv { active_mode: _, in_ghost_decl: _, locals } = self;
        let _ = locals;
    }
}

impl ModeEnv {
    /// Creates a fresh `ModeEnv` for a declaration in mode `decl_mode`.
    pub fn new(decl_mode: HirMode) -> (env: ModeEnv) with Alloc
        ensures env.active_mode == decl_mode
            && env.in_ghost_decl == decl_mode.is_ghost()
            && env.locals.len() == 0usize
    {
        ModeEnv {
            active_mode: decl_mode,
            in_ghost_decl: decl_mode.is_ghost(),
            locals: Vec::new(),
        }
    }

    /// Registers a `HirLocal` into `self.locals` if not already tracked.
    pub fn register_local(&mut self, hir: &HirArena, lid: HirLocalId) with Alloc
        requires (lid.index() as usize) < hir.locals.len()
        ensures self.locals.len() >= old(self).locals.len()
    {
        for i in 0usize..self.locals.len() {
            if self.locals[i].local.eq(&lid) {
                return;
            }
        }
        let loc = hir.local(lid);
        let is_mut_param = loc.is_param && match hir.get_ty(loc.ty) {
            Option::Some(t) => t.is_mut_ref(),
            Option::None => false,
        };
        self.locals.push(LocalModeState {
            local: lid,
            mode: loc.mode,
            linearity: loc.linearity,
            is_mut_param,
            is_result_binder: loc.is_result_binder,
            moved_in_exec: false,
            moved_in_ghost: false,
        });
    }

    /// Finds the tracked `LocalModeState` index for `lid`, if present.
    pub fn find_local(&self, lid: HirLocalId) -> (idx: Option<usize>)
        ensures match idx {
            Option::Some(k) => k < self.locals.len() && self.locals[k].local == lid,
            Option::None => true,
        }
    {
        for i in 0usize..self.locals.len() {
            if self.locals[i].local.eq(&lid) {
                return Option::Some(i);
            }
        }
        Option::None
    }

    /// Checks a read of local `st` under `self.active_mode`, reporting `GhostInExec`,
    /// `ResultInBody`, or `ExecMoveBeforeGhost` as applicable.
    pub fn check_local_read(
        &self,
        st: &LocalModeState,
        span: SourceSpan,
    ) -> (ok: bool) with Diag + Alloc
        ensures ok ==> mode_read_allowed(self.active_mode, st.mode)
            && !st.is_result_binder
    {
        if st.is_result_binder {
            Diag::report(make_front_diag(
                FrontDiagCode::ResultInBody,
                DiagSeverity::Error,
                "contract result binder cannot be referenced in the function body",
                span,
                Option::Some("bind a local variable inside the body instead"),
            ));
            return false;
        }
        if !mode_read_allowed(self.active_mode, st.mode) {
            Diag::report(make_front_diag(
                FrontDiagCode::GhostInExec,
                DiagSeverity::Error,
                "executable code cannot read a `ghost` value",
                span,
                Option::Some("move this read into a `ghost { .. }` block or `assert`"),
            ));
            return false;
        }
        if self.active_mode == HirMode::Ghost && st.mode == HirMode::Exec && st.moved_in_exec {
            Diag::report(make_front_diag(
                FrontDiagCode::ExecMoveBeforeGhost,
                DiagSeverity::Error,
                "cannot read an executable local in ghost code after it was moved",
                span,
                Option::Some("snapshot it before the move with `let ghost x0 = x;`"),
            ));
            return false;
        }
        true
    }
}

// ---- `#[ext_op(def)]` Target Validation -------------------------------------------------------------

/// Returns true iff `name`'s last segment equals `seg`.
fn name_ends_with(name: &Name, seg: &str) -> bool {
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => s.as_str() == seg,
        NameComponent::Num(_) => false,
    }
}

/// Validates any `#[ext_op(def)]` attribute attached to `item_id`:
/// 1. `#[ext_op(def)]` may only sit on a bodiless executable `fn`.
/// 2. The target `def` must resolve to an `open(pub) ghost fn` with a body and a total row
///    (neither `div` nor `trap`).
pub fn validate_ext_op_attr(
    hir: &HirArena,
    item_id: HirItemId,
) -> (ok: bool) with Diag + Alloc
    requires (item_id.index() as usize) < hir.items.len()
    ensures true
{
    let it = hir.item(item_id);
    let mut ok = true;
    for i in 0usize..it.attrs.len() {
        let aid = it.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            let attr = hir.attr(aid);
            match &attr.kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::ExtOp, key, adds: _ } => {
                    let is_bodiless_exec_fn = match &it.kind {
                        HirItemKind::Fn { mode, body, .. } => *mode == HirMode::Exec && body.is_none(),
                        _ => false,
                    };
                    if !is_bodiless_exec_fn {
                        Diag::report(make_front_diag(
                            FrontDiagCode::SpecWfFailed,
                            DiagSeverity::Error,
                            "`#[ext_op(def)]` may only be attached to a bodiless executable `fn`",
                            attr.span.copy(),
                            Option::Some("declare the extension operation as a bodiless `fn` with `ensures r == def(args)`"),
                        ));
                        ok = false;
                    }
                    match key {
                        Option::None => {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "`#[ext_op(def)]` requires a target `open(pub) ghost fn` definition name",
                                attr.span.copy(),
                                Option::Some("write `#[ext_op(my_def)]` naming a total `open(pub) ghost fn`"),
                            ));
                            ok = false;
                        }
                        Option::Some(def_name) => {
                            let mut found_valid = false;
                            let mut found_any = false;
                            for j in 0usize..hir.items.len() {
                                let target = &hir.items[j];
                                if name_ends_with(&target.name, def_name.as_str()) {
                                    found_any = true;
                                    match &target.kind {
                                        HirItemKind::Fn { mode, open_scope, row, body, .. } => {
                                            let row_total = if (row.index() as usize) < hir.rows.len() {
                                                let r = hir.row(*row);
                                                !r.has_div() && !r.has_trap()
                                            } else {
                                                true
                                            };
                                            if *mode == HirMode::Ghost
                                                && *open_scope == OpenScope::Pub
                                                && body.is_some()
                                                && row_total
                                            {
                                                found_valid = true;
                                                break;
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            if !found_valid {
                                if found_any {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::SpecWfFailed,
                                        DiagSeverity::Error,
                                        "`#[ext_op(def)]` target must be a total, bodied `open(pub) ghost fn` (no `div` or `trap`)",
                                        attr.span.copy(),
                                        Option::Some("mark the target definition `pub open(pub) ghost fn` with a total body"),
                                    ));
                                } else {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::SpecWfFailed,
                                        DiagSeverity::Error,
                                        "`#[ext_op(def)]` target definition was not found in scope",
                                        attr.span.copy(),
                                        Option::Some("define a total `pub open(pub) ghost fn` matching the `#[ext_op(..)]` argument"),
                                    ));
                                }
                                ok = false;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    ok
}

// ---- `S::invariant` Synthesis & Module-Boundary Packing ---------------------------------------------

/// Boundary edge where a module-visible item or trait `impl` member must unpack or re-pack `S::invariant`.
pub enum InvariantEdgeKind {
    /// Entry assumption: `S::invariant` is unpacked for `S`, `&S`, or `&mut S` parameters.
    UnpackOnEntry,
    /// Normal return re-packing obligation `<scope>.invariant(S)` for returned `S` or `&mut S` params.
    RepackOnReturn,
    /// Outgoing module-boundary call re-packing obligation `<scope>.invariant(S)` on `&mut S` arguments.
    RepackOnBoundaryCall,
    /// `ctl` abort-exit re-packing obligation `<scope>.invariant(S)` for `&mut S` parameters.
    RepackOnCtlAbort,
}

impl Copy for InvariantEdgeKind {
    open(pub) fn copy(&self) -> (r: InvariantEdgeKind) ensures r == *self {
        match self {
            InvariantEdgeKind::UnpackOnEntry => InvariantEdgeKind::UnpackOnEntry,
            InvariantEdgeKind::RepackOnReturn => InvariantEdgeKind::RepackOnReturn,
            InvariantEdgeKind::RepackOnBoundaryCall => InvariantEdgeKind::RepackOnBoundaryCall,
            InvariantEdgeKind::RepackOnCtlAbort => InvariantEdgeKind::RepackOnCtlAbort,
        }
    }
}
impl Clone for InvariantEdgeKind { open(pub) fn clone(&self) -> (c: InvariantEdgeKind) ensures c == *self { self.copy() } }
impl Eq for InvariantEdgeKind {
    open(pub) fn eq(&self, other: &InvariantEdgeKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (InvariantEdgeKind::UnpackOnEntry, InvariantEdgeKind::UnpackOnEntry)
            | (InvariantEdgeKind::RepackOnReturn, InvariantEdgeKind::RepackOnReturn)
            | (InvariantEdgeKind::RepackOnBoundaryCall, InvariantEdgeKind::RepackOnBoundaryCall)
            | (InvariantEdgeKind::RepackOnCtlAbort, InvariantEdgeKind::RepackOnCtlAbort) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([InvariantEdgeKind::eq]);
}

/// Synthesized `S::invariant(&self)` metadata for one private-field `struct S` carrying `invariant` blocks.
pub struct StructInvariantMeta {
    pub struct_item: HirItemId,
    pub defining_mod: HirModId,
    pub clause_ids: Vec<HirClauseId>,
    /// True iff every field of `S` is module-private (any `pub` or `pub(crate)` field emits
    /// `error[invariant-pub-field]`).
    pub all_fields_private: bool,
}

impl Drop for StructInvariantMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let StructInvariantMeta { struct_item: _, defining_mod: _, clause_ids, all_fields_private: _ } = self;
        let _ = clause_ids;
    }
}

/// Single unpack or re-pack obligation site generated for a boundary item of `S`'s defining module.
pub struct InvariantPackSite {
    pub owner: HirItemId,
    pub struct_item: HirItemId,
    pub edge: InvariantEdgeKind,
    pub target_local: Option<HirLocalId>,
    pub label: ObLabel,
    pub span: SourceSpan,
}

impl Drop for InvariantPackSite {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let InvariantPackSite { owner: _, struct_item: _, edge: _, target_local: _, label, span: _ } = self;
        let _ = label;
    }
}

/// Normative predicate: does item `(vis, is_trait_impl_member)` in `item_mod` cross the module
/// boundary of a struct defined in `struct_mod`?
pub open(pub) fn is_struct_invariant_boundary(
    item_mod: HirModId,
    struct_mod: HirModId,
    vis: Visibility,
    is_trait_impl_member: bool,
) -> (crosses: bool)
    ensures crosses <==> (item_mod == struct_mod && (vis.is_module_visible() || is_trait_impl_member))
{
    item_mod == struct_mod && (vis.is_module_visible() || is_trait_impl_member)
}

/// Complete report emitted by the front-end mode and struct-invariant checker.
pub struct ModesReport {
    /// Erasure classification per HIR expression (indexed by `HirExprId`).
    pub expr_erasure: Vec<ErasureKind>,
    /// Synthesized `S::invariant` descriptors for every invariant-bearing struct in the crate.
    pub struct_invariants: Vec<StructInvariantMeta>,
    /// Boundary unpack and re-pack sites (normal returns, boundary calls, and `ctl` abort exits).
    pub pack_sites: Vec<InvariantPackSite>,
    /// Total mode and struct-invariant errors emitted via `Diag`.
    pub error_count: usize,
}

impl Drop for ModesReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ModesReport { expr_erasure, struct_invariants, pack_sites, error_count: _ } = self;
        let _ = (expr_erasure, struct_invariants, pack_sites);
    }
}

/// Checks whether type `ty` mentions `struct_item` directly, behind `&`/`&mut`, or inside a tuple/array/slice.
fn ty_mentions_struct(hir: &HirArena, ty: HirTyId, struct_item: HirItemId, limit: u32) -> bool
    decreases limit
{
    if limit == 0u32 || (ty.index() as usize) >= hir.types.len() {
        return false;
    }
    let next = limit - 1u32;
    match hir.ty(ty) {
        HirType::Adt { item, args } => {
            if item.eq(&struct_item) {
                return true;
            }
            for i in 0usize..args.len() {
                if ty_mentions_struct(hir, args[i], struct_item, next) {
                    return true;
                }
            }
            false
        }
        HirType::Ref { inner, .. }
        | HirType::MutRef(inner)
        | HirType::Slice(inner)
        | HirType::Array { elem: inner, .. } => ty_mentions_struct(hir, *inner, struct_item, next),
        HirType::Tuple(elems) => {
            for i in 0usize..elems.len() {
                if ty_mentions_struct(hir, elems[i], struct_item, next) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Returns true iff `ty` is `&mut T` where `T` mentions `struct_item`.
fn ty_is_mut_ref_to_struct(hir: &HirArena, ty: HirTyId, struct_item: HirItemId) -> bool {
    match hir.get_ty(ty) {
        Option::Some(HirType::MutRef(inner)) => ty_mentions_struct(hir, *inner, struct_item, 16u32),
        _ => false,
    }
}

/// Returns true when item `id` is a member of a trait `impl` (`parent_impl` points to a trait `Impl`).
fn item_is_trait_impl_member(hir: &HirArena, id: HirItemId) -> bool {
    match hir.get_item(id) {
        Option::Some(it) => match &it.kind {
            HirItemKind::Fn { parent_impl: Option::Some(impl_id), .. } => match hir.get_item(*impl_id) {
                Option::Some(imp) => match &imp.kind {
                    HirItemKind::Impl { trait_item, .. } => trait_item.is_some(),
                    _ => false,
                },
                Option::None => false,
            },
            HirItemKind::Law { is_trait_member, .. } => *is_trait_member,
            _ => false,
        },
        Option::None => false,
    }
}

/// Builds a stable `#k`-free anchor string for `S::invariant` packing obligations (`<struct_name>`).
fn struct_anchor_string(hir: &HirArena, struct_item: HirItemId) -> String with Alloc {
    match hir.get_item(struct_item) {
        Option::Some(it) => {
            let cs = it.name.components();
            if cs.len() > 0usize {
                match &cs[cs.len() - 1usize] {
                    NameComponent::Str(s) => s.clone(),
                    NameComponent::Num(_) => String::from_str("Self"),
                }
            } else {
                String::from_str("Self")
            }
        }
        Option::None => String::from_str("Self"),
    }
}

/// Scans an expression inside `owner` for outgoing calls to boundary items passing `struct_item`
/// and appends `RepackOnBoundaryCall` sites.
fn scan_boundary_calls_for_struct(
    hir: &HirArena,
    owner: HirItemId,
    struct_item: HirItemId,
    struct_mod: HirModId,
    expr_id: HirExprId,
    sites: &mut Vec<InvariantPackSite>,
    limit: u32,
) with Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let next = limit - 1u32;
    let expr = hir.expr(expr_id);
    match &expr.kind {
        HirExprKind::Call { callee, args, .. } => {
            if (callee.index() as usize) < hir.items.len() {
                let cal = hir.item(*callee);
                let crosses = is_struct_invariant_boundary(
                    cal.parent_mod,
                    struct_mod,
                    cal.vis,
                    item_is_trait_impl_member(hir, *callee),
                );
                if crosses {
                    for ai in 0usize..args.len() {
                        let (ae, _) = args[ai];
                        if (ae.index() as usize) < hir.exprs.len()
                            && ty_mentions_struct(hir, hir.expr(ae).ty, struct_item, 16u32)
                        {
                            let target_local = match &hir.expr(ae).kind {
                                HirExprKind::Local(lid) => Option::Some(*lid),
                                _ => Option::None,
                            };
                            let lbl = hir.make_ob_label(
                                owner,
                                Option::None,
                                ObKind::StructInv,
                                Option::None,
                                struct_anchor_string(hir, struct_item),
                            );
                            sites.push(InvariantPackSite {
                                owner,
                                struct_item,
                                edge: InvariantEdgeKind::RepackOnBoundaryCall,
                                target_local,
                                label: lbl,
                                span: hir.expr(ae).span.copy(),
                            });
                        }
                    }
                }
            }
            for ai in 0usize..args.len() {
                let (ae, _) = args[ai];
                scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, ae, sites, next);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *init, sites, next);
                            match else_block {
                                Option::Some(eb) => scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *eb, sites, next),
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::Defer(e)
                        | HirStmtKind::GhostStmt(e) => {
                            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *e, sites, next);
                        }
                        HirStmtKind::Assert { prop, .. } => {
                            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *prop, sites, next);
                        }
                        HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *t, sites, next),
                Option::None => {}
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *cond, sites, next);
            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *then_branch, sites, next);
            match else_branch {
                Option::Some(eb) => scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *eb, sites, next),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *scrutinee, sites, next);
            for ai in 0usize..arms.len() {
                scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, arms[ai].body, sites, next);
            }
        }
        HirExprKind::Loop { body, .. }
        | HirExprKind::While { body, .. }
        | HirExprKind::For { body, .. } => {
            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *body, sites, next);
        }
        HirExprKind::Handle { scrutinee, arms, .. } => {
            scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, *scrutinee, sites, next);
            for ai in 0usize..arms.len() {
                scan_boundary_calls_for_struct(hir, owner, struct_item, struct_mod, arms[ai].body, sites, next);
            }
        }
        _ => {}
    }
}

/// Validates `invariant [name:] { P }` blocks on every `struct` in `hir` and plans all
/// module-boundary unpack and re-pack sites (`UnpackOnEntry`, `RepackOnReturn`,
/// `RepackOnBoundaryCall`, and `RepackOnCtlAbort` for `&mut S` parameters).
pub fn plan_struct_invariant_packing(
    hir: &HirArena,
) -> (plan: (Vec<StructInvariantMeta>, Vec<InvariantPackSite>, usize)) with Diag + Alloc + Steps
    ensures true
{
    let mut metas: Vec<StructInvariantMeta> = Vec::new();
    let mut sites: Vec<InvariantPackSite> = Vec::new();
    let mut errors = 0usize;

    // 1. Validate every struct carrying `invariant` blocks.
    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let it = &hir.items[i];
        match &it.kind {
            HirItemKind::Struct { fields, invariants, all_fields_private, .. } => {
                if invariants.len() > 0usize {
                    let mut all_priv = *all_fields_private;
                    for fi in 0usize..fields.len() {
                        let fid = fields[fi];
                        if (fid.index() as usize) < hir.fields.len() {
                            let f = hir.field(fid);
                            if f.vis.is_module_visible() {
                                all_priv = false;
                                Diag::report(make_front_diag(
                                    FrontDiagCode::InvariantPubField,
                                    DiagSeverity::Error,
                                    "a struct with an `invariant` block cannot have `pub` or `pub(crate)` fields",
                                    f.span.copy(),
                                    Option::Some("make the field module-private and expose a checked accessor"),
                                ));
                                errors += 1usize;
                            }
                        }
                    }
                    if !(*all_fields_private) && errors == 0usize {
                        Diag::report(make_front_diag(
                            FrontDiagCode::InvariantPubField,
                            DiagSeverity::Error,
                            "a struct with an `invariant` block must keep all fields module-private",
                            it.span.copy(),
                            Option::Some("remove `pub` / `pub(crate)` from the struct's fields"),
                        ));
                        errors += 1usize;
                    }
                    let mut clause_ids: Vec<HirClauseId> = Vec::with_capacity(invariants.len());
                    for ci in 0usize..invariants.len() {
                        let cid = invariants[ci];
                        clause_ids.push(cid);
                        if (cid.index() as usize) < hir.clauses.len() && hir.clause(cid).by_step.is_some() {
                            Diag::report(make_front_diag(
                                FrontDiagCode::InvalidStructInvariant,
                                DiagSeverity::Error,
                                "struct `invariant` clauses cannot carry `by` justifications",
                                hir.clause(cid).span.copy(),
                                Option::Some("remove `by` from the struct `invariant` clause"),
                            ));
                            errors += 1usize;
                        }
                    }
                    metas.push(StructInvariantMeta {
                        struct_item: it.id,
                        defining_mod: it.parent_mod,
                        clause_ids,
                        all_fields_private: all_priv,
                    });
                }
            }
            _ => {}
        }
    }

    // 2. Plan module-boundary unpack and re-pack sites (normal returns, boundary calls, `ctl` aborts).
    for mi in 0usize..metas.len() {
        let s_item = metas[mi].struct_item;
        let s_mod = metas[mi].defining_mod;
        for i in 0usize..hir.items.len() {
            Steps::tick(1u64);
            let it = &hir.items[i];
            let is_trait_mem = item_is_trait_impl_member(hir, it.id);
            let crosses = is_struct_invariant_boundary(it.parent_mod, s_mod, it.vis, is_trait_mem);
            match &it.kind {
                HirItemKind::Fn { params, ret_ty, body, .. } => {
                    if crosses {
                        for pi in 0usize..params.len() {
                            let lid = params[pi];
                            if (lid.index() as usize) < hir.locals.len() {
                                let loc = hir.local(lid);
                                if ty_mentions_struct(hir, loc.ty, s_item, 16u32) {
                                    let anchor = struct_anchor_string(hir, s_item);
                                    sites.push(InvariantPackSite {
                                        owner: it.id,
                                        struct_item: s_item,
                                        edge: InvariantEdgeKind::UnpackOnEntry,
                                        target_local: Option::Some(lid),
                                        label: hir.make_ob_label(
                                            it.id,
                                            Option::None,
                                            ObKind::StructInv,
                                            Option::None,
                                            anchor.clone(),
                                        ),
                                        span: loc.span.copy(),
                                    });
                                    if ty_is_mut_ref_to_struct(hir, loc.ty, s_item) {
                                        sites.push(InvariantPackSite {
                                            owner: it.id,
                                            struct_item: s_item,
                                            edge: InvariantEdgeKind::RepackOnReturn,
                                            target_local: Option::Some(lid),
                                            label: hir.make_ob_label(
                                                it.id,
                                                Option::None,
                                                ObKind::StructInv,
                                                Option::None,
                                                anchor.clone(),
                                            ),
                                            span: it.span.copy(),
                                        });
                                        // `&mut S` must also re-pack on every `ctl` abort exit edge!
                                        sites.push(InvariantPackSite {
                                            owner: it.id,
                                            struct_item: s_item,
                                            edge: InvariantEdgeKind::RepackOnCtlAbort,
                                            target_local: Option::Some(lid),
                                            label: hir.make_ob_label(
                                                it.id,
                                                Option::None,
                                                ObKind::StructInv,
                                                Option::None,
                                                anchor,
                                            ),
                                            span: it.span.copy(),
                                        });
                                    }
                                }
                            }
                        }
                        if ty_mentions_struct(hir, *ret_ty, s_item, 16u32) {
                            let anchor = struct_anchor_string(hir, s_item);
                            sites.push(InvariantPackSite {
                                owner: it.id,
                                struct_item: s_item,
                                edge: InvariantEdgeKind::RepackOnReturn,
                                target_local: Option::None,
                                label: hir.make_ob_label(
                                    it.id,
                                    Option::None,
                                    ObKind::StructInv,
                                    Option::None,
                                    anchor,
                                ),
                                span: it.span.copy(),
                            });
                        }
                    }
                    // Any function inside `S`'s defining module calling a boundary item with `S` re-packs first.
                    if it.parent_mod == s_mod {
                        match body {
                            Option::Some(bid) => {
                                if (bid.index() as usize) < hir.bodies.len() {
                                    scan_boundary_calls_for_struct(
                                        hir,
                                        it.id,
                                        s_item,
                                        s_mod,
                                        hir.body(*bid).root,
                                        &mut sites,
                                        48u32,
                                    );
                                }
                            }
                            Option::None => {}
                        }
                    }
                }
                HirItemKind::Law { params, .. } => {
                    if crosses {
                        for pi in 0usize..params.len() {
                            let lid = params[pi];
                            if (lid.index() as usize) < hir.locals.len() {
                                let loc = hir.local(lid);
                                if ty_mentions_struct(hir, loc.ty, s_item, 16u32) {
                                    let anchor = struct_anchor_string(hir, s_item);
                                    sites.push(InvariantPackSite {
                                        owner: it.id,
                                        struct_item: s_item,
                                        edge: InvariantEdgeKind::UnpackOnEntry,
                                        target_local: Option::Some(lid),
                                        label: hir.make_ob_label(
                                            it.id,
                                            Option::None,
                                            ObKind::StructInv,
                                            Option::None,
                                            anchor,
                                        ),
                                        span: loc.span.copy(),
                                    });
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    (metas, sites, errors)
}

// ---- Recursive Mode, `old(p)`, Pure-Ghost-Discard & `TokenIndex` Checking ---------------------------

/// Registers all bindings introduced by pattern `pat_id` into `env`.
fn register_pat_locals(
    hir: &HirArena,
    pat_id: HirPatId,
    env: &mut ModeEnv,
    limit: u32,
) with Alloc
    decreases limit
{
    if limit == 0u32 || (pat_id.index() as usize) >= hir.pats.len() {
        return;
    }
    let next = limit - 1u32;
    match &hir.pat(pat_id).kind {
        HirPatKind::Binding { local, subpat, .. } => {
            if (local.index() as usize) < hir.locals.len() {
                env.register_local(hir, *local);
            }
            match subpat {
                Option::Some(sp) => register_pat_locals(hir, *sp, env, next),
                Option::None => {}
            }
        }
        HirPatKind::Tuple(ps) | HirPatKind::Or(ps) => {
            for i in 0usize..ps.len() {
                register_pat_locals(hir, ps[i], env, next);
            }
        }
        HirPatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() {
                let (_, fp) = fields[i];
                register_pat_locals(hir, fp, env, next);
            }
        }
        HirPatKind::Variant { fields, .. } => {
            for i in 0usize..fields.len() {
                register_pat_locals(hir, fields[i], env, next);
            }
        }
        HirPatKind::Slice { prefix, rest, suffix } => {
            for i in 0usize..prefix.len() {
                register_pat_locals(hir, prefix[i], env, next);
            }
            if let Option::Some(rp) = rest {
                register_pat_locals(hir, *rp, env, next);
            }
            for i in 0usize..suffix.len() {
                register_pat_locals(hir, suffix[i], env, next);
            }
        }
        HirPatKind::Ref(inner) => register_pat_locals(hir, *inner, env, next),
        _ => {}
    }
}

/// Checks whether discarding `expr_id` with `;` in ghost mode triggers `error[pure-ghost-discarded]`.
fn is_pure_ghost_discard_expr(hir: &HirArena, expr_id: HirExprId) -> bool {
    if (expr_id.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let e = hir.expr(expr_id);
    match &e.kind {
        HirExprKind::Assign { .. }
        | HirExprKind::Return { .. }
        | HirExprKind::Break { .. }
        | HirExprKind::Continue { .. }
        | HirExprKind::Resume { .. }
        | HirExprKind::Loop { .. }
        | HirExprKind::While { .. }
        | HirExprKind::For { .. }
        | HirExprKind::If { .. }
        | HirExprKind::Match { .. }
        | HirExprKind::Block { .. }
        | HirExprKind::Trap(_)
        | HirExprKind::Unreachable
        | HirExprKind::Todo
        | HirExprKind::Error => false,
        _ => match hir.get_ty(e.ty) {
            Option::Some(HirType::Unit)
            | Option::Some(HirType::Never)
            | Option::Some(HirType::Proof(_))
            | Option::Some(HirType::Error)
            | Option::None => false,
            Option::Some(HirType::Tuple(ts)) => ts.len() > 0usize,
            _ => true,
        },
    }
}

/// Checks an expression under `env`, `old_pos`, and `allow_result_binder`, returning error count.
fn check_expr_modes(
    hir: &HirArena,
    expr_id: HirExprId,
    env: &mut ModeEnv,
    old_pos: OldPosition,
    allow_result_binder: bool,
) -> usize with Diag + Alloc + Steps + div {
    Steps::tick(1u64);
    if (expr_id.index() as usize) >= hir.exprs.len() {
        return 0usize;
    }
    let expr = hir.expr(expr_id);
    let mut errs = 0usize;

    match &expr.kind {
        HirExprKind::Local(lid) => {
            if (lid.index() as usize) < hir.locals.len() {
                let loc = hir.local(*lid);
                if loc.is_result_binder {
                    if !allow_result_binder {
                        Diag::report(make_front_diag(
                            FrontDiagCode::ResultInBody,
                            DiagSeverity::Error,
                            "contract result binder is only in scope in `ensures` clauses",
                            expr.span.copy(),
                            Option::Some("bind a local variable in the body instead"),
                        ));
                        errs += 1usize;
                    }
                } else {
                    match env.find_local(*lid) {
                        Option::Some(idx) => {
                            let st = env.locals[idx].copy();
                            if !env.check_local_read(&st, expr.span.copy()) {
                                errs += 1usize;
                            }
                        }
                        Option::None => {
                            if !mode_read_allowed(env.active_mode, loc.mode) {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::GhostInExec,
                                    DiagSeverity::Error,
                                    "executable code cannot read a `ghost` binding",
                                    expr.span.copy(),
                                    Option::Some("move this read into a `ghost { .. }` block or `assert`"),
                                ));
                                errs += 1usize;
                            }
                        }
                    }
                }
            }
        }
        HirExprKind::Old(lid) => {
            if env.active_mode == HirMode::Exec {
                Diag::report(make_front_diag(
                    FrontDiagCode::InvalidOldParam,
                    DiagSeverity::Error,
                    "`old(p)` may only appear in ghost specifications or `ghost { .. }` blocks",
                    expr.span.copy(),
                    Option::Some("move `old(p)` into a `ghost` block or contract clause"),
                ));
                errs += 1usize;
            } else if !old_allowed_at(old_pos) {
                Diag::report(make_front_diag(
                    FrontDiagCode::InvalidOldParam,
                    DiagSeverity::Error,
                    "`old(p)` is not permitted in `requires`, `ok_if`, function `decreases`, or `law` items",
                    expr.span.copy(),
                    Option::Some("reference `p` directly (pre-state values are already in scope here)"),
                ));
                errs += 1usize;
            } else {
                let is_mut_param = match env.find_local(*lid) {
                    Option::Some(idx) => env.locals[idx].is_mut_param,
                    Option::None => {
                        if (lid.index() as usize) < hir.locals.len() {
                            let loc = hir.local(*lid);
                            loc.is_param && match hir.get_ty(loc.ty) {
                                Option::Some(t) => t.is_mut_ref(),
                                Option::None => false,
                            }
                        } else {
                            false
                        }
                    }
                };
                if !is_mut_param {
                    Diag::report(make_front_diag(
                        FrontDiagCode::InvalidOldParam,
                        DiagSeverity::Error,
                        "`old(p)` may only wrap a `&mut` parameter (`old(self).field`, not `old(self.field)`)",
                        expr.span.copy(),
                        Option::Some("pass a `&mut` parameter name directly to `old(..)`"),
                    ));
                    errs += 1usize;
                }
            }
        }
        HirExprKind::Field { base, field_is_ghost, .. } => {
            errs += check_expr_modes(hir, *base, env, old_pos, allow_result_binder);
            if *field_is_ghost && env.active_mode == HirMode::Exec {
                Diag::report(make_front_diag(
                    FrontDiagCode::GhostInExec,
                    DiagSeverity::Error,
                    "executable code cannot read a `ghost` field",
                    expr.span.copy(),
                    Option::Some("read ghost fields inside `ghost { .. }`, `assert`, or contracts"),
                ));
                errs += 1usize;
            }
        }
        HirExprKind::GhostBlock(inner) => {
            if env.active_mode == HirMode::Ghost {
                Diag::report(make_front_diag(
                    FrontDiagCode::GhostInExec,
                    DiagSeverity::Warning,
                    "redundant `ghost` block inside an already-ghost context",
                    expr.span.copy(),
                    Option::Some("remove the inner `ghost` wrapper"),
                ));
            }
            let saved = env.active_mode;
            env.active_mode = HirMode::Ghost;
            let inner_pos = match old_pos {
                OldPosition::LawClauseOrBody => OldPosition::LawClauseOrBody,
                _ => OldPosition::GhostBodyCode,
            };
            errs += check_expr_modes(hir, *inner, env, inner_pos, allow_result_binder);
            env.active_mode = saved;
        }
        HirExprKind::Call { callee, args, has_token_index_arg, .. } => {
            if (callee.index() as usize) < hir.items.len() {
                let cal = hir.item(*callee);
                let callee_is_ghost = match &cal.kind {
                    HirItemKind::Fn { mode, .. } => *mode == HirMode::Ghost,
                    HirItemKind::Law { .. } => true,
                    _ => false,
                };
                if callee_is_ghost && env.active_mode == HirMode::Exec {
                    Diag::report(make_front_diag(
                        FrontDiagCode::GhostInExec,
                        DiagSeverity::Error,
                        "executable code cannot call a `ghost fn` or `law` directly",
                        expr.span.copy(),
                        Option::Some("wrap the call in `ghost { .. }` or `assert`"),
                    ));
                    errs += 1usize;
                }
            }
            let mut saw_ghost_arg = false;
            for ai in 0usize..args.len() {
                let (ae, is_ghost_arg) = args[ai];
                if is_ghost_arg {
                    saw_ghost_arg = true;
                    let saved = env.active_mode;
                    env.active_mode = HirMode::Ghost;
                    let arg_pos = match old_pos {
                        OldPosition::LawClauseOrBody => OldPosition::LawClauseOrBody,
                        _ => OldPosition::GhostBodyCode,
                    };
                    errs += check_expr_modes(hir, ae, env, arg_pos, allow_result_binder);
                    env.active_mode = saved;
                } else {
                    errs += check_expr_modes(hir, ae, env, old_pos, allow_result_binder);
                }
            }
            if *has_token_index_arg && env.active_mode == HirMode::Exec && !saw_ghost_arg {
                Diag::report(make_front_diag(
                    FrontDiagCode::GhostInExec,
                    DiagSeverity::Error,
                    "`TokenIndex` argument `&mut t[i]` must appear in a `ghost` argument position",
                    expr.span.copy(),
                    Option::Some("mark the token argument as `ghost &mut t[i]`"),
                ));
                errs += 1usize;
            }
        }
        HirExprKind::Perform { args, .. } => {
            for ai in 0usize..args.len() {
                let (ae, is_ghost_arg) = args[ai];
                if is_ghost_arg {
                    let saved = env.active_mode;
                    env.active_mode = HirMode::Ghost;
                    errs += check_expr_modes(hir, ae, env, OldPosition::GhostBodyCode, allow_result_binder);
                    env.active_mode = saved;
                } else {
                    errs += check_expr_modes(hir, ae, env, old_pos, allow_result_binder);
                }
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            errs += check_expr_modes(hir, *callee_expr, env, old_pos, allow_result_binder);
            // The callee already covers a receiver it wraps.
            let first = if hir.callee_is_field_of_receiver(*callee_expr, args) { 1usize } else { 0usize };
            for ai in first..args.len() {
                let (ae, is_ghost_arg) = args[ai];
                if is_ghost_arg {
                    let saved = env.active_mode;
                    env.active_mode = HirMode::Ghost;
                    errs += check_expr_modes(hir, ae, env, OldPosition::GhostBodyCode, allow_result_binder);
                    env.active_mode = saved;
                } else {
                    errs += check_expr_modes(hir, ae, env, old_pos, allow_result_binder);
                }
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    let s = hir.stmt(sid);
                    match &s.kind {
                        HirStmtKind::Let { pat, init, is_ghost, else_block, .. } => {
                            let saved = env.active_mode;
                            if *is_ghost {
                                env.active_mode = HirMode::Ghost;
                            }
                            let init_pos = if *is_ghost {
                                match old_pos {
                                    OldPosition::LawClauseOrBody => OldPosition::LawClauseOrBody,
                                    _ => OldPosition::GhostBodyCode,
                                }
                            } else {
                                old_pos
                            };
                            errs += check_expr_modes(hir, *init, env, init_pos, allow_result_binder);
                            match else_block {
                                Option::Some(eb) => {
                                    errs += check_expr_modes(hir, *eb, env, init_pos, allow_result_binder);
                                }
                                Option::None => {}
                            }
                            env.active_mode = saved;
                            register_pat_locals(hir, *pat, env, 32u32);
                        }
                        HirStmtKind::Assert { prop, .. } => {
                            let saved = env.active_mode;
                            env.active_mode = HirMode::Ghost;
                            let apos = match old_pos {
                                OldPosition::LawClauseOrBody => OldPosition::LawClauseOrBody,
                                _ => OldPosition::GhostBodyCode,
                            };
                            errs += check_expr_modes(hir, *prop, env, apos, allow_result_binder);
                            env.active_mode = saved;
                        }
                        HirStmtKind::GhostStmt(inner) => {
                            let saved = env.active_mode;
                            env.active_mode = HirMode::Ghost;
                            let gpos = match old_pos {
                                OldPosition::LawClauseOrBody => OldPosition::LawClauseOrBody,
                                _ => OldPosition::GhostBodyCode,
                            };
                            errs += check_expr_modes(hir, *inner, env, gpos, allow_result_binder);
                            env.active_mode = saved;
                        }
                        HirStmtKind::Defer(inner) => {
                            errs += check_expr_modes(hir, *inner, env, old_pos, allow_result_binder);
                        }
                        HirStmtKind::Expr { expr: e, has_semi } => {
                            errs += check_expr_modes(hir, *e, env, old_pos, allow_result_binder);
                            if *has_semi && env.active_mode == HirMode::Ghost && is_pure_ghost_discard_expr(hir, *e) {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::PureGhostDiscarded,
                                    DiagSeverity::Error,
                                    "pure non-`()` non-`Proof` ghost value discarded by `;`",
                                    s.span.copy(),
                                    Option::Some("bind the value with `let ghost _ = ..;` or remove `;`"),
                                ));
                                errs += 1usize;
                            }
                        }
                        HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => {
                    errs += check_expr_modes(hir, *t, env, old_pos, allow_result_binder);
                }
                Option::None => {}
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            errs += check_expr_modes(hir, *cond, env, old_pos, allow_result_binder);
            errs += check_expr_modes(hir, *then_branch, env, old_pos, allow_result_binder);
            match else_branch {
                Option::Some(eb) => {
                    errs += check_expr_modes(hir, *eb, env, old_pos, allow_result_binder);
                }
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            errs += check_expr_modes(hir, *scrutinee, env, old_pos, allow_result_binder);
            for ai in 0usize..arms.len() {
                register_pat_locals(hir, arms[ai].pat, env, 32u32);
                match arms[ai].guard {
                    Option::Some(g) => {
                        errs += check_expr_modes(hir, g, env, old_pos, allow_result_binder);
                    }
                    Option::None => {}
                }
                errs += check_expr_modes(hir, arms[ai].body, env, old_pos, allow_result_binder);
            }
        }
        HirExprKind::Loop { invariants, decreases, body, .. } => {
            let saved = env.active_mode;
            env.active_mode = HirMode::Ghost;
            for ii in 0usize..invariants.len() {
                let cid = invariants[ii];
                if (cid.index() as usize) < hir.clauses.len() {
                    errs += check_expr_modes(hir, hir.clause(cid).expr, env, OldPosition::LoopOrHandlerInvariant, false);
                }
            }
            match decreases {
                Option::Some(cid) => {
                    if (cid.index() as usize) < hir.clauses.len() {
                        errs += check_expr_modes(hir, hir.clause(*cid).expr, env, OldPosition::LoopDecreasesClause, false);
                    }
                }
                Option::None => {}
            }
            env.active_mode = saved;
            errs += check_expr_modes(hir, *body, env, old_pos, allow_result_binder);
        }
        HirExprKind::While { cond, invariants, decreases, body, .. } => {
            errs += check_expr_modes(hir, *cond, env, old_pos, allow_result_binder);
            let saved = env.active_mode;
            env.active_mode = HirMode::Ghost;
            for ii in 0usize..invariants.len() {
                let cid = invariants[ii];
                if (cid.index() as usize) < hir.clauses.len() {
                    errs += check_expr_modes(hir, hir.clause(cid).expr, env, OldPosition::LoopOrHandlerInvariant, false);
                }
            }
            match decreases {
                Option::Some(cid) => {
                    if (cid.index() as usize) < hir.clauses.len() {
                        errs += check_expr_modes(hir, hir.clause(*cid).expr, env, OldPosition::LoopDecreasesClause, false);
                    }
                }
                Option::None => {}
            }
            env.active_mode = saved;
            errs += check_expr_modes(hir, *body, env, old_pos, allow_result_binder);
        }
        HirExprKind::For { pat, iter_expr, invariants, body, .. } => {
            errs += check_expr_modes(hir, *iter_expr, env, old_pos, allow_result_binder);
            register_pat_locals(hir, *pat, env, 32u32);
            let saved = env.active_mode;
            env.active_mode = HirMode::Ghost;
            for ii in 0usize..invariants.len() {
                let cid = invariants[ii];
                if (cid.index() as usize) < hir.clauses.len() {
                    errs += check_expr_modes(hir, hir.clause(cid).expr, env, OldPosition::LoopOrHandlerInvariant, false);
                }
            }
            env.active_mode = saved;
            errs += check_expr_modes(hir, *body, env, old_pos, allow_result_binder);
        }
        HirExprKind::Handle { scrutinee, invariants, arms, is_ghost, .. } => {
            if *is_ghost && env.active_mode == HirMode::Exec {
                Diag::report(make_front_diag(
                    FrontDiagCode::GhostInExec,
                    DiagSeverity::Error,
                    "ghost `handle` expression cannot appear directly in executable mode",
                    expr.span.copy(),
                    Option::Some("place the ghost `handle` inside a `ghost` block or `ghost fn`"),
                ));
                errs += 1usize;
            }
            errs += check_expr_modes(hir, *scrutinee, env, old_pos, allow_result_binder);
            let saved = env.active_mode;
            env.active_mode = HirMode::Ghost;
            for ii in 0usize..invariants.len() {
                let cid = invariants[ii];
                if (cid.index() as usize) < hir.clauses.len() {
                    errs += check_expr_modes(hir, hir.clause(cid).expr, env, OldPosition::LoopOrHandlerInvariant, false);
                }
            }
            env.active_mode = saved;
            for ai in 0usize..arms.len() {
                for pi in 0usize..arms[ai].param_pats.len() {
                    register_pat_locals(hir, arms[ai].param_pats[pi], env, 32u32);
                }
                errs += check_expr_modes(hir, arms[ai].body, env, old_pos, allow_result_binder);
            }
        }
        HirExprKind::Binary { lhs, rhs, .. } | HirExprKind::Assign { lhs, rhs, .. } => {
            errs += check_expr_modes(hir, *lhs, env, old_pos, allow_result_binder);
            errs += check_expr_modes(hir, *rhs, env, old_pos, allow_result_binder);
        }
        HirExprKind::Unary { operand, .. } => {
            errs += check_expr_modes(hir, *operand, env, old_pos, allow_result_binder);
        }
        HirExprKind::TryOp { expr: e, .. }
        | HirExprKind::Cast { expr: e, .. }
        | HirExprKind::Narrow { expr: e, .. } => {
            errs += check_expr_modes(hir, *e, env, old_pos, allow_result_binder);
        }
        HirExprKind::Index { base, index } => {
            errs += check_expr_modes(hir, *base, env, old_pos, allow_result_binder);
            errs += check_expr_modes(hir, *index, env, old_pos, allow_result_binder);
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            errs += check_expr_modes(hir, *base, env, old_pos, allow_result_binder);
            match lo { Option::Some(e) => { errs += check_expr_modes(hir, *e, env, old_pos, allow_result_binder); } Option::None => {} }
            match hi { Option::Some(e) => { errs += check_expr_modes(hir, *e, env, old_pos, allow_result_binder); } Option::None => {} }
        }
        HirExprKind::StructLit { fields, .. } => {
            for fi in 0usize..fields.len() {
                let (_, fe) = fields[fi];
                errs += check_expr_modes(hir, fe, env, old_pos, allow_result_binder);
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for ei in 0usize..es.len() {
                errs += check_expr_modes(hir, es[ei], env, old_pos, allow_result_binder);
            }
        }
        HirExprKind::Return { value }
        | HirExprKind::Resume { value }
        | HirExprKind::Break { value, .. } => match value {
            Option::Some(v) => {
                errs += check_expr_modes(hir, *v, env, old_pos, allow_result_binder);
            }
            Option::None => {}
        },
        HirExprKind::Quant { body, .. } => {
            errs += check_expr_modes(hir, *body, env, old_pos, allow_result_binder);
        }
        HirExprKind::Returns { call, expected, .. } => {
            errs += check_expr_modes(hir, *call, env, old_pos, allow_result_binder);
            errs += check_expr_modes(hir, *expected, env, old_pos, allow_result_binder);
        }
        HirExprKind::Calc { start, steps } => {
            errs += check_expr_modes(hir, *start, env, old_pos, allow_result_binder);
            for si in 0usize..steps.len() {
                errs += check_expr_modes(hir, steps[si].rhs, env, old_pos, allow_result_binder);
            }
        }
        HirExprKind::Induction { arms, .. } => {
            for ai in 0usize..arms.len() {
                errs += check_expr_modes(hir, arms[ai].body, env, old_pos, allow_result_binder);
            }
        }
        _ => {}
    }

    errs
}

/// Maps a function-signature `ClauseKind` to its `OldPosition`.
fn clause_kind_to_old_pos(kind: ClauseKind, is_law: bool) -> OldPosition {
    if is_law {
        return OldPosition::LawClauseOrBody;
    }
    match kind {
        ClauseKind::Requires => OldPosition::RequiresClause,
        ClauseKind::OkIf => OldPosition::OkIfClause,
        ClauseKind::Ensures => OldPosition::EnsuresClause,
        ClauseKind::Exits => OldPosition::ExitsClause,
        ClauseKind::Decreases => OldPosition::FnDecreasesClause,
        ClauseKind::Invariant => OldPosition::LoopOrHandlerInvariant,
    }
}

/// Checks quantity-0 `exec` vs `ghost` isolation, linear token pass-through, `old(p)` placement,
/// pure ghost discard detection, `TokenIndex` argument placement, `#[ext_op(def)]` target
/// validation, and `S::invariant` packing across the entire crate `hir`.
pub fn check_crate_modes(
    hir: &HirArena,
) -> (report: ModesReport) with Diag + Alloc + Steps + div
    ensures report.expr_erasure.len() == hir.exprs.len()
{
    let (struct_invariants, pack_sites, inv_errors) = plan_struct_invariant_packing(hir);
    let mut error_count = inv_errors;

    // 1. Classify pre-Core₀ erasure for every HIR expression.
    let mut expr_erasure: Vec<ErasureKind> = Vec::with_capacity(hir.exprs.len());
    for ei in 0usize..hir.exprs.len()
        invariant expr_erasure.len() == ei
    {
        let e = &hir.exprs[ei];
        let lin = if hir.is_ty_linear(e.ty) {
            Linearity::Linear
        } else {
            Linearity::Discardable
        };
        expr_erasure.push(classify_erasure(e.mode, lin));
    }

    // 2. Validate `#[ext_op(def)]` targets and mode/old/pure-discard rules across all items.
    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let it = &hir.items[i];
        if !validate_ext_op_attr(hir, it.id) {
            error_count += 1usize;
        }
        match &it.kind {
            HirItemKind::Fn { mode, params, ret_parts, clauses, body, .. } => {
                let mut env = ModeEnv::new(*mode);
                for pi in 0usize..params.len() {
                    let lid = params[pi];
                    if (lid.index() as usize) < hir.locals.len() {
                        env.register_local(hir, lid);
                    }
                }
                for ri in 0usize..ret_parts.len() {
                    match ret_parts[ri].binder {
                        Option::Some(bid) => {
                            if (bid.index() as usize) < hir.locals.len() {
                                env.register_local(hir, bid);
                            }
                        }
                        Option::None => {}
                    }
                }
                // Check contract clauses in ghost mode (`old(p)` allowed on `&mut` params even in `ghost fn`s).
                let saved_mode = env.active_mode;
                env.active_mode = HirMode::Ghost;
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        let opos = clause_kind_to_old_pos(cl.kind, false);
                        let allow_res = result_binder_in_scope(cl.kind);
                        error_count += check_expr_modes(hir, cl.expr, &mut env, opos, allow_res);
                    }
                }
                env.active_mode = saved_mode;
                // Check function body in declared mode (`result` binder never allowed in body).
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            error_count += check_expr_modes(
                                hir,
                                hir.body(*bid).root,
                                &mut env,
                                OldPosition::GhostBodyCode,
                                false,
                            );
                        }
                    }
                    Option::None => {}
                }
            }
            HirItemKind::Law { params, clauses, body, .. } => {
                let mut env = ModeEnv::new(HirMode::Ghost);
                for pi in 0usize..params.len() {
                    let lid = params[pi];
                    if (lid.index() as usize) < hir.locals.len() {
                        env.register_local(hir, lid);
                    }
                }
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        error_count += check_expr_modes(
                            hir,
                            cl.expr,
                            &mut env,
                            OldPosition::LawClauseOrBody,
                            false,
                        );
                    }
                }
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            error_count += check_expr_modes(
                                hir,
                                hir.body(*bid).root,
                                &mut env,
                                OldPosition::LawClauseOrBody,
                                false,
                            );
                        }
                    }
                    Option::None => {}
                }
            }
            HirItemKind::Const { mode, body, .. } => match body {
                Option::Some(bid) => {
                    if (bid.index() as usize) < hir.bodies.len() {
                        let mut env = ModeEnv::new(*mode);
                        error_count += check_expr_modes(
                            hir,
                            hir.body(*bid).root,
                            &mut env,
                            OldPosition::RequiresClause,
                            false,
                        );
                    }
                }
                Option::None => {}
            },
            _ => {}
        }
    }

    ModesReport {
        expr_erasure,
        struct_invariants,
        pack_sites,
        error_count,
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Quantity-0 non-interference: executable code is never permitted to read a ghost binding.
#[simp]
pub law exec_never_reads_ghost()
    ensures !mode_read_allowed(HirMode::Exec, HirMode::Ghost)
    by crush([mode_read_allowed]);

/// Ghost code may read both executable and ghost values.
#[simp]
pub law ghost_reads_both_modes(m: HirMode)
    ensures mode_read_allowed(HirMode::Ghost, m)
    by crush([mode_read_allowed]);

/// Linear ghost tokens survive pre-Core₀ erasure (`KeepLinearToken`), whereas non-linear ghost
/// values erase completely (`EraseGhost`).
pub law linear_tokens_survive_pre_core_erasure()
    ensures classify_erasure(HirMode::Ghost, Linearity::Linear) == ErasureKind::KeepLinearToken
        && classify_erasure(HirMode::Ghost, Linearity::Discardable) == ErasureKind::EraseGhost
    by crush([classify_erasure]);

/// `old(p)` is always refused in `requires`, `ok_if`, function `decreases`, and `law`s.
pub law old_forbidden_in_pre_and_laws()
    ensures !old_allowed_at(OldPosition::RequiresClause)
        && !old_allowed_at(OldPosition::OkIfClause)
        && !old_allowed_at(OldPosition::FnDecreasesClause)
        && !old_allowed_at(OldPosition::LawClauseOrBody)
    by crush([old_allowed_at]);

/// Every `pub` or `pub(crate)` item and every trait `impl` member in `S`'s defining module is an
/// invariant packing boundary for `S`.
pub law module_boundary_covers_pub_crate_and_trait_impl(m: HirModId)
    ensures is_struct_invariant_boundary(m, m, Visibility::Pub, false)
        && is_struct_invariant_boundary(m, m, Visibility::Crate, false)
        && is_struct_invariant_boundary(m, m, Visibility::Private, true)
        && !is_struct_invariant_boundary(m, m, Visibility::Private, false)
    by crush([is_struct_invariant_boundary, Visibility::is_module_visible]);
