//! Effect system, row inference & boundary checking, `T::Drop`, handlers, `exits`, and `?` lowering
//! (`compiler/front/effects.tl`).:
//!
//! - Effect declarations: `fn` (tail-resumptive) vs `ctl fn` (control), `error[generic-effect-op]`
//!   (operations take no generic parameters), `fn op(..) -> !` fix-it to `ctl fn`, stateless
//!   per-call `requires`/`ensures`/`exits` without `by`, and ghost-only inherent `impl<..> E<..>`.
//! - Row algebra & polymorphism: order-independent set semantics (`div` then `trap` printed last),
//!   explicit empty row `()`, associated effects defaulting to `()` in impls, `T::Drop` computed
//!   structurally and separately from `Discard`, and strict exclusion of `div`/`trap` from every
//!   row variable (`effect E`, `Self::E`, `T::Drop`).
//! - Unbounded worklist call-graph inference on module-private items (no 8-round cap),
//!   exact module-boundary verification on every `pub` and `pub(crate)` `fn`, `ghost fn`, and
//!   `law`, first-class `no-trap` (`with ()` / `#[no_trap]`) call-cone verification,
//!   trait-impl narrowing checks, `law` row restrictions, and `main` row validation.
//! - `handle e [invariant ..] with { arms }` checking: per-effect exhaustiveness, tail-position
//!   `resume`, tail-resumptive arm non-escape and outer-`ctl` exclusion, `ctl` abort-edge `exits`
//!   and reverse-order `defer`/drop/copy-out edges, and ghost `handle` support.
//! - `?` typing strictly from the **innermost enclosing `fn` or closure**'s exec result type
//!   before row inference, with `error[try-ghost-result]` when paired with `ghost` tuple results.

use crate::hir::{
    BuiltinAttrKind, ClauseKind, EffectAtom, EffectClass, FrontDiagCode, HirArena, HirAttrKind,
    HirBodyId, HirClauseId, HirEffectOp, HirEffectRow, HirExprId, HirExprKind, HirGenericId,
    HirGenericKind, HirHandleArm, HirItemId, HirItemKind, HirLocalId, HirMode, HirPatId,
    HirPatKind, HirRowId, HirStmtKind, HirTyId, HirType, HirUnOp, Linearity, TryLowerKind,
    Visibility, atoms_has_div, atoms_has_trap, atoms_row_var_safe, make_front_diag,
};
use door::types::{DiagSeverity, ObKind, ObLabel, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Canonical Row Set Algebra ----------------------------------------------------------------------

/// Normalized, deduplicated set of `EffectAtom`s used during effect checking and inference.
pub struct RowSet {
    /// Distinct effect atoms in deterministic written order, with `Div` and `Trap` ordered last.
    pub atoms: Vec<EffectAtom>,
    /// True when explicitly pinned empty via `with ()` (suppressing private-item inference).
    pub pinned_empty: bool,
}

impl Drop for RowSet {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let RowSet { atoms, pinned_empty: _ } = self;
        let _ = atoms;
    }
}

impl Clone for RowSet {
    effect E = Alloc;
    fn clone(&self) -> (c: RowSet) with Alloc
        ensures c.pinned_empty == self.pinned_empty && c.atoms.len() == self.atoms.len()
    {
        let mut atoms: Vec<EffectAtom> = Vec::with_capacity(self.atoms.len());
        for i in 0usize..self.atoms.len()
            invariant atoms.len() == i
        {
            atoms.push(self.atoms[i].clone());
        }
        RowSet {
            atoms,
            pinned_empty: self.pinned_empty,
        }
    }
}

impl View for RowSet {
    ghost type V = Seq<EffectAtom>;

    open(pub) ghost fn view(&self) -> Seq<EffectAtom> {
        self.atoms.view()
    }
}

/// Ghost membership test in a `Seq<EffectAtom>`.
pub open(pub) ghost fn row_contains_spec(row: Seq<EffectAtom>, atom: EffectAtom) -> bool {
    exists i in 0..row.len() { row.index_at(i) == atom }
}

/// Ghost subset relation `sub ⊆ sup` over effect rows.
pub open(pub) ghost fn row_subset_spec(sub: Seq<EffectAtom>, sup: Seq<EffectAtom>) -> Prop {
    forall i: Nat {
        i < sub.len() ==> row_contains_spec(sup, sub.index_at(i))
    }
}

/// Ghost validity predicate for a `law`'s effect row: no `div`, no `trap`, and no unhandled `ctl`
/// effects.
pub open(pub) ghost fn law_row_valid_spec(
    row: Seq<EffectAtom>,
    is_ctl_atom: ghost fn(EffectAtom) -> bool,
) -> bool {
    !atoms_has_div(row)
        && !atoms_has_trap(row)
        && forall i in 0..row.len() { !is_ctl_atom(row.index_at(i)) }
}

/// Ghost predicate: `written` covers `inferred` at a module boundary (`pub` or `pub(crate)`).
pub open(pub) ghost fn boundary_row_covers_spec(
    inferred: Seq<EffectAtom>,
    written: Seq<EffectAtom>,
) -> Prop {
    row_subset_spec(inferred, written)
}

impl RowSet {
    /// Constructs an empty `RowSet` (`()` when `pinned_empty == true`).
    pub fn empty(pinned_empty: bool) -> (r: RowSet) with Alloc
        ensures r.view().len() == 0 && r.pinned_empty == pinned_empty
    {
        RowSet { atoms: Vec::new(), pinned_empty }
    }

    /// Projects a stored `HirEffectRow` from `hir` into a normalized `RowSet`.
    pub fn from_hir(hir: &HirArena, row_id: HirRowId) -> (r: RowSet) with Alloc
        requires (row_id.index() as usize) < hir.rows.len()
        ensures r.pinned_empty == hir.row(row_id).explicit_empty
    {
        let hr = hir.row(row_id);
        let mut r = RowSet::empty(hr.explicit_empty);
        for i in 0usize..hr.atoms.len()
            invariant r.pinned_empty == hr.explicit_empty
        {
            let _ = r.insert(hr.atoms[i].clone());
        }
        r.canonicalize_partiality_tail();
        r
    }

    /// Returns whether `self` currently contains an atom equal to `target`.
    pub fn contains_atom(&self, target: &EffectAtom) -> (found: bool)
        ensures found == row_contains_spec(self.view(), *target)
    {
        for i in 0usize..self.atoms.len()
            invariant forall j in 0usize..i { self.atoms[j] != *target }
        {
            if self.atoms[i].eq(target) {
                return true;
            }
        }
        false
    }

    /// Inserts `atom` if not already present, returning `true` when the set grew.
    pub fn insert(&mut self, atom: EffectAtom) -> (changed: bool) with Alloc
        ensures row_contains_spec(self.view(), atom)
            && row_subset_spec(old(self).view(), self.view())
            && self.pinned_empty == old(self).pinned_empty
    {
        if self.contains_atom(&atom) {
            return false;
        }
        self.atoms.push(atom);
        self.canonicalize_partiality_tail();
        true
    }

    /// Joins every atom of `other` into `self`, returning `true` when at least one new atom was added.
    pub fn union_with(&mut self, other: &RowSet) -> (changed: bool) with Alloc
        ensures row_subset_spec(old(self).view(), self.view())
            && row_subset_spec(other.view(), self.view())
            && self.pinned_empty == old(self).pinned_empty
    {
        let mut changed = false;
        for i in 0usize..other.atoms.len()
            invariant row_subset_spec(old(self).view(), self.view())
            invariant self.pinned_empty == old(self).pinned_empty
            invariant forall j in 0usize..i { row_contains_spec(self.view(), other.atoms[j]) }
        {
            if self.insert(other.atoms[i].clone()) {
                changed = true;
            }
        }
        changed
    }

    /// Removes every `EffectAtom::Named` matching `effect_id` (used when `handle` discharges an effect).
    pub fn remove_effect(&mut self, effect_id: HirItemId) with Alloc
        ensures row_subset_spec(self.view(), old(self).view())
            && self.pinned_empty == old(self).pinned_empty
    {
        let mut out: Vec<EffectAtom> = Vec::with_capacity(self.atoms.len());
        for i in 0usize..self.atoms.len()
            invariant row_subset_spec(out.view(), self.view())
        {
            let keep = match &self.atoms[i] {
                EffectAtom::Named { effect_id: eid, args: _ } => !eid.eq(&effect_id),
                _ => true,
            };
            if keep {
                out.push(self.atoms[i].clone());
            }
        }
        self.atoms = out;
    }

    /// Whether `self` contains `EffectAtom::Div`.
    pub fn has_div(&self) -> (b: bool)
        ensures b == atoms_has_div(self.view())
    {
        for i in 0usize..self.atoms.len()
            invariant forall j in 0usize..i { self.atoms[j] != EffectAtom::Div }
        {
            if self.atoms[i].eq(&EffectAtom::Div) {
                return true;
            }
        }
        false
    }

    /// Whether `self` contains `EffectAtom::Trap`.
    pub fn has_trap(&self) -> (b: bool)
        ensures b == atoms_has_trap(self.view())
    {
        for i in 0usize..self.atoms.len()
            invariant forall j in 0usize..i { self.atoms[j] != EffectAtom::Trap }
        {
            if self.atoms[i].eq(&EffectAtom::Trap) {
                return true;
            }
        }
        false
    }

    /// Whether `self` contains no `div` and no `trap` (valid instantiation of `effect E`, `Self::E`, `T::Drop`).
    pub fn is_row_var_safe(&self) -> (safe: bool)
        ensures safe == atoms_row_var_safe(self.view())
    {
        !self.has_div() && !self.has_trap()
    }

    /// Checks whether every atom of `self` is present in `sup`.
    pub fn is_subset_of(&self, sup: &RowSet) -> (sub: bool)
        ensures sub <==> row_subset_spec(self.view(), sup.view())
    {
        for i in 0usize..self.atoms.len()
            invariant forall j in 0usize..i { row_contains_spec(sup.view(), self.atoms[j]) }
        {
            if !sup.contains_atom(&self.atoms[i]) {
                return false;
            }
        }
        true
    }

    /// Returns the atoms present in `self` that are missing from `sup` (for boundary diagnostics).
    pub fn difference(&self, sup: &RowSet) -> (diff: Vec<EffectAtom>) with Alloc
        ensures diff.len() == 0usize <==> row_subset_spec(self.view(), sup.view())
    {
        let mut diff: Vec<EffectAtom> = Vec::new();
        for i in 0usize..self.atoms.len()
            invariant diff.len() == 0usize <==> forall j in 0usize..i { row_contains_spec(sup.view(), self.atoms[j]) }
        {
            if !sup.contains_atom(&self.atoms[i]) {
                diff.push(self.atoms[i].clone());
            }
        }
        diff
    }

    /// Canonicalizes ordering so `Div` then `Trap` appear at the end.
    pub fn canonicalize_partiality_tail(&mut self) with Alloc
        ensures row_subset_spec(old(self).view(), self.view())
            && row_subset_spec(self.view(), old(self).view())
            && self.pinned_empty == old(self).pinned_empty
    {
        let mut out: Vec<EffectAtom> = Vec::with_capacity(self.atoms.len());
        let mut saw_div = false;
        let mut saw_trap = false;
        for i in 0usize..self.atoms.len()
            invariant row_subset_spec(out.view(), self.view())
        {
            match &self.atoms[i] {
                EffectAtom::Div => {
                    saw_div = true;
                }
                EffectAtom::Trap => {
                    saw_trap = true;
                }
                atom => {
                    let mut dup = false;
                    for j in 0usize..out.len() {
                        if out[j].eq(atom) {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        out.push(atom.clone());
                    }
                }
            }
        }
        if saw_div {
            out.push(EffectAtom::Div);
        }
        if saw_trap {
            out.push(EffectAtom::Trap);
        }
        self.atoms = out;
    }
}

/// Inserts `atom` into `row` only when `atom` is neither `Div` nor `Trap`, preserving `atoms_row_var_safe`.
fn insert_row_var_safe_atom(row: &mut RowSet, atom: EffectAtom) with Alloc
    requires atoms_row_var_safe(row.view())
    ensures atoms_row_var_safe(row.view())
{
    if !atom.is_partiality() {
        let _ = row.insert(atom);
    }
}

/// Unions all non-partiality atoms of `other` into `dst`, preserving `atoms_row_var_safe`.
fn union_row_var_safe(dst: &mut RowSet, other: &RowSet) with Alloc
    requires atoms_row_var_safe(dst.view())
    ensures atoms_row_var_safe(dst.view())
{
    for i in 0usize..other.atoms.len()
        invariant atoms_row_var_safe(dst.view())
    {
        insert_row_var_safe_atom(dst, other.atoms[i].clone());
    }
}

// ---- Effect Declarations & Structural `T::Drop` -----------------------------------------------------

/// Summary of checking one `effect` declaration.
pub struct EffectDeclSummary {
    pub effect_id: HirItemId,
    /// True iff every operation is tail-resumptive (`fn`, no `ctl fn`, eligible for `#[derive(Recorder)]`).
    pub is_tail_resumptive: bool,
    pub op_count: usize,
    pub error_count: usize,
}

impl Copy for EffectDeclSummary {
    open(pub) fn copy(&self) -> (r: EffectDeclSummary) ensures r == *self {
        EffectDeclSummary {
            effect_id: self.effect_id,
            is_tail_resumptive: self.is_tail_resumptive,
            op_count: self.op_count,
            error_count: self.error_count,
        }
    }
}
impl Clone for EffectDeclSummary { open(pub) fn clone(&self) -> (c: EffectDeclSummary) ensures c == *self { self.copy() } }

/// Returns true when item `id` is a `ghost` associated item legal inside an `effect` body or inherent `impl E`.
fn is_ghost_effect_member(hir: &HirArena, id: HirItemId) -> bool {
    match hir.get_item(id) {
        Option::None => false,
        Option::Some(it) => match &it.kind {
            HirItemKind::Fn { mode, .. } => *mode == HirMode::Ghost,
            HirItemKind::Const { mode, .. } => *mode == HirMode::Ghost,
            HirItemKind::TypeAlias { mode, .. } => *mode == HirMode::Ghost,
            _ => false,
        },
    }
}

/// Returns whether an `effect` item is entirely tail-resumptive (no `ctl fn` operations).
fn effect_is_tail_resumptive(hir: &HirArena, effect_id: HirItemId) -> bool {
    match hir.get_item(effect_id) {
        Option::Some(it) => match &it.kind {
            HirItemKind::Effect { ops, .. } => {
                for i in 0usize..ops.len() {
                    if ops[i].class == EffectClass::Control {
                        return false;
                    }
                }
                true
            }
            _ => true,
        },
        Option::None => true,
    }
}

/// Returns true iff `atom` refers to a `ctl` effect (at least one `ctl fn` operation).
fn atom_is_ctl_effect(hir: &HirArena, atom: &EffectAtom) -> bool {
    match atom {
        EffectAtom::Named { effect_id, args: _ } => !effect_is_tail_resumptive(hir, *effect_id),
        _ => false,
    }
}

/// Returns true when `name`'s last segment equals `seg`.
fn name_last_segment_eq(name: &Name, seg: &str) -> bool {
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => s.as_str() == seg,
        NameComponent::Num(_) => false,
    }
}

/// Checks whether item `item_id` carries a `#[no_trap]` library attribute or explicit `with ()` pin.
pub fn item_has_no_trap_pin(hir: &HirArena, item_id: HirItemId) -> (pinned: bool)
    requires (item_id.index() as usize) < hir.items.len()
    ensures true
{
    let it = hir.item(item_id);
    for i in 0usize..it.attrs.len() {
        let aid = it.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            let attr = hir.attr(aid);
            match &attr.kind {
                HirAttrKind::Library { attr_item, args: _ } => {
                    if (attr_item.index() as usize) < hir.items.len()
                        && name_last_segment_eq(&hir.item(*attr_item).name, "no_trap")
                    {
                        return true;
                    }
                }
                HirAttrKind::Builtin { kind: _, key, adds: _ } => match key {
                    Option::Some(k) => {
                        if k.as_str() == "no_trap" {
                            return true;
                        }
                    }
                    Option::None => {}
                },
            }
        }
    }
    match &it.kind {
        HirItemKind::Fn { row, .. } | HirItemKind::Law { row, .. } => {
            if (row.index() as usize) < hir.rows.len() {
                hir.row(*row).explicit_empty
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Validates an `effect E<..> { .. }` item:
/// 1. Refuses generic parameters on any operation (`error[generic-effect-op]`).
/// 2. Refuses `fn op(..) -> !` without `ctl` (fix-it: `ctl fn`).
/// 3. Refuses `by` proof steps on stateless operation `requires`/`ensures`/`exits` clauses.
/// 4. Validates that any inherent `impl<..> E<..>` holds only `ghost` associated helpers.
pub fn check_effect_decl(
    hir: &HirArena,
    effect_id: HirItemId,
) -> (summary: EffectDeclSummary) with Diag + Alloc
    requires (effect_id.index() as usize) < hir.items.len()
    ensures summary.effect_id == effect_id
{
    let it = hir.item(effect_id);
    let mut is_tail_resumptive = true;
    let mut op_count = 0usize;
    let mut error_count = 0usize;

    match &it.kind {
        HirItemKind::Effect { ops, ghost_helpers } => {
            op_count = ops.len();
            for i in 0usize..ops.len() {
                let op = &ops[i];
                if op.class == EffectClass::Control {
                    is_tail_resumptive = false;
                }
                if op.written_generic_count > 0usize {
                    Diag::report(make_front_diag(
                        FrontDiagCode::GenericEffectOp,
                        DiagSeverity::Error,
                        "effect operations cannot declare generic parameters (capabilities hold one monomorphic field per operation)",
                        op.span.copy(),
                        Option::Some("move the type parameter to the `effect` item or wrap with a generic helper function"),
                    ));
                    error_count += 1usize;
                }
                let returns_never = match hir.get_ty(op.ret_ty) {
                    Option::Some(HirType::Never) => true,
                    _ => false,
                };
                if op.class == EffectClass::TailResumptive && returns_never {
                    Diag::report(make_front_diag(
                        FrontDiagCode::TailResumptiveExit,
                        DiagSeverity::Error,
                        "a non-resuming effect operation returning `!` must be declared `ctl fn`",
                        op.span.copy(),
                        Option::Some("replace `fn` with `ctl fn`"),
                    ));
                    error_count += 1usize;
                }
                let mut prev_rank = 0u8;
                let mut has_prev = false;
                for ci in 0usize..op.clauses.len() {
                    let cid = op.clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        let rank = cl.kind.copy().sig_order_rank();
                        if has_prev && prev_rank > rank {
                            Diag::report(make_front_diag(
                                FrontDiagCode::ClauseOrder,
                                DiagSeverity::Error,
                                "effect operation contract clauses are out of canonical order (`requires`, `ensures`, `exits`)",
                                cl.span.copy(),
                                Option::Some("reorder clauses to `requires`, `ensures`, `exits`"),
                            ));
                            error_count += 1usize;
                        }
                        prev_rank = rank;
                        has_prev = true;
                        if cl.by_step.is_some() {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "stateless effect operation contracts cannot carry `by` proof steps",
                                cl.span.copy(),
                                Option::Some("remove `by ..` from the effect operation clause"),
                            ));
                            error_count += 1usize;
                        }
                    }
                }
            }
            for hi in 0usize..ghost_helpers.len() {
                let hid = ghost_helpers[hi];
                if !is_ghost_effect_member(hir, hid) {
                    let hspan = match hir.get_item(hid) {
                        Option::Some(hit) => hit.span.copy(),
                        Option::None => it.span.copy(),
                    };
                    Diag::report(make_front_diag(
                        FrontDiagCode::GhostInExec,
                        DiagSeverity::Error,
                        "helper items inside an `effect` declaration must be `ghost`",
                        hspan,
                        Option::Some("mark the helper item `ghost`"),
                    ));
                    error_count += 1usize;
                }
            }
        }
        _ => {}
    }

    // Validate inherent `impl<..> E<..>` blocks: ghost associated helpers only, visibility bounded by `vis(E)`.
    let effect_vis = it.vis;
    for i in 0usize..hir.items.len() {
        let cand = &hir.items[i];
        match &cand.kind {
            HirItemKind::Impl { trait_item: Option::None, self_ty, is_effect_impl, members, .. } => {
                let targets_this = match hir.get_ty(*self_ty) {
                    Option::Some(HirType::Adt { item, args: _ }) => item.eq(&effect_id),
                    _ => false,
                };
                if *is_effect_impl && targets_this {
                    for mi in 0usize..members.len() {
                        let mid = members[mi];
                        if (mid.index() as usize) < hir.items.len() {
                            let m = hir.item(mid);
                            if !is_ghost_effect_member(hir, mid) {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::GhostInExec,
                                    DiagSeverity::Error,
                                    "inherent `impl` on an `effect` may only define `ghost` associated helpers (`ghost fn`, `ghost type`, `ghost const`)",
                                    m.span.copy(),
                                    Option::Some("mark this inherent effect member `ghost`"),
                                ));
                                error_count += 1usize;
                            }
                            if m.vis.copy().rank() > effect_vis.copy().rank() {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::PrivateInPublic,
                                    DiagSeverity::Error,
                                    "visibility of an inherent `effect` helper cannot exceed the visibility of its `effect`",
                                    m.span.copy(),
                                    Option::Some("reduce the helper's visibility to match or fall within the `effect`"),
                                ));
                                error_count += 1usize;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    EffectDeclSummary {
        effect_id,
        is_tail_resumptive,
        op_count,
        error_count,
    }
}

/// Checks that an instantiation `row` supplied for a row variable (`effect E`, `Self::E`, or
/// `T::Drop`) contains neither `div` nor `trap` (emits `RowVarPartial`).
pub fn check_row_var_instantiation(
    row: &RowSet,
    span: SourceSpan,
) -> (ok: bool) with Diag + Alloc
    ensures ok == atoms_row_var_safe(row.view())
{
    if row.is_row_var_safe() {
        true
    } else {
        Diag::report(make_front_diag(
            FrontDiagCode::RowVarPartial,
            DiagSeverity::Error,
            "row variable (`effect E`, `Self::E`, or `T::Drop`) may not contain `div` or `trap`",
            span,
            Option::Some("declare `div` or `trap` directly on the enclosing function signature"),
        ));
        false
    }
}

/// Helper: checks whether `visited` already contains `ty`.
fn ty_vec_contains(visited: &Vec<HirTyId>, ty: HirTyId) -> bool {
    for i in 0usize..visited.len() {
        if visited[i].eq(&ty) {
            return true;
        }
    }
    false
}

/// Returns true iff `item_id` carries `#[lang("copy")]`.
fn item_has_lang_copy(hir: &HirArena, item_id: HirItemId) -> bool {
    if (item_id.index() as usize) >= hir.items.len() {
        return false;
    }
    let it = hir.item(item_id);
    for i in 0usize..it.attrs.len() {
        let aid = it.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            if let HirAttrKind::Builtin { kind: BuiltinAttrKind::Lang, key: Option::Some(k), .. } =
                &hir.attr(aid).kind
            {
                if k.as_str() == "copy" {
                    return true;
                }
            }
        }
    }
    false
}

/// Returns true iff generic type parameter `gid` carries a `#[lang("copy")]` bound (`T::Drop == ()`).
fn generic_param_is_copy(hir: &HirArena, gid: HirGenericId) -> bool {
    if (gid.index() as usize) >= hir.generics.len() {
        return false;
    }
    match &hir.generics[gid.index() as usize].kind {
        HirGenericKind::Type { trait_bounds, .. } => {
            for i in 0usize..trait_bounds.len() {
                if item_has_lang_copy(hir, trait_bounds[i]) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Instantiates a callee's `EffectAtom::DropOf(drop_ty)` at `call_expr` when `drop_ty` is one of
/// the callee's generic type parameters and `call_expr` carries a concrete or caller-bounded `ty_arg`.
fn instantiate_callee_drop_atom(
    hir: &HirArena,
    callee_idx: usize,
    call_expr: HirExprId,
    drop_ty: HirTyId,
) -> Option<RowSet> with Alloc + Steps + div {
    let callee_gid = match hir.get_ty(drop_ty) {
        Option::Some(HirType::GenericParam(g)) => *g,
        _ => return Option::None,
    };
    if callee_idx >= hir.items.len() || (call_expr.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    let gs = &hir.items[callee_idx].generics;
    let mut tp_ord: usize = 0usize;
    let mut found = false;
    for i in 0usize..gs.len() {
        let gid = gs[i];
        if (gid.index() as usize) < hir.generics.len() {
            if let HirGenericKind::Type { .. } = &hir.generics[gid.index() as usize].kind {
                if gid.eq(&callee_gid) {
                    found = true;
                    break;
                }
                tp_ord += 1usize;
            }
        }
    }
    if !found {
        return Option::None;
    }
    match &hir.expr(call_expr).kind {
        HirExprKind::Call { ty_args, .. } => {
            if tp_ord < ty_args.len() {
                let actual_ty = ty_args[tp_ord];
                if (actual_ty.index() as usize) < hir.types.len() {
                    match hir.ty(actual_ty) {
                        HirType::Error => Option::None,
                        _ => Option::Some(compute_drop_effect(hir, actual_ty)),
                    }
                } else {
                    Option::None
                }
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

/// Bounded recursive computation of `T::Drop`, strictly excluding `div` and `trap`.
fn compute_drop_effect_rec(
    hir: &HirArena,
    ty: HirTyId,
    visited: &mut Vec<HirTyId>,
    bound: &mut Vec<HirGenericId>,
    out: &mut RowSet,
) with Alloc + Steps + div
    requires atoms_row_var_safe(out.view())
    ensures atoms_row_var_safe(out.view())
{
    Steps::tick(1u64);
    if (ty.index() as usize) >= hir.types.len() || ty_vec_contains(visited, ty) {
        return;
    }
    visited.push(ty);
    match hir.ty(ty) {
        HirType::Int(_)
        | HirType::Bool
        | HirType::Char
        | HirType::Str
        | HirType::Unit
        | HirType::Never
        | HirType::Ref { .. }
        | HirType::MutRef(_)
        | HirType::RawPtr { .. }
        | HirType::GhostFn { .. }
        | HirType::Proof(_)
        | HirType::Prop
        | HirType::Error => {}
        HirType::GenericParam(gid) => {
            // A type parameter of an enclosing instantiated ADT is covered by that ADT's type
            // arguments, whose drop rows were merged before its fields were walked.
            let mut covered = false;
            for bi in 0usize..bound.len() {
                if bound[bi].eq(gid) {
                    covered = true;
                    break;
                }
            }
            if !covered && !generic_param_is_copy(hir, *gid) {
                insert_row_var_safe_atom(out, EffectAtom::DropOf(ty));
            }
        }
        HirType::AssocType { .. } => {
            insert_row_var_safe_atom(out, EffectAtom::DropOf(ty));
        }
        HirType::Slice(elem) | HirType::Array { elem, len: _ } => {
            compute_drop_effect_rec(hir, *elem, visited, bound, out);
        }
        HirType::Tuple(elems) => {
            for i in 0usize..elems.len()
                invariant atoms_row_var_safe(out.view())
            {
                compute_drop_effect_rec(hir, elems[i], visited, bound, out);
            }
        }
        HirType::Closure { body: _, captures_mut: _, captures_nonstatic_cap: _, params: _, ret: _, row: _ } => {}
        HirType::Adt { item, args } => {
            // Check for an explicit `impl Drop for item` and merge its associated `effect E`.
            for ii in 0usize..hir.items.len()
                invariant atoms_row_var_safe(out.view())
            {
                match &hir.items[ii].kind {
                    HirItemKind::Impl { is_drop_impl: true, self_ty, assoc_effect_bindings, .. } => {
                        let same_adt = match hir.get_ty(*self_ty) {
                            Option::Some(HirType::Adt { item: impl_adt, args: _ }) => impl_adt.eq(item),
                            _ => false,
                        };
                        if same_adt {
                            for bi in 0usize..assoc_effect_bindings.len()
                                invariant atoms_row_var_safe(out.view())
                            {
                                let (_, row_id) = &assoc_effect_bindings[bi];
                                if (row_id.index() as usize) < hir.rows.len() {
                                    let impl_row = RowSet::from_hir(hir, *row_id);
                                    union_row_var_safe(out, &impl_row);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            // Also propagate structural drops across type arguments and exec fields/variants.
            // Type parameters listed beside other arguments only hold those arguments' places
            // (`lower_hir`): they are not walked, and `walked` counts the arguments that are.
            let (mut params, mut known) = (0usize, 0usize);
            for ai in 0usize..args.len() {
                match hir.get_ty(args[ai]) {
                    Option::Some(HirType::GenericParam(_)) => { params += 1usize; }
                    Option::Some(HirType::Error) => {}
                    _ => { known += 1usize; }
                }
            }
            let placed = params > 0usize && known > 0usize;
            let mut walked = 0usize;
            for ai in 0usize..args.len()
                invariant atoms_row_var_safe(out.view())
            {
                let is_param = match hir.get_ty(args[ai]) { Option::Some(HirType::GenericParam(_)) => true, _ => false };
                if placed && is_param { continue; }
                if walked < args.len() { walked += 1usize; }
                compute_drop_effect_rec(hir, args[ai], visited, bound, out);
            }
            // Bind the item's type parameters that `args` instantiates for the walk over its
            // fields: an occurrence of one of them there stands for an argument handled above.
            let bound_base = bound.len();
            if (item.index() as usize) < hir.items.len() {
                let gs = &hir.item(*item).generics;
                let mut tp_ord: usize = 0usize;
                for gi in 0usize..gs.len() {
                    let g = gs[gi];
                    if (g.index() as usize) < hir.generics.len() {
                        if let HirGenericKind::Type { .. } = &hir.generics[g.index() as usize].kind {
                            if tp_ord < walked {
                                bound.push(g);
                            }
                            tp_ord += 1usize;
                        }
                    }
                }
            }
            if (item.index() as usize) < hir.items.len() {
                match &hir.item(*item).kind {
                    HirItemKind::Struct { fields, is_ghost, .. } => {
                        if !(*is_ghost) {
                            for fi in 0usize..fields.len()
                                invariant atoms_row_var_safe(out.view())
                            {
                                let fid = fields[fi];
                                if (fid.index() as usize) < hir.fields.len() {
                                    let f = hir.field(fid);
                                    if f.mode == HirMode::Exec {
                                        compute_drop_effect_rec(hir, f.ty, visited, bound, out);
                                    }
                                }
                            }
                        }
                    }
                    HirItemKind::Enum { variants, is_ghost, .. } => {
                        if !(*is_ghost) {
                            for vi in 0usize..variants.len()
                                invariant atoms_row_var_safe(out.view())
                            {
                                let vid = variants[vi];
                                if (vid.index() as usize) < hir.variants.len() {
                                    let v = hir.variant(vid);
                                    for fi in 0usize..v.fields.len()
                                        invariant atoms_row_var_safe(out.view())
                                    {
                                        let fid = v.fields[fi];
                                        if (fid.index() as usize) < hir.fields.len() {
                                            let f = hir.field(fid);
                                            if f.mode == HirMode::Exec {
                                                compute_drop_effect_rec(hir, f.ty, visited, bound, out);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    HirItemKind::TypeAlias { mode, rhs: Option::Some(rhs_ty), .. } => {
                        if *mode == HirMode::Exec {
                            compute_drop_effect_rec(hir, *rhs_ty, visited, bound, out);
                        }
                    }
                    _ => {}
                }
            }
            bound.truncate(bound_base);
        }
    }
}

/// Computes the lang-provided structural drop effect `T::Drop` for type `ty`:
/// - Empty `()` for `Copy` and trivial-drop primitive/ghost types;
/// - Structural union of field/variant drop rows for aggregates;
/// - `<T as Drop>::E` joined with remaining field drop rows when `T: Drop` (e.g. `Vec<T>::Drop`
///   is `Alloc + T::Drop`);
/// - `EffectAtom::DropOf(ty)` for an opaque generic type parameter `T` (never `div` or `trap`).
pub fn compute_drop_effect(
    hir: &HirArena,
    ty: HirTyId,
) -> (drop_row: RowSet) with Alloc + Steps + div
    requires (ty.index() as usize) < hir.types.len()
    ensures atoms_row_var_safe(drop_row.view())
{
    let mut visited: Vec<HirTyId> = Vec::new();
    let mut out = RowSet::empty(true);
    let mut bound: Vec<HirGenericId> = Vec::new();
    compute_drop_effect_rec(hir, ty, &mut visited, &mut bound, &mut out);
    out
}

// ---- Innermost `fn` / Closure `?` Resolution --------------------------------------------------------

/// Exec result descriptor of the innermost enclosing `fn` or closure used to resolve `?`.
pub struct InnermostFnRet {
    /// Owner item or closure body.
    pub owner_body: HirBodyId,
    /// Exec return type (`-> T` or concrete result type fixed by expected `Fn*` bound or body).
    pub exec_ret_ty: Option<HirTyId>,
    /// True when the signature also carries `ghost` tuple results (`-> (r: T, ghost g: G)`).
    pub has_ghost_results: bool,
    /// True when `exec_ret_ty` implements `lang::try::Try`.
    pub implements_try: bool,
    /// Residual type of the `?` operand (`E` for `Result<T, E>`, `NoneError` for `Option<T>`).
    pub operand_residual_ty: HirTyId,
    /// Residual type of `exec_ret_ty` when `implements_try == true`.
    pub ret_residual_ty: Option<HirTyId>,
}

/// Ghost decision specification of `?` lowering:
/// - Unconstrained closure return type (`exec_ret_ty.is_none()`) -> `TryLowerKind::Error`;
/// - `Try`-implementing exec return type with `ghost` results -> `TryLowerKind::Error` (`error[try-ghost-result]`);
/// - `Try`-implementing exec return type without `ghost` results -> `TryLowerKind::EarlyReturn`;
/// - Non-`Try` exec return type -> `TryLowerKind::PerformFail` (adds `Fail<R>` to innermost row).
pub open(pub) ghost fn try_lower_spec(ctx: &InnermostFnRet) -> TryLowerKind {
    match ctx.exec_ret_ty {
        Option::None => TryLowerKind::Error,
        Option::Some(_) => {
            if ctx.implements_try {
                if ctx.has_ghost_results {
                    TryLowerKind::Error
                } else {
                    match ctx.ret_residual_ty {
                        Option::Some(r) => {
                            if r == ctx.operand_residual_ty {
                                TryLowerKind::EarlyReturn { residual_ty: r }
                            } else {
                                TryLowerKind::Error
                            }
                        }
                        Option::None => TryLowerKind::Error,
                    }
                }
            } else {
                TryLowerKind::PerformFail { residual_ty: ctx.operand_residual_ty }
            }
        }
    }
}

/// Resolves a postfix `e?` site strictly from `ctx` (the innermost enclosing `fn` or closure),
/// emitting `error[try-ghost-result]`, missing `-> T` on an unconstrained closure, or residual
/// mismatch diagnostics.
pub fn resolve_try_op(
    ctx: &InnermostFnRet,
    span: SourceSpan,
) -> (lower: TryLowerKind) with Diag + Alloc
    ensures lower == try_lower_spec(ctx)
{
    match ctx.exec_ret_ty {
        Option::None => {
            Diag::report(make_front_diag(
                FrontDiagCode::TryOpenClosure,
                DiagSeverity::Error,
                "cannot resolve `?`: closure return type is not yet known before row inference",
                span,
                Option::Some("annotate the closure with an explicit `-> RetType`"),
            ));
            TryLowerKind::Error
        }
        Option::Some(_) => {
            if ctx.implements_try {
                if ctx.has_ghost_results {
                    Diag::report(make_front_diag(
                        FrontDiagCode::TryGhostResult,
                        DiagSeverity::Error,
                        "cannot use `?` early return in a function with `ghost` tuple results",
                        span,
                        Option::Some("write `let Ok(v) = x else { return (Err(e), ghost ..) };`"),
                    ));
                    TryLowerKind::Error
                } else {
                    match ctx.ret_residual_ty {
                        Option::Some(r) => {
                            if r == ctx.operand_residual_ty {
                                TryLowerKind::EarlyReturn { residual_ty: r }
                            } else {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::TryResidualMismatch,
                                    DiagSeverity::Error,
                                    "`?` residual type does not match enclosing return type (v2 performs no implicit `From` conversion)",
                                    span,
                                    Option::Some("convert explicitly with `.map_err(..)?`"),
                                ));
                                TryLowerKind::Error
                            }
                        }
                        Option::None => TryLowerKind::Error,
                    }
                }
            } else {
                TryLowerKind::PerformFail { residual_ty: ctx.operand_residual_ty }
            }
        }
    }
}

// ---- Handler Checking & Abort-Edge `exits` Verification ---------------------------------------------

/// Site where a `trap`-annotated callee is invoked inside a non-`trap` function (checked NoTrap
/// obligation rather than inferring `trap`).
pub struct CheckedTrapCall {
    pub caller: HirItemId,
    pub callee: HirItemId,
    pub call_expr: HirExprId,
    pub label: ObLabel,
    pub span: SourceSpan,
}

impl Drop for CheckedTrapCall {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CheckedTrapCall { caller: _, callee: _, call_expr: _, label, span: _ } = self;
        let _ = label;
    }
}

/// Site where an implicit drop introduces `T::Drop` or a drop precondition.
pub struct ImplicitDropSite {
    pub owner: HirItemId,
    pub local: HirLocalId,
    pub dropped_ty: HirTyId,
    pub drop_row: RowSet,
    pub span: SourceSpan,
}

impl Drop for ImplicitDropSite {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ImplicitDropSite { owner: _, local: _, dropped_ty: _, drop_row, span: _ } = self;
        let _ = drop_row;
    }
}

/// Result of checking a `handle e [invariant ..] with { arms }` expression.
pub struct HandlerCheckResult {
    /// Residual effect row of the `handle` expression: `(e.row \ handled) ∪ arms.row`.
    pub result_row: RowSet,
    /// True when every arm, `resume`, `invariant`, and `exits` check passed.
    pub ok: bool,
    /// True when the handler is stateless and tail-resumptive (compiles to plain function table).
    pub is_stateless_tail_resumptive: bool,
    /// Number of `ctl` abort exit edges verified (running reverse-order `defer`/drops/`&mut` copy-out/`exits`).
    pub ctl_abort_edges: usize,
}

impl Drop for HandlerCheckResult {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HandlerCheckResult {
            result_row,
            ok: _,
            is_stateless_tail_resumptive: _,
            ctl_abort_edges: _,
        } = self;
        let _ = result_row;
    }
}

/// Internal accumulator while verifying one `handle` arm body.
struct ArmWalkState {
    is_tail_resumptive: bool,
    op_returns_unit: bool,
    op_never_resumes: bool,
    loop_depth: usize,
    errors: usize,
    ctl_abort_edges: usize,
    arm_row: RowSet,
}

impl Drop for ArmWalkState {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ArmWalkState {
            is_tail_resumptive: _,
            op_returns_unit: _,
            op_never_resumes: _,
            loop_depth: _,
            errors: _,
            ctl_abort_edges: _,
            arm_row,
        } = self;
        let _ = arm_row;
    }
}

/// Walks an arm expression and returns `true` when every normal path ends in `resume` or `!`-divergence.
fn check_handle_arm_expr(
    hir: &HirArena,
    expr_id: HirExprId,
    in_tail: bool,
    st: &mut ArmWalkState,
) -> bool with Diag + Alloc + Steps + div {
    Steps::tick(1u64);
    if (expr_id.index() as usize) >= hir.exprs.len() {
        return true;
    }
    let expr = hir.expr(expr_id);
    let expr_is_never = match hir.get_ty(expr.ty) {
        Option::Some(HirType::Never) => true,
        _ => false,
    };

    match &expr.kind {
        HirExprKind::Resume { value } => {
            if st.op_never_resumes {
                Diag::report(make_front_diag(
                    FrontDiagCode::NonTailResume,
                    DiagSeverity::Error,
                    "cannot `resume` in a handler arm for a `ctl fn .. -> !` operation that never resumes",
                    expr.span.copy(),
                    Option::Some("exit the handler directly with the handler's result value instead"),
                ));
                st.errors += 1usize;
            }
            if !in_tail {
                Diag::report(make_front_diag(
                    FrontDiagCode::NonTailResume,
                    DiagSeverity::Error,
                    "`resume` may only appear in tail position of a `handle` arm",
                    expr.span.copy(),
                    Option::Some("move `resume` to the final tail expression of the arm"),
                ));
                st.errors += 1usize;
            }
            match value {
                Option::None => {
                    if !st.op_returns_unit {
                        Diag::report(make_front_diag(
                            FrontDiagCode::NonTailResume,
                            DiagSeverity::Error,
                            "bare `resume` is only valid when the handled operation returns `()`",
                            expr.span.copy(),
                            Option::Some("pass the resumed return value as `resume value`"),
                        ));
                        st.errors += 1usize;
                    }
                }
                Option::Some(v) => {
                    if st.op_returns_unit {
                        Diag::report(make_front_diag(
                            FrontDiagCode::NonTailResume,
                            DiagSeverity::Error,
                            "operations returning `()` use bare `resume` without an argument",
                            expr.span.copy(),
                            Option::Some("write bare `resume`"),
                        ));
                        st.errors += 1usize;
                    }
                    let _ = check_handle_arm_expr(hir, *v, false, st);
                }
            }
            true
        }
        HirExprKind::Return { value } => {
            match value {
                Option::Some(v) => {
                    let _ = check_handle_arm_expr(hir, *v, false, st);
                }
                Option::None => {}
            }
            if st.is_tail_resumptive {
                Diag::report(make_front_diag(
                    FrontDiagCode::TailResumptiveExit,
                    DiagSeverity::Error,
                    "tail-resumptive handler arm cannot `return` out of the enclosing function",
                    expr.span.copy(),
                    Option::Some("declare the operation `ctl fn` if handlers need to exit"),
                ));
                st.errors += 1usize;
            } else {
                st.ctl_abort_edges += 1usize;
            }
            true
        }
        HirExprKind::Break { target: _, value } => {
            match value {
                Option::Some(v) => {
                    let _ = check_handle_arm_expr(hir, *v, false, st);
                }
                Option::None => {}
            }
            if st.loop_depth == 0usize {
                if st.is_tail_resumptive {
                    Diag::report(make_front_diag(
                        FrontDiagCode::TailResumptiveExit,
                        DiagSeverity::Error,
                        "tail-resumptive handler arm cannot `break` out of an enclosing loop outside the `handle`",
                        expr.span.copy(),
                        Option::Some("declare the operation `ctl fn` if handlers need to jump out"),
                    ));
                    st.errors += 1usize;
                } else {
                    st.ctl_abort_edges += 1usize;
                }
            }
            true
        }
        HirExprKind::Continue { target: _ } => {
            if st.loop_depth == 0usize {
                if st.is_tail_resumptive {
                    Diag::report(make_front_diag(
                        FrontDiagCode::TailResumptiveExit,
                        DiagSeverity::Error,
                        "tail-resumptive handler arm cannot `continue` an enclosing loop outside the `handle`",
                        expr.span.copy(),
                        Option::Some("declare the operation `ctl fn` if handlers need to jump out"),
                    ));
                    st.errors += 1usize;
                } else {
                    st.ctl_abort_edges += 1usize;
                }
            }
            true
        }
        HirExprKind::Trap(_) => {
            let _ = st.arm_row.insert(EffectAtom::Trap);
            true
        }
        HirExprKind::Unreachable | HirExprKind::Todo => true,
        HirExprKind::Perform { effect_id, ty_args, op_index: _, args } => {
            for ai in 0usize..args.len() {
                let (aexpr, _) = args[ai];
                let _ = check_handle_arm_expr(hir, aexpr, false, st);
            }
            let mut cloned_args: Vec<HirTyId> = Vec::with_capacity(ty_args.len());
            for ti in 0usize..ty_args.len() {
                cloned_args.push(ty_args[ti]);
            }
            let atom = EffectAtom::Named { effect_id: *effect_id, args: cloned_args };
            if st.is_tail_resumptive && atom_is_ctl_effect(hir, &atom) {
                Diag::report(make_front_diag(
                    FrontDiagCode::TailResumptiveExit,
                    DiagSeverity::Error,
                    "tail-resumptive handler arm cannot perform an outer `ctl` effect",
                    expr.span.copy(),
                    Option::Some("handle the `ctl` effect locally or declare the handled operation `ctl fn`"),
                ));
                st.errors += 1usize;
            }
            let _ = st.arm_row.insert(atom);
            expr_is_never
        }
        HirExprKind::Call { callee, ty_args: _, args, has_token_index_arg: _ } => {
            for ai in 0usize..args.len() {
                let (aexpr, _) = args[ai];
                let _ = check_handle_arm_expr(hir, aexpr, false, st);
            }
            if (callee.index() as usize) < hir.items.len() {
                match &hir.item(*callee).kind {
                    HirItemKind::Fn { row, .. } | HirItemKind::Law { row, .. } => {
                        if (row.index() as usize) < hir.rows.len() {
                            let callee_row = RowSet::from_hir(hir, *row);
                            if st.is_tail_resumptive {
                                for ri in 0usize..callee_row.atoms.len() {
                                    if atom_is_ctl_effect(hir, &callee_row.atoms[ri]) {
                                        Diag::report(make_front_diag(
                                            FrontDiagCode::TailResumptiveExit,
                                            DiagSeverity::Error,
                                            "tail-resumptive handler arm cannot invoke a callee with an unhandled outer `ctl` effect",
                                            expr.span.copy(),
                                            Option::Some("handle the `ctl` effect inside the arm or mark this operation `ctl fn`"),
                                        ));
                                        st.errors += 1usize;
                                    }
                                }
                            }
                            let _ = st.arm_row.union_with(&callee_row);
                        }
                    }
                    _ => {}
                }
            }
            expr_is_never
        }
        HirExprKind::Block { stmts, tail } => {
            let mut diverged = false;
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    let s = hir.stmt(sid);
                    match &s.kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            if check_handle_arm_expr(hir, *init, false, st) {
                                diverged = true;
                            }
                            match else_block {
                                Option::Some(eb) => {
                                    let _ = check_handle_arm_expr(hir, *eb, in_tail, st);
                                }
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, has_semi } => {
                            let is_last_tail = in_tail && !(*has_semi) && tail.is_none() && (si + 1usize == stmts.len());
                            if check_handle_arm_expr(hir, *e, is_last_tail, st) {
                                diverged = true;
                            }
                        }
                        HirStmtKind::Defer(d) => {
                            let _ = check_handle_arm_expr(hir, *d, false, st);
                        }
                        HirStmtKind::GhostStmt(_) | HirStmtKind::Assert { .. } | HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => check_handle_arm_expr(hir, *t, in_tail, st) || diverged,
                Option::None => diverged || expr_is_never,
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let _ = check_handle_arm_expr(hir, *cond, false, st);
            let then_ok = check_handle_arm_expr(hir, *then_branch, in_tail, st);
            let else_ok = match else_branch {
                Option::Some(eb) => check_handle_arm_expr(hir, *eb, in_tail, st),
                Option::None => false,
            };
            then_ok && else_ok
        }
        HirExprKind::Match { scrutinee, arms } => {
            let _ = check_handle_arm_expr(hir, *scrutinee, false, st);
            let mut all_ok = arms.len() > 0usize;
            for ai in 0usize..arms.len() {
                match arms[ai].guard {
                    Option::Some(g) => {
                        let _ = check_handle_arm_expr(hir, g, false, st);
                    }
                    Option::None => {}
                }
                if !check_handle_arm_expr(hir, arms[ai].body, in_tail, st) {
                    all_ok = false;
                }
            }
            all_ok || expr_is_never
        }
        HirExprKind::Loop { body, decreases, .. } => {
            if decreases.is_none() {
                let _ = st.arm_row.insert(EffectAtom::Div);
            }
            st.loop_depth += 1usize;
            let _ = check_handle_arm_expr(hir, *body, false, st);
            st.loop_depth -= 1usize;
            expr_is_never
        }
        HirExprKind::While { cond, body, decreases, .. } => {
            if decreases.is_none() {
                let _ = st.arm_row.insert(EffectAtom::Div);
            }
            let _ = check_handle_arm_expr(hir, *cond, false, st);
            st.loop_depth += 1usize;
            let _ = check_handle_arm_expr(hir, *body, false, st);
            st.loop_depth -= 1usize;
            false
        }
        HirExprKind::For { iter_expr, body, .. } => {
            let _ = check_handle_arm_expr(hir, *iter_expr, false, st);
            st.loop_depth += 1usize;
            let _ = check_handle_arm_expr(hir, *body, false, st);
            st.loop_depth -= 1usize;
            false
        }
        HirExprKind::Handle { scrutinee: inner_s, arms: inner_arms, handled_effects: inner_h, .. } => {
            let mut inner_row = RowSet::empty(false);
            collect_expr_direct_effects(hir, *inner_s, &mut inner_row);
            for hi in 0usize..inner_h.len() {
                inner_row.remove_effect(inner_h[hi]);
            }
            let inner_res = check_handle_expr(hir, expr_id, &inner_row);
            if !inner_res.ok {
                st.errors += 1usize;
            }
            if st.is_tail_resumptive {
                for ri in 0usize..inner_res.result_row.atoms.len() {
                    if atom_is_ctl_effect(hir, &inner_res.result_row.atoms[ri]) {
                        Diag::report(make_front_diag(
                            FrontDiagCode::TailResumptiveExit,
                            DiagSeverity::Error,
                            "tail-resumptive handler arm cannot expose an unhandled outer `ctl` effect",
                            expr.span.copy(),
                            Option::Some("handle the `ctl` effect inside the arm or mark this operation `ctl fn`"),
                        ));
                        st.errors += 1usize;
                    }
                }
            }
            let _ = st.arm_row.union_with(&inner_res.result_row);
            let _ = inner_arms;
            expr_is_never
        }
        HirExprKind::Binary { lhs, rhs, .. } | HirExprKind::Assign { lhs, rhs, .. } => {
            let _ = check_handle_arm_expr(hir, *lhs, false, st);
            let _ = check_handle_arm_expr(hir, *rhs, false, st);
            expr_is_never
        }
        HirExprKind::Unary { operand, .. } => {
            let _ = check_handle_arm_expr(hir, *operand, false, st);
            expr_is_never
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if !hir.callee_is_field_of_receiver(*callee_expr, args) {
                let _ = check_handle_arm_expr(hir, *callee_expr, false, st);
            }
            for ai in 0usize..args.len() {
                let (aexpr, _) = args[ai];
                let _ = check_handle_arm_expr(hir, aexpr, false, st);
            }
            expr_is_never
        }
        HirExprKind::TryOp { expr: inner, lower } => {
            let _ = check_handle_arm_expr(hir, *inner, false, st);
            match lower {
                TryLowerKind::EarlyReturn { .. } => {
                    if st.is_tail_resumptive {
                        Diag::report(make_front_diag(
                            FrontDiagCode::TailResumptiveExit,
                            DiagSeverity::Error,
                            "`?` early return cannot escape a tail-resumptive handler arm",
                            expr.span.copy(),
                            Option::Some("handle the residual explicitly or declare the operation `ctl fn`"),
                        ));
                        st.errors += 1usize;
                    } else {
                        st.ctl_abort_edges += 1usize;
                    }
                }
                TryLowerKind::PerformFail { .. } => {
                    if st.is_tail_resumptive {
                        Diag::report(make_front_diag(
                            FrontDiagCode::TailResumptiveExit,
                            DiagSeverity::Error,
                            "`?` lowers to `Fail::fail` (`ctl`), which cannot escape a tail-resumptive handler arm",
                            expr.span.copy(),
                            Option::Some("handle `Fail` inside the arm or declare the operation `ctl fn`"),
                        ));
                        st.errors += 1usize;
                    }
                }
                TryLowerKind::Error => {}
            }
            expr_is_never
        }
        HirExprKind::Cast { expr: inner, .. }
        | HirExprKind::Narrow { expr: inner, .. }
        | HirExprKind::Field { base: inner, .. } => {
            let _ = check_handle_arm_expr(hir, *inner, false, st);
            expr_is_never
        }
        HirExprKind::Index { base, index } => {
            let _ = check_handle_arm_expr(hir, *base, false, st);
            let _ = check_handle_arm_expr(hir, *index, false, st);
            expr_is_never
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            let _ = check_handle_arm_expr(hir, *base, false, st);
            match lo { Option::Some(e) => { let _ = check_handle_arm_expr(hir, *e, false, st); } Option::None => {} }
            match hi { Option::Some(e) => { let _ = check_handle_arm_expr(hir, *e, false, st); } Option::None => {} }
            expr_is_never
        }
        HirExprKind::StructLit { fields, .. } => {
            for fi in 0usize..fields.len() {
                let (_, fe) = fields[fi];
                let _ = check_handle_arm_expr(hir, fe, false, st);
            }
            expr_is_never
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for ei in 0usize..es.len() {
                let _ = check_handle_arm_expr(hir, es[ei], false, st);
            }
            expr_is_never
        }
        _ => expr_is_never,
    }
}

/// Checks a `handle scrutinee [invariant ..] with { arms }` expression:
/// - Per-effect arm exhaustiveness and uniqueness; irrefutable parameter patterns; no guards.
/// - `resume` strictly in tail position (type `!`); bare `resume` iff operation returns `()`.
/// - Tail-resumptive arms: every non-diverging path ends in `resume`, zero unhandled outer `ctl`
///   effects (`trap` allowed), jumps outside `handle` refused (`TailResumptiveExit`).
/// - Control (`ctl fn`) arms: `-> !` op never resumes; outer jumps are exits; every `ctl` abort
///   exit edge schedules reverse-order `defer` + drops + `&mut` copy-out + callee `exits` clauses.
/// - Handler `invariant` clauses checked over captured mutated locals at entry, `resume`, and exit.
pub fn check_handle_expr(
    hir: &HirArena,
    handle_expr: HirExprId,
    scrutinee_row: &RowSet,
) -> (res: HandlerCheckResult) with Diag + Alloc + Steps + div
    requires (handle_expr.index() as usize) < hir.exprs.len()
    ensures true
{
    Steps::tick(1u64);
    let expr = hir.expr(handle_expr);
    match &expr.kind {
        HirExprKind::Handle {
            scrutinee: _,
            invariants: _,
            arms,
            handled_effects,
            captured_locals,
            is_ghost: _,
        } => {
            let mut result_row = scrutinee_row.clone();
            let mut all_handled: Vec<HirItemId> = Vec::with_capacity(handled_effects.len() + arms.len());
            for hi in 0usize..handled_effects.len() {
                all_handled.push(handled_effects[hi]);
            }
            let mut errors = 0usize;
            let mut all_arms_tail_resumptive = true;
            let mut total_ctl_abort_edges = 0usize;
            let mut seen_ops: Vec<(HirItemId, usize)> = Vec::with_capacity(arms.len());
            let mut arms_union_row = RowSet::empty(false);

            for ai in 0usize..arms.len() {
                let arm = &arms[ai];
                // Track effect in `all_handled`
                let mut effect_listed = false;
                for hi in 0usize..all_handled.len() {
                    if all_handled[hi].eq(&arm.effect_id) {
                        effect_listed = true;
                        break;
                    }
                }
                if !effect_listed {
                    all_handled.push(arm.effect_id);
                }

                // Check duplicate arm for `(effect_id, op_index)`
                let mut duplicate = false;
                for si in 0usize..seen_ops.len() {
                    let (se, so) = seen_ops[si];
                    if se.eq(&arm.effect_id) && so == arm.op_index {
                        duplicate = true;
                        break;
                    }
                }
                if duplicate {
                    Diag::report(make_front_diag(
                        FrontDiagCode::TailResumptiveExit,
                        DiagSeverity::Error,
                        "duplicate handler arm for the same effect operation",
                        arm.span.copy(),
                        Option::Some("keep a single arm per effect operation and dispatch inside it"),
                    ));
                    errors += 1usize;
                } else {
                    seen_ops.push((arm.effect_id, arm.op_index));
                }

                // Check irrefutable parameter patterns
                for pi in 0usize..arm.param_pats.len() {
                    let pid = arm.param_pats[pi];
                    if (pid.index() as usize) < hir.pats.len() && hir.pat(pid).is_refutable {
                        Diag::report(make_front_diag(
                            FrontDiagCode::TailResumptiveExit,
                            DiagSeverity::Error,
                            "handler arm parameter patterns must be irrefutable",
                            hir.pat(pid).span.copy(),
                            Option::Some("bind a variable and use `match` or `if` inside the arm body"),
                        ));
                        errors += 1usize;
                    }
                }

                // Look up op return type (unit vs value vs never)
                let mut op_returns_unit = false;
                let mut op_never = arm.op_never_resumes;
                if (arm.effect_id.index() as usize) < hir.items.len() {
                    match &hir.item(arm.effect_id).kind {
                        HirItemKind::Effect { ops, .. } => {
                            if arm.op_index < ops.len() {
                                match hir.get_ty(ops[arm.op_index].ret_ty) {
                                    Option::Some(HirType::Unit) => {
                                        op_returns_unit = true;
                                    }
                                    Option::Some(HirType::Never) => {
                                        op_never = true;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }

                let is_tr = arm.op_class == EffectClass::TailResumptive;
                if !is_tr {
                    all_arms_tail_resumptive = false;
                }
                let mut st = ArmWalkState {
                    is_tail_resumptive: is_tr,
                    op_returns_unit,
                    op_never_resumes: op_never,
                    loop_depth: 0usize,
                    errors: 0usize,
                    ctl_abort_edges: 0usize,
                    arm_row: RowSet::empty(false),
                };
                let always_resumes_or_diverges = check_handle_arm_expr(hir, arm.body, true, &mut st);
                if is_tr && !always_resumes_or_diverges {
                    Diag::report(make_front_diag(
                        FrontDiagCode::TailResumptiveExit,
                        DiagSeverity::Error,
                        "every non-diverging path in a tail-resumptive handler arm must end in `resume`",
                        arm.span.copy(),
                        Option::Some("end each path with `resume` or declare the operation `ctl fn`"),
                    ));
                    st.errors += 1usize;
                }
                if !is_tr && (!always_resumes_or_diverges || op_never) {
                    st.ctl_abort_edges += 1usize;
                }
                errors += st.errors;
                total_ctl_abort_edges += st.ctl_abort_edges;
                let _ = arms_union_row.union_with(&st.arm_row);
            }

            // Per-effect exhaustiveness: every op of each handled effect must have an arm.
            for hi in 0usize..all_handled.len() {
                let eid = all_handled[hi];
                result_row.remove_effect(eid);
                // A `handle` lowering refused keeps no arms.
                if arms.len() > 0usize && (eid.index() as usize) < hir.items.len() {
                    match &hir.item(eid).kind {
                        HirItemKind::Effect { ops, .. } => {
                            for oi in 0usize..ops.len() {
                                let mut covered = false;
                                for si in 0usize..seen_ops.len() {
                                    let (se, so) = seen_ops[si];
                                    if se.eq(&eid) && so == oi {
                                        covered = true;
                                        break;
                                    }
                                }
                                if !covered {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::TailResumptiveExit,
                                        DiagSeverity::Error,
                                        "non-exhaustive `handle` expression: missing arm for an operation of handled effect",
                                        expr.span.copy(),
                                        Option::Some("add an arm for every operation declared by the handled effect"),
                                    ));
                                    errors += 1usize;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }

            let _ = result_row.union_with(&arms_union_row);
            result_row.canonicalize_partiality_tail();

            HandlerCheckResult {
                result_row,
                ok: errors == 0usize,
                is_stateless_tail_resumptive: captured_locals.len() == 0usize && all_arms_tail_resumptive,
                ctl_abort_edges: total_ctl_abort_edges,
            }
        }
        _ => HandlerCheckResult {
            result_row: scrutinee_row.clone(),
            ok: true,
            is_stateless_tail_resumptive: true,
            ctl_abort_edges: 0usize,
        },
    }
}

/// Bounded recursive check of an `exits` clause expression: refuses result binders and validates `old(p)`.
fn check_exits_expr_bounded(
    hir: &HirArena,
    expr_id: HirExprId,
    limit: u32,
) -> usize with Diag + Alloc
    decreases limit
{
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return 0usize;
    }
    let expr = hir.expr(expr_id);
    let next_lim = limit - 1u32;
    match &expr.kind {
        HirExprKind::Local(lid) => {
            if (lid.index() as usize) < hir.locals.len() && hir.local(*lid).is_result_binder {
                Diag::report(make_front_diag(
                    FrontDiagCode::ResultInBody,
                    DiagSeverity::Error,
                    "result binder is not in scope in `exits` (there is no return value on a `ctl` abort exit)",
                    expr.span.copy(),
                    Option::Some("state `exits` over parameters, copied-out `&mut` values, and `old(p)`"),
                ));
                1usize
            } else {
                0usize
            }
        }
        HirExprKind::Old(lid) => {
            let valid_mut_param = if (lid.index() as usize) < hir.locals.len() {
                let loc = hir.local(*lid);
                loc.is_param && match hir.get_ty(loc.ty) {
                    Option::Some(t) => t.is_mut_ref(),
                    Option::None => false,
                }
            } else {
                false
            };
            if !valid_mut_param {
                Diag::report(make_front_diag(
                    FrontDiagCode::InvalidOldParam,
                    DiagSeverity::Error,
                    "`old(p)` may only name a `&mut` parameter",
                    expr.span.copy(),
                    Option::Some("pass a `&mut` parameter name directly to `old(..)`"),
                ));
                1usize
            } else {
                0usize
            }
        }
        HirExprKind::Binary { lhs, rhs, .. } | HirExprKind::Assign { lhs, rhs, .. } => {
            check_exits_expr_bounded(hir, *lhs, next_lim) + check_exits_expr_bounded(hir, *rhs, next_lim)
        }
        HirExprKind::Unary { operand, .. } => check_exits_expr_bounded(hir, *operand, next_lim),
        HirExprKind::Call { args, .. } | HirExprKind::Perform { args, .. } => {
            let mut errs = 0usize;
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                errs += check_exits_expr_bounded(hir, ae, next_lim);
            }
            errs
        }
        HirExprKind::CallValue { callee_expr, args } => {
            let mut errs = if hir.callee_is_field_of_receiver(*callee_expr, args) {
                0usize
            } else {
                check_exits_expr_bounded(hir, *callee_expr, next_lim)
            };
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                errs += check_exits_expr_bounded(hir, ae, next_lim);
            }
            errs
        }
        HirExprKind::Cast { expr: e, .. }
        | HirExprKind::Narrow { expr: e, .. }
        | HirExprKind::Field { base: e, .. }
        | HirExprKind::GhostBlock(e) => check_exits_expr_bounded(hir, *e, next_lim),
        HirExprKind::Index { base, index } => {
            check_exits_expr_bounded(hir, *base, next_lim) + check_exits_expr_bounded(hir, *index, next_lim)
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            let mut errs = check_exits_expr_bounded(hir, *base, next_lim);
            match lo { Option::Some(e) => { errs += check_exits_expr_bounded(hir, *e, next_lim); } Option::None => {} }
            match hi { Option::Some(e) => { errs += check_exits_expr_bounded(hir, *e, next_lim); } Option::None => {} }
            errs
        }
        HirExprKind::StructLit { fields, .. } => {
            let mut errs = 0usize;
            for i in 0usize..fields.len() {
                let (_, fe) = fields[i];
                errs += check_exits_expr_bounded(hir, fe, next_lim);
            }
            errs
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            let mut errs = 0usize;
            for i in 0usize..es.len() {
                errs += check_exits_expr_bounded(hir, es[i], next_lim);
            }
            errs
        }
        HirExprKind::Block { stmts, tail } => {
            let mut errs = 0usize;
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            errs += check_exits_expr_bounded(hir, *init, next_lim);
                            match else_block {
                                Option::Some(eb) => { errs += check_exits_expr_bounded(hir, *eb, next_lim); }
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::GhostStmt(e)
                        | HirStmtKind::Defer(e) => {
                            errs += check_exits_expr_bounded(hir, *e, next_lim);
                        }
                        HirStmtKind::Assert { prop, .. } => {
                            errs += check_exits_expr_bounded(hir, *prop, next_lim);
                        }
                        HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => errs + check_exits_expr_bounded(hir, *t, next_lim),
                Option::None => errs,
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let mut errs = check_exits_expr_bounded(hir, *cond, next_lim)
                + check_exits_expr_bounded(hir, *then_branch, next_lim);
            match else_branch {
                Option::Some(eb) => { errs += check_exits_expr_bounded(hir, *eb, next_lim); }
                Option::None => {}
            }
            errs
        }
        HirExprKind::Match { scrutinee, arms } => {
            let mut errs = check_exits_expr_bounded(hir, *scrutinee, next_lim);
            for ai in 0usize..arms.len() {
                match arms[ai].guard {
                    Option::Some(g) => { errs += check_exits_expr_bounded(hir, g, next_lim); }
                    Option::None => {}
                }
                errs += check_exits_expr_bounded(hir, arms[ai].body, next_lim);
            }
            errs
        }
        HirExprKind::Quant { body, .. } => check_exits_expr_bounded(hir, *body, next_lim),
        HirExprKind::Returns { call, expected, .. } => {
            check_exits_expr_bounded(hir, *call, next_lim) + check_exits_expr_bounded(hir, *expected, next_lim)
        }
        _ => 0usize,
    }
}

/// Checks `exits [name:] X [by J]` clauses on a function, closure, or effect operation:
/// - Result binders are forbidden in `exits` ("no result on an abort exit").
/// - `old(p)` is permitted on `&mut` parameters.
/// - Callee `exits` clauses are assumed at catching `handle` abort edges.
pub fn check_exits_clauses(
    hir: &HirArena,
    owner: HirItemId,
    clauses: &[HirClauseId],
) -> (ok: bool) with Diag + Alloc
    requires (owner.index() as usize) < hir.items.len()
    ensures true
{
    let _ = owner;
    let mut errs = 0usize;
    for i in 0usize..clauses.len() {
        let cid = clauses[i];
        if (cid.index() as usize) < hir.clauses.len() {
            let cl = hir.clause(cid);
            if cl.kind == ClauseKind::Exits {
                errs += check_exits_expr_bounded(hir, cl.expr, 64u32);
            }
        }
    }
    errs == 0usize
}

// ---- Whole-Crate Effect Inference & Module-Boundary Verification ------------------------------------

/// Output of running full effect inference and module-boundary verification across a crate.
pub struct EffectsReport {
    /// Final resolved/inferred row per item (indexed by `HirItemId`).
    pub item_rows: Vec<RowSet>,
    /// Checked `trap` call sites inside non-`trap` callers (`!g(args).traps()` obligations).
    pub checked_trap_calls: Vec<CheckedTrapCall>,
    /// Implicit drop sites recorded with their structural `T::Drop` rows.
    pub implicit_drops: Vec<ImplicitDropSite>,
    /// Number of worklist fixpoint iterations executed over private items (unbounded, no 8-round cap).
    pub fixpoint_iterations: usize,
    /// Total effect-system errors emitted via `Diag`.
    pub error_count: usize,
}

impl Drop for EffectsReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let EffectsReport {
            item_rows,
            checked_trap_calls,
            implicit_drops,
            fixpoint_iterations: _,
            error_count: _,
        } = self;
        let _ = (item_rows, checked_trap_calls, implicit_drops);
    }
}

/// Drops the effects the arms of the `handle` `expr` handle, matched by name.
fn remove_handled_names(hir: &HirArena, expr: HirExprId, row: &mut RowSet) with Alloc {
    let mut ids: Vec<HirItemId> = Vec::new();
    for i in 0usize..row.atoms.len() {
        if handled_by_callee(hir, expr, &row.atoms[i]) {
            if let EffectAtom::Named { effect_id, args: _ } = &row.atoms[i] {
                ids.push(*effect_id);
            }
        }
    }
    for i in 0usize..ids.len() {
        row.remove_effect(ids[i]);
    }
}

/// Adds what the callee of `call`, which leaves the unit, may do.
fn insert_extern_effects(hir: &HirArena, call: HirExprId, row: &mut RowSet) with Alloc {
    let at = call.index();
    if let Option::Some(dropped) = hir.drop_effects.get(&at) {
        for i in 0usize..dropped.len() {
            let _ = row.insert(dropped[i].clone());
        }
    }
    // `extern_effects` is in call order.
    let mut lo = 0usize;
    let mut hi = hir.extern_effects.len();
    while lo < hi
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        if hir.extern_effects[mid].0.index() < call.index() {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    if lo >= hir.extern_effects.len() || hir.extern_effects[lo].0.index() != call.index() {
        return;
    }
    for i in 0usize..hir.extern_effects[lo].1.len() {
        let _ = row.insert(hir.extern_effects[lo].1[i].clone());
    }
}

/// Collects direct effects of an expression (without call-graph propagation) into `row`.
fn collect_expr_direct_effects(
    hir: &HirArena,
    expr_id: HirExprId,
    row: &mut RowSet,
) with Alloc + Steps + div {
    Steps::tick(1u64);
    if (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let expr = hir.expr(expr_id);
    insert_extern_effects(hir, expr_id, row);
    match &expr.kind {
        HirExprKind::Perform { effect_id, ty_args, op_index: _, args } => {
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                collect_expr_direct_effects(hir, ae, row);
            }
            let mut cloned_args: Vec<HirTyId> = Vec::with_capacity(ty_args.len());
            for ti in 0usize..ty_args.len() {
                cloned_args.push(ty_args[ti]);
            }
            let _ = row.insert(EffectAtom::Named { effect_id: *effect_id, args: cloned_args });
        }
        HirExprKind::Trap(_) => {
            let _ = row.insert(EffectAtom::Trap);
        }
        HirExprKind::Unreachable | HirExprKind::Todo => {}
        HirExprKind::Loop { decreases, body, .. } => {
            if decreases.is_none() {
                let _ = row.insert(EffectAtom::Div);
            }
            collect_expr_direct_effects(hir, *body, row);
        }
        HirExprKind::While { cond, decreases, body, .. } => {
            if decreases.is_none() {
                let _ = row.insert(EffectAtom::Div);
            }
            collect_expr_direct_effects(hir, *cond, row);
            collect_expr_direct_effects(hir, *body, row);
        }
        HirExprKind::For { iter_expr, body, .. } => {
            collect_expr_direct_effects(hir, *iter_expr, row);
            collect_expr_direct_effects(hir, *body, row);
        }
        HirExprKind::Handle { scrutinee, arms, handled_effects, .. } => {
            let mut sub = RowSet::empty(false);
            collect_expr_direct_effects(hir, *scrutinee, &mut sub);
            for hi in 0usize..handled_effects.len() {
                sub.remove_effect(handled_effects[hi]);
            }
            remove_handled_names(hir, expr_id, &mut sub);
            let _ = row.union_with(&sub);
            for ai in 0usize..arms.len() {
                collect_expr_direct_effects(hir, arms[ai].body, row);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            collect_expr_direct_effects(hir, *init, row);
                            match else_block {
                                Option::Some(eb) => collect_expr_direct_effects(hir, *eb, row),
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. } | HirStmtKind::Defer(e) => {
                            collect_expr_direct_effects(hir, *e, row);
                        }
                        HirStmtKind::GhostStmt(_) | HirStmtKind::Assert { .. } | HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => collect_expr_direct_effects(hir, *t, row),
                Option::None => {}
            }
        }
        HirExprKind::Call { args, .. } => {
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                collect_expr_direct_effects(hir, ae, row);
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if !hir.callee_is_field_of_receiver(*callee_expr, args) {
                collect_expr_direct_effects(hir, *callee_expr, row);
            }
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                collect_expr_direct_effects(hir, ae, row);
            }
        }
        HirExprKind::TryOp { expr: inner, .. } => {
            collect_expr_direct_effects(hir, *inner, row);
        }
        HirExprKind::Closure { body, .. } => {
            if (body.index() as usize) < hir.bodies.len() {
                let mut inner = RowSet::empty(false);
                collect_expr_direct_effects(hir, hir.body(*body).root, &mut inner);
                add_closure_effects(hir, expr_id, &inner, row);
            }
        }
        HirExprKind::Binary { lhs, rhs, .. } | HirExprKind::Assign { lhs, rhs, .. } => {
            collect_expr_direct_effects(hir, *lhs, row);
            collect_expr_direct_effects(hir, *rhs, row);
        }
        HirExprKind::Unary { operand, .. } => collect_expr_direct_effects(hir, *operand, row),
        HirExprKind::Cast { expr: e, .. }
        | HirExprKind::Narrow { expr: e, .. }
        | HirExprKind::Field { base: e, .. } => collect_expr_direct_effects(hir, *e, row),
        HirExprKind::Index { base, index } => {
            collect_expr_direct_effects(hir, *base, row);
            collect_expr_direct_effects(hir, *index, row);
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            collect_expr_direct_effects(hir, *base, row);
            match lo { Option::Some(e) => collect_expr_direct_effects(hir, *e, row), Option::None => {} }
            match hi { Option::Some(e) => collect_expr_direct_effects(hir, *e, row), Option::None => {} }
        }
        HirExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() {
                let (_, fe) = fields[i];
                collect_expr_direct_effects(hir, fe, row);
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for i in 0usize..es.len() {
                collect_expr_direct_effects(hir, es[i], row);
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            collect_expr_direct_effects(hir, *cond, row);
            collect_expr_direct_effects(hir, *then_branch, row);
            match else_branch {
                Option::Some(eb) => collect_expr_direct_effects(hir, *eb, row),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_expr_direct_effects(hir, *scrutinee, row);
            for ai in 0usize..arms.len() {
                match arms[ai].guard {
                    Option::Some(g) => collect_expr_direct_effects(hir, g, row),
                    Option::None => {}
                }
                collect_expr_direct_effects(hir, arms[ai].body, row);
            }
        }
        HirExprKind::Resume { value }
        | HirExprKind::Return { value }
        | HirExprKind::Break { value, .. } => match value {
            Option::Some(v) => collect_expr_direct_effects(hir, *v, row),
            Option::None => {}
        },
        _ => {}
    }
}

/// Collects `HirLocalId`s consumed by value (moved out, returned, or passed by value) in `expr_id`
/// in a single O(body_size) pass so `record_pat_implicit_drops` does not emit spurious `T::Drop`
/// effects for moved-out `let` bindings.
fn collect_moved_locals(
    hir: &HirArena,
    expr_id: HirExprId,
    in_value_pos: bool,
    moved: &mut HashMap<HirLocalId, bool>,
) with Alloc + Steps + div {
    Steps::tick(1u64);
    if (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let expr = hir.expr(expr_id);
    match &expr.kind {
        HirExprKind::Local(lid) => {
            if in_value_pos {
                let _ = moved.insert(*lid, true);
            }
        }
        HirExprKind::Unary { op, operand } => {
            match op {
                HirUnOp::Ref | HirUnOp::MutRef => {
                    collect_moved_locals(hir, *operand, false, moved);
                }
                _ => {
                    collect_moved_locals(hir, *operand, true, moved);
                }
            }
        }
        HirExprKind::Field { base, .. } => {
            collect_moved_locals(hir, *base, false, moved);
        }
        HirExprKind::Index { base, index } => {
            collect_moved_locals(hir, *base, false, moved);
            collect_moved_locals(hir, *index, true, moved);
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            collect_moved_locals(hir, *base, false, moved);
            if let Option::Some(e) = lo { collect_moved_locals(hir, *e, true, moved); }
            if let Option::Some(e) = hi { collect_moved_locals(hir, *e, true, moved); }
        }
        HirExprKind::Assign { lhs, rhs, .. } => {
            collect_moved_locals(hir, *lhs, false, moved);
            collect_moved_locals(hir, *rhs, true, moved);
        }
        HirExprKind::Binary { lhs, rhs, .. } => {
            collect_moved_locals(hir, *lhs, true, moved);
            collect_moved_locals(hir, *rhs, true, moved);
        }
        HirExprKind::Cast { expr: e, .. } | HirExprKind::Narrow { expr: e, .. } | HirExprKind::TryOp { expr: e, .. } => {
            collect_moved_locals(hir, *e, true, moved);
        }
        HirExprKind::Call { callee, args, .. } => {
            for i in 0usize..args.len() {
                let (ae, is_g) = args[i];
                if !is_g {
                    let mut param_is_ref = false;
                    if (callee.index() as usize) < hir.items.len() {
                        if let HirItemKind::Fn { params, .. } = &hir.item(*callee).kind {
                            if i < params.len() {
                                let pl = params[i];
                                if (pl.index() as usize) < hir.locals.len() {
                                    if let Option::Some(HirType::Ref { .. }) | Option::Some(HirType::MutRef(_)) =
                                        hir.get_ty(hir.local(pl).ty)
                                    {
                                        param_is_ref = true;
                                    }
                                }
                            }
                        }
                    }
                    collect_moved_locals(hir, ae, !param_is_ref, moved);
                }
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if !hir.callee_is_field_of_receiver(*callee_expr, args) {
                collect_moved_locals(hir, *callee_expr, false, moved);
            }
            for i in 0usize..args.len() {
                let (ae, is_g) = args[i];
                if !is_g {
                    collect_moved_locals(hir, ae, true, moved);
                }
            }
        }
        HirExprKind::Perform { args, .. } => {
            for i in 0usize..args.len() {
                let (ae, is_g) = args[i];
                if !is_g {
                    collect_moved_locals(hir, ae, true, moved);
                }
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() {
                let (_, fe) = fields[i];
                collect_moved_locals(hir, fe, true, moved);
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for i in 0usize..es.len() {
                collect_moved_locals(hir, es[i], true, moved);
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            collect_moved_locals(hir, *cond, false, moved);
            collect_moved_locals(hir, *then_branch, in_value_pos, moved);
            if let Option::Some(eb) = else_branch {
                collect_moved_locals(hir, *eb, in_value_pos, moved);
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_moved_locals(hir, *scrutinee, false, moved);
            for ai in 0usize..arms.len() {
                if let Option::Some(g) = arms[ai].guard {
                    collect_moved_locals(hir, g, false, moved);
                }
                collect_moved_locals(hir, arms[ai].body, in_value_pos, moved);
            }
        }
        HirExprKind::Loop { body, .. } => {
            collect_moved_locals(hir, *body, false, moved);
        }
        HirExprKind::While { cond, body, .. } => {
            collect_moved_locals(hir, *cond, false, moved);
            collect_moved_locals(hir, *body, false, moved);
        }
        HirExprKind::For { iter_expr, body, .. } => {
            collect_moved_locals(hir, *iter_expr, true, moved);
            collect_moved_locals(hir, *body, false, moved);
        }
        HirExprKind::Handle { scrutinee, arms, .. } => {
            collect_moved_locals(hir, *scrutinee, in_value_pos, moved);
            for ai in 0usize..arms.len() {
                collect_moved_locals(hir, arms[ai].body, in_value_pos, moved);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, else_block, is_ghost, .. } => {
                            if !(*is_ghost) {
                                collect_moved_locals(hir, *init, true, moved);
                                if let Option::Some(eb) = else_block {
                                    collect_moved_locals(hir, *eb, false, moved);
                                }
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. } | HirStmtKind::Defer(e) => {
                            collect_moved_locals(hir, *e, false, moved);
                        }
                        _ => {}
                    }
                }
            }
            if let Option::Some(t) = tail {
                collect_moved_locals(hir, *t, in_value_pos, moved);
            }
        }
        HirExprKind::Resume { value } | HirExprKind::Return { value } | HirExprKind::Break { value, .. } => {
            if let Option::Some(v) = value {
                collect_moved_locals(hir, *v, true, moved);
            }
        }
        _ => {}
    }
}

/// Scans a body expression to seed direct effects, direct call edges, and implicit `T::Drop` sites.
/// Whether item `idx` is itself generic: a generic free function, or a method of an `impl` whose
/// `Self` has a type parameter as a proper part.
fn item_keeps_types(hir: &HirArena, idx: usize) -> bool {
    if idx >= hir.items.len() {
        return false;
    }
    let id = hir.items[idx].id;
    for i in 0usize..hir.compound_self_methods.len() {
        if hir.compound_self_methods[i].index() == id.index() {
            return true;
        }
    }
    for i in 0usize..hir.method_impl_generics.len() {
        if hir.method_impl_generics[i].0.index() == id.index() {
            return false;
        }
    }
    for gi in 0usize..hir.items[idx].generics.len() {
        let g = hir.items[idx].generics[gi].index() as usize;
        if g < hir.generics.len() {
            if let HirGenericKind::Type { .. } = &hir.generics[g].kind {
                return true;
            }
        }
    }
    false
}

/// Whether the direct call `expr` passes on only type parameters of its caller that a cycle
/// through trait calls may: none that could give the callee a larger type on every round.
fn passes_on_params(hir: &HirArena, expr: HirExprId) -> bool {
    for i in 0usize..hir.param_calls.len() {
        if hir.param_calls[i].index() == expr.index() {
            return true;
        }
    }
    false
}

/// Whether the call `expr` goes out of the unit and may come back into it.
fn calls_back(hir: &HirArena, expr: HirExprId) -> bool {
    for i in 0usize..hir.external_dispatch.len() {
        if hir.external_dispatch[i].0.index() == expr.index() { return true; }
    }
    false
}

/// Whether the edge from `expr` to `callee` is only one of `hir.callbacks`.
fn is_callback(hir: &HirArena, expr: HirExprId, callee: HirItemId) -> bool {
    if (expr.index() as usize) < hir.exprs.len() {
        if let HirExprKind::Call { callee: direct, .. } = &hir.expr(expr).kind {
            if direct.index() == callee.index() {
                return false;
            }
        }
    }
    for i in 0usize..hir.external_dispatch.len() {
        // A callback of the callee's own name carries its whole row.
        if hir.external_dispatch[i].0.index() == expr.index() && hir.external_dispatch[i].1.index() == callee.index() {
            return false;
        }
    }
    let at = expr.index();
    if let Option::Some(back) = hir.callbacks.get(&at) {
        for i in 0usize..back.len() {
            if back[i].index() == callee.index() {
                return true;
            }
        }
    }
    false
}

/// The entry of `hir.dispatch_calls` for the call `expr`, if it is a by-name dispatch.
fn dispatch_call(hir: &HirArena, expr: HirExprId) -> Option<usize> {
    for i in 0usize..hir.dispatch_calls.len() {
        if hir.dispatch_calls[i].0.index() == expr.index() {
            return Option::Some(i);
        }
    }
    Option::None
}

fn scan_body_for_effects(
    hir: &HirArena,
    owner: HirItemId,
    expr_id: HirExprId,
    fail_effect_id: Option<HirItemId>,
    moved_locals: &HashMap<HirLocalId, bool>,
    row: &mut RowSet,
    callees: &mut Vec<(HirItemId, HirExprId)>,
    drops: &mut Vec<ImplicitDropSite>,
) with Alloc + Steps + div {
    Steps::tick(1u64);
    if (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let expr = hir.expr(expr_id);
    insert_extern_effects(hir, expr_id, row);
    let at = expr_id.index();
    if let Option::Some(back) = hir.callbacks.get(&at) {
        for i in 0usize..back.len() {
            callees.push((back[i], expr_id));
        }
    }
    // A function named as a value may be called anywhere: it is called here.
    if let HirExprKind::ItemRef { item, ty_args: _ } = &expr.kind {
        if expr.mode == HirMode::Exec && (item.index() as usize) < hir.items.len() {
            if let HirItemKind::Fn { mode: HirMode::Exec, .. } = &hir.item(*item).kind {
                callees.push((*item, expr_id));
            }
        }
    }
    match &expr.kind {
        HirExprKind::Perform { effect_id, ty_args, op_index: _, args } => {
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                scan_body_for_effects(hir, owner, ae, fail_effect_id, moved_locals, row, callees, drops);
            }
            let mut cloned_args: Vec<HirTyId> = Vec::with_capacity(ty_args.len());
            for ti in 0usize..ty_args.len() {
                cloned_args.push(ty_args[ti]);
            }
            let _ = row.insert(EffectAtom::Named { effect_id: *effect_id, args: cloned_args });
        }
        HirExprKind::Call { callee, ty_args: _, args, has_token_index_arg: _ } => {
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                scan_body_for_effects(hir, owner, ae, fail_effect_id, moved_locals, row, callees, drops);
            }
            if (callee.index() as usize) < hir.items.len() {
                callees.push((*callee, expr_id));
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if !hir.callee_is_field_of_receiver(*callee_expr, args) {
                scan_body_for_effects(hir, owner, *callee_expr, fail_effect_id, moved_locals, row, callees, drops);
            }
            for i in 0usize..args.len() {
                let (ae, _) = args[i];
                scan_body_for_effects(hir, owner, ae, fail_effect_id, moved_locals, row, callees, drops);
            }
            for i in 0usize..hir.external_dispatch.len() {
                if hir.external_dispatch[i].0.index() == expr_id.index() {
                    callees.push((hir.external_dispatch[i].1, expr_id));
                }
            }
            // A by-name call that may dispatch to a trait `impl`: it carries the trait's partiality
            // and may reach every `impl` method of that name.
            if let Option::Some(d) = dispatch_call(hir, expr_id) {
                if hir.dispatch_calls[d].2 {
                    let _ = row.insert(EffectAtom::Div);
                }
                if hir.dispatch_calls[d].3 {
                    let _ = row.insert(EffectAtom::Trap);
                }
                for m in 0usize..hir.trait_impl_methods.len() {
                    if hir.trait_impl_methods[m].1.as_str() == hir.dispatch_calls[d].1.as_str() {
                        callees.push((hir.trait_impl_methods[m].0, expr_id));
                    }
                }
            }
        }
        HirExprKind::TryOp { expr: inner, lower } => {
            scan_body_for_effects(hir, owner, *inner, fail_effect_id, moved_locals, row, callees, drops);
            match lower {
                TryLowerKind::PerformFail { residual_ty } => match fail_effect_id {
                    Option::Some(fid) => {
                        let mut fargs: Vec<HirTyId> = Vec::with_capacity(1usize);
                        fargs.push(*residual_ty);
                        let _ = row.insert(EffectAtom::Named { effect_id: fid, args: fargs });
                    }
                    Option::None => {}
                },
                _ => {}
            }
        }
        HirExprKind::Trap(_) => {
            let _ = row.insert(EffectAtom::Trap);
        }
        // A closure may be called while its maker runs, by a callee that says `effect E`.
        HirExprKind::Closure { body, .. } => {
            if expr.mode == HirMode::Exec && (body.index() as usize) < hir.bodies.len() {
                let mut inner = RowSet::empty(false);
                let mut inner_drops: Vec<ImplicitDropSite> = Vec::new();
                scan_body_for_effects(hir, owner, hir.body(*body).root, fail_effect_id, moved_locals, &mut inner, callees, &mut inner_drops);
                add_closure_effects(hir, expr_id, &inner, row);
            }
        }
        HirExprKind::Unreachable | HirExprKind::Todo => {}
        HirExprKind::Loop { decreases, body, .. } => {
            if decreases.is_none() {
                let _ = row.insert(EffectAtom::Div);
            }
            scan_body_for_effects(hir, owner, *body, fail_effect_id, moved_locals, row, callees, drops);
        }
        HirExprKind::While { cond, decreases, body, .. } => {
            if decreases.is_none() {
                let _ = row.insert(EffectAtom::Div);
            }
            scan_body_for_effects(hir, owner, *cond, fail_effect_id, moved_locals, row, callees, drops);
            scan_body_for_effects(hir, owner, *body, fail_effect_id, moved_locals, row, callees, drops);
        }
        HirExprKind::For { iter_expr, body, .. } => {
            scan_body_for_effects(hir, owner, *iter_expr, fail_effect_id, moved_locals, row, callees, drops);
            scan_body_for_effects(hir, owner, *body, fail_effect_id, moved_locals, row, callees, drops);
        }
        HirExprKind::Handle { scrutinee, arms, handled_effects, .. } => {
            let mut sub_row = RowSet::empty(false);
            let mut sub_callees: Vec<(HirItemId, HirExprId)> = Vec::new();
            scan_body_for_effects(hir, owner, *scrutinee, fail_effect_id, moved_locals, &mut sub_row, &mut sub_callees, drops);
            for hi in 0usize..handled_effects.len() {
                sub_row.remove_effect(handled_effects[hi]);
            }
            remove_handled_names(hir, expr_id, &mut sub_row);
            let _ = row.union_with(&sub_row);
            for ci in 0usize..sub_callees.len() {
                let (c_id, c_ex) = sub_callees[ci];
                // Propagate non-handled call edges through call graph
                callees.push((c_id, c_ex));
            }
            for ai in 0usize..arms.len() {
                scan_body_for_effects(hir, owner, arms[ai].body, fail_effect_id, moved_locals, row, callees, drops);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    let s = hir.stmt(sid);
                    match &s.kind {
                        HirStmtKind::Let { pat, init, is_ghost, else_block, .. } => {
                            scan_body_for_effects(hir, owner, *init, fail_effect_id, moved_locals, row, callees, drops);
                            match else_block {
                                Option::Some(eb) => scan_body_for_effects(hir, owner, *eb, fail_effect_id, moved_locals, row, callees, drops),
                                Option::None => {}
                            }
                            if !(*is_ghost) && (pat.index() as usize) < hir.pats.len() {
                                record_pat_implicit_drops(hir, owner, *pat, moved_locals, row, drops);
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. } | HirStmtKind::Defer(e) => {
                            scan_body_for_effects(hir, owner, *e, fail_effect_id, moved_locals, row, callees, drops);
                        }
                        HirStmtKind::GhostStmt(_) | HirStmtKind::Assert { .. } | HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => scan_body_for_effects(hir, owner, *t, fail_effect_id, moved_locals, row, callees, drops),
                Option::None => {}
            }
        }
        HirExprKind::Binary { lhs, rhs, .. } | HirExprKind::Assign { lhs, rhs, .. } => {
            scan_body_for_effects(hir, owner, *lhs, fail_effect_id, moved_locals, row, callees, drops);
            scan_body_for_effects(hir, owner, *rhs, fail_effect_id, moved_locals, row, callees, drops);
        }
        HirExprKind::Unary { operand, .. } => {
            scan_body_for_effects(hir, owner, *operand, fail_effect_id, moved_locals, row, callees, drops);
        }
        HirExprKind::Cast { expr: e, .. }
        | HirExprKind::Narrow { expr: e, .. }
        | HirExprKind::Field { base: e, .. } => {
            scan_body_for_effects(hir, owner, *e, fail_effect_id, moved_locals, row, callees, drops);
        }
        HirExprKind::Index { base, index } => {
            scan_body_for_effects(hir, owner, *base, fail_effect_id, moved_locals, row, callees, drops);
            scan_body_for_effects(hir, owner, *index, fail_effect_id, moved_locals, row, callees, drops);
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            scan_body_for_effects(hir, owner, *base, fail_effect_id, moved_locals, row, callees, drops);
            match lo { Option::Some(e) => scan_body_for_effects(hir, owner, *e, fail_effect_id, moved_locals, row, callees, drops), Option::None => {} }
            match hi { Option::Some(e) => scan_body_for_effects(hir, owner, *e, fail_effect_id, moved_locals, row, callees, drops), Option::None => {} }
        }
        HirExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() {
                let (_, fe) = fields[i];
                scan_body_for_effects(hir, owner, fe, fail_effect_id, moved_locals, row, callees, drops);
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for i in 0usize..es.len() {
                scan_body_for_effects(hir, owner, es[i], fail_effect_id, moved_locals, row, callees, drops);
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            scan_body_for_effects(hir, owner, *cond, fail_effect_id, moved_locals, row, callees, drops);
            scan_body_for_effects(hir, owner, *then_branch, fail_effect_id, moved_locals, row, callees, drops);
            match else_branch {
                Option::Some(eb) => scan_body_for_effects(hir, owner, *eb, fail_effect_id, moved_locals, row, callees, drops),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            scan_body_for_effects(hir, owner, *scrutinee, fail_effect_id, moved_locals, row, callees, drops);
            for ai in 0usize..arms.len() {
                match arms[ai].guard {
                    Option::Some(g) => scan_body_for_effects(hir, owner, g, fail_effect_id, moved_locals, row, callees, drops),
                    Option::None => {}
                }
                scan_body_for_effects(hir, owner, arms[ai].body, fail_effect_id, moved_locals, row, callees, drops);
            }
        }
        HirExprKind::Resume { value }
        | HirExprKind::Return { value }
        | HirExprKind::Break { value, .. } => match value {
            Option::Some(v) => scan_body_for_effects(hir, owner, *v, fail_effect_id, moved_locals, row, callees, drops),
            Option::None => {}
        },
        _ => {}
    }
}

/// Records implicit `T::Drop` sites for non-linear exec bindings in a `let` pattern
/// that are not moved out (consumed by value) within the enclosing body.
fn record_pat_implicit_drops(
    hir: &HirArena,
    owner: HirItemId,
    pat_id: HirPatId,
    moved_locals: &HashMap<HirLocalId, bool>,
    row: &mut RowSet,
    drops: &mut Vec<ImplicitDropSite>,
) with Alloc + Steps + div {
    if (pat_id.index() as usize) >= hir.pats.len() {
        return;
    }
    let p = hir.pat(pat_id);
    match &p.kind {
        HirPatKind::Binding { local, is_ghost, subpat, .. } => {
            if !(*is_ghost)
                && !moved_locals.contains_key(local)
                && (local.index() as usize) < hir.locals.len()
            {
                let loc = hir.local(*local);
                if loc.mode == HirMode::Exec
                    && loc.linearity == Linearity::Discardable
                    && (loc.ty.index() as usize) < hir.types.len()
                {
                    let drop_row = compute_drop_effect(hir, loc.ty);
                    if drop_row.atoms.len() > 0usize {
                        let _ = row.union_with(&drop_row);
                        drops.push(ImplicitDropSite {
                            owner,
                            local: *local,
                            dropped_ty: loc.ty,
                            drop_row,
                            span: loc.span.copy(),
                        });
                    }
                }
            }
            match subpat {
                Option::Some(sp) => record_pat_implicit_drops(hir, owner, *sp, moved_locals, row, drops),
                Option::None => {}
            }
        }
        HirPatKind::Tuple(ps) | HirPatKind::Or(ps) => {
            for i in 0usize..ps.len() {
                record_pat_implicit_drops(hir, owner, ps[i], moved_locals, row, drops);
            }
        }
        HirPatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() {
                let (_, fp) = fields[i];
                record_pat_implicit_drops(hir, owner, fp, moved_locals, row, drops);
            }
        }
        HirPatKind::Variant { fields, .. } => {
            for i in 0usize..fields.len() {
                record_pat_implicit_drops(hir, owner, fields[i], moved_locals, row, drops);
            }
        }
        HirPatKind::Ref(inner) => {
            record_pat_implicit_drops(hir, owner, *inner, moved_locals, row, drops);
        }
        _ => {}
    }
}

/// Returns true iff item `item_id` declares an explicit `ClauseKind::Decreases` clause.
fn item_has_explicit_decreases(hir: &HirArena, item_id: HirItemId) -> bool {
    match hir.get_item(item_id) {
        Option::Some(it) => match &it.kind {
            HirItemKind::Fn { clauses, .. } | HirItemKind::Law { clauses, .. } => {
                for i in 0usize..clauses.len() {
                    let cid = clauses[i];
                    if (cid.index() as usize) < hir.clauses.len()
                        && hir.clause(cid).kind == ClauseKind::Decreases
                    {
                        return true;
                    }
                }
                false
            }
            _ => false,
        },
        Option::None => false,
    }
}

/// Returns true iff item `item_id` is a `ghost fn` or `law`.
fn item_is_ghost_or_law(hir: &HirArena, item_id: HirItemId) -> bool {
    match hir.get_item(item_id) {
        Option::Some(it) => match &it.kind {
            HirItemKind::Fn { mode, .. } => *mode == HirMode::Ghost,
            HirItemKind::Law { .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Returns the body ID of a `Fn` or `Law` item, if any.
fn item_body_id(hir: &HirArena, item_id: HirItemId) -> Option<HirBodyId> {
    match hir.get_item(item_id) {
        Option::Some(it) => match &it.kind {
            HirItemKind::Fn { body, .. } | HirItemKind::Law { body, .. } => *body,
            _ => Option::None,
        },
        Option::None => Option::None,
    }
}

/// Checks whether `expr_id` (unwrapping `Block`/`GhostBlock`) is a structural `Match` or `Induction`.
fn expr_is_structural_match(hir: &HirArena, expr_id: HirExprId, depth: u32) -> bool
    decreases depth
{
    if depth == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(expr_id).kind {
        HirExprKind::Match { .. } | HirExprKind::Induction { .. } => true,
        HirExprKind::Block { tail: Option::Some(te), .. } => {
            expr_is_structural_match(hir, *te, depth - 1u32)
        }
        HirExprKind::GhostBlock(inner) => expr_is_structural_match(hir, *inner, depth - 1u32),
        _ => false,
    }
}

/// Checks whether `expr_id` contains a base-case branch (`Match`, `Induction`, or `If`).
fn expr_has_branch(hir: &HirArena, expr_id: HirExprId, depth: u32) -> bool
    decreases depth
{
    if depth == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let next = depth - 1u32;
    match &hir.expr(expr_id).kind {
        HirExprKind::Match { .. } | HirExprKind::Induction { .. } | HirExprKind::If { .. } => true,
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            if expr_has_branch(hir, *init, next) {
                                return true;
                            }
                            if let Option::Some(eb) = else_block {
                                if expr_has_branch(hir, *eb, next) {
                                    return true;
                                }
                            }
                        }
                        HirStmtKind::Expr { expr, .. } => {
                            if expr_has_branch(hir, *expr, next) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(te) => expr_has_branch(hir, *te, next),
                Option::None => false,
            }
        }
        HirExprKind::GhostBlock(inner)
        | HirExprKind::Unary { operand: inner, .. }
        | HirExprKind::Cast { expr: inner, .. }
        | HirExprKind::Narrow { expr: inner, .. } => expr_has_branch(hir, *inner, next),
        HirExprKind::Binary { lhs, rhs, .. } => {
            expr_has_branch(hir, *lhs, next) || expr_has_branch(hir, *rhs, next)
        }
        _ => false,
    }
}

/// Returns true iff `lid` is one of the function parameters in `params`.
fn is_param_local(params: &Vec<HirLocalId>, lid: HirLocalId) -> bool {
    for i in 0usize..params.len() {
        if params[i].eq(&lid) {
            return true;
        }
    }
    false
}

/// Returns true iff `expr_id` derives a strict structural subterm or projection from a parameter
/// in `params` (field projection, indexing/slicing, or receiver-based accessor/view method call
/// outside the current recursive SCC `my_scc`), without matching arbitrary arithmetic or bare params.
fn expr_is_param_subterm(
    hir: &HirArena,
    expr_id: HirExprId,
    params: &Vec<HirLocalId>,
    scc_id: &Vec<usize>,
    my_scc: usize,
    took_step: bool,
    depth: u32,
) -> bool
    decreases depth
{
    if depth == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let next = depth - 1u32;
    match &hir.expr(expr_id).kind {
        HirExprKind::Local(lid) => took_step && is_param_local(params, *lid),
        HirExprKind::Field { base, .. }
        | HirExprKind::Index { base, .. }
        | HirExprKind::Slice { base, .. } => {
            expr_is_param_subterm(hir, *base, params, scc_id, my_scc, true, next)
        }
        HirExprKind::Unary { operand, .. } => {
            expr_is_param_subterm(hir, *operand, params, scc_id, my_scc, took_step, next)
        }
        HirExprKind::Cast { expr, .. }
        | HirExprKind::Narrow { expr, .. }
        | HirExprKind::GhostBlock(expr) => {
            expr_is_param_subterm(hir, *expr, params, scc_id, my_scc, took_step, next)
        }
        HirExprKind::CallValue { callee_expr, .. } => {
            if (callee_expr.index() as usize) < hir.exprs.len() {
                match &hir.expr(*callee_expr).kind {
                    HirExprKind::Field { base, .. } => {
                        expr_is_param_subterm(hir, *base, params, scc_id, my_scc, true, next)
                    }
                    _ => false,
                }
            } else {
                false
            }
        }
        HirExprKind::Call { callee, args, .. } => {
            let cidx = callee.index() as usize;
            let callee_in_scc = cidx < scc_id.len() && scc_id[cidx] == my_scc;
            if !callee_in_scc && args.len() > 0usize {
                let (recv, _) = args[0usize];
                expr_is_param_subterm(hir, recv, params, scc_id, my_scc, true, next)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Checks whether a recursive call expression `call_expr` passes a structural subterm of a parameter.
fn call_expr_passes_param_subterm(
    hir: &HirArena,
    call_expr: HirExprId,
    params: &Vec<HirLocalId>,
    scc_id: &Vec<usize>,
    my_scc: usize,
) -> bool {
    if (call_expr.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.expr(call_expr).kind {
        HirExprKind::Call { args, .. } => {
            for ai in 0usize..args.len() {
                let (ae, _) = args[ai];
                if expr_is_param_subterm(hir, ae, params, scc_id, my_scc, false, 16u32) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Returns true iff item `item_id` declares a `ClauseKind::Decreases` clause or a structural
/// `Match`/`Induction` body on a `ghost fn` or `law`.
fn item_has_decreases(hir: &HirArena, item_id: HirItemId) -> bool {
    if item_has_explicit_decreases(hir, item_id) {
        return true;
    }
    if item_is_ghost_or_law(hir, item_id) {
        if let Option::Some(bid) = item_body_id(hir, item_id) {
            if (bid.index() as usize) < hir.bodies.len() {
                return expr_is_structural_match(hir, hir.body(bid).root, 16u32);
            }
        }
    }
    false
}

/// Whether the calls within the component `comp` that are not by-name dispatches are acyclic.
fn direct_calls_acyclic(
    hir: &HirArena,
    comp: &Vec<usize>,
    call_edges: &Vec<Vec<(HirItemId, HirExprId)>>,
) -> bool with Alloc + Steps + div {
    // Drop members with no such call to a member still left, until none drops.
    let mut left: Vec<bool> = Vec::filled(comp.len(), true);
    let mut remaining = comp.len();
    let mut dropped = true;
    while dropped {
        dropped = false;
        for mi in 0usize..comp.len() {
            Steps::tick(1u64);
            if !left[mi] {
                continue;
            }
            let u = comp[mi];
            let mut calls = false;
            for ei in 0usize..call_edges[u].len() {
                let (callee, call_expr) = call_edges[u][ei];
                if dispatch_call(hir, call_expr).is_some() {
                    continue;
                }
                for mj in 0usize..comp.len() {
                    if left[mj] && comp[mj] == callee.index() as usize {
                        calls = true;
                    }
                }
            }
            if !calls {
                left.update(mi, |b| { *b = false; });
                remaining = remaining.saturating_sub(1usize);
                dropped = true;
            }
        }
    }
    remaining == 0usize
}

/// Computes strongly connected components of `call_edges` / `callers` in O(V + E) via iterative
/// Kosaraju's algorithm, returning `(scc_id_per_node, scc_members)`.
fn compute_call_sccs(
    n: usize,
    call_edges: &Vec<Vec<(HirItemId, HirExprId)>>,
    callers: &Vec<Vec<usize>>,
) -> (Vec<usize>, Vec<Vec<usize>>) with Alloc + Steps + div {
    // Pass 1: iterative post-order DFS on `call_edges`.
    let mut visited: Vec<bool> = Vec::filled(n, false);
    let mut order: Vec<usize> = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0usize..n {
        if visited[start] {
            continue;
        }
        visited.update(start, |v| { *v = true; });
        stack.push((start, 0usize));
        while !stack.is_empty() {
            Steps::tick(1u64);
            let top_idx = stack.len() - 1usize;
            let (u, ei) = stack[top_idx];
            if ei < call_edges[u].len() {
                stack.update(top_idx, |p| { p.1 = ei + 1usize; });
                let (callee, _) = call_edges[u][ei];
                let v = callee.index() as usize;
                if v < n && !visited[v] {
                    visited.update(v, |b| { *b = true; });
                    stack.push((v, 0usize));
                }
            } else {
                let _ = stack.pop();
                order.push(u);
            }
        }
    }

    // Pass 2: iterative DFS on transpose graph `callers` in reverse finish order.
    let mut scc_id: Vec<usize> = Vec::filled(n, n);
    let mut sccs: Vec<Vec<usize>> = Vec::new();
    let mut rstack: Vec<usize> = Vec::new();
    let mut oi = order.len();
    while oi > 0usize {
        Steps::tick(1u64);
        oi -= 1usize;
        let root = order[oi];
        if scc_id[root] != n {
            continue;
        }
        let cid = sccs.len();
        let mut comp: Vec<usize> = Vec::new();
        scc_id.update(root, |s| { *s = cid; });
        rstack.push(root);
        while !rstack.is_empty() {
            Steps::tick(1u64);
            match rstack.pop() {
                Option::Some(u) => {
                    comp.push(u);
                    for ci in 0usize..callers[u].len() {
                        let pred = callers[u][ci];
                        if pred < n && scc_id[pred] == n {
                            scc_id.update(pred, |s| { *s = cid; });
                            rstack.push(pred);
                        }
                    }
                }
                Option::None => break,
            }
        }
        sccs.push(comp);
    }
    (scc_id, sccs)
}

/// Checks whether a cyclic SCC `comp` terminates via explicit `decreases` or structural ghost
/// recursion (including mutual structural recursion over struct fields and sequence subterms).
fn scc_terminates_structurally(
    hir: &HirArena,
    comp: &Vec<usize>,
    cid: usize,
    scc_id: &Vec<usize>,
    call_edges: &Vec<Vec<(HirItemId, HirExprId)>>,
) -> bool {
    let mut all_measured = true;
    for mi in 0usize..comp.len() {
        let u = comp[mi];
        if !item_has_decreases(hir, hir.items[u].id) {
            all_measured = false;
            break;
        }
    }
    if all_measured {
        return true;
    }
    // Check mutual/single structural ghost/law SCC with a base-case branch and strict param subterms.
    let mut has_base_case = false;
    for mi in 0usize..comp.len() {
        let u = comp[mi];
        let uid = hir.items[u].id;
        if item_has_decreases(hir, uid) {
            has_base_case = true;
            continue;
        }
        if !item_is_ghost_or_law(hir, uid) {
            return false;
        }
        match item_body_id(hir, uid) {
            Option::None => return false,
            Option::Some(bid) => {
                if (bid.index() as usize) >= hir.bodies.len() {
                    return false;
                }
                let body = hir.body(bid);
                if expr_has_branch(hir, body.root, 32u32) {
                    has_base_case = true;
                }
                for ei in 0usize..call_edges[u].len() {
                    let (callee, call_expr) = call_edges[u][ei];
                    let v = callee.index() as usize;
                    if v < scc_id.len() && scc_id[v] == cid {
                        if !call_expr_passes_param_subterm(hir, call_expr, &body.params, scc_id, cid) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    has_base_case
}

/// Finds the resolved `Fail` effect item in `hir`, if present.
fn find_fail_effect(hir: &HirArena) -> Option<HirItemId> {
    for i in 0usize..hir.items.len() {
        match &hir.items[i].kind {
            HirItemKind::Effect { .. } => {
                if name_last_segment_eq(&hir.items[i].name, "Fail") {
                    return Option::Some(hir.items[i].id);
                }
            }
            _ => {}
        }
    }
    Option::None
}

/// Returns whether item `i` is allowed to infer `trap` (private, unpinned, no `#[no_trap]`, no explicit written row).
fn caller_infers_trap(hir: &HirArena, idx: usize) -> bool {
    if idx >= hir.items.len() {
        return false;
    }
    let it = &hir.items[idx];
    if it.vis.is_module_visible() || item_has_no_trap_pin(hir, it.id) {
        return false;
    }
    match &it.kind {
        HirItemKind::Fn { row, parent_impl, .. } => {
            if parent_impl.is_some() {
                return false;
            }
            if (row.index() as usize) < hir.rows.len() {
                let r = hir.row(*row);
                !r.explicit_empty && (r.written_span.is_none() || r.has_trap())
            } else {
                true
            }
        }
        _ => false,
    }
}

/// Runs unbounded worklist call-graph effect inference on all module-private items in `hir`:
/// - Seeds `div` from unmeasured cycles and loops without `decreases` / inferred structural measure.
/// - Seeds `trap` from explicit `trap(kind)` calls and calls to `trap` functions (never from
///   `unreachable()` or `todo`, and never into a private item pinned with `with ()` or an
///   explicit non-`trap` row — those become `CheckedTrapCall` sites instead).
/// - Seeds every other effect from performs, calls, `?` (`PerformFail`), and implicit `T::Drop`.
pub fn infer_private_rows(
    hir: &mut HirArena,
) -> (report: EffectsReport) with Diag + Alloc + Steps + div
    ensures report.item_rows.len() == hir.items.len()
{
    let n = hir.items.len();
    let fail_eff = find_fail_effect(hir);
    let mut item_rows: Vec<RowSet> = Vec::with_capacity(n);
    let mut call_edges: Vec<Vec<(HirItemId, HirExprId)>> = Vec::with_capacity(n);
    let mut callers: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut checked_trap_calls: Vec<CheckedTrapCall> = Vec::new();
    let mut implicit_drops: Vec<ImplicitDropSite> = Vec::new();

    for i in 0usize..n
        invariant item_rows.len() == i && call_edges.len() == i && callers.len() == i
    {
        let mut r = RowSet::empty(false);
        let mut edges: Vec<(HirItemId, HirExprId)> = Vec::new();
        let it = &hir.items[i];
        match &it.kind {
            HirItemKind::Fn { row, body, .. } | HirItemKind::Law { row, body, .. } => {
                if (row.index() as usize) < hir.rows.len() {
                    r.pinned_empty = hir.row(*row).explicit_empty;
                    if body.is_none() {
                        // Bodiless declaration (`#[ffi]`, `#[prim]`, trait method): trust written row.
                        let written = RowSet::from_hir(hir, *row);
                        let _ = r.union_with(&written);
                    }
                }
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            let root = hir.body(*bid).root;
                            let mut moved_locals: HashMap<HirLocalId, bool> = HashMap::new();
                            collect_moved_locals(hir, root, true, &mut moved_locals);
                            scan_body_for_effects(
                                hir,
                                it.id,
                                root,
                                fail_eff,
                                &moved_locals,
                                &mut r,
                                &mut edges,
                                &mut implicit_drops,
                            );
                        }
                    }
                    Option::None => {}
                }
            }
            HirItemKind::EffectAlias { rhs } => {
                if (rhs.index() as usize) < hir.rows.len() {
                    r = RowSet::from_hir(hir, *rhs);
                }
            }
            _ => {}
        }
        item_rows.push(r);
        call_edges.push(edges);
        callers.push(Vec::new());
    }

    // Build reverse call edges, compute O(V + E) call-graph SCCs, and seed `div` for unmeasured cycles.
    for u in 0usize..n
        invariant item_rows.len() == n
    {
        for ei in 0usize..call_edges[u].len() {
            let (callee, _) = call_edges[u][ei];
            let v = callee.index() as usize;
            if v < n {
                callers.update(v, |cs| {
                    cs.push(u);
                });
            }
        }
    }
    let (scc_id, sccs) = compute_call_sccs(n, &call_edges, &callers);
    let mut measured = Vec::<usize>::new();
    for cid in 0usize..sccs.len()
        invariant item_rows.len() == n
    {
        let comp = &sccs[cid];
        let mut is_cyclic = comp.len() > 1usize;
        if !is_cyclic && comp.len() == 1usize {
            let u = comp[0usize];
            for ei in 0usize..call_edges[u].len() {
                let (callee, _) = call_edges[u][ei];
                if (callee.index() as usize) == u {
                    is_cyclic = true;
                    break;
                }
            }
        }
        if !is_cyclic {
            continue;
        }
        // No measure obligation is stated at a by-name dispatch, so a cycle through one is
        // unmeasured. It is well founded when its members are all generic, each dispatch in it is
        // on a smaller type and no other calls close a cycle of their own: a concrete member
        // would name its types afresh each time round.
        let mut dispatched = false;
        let mut shrinking = true;
        for mi in 0usize..comp.len() {
            let u = comp[mi];
            if !item_keeps_types(hir, u) {
                shrinking = false;
            }
            for ei in 0usize..call_edges[u].len() {
                let (callee, call_expr) = call_edges[u][ei];
                let v = callee.index() as usize;
                if v < n && scc_id[v] == cid {
                    // Nothing says on what the library calls an `impl` back.
                    if is_callback(hir, call_expr, callee) {
                        dispatched = true;
                        shrinking = false;
                        continue;
                    }
                    match dispatch_call(hir, call_expr) {
                        Option::Some(d) => {
                            dispatched = true;
                            if !hir.dispatch_calls[d].4 {
                                shrinking = false;
                            }
                        }
                        Option::None => {
                            if calls_back(hir, call_expr) {
                                dispatched = true;
                                shrinking = false;
                            }
                            if !passes_on_params(hir, call_expr) {
                                shrinking = false;
                            }
                        }
                    }
                }
            }
        }
        let terminates = if dispatched {
            shrinking && direct_calls_acyclic(hir, comp, &call_edges)
        } else {
            scc_terminates_structurally(hir, comp, cid, &scc_id, &call_edges)
        };
        if !dispatched { measured.push(cid); }
        if !terminates {
            for mi in 0usize..comp.len() {
                let u = comp[mi];
                if dispatched || !item_has_decreases(hir, hir.items[u].id) {
                    item_rows.update(u, |r| {
                        let _ = r.insert(EffectAtom::Div);
                    });
                }
            }
        }
    }

    // Unbounded worklist fixpoint (no 8-round cap).
    let mut worklist: Vec<usize> = Vec::with_capacity(n);
    let mut in_worklist: Vec<bool> = Vec::filled(n, false);
    for i in 0usize..n {
        worklist.push(i);
        in_worklist.update(i, |b| { *b = true; });
    }
    let mut fixpoint_iterations = 0usize;

    while !worklist.is_empty()
        invariant item_rows.len() == n
    {
        Steps::tick(1u64);
        match worklist.pop() {
            Option::Some(u) => {
                in_worklist.update(u, |b| { *b = false; });
                fixpoint_iterations += 1usize;
                let allow_trap_prop = caller_infers_trap(hir, u);
                let mut grew = false;
                for ei in 0usize..call_edges[u].len() {
                    let (callee_id, call_expr) = call_edges[u][ei];
                    let v = callee_id.index() as usize;
                    if v < n && v != u {
                        // Only partiality flows over a by-name dispatch, and no call site checks
                        // it: the other effects of the reached `impl`s are not the caller's.
                        if dispatch_call(hir, call_expr).is_some() || is_callback(hir, call_expr, callee_id) {
                            if item_rows[v].has_div() && item_rows.update(u, |r| r.insert(EffectAtom::Div)) {
                                grew = true;
                            }
                            if item_rows[v].has_trap() && item_rows.update(u, |r| r.insert(EffectAtom::Trap)) {
                                grew = true;
                            }
                            continue;
                        }
                        let callee_atoms = item_rows[v].clone();
                        for ai in 0usize..callee_atoms.atoms.len() {
                            let atom = &callee_atoms.atoms[ai];
                            if handled_by_callee(hir, call_expr, atom) {
                                continue;
                            }
                            match atom {
                                EffectAtom::RowVar(_) => {}
                                EffectAtom::Trap => {
                                    if allow_trap_prop {
                                        let added = item_rows.update(u, |r| r.insert(EffectAtom::Trap));
                                        if added {
                                            grew = true;
                                        }
                                    }
                                }
                                EffectAtom::DropOf(drop_ty) => {
                                    match instantiate_callee_drop_atom(hir, v, call_expr, *drop_ty) {
                                        Option::Some(inst_row) => {
                                            for ii in 0usize..inst_row.atoms.len() {
                                                let ia = inst_row.atoms[ii].clone();
                                                let added = item_rows.update(u, |r| r.insert(ia));
                                                if added {
                                                    grew = true;
                                                }
                                            }
                                        }
                                        Option::None => {
                                            let added = item_rows.update(u, |r| r.insert(atom.clone()));
                                            if added {
                                                grew = true;
                                            }
                                        }
                                    }
                                }
                                _ => {
                                    let added = item_rows.update(u, |r| r.insert(atom.clone()));
                                    if added {
                                        grew = true;
                                    }
                                }
                            }
                        }
                    }
                }
                if grew {
                    for ci in 0usize..callers[u].len() {
                        let caller = callers[u][ci];
                        if caller < n && !in_worklist[caller] {
                            in_worklist.update(caller, |b| { *b = true; });
                            worklist.push(caller);
                        }
                    }
                }
            }
            Option::None => break,
        }
    }

    // Record checked `trap` call sites inside non-`trap` callers (`!callee(args).traps()`).
    for u in 0usize..n
        invariant item_rows.len() == n
    {
        let caller_allows_trap = caller_infers_trap(hir, u) || item_rows[u].has_trap();
        if !caller_allows_trap {
            for ei in 0usize..call_edges[u].len() {
                let (callee_id, call_expr) = call_edges[u][ei];
                let v = callee_id.index() as usize;
                if v < n && item_rows[v].has_trap() {
                    let span = if (call_expr.index() as usize) < hir.exprs.len() {
                        hir.expr(call_expr).span.copy()
                    } else {
                        hir.items[u].span.copy()
                    };
                    let lbl = hir.make_ob_label(
                        hir.items[u].id,
                        Option::None,
                        ObKind::SpecWf,
                        Option::None,
                        String::from_str("no_trap"),
                    );
                    checked_trap_calls.push(CheckedTrapCall {
                        caller: hir.items[u].id,
                        callee: callee_id,
                        call_expr,
                        label: lbl,
                        span,
                    });
                }
            }
        }
    }

    // Canonicalize every item row and store inferred rows for unpinned private functions into `hir`.
    for i in 0usize..n
        invariant item_rows.len() == n
    {
        item_rows.update(i, |r| {
            r.canonicalize_partiality_tail();
        });
        let should_store_inferred = !hir.items[i].vis.is_module_visible()
            && !item_rows[i].pinned_empty
            && match &hir.items[i].kind {
                HirItemKind::Fn { row, parent_impl: Option::None, .. } => {
                    (row.index() as usize) < hir.rows.len() && hir.row(*row).written_span.is_none()
                }
                _ => false,
            };
        if should_store_inferred {
            let mut stored_atoms: Vec<EffectAtom> = Vec::with_capacity(item_rows[i].atoms.len());
            for ai in 0usize..item_rows[i].atoms.len() {
                stored_atoms.push(item_rows[i].atoms[ai].clone());
            }
            let new_row_id = hir.alloc_canonical_row(HirEffectRow {
                atoms: stored_atoms,
                explicit_empty: false,
                written_span: Option::None,
                is_inferred: true,
            });
            hir.items.update(i, |it| {
                match &mut it.kind {
                    HirItemKind::Fn { row, .. } => {
                        *row = new_row_id;
                    }
                    _ => {}
                }
            });
        }
    }

    // A cycle that its measures end, with no `div`, is checked by walking all its functions.
    for k in 0usize..measured.len()
        invariant item_rows.len() == n
    {
        let comp = &sccs[measured[k]];
        let mut div = false;
        let mut has_measure = false;
        for mi in 0usize..comp.len() {
            if item_rows[comp[mi]].has_div() { div = true; }
            if item_has_decreases(hir, hir.items[comp[mi]].id) { has_measure = true; }
        }
        if !div && has_measure {
            let mut cycle = Vec::<HirItemId>::with_capacity(comp.len());
            for mi in 0usize..comp.len() { cycle.push(hir.items[comp[mi]].id); }
            hir.measured_cycles.push(cycle);
        }
    }

    EffectsReport {
        item_rows,
        checked_trap_calls,
        implicit_drops,
        fixpoint_iterations,
        error_count: 0usize,
    }
}

/// First-class `no-trap` (`with ()` / `#[no_trap]`) call-cone verification hook:
/// verifies that `root` and every callee in its non-checked call cone carries no `trap` effect.
pub fn verify_no_trap_call_cone(
    hir: &HirArena,
    report: &EffectsReport,
    root: HirItemId,
) -> (ok: bool) with Diag + Alloc + Steps
    requires report.item_rows.len() == hir.items.len()
    requires (root.index() as usize) < hir.items.len()
    ensures true
{
    Steps::tick(1u64);
    let idx = root.index() as usize;
    let it = hir.item(root);
    let mut ok = true;

    let written_has_trap = match &it.kind {
        HirItemKind::Fn { row, .. } | HirItemKind::Law { row, .. } => {
            (row.index() as usize) < hir.rows.len() && hir.row(*row).has_trap()
        }
        _ => false,
    };
    if written_has_trap || report.item_rows[idx].has_trap() {
        Diag::report(make_front_diag(
            FrontDiagCode::RowOutgrowsBoundary,
            DiagSeverity::Error,
            "`#[no_trap]` / `with ()` function cannot carry or reach an unhandled `trap` effect",
            it.span.copy(),
            Option::Some("eliminate explicit `trap(..)` calls or prove every `trap` callee's `ok_if` obligation"),
        ));
        ok = false;
    }
    ok
}

/// Returns `true` iff `eid` contains a `returns` modality (`e returns v`).
fn expr_contains_returns(hir: &HirArena, eid: HirExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let next = fuel - 1u32;
    match &hir.expr(eid).kind {
        HirExprKind::Returns { .. } => true,
        HirExprKind::Quant { body, .. } => expr_contains_returns(hir, *body, next),
        HirExprKind::Binary { lhs, rhs, .. } => {
            expr_contains_returns(hir, *lhs, next) || expr_contains_returns(hir, *rhs, next)
        }
        HirExprKind::Unary { operand, .. } => expr_contains_returns(hir, *operand, next),
        HirExprKind::If { cond, then_branch, else_branch } => {
            expr_contains_returns(hir, *cond, next)
                || expr_contains_returns(hir, *then_branch, next)
                || match else_branch {
                    Option::Some(e) => expr_contains_returns(hir, *e, next),
                    Option::None => false,
                }
        }
        HirExprKind::Block { stmts: _, tail } => match tail {
            Option::Some(t) => expr_contains_returns(hir, *t, next),
            Option::None => false,
        },
        HirExprKind::Cast { expr, .. } | HirExprKind::GhostBlock(expr) => {
            expr_contains_returns(hir, *expr, next)
        }
        _ => false,
    }
}

/// Returns `true` iff any clause in `clauses` uses a `returns` modality.
fn clauses_contain_returns(hir: &HirArena, clauses: &[compiler::front::hir::HirClauseId]) -> bool {
    for i in 0usize..clauses.len() {
        let cid = clauses[i];
        if (cid.index() as usize) < hir.clauses.len() {
            if expr_contains_returns(hir, hir.clause(cid).expr, 32u32) {
                return true;
            }
        }
    }
    false
}

/// Checks whether an atom is allowed in binary entry point `main`'s effect row (`World`, `Alloc`, `div`, `trap`).
fn atom_allowed_in_main(hir: &HirArena, atom: &EffectAtom) -> bool {
    match atom {
        EffectAtom::Div | EffectAtom::Trap => true,
        EffectAtom::Named { effect_id, args: _ } => {
            if (effect_id.index() as usize) < hir.items.len() {
                let nm = &hir.item(*effect_id).name;
                name_last_segment_eq(nm, "World") || name_last_segment_eq(nm, "Alloc")
            } else {
                false
            }
        }
        EffectAtom::RowVar(_) | EffectAtom::AssocEffect { .. } | EffectAtom::DropOf(_) => false,
    }
}

/// Adds the effects `inner` of a closure's body to its maker's `row`. `Fail` stays out, as
/// `catch_fail` discharges it; so do drop effects, which closure bodies do not track.
fn add_closure_effects(hir: &HirArena, closure: HirExprId, inner: &RowSet, row: &mut RowSet) with Alloc {
    for i in 0usize..inner.atoms.len() {
        if handled_by_callee(hir, closure, &inner.atoms[i]) {
            continue;
        }
        let skip = match &inner.atoms[i] {
            EffectAtom::DropOf(_) => true,
            EffectAtom::Named { effect_id, args: _ } => (effect_id.index() as usize) < hir.items.len()
                && name_last_segment_eq(&hir.item(*effect_id).name, "Fail"),
            _ => false,
        };
        if !skip {
            let _ = row.insert(inner.atoms[i].clone());
        }
    }
}

/// Whether the function that closure `closure` is passed to handles `atom` for it.
fn handled_by_callee(hir: &HirArena, closure: HirExprId, atom: &EffectAtom) -> bool {
    let EffectAtom::Named { effect_id, args: _ } = atom else { return false; };
    if (effect_id.index() as usize) >= hir.items.len() {
        return false;
    }
    for i in 0usize..hir.absorbed.len() {
        if hir.absorbed[i].0.index() != closure.index() {
            continue;
        }
        for k in 0usize..hir.absorbed[i].1.len() {
            if name_last_segment_eq(&hir.item(*effect_id).name, hir.absorbed[i].1[k].as_str()) {
                return true;
            }
        }
    }
    false
}

fn is_trait_member(hir: &HirArena, id: HirItemId) -> bool {
    for i in 0usize..hir.items.len() {
        if let HirItemKind::Trait { members, .. } = &hir.items[i].kind {
            for m in 0usize..members.len() {
                if members[m].index() == id.index() {
                    return true;
                }
            }
        }
    }
    false
}

/// `diff` without associated effects. A function with no type parameters has no `T::E` of its
/// own: a generic callee's `E` reaches it only by calls, each of which names what its concrete
/// types define `E` as.
fn without_assoc(hir: &HirArena, diff: &Vec<EffectAtom>) -> Vec<EffectAtom> with Alloc {
    let mut out: Vec<EffectAtom> = Vec::new();
    for i in 0usize..diff.len() {
        let mut assoc = false;
        if let EffectAtom::Named { effect_id, args: _ } = &diff[i] {
            if (effect_id.index() as usize) < hir.items.len() {
                for k in 0usize..hir.assoc_names.len() {
                    if name_last_segment_eq(&hir.item(*effect_id).name, hir.assoc_names[k].as_str()) {
                        assoc = true;
                    }
                }
            }
        }
        if !assoc {
            out.push(diff[i].clone());
        }
    }
    out
}

/// The atoms of `inferred` that `written` does not name. `T::Drop` names the parameter `T`, so
/// it covers a `DropOf` of `T` whichever type node that carries.
fn unwritten_atoms(hir: &HirArena, inferred: &RowSet, written: &RowSet) -> Vec<EffectAtom> with Alloc {
    let diff = inferred.difference(written);
    let mut out: Vec<EffectAtom> = Vec::new();
    for i in 0usize..diff.len() {
        if !drop_of_written(hir, written, &diff[i]) {
            out.push(diff[i].clone());
        }
    }
    out
}

fn drop_of_written(hir: &HirArena, written: &RowSet, atom: &EffectAtom) -> bool {
    let EffectAtom::DropOf(t) = atom else { return false; };
    let Option::Some(HirType::GenericParam(g)) = hir.get_ty(*t) else { return false; };
    for i in 0usize..written.atoms.len() {
        if let EffectAtom::DropOf(w) = &written.atoms[i] {
            if let Option::Some(HirType::GenericParam(h)) = hir.get_ty(*w) {
                if h.eq(g) {
                    return true;
                }
            }
        }
    }
    false
}

/// The boundary diagnostic, naming the effects the row lacks.
fn missing_effects(hir: &HirArena, diff: &Vec<EffectAtom>) -> String with Alloc {
    let mut s = String::from_str("inferred effect row exceeds the declared `with` row by");
    for i in 0usize..diff.len() {
        s.push_str(" ");
        match &diff[i] {
            EffectAtom::Div => s.push_str("div"),
            EffectAtom::Trap => s.push_str("trap"),
            EffectAtom::Named { effect_id, args: _ } => {
                if (effect_id.index() as usize) < hir.items.len() {
                    let comps = hir.item(*effect_id).name.components();
                    if comps.len() > 0usize {
                        if let NameComponent::Str(n) = &comps[comps.len() - 1usize] {
                            s.push_str(n.as_str());
                        }
                    }
                }
            }
            _ => s.push_str("a row variable"),
        }
    }
    s
}

/// Verifies explicit effect rows at every module boundary (`pub` and `pub(crate)` `fn`, `ghost fn`,
/// `law`), trait `impl` narrowing rules, `law` row restrictions, `no-trap` pins, and `main`
/// row constraints.
///
/// Updates `report.error_count` and emits `RowOutgrowsBoundary` when an inferred row exceeds the
/// written boundary row (declaring a superset is permitted).
pub fn check_boundary_rows(
    hir: &HirArena,
    report: &mut EffectsReport,
) -> (ok: bool) with Diag + Alloc + Steps
    requires report.item_rows.len() == hir.items.len()
    ensures report.item_rows.len() == old(report).item_rows.len()
        && (ok <==> (report.error_count == old(report).error_count))
{
    let start_errors = report.error_count;
    let n = hir.items.len();

    for i in 0usize..n
        invariant report.item_rows.len() == n
        invariant report.error_count >= start_errors
    {
        Steps::tick(1u64);
        let it = &hir.items[i];
        match &it.kind {
            HirItemKind::Fn { row, .. } => {
                if (row.index() as usize) < hir.rows.len() {
                    let written = RowSet::from_hir(hir, *row);
                    let hr = hir.row(*row);
                    let has_no_trap = item_has_no_trap_pin(hir, it.id);
                    if has_no_trap && !verify_no_trap_call_cone(hir, report, it.id) {
                        report.error_count += 1usize;
                    }
                    let must_check_boundary = it.vis.is_module_visible()
                        || written.pinned_empty
                        || hr.written_span.is_some();
                    if must_check_boundary {
                        let mut diff = unwritten_atoms(hir, &report.item_rows[i], &written);
                        if it.generics.len() == 0usize && !is_trait_member(hir, it.id) {
                            diff = without_assoc(hir, &diff);
                        }
                        if diff.len() > 0usize {
                            let mut has_undeclared_div = false;
                            for di in 0usize..diff.len() {
                                if diff[di].eq(&EffectAtom::Div) {
                                    has_undeclared_div = true;
                                    break;
                                }
                            }
                            if has_undeclared_div {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::UndeclaredDiv,
                                    DiagSeverity::Error,
                                    "function may diverge (`div`), which must be declared explicitly at this boundary",
                                    it.span.copy(),
                                    Option::Some("add `div` to the `with` row or supply a `decreases` measure"),
                                ));
                            } else {
                                let why = missing_effects(hir, &diff);
                                Diag::report(make_front_diag(
                                    FrontDiagCode::RowOutgrowsBoundary,
                                    DiagSeverity::Error,
                                    why.as_str(),
                                    it.span.copy(),
                                    Option::Some("add the missing effects to the item's `with` clause"),
                                ));
                            }
                            report.error_count += 1usize;
                        }
                    }

                    // Trait `impl` narrowing: `lower_hir`, which sees the trait's row, names the
                    // methods that declare `div` or `trap` beyond it.
                    let mut over = false;
                    for oi in 0usize..hir.row_overreach.len() {
                        if hir.row_overreach[oi].index() == it.id.index() {
                            over = true;
                        }
                    }
                    if hir.certifying {
                        for oi in 0usize..hir.row_unseen.len() {
                            if hir.row_unseen[oi].index() == it.id.index() {
                                over = true;
                            }
                        }
                    }
                    if over {
                        Diag::report(make_front_diag(
                            FrontDiagCode::RowOutgrowsBoundary,
                            DiagSeverity::Error,
                            "trait `impl` method declares effects beyond the trait method's row",
                            it.span.copy(),
                            Option::Some("declare `div` / `trap` on the trait method, or remove it here"),
                        ));
                        report.error_count += 1usize;
                    }

                    // `main` row validation: only `World`, `Alloc`, `div`, `trap` permitted.
                    match hir.main_item {
                        Option::Some(mid) => {
                            if mid.eq(&it.id) {
                                for ai in 0usize..written.atoms.len() {
                                    if !atom_allowed_in_main(hir, &written.atoms[ai]) {
                                        Diag::report(make_front_diag(
                                            FrontDiagCode::RowOutgrowsBoundary,
                                            DiagSeverity::Error,
                                            "`main` may only declare `World`, `Alloc`, `div`, and `trap` in its effect row",
                                            it.span.copy(),
                                            Option::Some("handle user effects inside `main` with `handle .. with { .. }`"),
                                        ));
                                        report.error_count += 1usize;
                                        break;
                                    }
                                }
                            }
                        }
                        Option::None => {}
                    }
                }
            }
            HirItemKind::Law { row, clauses, body, .. } => {
                if (row.index() as usize) < hir.rows.len() {
                    let written = RowSet::from_hir(hir, *row);
                    let mut law_bad = false;
                    let has_returns_spec = clauses_contain_returns(hir, clauses.as_slice());
                    if written.has_div() || report.item_rows[i].has_div() {
                        Diag::report(make_front_diag(
                            FrontDiagCode::UndeclaredDiv,
                            DiagSeverity::Error,
                            "`law` items must terminate and cannot carry `div`",
                            it.span.copy(),
                            Option::Some("supply a `decreases` measure on the `law`"),
                        ));
                        law_bad = true;
                    }
                    let body_executes_trap = body.is_some() && report.item_rows[i].has_trap();
                    if body_executes_trap || ((written.has_trap() || report.item_rows[i].has_trap()) && !has_returns_spec) {
                        Diag::report(make_front_diag(
                            FrontDiagCode::RowOutgrowsBoundary,
                            DiagSeverity::Error,
                            "`law` items cannot carry `trap` in their effect row",
                            it.span.copy(),
                            Option::Some("remove `trap` from the `law` signature"),
                        ));
                        law_bad = true;
                    }
                    for ai in 0usize..written.atoms.len() {
                        if atom_is_ctl_effect(hir, &written.atoms[ai]) {
                            Diag::report(make_front_diag(
                                FrontDiagCode::RowOutgrowsBoundary,
                                DiagSeverity::Error,
                                "`law` items cannot carry unhandled `ctl` effects (only tail-resumptive effects are allowed)",
                                it.span.copy(),
                                Option::Some("handle the `ctl` effect inside the law body"),
                            ));
                            law_bad = true;
                            break;
                        }
                    }
                    if !law_bad && it.vis.is_module_visible() && unwritten_atoms(hir, &report.item_rows[i], &written).len() > 0usize {
                        Diag::report(make_front_diag(
                            FrontDiagCode::RowOutgrowsBoundary,
                            DiagSeverity::Error,
                            "inferred effects of `law` exceed its declared `with` row",
                            it.span.copy(),
                            Option::Some("list all tail-resumptive effects used by the `law` in `with`"),
                        ));
                        law_bad = true;
                    }
                    if law_bad {
                        report.error_count += 1usize;
                    }
                }
            }
            HirItemKind::Impl { assoc_effect_bindings, .. } => {
                for bi in 0usize..assoc_effect_bindings.len() {
                    let (_, brow) = &assoc_effect_bindings[bi];
                    if (brow.index() as usize) < hir.rows.len() {
                        let rs = RowSet::from_hir(hir, *brow);
                        if !check_row_var_instantiation(&rs, it.span.copy()) {
                            report.error_count += 1usize;
                        }
                    }
                }
            }
            _ => {}
        }
    }

    report.error_count == start_errors
}

/// Top-level entry point for the front-end effect checker: validates effect declarations, resolves
/// `?` sites, checks handlers and `exits`, runs unbounded private-item inference, and enforces
/// module-boundary written rows.
pub fn check_crate_effects(
    hir: &mut HirArena,
) -> (report: EffectsReport) with Diag + Alloc + Steps + div
    ensures report.item_rows.len() == hir.items.len()
{
    let mut pre_errors = 0usize;

    // 1. Validate every `effect` declaration and every item's `exits` clauses.
    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let item_id = hir.items[i].id;
        match &hir.items[i].kind {
            HirItemKind::Effect { ops, .. } => {
                let sum = check_effect_decl(hir, item_id);
                pre_errors += sum.error_count;
                for oi in 0usize..ops.len() {
                    if !check_exits_clauses(hir, item_id, ops[oi].clauses.as_slice()) {
                        pre_errors += 1usize;
                    }
                }
            }
            HirItemKind::Fn { clauses, .. } => {
                if !check_exits_clauses(hir, item_id, clauses.as_slice()) {
                    pre_errors += 1usize;
                }
            }
            _ => {}
        }
    }

    // 2. Validate every `handle` expression and `TryOp` site across all expressions.
    for ei in 0usize..hir.exprs.len() {
        Steps::tick(1u64);
        let expr_id = hir.exprs[ei].id;
        match &hir.exprs[ei].kind {
            HirExprKind::Handle { scrutinee, .. } => {
                let mut scr_row = RowSet::empty(false);
                collect_expr_direct_effects(hir, *scrutinee, &mut scr_row);
                let hres = check_handle_expr(hir, expr_id, &scr_row);
                if !hres.ok {
                    pre_errors += 1usize;
                }
            }
            HirExprKind::TryOp { lower: TryLowerKind::Error, .. } => {
                pre_errors += 1usize;
            }
            HirExprKind::Closure { clauses, .. } => {
                // Validate closure `exits` clauses (finding an owner item if available).
                if hir.items.len() > 0usize {
                    if !check_exits_clauses(hir, hir.items[0usize].id, clauses.as_slice()) {
                        pre_errors += 1usize;
                    }
                }
            }
            _ => {}
        }
    }

    // A call whose callee row is not known may do anything, so a certified unit has none.
    if hir.certifying && !hir.defer_unknown {
        for i in 0usize..hir.unknown_callees.len() {
            let call = hir.unknown_callees[i];
            if (call.index() as usize) >= hir.exprs.len() { continue; }
            Diag::report(make_front_diag(
                FrontDiagCode::RowOutgrowsBoundary,
                DiagSeverity::Error,
                "the effects of a called function are not known here",
                hir.expr(call).span.copy(),
                Option::Some("call a function whose declaration and effect row the check can find"),
            ));
            pre_errors += 1usize;
        }
    }

    // 3. Unbounded worklist private-item row inference.
    let mut report = infer_private_rows(hir);
    report.error_count += pre_errors;

    // 4. Module-boundary, `no-trap`, trait-impl, `law`, and `main` row verification.
    let _ = check_boundary_rows(hir, &mut report);
    report
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Effect row subset is reflexive.
#[simp]
pub law row_subset_refl(r: Seq<EffectAtom>)
    ensures row_subset_spec(r, r)
    by crush([row_subset_spec, row_contains_spec]);

/// Effect row subset is transitive.
pub law row_subset_trans(a: Seq<EffectAtom>, b: Seq<EffectAtom>, c: Seq<EffectAtom>)
    requires row_subset_spec(a, b) && row_subset_spec(b, c)
    ensures row_subset_spec(a, c)
    by crush([row_subset_spec, row_contains_spec]);

/// Every valid `law` row is also safe as a row-variable instantiation (contains neither `div` nor `trap`).
pub law law_row_is_row_var_safe(
    row: Seq<EffectAtom>,
    is_ctl_atom: ghost fn(EffectAtom) -> bool,
)
    requires law_row_valid_spec(row, is_ctl_atom)
    ensures atoms_row_var_safe(row)
    by crush([law_row_valid_spec, atoms_row_var_safe]);

/// Pairing a `Try`-implementing exec return type with `ghost` tuple results always produces
/// `TryLowerKind::Error` (`error[try-ghost-result]`).
pub law try_ghost_result_rejected(ctx: &InnermostFnRet)
    requires ctx.exec_ret_ty.is_some() && ctx.implements_try && ctx.has_ghost_results
    ensures try_lower_spec(ctx) == TryLowerKind::Error
    by crush([try_lower_spec]);

/// An unconstrained closure return type (`exec_ret_ty.is_none()`) cannot resolve `?`.
pub law try_unconstrained_closure_rejected(ctx: &InnermostFnRet)
    requires ctx.exec_ret_ty.is_none()
    ensures try_lower_spec(ctx) == TryLowerKind::Error
    by crush([try_lower_spec]);

/// A non-`Try` innermost exec return type lowers `?` to `PerformFail` carrying the operand residual.
pub law try_non_try_performs_fail(ctx: &InnermostFnRet)
    requires ctx.exec_ret_ty.is_some() && !ctx.implements_try
    ensures try_lower_spec(ctx) == (TryLowerKind::PerformFail { residual_ty: ctx.operand_residual_ty })
    by crush([try_lower_spec]);
