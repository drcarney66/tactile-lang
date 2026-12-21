//! Decision-tree pattern compilation to closed Core₀ blocks (`compiler/elab/patterns.tl`).
//!
//! Compiles HIR pattern matching (`match`, `if let`, `let P = e else { B }`, `while let`,
//! function/closure/handler parameter patterns, `or`-patterns, guards, slice patterns, `@`
//! subpatterns, struct/tuple/variant destructuring) into compact closed-block Core₀ decision
//! trees:
//! - Uses `CoreOp::Tag` + `Term::Switch` (with strictly sorted `Tree<u64, Edge<CoreDX>>`) for
//!   multi-variant enums and integer/char literals, and `Term::Branch` for `bool` and guards.
//! - Uses `CoreOp::Get(i)` on non-linear aggregates and **`CoreOp::Take(i)`** on linear
//!   aggregates (`pcb::blk::wf` forbids `Get` on linear aggregates).
//! - Uses `CoreOp::Len`, `CoreOp::Index`, and `CoreOp::SubSlice` for slice patterns
//!   `[prefix.., rest, ..suffix]`.
//! - Shares arm join blocks across `Or`-pattern alternatives so arm bodies are never duplicated.

use crate::core_build::{bound_value, BlockEnv, BlockId, CoreFunBuilder, CoreOpndX, LocalSlot};
use crate::resolve_ops::{hir_type_to_operand_ty, resolve_hir_binop, resolve_hir_unop, tag_structural_op};
use compiler::front::hir::{
    HirArena, HirBinOp, HirExprId, HirExprKind, HirItemId, HirItemKind, HirLocalId, HirMatchArm,
    HirMode, HirPatId, HirPatKind, HirTyId, HirType, HirVariantId, Linearity,
};
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use ir::dialect::{
    Bin, CmpRel, CoreDX, CoreOp, Sg, TrapKind, Tree, TyIx, TyShape, Val, W, tree_entries_sorted,
};
use ir::fun::{Edge, Opnd, Term};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- Field Extraction & Decision-Tree Specifications ------------------------------------------------

/// Normative aggregate field-extraction operation rule:
/// extracting field `idx` from a linear aggregate MUST emit `CoreOp::Take(idx)` (returning
/// `(field_val, residual_agg)`), whereas non-linear aggregates emit `CoreOp::Get(idx)`.
pub open(pub) ghost fn field_extract_op_spec(is_linear: bool, field_idx: u32) -> CoreOp {
    if is_linear {
        CoreOp::Take(field_idx)
    } else {
        CoreOp::Get(field_idx)
    }
}

/// Executable mirror of `field_extract_op_spec`.
pub open(pub) fn field_extract_op(is_linear: bool, field_idx: u32) -> (op: CoreOp)
    ensures op == field_extract_op_spec(is_linear, field_idx)
{
    if is_linear {
        CoreOp::Take(field_idx)
    } else {
        CoreOp::Get(field_idx)
    }
}

/// Access path from a root scrutinee operand to a nested sub-value tested or bound by a pattern.
pub enum PatAccessStep {
    /// Non-linear or linear struct/tuple/variant field index.
    Field { index: u32, is_linear: bool },
    /// Variant payload field after switching on discriminant tag `variant_tag`.
    VariantField { variant_tag: u64, field_index: u32, is_linear: bool },
    /// Fixed-offset slice element from start (`0..prefix.len()`).
    SlicePrefixElem(u32),
    /// Fixed-offset slice element from end (`len - 1 - rev_index`).
    SliceSuffixElem(u32),
    /// Sub-slice rest `[prefix_len .. len - suffix_len]`.
    SliceRest { prefix_len: u32, suffix_len: u32 },
    /// Dereference of a shared `&T` pattern (`HirPatKind::Ref`).
    Deref,
}

impl Copy for PatAccessStep {
    open(pub) fn copy(&self) -> (r: PatAccessStep)
        ensures r == *self
    {
        match self {
            PatAccessStep::Field { index, is_linear } => PatAccessStep::Field {
                index: *index,
                is_linear: *is_linear,
            },
            PatAccessStep::VariantField { variant_tag, field_index, is_linear } => {
                PatAccessStep::VariantField {
                    variant_tag: *variant_tag,
                    field_index: *field_index,
                    is_linear: *is_linear,
                }
            }
            PatAccessStep::SlicePrefixElem(i) => PatAccessStep::SlicePrefixElem(*i),
            PatAccessStep::SliceSuffixElem(i) => PatAccessStep::SliceSuffixElem(*i),
            PatAccessStep::SliceRest { prefix_len, suffix_len } => PatAccessStep::SliceRest {
                prefix_len: *prefix_len,
                suffix_len: *suffix_len,
            },
            PatAccessStep::Deref => PatAccessStep::Deref,
        }
    }
}

impl Clone for PatAccessStep {
    open(pub) fn clone(&self) -> (c: PatAccessStep)
        ensures c == *self
    {
        self.copy()
    }
}

/// One column in a pattern matrix identifying a scrutinee sub-occurrence to specialize on.
pub struct PatOccurrence {
    /// Root column index in the original `match` scrutinee tuple.
    pub root_col: u32,
    /// Projection steps from the root scrutinee to this sub-value.
    pub path: Vec<PatAccessStep>,
    /// Core₀ slot type of the projected sub-value.
    pub ty: TyIx,
}

impl Drop for PatOccurrence {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PatOccurrence { root_col: _, path, ty: _ } = self;
        let _ = path;
    }
}

/// Single local variable binding captured when a pattern row succeeds.
pub struct PatBinding {
    /// Bound HIR local variable.
    pub local: HirLocalId,
    /// Occurrence path of the bound value.
    pub occ: PatOccurrence,
    /// True if bound as `mut`.
    pub is_mut: bool,
}

impl Drop for PatBinding {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PatBinding { local: _, occ, is_mut: _ } = self;
        let _ = occ;
    }
}

/// One row of a Maranget-style pattern compilation matrix (`cols.len() == matrix.occurrences.len()`).
pub struct PatRow {
    /// Pattern nodes aligned positionally with the matrix's active columns.
    pub pats: Vec<HirPatId>,
    /// Optional `if guard` expression attached to this arm.
    pub guard: Option<HirExprId>,
    /// Target arm index (`0..arms.len()`) executed when this row matches.
    pub arm_index: usize,
    /// Bindings accumulated along already-specialized columns.
    pub bindings: Vec<PatBinding>,
}

impl Drop for PatRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PatRow { pats, guard: _, arm_index: _, bindings } = self;
        let _ = (pats, bindings);
    }
}

/// Active pattern matrix specialized recursively into a `DecisionTree`.
pub struct PatMatrix {
    /// Scrutinee sub-occurrences corresponding 1-to-1 with each column of every `PatRow`.
    pub occurrences: Vec<PatOccurrence>,
    /// Ordered candidate rows (`Or`-patterns already expanded into rows sharing `arm_index`).
    pub rows: Vec<PatRow>,
}

impl Drop for PatMatrix {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PatMatrix { occurrences, rows } = self;
        let _ = (occurrences, rows);
    }
}

/// Discriminant test kind performed at an internal `DecisionTree::Switch` node.
pub enum SwitchKind {
    /// Enum variant tag switch (`CoreOp::Tag` + `Term::Switch`).
    EnumTag { enum_item: HirItemId, variant_count: usize },
    /// Boolean split (`Term::Branch`).
    Bool,
    /// Integer literal switch (`Term::Switch` on `u64` bit pattern).
    IntLit { is_signed: bool },
    /// Unicode scalar `char` literal switch (`Term::Switch` on `u32 as u64`).
    CharLit,
    /// Slice length check (`CoreOp::Len` compared with `==` or `>=` for `..` rest patterns).
    SliceLen { exact: bool },
}

impl Copy for SwitchKind {
    open(pub) fn copy(&self) -> (r: SwitchKind)
        ensures r == *self
    {
        match self {
            SwitchKind::EnumTag { enum_item, variant_count } => SwitchKind::EnumTag {
                enum_item: *enum_item,
                variant_count: *variant_count,
            },
            SwitchKind::Bool => SwitchKind::Bool,
            SwitchKind::IntLit { is_signed } => SwitchKind::IntLit { is_signed: *is_signed },
            SwitchKind::CharLit => SwitchKind::CharLit,
            SwitchKind::SliceLen { exact } => SwitchKind::SliceLen { exact: *exact },
        }
    }
}

impl Clone for SwitchKind {
    open(pub) fn clone(&self) -> (c: SwitchKind)
        ensures c == *self
    {
        self.copy()
    }
}

/// Compiled decision tree lowered directly into closed Core₀ basic blocks.
pub enum DecisionTree {
    /// Unconditional match jumping to shared arm block `arm_index` with `bindings`.
    Leaf {
        arm_index: usize,
        bindings: Vec<PatBinding>,
    },
    /// Guard test: evaluates `guard` under `bindings`; jumps to `arm_index` if `true`, else
    /// falls back to `on_false`.
    Guard {
        arm_index: usize,
        bindings: Vec<PatBinding>,
        guard: HirExprId,
        on_false: Box<DecisionTree>,
    },
    /// Multi-way or boolean branch on `occ` with sorted `(key, subtree)` cases and optional default.
    Switch {
        occ: PatOccurrence,
        kind: SwitchKind,
        cases: Vec<(u64, DecisionTree)>,
        default: Option<Box<DecisionTree>>,
    },
    /// Unreachable failure leaf (only emitted for refuted exhaustiveness or `let .. else` fallback).
    Fail,
}

impl Drop for DecisionTree {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            DecisionTree::Leaf { arm_index: _, bindings } => {
                let _ = bindings;
            }
            DecisionTree::Guard { arm_index: _, bindings, guard: _, on_false } => {
                let _ = (bindings, on_false);
            }
            DecisionTree::Switch { occ, kind: _, cases, default } => {
                let _ = (occ, cases, default);
            }
            DecisionTree::Fail => {}
        }
    }
}

/// Ghost predicate: `tree` contains zero reachable `DecisionTree::Fail` leaves (exhaustive match).
pub open(pub) ghost fn decision_tree_exhaustive_spec(tree: DecisionTree) -> Prop
    decreases tree
{
    match tree {
        DecisionTree::Fail => false,
        DecisionTree::Leaf { .. } => true,
        DecisionTree::Guard { on_false, .. } => decision_tree_exhaustive_spec(on_false.view()),
        DecisionTree::Switch { cases, default, .. } => (
            forall i: Nat {
                i < cases.view().len() ==> decision_tree_exhaustive_spec(cases.view().index_at(i).1)
            }
        ) && match default {
            Option::Some(d) => decision_tree_exhaustive_spec(d.view()),
            Option::None => true,
        },
    }
}

/// Ghost predicate: switch case keys in `cases` are strictly ascending (matching `Tree<u64, Edge>`).
pub open(pub) ghost fn switch_cases_sorted_spec(cases: Seq<(u64, DecisionTree)>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < cases.len()) ==> cases.index_at(i).0 < cases.index_at(j).0
    }
}

// ---- Pattern Compilation Helpers --------------------------------------------------------------------

/// Clones a `PatOccurrence` including its projection path.
fn clone_pat_occ(occ: &PatOccurrence) -> (c: PatOccurrence) with Alloc
    ensures c.root_col == occ.root_col && c.ty == occ.ty
{
    let mut path: Vec<PatAccessStep> = Vec::with_capacity(occ.path.len());
    for i in 0usize..occ.path.len()
        invariant path.len() == i
    {
        path.push(occ.path[i].copy());
    }
    PatOccurrence { root_col: occ.root_col, path, ty: occ.ty }
}

/// Appends one projection step `step` to a cloned `PatOccurrence` with projected type `next_ty`.
fn extend_pat_occ(occ: &PatOccurrence, step: PatAccessStep, next_ty: TyIx) -> (c: PatOccurrence) with Alloc
    ensures c.root_col == occ.root_col && c.ty == next_ty
{
    let mut path: Vec<PatAccessStep> = Vec::with_capacity(occ.path.len() + 1usize);
    for i in 0usize..occ.path.len()
        invariant path.len() == i
    {
        path.push(occ.path[i].copy());
    }
    path.push(step);
    PatOccurrence { root_col: occ.root_col, path, ty: next_ty }
}

/// Clones a `PatBinding`.
fn clone_pat_binding(b: &PatBinding) -> (c: PatBinding) with Alloc
    ensures c.local == b.local && c.is_mut == b.is_mut
{
    PatBinding {
        local: b.local,
        occ: clone_pat_occ(&b.occ),
        is_mut: b.is_mut,
    }
}

/// Clones a slice of `PatBinding`s.
fn clone_pat_bindings(bs: &[PatBinding]) -> (out: Vec<PatBinding>) with Alloc
    ensures out.len() == bs.len()
{
    let mut out: Vec<PatBinding> = Vec::with_capacity(bs.len());
    for i in 0usize..bs.len()
        invariant out.len() == i
    {
        out.push(clone_pat_binding(&bs[i]));
    }
    out
}

/// Clones a `PatRow`.
fn clone_pat_row(row: &PatRow) -> (c: PatRow) with Alloc
    ensures c.pats.len() == row.pats.len() && c.arm_index == row.arm_index
{
    let mut pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len());
    for i in 0usize..row.pats.len()
        invariant pats.len() == i
    {
        pats.push(row.pats[i]);
    }
    PatRow {
        pats,
        guard: row.guard.copy(),
        arm_index: row.arm_index,
        bindings: clone_pat_bindings(row.bindings.as_slice()),
    }
}

/// Emits a pattern-compilation diagnostic via `Diag::report`.
fn report_pat_diag(code: &str, msg: &str, span: SourceSpan) with Diag + Alloc {
    Diag::report(Diagnostic {
        code: String::from_str(code),
        severity: DiagSeverity::Error,
        message: String::from_str(msg),
        span: Option::Some(span),
        obligation: Option::None,
        help: Option::None,
    });
}

/// Determines whether an HIR type is a linear aggregate (`linear struct`, `linear enum`, or tuple
/// containing a linear component).
fn hir_ty_is_linear_agg(hir: &HirArena, ty_id: HirTyId, fuel: usize) -> bool
    decreases fuel
{
    if fuel == 0usize {
        return false;
    }
    match hir.get_ty(ty_id) {
        Option::None => false,
        Option::Some(ty) => match ty {
            HirType::Adt { item, args: _ } => match hir.get_item(*item) {
                Option::Some(it) => match &it.kind {
                    HirItemKind::Struct { is_linear, .. } => *is_linear,
                    HirItemKind::Enum { is_linear, .. } => *is_linear,
                    _ => false,
                },
                Option::None => false,
            },
            HirType::Tuple(elems) => {
                for i in 0usize..elems.len() {
                    if hir_ty_is_linear_agg(hir, elems[i], fuel - 1usize) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        },
    }
}

/// Returns whether slot type `ty` is linear inside `builder.ty_builder`.
fn builder_ty_is_linear(builder: &CoreFunBuilder, ty: TyIx) -> bool {
    if (ty.index() as usize) < builder.ty_builder.types.len() {
        builder.ty_builder.is_linear(ty)
    } else {
        false
    }
}

/// Looks up field `field_idx`'s `TyIx` from `agg_ty` in `builder.ty_builder.types`, defaulting to `agg_ty`.
fn lookup_agg_field_ty(builder: &CoreFunBuilder, agg_ty: TyIx, field_idx: u32) -> TyIx {
    match builder.ty_builder.types.get(agg_ty.index() as usize) {
        Option::Some(TyShape::Agg(fields)) => match fields.get(field_idx as usize) {
            Option::Some(f_ty) => *f_ty,
            Option::None => agg_ty,
        },
        Option::Some(TyShape::Arr(elem_ty, _)) => *elem_ty,
        Option::Some(TyShape::Slice(elem_ty)) => *elem_ty,
        _ => agg_ty,
    }
}

/// Finds the 0-based discriminant tag of `variant_id` inside enum item `enum_item`.
fn enum_variant_tag(hir: &HirArena, enum_item: HirItemId, variant_id: HirVariantId) -> (tag: u64, total: usize) {
    match hir.get_item(enum_item) {
        Option::Some(it) => match &it.kind {
            HirItemKind::Enum { variants, .. } => {
                for i in 0usize..variants.len() {
                    if variants[i] == variant_id {
                        return (u64::truncate(i), variants.len());
                    }
                }
                (variant_id.index() as u64, variants.len())
            }
            _ => (variant_id.index() as u64, 1usize),
        },
        Option::None => (variant_id.index() as u64, 1usize),
    }
}

/// Checks whether a pattern matches unconditionally without inspecting a discriminant.
fn pat_is_wildcard_like(hir: &HirArena, pat_id: HirPatId, fuel: usize) -> bool
    decreases fuel
{
    if fuel == 0usize {
        return true;
    }
    match hir.get_pat(pat_id) {
        Option::None => true,
        Option::Some(pat) => match &pat.kind {
            HirPatKind::Wild | HirPatKind::Error => true,
            HirPatKind::Binding { subpat, .. } => match *subpat {
                Option::None => true,
                Option::Some(sub) => pat_is_wildcard_like(hir, sub, fuel - 1usize),
            },
            HirPatKind::Or(alts) => {
                for i in 0usize..alts.len() {
                    if pat_is_wildcard_like(hir, alts[i], fuel - 1usize) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        },
    }
}

/// Checks whether `pat_id` is an `Or` pattern (directly or wrapped in a `Binding`).
fn pat_has_top_or(hir: &HirArena, pat_id: HirPatId, fuel: usize) -> bool
    decreases fuel
{
    if fuel == 0usize {
        return false;
    }
    match hir.get_pat(pat_id) {
        Option::None => false,
        Option::Some(pat) => match &pat.kind {
            HirPatKind::Or(_) => true,
            HirPatKind::Binding { subpat: Option::Some(sub), .. } => {
                pat_has_top_or(hir, *sub, fuel - 1usize)
            }
            _ => false,
        },
    }
}

/// Strips outer `@` bindings from `pat_id`, recording each binding on `occ` into `bindings`,
/// and returning the inner pattern ID.
fn peel_bindings(
    hir: &HirArena,
    pat_id: HirPatId,
    occ: &PatOccurrence,
    bindings: &mut Vec<PatBinding>,
    fuel: usize,
) -> HirPatId with Alloc
    decreases fuel
{
    if fuel == 0usize {
        return pat_id;
    }
    match hir.get_pat(pat_id) {
        Option::None => pat_id,
        Option::Some(pat) => match &pat.kind {
            HirPatKind::Binding { local, is_mut, is_ghost: _, subpat } => {
                bindings.push(PatBinding {
                    local: *local,
                    occ: clone_pat_occ(occ),
                    is_mut: *is_mut,
                });
                match *subpat {
                    Option::Some(sub) => peel_bindings(hir, sub, occ, bindings, fuel - 1usize),
                    Option::None => pat_id,
                }
            }
            _ => pat_id,
        },
    }
}

/// Expands `Or`-patterns in column `col_idx` across `rows`, preserving each row's `arm_index`
/// so arm bodies are shared rather than duplicated.
fn expand_or_in_column(
    hir: &HirArena,
    rows: &Vec<PatRow>,
    occ: &PatOccurrence,
    col_idx: usize,
) -> (out: Vec<PatRow>) with Alloc
    ensures true
{
    let mut out: Vec<PatRow> = Vec::with_capacity(rows.len());
    for r in 0usize..rows.len() {
        let row = &rows[r];
        if col_idx >= row.pats.len() {
            out.push(clone_pat_row(row));
            continue;
        }
        let mut base_bindings = clone_pat_bindings(row.bindings.as_slice());
        let inner_pat = peel_bindings(hir, row.pats[col_idx], occ, &mut base_bindings, 16usize);
        match hir.get_pat(inner_pat) {
            Option::Some(p) => match &p.kind {
                HirPatKind::Or(alts) => {
                    for a in 0usize..alts.len() {
                        let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len());
                        for c in 0usize..row.pats.len() {
                            if c == col_idx {
                                new_pats.push(alts[a]);
                            } else {
                                new_pats.push(row.pats[c]);
                            }
                        }
                        out.push(PatRow {
                            pats: new_pats,
                            guard: row.guard.copy(),
                            arm_index: row.arm_index,
                            bindings: clone_pat_bindings(base_bindings.as_slice()),
                        });
                    }
                }
                _ => {
                    let mut cloned = clone_pat_row(row);
                    cloned.bindings = base_bindings;
                    cloned.pats.update(col_idx, |slot| {
                        *slot = inner_pat;
                    });
                    out.push(cloned);
                }
            },
            Option::None => {
                out.push(clone_pat_row(row));
            }
        }
    }
    out
}

/// Inserts `key` into a strictly ascending `Vec<u64>` without duplicates.
fn insert_sorted_u64(keys: &mut Vec<u64>, key: u64) with Alloc {
    let mut pos: usize = 0usize;
    while pos < keys.len()
        invariant pos <= keys.len()
        decreases keys.len() - pos
    {
        if keys[pos] == key {
            return;
        }
        if keys[pos] > key {
            break;
        }
        pos += 1usize;
    }
    keys.insert(pos, key);
}

/// Maranget column-selection heuristic: prefers the leftmost column whose row 0 is non-wildcard
/// (a "necessary" column), breaking ties by maximizing non-wildcard constructors in the column.
fn select_branch_column(hir: &HirArena, matrix: &PatMatrix) -> Option<usize> {
    if matrix.rows.len() == 0usize || matrix.occurrences.len() == 0usize {
        return Option::None;
    }
    let first_row = &matrix.rows[0usize];
    let mut best_col: Option<usize> = Option::None;
    let mut best_score: usize = 0usize;
    for c in 0usize..matrix.occurrences.len() {
        if c >= first_row.pats.len() {
            continue;
        }
        if pat_is_wildcard_like(hir, first_row.pats[c], 16usize) {
            continue;
        }
        let mut score: usize = 0usize;
        for r in 0usize..matrix.rows.len() {
            if c < matrix.rows[r].pats.len()
                && !pat_is_wildcard_like(hir, matrix.rows[r].pats[c], 16usize)
            {
                score += 1usize;
            }
        }
        match best_col {
            Option::None => {
                best_col = Option::Some(c);
                best_score = score;
            }
            Option::Some(_) => {
                if score > best_score {
                    best_col = Option::Some(c);
                    best_score = score;
                }
            }
        }
    }
    best_col
}

/// Builds a dummy wildcard `HirPatId` by reusing the first `Wild` pattern in `hir` or returning `fallback`.
fn find_wild_pat_id(hir: &HirArena, fallback: HirPatId) -> HirPatId {
    for i in 0usize..hir.pats.len() {
        match &hir.pats[i].kind {
            HirPatKind::Wild => return HirPatId(u32::truncate(i)),
            _ => {}
        }
    }
    fallback
}

/// Checks whether a compiled `DecisionTree` contains no `DecisionTree::Fail` leaf.
fn decision_tree_is_exhaustive(tree: &DecisionTree, fuel: usize) -> bool
    decreases fuel
{
    if fuel == 0usize {
        return true;
    }
    match tree {
        DecisionTree::Fail => false,
        DecisionTree::Leaf { .. } => true,
        DecisionTree::Guard { on_false, .. } => {
            decision_tree_is_exhaustive(on_false.as_ref(), fuel - 1usize)
        }
        DecisionTree::Switch { cases, default, .. } => {
            for i in 0usize..cases.len() {
                if !decision_tree_is_exhaustive(&cases[i].1, fuel - 1usize) {
                    return false;
                }
            }
            match default {
                Option::Some(d) => decision_tree_is_exhaustive(d.as_ref(), fuel - 1usize),
                Option::None => true,
            }
        }
    }
}

/// Core Maranget pattern-matrix compiler.
fn compile_matrix(
    hir: &HirArena,
    matrix: PatMatrix,
    wild_id: HirPatId,
    span: SourceSpan,
    fuel: usize,
) -> (tree: DecisionTree) with Diag + Alloc
    decreases fuel
{
    if matrix.rows.len() == 0usize {
        return DecisionTree::Fail;
    }
    if fuel == 0usize {
        return DecisionTree::Leaf {
            arm_index: matrix.rows[0usize].arm_index,
            bindings: clone_pat_bindings(matrix.rows[0usize].bindings.as_slice()),
        };
    }

    match select_branch_column(hir, &matrix) {
        Option::None => {
            // Row 0 is all wildcards/bindings: collect bindings and emit Leaf or Guard.
            let row0 = &matrix.rows[0usize];
            let mut bindings = clone_pat_bindings(row0.bindings.as_slice());
            let cols = if row0.pats.len() < matrix.occurrences.len() {
                row0.pats.len()
            } else {
                matrix.occurrences.len()
            };
            for c in 0usize..cols {
                let _ = peel_bindings(hir, row0.pats[c], &matrix.occurrences[c], &mut bindings, 16usize);
            }
            match row0.guard {
                Option::Some(guard_expr) => {
                    let mut rest_rows: Vec<PatRow> = Vec::with_capacity(matrix.rows.len() - 1usize);
                    for r in 1usize..matrix.rows.len() {
                        rest_rows.push(clone_pat_row(&matrix.rows[r]));
                    }
                    let mut rest_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len());
                    for c in 0usize..matrix.occurrences.len() {
                        rest_occs.push(clone_pat_occ(&matrix.occurrences[c]));
                    }
                    let on_false = compile_matrix(
                        hir,
                        PatMatrix { occurrences: rest_occs, rows: rest_rows },
                        wild_id,
                        span,
                        fuel - 1usize,
                    );
                    DecisionTree::Guard {
                        arm_index: row0.arm_index,
                        bindings,
                        guard: guard_expr,
                        on_false: Box::new(on_false),
                    }
                }
                Option::None => DecisionTree::Leaf {
                    arm_index: row0.arm_index,
                    bindings,
                },
            }
        }
        Option::Some(col_idx) => {
            let col_occ = clone_pat_occ(&matrix.occurrences[col_idx]);
            // Expand `Or` patterns in `col_idx` first so arm join blocks are shared.
            let mut any_or = false;
            for r in 0usize..matrix.rows.len() {
                if col_idx < matrix.rows[r].pats.len()
                    && pat_has_top_or(hir, matrix.rows[r].pats[col_idx], 16usize)
                {
                    any_or = true;
                    break;
                }
            }
            if any_or {
                let expanded_rows = expand_or_in_column(hir, &matrix.rows, &col_occ, col_idx);
                let mut next_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len());
                for c in 0usize..matrix.occurrences.len() {
                    next_occs.push(clone_pat_occ(&matrix.occurrences[c]));
                }
                return compile_matrix(
                    hir,
                    PatMatrix { occurrences: next_occs, rows: expanded_rows },
                    wild_id,
                    span,
                    fuel - 1usize,
                );
            }

            // Peel any top `@` binding on row 0's pattern in `col_idx` to inspect its constructor.
            let mut probe_bindings: Vec<PatBinding> = Vec::new();
            let head_pat_id = peel_bindings(hir, matrix.rows[0usize].pats[col_idx], &col_occ, &mut probe_bindings, 16usize);
            let head_pat = match hir.get_pat(head_pat_id) {
                Option::Some(p) => p,
                Option::None => return DecisionTree::Fail,
            };
            let is_linear_agg = hir_ty_is_linear_agg(hir, head_pat.ty, 8usize);

            match &head_pat.kind {
                // Single-constructor irrefutable destructuring: Tuple, Struct, Ref
                HirPatKind::Tuple(elems) => {
                    let arity = elems.len();
                    let mut next_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len() + arity);
                    for c in 0usize..matrix.occurrences.len() {
                        if c != col_idx {
                            next_occs.push(clone_pat_occ(&matrix.occurrences[c]));
                        }
                    }
                    for f in 0usize..arity {
                        next_occs.push(extend_pat_occ(
                            &col_occ,
                            PatAccessStep::Field { index: u32::truncate(f), is_linear: is_linear_agg },
                            col_occ.ty,
                        ));
                    }
                    let mut next_rows: Vec<PatRow> = Vec::with_capacity(matrix.rows.len());
                    for r in 0usize..matrix.rows.len() {
                        let row = &matrix.rows[r];
                        let mut bds = clone_pat_bindings(row.bindings.as_slice());
                        let p_id = peel_bindings(hir, row.pats[col_idx], &col_occ, &mut bds, 16usize);
                        let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len() + arity);
                        for c in 0usize..row.pats.len() {
                            if c != col_idx {
                                new_pats.push(row.pats[c]);
                            }
                        }
                        match hir.get_pat(p_id) {
                            Option::Some(rp) => match &rp.kind {
                                HirPatKind::Tuple(sub_elems) => {
                                    for f in 0usize..arity {
                                        if f < sub_elems.len() {
                                            new_pats.push(sub_elems[f]);
                                        } else {
                                            new_pats.push(wild_id);
                                        }
                                    }
                                }
                                _ => {
                                    for _f in 0usize..arity {
                                        new_pats.push(wild_id);
                                    }
                                }
                            },
                            Option::None => {
                                for _f in 0usize..arity {
                                    new_pats.push(wild_id);
                                }
                            }
                        }
                        next_rows.push(PatRow {
                            pats: new_pats,
                            guard: row.guard.copy(),
                            arm_index: row.arm_index,
                            bindings: bds,
                        });
                    }
                    compile_matrix(
                        hir,
                        PatMatrix { occurrences: next_occs, rows: next_rows },
                        wild_id,
                        span,
                        fuel - 1usize,
                    )
                }
                HirPatKind::Struct { item: _, fields, has_rest: _ } => {
                    // Collect sorted unique field indices mentioned across rows in `col_idx`.
                    let mut field_indices: Vec<u64> = Vec::new();
                    for i in 0usize..fields.len() {
                        insert_sorted_u64(&mut field_indices, u64::truncate(fields[i].0));
                    }
                    for r in 0usize..matrix.rows.len() {
                        let mut tmp: Vec<PatBinding> = Vec::new();
                        let pid = peel_bindings(hir, matrix.rows[r].pats[col_idx], &col_occ, &mut tmp, 16usize);
                        match hir.get_pat(pid) {
                            Option::Some(rp) => match &rp.kind {
                                HirPatKind::Struct { fields: rf, .. } => {
                                    for j in 0usize..rf.len() {
                                        insert_sorted_u64(&mut field_indices, u64::truncate(rf[j].0));
                                    }
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                    }
                    let arity = field_indices.len();
                    let mut next_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len() + arity);
                    for c in 0usize..matrix.occurrences.len() {
                        if c != col_idx {
                            next_occs.push(clone_pat_occ(&matrix.occurrences[c]));
                        }
                    }
                    for f in 0usize..arity {
                        next_occs.push(extend_pat_occ(
                            &col_occ,
                            PatAccessStep::Field {
                                index: u32::truncate(field_indices[f]),
                                is_linear: is_linear_agg,
                            },
                            col_occ.ty,
                        ));
                    }
                    let mut next_rows: Vec<PatRow> = Vec::with_capacity(matrix.rows.len());
                    for r in 0usize..matrix.rows.len() {
                        let row = &matrix.rows[r];
                        let mut bds = clone_pat_bindings(row.bindings.as_slice());
                        let p_id = peel_bindings(hir, row.pats[col_idx], &col_occ, &mut bds, 16usize);
                        let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len() + arity);
                        for c in 0usize..row.pats.len() {
                            if c != col_idx {
                                new_pats.push(row.pats[c]);
                            }
                        }
                        for f in 0usize..arity {
                            let target_fi = field_indices[f];
                            let mut matched_pat = wild_id;
                            match hir.get_pat(p_id) {
                                Option::Some(rp) => match &rp.kind {
                                    HirPatKind::Struct { fields: rf, .. } => {
                                        for j in 0usize..rf.len() {
                                            if u64::truncate(rf[j].0) == target_fi {
                                                matched_pat = rf[j].1;
                                                break;
                                            }
                                        }
                                    }
                                    _ => {}
                                },
                                Option::None => {}
                            }
                            new_pats.push(matched_pat);
                        }
                        next_rows.push(PatRow {
                            pats: new_pats,
                            guard: row.guard.copy(),
                            arm_index: row.arm_index,
                            bindings: bds,
                        });
                    }
                    compile_matrix(
                        hir,
                        PatMatrix { occurrences: next_occs, rows: next_rows },
                        wild_id,
                        span,
                        fuel - 1usize,
                    )
                }
                HirPatKind::Ref(_) => {
                    let mut next_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len());
                    for c in 0usize..matrix.occurrences.len() {
                        if c == col_idx {
                            next_occs.push(extend_pat_occ(&col_occ, PatAccessStep::Deref, col_occ.ty));
                        } else {
                            next_occs.push(clone_pat_occ(&matrix.occurrences[c]));
                        }
                    }
                    let mut next_rows: Vec<PatRow> = Vec::with_capacity(matrix.rows.len());
                    for r in 0usize..matrix.rows.len() {
                        let row = &matrix.rows[r];
                        let mut bds = clone_pat_bindings(row.bindings.as_slice());
                        let p_id = peel_bindings(hir, row.pats[col_idx], &col_occ, &mut bds, 16usize);
                        let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len());
                        for c in 0usize..row.pats.len() {
                            if c == col_idx {
                                let unwrapped = match hir.get_pat(p_id) {
                                    Option::Some(rp) => match &rp.kind {
                                        HirPatKind::Ref(inner) => *inner,
                                        _ => wild_id,
                                    },
                                    Option::None => wild_id,
                                };
                                new_pats.push(unwrapped);
                            } else {
                                new_pats.push(row.pats[c]);
                            }
                        }
                        next_rows.push(PatRow {
                            pats: new_pats,
                            guard: row.guard.copy(),
                            arm_index: row.arm_index,
                            bindings: bds,
                        });
                    }
                    compile_matrix(
                        hir,
                        PatMatrix { occurrences: next_occs, rows: next_rows },
                        wild_id,
                        span,
                        fuel - 1usize,
                    )
                }
                // Multi-way branching constructors: Variant, LitBool, LitInt, LitChar, Slice
                HirPatKind::Variant { item: enum_item, variant: first_var, fields: _ } => {
                    let (_, variant_count) = enum_variant_tag(hir, *enum_item, *first_var);
                    let mut keys: Vec<u64> = Vec::new();
                    for r in 0usize..matrix.rows.len() {
                        let mut tmp: Vec<PatBinding> = Vec::new();
                        let pid = peel_bindings(hir, matrix.rows[r].pats[col_idx], &col_occ, &mut tmp, 16usize);
                        match hir.get_pat(pid) {
                            Option::Some(rp) => match &rp.kind {
                                HirPatKind::Variant { item: ei, variant: vid, .. } => {
                                    let (tag, _) = enum_variant_tag(hir, *ei, *vid);
                                    insert_sorted_u64(&mut keys, tag);
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                    }

                    let mut cases: Vec<(u64, DecisionTree)> = Vec::with_capacity(keys.len());
                    for ki in 0usize..keys.len() {
                        let tag = keys[ki];
                        // Determine payload arity for this variant tag.
                        let mut payload_arity: usize = 0usize;
                        for r in 0usize..matrix.rows.len() {
                            let mut tmp: Vec<PatBinding> = Vec::new();
                            let pid = peel_bindings(hir, matrix.rows[r].pats[col_idx], &col_occ, &mut tmp, 16usize);
                            match hir.get_pat(pid) {
                                Option::Some(rp) => match &rp.kind {
                                    HirPatKind::Variant { item: ei, variant: vid, fields: vf } => {
                                        let (rtag, _) = enum_variant_tag(hir, *ei, *vid);
                                        if rtag == tag {
                                            payload_arity = vf.len();
                                            break;
                                        }
                                    }
                                    _ => {}
                                },
                                Option::None => {}
                            }
                        }

                        let mut sub_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len() + payload_arity);
                        for c in 0usize..matrix.occurrences.len() {
                            if c != col_idx {
                                sub_occs.push(clone_pat_occ(&matrix.occurrences[c]));
                            }
                        }
                        for f in 0usize..payload_arity {
                            sub_occs.push(extend_pat_occ(
                                &col_occ,
                                PatAccessStep::VariantField {
                                    variant_tag: tag,
                                    field_index: u32::truncate(f),
                                    is_linear: is_linear_agg,
                                },
                                col_occ.ty,
                            ));
                        }

                        let mut sub_rows: Vec<PatRow> = Vec::new();
                        for r in 0usize..matrix.rows.len() {
                            let row = &matrix.rows[r];
                            let mut bds = clone_pat_bindings(row.bindings.as_slice());
                            let pid = peel_bindings(hir, row.pats[col_idx], &col_occ, &mut bds, 16usize);
                            if pat_is_wildcard_like(hir, pid, 16usize) {
                                let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len() + payload_arity);
                                for c in 0usize..row.pats.len() {
                                    if c != col_idx {
                                        new_pats.push(row.pats[c]);
                                    }
                                }
                                for _f in 0usize..payload_arity {
                                    new_pats.push(wild_id);
                                }
                                sub_rows.push(PatRow {
                                    pats: new_pats,
                                    guard: row.guard.copy(),
                                    arm_index: row.arm_index,
                                    bindings: bds,
                                });
                            } else {
                                match hir.get_pat(pid) {
                                    Option::Some(rp) => match &rp.kind {
                                        HirPatKind::Variant { item: ei, variant: vid, fields: vf } => {
                                            let (rtag, _) = enum_variant_tag(hir, *ei, *vid);
                                            if rtag == tag {
                                                let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len() + payload_arity);
                                                for c in 0usize..row.pats.len() {
                                                    if c != col_idx {
                                                        new_pats.push(row.pats[c]);
                                                    }
                                                }
                                                for f in 0usize..payload_arity {
                                                    if f < vf.len() {
                                                        new_pats.push(vf[f]);
                                                    } else {
                                                        new_pats.push(wild_id);
                                                    }
                                                }
                                                sub_rows.push(PatRow {
                                                    pats: new_pats,
                                                    guard: row.guard.copy(),
                                                    arm_index: row.arm_index,
                                                    bindings: bds,
                                                });
                                            }
                                        }
                                        _ => {}
                                    },
                                    Option::None => {}
                                }
                            }
                        }

                        let sub_tree = compile_matrix(
                            hir,
                            PatMatrix { occurrences: sub_occs, rows: sub_rows },
                            wild_id,
                            span,
                            fuel - 1usize,
                        );
                        cases.push((tag, sub_tree));
                    }

                    let default = if variant_count > 0usize && keys.len() >= variant_count {
                        Option::None
                    } else {
                        let def_tree = compile_default_matrix(hir, &matrix, &col_occ, col_idx, wild_id, span, fuel - 1usize);
                        Option::Some(Box::new(def_tree))
                    };

                    DecisionTree::Switch {
                        occ: col_occ,
                        kind: SwitchKind::EnumTag { enum_item: *enum_item, variant_count },
                        cases,
                        default,
                    }
                }
                HirPatKind::LitBool(_) => {
                    let mut keys: Vec<u64> = Vec::new();
                    for r in 0usize..matrix.rows.len() {
                        let mut tmp: Vec<PatBinding> = Vec::new();
                        let pid = peel_bindings(hir, matrix.rows[r].pats[col_idx], &col_occ, &mut tmp, 16usize);
                        match hir.get_pat(pid) {
                            Option::Some(rp) => match &rp.kind {
                                HirPatKind::LitBool(b) => {
                                    insert_sorted_u64(&mut keys, if *b { 1u64 } else { 0u64 });
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                    }
                    let mut cases: Vec<(u64, DecisionTree)> = Vec::with_capacity(keys.len());
                    for ki in 0usize..keys.len() {
                        let k = keys[ki];
                        let sub_tree = compile_scalar_case_matrix(
                            hir, &matrix, &col_occ, col_idx, k, 0u8, wild_id, span, fuel - 1usize,
                        );
                        cases.push((k, sub_tree));
                    }
                    let default = if keys.len() >= 2usize {
                        Option::None
                    } else {
                        Option::Some(Box::new(compile_default_matrix(
                            hir, &matrix, &col_occ, col_idx, wild_id, span, fuel - 1usize,
                        )))
                    };
                    DecisionTree::Switch {
                        occ: col_occ,
                        kind: SwitchKind::Bool,
                        cases,
                        default,
                    }
                }
                HirPatKind::LitInt { value: _, unsigned } => {
                    let is_signed = !*unsigned;
                    let mut keys: Vec<u64> = Vec::new();
                    for r in 0usize..matrix.rows.len() {
                        let mut tmp: Vec<PatBinding> = Vec::new();
                        let pid = peel_bindings(hir, matrix.rows[r].pats[col_idx], &col_occ, &mut tmp, 16usize);
                        match hir.get_pat(pid) {
                            Option::Some(rp) => match &rp.kind {
                                HirPatKind::LitInt { value, .. } => {
                                    insert_sorted_u64(&mut keys, value.cast_unsigned());
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                    }
                    let mut cases: Vec<(u64, DecisionTree)> = Vec::with_capacity(keys.len());
                    for ki in 0usize..keys.len() {
                        let k = keys[ki];
                        let sub_tree = compile_scalar_case_matrix(
                            hir, &matrix, &col_occ, col_idx, k, 1u8, wild_id, span, fuel - 1usize,
                        );
                        cases.push((k, sub_tree));
                    }
                    let def_tree = compile_default_matrix(hir, &matrix, &col_occ, col_idx, wild_id, span, fuel - 1usize);
                    DecisionTree::Switch {
                        occ: col_occ,
                        kind: SwitchKind::IntLit { is_signed },
                        cases,
                        default: Option::Some(Box::new(def_tree)),
                    }
                }
                HirPatKind::LitChar(_) => {
                    let mut keys: Vec<u64> = Vec::new();
                    for r in 0usize..matrix.rows.len() {
                        let mut tmp: Vec<PatBinding> = Vec::new();
                        let pid = peel_bindings(hir, matrix.rows[r].pats[col_idx], &col_occ, &mut tmp, 16usize);
                        match hir.get_pat(pid) {
                            Option::Some(rp) => match &rp.kind {
                                HirPatKind::LitChar(ch) => {
                                    insert_sorted_u64(&mut keys, (*ch as u32) as u64);
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                    }
                    let mut cases: Vec<(u64, DecisionTree)> = Vec::with_capacity(keys.len());
                    for ki in 0usize..keys.len() {
                        let k = keys[ki];
                        let sub_tree = compile_scalar_case_matrix(
                            hir, &matrix, &col_occ, col_idx, k, 2u8, wild_id, span, fuel - 1usize,
                        );
                        cases.push((k, sub_tree));
                    }
                    let def_tree = compile_default_matrix(hir, &matrix, &col_occ, col_idx, wild_id, span, fuel - 1usize);
                    DecisionTree::Switch {
                        occ: col_occ,
                        kind: SwitchKind::CharLit,
                        cases,
                        default: Option::Some(Box::new(def_tree)),
                    }
                }
                HirPatKind::Slice { prefix: head_pre, rest: head_rest, suffix: head_suf } => {
                    let exact = head_rest.is_none();
                    let mut keys: Vec<u64> = Vec::new();
                    let min_len = u64::truncate(head_pre.len() + head_suf.len());
                    insert_sorted_u64(&mut keys, min_len);
                    for r in 0usize..matrix.rows.len() {
                        let mut tmp: Vec<PatBinding> = Vec::new();
                        let pid = peel_bindings(hir, matrix.rows[r].pats[col_idx], &col_occ, &mut tmp, 16usize);
                        match hir.get_pat(pid) {
                            Option::Some(rp) => match &rp.kind {
                                HirPatKind::Slice { prefix, suffix, .. } => {
                                    insert_sorted_u64(&mut keys, u64::truncate(prefix.len() + suffix.len()));
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                    }
                    let mut cases: Vec<(u64, DecisionTree)> = Vec::with_capacity(keys.len());
                    for ki in 0usize..keys.len() {
                        let req_len = keys[ki];
                        let pre_len = head_pre.len();
                        let suf_len = head_suf.len();
                        let has_rest = head_rest.is_some();
                        let extra_cols = pre_len + suf_len + (if has_rest { 1usize } else { 0usize });

                        let mut sub_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len() + extra_cols);
                        for c in 0usize..matrix.occurrences.len() {
                            if c != col_idx {
                                sub_occs.push(clone_pat_occ(&matrix.occurrences[c]));
                            }
                        }
                        for p_i in 0usize..pre_len {
                            sub_occs.push(extend_pat_occ(
                                &col_occ,
                                PatAccessStep::SlicePrefixElem(u32::truncate(p_i)),
                                col_occ.ty,
                            ));
                        }
                        if has_rest {
                            sub_occs.push(extend_pat_occ(
                                &col_occ,
                                PatAccessStep::SliceRest {
                                    prefix_len: u32::truncate(pre_len),
                                    suffix_len: u32::truncate(suf_len),
                                },
                                col_occ.ty,
                            ));
                        }
                        for s_i in 0usize..suf_len {
                            let rev_i = suf_len - 1usize - s_i;
                            sub_occs.push(extend_pat_occ(
                                &col_occ,
                                PatAccessStep::SliceSuffixElem(u32::truncate(rev_i)),
                                col_occ.ty,
                            ));
                        }

                        let mut sub_rows: Vec<PatRow> = Vec::new();
                        for r in 0usize..matrix.rows.len() {
                            let row = &matrix.rows[r];
                            let mut bds = clone_pat_bindings(row.bindings.as_slice());
                            let pid = peel_bindings(hir, row.pats[col_idx], &col_occ, &mut bds, 16usize);
                            if pat_is_wildcard_like(hir, pid, 16usize) {
                                let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len() + extra_cols);
                                for c in 0usize..row.pats.len() {
                                    if c != col_idx {
                                        new_pats.push(row.pats[c]);
                                    }
                                }
                                for _e in 0usize..extra_cols {
                                    new_pats.push(wild_id);
                                }
                                sub_rows.push(PatRow {
                                    pats: new_pats,
                                    guard: row.guard.copy(),
                                    arm_index: row.arm_index,
                                    bindings: bds,
                                });
                            } else {
                                match hir.get_pat(pid) {
                                    Option::Some(rp) => match &rp.kind {
                                        HirPatKind::Slice { prefix, rest, suffix } => {
                                            let row_min = u64::truncate(prefix.len() + suffix.len());
                                            let matches_len = if rest.is_some() {
                                                req_len >= row_min
                                            } else {
                                                req_len == row_min
                                            };
                                            if matches_len {
                                                let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len() + extra_cols);
                                                for c in 0usize..row.pats.len() {
                                                    if c != col_idx {
                                                        new_pats.push(row.pats[c]);
                                                    }
                                                }
                                                for p_i in 0usize..pre_len {
                                                    if p_i < prefix.len() {
                                                        new_pats.push(prefix[p_i]);
                                                    } else {
                                                        new_pats.push(wild_id);
                                                    }
                                                }
                                                if has_rest {
                                                    match *rest {
                                                        Option::Some(rest_pat) => new_pats.push(rest_pat),
                                                        Option::None => new_pats.push(wild_id),
                                                    }
                                                }
                                                for s_i in 0usize..suf_len {
                                                    if s_i < suffix.len() {
                                                        new_pats.push(suffix[s_i]);
                                                    } else {
                                                        new_pats.push(wild_id);
                                                    }
                                                }
                                                sub_rows.push(PatRow {
                                                    pats: new_pats,
                                                    guard: row.guard.copy(),
                                                    arm_index: row.arm_index,
                                                    bindings: bds,
                                                });
                                            }
                                        }
                                        _ => {}
                                    },
                                    Option::None => {}
                                }
                            }
                        }

                        let sub_tree = compile_matrix(
                            hir,
                            PatMatrix { occurrences: sub_occs, rows: sub_rows },
                            wild_id,
                            span,
                            fuel - 1usize,
                        );
                        cases.push((req_len, sub_tree));
                    }
                    let def_tree = compile_default_matrix(hir, &matrix, &col_occ, col_idx, wild_id, span, fuel - 1usize);
                    DecisionTree::Switch {
                        occ: col_occ,
                        kind: SwitchKind::SliceLen { exact },
                        cases,
                        default: Option::Some(Box::new(def_tree)),
                    }
                }
                _ => {
                    // Fallback: drop column and continue.
                    compile_default_matrix(hir, &matrix, &col_occ, col_idx, wild_id, span, fuel - 1usize)
                }
            }
        }
    }
}

/// Specializes `matrix` on scalar literal key `key` (`kind_tag`: 0 = Bool, 1 = Int, 2 = Char).
fn compile_scalar_case_matrix(
    hir: &HirArena,
    matrix: &PatMatrix,
    col_occ: &PatOccurrence,
    col_idx: usize,
    key: u64,
    kind_tag: u8,
    wild_id: HirPatId,
    span: SourceSpan,
    fuel: usize,
) -> (tree: DecisionTree) with Diag + Alloc
    decreases fuel
{
    let mut sub_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len());
    for c in 0usize..matrix.occurrences.len() {
        if c != col_idx {
            sub_occs.push(clone_pat_occ(&matrix.occurrences[c]));
        }
    }
    let mut sub_rows: Vec<PatRow> = Vec::new();
    for r in 0usize..matrix.rows.len() {
        let row = &matrix.rows[r];
        let mut bds = clone_pat_bindings(row.bindings.as_slice());
        let pid = peel_bindings(hir, row.pats[col_idx], col_occ, &mut bds, 16usize);
        let matches = if pat_is_wildcard_like(hir, pid, 16usize) {
            true
        } else {
            match hir.get_pat(pid) {
                Option::Some(rp) => match (&rp.kind, kind_tag) {
                    (HirPatKind::LitBool(b), 0u8) => (if *b { 1u64 } else { 0u64 }) == key,
                    (HirPatKind::LitInt { value, .. }, 1u8) => value.cast_unsigned() == key,
                    (HirPatKind::LitChar(ch), 2u8) => ((*ch as u32) as u64) == key,
                    _ => false,
                },
                Option::None => false,
            }
        };
        if matches {
            let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len());
            for c in 0usize..row.pats.len() {
                if c != col_idx {
                    new_pats.push(row.pats[c]);
                }
            }
            sub_rows.push(PatRow {
                pats: new_pats,
                guard: row.guard.copy(),
                arm_index: row.arm_index,
                bindings: bds,
            });
        }
    }
    compile_matrix(hir, PatMatrix { occurrences: sub_occs, rows: sub_rows }, wild_id, span, fuel)
}

/// Builds and compiles the default matrix keeping only wildcard/binding rows on column `col_idx`.
fn compile_default_matrix(
    hir: &HirArena,
    matrix: &PatMatrix,
    col_occ: &PatOccurrence,
    col_idx: usize,
    wild_id: HirPatId,
    span: SourceSpan,
    fuel: usize,
) -> (tree: DecisionTree) with Diag + Alloc
    decreases fuel
{
    let mut def_occs: Vec<PatOccurrence> = Vec::with_capacity(matrix.occurrences.len());
    for c in 0usize..matrix.occurrences.len() {
        if c != col_idx {
            def_occs.push(clone_pat_occ(&matrix.occurrences[c]));
        }
    }
    let mut def_rows: Vec<PatRow> = Vec::new();
    for r in 0usize..matrix.rows.len() {
        let row = &matrix.rows[r];
        let mut bds = clone_pat_bindings(row.bindings.as_slice());
        let pid = peel_bindings(hir, row.pats[col_idx], col_occ, &mut bds, 16usize);
        if pat_is_wildcard_like(hir, pid, 16usize) {
            let mut new_pats: Vec<HirPatId> = Vec::with_capacity(row.pats.len());
            for c in 0usize..row.pats.len() {
                if c != col_idx {
                    new_pats.push(row.pats[c]);
                }
            }
            def_rows.push(PatRow {
                pats: new_pats,
                guard: row.guard.copy(),
                arm_index: row.arm_index,
                bindings: bds,
            });
        }
    }
    compile_matrix(hir, PatMatrix { occurrences: def_occs, rows: def_rows }, wild_id, span, fuel)
}

/// Rebinds every currently live slot in `env` to sequential `Opnd::Param(0..k)` after entering
/// a newly switched basic block whose parameters were built from `env.live_param_types()`.
fn rebind_env_to_block_params(env: &mut BlockEnv) with Alloc {
    let mut param_idx: u32 = 0u32;
    for i in 0usize..env.slots.len() {
        if !env.slots[i].consumed {
            let p = param_idx;
            param_idx += 1u32;
            env.slots.update(i, |slot| {
                slot.opnd = Opnd::Param(p);
            });
        }
    }
}

/// Saves a snapshot of `env` so sibling branches of a switch/guard start from identical bindings.
fn clone_block_env(env: &BlockEnv) -> (copy_env: BlockEnv) with Alloc {
    let mut slots: Vec<LocalSlot> = Vec::with_capacity(env.slots.len());
    for i in 0usize..env.slots.len() {
        let s = &env.slots[i];
        slots.push(LocalSlot {
            hir_local: s.hir_local,
            opnd: s.opnd.clone(),
            ty: s.ty,
            is_linear: s.is_linear,
            is_mut_param: s.is_mut_param,
            consumed: s.consumed,
        });
    }
    BlockEnv { slots }
}

/// Emits Core₀ projection instructions along `occ.path` starting from `scrutinee`, using
/// `CoreOp::Take` on linear aggregates and `CoreOp::Get` on non-linear aggregates.
fn emit_pat_occurrence(
    builder: &mut CoreFunBuilder,
    scrutinee: &CoreOpndX,
    occ: &PatOccurrence,
    span: SourceSpan,
) -> (val: CoreOpndX) with Alloc {
    let mut cur = scrutinee.clone();
    let mut cur_ty = occ.ty;
    for i in 0usize..occ.path.len() {
        match &occ.path[i] {
            PatAccessStep::Field { index, is_linear }
            | PatAccessStep::VariantField { variant_tag: _, field_index: index, is_linear } => {
                let lin = *is_linear || builder_ty_is_linear(builder, cur_ty);
                let field_ty = lookup_agg_field_ty(builder, cur_ty, *index);
                let op = field_extract_op(lin, *index);
                let tagged = tag_structural_op(op);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                args.push(cur);
                if lin {
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(2usize);
                    res_tys.push(field_ty);
                    res_tys.push(cur_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, span);
                    cur = outs[0usize].clone();
                } else {
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    res_tys.push(field_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, span);
                    cur = outs[0usize].clone();
                }
                cur_ty = field_ty;
            }
            PatAccessStep::SlicePrefixElem(idx) => {
                let elem_ty = lookup_agg_field_ty(builder, cur_ty, 0u32);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                args.push(cur);
                args.push(Opnd::Lit(Val::Word(W::W64, *idx as u64)));
                let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                res_tys.push(elem_ty);
                let outs = builder.emit_op(tag_structural_op(CoreOp::Index), args, res_tys, span);
                cur = outs[0usize].clone();
                cur_ty = elem_ty;
            }
            PatAccessStep::SliceSuffixElem(rev_idx) => {
                let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                let mut len_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                len_args.push(cur.clone());
                let mut len_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                len_tys.push(word64_ty);
                let len_outs = builder.emit_op(tag_structural_op(CoreOp::Len), len_args, len_tys, span);
                let mut sub_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                sub_args.push(len_outs[0usize].clone());
                sub_args.push(Opnd::Lit(Val::Word(W::W64, (*rev_idx as u64) + 1u64)));
                let mut sub_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                sub_tys.push(word64_ty);
                let idx_outs = builder.emit_op(
                    tag_structural_op(CoreOp::Chk(Bin::Sub, Sg::U, W::W64)),
                    sub_args,
                    sub_tys,
                    span,
                );
                let elem_ty = lookup_agg_field_ty(builder, cur_ty, 0u32);
                let mut idx_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                idx_args.push(cur);
                idx_args.push(idx_outs[0usize].clone());
                let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                res_tys.push(elem_ty);
                let outs = builder.emit_op(tag_structural_op(CoreOp::Index), idx_args, res_tys, span);
                cur = outs[0usize].clone();
                cur_ty = elem_ty;
            }
            PatAccessStep::SliceRest { prefix_len, suffix_len } => {
                let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                let mut len_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                len_args.push(cur.clone());
                let mut len_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                len_tys.push(word64_ty);
                let len_outs = builder.emit_op(tag_structural_op(CoreOp::Len), len_args, len_tys, span);
                let mut sub_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                sub_args.push(len_outs[0usize].clone());
                sub_args.push(Opnd::Lit(Val::Word(W::W64, *suffix_len as u64)));
                let mut sub_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                sub_tys.push(word64_ty);
                let hi_outs = builder.emit_op(
                    tag_structural_op(CoreOp::Chk(Bin::Sub, Sg::U, W::W64)),
                    sub_args,
                    sub_tys,
                    span,
                );
                let mut slice_args: Vec<CoreOpndX> = Vec::with_capacity(3usize);
                slice_args.push(cur);
                slice_args.push(Opnd::Lit(Val::Word(W::W64, *prefix_len as u64)));
                slice_args.push(hi_outs[0usize].clone());
                let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                res_tys.push(cur_ty);
                let outs = builder.emit_op(tag_structural_op(CoreOp::SubSlice), slice_args, res_tys, span);
                cur = outs[0usize].clone();
            }
            PatAccessStep::Deref => {
                // Frozen shared references `&T` pass their value directly in Core₀.
            }
        }
    }
    cur
}

/// Evaluates a simple guard or pattern-adjacent HIR expression into a Core₀ operand.
fn emit_guard_expr(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    expr_id: HirExprId,
    span: SourceSpan,
    fuel: usize,
) -> (opnd: CoreOpndX) with Diag + Alloc
    decreases fuel
{
    if fuel == 0usize {
        return Opnd::Lit(Val::Bool(true));
    }
    let expr = match hir.get_expr(expr_id) {
        Option::Some(e) => e,
        Option::None => return Opnd::Lit(Val::Bool(true)),
    };
    match &expr.kind {
        HirExprKind::LitBool(b) => Opnd::Lit(Val::Bool(*b)),
        HirExprKind::LitInt { value, .. } => Opnd::Lit(Val::Word(W::W64, value.cast_unsigned())),
        HirExprKind::LitChar(c) => Opnd::Lit(Val::Word(W::W32, (*c as u32) as u64)),
        HirExprKind::Local(lid) => match builder.env.lookup(*lid) {
            Option::Some(slot) => slot.opnd.clone(),
            Option::None => Opnd::Lit(Val::Bool(true)),
        },
        HirExprKind::Unary { op, operand, surf_tag } => {
            let v = emit_guard_expr(hir, builder, *operand, span, fuel - 1usize);
            let op_ty = match hir.get_expr(*operand) {
                Option::Some(oe) => match hir.get_ty(oe.ty) {
                    Option::Some(t) => hir_type_to_operand_ty(t),
                    Option::None => Option::None,
                },
                Option::None => Option::None,
            };
            match op_ty {
                Option::Some(ot) => match resolve_hir_unop(*op, &ot, surf_tag.copy(), expr.span) {
                    Option::Some(res) => {
                        let bool_ty = builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None);
                        let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                        args.push(v);
                        let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        res_tys.push(bool_ty);
                        let outs = builder.emit_op(res.tagged, args, res_tys, expr.span);
                        outs[0usize].clone()
                    }
                    Option::None => v,
                },
                Option::None => v,
            }
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag } => {
            let lv = emit_guard_expr(hir, builder, *lhs, span, fuel - 1usize);
            let rv = emit_guard_expr(hir, builder, *rhs, span, fuel - 1usize);
            let op_ty = match hir.get_expr(*lhs) {
                Option::Some(le) => match hir.get_ty(le.ty) {
                    Option::Some(t) => hir_type_to_operand_ty(t),
                    Option::None => Option::None,
                },
                Option::None => Option::None,
            };
            match op_ty {
                Option::Some(ot) => match resolve_hir_binop(*op, &ot, surf_tag.copy(), expr.span) {
                    Option::Some(res) => {
                        let out_ty = match *op {
                            HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le
                            | HirBinOp::Gt | HirBinOp::Ge | HirBinOp::And | HirBinOp::Or => {
                                builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                            }
                            _ => builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None),
                        };
                        let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                        if res.swap_operands {
                            args.push(rv);
                            args.push(lv);
                        } else {
                            args.push(lv);
                            args.push(rv);
                        }
                        let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        res_tys.push(out_ty);
                        let outs = builder.emit_op(res.tagged, args, res_tys, expr.span);
                        outs[0usize].clone()
                    }
                    Option::None => lv,
                },
                Option::None => lv,
            }
        }
        HirExprKind::Field { base, field_index, .. } => {
            let bv = emit_guard_expr(hir, builder, *base, span, fuel - 1usize);
            let out_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            args.push(bv);
            let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            res_tys.push(out_ty);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::Get(u32::truncate(*field_index))),
                args,
                res_tys,
                expr.span,
            );
            outs[0usize].clone()
        }
        HirExprKind::Block { stmts: _, tail } => match *tail {
            Option::Some(t) => emit_guard_expr(hir, builder, t, span, fuel - 1usize),
            Option::None => Opnd::Lit(Val::Unit),
        },
        _ => Opnd::Lit(Val::Bool(true)),
    }
}

/// Binds every `PatBinding` in `bindings` into `builder.env` by projecting from `scrutinee`.
fn bind_pat_bindings(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    scrutinee: &CoreOpndX,
    bindings: &[PatBinding],
    span: SourceSpan,
) with Alloc {
    for i in 0usize..bindings.len() {
        let b = &bindings[i];
        let is_erased_ghost = match hir.get_local(b.local) {
            Option::Some(loc) => loc.mode == HirMode::Ghost && loc.linearity == Linearity::Discardable,
            Option::None => false,
        };
        if is_erased_ghost {
            continue;
        }
        let val = emit_pat_occurrence(builder, scrutinee, &b.occ, span);
        let is_lin = builder_ty_is_linear(builder, b.occ.ty);
        let (val, ty) = bound_value(hir, builder, b.local, val, b.occ.ty, span);
        builder.env.bind(b.local, val, ty, is_lin, false);
    }
}

/// Recursive closed-block emitter for `DecisionTree`.
fn emit_decision_tree_rec(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    scrutinee: CoreOpndX,
    tree: &DecisionTree,
    arm_blocks: &[BlockId],
    fail_block: Option<BlockId>,
    span: SourceSpan,
    fuel: usize,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0usize {
        builder.seal_trap(TrapKind::Unreachable);
        return;
    }
    match tree {
        DecisionTree::Fail => match fail_block {
            Option::Some(fb) => {
                let args = builder.env.live_edge_args();
                builder.seal_jump(fb, args);
            }
            Option::None => {
                builder.seal_trap(TrapKind::Unreachable);
            }
        },
        DecisionTree::Leaf { arm_index, bindings } => {
            bind_pat_bindings(hir, builder, &scrutinee, bindings.as_slice(), span);
            if *arm_index < arm_blocks.len() {
                let target = arm_blocks[*arm_index];
                let args = builder.env.live_edge_args();
                builder.seal_jump(target, args);
            } else {
                report_pat_diag("invalid-match-arm", "match arm index out of range", span);
                builder.seal_trap(TrapKind::Unreachable);
            }
        }
        DecisionTree::Guard { arm_index, bindings, guard, on_false } => {
            let saved_env = clone_block_env(&builder.env);
            bind_pat_bindings(hir, builder, &scrutinee, bindings.as_slice(), span);
            let cond = emit_guard_expr(hir, builder, *guard, span, 64usize);
            let then_args = builder.env.live_edge_args();
            let false_param_tys = saved_env.live_param_types();
            let false_args = saved_env.live_edge_args();
            let false_blk = builder.fresh_block(false_param_tys, Option::None);
            let then_blk_raw = if *arm_index < arm_blocks.len() {
                arm_blocks[*arm_index].raw()
            } else {
                false_blk.raw()
            };
            builder.seal_branch(
                cond,
                Edge::new(then_blk_raw, then_args),
                Edge::new(false_blk.raw(), false_args),
            );
            builder.switch_to(false_blk);
            builder.env = saved_env;
            rebind_env_to_block_params(&mut builder.env);
            emit_decision_tree_rec(
                hir,
                builder,
                scrutinee,
                on_false.as_ref(),
                arm_blocks,
                fail_block,
                span,
                fuel - 1usize,
            );
        }
        DecisionTree::Switch { occ, kind, cases, default } => {
            let tested = emit_pat_occurrence(builder, &scrutinee, occ, span);
            let base_env = clone_block_env(&builder.env);
            let param_tys = base_env.live_param_types();
            let edge_args = base_env.live_edge_args();

            match kind {
                SwitchKind::Bool => {
                    let mut true_idx: Option<usize> = Option::None;
                    let mut false_idx: Option<usize> = Option::None;
                    for i in 0usize..cases.len() {
                        if cases[i].0 == 1u64 {
                            true_idx = Option::Some(i);
                        } else if cases[i].0 == 0u64 {
                            false_idx = Option::Some(i);
                        }
                    }
                    let then_blk = builder.fresh_block(param_tys.clone(), Option::None);
                    let else_blk = builder.fresh_block(param_tys, Option::None);
                    builder.seal_branch(
                        tested,
                        Edge::new(then_blk.raw(), edge_args.clone()),
                        Edge::new(else_blk.raw(), edge_args),
                    );

                    builder.switch_to(then_blk);
                    builder.env = clone_block_env(&base_env);
                    rebind_env_to_block_params(&mut builder.env);
                    match true_idx {
                        Option::Some(ti) => emit_decision_tree_rec(
                            hir, builder, scrutinee.clone(), &cases[ti].1, arm_blocks, fail_block, span, fuel - 1usize,
                        ),
                        Option::None => match default {
                            Option::Some(d) => emit_decision_tree_rec(
                                hir, builder, scrutinee.clone(), d.as_ref(), arm_blocks, fail_block, span, fuel - 1usize,
                            ),
                            Option::None => match fail_block {
                                Option::Some(fb) => {
                                    let a = builder.env.live_edge_args();
                                    builder.seal_jump(fb, a);
                                }
                                Option::None => builder.seal_trap(TrapKind::Unreachable),
                            },
                        },
                    }

                    builder.switch_to(else_blk);
                    builder.env = base_env;
                    rebind_env_to_block_params(&mut builder.env);
                    match false_idx {
                        Option::Some(fi) => emit_decision_tree_rec(
                            hir, builder, scrutinee, &cases[fi].1, arm_blocks, fail_block, span, fuel - 1usize,
                        ),
                        Option::None => match default {
                            Option::Some(d) => emit_decision_tree_rec(
                                hir, builder, scrutinee, d.as_ref(), arm_blocks, fail_block, span, fuel - 1usize,
                            ),
                            Option::None => match fail_block {
                                Option::Some(fb) => {
                                    let a = builder.env.live_edge_args();
                                    builder.seal_jump(fb, a);
                                }
                                Option::None => builder.seal_trap(TrapKind::Unreachable),
                            },
                        },
                    }
                }
                SwitchKind::SliceLen { exact: false } => {
                    // Range/rest slice patterns match when `len >= min_len`: emit chained Branch tests.
                    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                    let bool_ty = builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None);
                    let mut len_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                    len_args.push(tested);
                    let mut len_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    len_tys.push(word64_ty);
                    let len_outs = builder.emit_op(tag_structural_op(CoreOp::Len), len_args, len_tys, span);
                    let len_opnd = len_outs[0usize].clone();

                    for ci in 0usize..cases.len() {
                        let min_len = cases[ci].0;
                        let mut cmp_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                        cmp_args.push(Opnd::Lit(Val::Word(W::W64, min_len)));
                        cmp_args.push(len_opnd.clone());
                        let mut cmp_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        cmp_tys.push(bool_ty);
                        let cmp_outs = builder.emit_op(
                            tag_structural_op(CoreOp::Cmp(CmpRel::Le, Sg::U, W::W64)),
                            cmp_args,
                            cmp_tys,
                            span,
                        );
                        let cur_env = clone_block_env(&builder.env);
                        let cur_ptys = cur_env.live_param_types();
                        let cur_args = cur_env.live_edge_args();
                        let match_blk = builder.fresh_block(cur_ptys.clone(), Option::None);
                        let next_blk = builder.fresh_block(cur_ptys, Option::None);
                        builder.seal_branch(
                            cmp_outs[0usize].clone(),
                            Edge::new(match_blk.raw(), cur_args.clone()),
                            Edge::new(next_blk.raw(), cur_args),
                        );
                        builder.switch_to(match_blk);
                        builder.env = clone_block_env(&cur_env);
                        rebind_env_to_block_params(&mut builder.env);
                        emit_decision_tree_rec(
                            hir, builder, scrutinee.clone(), &cases[ci].1, arm_blocks, fail_block, span, fuel - 1usize,
                        );
                        builder.switch_to(next_blk);
                        builder.env = cur_env;
                        rebind_env_to_block_params(&mut builder.env);
                    }
                    match default {
                        Option::Some(d) => emit_decision_tree_rec(
                            hir, builder, scrutinee, d.as_ref(), arm_blocks, fail_block, span, fuel - 1usize,
                        ),
                        Option::None => match fail_block {
                            Option::Some(fb) => {
                                let a = builder.env.live_edge_args();
                                builder.seal_jump(fb, a);
                            }
                            Option::None => builder.seal_trap(TrapKind::Unreachable),
                        },
                    }
                }
                _ => {
                    // EnumTag, IntLit, CharLit, or exact SliceLen: emit `Term::Switch` with sorted `Tree<u64, Edge>`.
                    let key_opnd = match kind {
                        SwitchKind::EnumTag { .. } => {
                            let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                            let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                            args.push(tested);
                            let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                            tys.push(word64_ty);
                            let outs = builder.emit_op(tag_structural_op(CoreOp::Tag), args, tys, span);
                            outs[0usize].clone()
                        }
                        SwitchKind::SliceLen { exact: true } => {
                            let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                            let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                            args.push(tested);
                            let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                            tys.push(word64_ty);
                            let outs = builder.emit_op(tag_structural_op(CoreOp::Len), args, tys, span);
                            outs[0usize].clone()
                        }
                        _ => tested,
                    };

                    let mut case_blocks: Vec<BlockId> = Vec::with_capacity(cases.len());
                    let mut case_tree: Tree<u64, Edge<CoreDX>> = Tree::new();
                    for ci in 0usize..cases.len() {
                        let c_blk = builder.fresh_block(param_tys.clone(), Option::None);
                        case_blocks.push(c_blk);
                        let _ = case_tree.insert(cases[ci].0, Edge::new(c_blk.raw(), edge_args.clone()));
                    }
                    let def_blk = builder.fresh_block(param_tys, Option::None);
                    builder.seal_switch(key_opnd, case_tree, Edge::new(def_blk.raw(), edge_args));

                    for ci in 0usize..cases.len() {
                        builder.switch_to(case_blocks[ci]);
                        builder.env = clone_block_env(&base_env);
                        rebind_env_to_block_params(&mut builder.env);
                        emit_decision_tree_rec(
                            hir, builder, scrutinee.clone(), &cases[ci].1, arm_blocks, fail_block, span, fuel - 1usize,
                        );
                    }
                    builder.switch_to(def_blk);
                    builder.env = base_env;
                    rebind_env_to_block_params(&mut builder.env);
                    match default {
                        Option::Some(d) => emit_decision_tree_rec(
                            hir, builder, scrutinee, d.as_ref(), arm_blocks, fail_block, span, fuel - 1usize,
                        ),
                        Option::None => match fail_block {
                            Option::Some(fb) => {
                                let a = builder.env.live_edge_args();
                                builder.seal_jump(fb, a);
                            }
                            Option::None => builder.seal_trap(TrapKind::Unreachable),
                        },
                    }
                }
            }
        }
    }
}

/// Recursive irrefutable pattern destructuring using `CoreOp::Take` (linear) vs `CoreOp::Get` (non-linear).
fn emit_irrefutable_pat_rec(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    pat_id: HirPatId,
    val: CoreOpndX,
    val_ty: TyIx,
    fuel: usize,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0usize {
        return;
    }
    let pat = match hir.get_pat(pat_id) {
        Option::Some(p) => p,
        Option::None => return,
    };
    let is_lin = builder_ty_is_linear(builder, val_ty) || hir_ty_is_linear_agg(hir, pat.ty, 8usize);
    match &pat.kind {
        HirPatKind::Wild | HirPatKind::Error => {}
        HirPatKind::Binding { local, is_mut: _, is_ghost, subpat } => {
            let loc_lin = match hir.get_local(*local) {
                Option::Some(l) => l.linearity == Linearity::Linear,
                Option::None => is_lin,
            };
            if !(*is_ghost && !loc_lin) {
                let (bound, bound_ty) = bound_value(hir, builder, *local, val.clone(), val_ty, pat.span.copy());
                builder.env.bind(*local, bound, bound_ty, is_lin || loc_lin, false);
            }
            match *subpat {
                Option::Some(sub) => {
                    emit_irrefutable_pat_rec(hir, builder, sub, val, val_ty, fuel - 1usize);
                }
                Option::None => {}
            }
        }
        HirPatKind::Tuple(elems) => {
            let mut cur_agg = val;
            for i in 0usize..elems.len() {
                let idx = u32::truncate(i);
                let field_ty = lookup_agg_field_ty(builder, val_ty, idx);
                let op = field_extract_op(is_lin, idx);
                let tagged = tag_structural_op(op);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                if is_lin {
                    args.push(cur_agg);
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(2usize);
                    res_tys.push(field_ty);
                    res_tys.push(val_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, pat.span);
                    cur_agg = outs[1usize].clone();
                    emit_irrefutable_pat_rec(hir, builder, elems[i], outs[0usize].clone(), field_ty, fuel - 1usize);
                } else {
                    args.push(cur_agg.clone());
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    res_tys.push(field_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, pat.span);
                    emit_irrefutable_pat_rec(hir, builder, elems[i], outs[0usize].clone(), field_ty, fuel - 1usize);
                }
            }
        }
        HirPatKind::Struct { item: _, fields, has_rest: _ } => {
            let mut cur_agg = val;
            for i in 0usize..fields.len() {
                let idx = u32::truncate(fields[i].0);
                let field_pat = fields[i].1;
                let field_ty = lookup_agg_field_ty(builder, val_ty, idx);
                let op = field_extract_op(is_lin, idx);
                let tagged = tag_structural_op(op);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                if is_lin {
                    args.push(cur_agg);
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(2usize);
                    res_tys.push(field_ty);
                    res_tys.push(val_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, pat.span);
                    cur_agg = outs[1usize].clone();
                    emit_irrefutable_pat_rec(hir, builder, field_pat, outs[0usize].clone(), field_ty, fuel - 1usize);
                } else {
                    args.push(cur_agg.clone());
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    res_tys.push(field_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, pat.span);
                    emit_irrefutable_pat_rec(hir, builder, field_pat, outs[0usize].clone(), field_ty, fuel - 1usize);
                }
            }
        }
        HirPatKind::Variant { item: _, variant: _, fields } => {
            let mut cur_agg = val;
            for i in 0usize..fields.len() {
                let idx = u32::truncate(i);
                let field_ty = lookup_agg_field_ty(builder, val_ty, idx);
                let op = field_extract_op(is_lin, idx);
                let tagged = tag_structural_op(op);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                if is_lin {
                    args.push(cur_agg);
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(2usize);
                    res_tys.push(field_ty);
                    res_tys.push(val_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, pat.span);
                    cur_agg = outs[1usize].clone();
                    emit_irrefutable_pat_rec(hir, builder, fields[i], outs[0usize].clone(), field_ty, fuel - 1usize);
                } else {
                    args.push(cur_agg.clone());
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    res_tys.push(field_ty);
                    let outs = builder.emit_op(tagged, args, res_tys, pat.span);
                    emit_irrefutable_pat_rec(hir, builder, fields[i], outs[0usize].clone(), field_ty, fuel - 1usize);
                }
            }
        }
        HirPatKind::Ref(inner) => {
            emit_irrefutable_pat_rec(hir, builder, *inner, val, val_ty, fuel - 1usize);
        }
        HirPatKind::Or(alts) => {
            if alts.len() > 0usize {
                emit_irrefutable_pat_rec(hir, builder, alts[0usize], val, val_ty, fuel - 1usize);
            }
        }
        HirPatKind::LitInt { .. }
        | HirPatKind::LitBool(_)
        | HirPatKind::LitChar(_) | HirPatKind::Range { .. }
        | HirPatKind::Slice { .. } => {
            report_pat_diag(
                "refutable-pattern",
                "refutable pattern in irrefutable binding position",
                pat.span,
            );
        }
    }
}

// ---- Pattern Compilation & Core₀ Block Emission -----------------------------------------------------

/// Compiles a `match scrutinee { arms }` pattern list into a Maranget `DecisionTree`, expanding
/// `Or`-patterns into rows sharing each arm's `arm_index` and checking exhaustiveness.
pub fn compile_match_decision_tree(
    hir: &HirArena,
    scrutinee_ty: TyIx,
    arms: &[HirMatchArm],
    span: SourceSpan,
) -> (tree: DecisionTree) with Diag + Alloc
    ensures true
{
    if arms.len() == 0usize {
        return DecisionTree::Fail;
    }
    let mut occs: Vec<PatOccurrence> = Vec::with_capacity(1usize);
    occs.push(PatOccurrence {
        root_col: 0u32,
        path: Vec::new(),
        ty: scrutinee_ty,
    });
    let mut rows: Vec<PatRow> = Vec::with_capacity(arms.len());
    for i in 0usize..arms.len() {
        let mut pats: Vec<HirPatId> = Vec::with_capacity(1usize);
        pats.push(arms[i].pat);
        rows.push(PatRow {
            pats,
            guard: arms[i].guard.copy(),
            arm_index: i,
            bindings: Vec::new(),
        });
    }
    let wild_id = find_wild_pat_id(hir, arms[0usize].pat);
    let fuel = (hir.pats.len() + 1usize) * (arms.len() + 2usize) + 64usize;
    let tree = compile_matrix(hir, PatMatrix { occurrences: occs, rows }, wild_id, span, fuel);
    if !decision_tree_is_exhaustive(&tree, fuel) {
        report_pat_diag(
            "non-exhaustive-match",
            "match expression does not cover all possible scrutinee values",
            span,
        );
    }
    tree
}

/// Emits a compiled `DecisionTree` into closed Core₀ basic blocks inside `builder`, jumping to
/// the pre-allocated shared arm join blocks `arm_blocks[arm_index]` (never duplicating arm bodies)
/// and threading live values into every `Edge<CoreDX>`.
pub fn emit_decision_tree(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    scrutinee: CoreOpndX,
    tree: &DecisionTree,
    arm_blocks: &[BlockId],
    fail_block: Option<BlockId>,
    span: SourceSpan,
) with Diag + Alloc
    ensures true
{
    let fuel = hir.pats.len() + arm_blocks.len() + 256usize;
    emit_decision_tree_rec(hir, builder, scrutinee, tree, arm_blocks, fail_block, span, fuel);
}

/// Destructures an irrefutable pattern (`let P = val;`, function/closure/handler parameters)
/// directly in the current open block using `CoreOp::Get` (non-linear) or `CoreOp::Take` (linear).
pub fn emit_irrefutable_pat(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    pat: HirPatId,
    val: CoreOpndX,
    val_ty: TyIx,
) with Diag + Alloc
    requires (pat.index() as usize) < hir.pats.len()
    ensures true
{
    let fuel = hir.pats.len() + 32usize;
    emit_irrefutable_pat_rec(hir, builder, pat, val, val_ty, fuel);
}

/// Desugars `let P = init else { else_block };` into a two-arm decision tree
/// jumping to the continuation block on match or to `else_block` (`!`) on mismatch.
pub fn emit_let_else_pat(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    pat: HirPatId,
    init_val: CoreOpndX,
    init_ty: TyIx,
    else_block: HirExprId,
    cont_block: BlockId,
    span: SourceSpan,
) with Diag + Alloc
    requires (pat.index() as usize) < hir.pats.len()
    requires (else_block.index() as usize) < hir.exprs.len()
    ensures true
{
    let mut occs: Vec<PatOccurrence> = Vec::with_capacity(1usize);
    occs.push(PatOccurrence {
        root_col: 0u32,
        path: Vec::new(),
        ty: init_ty,
    });
    let mut row_pats: Vec<HirPatId> = Vec::with_capacity(1usize);
    row_pats.push(pat);
    let mut rows: Vec<PatRow> = Vec::with_capacity(1usize);
    rows.push(PatRow {
        pats: row_pats,
        guard: Option::None,
        arm_index: 0usize,
        bindings: Vec::new(),
    });
    let wild_id = find_wild_pat_id(hir, pat);
    let fuel = hir.pats.len() + 64usize;
    let tree = compile_matrix(hir, PatMatrix { occurrences: occs, rows }, wild_id, span, fuel);

    let saved_env = clone_block_env(&builder.env);
    let else_blk = builder.fresh_block(saved_env.live_param_types(), Option::None);
    let mut arm_blocks: Vec<BlockId> = Vec::with_capacity(1usize);
    arm_blocks.push(cont_block);

    emit_decision_tree(hir, builder, init_val, &tree, arm_blocks.as_slice(), Option::Some(else_blk), span);

    builder.switch_to(else_blk);
    builder.env = saved_env;
    rebind_env_to_block_params(&mut builder.env);

    // Lower diverging `else_block`: handle explicit Trap/Unreachable/Return or trap fallback.
    let else_expr = hir.expr(else_block);
    match &else_expr.kind {
        HirExprKind::Trap(kind) => {
            builder.seal_trap(*kind);
        }
        HirExprKind::Unreachable => {
            builder.seal_trap(TrapKind::Unreachable);
        }
        HirExprKind::Return { value } => {
            let mut vals: Vec<CoreOpndX> = Vec::new();
            match *value {
                Option::Some(v) => {
                    vals.push(emit_guard_expr(hir, builder, v, span, 64usize));
                }
                Option::None => {
                    vals.push(Opnd::Lit(Val::Unit));
                }
            }
            builder.seal_return(vals);
        }
        _ => {
            let _ = emit_guard_expr(hir, builder, else_block, span, 64usize);
            if !builder.drafts[else_blk.raw() as usize].is_sealed() {
                builder.seal_trap(TrapKind::Unreachable);
            }
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Linear aggregate destructuring always emits `CoreOp::Take`, never `CoreOp::Get`.
#[simp]
pub law linear_pattern_uses_take_never_get(idx: u32)
    ensures field_extract_op_spec(true, idx) == CoreOp::Take(idx)
        && field_extract_op_spec(false, idx) == CoreOp::Get(idx)
    by crush([field_extract_op_spec]);

/// A `DecisionTree::Leaf` is always exhaustive and `DecisionTree::Fail` is never exhaustive.
pub law leaf_is_exhaustive_and_fail_is_not(arm_index: usize, bindings: Vec<PatBinding>)
    ensures decision_tree_exhaustive_spec(DecisionTree::Leaf { arm_index, bindings })
        && !decision_tree_exhaustive_spec(DecisionTree::Fail)
    by crush([decision_tree_exhaustive_spec]);
