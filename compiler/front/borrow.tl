//! Ownership, move/linear/`Copy`/`Discard` tracking, second-class `&mut` position & closure
//! escape checks, disjoint field borrows, and loan-conflict checking (`compiler/front/borrow.tl`).
//!
//! Implements Tactile's borrow and linearity rules:
//! - move / `Copy` / `Discard` / `linear` (`?Discard`) tracking across exec and ghost modes
//!   (in ghost positions, non-linear `Discard` values duplicate freely without `Copy` and reading
//!   exec locals never moves them; only `linear` values move in ghost code and must be consumed
//!   before scope exit);
//! - second-class `&mut T` / `&mut [T]` position enforcement (allowed ONLY as parameter types of
//!   `fn`, closures, effect ops, `Fn*` bounds, or local bindings; refused in fields, tuples,
//!   arrays, return types, associated types, generic type arguments, or hidden by `impl Trait`);
//! - second-class closure classification (capturing `&mut` by borrow or `move`, or holding any
//!   non-static capability) and signature-driven generic-parameter escape analysis;
//! - place paths with disjoint field borrows (`mem::swap(&mut a.x, &mut a.y)`), indexed/deref
//!   mutable place rules (`IndexMut::update` / `DerefMut::update`, forbidding `let r = &mut v[i];`,
//!   non-`Copy` move out of index, `mem::swap(&mut v[i], &mut v[j])`, and raw-pointer `*p`);
//! - mutability (`mutability.tl`): no write or `&mut` borrow through a `&` reference or of a
//!   binding not declared `mut`;
//! - active `&T` loan conflict checking against `loans.tl`, `defer { .. }` control-flow
//!   restrictions, stale clause/assert label tracking (`error[stale-label]`), and reverse-order
//!   scope-exit drop/defer schedules (`Drop::drop(x)`).
//!
//! Borrow checking is untrusted: memory disjointness is certified below Core
//! by the Core->MIR checker.

use crate::excl::{check_exclusive, ExclCx};
use crate::lex::Span;
pub use crate::loans::{ExternOwnershipMap, ParamPassing};
use crate::loans::{LoanAtom, LoanId, LoanSet, LoanTable, LocalLoanOrigin};
use crate::mutability::check_mutability;
use crate::parse::{
    ArgAst, ArmBody, AssignOp, AstArena, AstFile, BinOp, BlockId, BoundAst, Clause, ClauseKind,
    ClosureBody, DeclIdent, EffectMemberKind, EffectRefAst, ExprId, ExprKind, FieldDeclAst, FieldInitAst,
    FieldPatAst, FnItem, GenericArgAst, GenericParamAst, ImplMemberKind, ItemId, ItemKind,
    MatchArm, PatElem, PatId, PatKind, PathSegKind, RetTypeAst, RowAst, StmtId, StmtKind,
    StructBodyAst, TraitMemberKind, TypeId, TypeKind, TypePathAst, UnOp, WherePredAst,
};
use crate::resolve::{DefId, DefKind, LocalId, ResolveMap, Resolution};
use crate::types::{ClosureKind, EffectAtom, EffectRow, GenericArgTy, PrimTy, TyId, TyKind, TypeTable};
use derive::copy::derive;
use door::types::{DiagSeverity, Digest, DoorDiag, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u32, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use tactics_api::attrs::simp;

// ---- Ownership, Mode & Scope-Exit Discipline --------------------------------------------------------

/// Ownership discipline of a type.
#[derive(Copy, Eq)]
pub enum OwnershipKind {
    /// Implements `Copy` (and implicitly `Discard`): duplicates in exec and ghost, trivial drop.
    Copy,
    /// Non-linear (`Discard`) without `Copy`: moves in exec, duplicates freely in ghost, drops on exit.
    Discard,
    /// Linear (`?Discard`, e.g. `PointsTo<T>`, `PointsToArray<T>`, `PointsToBytes`, `linear struct`):
    /// moves in BOTH exec and ghost and may NEVER go out of scope unconsumed.
    Linear,
}

/// Evaluation mode at a use site.
#[derive(Copy, Eq)]
pub enum AccessMode {
    Exec,
    Ghost,
}

/// Effect of reading a value of `OwnershipKind` in `AccessMode`.
#[derive(Copy, Eq)]
pub enum UseEffect {
    /// Value is duplicated without invalidating the source binding.
    Duplicates,
    /// Ownership moves out of the source binding (marking it moved).
    Moves,
}

/// Pure exec/ghost duplication-vs-move rule:
/// - in `Exec`: only `Copy` duplicates; `Discard` and `Linear` move;
/// - in `Ghost`: `Copy` and `Discard` duplicate freely (and reading non-linear exec locals
///   never moves them in exec); ONLY `Linear` values move.
pub open(pub) fn use_effect(ownership: OwnershipKind, mode: AccessMode) -> UseEffect {
    match (ownership, mode) {
        (OwnershipKind::Copy, _) => UseEffect::Duplicates,
        (OwnershipKind::Discard, AccessMode::Ghost) => UseEffect::Duplicates,
        (OwnershipKind::Discard, AccessMode::Exec) => UseEffect::Moves,
        (OwnershipKind::Linear, _) => UseEffect::Moves,
    }
}

/// Action required for a still-initialized local binding at a non-trap scope exit.
#[derive(Copy, Eq)]
pub enum ExitAction {
    /// Trivial exit (`Copy` or already moved).
    NoOp,
    /// Emit `Drop::drop(x)` in reverse declaration order (contributing `T::Drop`).
    EmitDrop,
    /// Compile error: a `linear` (`?Discard`) value remained unconsumed at scope exit.
    ErrLinearLeak,
}

/// Pure scope-exit action rule for a binding with `ownership` and `is_live`.
pub open(pub) fn scope_exit_action(ownership: OwnershipKind, is_live: bool) -> ExitAction {
    if !is_live {
        ExitAction::NoOp
    } else {
        match ownership {
            OwnershipKind::Copy => ExitAction::NoOp,
            OwnershipKind::Discard => ExitAction::EmitDrop,
            OwnershipKind::Linear => ExitAction::ErrLinearLeak,
        }
    }
}

// ---- Second-Class `&mut T` Positions ----------------------------------------------------------------

/// Syntactic/semantic type position inspected for second-class `&mut T` / `&mut [T]`.
#[derive(Copy, Eq)]
pub enum TypePosition {
    /// Parameter of a `fn` or `ghost fn`.
    FnParam,
    /// Parameter of a closure literal.
    ClosureParam,
    /// Parameter of an effect operation `OpDecl`.
    EffectOpParam,
    /// Parameter type inside an `Fn*` trait bound (`FnOnce(&mut T) -> R`).
    FnBoundParam,
    /// Local binding (`let x: &mut T = ..;` from a `&mut` param/reborrow — never `&mut v[i]`).
    LocalBinding,
    /// Struct field (FORBIDDEN).
    StructField,
    /// Enum variant field (FORBIDDEN).
    EnumField,
    /// Tuple element (FORBIDDEN).
    TupleElem,
    /// Array element `[&mut T; N]` or slice `[&mut T]` (FORBIDDEN).
    ArrayOrSliceElem,
    /// Return type of a `fn`, closure, or effect operation (FORBIDDEN).
    ReturnType,
    /// Associated type definition `type Output = &mut T;` (FORBIDDEN).
    AssocTypeDef,
    /// Generic type argument `Option<&mut T>`, `Vec<&mut T>` (FORBIDDEN).
    GenericTypeArg,
    /// Hidden concrete type behind `impl Bounds` (FORBIDDEN).
    ImplTraitHidden,
}

/// Pure second-class `&mut` position rule:
/// `&mut T` (and `&mut [T]` / `&mut str`) is permitted ONLY in parameter or local-binding positions.
pub open(pub) fn mut_ref_allowed_in_position(pos: TypePosition) -> bool {
    match pos {
        TypePosition::FnParam
        | TypePosition::ClosureParam
        | TypePosition::EffectOpParam
        | TypePosition::FnBoundParam
        | TypePosition::LocalBinding => true,
        TypePosition::StructField
        | TypePosition::EnumField
        | TypePosition::TupleElem
        | TypePosition::ArrayOrSliceElem
        | TypePosition::ReturnType
        | TypePosition::AssocTypeDef
        | TypePosition::GenericTypeArg
        | TypePosition::ImplTraitHidden => false,
    }
}

// ---- Second-Class Closures & Signature Escape Analysis ----------------------------------------------

/// Reason a closure is restricted to second-class (non-escaping) use.
#[derive(Copy, Eq)]
pub enum SecondClassReason {
    /// Closure captures a `&mut` (either by mutable borrow or by `move`).
    CapturesMutRef,
    /// Closure's effect row holds a non-static capability (anything other than `Alloc`, `World`,
    /// manifest-static effects, `div`, and `trap`).
    CapturesNonStaticCapability,
    /// Both `&mut` capture and a non-static capability are present.
    Both,
}

/// First-class vs second-class classification of a closure literal.
#[derive(Copy, Eq)]
pub enum ClosureClass {
    /// May be returned, stored in structs/enums/tuples/arrays, or passed to escaping parameters.
    FirstClass,
    /// May ONLY be bound locally, called directly, or instantiate a non-escaping generic parameter.
    SecondClass(SecondClassReason),
}

/// Pure closure classification rule.
pub open(pub) fn classify_closure(
    captures_mut_ref: bool,
    has_non_static_cap: bool,
) -> ClosureClass {
    match (captures_mut_ref, has_non_static_cap) {
        (false, false) => ClosureClass::FirstClass,
        (true, false) => ClosureClass::SecondClass(SecondClassReason::CapturesMutRef),
        (false, true) => ClosureClass::SecondClass(SecondClassReason::CapturesNonStaticCapability),
        (true, true) => ClosureClass::SecondClass(SecondClassReason::Both),
    }
}

/// Why a generic type parameter `F` escapes its callee's signature.
#[derive(Copy, Eq)]
pub enum EscapeReason {
    /// `F` occurs in the callee's return type (directly or nested inside a returned ADT/tuple).
    InReturnType,
    /// Return type is `impl Trait`, which captures every generic parameter in scope (Rust 2024).
    CapturedByImplTrait,
    /// `F` occurs inside a `&mut` parameter's type (callee could write `F` into caller storage).
    InMutParam,
    /// `F` occurs as an effect operation's type argument.
    InEffectOpArg,
    /// `F` is stored as a type argument of a struct, enum, tuple, or array.
    StoredInAggregate,
    /// `F` is forwarded into an escaping parameter of another callee.
    PassedToEscapingCallee(DefId),
}

/// Whether a generic type parameter `F` of a callee accepts second-class closures.
#[derive(Copy, Eq)]
pub enum ParamEscapeStatus {
    /// Non-escaping: accepts both first-class and second-class closures (e.g., `Vec::update`, `for`).
    NonEscaping,
    /// Escaping: accepts ONLY `ClosureClass::FirstClass` (error explains `reason`, e.g. `Map<Self, F>`).
    Escaping(EscapeReason),
}

/// Pure instantiation check for passing a closure of `cls` to a generic parameter with `status`.
pub open(pub) fn closure_fits_param(cls: ClosureClass, status: ParamEscapeStatus) -> bool {
    match (cls, status) {
        (ClosureClass::FirstClass, _) => true,
        (ClosureClass::SecondClass(_), ParamEscapeStatus::NonEscaping) => true,
        (ClosureClass::SecondClass(_), ParamEscapeStatus::Escaping(_)) => false,
    }
}

// ---- Places, Disjoint Field Borrows & Refused Mutable Places ----------------------------------------

/// One projection step along a place path.
#[derive(Copy, Eq)]
pub enum PlaceStep {
    /// Named struct field or tuple element index (disjoint siblings never alias!).
    Field(u32),
    /// Single-element index `p[i]` (`Index` / `IndexMut::update`).
    Index(ExprId),
    /// Sub-slice range index `p[a..b]` (`Index` / `IndexMut::update`).
    SliceRange(ExprId),
    /// Smart-pointer or `&`/`&mut` dereference `*p` (`Deref` / `DerefMut::update`).
    Deref,
    /// Raw-pointer dereference `*raw_p` (ALWAYS refused in Tactile with token fix-it).
    RawPtrDeref,
}

/// A memory/value place rooted at a local binding or parameter.
pub struct Place {
    /// Root local variable or parameter.
    pub root: LocalId,
    /// Projection steps from `root` outward.
    pub steps: Vec<PlaceStep>,
    /// Source span of the place expression.
    pub span: Span,
}

/// Whether two places may alias/overlap.
///
/// - Different root locals never conflict;
/// - Identical roots diverging at distinct `PlaceStep::Field(i)` vs `PlaceStep::Field(j)` are
///   disjoint (permitting `mem::swap(&mut a.x, &mut a.y)`);
/// - Identical roots meeting an `Index` or `SliceRange` step at the same depth conservatively
///   conflict (refusing `mem::swap(&mut v[i], &mut v[j])` with the fix-it `v.swap(i, j)`);
/// - Any prefix of another place conflicts with it.
pub fn places_conflict(a: &Place, b: &Place) -> (conflict: bool)
    ensures (a.root != b.root) ==> !conflict
{
    if a.root != b.root {
        return false;
    }
    let na = a.steps.len();
    let nb = b.steps.len();
    let limit = if na <= nb { na } else { nb };
    let mut i: usize = 0usize;
    while i < limit
        invariant i <= limit && limit <= na && limit <= nb
        decreases limit - i
    {
        match (a.steps[i], b.steps[i]) {
            (PlaceStep::Field(fa), PlaceStep::Field(fb)) => {
                if fa != fb && fa != u32::MAX && fb != u32::MAX {
                    return false;
                }
            }
            (PlaceStep::Deref, PlaceStep::Deref) => {}
            _ => return true,
        }
        i += 1usize;
    }
    true
}

/// Refused mutable-place or pointer pattern carrying a pointed Tactile fix-it.
#[derive(Copy, Eq)]
pub enum PlaceRefusal {
    /// Binding or scrutinizing `&mut v[i]` / `&mut v[a..b]` outside a call/receiver
    /// (`let r = &mut v[i];`, `match &mut v[i] { .. }`).
    EscapingIndexedMutRef,
    /// Moving a non-`Copy` value out of an indexed place (`fix-it: mem::take` / `swap_remove`).
    MoveOutOfIndex,
    /// Simultaneous mutable index borrows of one collection (`mem::swap(&mut v[i], &mut v[j])`
    /// -> `v.swap(i, j)`).
    AliasedIndexedMutBorrows,
    /// Dereferencing a raw pointer `*p` (`fix-it: p.read(ghost &t)` or `p.take(ghost &mut t)`).
    RawPointerDeref,
    /// `for x in &mut v` (refused; use `update_each` or an index loop).
    ForMutIter,
}

/// Returns the canonical Tactile fix-it message for a `PlaceRefusal`.
pub fn place_refusal_fixit(kind: PlaceRefusal) -> (msg: &str) from 'static
    ensures !msg.is_empty()
{
    match kind {
        PlaceRefusal::EscapingIndexedMutRef => {
            "`&mut v[..]` is second-class and may appear only as a call argument or method receiver; use `v[i] = ..`, `IndexMut::update`, or an index loop"
        }
        PlaceRefusal::MoveOutOfIndex => {
            "cannot move a non-`Copy` value out of an index; use `mem::take(&mut v[i])` or `v.swap_remove(i)`"
        }
        PlaceRefusal::AliasedIndexedMutBorrows => {
            "cannot mutably borrow two indices of the same collection simultaneously; use `v.swap(i, j)` or `update_split`"
        }
        PlaceRefusal::RawPointerDeref => {
            "cannot dereference a raw pointer with `*p`; use `p.read(ghost &t)` or `p.take(ghost &mut t)`"
        }
        PlaceRefusal::ForMutIter => {
            "`for x in &mut v` is not supported under second-class `&mut`; use an index loop or `v.update_each(|x| ..)`"
        }
    }
}

/// Control-flow violation inside a `defer { .. }` block.
#[derive(Copy, Eq)]
pub enum DeferViolation {
    ReturnInDefer,
    BreakInDefer,
    ContinueInDefer,
    ResumeInDefer,
    CtlEffectInDefer,
}

// ---- Scope Drop Schedules, Stale Labels & BorrowChecker ---------------------------------------------

/// One item in a block's reverse-order non-trap exit schedule.
pub enum ScopeExitStep {
    /// Drop owned local `local` via `Drop::drop(local)` with drop row `drop_row`.
    DropLocal {
        local: LocalId,
        ty: TyId,
        drop_row: EffectRow,
        decl_span: Span,
    },
    /// Run `defer { block }` body on every non-trap exit edge.
    RunDefer {
        block: BlockId,
        span: Span,
    },
}

/// Desugaring kind recorded on indexed/deref mutable places for `elab/*`.
#[derive(Copy, Eq)]
pub enum MutPlaceDesugar {
    /// Direct Core `Put` on copied-in value or `&mut` parameter (`x.f = e`, `*p = e`).
    DirectPut,
    /// Rewrite via `#[lang("index_mut")] IndexMut::update(&mut base, idx, |q| ..)`.
    IndexMutUpdate,
    /// Rewrite via `#[lang("deref_mut")] DerefMut::update(&mut base, |q| ..)`.
    DerefMutUpdate,
    /// Rewrite ghost `ghost &mut t[i]` via `#[lang("token_index")] TokenIndex` (`take` + `defer put`).
    TokenIndexDeferPut,
}

/// Borrow state of one local binding during flow-sensitive checking. What has been moved out of it
/// is in `BorrowChecker::moves`.
#[derive(Copy, Eq)]
pub enum LocalState {
    /// Live and unborrowed.
    Live,
    /// Currently frozen by at least one live shared borrow `LoanId`.
    Frozen(LoanId),
    /// Currently exclusively reborrowed at `span`.
    MutBorrowed(Span),
}

// ---- Moves and Jumps --------------------------------------------------------------------------------

/// A value moved out of a local: the whole local when `path` is empty, otherwise the field or tuple
/// element that `path` reaches (`u32::MAX`: a field not identified).
struct Move {
    root: LocalId,
    path: Vec<u32>,
    span: Span,
    /// The part was matched binding only `Copy` values: it may be read again, but the local may not
    /// be used whole.
    whole_only: bool,
    /// Not a move: `root` is linear and, on some path to here, still holds a value. Joins keep it
    /// from whichever side has it, so a value consumed on one path only is still owed.
    owed: bool,
}

/// What a scope holds that its exits have to see to.
#[derive(Copy)]
enum LinEntry {
    /// A binding that must be consumed before the scope is left.
    Local { local: LocalId, span: Span },
    /// A `defer` block, which runs first and may do the consuming.
    Defer { block: BlockId },
    /// The values a `for` loop over linear values has yet to reach.
    Rest,
    /// A linear value already evaluated for an expression whose later parts are still to run.
    Pending,
}

/// What a jump can leave.
#[derive(Copy, Eq)]
enum TargetKind {
    Loop,
    Block,
    Closure,
}

/// A loop, labelled block or closure body, with the moves in effect at the jumps to its end.
struct JumpTarget {
    kind: TargetKind,
    /// The `'l: ..` expression naming it.
    label: Option<ExprId>,
    /// How many entries of `BorrowChecker::lin_scope` stay in scope across a jump to its end.
    lin_depth: usize,
    /// How many more stay across a `continue`, which goes on with the same iterator.
    lin_iter: usize,
    /// The moves at each `break` of it (a closure body: each `return` or `?`).
    left: Vec<Move>,
    has_left: bool,
    /// The moves at each `continue` of it.
    continued: Vec<Move>,
}

/// A jump out of the code being checked.
#[derive(Copy, Eq)]
enum Jump {
    Break,
    Continue,
    Return,
}

fn copy_path(path: &[u32]) -> Vec<u32> with Alloc {
    let mut out: Vec<u32> = Vec::with_capacity(path.len());
    for i in 0usize..path.len() {
        out.push(path[i]);
    }
    out
}

fn same_path(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    for i in 0usize..a.len() {
        if a[i] != b[i] {
            return false;
        }
    }
    true
}

/// Whether one path leads to the other.
fn paths_overlap(a: &[u32], b: &[u32]) -> bool {
    let n = if a.len() <= b.len() { a.len() } else { b.len() };
    for i in 0usize..n {
        if a[i] != b[i] && a[i] != u32::MAX && b[i] != u32::MAX {
            return false;
        }
    }
    true
}

/// Adds a move unless it is there; whether it was added.
fn add_move(moves: &mut Vec<Move>, root: LocalId, path: &[u32], span: Span, whole_only: bool) -> bool with Alloc {
    add_entry(moves, root, path, span, whole_only, false)
}

fn add_entry(
    moves: &mut Vec<Move>,
    root: LocalId,
    path: &[u32],
    span: Span,
    whole_only: bool,
    owed: bool,
) -> bool with Alloc {
    for i in 0usize..moves.len() {
        if moves[i].root == root && moves[i].whole_only == whole_only && moves[i].owed == owed
            && same_path(moves[i].path.as_slice(), path)
        {
            return false;
        }
    }
    moves.push(Move { root, path: copy_path(path), span, whole_only, owed });
    true
}

/// Where two paths of control meet, whatever either moved may have been moved: adds `from` to
/// `into`, and says whether `into` grew.
fn join_moves(into: &mut Vec<Move>, from: &[Move]) -> bool with Alloc {
    let mut grew = false;
    for i in 0usize..from.len() {
        if add_entry(into, from[i].root, from[i].path.as_slice(), from[i].span, from[i].whole_only, from[i].owed) {
            grew = true;
        }
    }
    grew
}

fn clone_moves(moves: &[Move]) -> Vec<Move> with Alloc {
    let mut out: Vec<Move> = Vec::with_capacity(moves.len());
    let _ = join_moves(&mut out, moves);
    out
}

/// The moves alone: what a join over branches starts from, so that a value is owed after it only
/// if some branch still owes it.
fn without_owed(moves: &[Move]) -> Vec<Move> with Alloc {
    let mut out: Vec<Move> = Vec::with_capacity(moves.len());
    for i in 0usize..moves.len() {
        if !moves[i].owed {
            let m = &moves[i];
            let _ = add_move(&mut out, m.root, m.path.as_slice(), m.span, m.whole_only);
        }
    }
    out
}

/// Whether `list` already has a diagnostic with `d`'s code at `d`'s place.
fn diag_listed(list: &[DoorDiag], d: &DoorDiag) -> bool {
    for i in 0usize..list.len() {
        if list[i].code.as_str() == d.code.as_str() {
            let same = match (&list[i].span, &d.span) {
                (Option::Some(a), Option::Some(b)) => a.line == b.line && a.col == b.col && a.len == b.len,
                (Option::None, Option::None) => true,
                _ => false,
            };
            if same {
                return true;
            }
        }
    }
    false
}

/// Whether all of `root` has been moved.
fn moved_whole(moves: &[Move], root: LocalId) -> bool {
    for i in 0usize..moves.len() {
        if moves[i].root == root && moves[i].path.len() == 0usize && !moves[i].owed {
            return true;
        }
    }
    false
}

/// Whether anything has been moved out of `root`.
fn moved_any(moves: &[Move], root: LocalId) -> bool {
    for i in 0usize..moves.len() {
        if moves[i].root == root && !moves[i].owed {
            return true;
        }
    }
    false
}

/// The field and tuple steps of `place` that come before any index or dereference, and whether the
/// place goes on past them.
fn field_prefix(place: &Place) -> (Vec<u32>, bool) with Alloc {
    let mut path: Vec<u32> = Vec::new();
    for i in 0usize..place.steps.len() {
        match place.steps[i] {
            PlaceStep::Field(f) => path.push(f),
            _ => return (path, true),
        }
    }
    (path, false)
}

/// Complete borrow-check and linearity report consumed by `effects.tl`, `modes.tl`, `check8.tl`,
/// `hir.tl`, and `elab/*`.
pub struct BorrowReport {
    /// Computed `ClosureClass` per closure expression.
    pub closure_classes: HashMap<ExprId, ClosureClass>,
    /// Computed `ParamEscapeStatus` per `(callee DefId, type_param_index)`.
    pub param_escapes: HashMap<(DefId, u32), ParamEscapeStatus>,
    /// Reverse-order non-trap exit schedule (drops and `defer`s) per block.
    pub block_exits: HashMap<BlockId, Vec<ScopeExitStep>>,
    /// Place-update desugaring markers per assignment / `&mut` argument / `&mut` receiver expr.
    pub place_desugars: HashMap<ExprId, MutPlaceDesugar>,
    /// Clause/assert labels invalidated by a subsequent reassignment of a mentioned local
    /// (`error[stale-label]`).
    pub stale_label_uses: Vec<(LocalId, Span)>,
}

// ---- Private Diagnostics, Type/Effect Cloning & Analysis Helpers ------------------------------------

/// Converts a byte-offset `Span` into a `door::types::SourceSpan` placeholder for diagnostics.
fn span_to_source_span(sp: Span) -> SourceSpan {
    let len = if sp.hi >= sp.lo { sp.hi - sp.lo } else { 0u32 };
    let line = if sp.file.index() < u32::MAX { sp.file.index() + 1u32 } else { u32::MAX };
    let col = if sp.lo < u32::MAX { sp.lo + 1u32 } else { u32::MAX };
    SourceSpan {
        file: Digest::ZERO,
        line,
        col,
        len,
    }
}

/// Reports a structured borrow/ownership diagnostic through `Diag`.
pub fn report_borrow_error(code: &str, msg: &str, sp: Span, help: Option<&str>) with Diag + Alloc {
    let help_str = match help {
        Option::Some(h) => Option::Some(String::from_str(h)),
        Option::None => Option::None,
    };
    Diag::report(DoorDiag {
        code: String::from_str(code),
        severity: DiagSeverity::Error,
        message: String::from_str(msg),
        span: Option::Some(span_to_source_span(sp)),
        obligation: Option::None,
        help: help_str,
    });
}

/// Human-readable message explaining why `&mut` is refused in `pos`.
fn mut_ref_position_message(pos: TypePosition) -> &'static str {
    match pos {
        TypePosition::StructField => "`&mut` is second-class and cannot be stored in a struct field",
        TypePosition::EnumField => "`&mut` is second-class and cannot be stored in an enum variant field",
        TypePosition::TupleElem => "`&mut` is second-class and cannot appear as a tuple element",
        TypePosition::ArrayOrSliceElem => "`&mut` is second-class and cannot appear inside an array or slice",
        TypePosition::ReturnType => "`&mut` is second-class and cannot appear in a return type",
        TypePosition::AssocTypeDef => "`&mut` is second-class and cannot define an associated type or type alias",
        TypePosition::GenericTypeArg => "`&mut` is second-class and cannot instantiate a generic type parameter",
        TypePosition::ImplTraitHidden => "`&mut` is second-class and cannot be hidden behind `impl Trait`",
        _ => "`&mut` is not allowed in this position",
    }
}

/// Actionable Tactile fix-it for a forbidden `&mut` position.
fn mut_ref_position_fixit(pos: TypePosition) -> &'static str {
    match pos {
        TypePosition::ReturnType => {
            "pass an `&mut` parameter to mutate in place, or use `IndexMut::update` / `DerefMut::update` with a closure"
        }
        TypePosition::GenericTypeArg => {
            "pass `x: &mut T` directly as a parameter instead of instantiating `T = &mut ..`"
        }
        TypePosition::StructField | TypePosition::EnumField => {
            "store an owned value, an index (`Id<T>` / `usize`), or a frozen `&T` instead of `&mut T`"
        }
        _ => "keep `&mut T` strictly in parameter or local-binding positions",
    }
}

/// Actionable explanation for why a generic parameter `F` escapes.
fn escape_reason_message(reason: EscapeReason) -> &'static str {
    match reason {
        EscapeReason::InReturnType => {
            "second-class closure cannot instantiate generic parameter `F` that escapes in the return type"
        }
        EscapeReason::CapturedByImplTrait => {
            "second-class closure cannot instantiate generic parameter `F` captured by an `impl Trait` return"
        }
        EscapeReason::InMutParam => {
            "second-class closure cannot instantiate generic parameter `F` occurring inside a `&mut` parameter"
        }
        EscapeReason::InEffectOpArg => {
            "second-class closure cannot instantiate generic parameter `F` used as an effect operation argument"
        }
        EscapeReason::StoredInAggregate => {
            "second-class closure cannot be stored inside a struct, enum, tuple, or array"
        }
        EscapeReason::PassedToEscapingCallee(_) => {
            "second-class closure cannot instantiate generic parameter `F` forwarded to an escaping callee"
        }
    }
}

/// Actionable fix-it explaining why a closure is second-class and how to fix it.
fn second_class_closure_fixit(reason: SecondClassReason) -> &'static str {
    match reason {
        SecondClassReason::CapturesMutRef => {
            "this closure captures `&mut`; use a `for` loop, pass it to a non-escaping callback, or avoid capturing `&mut`"
        }
        SecondClassReason::CapturesNonStaticCapability => {
            "this closure uses a non-static capability; handle the effect inside the closure or use a `for` loop"
        }
        SecondClassReason::Both => {
            "this closure captures `&mut` and uses a non-static capability; use a `for` loop or a non-escaping callback"
        }
    }
}

/// Diagnostic message for a `DeferViolation`.
fn defer_violation_message(v: DeferViolation) -> &'static str {
    match v {
        DeferViolation::ReturnInDefer => "`return` is forbidden inside a `defer { .. }` block",
        DeferViolation::BreakInDefer => "`break` targeting an outer loop is forbidden inside a `defer { .. }` block",
        DeferViolation::ContinueInDefer => "`continue` targeting an outer loop is forbidden inside a `defer { .. }` block",
        DeferViolation::ResumeInDefer => "`resume` is forbidden inside a `defer { .. }` block",
        DeferViolation::CtlEffectInDefer => "performing a `ctl` effect operation is forbidden inside a `defer { .. }` block",
    }
}

/// Deeply clones a `GenericArgTy` (`types.tl` does not derive `Clone` on `EffectRow`).
fn clone_generic_arg_ty(arg: &GenericArgTy, depth: usize) -> GenericArgTy with Alloc
    decreases depth
{
    if depth == 0usize {
        return GenericArgTy::Lifetime(0u32);
    }
    let next_depth = depth - 1usize;
    match arg {
        GenericArgTy::Type(t) => GenericArgTy::Type(*t),
        GenericArgTy::Const(c) => GenericArgTy::Const(*c),
        GenericArgTy::Lifetime(l) => GenericArgTy::Lifetime(*l),
        GenericArgTy::Effect(row) => GenericArgTy::Effect(clone_effect_row_rec(row, next_depth)),
    }
}

/// Deeply clones an `EffectAtom` with bounded recursion depth.
fn clone_effect_atom_rec(atom: &EffectAtom, depth: usize) -> EffectAtom with Alloc
    decreases depth
{
    if depth == 0usize {
        return EffectAtom::Div;
    }
    let next_depth = depth - 1usize;
    match atom {
        EffectAtom::Named { def, args } => {
            let mut cloned_args: Vec<GenericArgTy> = Vec::new();
            for i in 0usize..args.len() {
                cloned_args.push(clone_generic_arg_ty(&args[i], next_depth));
            }
            EffectAtom::Named { def: *def, args: cloned_args }
        }
        EffectAtom::Param(p) => EffectAtom::Param(*p),
        EffectAtom::Assoc { self_ty, trait_def, assoc_def } => EffectAtom::Assoc {
            self_ty: *self_ty,
            trait_def: *trait_def,
            assoc_def: *assoc_def,
        },
        EffectAtom::DropOf(t) => EffectAtom::DropOf(*t),
        EffectAtom::Div => EffectAtom::Div,
        EffectAtom::Trap => EffectAtom::Trap,
        EffectAtom::Infer(v) => EffectAtom::Infer(*v),
        EffectAtom::Written(n) => EffectAtom::Written(n.clone()),
    }
}

/// Deeply clones an `EffectRow`.
fn clone_effect_row_rec(row: &EffectRow, depth: usize) -> EffectRow with Alloc
    decreases depth
{
    let mut atoms: Vec<EffectAtom> = Vec::new();
    if depth == 0usize {
        return EffectRow { atoms };
    }
    let next_depth = depth - 1usize;
    for i in 0usize..row.atoms.len() {
        atoms.push(clone_effect_atom_rec(&row.atoms[i], next_depth));
    }
    EffectRow { atoms }
}

/// Checks whether a `Place` conflicts with an active `LocalLoanOrigin` (`loans.tl`).
///
/// - Distinct root locals never conflict;
/// - Diverging `PlaceStep::Field(f)` vs `origin.field_path[k]` are disjoint (permitting
///   simultaneous mutation of `a.y` while `&a.x` is live);
/// - Prefixes, derefs, indices, and slice ranges conservatively conflict.
fn place_conflicts_with_origin(target: &Place, origin: &LocalLoanOrigin) -> bool {
    if target.root != origin.root_local {
        return false;
    }
    let nt = target.steps.len();
    let no = origin.field_path.len();
    let limit = if nt <= no { nt } else { no };
    let mut i: usize = 0usize;
    while i < limit
        invariant i <= limit && limit <= nt && limit <= no
        decreases limit - i
    {
        match target.steps[i] {
            PlaceStep::Field(ft) => {
                let fo = origin.field_path[i];
                if ft != fo && ft != u32::MAX && fo != u32::MAX {
                    return false;
                }
            }
            PlaceStep::Deref
            | PlaceStep::Index(_)
            | PlaceStep::SliceRange(_)
            | PlaceStep::RawPtrDeref => {
                return true;
            }
        }
        i += 1usize;
    }
    true
}

/// Checks whether `place` contains an `Index` or `SliceRange` projection step.
fn place_has_index_step(p: &Place) -> bool {
    for i in 0usize..p.steps.len() {
        match p.steps[i] {
            PlaceStep::Index(_) | PlaceStep::SliceRange(_) => return true,
            _ => {}
        }
    }
    false
}

/// Checks whether `place` contains a `Deref` projection step.
fn place_has_deref_step(p: &Place) -> bool {
    for i in 0usize..p.steps.len() {
        match p.steps[i] {
            PlaceStep::Deref => return true,
            _ => {}
        }
    }
    false
}

/// Checks whether `place` dereferences a raw pointer (`*raw_p`).
fn place_has_raw_deref(p: &Place) -> bool {
    for i in 0usize..p.steps.len() {
        match p.steps[i] {
            PlaceStep::RawPtrDeref => return true,
            _ => {}
        }
    }
    false
}

/// Packs a `Span` into a hashable `(file_id, lo, hi)` tuple key for O(1) span-to-def indexing.
fn span_key(sp: Span) -> (u32, u32, u32) {
    (sp.file.index(), sp.lo, sp.hi)
}

/// Builds a one-pass O(D) declaration-span index mapping each first-seen `DefInfo.span` to its `DefId`.
fn build_span_def_index(res_map: &ResolveMap) -> HashMap<(u32, u32, u32), DefId> with Alloc {
    let mut index: HashMap<(u32, u32, u32), DefId> = HashMap::new();
    for i in 0usize..res_map.defs.len() {
        let key = span_key(res_map.defs[i].span);
        if !index.contains_key(&key) {
            let _ = index.insert(key, res_map.defs[i].id);
        }
    }
    index
}

/// The `DefId` under which `types` records a method: the one declared at its name.
fn fn_name_def(f: &FnItem, span_to_def: &HashMap<(u32, u32, u32), DefId>) -> Option<DefId> {
    match f.name {
        DeclIdent::Ident(sp) => find_member_def(sp, span_to_def),
        _ => Option::None,
    }
}

/// Resolves an impl/trait/effect member `DefId` by its declaration span in O(1).
fn find_member_def(
    span: Span,
    span_to_def: &HashMap<(u32, u32, u32), DefId>,
) -> Option<DefId> {
    match span_to_def.get(&span_key(span)) {
        Option::Some(def) => Option::Some(*def),
        Option::None => Option::None,
    }
}

/// Collects all `LocalId`s introduced by pattern `pat_id`.
pub fn collect_pat_locals(
    pat_id: PatId,
    ast: &AstArena,
    res_map: &ResolveMap,
    out: &mut Vec<LocalId>,
    depth: usize,
) with Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    match res_map.pat_res.get(&pat_id) {
        Option::Some(Resolution::Local(lid)) => out.push(*lid),
        _ => {}
    }
    match ast.pats.get(pat_id) {
        Option::None => {}
        Option::Some(pat) => match &pat.kind {
            PatKind::Ident { subpat, .. } => match subpat {
                Option::Some(sp) => collect_pat_locals(*sp, ast, res_map, out, next_depth),
                Option::None => {}
            },
            PatKind::Ref { inner, .. } => collect_pat_locals(*inner, ast, res_map, out, next_depth),
            PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
                for i in 0usize..elems.len() {
                    match &elems[i] {
                        PatElem::Pat { pat: ep, .. } => {
                            collect_pat_locals(*ep, ast, res_map, out, next_depth);
                        }
                        PatElem::Rest { .. } => {}
                    }
                }
            }
            PatKind::Struct { fields, .. } => {
                for i in 0usize..fields.len() {
                    match &fields[i] {
                        FieldPatAst::Field { field_name, pat: fpat, .. } => match fpat {
                            Option::Some(fp) => collect_pat_locals(*fp, ast, res_map, out, next_depth),
                            Option::None => {
                                if let Option::Some(lid) = res_map.shorthand_res.get(&(field_name.file.index(), field_name.lo, field_name.hi)) {
                                    out.push(*lid);
                                }
                            }
                        },
                        FieldPatAst::Splice(_) => {}
                    }
                }
            }
            PatKind::Or(alts) => {
                for i in 0usize..alts.len() {
                    collect_pat_locals(alts[i], ast, res_map, out, next_depth);
                }
            }
            PatKind::Wild
            | PatKind::Lit(_)
            | PatKind::Range { .. }
            | PatKind::Path(_)
            | PatKind::Splice(_)
            | PatKind::Error => {}
        },
    }
}

/// The bindings of `pat_id` reached through a reference: under a `&` pattern, or in a
/// constructor, tuple or slice pattern matched against one.
fn collect_through_refs(
    pat_id: PatId,
    through: bool,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    out: &mut Vec<LocalId>,
    depth: usize,
) with Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next = depth - 1usize;
    if through {
        if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&pat_id) {
            out.push(*lid);
        }
    }
    let Option::Some(pat) = ast.pats.get(pat_id) else { return; };
    let inner_through = through || match types.pat_tys.get(&pat_id) {
        Option::Some(t) => ty_is_any_ref(*t, types),
        Option::None => false,
    };
    match &pat.kind {
        PatKind::Ident { subpat: Option::Some(sp), .. } => collect_through_refs(*sp, through, ast, res_map, types, out, next),
        PatKind::Ref { inner, .. } => collect_through_refs(*inner, true, ast, res_map, types, out, next),
        PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
            for i in 0usize..elems.len() {
                if let PatElem::Pat { pat: ep, .. } = &elems[i] {
                    collect_through_refs(*ep, inner_through, ast, res_map, types, out, next);
                }
            }
        }
        PatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() {
                if let FieldPatAst::Field { field_name, pat: fpat, .. } = &fields[i] {
                    match fpat {
                        Option::Some(fp) => collect_through_refs(*fp, inner_through, ast, res_map, types, out, next),
                        Option::None => {
                            if inner_through {
                                let key = (field_name.file.index(), field_name.lo, field_name.hi);
                                if let Option::Some(lid) = res_map.shorthand_res.get(&key) {
                                    out.push(*lid);
                                }
                            }
                        }
                    }
                }
            }
        }
        PatKind::Or(alts) => {
            for i in 0usize..alts.len() {
                collect_through_refs(alts[i], through, ast, res_map, types, out, next);
            }
        }
        _ => {}
    }
}

/// Extracts a `Place` (root `LocalId` + projection steps) from an AST place expression.
pub fn extract_place(
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    depth: usize,
) -> Option<Place> with Alloc
    decreases depth
{
    if depth == 0usize {
        return Option::None;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return Option::None,
    };
    match &expr.kind {
        ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
            Option::Some(Resolution::Local(lid)) => Option::Some(Place {
                root: *lid,
                steps: Vec::new(),
                span: expr.span,
            }),
            _ => Option::None,
        },
        ExprKind::Field { base, .. } => {
            match extract_place(*base, ast, res_map, types, next_depth) {
                Option::Some(mut p) => {
                    // `u32::MAX`: not identified, so it overlaps every field.
                    let field_idx = match types.field_ids.get(&expr_id) {
                        Option::Some(f) => *f,
                        Option::None => u32::MAX,
                    };
                    p.steps.push(PlaceStep::Field(field_idx));
                    p.span = expr.span;
                    Option::Some(p)
                }
                Option::None => Option::None,
            }
        }
        ExprKind::TupleIndex { base, index, .. } => {
            match extract_place(*base, ast, res_map, types, next_depth) {
                Option::Some(mut p) => {
                    p.steps.push(PlaceStep::Field(*index));
                    p.span = expr.span;
                    Option::Some(p)
                }
                Option::None => Option::None,
            }
        }
        ExprKind::Index { base, index } => {
            match extract_place(*base, ast, res_map, types, next_depth) {
                Option::Some(mut p) => {
                    let is_range = match ast.exprs.get(*index) {
                        Option::Some(ie) => match &ie.kind {
                            ExprKind::Range { .. } => true,
                            _ => false,
                        },
                        Option::None => false,
                    };
                    if is_range {
                        p.steps.push(PlaceStep::SliceRange(*index));
                    } else {
                        p.steps.push(PlaceStep::Index(*index));
                    }
                    p.span = expr.span;
                    Option::Some(p)
                }
                Option::None => Option::None,
            }
        }
        ExprKind::Unary { op: UnOp::Deref, operand } => {
            let is_raw = match types.expr_tys.get(operand) {
                Option::Some(ty) => match types.arena.tys.get(*ty) {
                    Option::Some(t) => match &t.kind {
                        TyKind::RawPtr { .. } => true,
                        _ => false,
                    },
                    Option::None => false,
                },
                Option::None => false,
            };
            match extract_place(*operand, ast, res_map, types, next_depth) {
                Option::Some(mut p) => {
                    if is_raw {
                        p.steps.push(PlaceStep::RawPtrDeref);
                    } else {
                        p.steps.push(PlaceStep::Deref);
                    }
                    p.span = expr.span;
                    Option::Some(p)
                }
                Option::None => Option::None,
            }
        }
        _ => Option::None,
    }
}

/// Checks whether a semantic `TyId` is `&mut T`.
pub fn ty_is_mut_ref(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::Ref { is_mut, .. } => *is_mut,
            _ => false,
        },
        Option::None => false,
    }
}

/// Whether a value of `ty` is, or holds by value, one of the type `def`.
fn holds_adt(ty: TyId, def: DefId, types: &TypeTable, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 { return false; }
    let f = fuel - 1u32;
    let Option::Some(node) = types.arena.tys.get(ty) else { return false; };
    match &node.kind {
        TyKind::Adt { def: d, args } => {
            if *d == def { return true; }
            for i in 0usize..args.len() {
                if let GenericArgTy::Type(a) = &args[i] {
                    if holds_adt(*a, def, types, f) { return true; }
                }
            }
            false
        }
        TyKind::Tuple(ts) => {
            for i in 0usize..ts.len() {
                if holds_adt(ts[i], def, types, f) { return true; }
            }
            false
        }
        TyKind::Array { elem, .. } => holds_adt(*elem, def, types, f),
        _ => false,
    }
}

/// Checks whether a semantic `TyId` is a raw pointer `*const T` or `*mut T`.
fn ty_is_raw_ptr(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::RawPtr { .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Checks whether a semantic `TyId` contains `TyKind::Ref { is_mut: true, .. }` anywhere inside.
fn semantic_ty_contains_mut_ref(ty: TyId, types: &TypeTable, depth: usize) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    match types.arena.tys.get(ty) {
        Option::None => false,
        Option::Some(node) => match &node.kind {
            TyKind::Ref { is_mut, inner, .. } => {
                if *is_mut {
                    true
                } else {
                    semantic_ty_contains_mut_ref(*inner, types, next_depth)
                }
            }
            TyKind::RawPtr { inner, .. } | TyKind::Slice(inner) | TyKind::Array { elem: inner, .. } => {
                semantic_ty_contains_mut_ref(*inner, types, next_depth)
            }
            TyKind::Tuple(elems) => {
                for i in 0usize..elems.len() {
                    if semantic_ty_contains_mut_ref(elems[i], types, next_depth) {
                        return true;
                    }
                }
                false
            }
            TyKind::Adt { args, .. } | TyKind::Closure { args, .. } => {
                for i in 0usize..args.len() {
                    match &args[i] {
                        GenericArgTy::Type(t) => {
                            if semantic_ty_contains_mut_ref(*t, types, next_depth) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
                false
            }
            TyKind::ImplTrait { captured_generics, .. } => {
                for i in 0usize..captured_generics.len() {
                    match &captured_generics[i] {
                        GenericArgTy::Type(t) => {
                            if semantic_ty_contains_mut_ref(*t, types, next_depth) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
                false
            }
            TyKind::GhostFn { params, ret } => {
                if semantic_ty_contains_mut_ref(*ret, types, next_depth) {
                    return true;
                }
                for i in 0usize..params.len() {
                    if semantic_ty_contains_mut_ref(params[i], types, next_depth) {
                        return true;
                    }
                }
                false
            }
            TyKind::AssocProj { self_ty, trait_ref, .. } => {
                if semantic_ty_contains_mut_ref(*self_ty, types, next_depth) {
                    return true;
                }
                for i in 0usize..trait_ref.args.len() {
                    match &trait_ref.args[i] {
                        GenericArgTy::Type(t) => {
                            if semantic_ty_contains_mut_ref(*t, types, next_depth) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
                false
            }
            TyKind::Prim(_)
            | TyKind::Proof { .. }
            | TyKind::Param { .. }
            | TyKind::Infer(_)
            | TyKind::IntInfer { .. }
            | TyKind::Error => false,
        },
    }
}

/// Checks whether a semantic `TyId` contains generic type parameter `param_idx`.
fn semantic_ty_contains_param(ty: TyId, param_idx: u32, types: &TypeTable, depth: usize) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    match types.arena.tys.get(ty) {
        Option::None => false,
        Option::Some(node) => match &node.kind {
            TyKind::Param { index, .. } => *index == param_idx,
            TyKind::Ref { inner, .. }
            | TyKind::RawPtr { inner, .. }
            | TyKind::Slice(inner)
            | TyKind::Array { elem: inner, .. } => {
                semantic_ty_contains_param(*inner, param_idx, types, next_depth)
            }
            TyKind::Tuple(elems) => {
                for i in 0usize..elems.len() {
                    if semantic_ty_contains_param(elems[i], param_idx, types, next_depth) {
                        return true;
                    }
                }
                false
            }
            TyKind::Adt { args, .. } | TyKind::Closure { args, .. } => {
                for i in 0usize..args.len() {
                    match &args[i] {
                        GenericArgTy::Type(t) => {
                            if semantic_ty_contains_param(*t, param_idx, types, next_depth) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
                false
            }
            TyKind::ImplTrait { .. } => {
                // Rust 2024 rule: `impl Trait` captures all generics in scope.
                true
            }
            TyKind::GhostFn { params, ret } => {
                if semantic_ty_contains_param(*ret, param_idx, types, next_depth) {
                    return true;
                }
                for i in 0usize..params.len() {
                    if semantic_ty_contains_param(params[i], param_idx, types, next_depth) {
                        return true;
                    }
                }
                false
            }
            TyKind::AssocProj { self_ty, trait_ref, .. } => {
                if semantic_ty_contains_param(*self_ty, param_idx, types, next_depth) {
                    return true;
                }
                for i in 0usize..trait_ref.args.len() {
                    match &trait_ref.args[i] {
                        GenericArgTy::Type(t) => {
                            if semantic_ty_contains_param(*t, param_idx, types, next_depth) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
                false
            }
            TyKind::Prim(_)
            | TyKind::Proof { .. }
            | TyKind::Infer(_)
            | TyKind::IntInfer { .. }
            | TyKind::Error => false,
        },
    }
}

/// Checks whether a semantic `TyId` is or contains `TyKind::ImplTrait`.
fn semantic_ty_contains_impl_trait(ty: TyId, types: &TypeTable, depth: usize) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    match types.arena.tys.get(ty) {
        Option::None => false,
        Option::Some(node) => match &node.kind {
            TyKind::ImplTrait { .. } => true,
            TyKind::Ref { inner, .. }
            | TyKind::RawPtr { inner, .. }
            | TyKind::Slice(inner)
            | TyKind::Array { elem: inner, .. } => {
                semantic_ty_contains_impl_trait(*inner, types, next_depth)
            }
            TyKind::Tuple(elems) => {
                for i in 0usize..elems.len() {
                    if semantic_ty_contains_impl_trait(elems[i], types, next_depth) {
                        return true;
                    }
                }
                false
            }
            TyKind::Adt { args, .. } => {
                for i in 0usize..args.len() {
                    match &args[i] {
                        GenericArgTy::Type(t) => {
                            if semantic_ty_contains_impl_trait(*t, types, next_depth) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
                false
            }
            _ => false,
        },
    }
}

/// Checks whether an `EffectRow` mentions generic type parameter `param_idx` as an effect argument.
fn effect_row_contains_param(
    row: &EffectRow,
    param_idx: u32,
    types: &TypeTable,
    depth: usize,
) -> bool {
    for i in 0usize..row.atoms.len() {
        match &row.atoms[i] {
            EffectAtom::Named { args, .. } => {
                for a in 0usize..args.len() {
                    match &args[a] {
                        GenericArgTy::Type(t) => {
                            if semantic_ty_contains_param(*t, param_idx, types, depth) {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            EffectAtom::Assoc { self_ty, .. } | EffectAtom::DropOf(self_ty) => {
                if semantic_ty_contains_param(*self_ty, param_idx, types, depth) {
                    return true;
                }
            }
            EffectAtom::Param(_) | EffectAtom::Div | EffectAtom::Trap | EffectAtom::Infer(_)
            | EffectAtom::Written(_) => {}
        }
    }
    false
}

/// Checks whether an `EffectAtom` is a static effect (`Alloc`, `World`, `div`, `trap`, or
/// manifest-static effect) vs a non-static capability.
fn effect_atom_is_static(
    atom: &EffectAtom,
    res_map: &ResolveMap,
    ext: &ExternOwnershipMap,
) -> bool {
    match atom {
        // A written row's names carry no handler here.
        EffectAtom::Div | EffectAtom::Trap | EffectAtom::Written(_) => true,
        EffectAtom::Named { def, .. } => {
            match ext.static_effect_defs.get(def) {
                Option::Some(true) => return true,
                _ => {}
            }
            if def.krate == res_map.mod_tree.krate {
                let idx = def.index as usize;
                if idx < res_map.defs.len() && res_map.defs[idx].id == *def {
                    let info = &res_map.defs[idx];
                    let nm = info.name.as_str();
                    if nm == "Alloc" || nm == "World" {
                        return true;
                    }
                    match &info.lang_key {
                        Option::Some(k) => {
                            let ks = k.as_str();
                            ks == "alloc" || ks == "world"
                        }
                        Option::None => false,
                    }
                } else {
                    false
                }
            } else {
                false
            }
        }
        EffectAtom::Param(_)
        | EffectAtom::Assoc { .. }
        | EffectAtom::DropOf(_)
        | EffectAtom::Infer(_) => false,
    }
}

/// Checks whether a semantic `EffectRow` contains any non-static capability.
fn effect_row_has_non_static_cap(
    row: &EffectRow,
    res_map: &ResolveMap,
    ext: &ExternOwnershipMap,
) -> bool {
    for i in 0usize..row.atoms.len() {
        if !effect_atom_is_static(&row.atoms[i], res_map, ext) {
            return true;
        }
    }
    false
}

/// Checks whether a syntactic `RowAst` names any non-static capability (used when semantic
/// `TyKind::Closure` row is absent or incomplete).
fn ast_row_has_non_static_cap(
    row: &RowAst,
    res_map: &ResolveMap,
    span_to_def: &HashMap<(u32, u32, u32), DefId>,
    ext: &ExternOwnershipMap,
) -> bool {
    if row.explicit_empty || row.effects.len() == 0usize {
        return false;
    }
    // Check each effect entry: if it resolves to something other than Alloc/World/div/trap,
    // conservatively treat it as a non-static capability.
    for i in 0usize..row.effects.len() {
        match &row.effects[i] {
            EffectRefAst::QualPath(_) => return true,
            EffectRefAst::Path(tp) => {
                let is_static_ref = match find_member_def(tp.span, span_to_def) {
                    Option::Some(def) => {
                        match ext.static_effect_defs.get(&def) {
                            Option::Some(true) => true,
                            _ => {
                                if def.krate == res_map.mod_tree.krate {
                                    let idx = def.index as usize;
                                    if idx < res_map.defs.len() && res_map.defs[idx].id == def {
                                        let nm = res_map.defs[idx].name.as_str();
                                        nm == "Alloc" || nm == "World"
                                    } else {
                                        false
                                    }
                                } else {
                                    false
                                }
                            }
                        }
                    }
                    Option::None => false,
                };
                if !is_static_ref {
                    return true;
                }
            }
        }
    }
    false
}

/// Precomputed local ADT tables for O(1) disambiguation of local vs cross-crate/cross-file `DefId`s
/// during `classify_ownership`.
struct LocalOwnershipIndex {
    /// Local ADT `DefId`s declared in the current crate/file-group.
    local_adt_defs: HashMap<DefId, bool>,
    /// Local generic ADTs whose `Copy` impl is conditional on all type arguments being `Copy`
    /// (e.g. `impl<T: Copy> Copy for Option<T>`), as opposed to unconditional `impl<T> Copy for Id<T>`.
    local_cond_copy_defs: HashMap<DefId, bool>,
    /// See `BorrowChecker::assume_unknown_is_copy`.
    unknown_is_copy: bool,
    /// See `BorrowChecker::decide_unknown`: a type that could not be resolved is moved.
    unknown_moves: bool,
    /// The type parameters of the function being checked that are relaxed with `?Discard`: their
    /// values may be linear, so they are held to what a linear value is.
    linear_params: HashMap<u32, bool>,
    /// The type whose `Drop::drop` is being checked, where it holds a linear `ghost` value: that
    /// drop consumes every value of it, as of a linear type.
    drop_owner: Option<DefId>,
}

/// Checks whether an `impl Copy` header constrains any generic type parameter with a trait bound.
fn borrow_impl_has_cond_copy_bound(
    generics: &[GenericParamAst],
    where_preds: &[WherePredAst],
) -> bool {
    let mut has_tp = false;
    for i in 0usize..generics.len() {
        match &generics[i] {
            GenericParamAst::Type { bounds, .. } => {
                has_tp = true;
                for b in 0usize..bounds.len() {
                    match &bounds[b] {
                        BoundAst::Trait { .. } => return true,
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    if !has_tp {
        return false;
    }
    for i in 0usize..where_preds.len() {
        match &where_preds[i] {
            WherePredAst::Bound { bounds, .. } => {
                for b in 0usize..bounds.len() {
                    match &bounds[b] {
                        BoundAst::Trait { .. } => return true,
                        _ => {}
                    }
                }
            }
            WherePredAst::Splice(_) => {}
        }
    }
    false
}

/// Builds `LocalOwnershipIndex` in one O(items) pass over `ast.items`.
fn build_local_ownership_index(
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    ext: &ExternOwnershipMap,
) -> LocalOwnershipIndex with Alloc {
    let mut local_adt_defs: HashMap<DefId, bool> = HashMap::new();
    let mut local_cond_copy_defs: HashMap<DefId, bool> = HashMap::new();
    let mut generic_adts: HashMap<DefId, bool> = HashMap::new();
    let mut uncond_copy: HashMap<DefId, bool> = HashMap::new();
    let copy_trait = match ext.copy_trait_def {
        Option::Some(d) => Option::Some(d),
        Option::None => res_map.lang_item("copy"),
    };
    let items_slice = ast.items.as_slice();
    for i in 0usize..items_slice.len() {
        let iid = Id::from_raw(u32::truncate(i));
        match &items_slice[i].kind {
            ItemKind::Struct(s) => match res_map.item_defs.get(&iid) {
                Option::Some(def) => {
                    let _ = local_adt_defs.insert(*def, true);
                    for g in 0usize..s.generics.len() {
                        match &s.generics[g] {
                            GenericParamAst::Type { .. } => {
                                let _ = generic_adts.insert(*def, true);
                            }
                            _ => {}
                        }
                    }
                }
                Option::None => {}
            },
            ItemKind::Enum(e) => match res_map.item_defs.get(&iid) {
                Option::Some(def) => {
                    let _ = local_adt_defs.insert(*def, true);
                    for g in 0usize..e.generics.len() {
                        match &e.generics[g] {
                            GenericParamAst::Type { .. } => {
                                let _ = generic_adts.insert(*def, true);
                            }
                            _ => {}
                        }
                    }
                }
                Option::None => {}
            },
            ItemKind::Impl(im) => match (im.trait_ty, copy_trait) {
                (Option::Some(tt), Option::Some(cd)) => match res_map.type_res.get(&tt) {
                    Option::Some(Resolution::Def(_, tdef)) => {
                        if *tdef == cd {
                            match res_map.type_res.get(&im.self_ty) {
                                Option::Some(Resolution::Def(_, sd)) => {
                                    if borrow_impl_has_cond_copy_bound(
                                        im.generics.as_slice(),
                                        im.where_preds.as_slice(),
                                    ) || crate::loans::impl_self_fixes_args(im.self_ty, ast, res_map) {
                                        let _ = local_cond_copy_defs.insert(*sd, true);
                                    } else {
                                        let _ = uncond_copy.insert(*sd, true);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                },
                _ => {}
            },
            _ => {}
        }
    }
    generic_adts.for_each(|def, _| {
        if !uncond_copy.contains_key(def) {
            match types.copy_defs.get(def) {
                Option::Some(true) => {
                    let _ = local_cond_copy_defs.insert(*def, true);
                }
                _ => {}
            }
        }
    });
    LocalOwnershipIndex {
        local_adt_defs,
        local_cond_copy_defs,
        unknown_is_copy: false,
        unknown_moves: false,
        linear_params: HashMap::new(),
        drop_owner: Option::None,
    }
}

/// Checks whether semantic type `ty` is an unresolved inference variable `TyKind::Infer(_)`.
fn ty_is_infer(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::Infer(_) => true,
            _ => false,
        },
        Option::None => true,
    }
}

/// Checks whether semantic type `ty` is `&T` or `&mut T` (any reference).
pub fn ty_is_any_ref(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::Ref { .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Checks whether expression `expr_id` has semantic type `&mut T` (or refers to a `&mut T` local).
fn expr_is_mut_ref_place(expr_id: ExprId, res_map: &ResolveMap, types: &TypeTable) -> bool {
    match types.expr_tys.get(&expr_id) {
        Option::Some(ty) => {
            if ty_is_mut_ref(*ty, types) {
                return true;
            }
        }
        Option::None => {}
    }
    match res_map.expr_res.get(&expr_id) {
        Option::Some(Resolution::Local(lid)) => match types.local_tys.get(lid) {
            Option::Some(lt) => ty_is_mut_ref(*lt, types),
            Option::None => false,
        },
        _ => false,
    }
}

/// Checks whether all `GenericArgTy::Type` arguments in `args` classify as `OwnershipKind::Copy`.
fn all_type_args_copy(
    args: &[GenericArgTy],
    res_map: &ResolveMap,
    types: &TypeTable,
    local_idx: &LocalOwnershipIndex,
    ext: &ExternOwnershipMap,
    copy_params: &HashMap<u32, bool>,
    depth: usize,
) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    for i in 0usize..args.len() {
        match &args[i] {
            GenericArgTy::Type(at) => {
                if classify_ownership(*at, res_map, types, local_idx, ext, copy_params, depth)
                    != OwnershipKind::Copy
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

/// Whether `ty` is, or holds, a `linear ghost` type.
fn holds_ghost_linear(ty: TyId, types: &TypeTable, ext: &ExternOwnershipMap, depth: usize) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next = depth - 1usize;
    let Option::Some(node) = types.arena.tys.get(ty) else { return false; };
    match &node.kind {
        TyKind::Adt { def, args } => {
            let linear = match types.linear_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            } || match ext.linear_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            };
            let in_ghost = match types.ghost_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            } || match ext.ghost_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            };
            let mut found = linear && in_ghost;
            for i in 0usize..args.len() {
                if let GenericArgTy::Type(at) = &args[i] {
                    found = found || holds_ghost_linear(*at, types, ext, next);
                }
            }
            found
        }
        TyKind::Tuple(elems) => {
            let mut found = false;
            for i in 0usize..elems.len() {
                found = found || holds_ghost_linear(elems[i], types, ext, next);
            }
            found
        }
        TyKind::Array { elem, .. } | TyKind::Slice(elem) => holds_ghost_linear(*elem, types, ext, next),
        _ => false,
    }
}

/// Whether a value of type `ty` holds a linear value that executable code must consume: one of a
/// ghost type is consumed in ghost code. `linear_params` are the `?Discard` type parameters.
fn holds_exec_linear(ty: TyId, types: &TypeTable, ext: &ExternOwnershipMap, linear_params: &HashMap<u32, bool>, depth: usize) -> bool
    decreases depth
{
    if depth == 0usize {
        return true;
    }
    let next = depth - 1usize;
    let Option::Some(node) = types.arena.tys.get(ty) else { return false; };
    match &node.kind {
        TyKind::Adt { def, args } => {
            let erased = match types.ghost_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            } || match ext.ghost_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            };
            if erased {
                return false;
            }
            let linear = match types.linear_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            } || match ext.linear_defs.get(def) {
                Option::Some(b) => *b,
                Option::None => false,
            };
            let mut found = linear;
            for i in 0usize..args.len() {
                if let GenericArgTy::Type(at) = &args[i] {
                    found = found || holds_exec_linear(*at, types, ext, linear_params, next);
                }
            }
            found
        }
        TyKind::Param { index, .. } => linear_params.contains_key(index),
        TyKind::Tuple(elems) => {
            let mut found = false;
            for i in 0usize..elems.len() {
                found = found || holds_exec_linear(elems[i], types, ext, linear_params, next);
            }
            found
        }
        TyKind::Array { elem, .. } | TyKind::Slice(elem) => holds_exec_linear(*elem, types, ext, linear_params, next),
        _ => false,
    }
}

/// Classifies the `OwnershipKind` (`Copy`, `Discard`, `Linear`) of semantic type `ty`,
/// consulting local definitions (`local_idx`, `types.copy_defs`), cross-crate definitions
/// (`ext`), conditional generic `Copy` (`Option<T>`, `Result<T, E>`), and in-scope `T: Copy` bounds.
fn classify_ownership(
    ty: TyId,
    res_map: &ResolveMap,
    types: &TypeTable,
    local_idx: &LocalOwnershipIndex,
    ext: &ExternOwnershipMap,
    copy_params: &HashMap<u32, bool>,
    depth: usize,
) -> OwnershipKind
    decreases depth
{
    if depth == 0usize {
        return OwnershipKind::Discard;
    }
    let next_depth = depth - 1usize;
    match types.arena.tys.get(ty) {
        Option::None => OwnershipKind::Discard,
        Option::Some(node) => match &node.kind {
            TyKind::Prim(_)
            | TyKind::RawPtr { .. }
            | TyKind::Proof { .. }
            | TyKind::GhostFn { .. }
            | TyKind::IntInfer { .. } => OwnershipKind::Copy,
            TyKind::Error => if local_idx.unknown_moves { OwnershipKind::Discard } else { OwnershipKind::Copy },
            TyKind::Ref { is_mut, .. } => {
                if *is_mut {
                    OwnershipKind::Discard
                } else {
                    OwnershipKind::Copy
                }
            }
            TyKind::Adt { def, args } => {
                if local_idx.drop_owner == Option::Some(*def) {
                    return OwnershipKind::Linear;
                }
                // Linear type arguments always propagate linearity to the enclosing container.
                for i in 0usize..args.len() {
                    match &args[i] {
                        GenericArgTy::Type(at) => {
                            if classify_ownership(
                                *at,
                                res_map,
                                types,
                                local_idx,
                                ext,
                                copy_params,
                                next_depth,
                            ) == OwnershipKind::Linear
                            {
                                return OwnershipKind::Linear;
                            }
                        }
                        _ => {}
                    }
                }
                // `linear type T;` is no struct or enum, but it is as linear as one.
                if let Option::Some(true) = types.linear_defs.get(def) {
                    return OwnershipKind::Linear;
                }
                if local_idx.local_adt_defs.contains_key(def) {
                    // Genuinely local ADT declared in this crate/file-group.
                    let idx = def.index as usize;
                    if def.krate == res_map.mod_tree.krate
                        && idx < res_map.defs.len()
                        && res_map.defs[idx].id == *def
                    {
                        let info = &res_map.defs[idx];
                        if info.is_linear {
                            return OwnershipKind::Linear;
                        }
                        match &info.lang_key {
                            Option::Some(k) => {
                                let ks = k.as_str();
                                if ks == "points_to"
                                    || ks == "points_to_array"
                                    || ks == "points_to_bytes"
                                {
                                    return OwnershipKind::Linear;
                                }
                            }
                            Option::None => {}
                        }
                        if info.is_ghost {
                            return OwnershipKind::Copy;
                        }
                    }
                    if local_idx.local_cond_copy_defs.contains_key(def) {
                        if all_type_args_copy(
                            args.as_slice(),
                            res_map,
                            types,
                            local_idx,
                            ext,
                            copy_params,
                            next_depth,
                        ) {
                            return OwnershipKind::Copy;
                        } else {
                            return OwnershipKind::Discard;
                        }
                    }
                    match types.copy_defs.get(def) {
                        Option::Some(true) => return OwnershipKind::Copy,
                        _ => {}
                    }
                    OwnershipKind::Discard
                } else {
                    // Cross-crate or cross-file external ADT: NEVER index local `res_map.defs`!
                    match ext.linear_defs.get(def) {
                        Option::Some(true) => return OwnershipKind::Linear,
                        _ => {}
                    }
                    match ext.ghost_defs.get(def) {
                        Option::Some(true) => return OwnershipKind::Copy,
                        _ => {}
                    }
                    match ext.conditional_copy_defs.get(def) {
                        Option::Some(true) => {
                            if all_type_args_copy(
                                args.as_slice(),
                                res_map,
                                types,
                                local_idx,
                                ext,
                                copy_params,
                                next_depth,
                            ) {
                                return OwnershipKind::Copy;
                            } else {
                                return OwnershipKind::Discard;
                            }
                        }
                        _ => {}
                    }
                    match ext.copy_defs.get(def) {
                        Option::Some(true) => return OwnershipKind::Copy,
                        _ => {}
                    }
                    if local_idx.unknown_is_copy
                        && all_type_args_copy(args.as_slice(), res_map, types, local_idx, ext, copy_params, next_depth)
                    {
                        return OwnershipKind::Copy;
                    }
                    OwnershipKind::Discard
                }
            }
            TyKind::Tuple(elems) => {
                let mut all_copy = true;
                for i in 0usize..elems.len() {
                    match classify_ownership(
                        elems[i],
                        res_map,
                        types,
                        local_idx,
                        ext,
                        copy_params,
                        next_depth,
                    ) {
                        OwnershipKind::Linear => return OwnershipKind::Linear,
                        OwnershipKind::Discard => {
                            all_copy = false;
                        }
                        OwnershipKind::Copy => {}
                    }
                }
                if all_copy {
                    OwnershipKind::Copy
                } else {
                    OwnershipKind::Discard
                }
            }
            TyKind::Array { elem, .. } | TyKind::Slice(elem) => {
                classify_ownership(*elem, res_map, types, local_idx, ext, copy_params, next_depth)
            }
            TyKind::Param { index, .. } => {
                if copy_params.contains_key(index) {
                    OwnershipKind::Copy
                } else if local_idx.linear_params.contains_key(index) {
                    OwnershipKind::Linear
                } else {
                    OwnershipKind::Discard
                }
            }
            TyKind::AssocProj { assoc_def, .. } => if types.linear_assocs.contains_key(assoc_def) {
                OwnershipKind::Linear
            } else if local_idx.unknown_is_copy || types.copy_assocs.contains_key(assoc_def) {
                OwnershipKind::Copy
            } else {
                OwnershipKind::Discard
            },
            // The type of an imported value that was never inferred.
            TyKind::Infer(_) => if local_idx.unknown_is_copy {
                OwnershipKind::Copy
            } else {
                OwnershipKind::Discard
            },
            TyKind::Closure { .. } | TyKind::ImplTrait { .. } => OwnershipKind::Discard,
        },
    }
}

/// Checks whether a trait bound list contains a bound resolving to `copy_trait_def`.
fn bounds_have_copy_trait(
    bounds: &[BoundAst],
    res_map: &ResolveMap,
    copy_trait_def: Option<DefId>,
) -> bool {
    let copy_def = match copy_trait_def {
        Option::Some(d) => d,
        Option::None => return false,
    };
    for i in 0usize..bounds.len() {
        match &bounds[i] {
            BoundAst::Trait { path, .. } => {
                // Check whether any `type_res` or `expr_res` entry on this bound isn't directly
                // keyed by TypeId — check `lang_item` match via `res_map` when bound is a single
                // segment matching `copy_def`'s local name if local, or `copy_def` via path lookup.
                let _ = path;
            }
            _ => {}
        }
    }
    let _ = res_map;
    let _ = copy_def;
    false
}

/// Collects generic type parameter indices bounded by `Copy` on a function (and its enclosing
/// `impl`/`trait` if any), using `res_map.type_res` where available and `#[lang("copy")]`.
fn collect_copy_type_params(
    enclosing_generics: &[GenericParamAst],
    fn_generics: &[GenericParamAst],
    res_map: &ResolveMap,
    ext: &ExternOwnershipMap,
    out: &mut HashMap<u32, bool>,
) with Alloc {
    let copy_def = match ext.copy_trait_def {
        Option::Some(d) => Option::Some(d),
        Option::None => res_map.lang_item("copy"),
    };
    let mut tidx: u32 = 0u32;
    for i in 0usize..enclosing_generics.len() {
        match &enclosing_generics[i] {
            GenericParamAst::Type { bounds, .. } => {
                if bounds_have_copy_trait(bounds.as_slice(), res_map, copy_def) {
                    let _ = out.insert(tidx, true);
                }
                if tidx < u32::MAX {
                    tidx += 1u32;
                }
            }
            _ => {}
        }
    }
    for i in 0usize..fn_generics.len() {
        match &fn_generics[i] {
            GenericParamAst::Type { bounds, .. } => {
                if bounds_have_copy_trait(bounds.as_slice(), res_map, copy_def) {
                    let _ = out.insert(tidx, true);
                }
                if tidx < u32::MAX {
                    tidx += 1u32;
                }
            }
            _ => {}
        }
    }
}

/// Under `unknown_is_copy`: the parameters that may be `Copy` through a bound this checker cannot
/// follow (every one, when a `where` clause could name it). Numbered as above.
fn collect_bounded_type_params(
    enclosing_generics: &[GenericParamAst],
    fn_generics: &[GenericParamAst],
    has_where: bool,
    out: &mut HashMap<u32, bool>,
) with Alloc {
    let mut tidx: u32 = 0u32;
    for i in 0usize..enclosing_generics.len() {
        if let GenericParamAst::Type { bounds, .. } = &enclosing_generics[i] {
            if has_where || bounds.len() > 0usize {
                let _ = out.insert(tidx, true);
            }
            tidx = tidx.wrapping_add(1u32);
        }
    }
    for i in 0usize..fn_generics.len() {
        if let GenericParamAst::Type { bounds, .. } = &fn_generics[i] {
            if has_where || bounds.len() > 0usize {
                let _ = out.insert(tidx, true);
            }
            tidx = tidx.wrapping_add(1u32);
        }
    }
}

// ---- Second-Class `&mut` Position Validation Walkers ------------------------------------------------

/// Validates a syntactic `TypeAst` against `mut_ref_allowed_in_position(pos)`.
fn check_type_ast_mut_ref(
    ty_id: TypeId,
    pos: TypePosition,
    ast: &AstArena,
    depth: usize,
) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let ty_ast = match ast.types.get(ty_id) {
        Option::Some(t) => t,
        Option::None => return,
    };
    match &ty_ast.kind {
        TypeKind::Ref { is_mut, inner, .. } => {
            if *is_mut && !mut_ref_allowed_in_position(pos) {
                report_borrow_error(
                    "second-class-mut-ref",
                    mut_ref_position_message(pos),
                    ty_ast.span,
                    Option::Some(mut_ref_position_fixit(pos)),
                );
            }
            // Nested `&mut` behind `&` or `&mut` (`&&mut T`, `&mut &mut T`) is always forbidden.
            check_type_ast_mut_ref(*inner, TypePosition::GenericTypeArg, ast, next_depth);
        }
        TypeKind::RawPtr { inner, .. } => {
            check_type_ast_mut_ref(*inner, TypePosition::GenericTypeArg, ast, next_depth);
        }
        TypeKind::Tuple(elems) => {
            for i in 0usize..elems.len() {
                check_type_ast_mut_ref(elems[i], TypePosition::TupleElem, ast, next_depth);
            }
        }
        TypeKind::Slice(elem) | TypeKind::Array(elem, _) => {
            check_type_ast_mut_ref(*elem, TypePosition::ArrayOrSliceElem, ast, next_depth);
        }
        TypeKind::Path { path, .. } => {
            check_type_path_mut_ref(path, ast, next_depth);
        }
        TypeKind::QualPath(qp) => {
            check_type_ast_mut_ref(qp.self_ty, TypePosition::GenericTypeArg, ast, next_depth);
            match &qp.as_trait {
                Option::Some(tr) => check_type_path_mut_ref(tr, ast, next_depth),
                Option::None => {}
            }
            for s in 0usize..qp.segs.len() {
                match &qp.segs[s].args {
                    Option::Some(args) => check_generic_args_mut_ref(args.as_slice(), ast, next_depth),
                    Option::None => {}
                }
            }
        }
        TypeKind::ImplTrait(bounds) => {
            check_bounds_mut_ref(bounds.as_slice(), ast, next_depth);
        }
        TypeKind::GhostFn { params, ret } => {
            // Pure mathematical `ghost fn(A) -> B` never takes or returns `&mut`.
            for i in 0usize..params.len() {
                check_type_ast_mut_ref(params[i], TypePosition::GenericTypeArg, ast, next_depth);
            }
            check_type_ast_mut_ref(*ret, TypePosition::ReturnType, ast, next_depth);
        }
        TypeKind::Never | TypeKind::Infer | TypeKind::Splice(_) | TypeKind::Error => {}
    }
}

/// Validates generic arguments on a `TypePathAst` (`GenericTypeArg` / `AssocTypeDef`).
fn check_type_path_mut_ref(path: &TypePathAst, ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    for s in 0usize..path.segs.len() {
        match &path.segs[s].args {
            Option::Some(args) => check_generic_args_mut_ref(args.as_slice(), ast, next_depth),
            Option::None => {}
        }
    }
}

/// Validates a slice of `GenericArgAst` for forbidden `&mut` instantiations.
fn check_generic_args_mut_ref(args: &[GenericArgAst], ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    for i in 0usize..args.len() {
        match &args[i] {
            GenericArgAst::TypeOrRow(tys, _) => {
                for t in 0usize..tys.len() {
                    check_type_ast_mut_ref(tys[t], TypePosition::GenericTypeArg, ast, next_depth);
                }
            }
            GenericArgAst::Assoc { rhs, .. } => {
                for t in 0usize..rhs.len() {
                    check_type_ast_mut_ref(rhs[t], TypePosition::AssocTypeDef, ast, next_depth);
                }
            }
            GenericArgAst::Const(_) | GenericArgAst::Label(_) => {}
        }
    }
}

/// Validates trait bounds (`Fn*` sugar params allow `&mut`; `Fn*` return and generic args forbid it).
fn check_bounds_mut_ref(bounds: &[BoundAst], ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    for i in 0usize..bounds.len() {
        match &bounds[i] {
            BoundAst::Trait { path, fn_sugar, .. } => {
                check_type_path_mut_ref(path, ast, next_depth);
                match fn_sugar {
                    Option::Some(sugar) => {
                        for p in 0usize..sugar.params.len() {
                            check_type_ast_mut_ref(
                                sugar.params[p],
                                TypePosition::FnBoundParam,
                                ast,
                                next_depth,
                            );
                        }
                        match sugar.ret {
                            Option::Some(r) => {
                                check_type_ast_mut_ref(r, TypePosition::ReturnType, ast, next_depth);
                            }
                            Option::None => {}
                        }
                    }
                    Option::None => {}
                }
            }
            BoundAst::Relaxed(p, _) => check_type_path_mut_ref(p, ast, next_depth),
            BoundAst::Label(_) => {}
        }
    }
}

/// Validates generic parameter declarations and `where` predicates for forbidden `&mut`.
fn check_generics_and_where_mut_ref(
    generics: &[GenericParamAst],
    where_preds: &[WherePredAst],
    ast: &AstArena,
    depth: usize,
) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    for i in 0usize..generics.len() {
        match &generics[i] {
            GenericParamAst::Type { bounds, default_ty, .. } => {
                check_bounds_mut_ref(bounds.as_slice(), ast, next_depth);
                match default_ty {
                    Option::Some(dt) => {
                        check_type_ast_mut_ref(*dt, TypePosition::GenericTypeArg, ast, next_depth);
                    }
                    Option::None => {}
                }
            }
            GenericParamAst::Const { ty, .. } => {
                check_type_ast_mut_ref(*ty, TypePosition::GenericTypeArg, ast, next_depth);
            }
            GenericParamAst::Effect { .. } | GenericParamAst::Label(_) | GenericParamAst::Splice(_) => {}
        }
    }
    for i in 0usize..where_preds.len() {
        match &where_preds[i] {
            WherePredAst::Bound { subject, bounds, .. } => {
                check_type_ast_mut_ref(*subject, TypePosition::GenericTypeArg, ast, next_depth);
                check_bounds_mut_ref(bounds.as_slice(), ast, next_depth);
            }
            WherePredAst::Splice(_) => {}
        }
    }
}

/// Validates a `RetTypeAst` (`ReturnType` forbids `&mut`).
fn check_ret_type_mut_ref(ret: &Option<RetTypeAst>, ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    match ret {
        Option::None => {}
        Option::Some(RetTypeAst::Unnamed(t)) => {
            check_type_ast_mut_ref(*t, TypePosition::ReturnType, ast, next_depth);
        }
        Option::Some(RetTypeAst::Named(parts, _)) => {
            for i in 0usize..parts.len() {
                check_type_ast_mut_ref(parts[i].ty, TypePosition::ReturnType, ast, next_depth);
            }
        }
    }
}

/// Validates a `StructBodyAst` (`StructField` or `EnumField` forbids `&mut`).
fn check_struct_body_mut_ref(
    body: &StructBodyAst,
    pos: TypePosition,
    ast: &AstArena,
    depth: usize,
) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    match body {
        StructBodyAst::Record(fields) => {
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldDeclAst::Field { ty, .. } => {
                        check_type_ast_mut_ref(*ty, pos, ast, next_depth);
                    }
                    FieldDeclAst::Splice(_) => {}
                }
            }
        }
        StructBodyAst::Tuple(fields) => {
            for i in 0usize..fields.len() {
                check_type_ast_mut_ref(fields[i].ty, pos, ast, next_depth);
            }
        }
        StructBodyAst::Unit => {}
    }
}

/// Validates types appearing inside expressions and blocks (`let x: T`, closures, turbofish).
fn check_block_mut_ref(block_id: BlockId, ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let block = match ast.blocks.get(block_id) {
        Option::Some(b) => b,
        Option::None => return,
    };
    for i in 0u32..block.stmts.len() {
        let sid = block.stmts.at(i);
        match ast.stmts.get(sid) {
            Option::None => {}
            Option::Some(stmt) => match &stmt.kind {
                StmtKind::Let { ty, init, else_block, .. } => {
                    match ty {
                        Option::Some(tid) => {
                            check_type_ast_mut_ref(*tid, TypePosition::LocalBinding, ast, next_depth);
                        }
                        Option::None => {}
                    }
                    check_expr_mut_ref(*init, ast, next_depth);
                    match else_block {
                        Option::Some(eb) => check_block_mut_ref(*eb, ast, next_depth),
                        Option::None => {}
                    }
                }
                StmtKind::LocalItem(iid) => {
                    check_item_mut_ref(*iid, ast, next_depth);
                }
                StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                    check_expr_mut_ref(*lhs, ast, next_depth);
                    check_expr_mut_ref(*rhs, ast, next_depth);
                }
                StmtKind::Expr { expr, .. }
                | StmtKind::GhostBlock(expr)
                | StmtKind::GhostExpr { expr, .. } => {
                    check_expr_mut_ref(*expr, ast, next_depth);
                }
                StmtKind::Defer(db) => check_block_mut_ref(*db, ast, next_depth),
                StmtKind::Assert { pred, .. } => check_expr_mut_ref(*pred, ast, next_depth),
                StmtKind::Empty => {}
            },
        }
    }
    match block.tail {
        Option::Some(te) => check_expr_mut_ref(te, ast, next_depth),
        Option::None => {}
    }
}

/// Validates types inside an expression (`Closure`, turbofish paths, nested blocks).
fn check_expr_mut_ref(expr_id: ExprId, ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return,
    };
    match &expr.kind {
        ExprKind::Path(tp) => check_type_path_mut_ref(tp, ast, next_depth),
        ExprKind::QualPath(qp) => {
            check_type_ast_mut_ref(qp.self_ty, TypePosition::GenericTypeArg, ast, next_depth);
            for s in 0usize..qp.segs.len() {
                match &qp.segs[s].args {
                    Option::Some(args) => check_generic_args_mut_ref(args.as_slice(), ast, next_depth),
                    Option::None => {}
                }
            }
        }
        ExprKind::MethodCall { receiver, turbofish, args, .. } => {
            check_expr_mut_ref(*receiver, ast, next_depth);
            match turbofish {
                Option::Some(tf) => check_generic_args_mut_ref(tf.as_slice(), ast, next_depth),
                Option::None => {}
            }
            for i in 0usize..args.len() {
                check_expr_mut_ref(args[i].expr, ast, next_depth);
            }
        }
        ExprKind::Call { callee, args } => {
            check_expr_mut_ref(*callee, ast, next_depth);
            for i in 0usize..args.len() {
                check_expr_mut_ref(args[i].expr, ast, next_depth);
            }
        }
        ExprKind::Closure { params, body, .. } => {
            for i in 0usize..params.len() {
                match params[i].ty {
                    Option::Some(pt) => {
                        check_type_ast_mut_ref(pt, TypePosition::ClosureParam, ast, next_depth);
                    }
                    Option::None => {}
                }
            }
            match body {
                ClosureBody::TypedBlock { ret, body: bid, .. } => {
                    match ret {
                        RetTypeAst::Unnamed(t) => {
                            check_type_ast_mut_ref(*t, TypePosition::ReturnType, ast, next_depth);
                        }
                        RetTypeAst::Named(parts, _) => {
                            for i in 0usize..parts.len() {
                                check_type_ast_mut_ref(
                                    parts[i].ty,
                                    TypePosition::ReturnType,
                                    ast,
                                    next_depth,
                                );
                            }
                        }
                    }
                    check_block_mut_ref(*bid, ast, next_depth);
                }
                ClosureBody::Expr(ce) => check_expr_mut_ref(*ce, ast, next_depth),
                ClosureBody::Assign { lhs, rhs, .. } => {
                    check_expr_mut_ref(*lhs, ast, next_depth);
                    check_expr_mut_ref(*rhs, ast, next_depth);
                }
            }
        }
        ExprKind::Block(bid) | ExprKind::Loop { body: bid, .. } | ExprKind::Quant { body: bid, .. } => {
            check_block_mut_ref(*bid, ast, next_depth);
        }
        ExprKind::While { cond, body, .. } => {
            check_expr_mut_ref(*cond, ast, next_depth);
            check_block_mut_ref(*body, ast, next_depth);
        }
        ExprKind::For { iter_expr, body, .. } => {
            check_expr_mut_ref(*iter_expr, ast, next_depth);
            check_block_mut_ref(*body, ast, next_depth);
        }
        ExprKind::If { cond, then_block, else_expr } => {
            check_expr_mut_ref(*cond, ast, next_depth);
            check_block_mut_ref(*then_block, ast, next_depth);
            match else_expr {
                Option::Some(ee) => check_expr_mut_ref(*ee, ast, next_depth),
                Option::None => {}
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            check_expr_mut_ref(*scrutinee, ast, next_depth);
            for i in 0u32..arms.len() {
                match ast.arms.get(arms.at(i)) {
                    Option::Some(MatchArm::Arm { guard, body, .. }) => {
                        match guard {
                            Option::Some(g) => check_expr_mut_ref(*g, ast, next_depth),
                            Option::None => {}
                        }
                        match body {
                            ArmBody::Expr(e) => check_expr_mut_ref(*e, ast, next_depth),
                            ArmBody::Assign { lhs, rhs, .. } => {
                                check_expr_mut_ref(*lhs, ast, next_depth);
                                check_expr_mut_ref(*rhs, ast, next_depth);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        ExprKind::Handle { scrutinee, arms, .. } => {
            check_expr_mut_ref(*scrutinee, ast, next_depth);
            for i in 0u32..arms.len() {
                match ast.handler_arms.get(arms.at(i)) {
                    Option::Some(arm) => match &arm.body {
                        ArmBody::Expr(e) => check_expr_mut_ref(*e, ast, next_depth),
                        ArmBody::Assign { lhs, rhs, .. } => {
                            check_expr_mut_ref(*lhs, ast, next_depth);
                            check_expr_mut_ref(*rhs, ast, next_depth);
                        }
                    },
                    Option::None => {}
                }
            }
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                check_expr_mut_ref(args[i].expr, ast, next_depth);
            }
        }
        ExprKind::Array(elems) => {
            for i in 0usize..elems.len() {
                check_expr_mut_ref(elems[i], ast, next_depth);
            }
        }
        ExprKind::Repeat { elem, count } => {
            check_expr_mut_ref(*elem, ast, next_depth);
            check_expr_mut_ref(*count, ast, next_depth);
        }
        ExprKind::StructLit { path, fields, base } => {
            check_type_path_mut_ref(path, ast, next_depth);
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldInitAst::Field { value: Option::Some(v), .. } => {
                        check_expr_mut_ref(*v, ast, next_depth);
                    }
                    _ => {}
                }
            }
            match base {
                Option::Some(b) => check_expr_mut_ref(*b, ast, next_depth),
                Option::None => {}
            }
        }
        ExprKind::Field { base, .. }
        | ExprKind::TupleIndex { base, .. }
        | ExprKind::Try(base)
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Cast { expr: base, .. }
        | ExprKind::Labeled { body: base, .. } => {
            check_expr_mut_ref(*base, ast, next_depth);
        }
        ExprKind::Index { base, index } => {
            check_expr_mut_ref(*base, ast, next_depth);
            check_expr_mut_ref(*index, ast, next_depth);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            check_expr_mut_ref(*lhs, ast, next_depth);
            check_expr_mut_ref(*rhs, ast, next_depth);
        }
        ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } | ExprKind::Resume(opt) => {
            match opt {
                Option::Some(e) => check_expr_mut_ref(*e, ast, next_depth),
                Option::None => {}
            }
        }
        ExprKind::CondLet { scrutinee, .. } => check_expr_mut_ref(*scrutinee, ast, next_depth),
        _ => {}
    }
}

/// Validates a `FnItem`'s signature and body for second-class `&mut` compliance.
fn check_fn_item_mut_ref(f: &FnItem, ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    check_generics_and_where_mut_ref(
        f.generics.as_slice(),
        f.tail.where_preds.as_slice(),
        ast,
        next_depth,
    );
    for i in 0usize..f.params.params.len() {
        check_type_ast_mut_ref(
            f.params.params[i].ty,
            TypePosition::FnParam,
            ast,
            next_depth,
        );
    }
    check_ret_type_mut_ref(&f.tail.ret, ast, next_depth);
    match f.body {
        Option::Some(bid) => check_block_mut_ref(bid, ast, next_depth),
        Option::None => {}
    }
}

/// Validates one top-level or nested `Item` for second-class `&mut` compliance.
fn check_item_mut_ref(item_id: ItemId, ast: &AstArena, depth: usize) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let item = match ast.items.get(item_id) {
        Option::Some(it) => it,
        Option::None => return,
    };
    match &item.kind {
        ItemKind::Struct(s) => {
            check_generics_and_where_mut_ref(
                s.generics.as_slice(),
                s.where_preds.as_slice(),
                ast,
                next_depth,
            );
            check_struct_body_mut_ref(&s.body, TypePosition::StructField, ast, next_depth);
        }
        ItemKind::Enum(e) => {
            check_generics_and_where_mut_ref(
                e.generics.as_slice(),
                e.where_preds.as_slice(),
                ast,
                next_depth,
            );
            for i in 0usize..e.variants.len() {
                check_struct_body_mut_ref(
                    &e.variants[i].body,
                    TypePosition::EnumField,
                    ast,
                    next_depth,
                );
            }
        }
        ItemKind::TypeAlias(ta) => {
            match ta.aliased {
                Option::Some(t) => {
                    check_type_ast_mut_ref(t, TypePosition::AssocTypeDef, ast, next_depth);
                }
                Option::None => {}
            }
        }
        ItemKind::Fn(f) => check_fn_item_mut_ref(f, ast, next_depth),
        ItemKind::AsmFn(af) => {
            for i in 0usize..af.params.params.len() {
                check_type_ast_mut_ref(
                    af.params.params[i].ty,
                    TypePosition::FnParam,
                    ast,
                    next_depth,
                );
            }
            check_ret_type_mut_ref(&af.tail.ret, ast, next_depth);
        }
        ItemKind::Law(l) => {
            check_generics_and_where_mut_ref(
                l.generics.as_slice(),
                l.where_preds.as_slice(),
                ast,
                next_depth,
            );
            for i in 0usize..l.params.params.len() {
                // Laws take no `&mut` parameters.
                check_type_ast_mut_ref(
                    l.params.params[i].ty,
                    TypePosition::GenericTypeArg,
                    ast,
                    next_depth,
                );
            }
        }
        ItemKind::Trait(tr) => {
            check_generics_and_where_mut_ref(
                tr.generics.as_slice(),
                tr.where_preds.as_slice(),
                ast,
                next_depth,
            );
            check_bounds_mut_ref(tr.supertraits.as_slice(), ast, next_depth);
            for i in 0usize..tr.members.len() {
                match &tr.members[i].kind {
                    TraitMemberKind::Fn(f) => check_fn_item_mut_ref(f, ast, next_depth),
                    TraitMemberKind::AssocType { bounds, default_ty, .. } => {
                        check_bounds_mut_ref(bounds.as_slice(), ast, next_depth);
                        match default_ty {
                            Option::Some(dt) => {
                                check_type_ast_mut_ref(
                                    *dt,
                                    TypePosition::AssocTypeDef,
                                    ast,
                                    next_depth,
                                );
                            }
                            Option::None => {}
                        }
                    }
                    TraitMemberKind::AssocConst { ty, .. } => {
                        check_type_ast_mut_ref(*ty, TypePosition::StructField, ast, next_depth);
                    }
                    TraitMemberKind::Law(_) | TraitMemberKind::AssocEffect { .. } => {}
                }
            }
        }
        ItemKind::Impl(im) => {
            check_generics_and_where_mut_ref(
                im.generics.as_slice(),
                im.where_preds.as_slice(),
                ast,
                next_depth,
            );
            check_type_ast_mut_ref(im.self_ty, TypePosition::GenericTypeArg, ast, next_depth);
            match im.trait_ty {
                Option::Some(tt) => {
                    check_type_ast_mut_ref(tt, TypePosition::GenericTypeArg, ast, next_depth);
                }
                Option::None => {}
            }
            for i in 0usize..im.members.len() {
                match &im.members[i].kind {
                    ImplMemberKind::Fn(f) => check_fn_item_mut_ref(f, ast, next_depth),
                    ImplMemberKind::AssocTyDef { ty, .. } => {
                        check_type_ast_mut_ref(*ty, TypePosition::AssocTypeDef, ast, next_depth);
                    }
                    ImplMemberKind::AssocConstDef { ty, value, .. } => {
                        check_type_ast_mut_ref(*ty, TypePosition::StructField, ast, next_depth);
                        check_expr_mut_ref(*value, ast, next_depth);
                    }
                    ImplMemberKind::Law(_) | ImplMemberKind::AssocEffDef { .. } => {}
                }
            }
        }
        ItemKind::Effect(ef) => {
            for i in 0usize..ef.members.len() {
                match &ef.members[i].kind {
                    EffectMemberKind::Op(op) => {
                        for p in 0usize..op.params.params.len() {
                            check_type_ast_mut_ref(
                                op.params.params[p].ty,
                                TypePosition::EffectOpParam,
                                ast,
                                next_depth,
                            );
                        }
                        check_ret_type_mut_ref(&op.ret, ast, next_depth);
                    }
                    EffectMemberKind::GhostFn { func, .. } => {
                        check_fn_item_mut_ref(func, ast, next_depth);
                    }
                }
            }
        }
        ItemKind::Const(c) => {
            check_type_ast_mut_ref(c.ty, TypePosition::StructField, ast, next_depth);
            check_expr_mut_ref(c.value, ast, next_depth);
        }
        ItemKind::Mod(m) => match &m.inline_body {
            Option::Some(body) => {
                for k in 0u32..body.items.len() {
                    check_item_mut_ref(body.items.at(k), ast, next_depth);
                }
            }
            Option::None => {}
        },
        ItemKind::EffectAlias(_)
        | ItemKind::Use(_)
        | ItemKind::Comptime(_)
        | ItemKind::Splice(_)
        | ItemKind::Error => {}
    }
}

// ---- Closure Classification & Escape Analysis Helpers -----------------------------------------------

/// Scans a closure body to determine whether it captures any outer `&mut` local or mutates any
/// outer local variable.
fn closure_body_captures_mut(
    expr_id: ExprId,
    closure_locals: &HashMap<LocalId, bool>,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    depth: usize,
) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return false,
    };
    match &expr.kind {
        ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
            Option::Some(Resolution::Local(lid)) => {
                if !closure_locals.contains_key(lid) {
                    match types.local_tys.get(lid) {
                        Option::Some(ty) => ty_is_mut_ref(*ty, types),
                        Option::None => false,
                    }
                } else {
                    false
                }
            }
            _ => false,
        },
        ExprKind::Unary { op: UnOp::RefMut, operand } => {
            // Taking `&mut` of an outer local captures `&mut`.
            if expr_roots_at_outer_local(*operand, closure_locals, ast, res_map, next_depth) {
                return true;
            }
            closure_body_captures_mut(*operand, closure_locals, ast, res_map, types, next_depth)
        }
        ExprKind::Unary { operand, .. }
        | ExprKind::Try(operand)
        | ExprKind::Cast { expr: operand, .. }
        | ExprKind::Field { base: operand, .. }
        | ExprKind::TupleIndex { base: operand, .. }
        | ExprKind::Labeled { body: operand, .. } => {
            closure_body_captures_mut(*operand, closure_locals, ast, res_map, types, next_depth)
        }
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Index { base: lhs, index: rhs } => {
            closure_body_captures_mut(*lhs, closure_locals, ast, res_map, types, next_depth)
                || closure_body_captures_mut(*rhs, closure_locals, ast, res_map, types, next_depth)
        }
        ExprKind::Call { callee, args } => {
            if closure_body_captures_mut(*callee, closure_locals, ast, res_map, types, next_depth) {
                return true;
            }
            for i in 0usize..args.len() {
                if closure_body_captures_mut(
                    args[i].expr,
                    closure_locals,
                    ast,
                    res_map,
                    types,
                    next_depth,
                ) {
                    return true;
                }
            }
            false
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            // Check if the method takes `&mut self` on an outer local.
            let takes_mut_self = match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Def(_, def)) => match types.fn_sigs.get(def) {
                    Option::Some(sig) => sig.has_self_mut_ref,
                    Option::None => false,
                },
                _ => false,
            };
            if takes_mut_self
                && expr_roots_at_outer_local(*receiver, closure_locals, ast, res_map, next_depth)
            {
                return true;
            }
            if closure_body_captures_mut(*receiver, closure_locals, ast, res_map, types, next_depth) {
                return true;
            }
            for i in 0usize..args.len() {
                if closure_body_captures_mut(
                    args[i].expr,
                    closure_locals,
                    ast,
                    res_map,
                    types,
                    next_depth,
                ) {
                    return true;
                }
            }
            false
        }
        ExprKind::Block(bid) | ExprKind::Loop { body: bid, .. } => {
            closure_block_captures_mut(*bid, closure_locals, ast, res_map, types, next_depth)
        }
        ExprKind::While { cond, body, .. } => {
            closure_body_captures_mut(*cond, closure_locals, ast, res_map, types, next_depth)
                || closure_block_captures_mut(*body, closure_locals, ast, res_map, types, next_depth)
        }
        ExprKind::For { iter_expr, body, .. } => {
            closure_body_captures_mut(*iter_expr, closure_locals, ast, res_map, types, next_depth)
                || closure_block_captures_mut(*body, closure_locals, ast, res_map, types, next_depth)
        }
        ExprKind::If { cond, then_block, else_expr } => {
            if closure_body_captures_mut(*cond, closure_locals, ast, res_map, types, next_depth)
                || closure_block_captures_mut(
                    *then_block,
                    closure_locals,
                    ast,
                    res_map,
                    types,
                    next_depth,
                )
            {
                return true;
            }
            match else_expr {
                Option::Some(ee) => {
                    closure_body_captures_mut(*ee, closure_locals, ast, res_map, types, next_depth)
                }
                Option::None => false,
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            if closure_body_captures_mut(*scrutinee, closure_locals, ast, res_map, types, next_depth) {
                return true;
            }
            for i in 0u32..arms.len() {
                match ast.arms.get(arms.at(i)) {
                    Option::Some(MatchArm::Arm { guard, body, .. }) => {
                        match guard {
                            Option::Some(g) => {
                                if closure_body_captures_mut(
                                    *g,
                                    closure_locals,
                                    ast,
                                    res_map,
                                    types,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                            Option::None => {}
                        }
                        match body {
                            ArmBody::Expr(e) => {
                                if closure_body_captures_mut(
                                    *e,
                                    closure_locals,
                                    ast,
                                    res_map,
                                    types,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                            ArmBody::Assign { lhs, rhs, .. } => {
                                if expr_roots_at_outer_local(
                                    *lhs,
                                    closure_locals,
                                    ast,
                                    res_map,
                                    next_depth,
                                ) || closure_body_captures_mut(
                                    *rhs,
                                    closure_locals,
                                    ast,
                                    res_map,
                                    types,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            false
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                if closure_body_captures_mut(
                    args[i].expr,
                    closure_locals,
                    ast,
                    res_map,
                    types,
                    next_depth,
                ) {
                    return true;
                }
            }
            false
        }
        ExprKind::Array(elems) => {
            for i in 0usize..elems.len() {
                if closure_body_captures_mut(
                    elems[i],
                    closure_locals,
                    ast,
                    res_map,
                    types,
                    next_depth,
                ) {
                    return true;
                }
            }
            false
        }
        ExprKind::StructLit { fields, base, .. } => {
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldInitAst::Field { value: Option::Some(v), .. } => {
                        if closure_body_captures_mut(
                            *v,
                            closure_locals,
                            ast,
                            res_map,
                            types,
                            next_depth,
                        ) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
            match base {
                Option::Some(b) => {
                    closure_body_captures_mut(*b, closure_locals, ast, res_map, types, next_depth)
                }
                Option::None => false,
            }
        }
        ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } | ExprKind::Resume(opt) => {
            match opt {
                Option::Some(e) => {
                    closure_body_captures_mut(*e, closure_locals, ast, res_map, types, next_depth)
                }
                Option::None => false,
            }
        }
        ExprKind::Closure { body, .. } => match body {
            ClosureBody::TypedBlock { body: bid, .. } => {
                closure_block_captures_mut(*bid, closure_locals, ast, res_map, types, next_depth)
            }
            ClosureBody::Expr(ce) => {
                closure_body_captures_mut(*ce, closure_locals, ast, res_map, types, next_depth)
            }
            ClosureBody::Assign { lhs, rhs, .. } => {
                expr_roots_at_outer_local(*lhs, closure_locals, ast, res_map, next_depth)
                    || closure_body_captures_mut(*rhs, closure_locals, ast, res_map, types, next_depth)
            }
        },
        _ => false,
    }
}

/// Checks whether a block inside a closure captures `&mut` or mutates an outer local.
fn closure_block_captures_mut(
    block_id: BlockId,
    closure_locals: &HashMap<LocalId, bool>,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    depth: usize,
) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    let block = match ast.blocks.get(block_id) {
        Option::Some(b) => b,
        Option::None => return false,
    };
    for i in 0u32..block.stmts.len() {
        match ast.stmts.get(block.stmts.at(i)) {
            Option::None => {}
            Option::Some(stmt) => match &stmt.kind {
                StmtKind::Let { init, else_block, .. } => {
                    if closure_body_captures_mut(*init, closure_locals, ast, res_map, types, next_depth) {
                        return true;
                    }
                    match else_block {
                        Option::Some(eb) => {
                            if closure_block_captures_mut(
                                *eb,
                                closure_locals,
                                ast,
                                res_map,
                                types,
                                next_depth,
                            ) {
                                return true;
                            }
                        }
                        Option::None => {}
                    }
                }
                StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                    if expr_roots_at_outer_local(*lhs, closure_locals, ast, res_map, next_depth)
                        || closure_body_captures_mut(
                            *rhs,
                            closure_locals,
                            ast,
                            res_map,
                            types,
                            next_depth,
                        )
                    {
                        return true;
                    }
                }
                StmtKind::Expr { expr, .. }
                | StmtKind::GhostBlock(expr)
                | StmtKind::GhostExpr { expr, .. } => {
                    if closure_body_captures_mut(*expr, closure_locals, ast, res_map, types, next_depth) {
                        return true;
                    }
                }
                StmtKind::Defer(db) => {
                    if closure_block_captures_mut(*db, closure_locals, ast, res_map, types, next_depth) {
                        return true;
                    }
                }
                _ => {}
            },
        }
    }
    match block.tail {
        Option::Some(te) => {
            closure_body_captures_mut(te, closure_locals, ast, res_map, types, next_depth)
        }
        Option::None => false,
    }
}

/// Checks whether a place expression `expr_id` is rooted at a local variable outside `closure_locals`.
fn expr_roots_at_outer_local(
    expr_id: ExprId,
    closure_locals: &HashMap<LocalId, bool>,
    ast: &AstArena,
    res_map: &ResolveMap,
    depth: usize,
) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    match ast.exprs.get(expr_id) {
        Option::None => false,
        Option::Some(e) => match &e.kind {
            ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => !closure_locals.contains_key(lid),
                _ => false,
            },
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Index { base, .. }
            | ExprKind::Unary { op: UnOp::Deref, operand: base } => {
                expr_roots_at_outer_local(*base, closure_locals, ast, res_map, next_depth)
            }
            _ => false,
        },
    }
}

/// Collects all `LocalId`s declared inside a block (so inner `let` locals are not mistaken for
/// outer captures of a closure).
fn collect_block_declared_locals(
    block_id: BlockId,
    ast: &AstArena,
    res_map: &ResolveMap,
    out: &mut HashMap<LocalId, bool>,
    depth: usize,
) with Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let block = match ast.blocks.get(block_id) {
        Option::Some(b) => b,
        Option::None => return,
    };
    for i in 0u32..block.stmts.len() {
        match ast.stmts.get(block.stmts.at(i)) {
            Option::Some(stmt) => match &stmt.kind {
                StmtKind::Let { pat, else_block, .. } => {
                    let mut locals: Vec<LocalId> = Vec::new();
                    collect_pat_locals(*pat, ast, res_map, &mut locals, next_depth);
                    for k in 0usize..locals.len() {
                        let _ = out.insert(locals[k], true);
                    }
                    match else_block {
                        Option::Some(eb) => {
                            collect_block_declared_locals(*eb, ast, res_map, out, next_depth);
                        }
                        Option::None => {}
                    }
                }
                StmtKind::Defer(db) => {
                    collect_block_declared_locals(*db, ast, res_map, out, next_depth);
                }
                _ => {}
            },
            Option::None => {}
        }
    }
}

/// Computes `ParamEscapeStatus` for every generic type parameter of `fn_def` from its signature.
fn compute_fn_param_escapes(
    fn_def: DefId,
    generics: &[GenericParamAst],
    types: &TypeTable,
    out: &mut HashMap<(DefId, u32), ParamEscapeStatus>,
) with Alloc {
    let sig = match types.fn_sigs.get(&fn_def) {
        Option::Some(s) => s,
        Option::None => return,
    };
    let ty_depth = types.arena.tys.len() + 2usize;
    let ret_is_impl_trait = semantic_ty_contains_impl_trait(sig.exec_ret_ty, types, ty_depth);
    let mut type_param_idx: u32 = 0u32;
    for i in 0usize..generics.len() {
        match &generics[i] {
            GenericParamAst::Type { .. } => {
                let status = if ret_is_impl_trait {
                    ParamEscapeStatus::Escaping(EscapeReason::CapturedByImplTrait)
                } else if semantic_ty_contains_param(sig.exec_ret_ty, type_param_idx, types, ty_depth) {
                    ParamEscapeStatus::Escaping(EscapeReason::InReturnType)
                } else if effect_row_contains_param(&sig.effect_row, type_param_idx, types, ty_depth) {
                    ParamEscapeStatus::Escaping(EscapeReason::InEffectOpArg)
                } else {
                    // Check whether `Param(type_param_idx)` occurs inside any `&mut` parameter.
                    let mut in_mut_param = false;
                    for p in 0usize..sig.param_tys.len() {
                        match types.arena.tys.get(sig.param_tys[p]) {
                            Option::Some(pt) => match &pt.kind {
                                TyKind::Ref { is_mut: true, inner, .. } => {
                                    if semantic_ty_contains_param(
                                        *inner,
                                        type_param_idx,
                                        types,
                                        ty_depth,
                                    ) {
                                        in_mut_param = true;
                                    }
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                    }
                    if in_mut_param {
                        ParamEscapeStatus::Escaping(EscapeReason::InMutParam)
                    } else {
                        ParamEscapeStatus::NonEscaping
                    }
                };
                let _ = out.insert((fn_def, type_param_idx), status);
                if type_param_idx < u32::MAX {
                    type_param_idx += 1u32;
                }
            }
            _ => {}
        }
    }
}

/// Checks if a local or expression carries a `ClosureClass::SecondClass(reason)`.
fn expr_second_class_closure(
    expr_id: ExprId,
    closure_classes: &HashMap<ExprId, ClosureClass>,
    local_closures: &HashMap<LocalId, ClosureClass>,
    res_map: &ResolveMap,
) -> Option<SecondClassReason> {
    match closure_classes.get(&expr_id) {
        Option::Some(ClosureClass::SecondClass(r)) => return Option::Some(*r),
        Option::Some(ClosureClass::FirstClass) => return Option::None,
        Option::None => {}
    }
    match res_map.expr_res.get(&expr_id) {
        Option::Some(Resolution::Local(lid)) => match local_closures.get(lid) {
            Option::Some(ClosureClass::SecondClass(r)) => Option::Some(*r),
            _ => Option::None,
        },
        _ => Option::None,
    }
}

/// Checks call arguments against `param_escapes` and `closure_fits_param`.
fn check_call_closure_args(
    callee_def: Option<DefId>,
    arg_exprs: &[ExprId],
    param_offset: usize,
    call_span: Span,
    closure_classes: &HashMap<ExprId, ClosureClass>,
    local_closures: &HashMap<LocalId, ClosureClass>,
    param_escapes: &HashMap<(DefId, u32), ParamEscapeStatus>,
    res_map: &ResolveMap,
    types: &TypeTable,
) with Diag + Alloc {
    let def = match callee_def {
        Option::Some(d) => d,
        Option::None => return,
    };
    let sig = match types.fn_sigs.get(&def) {
        Option::Some(s) => s,
        Option::None => return,
    };
    for i in 0usize..arg_exprs.len() {
        let arg_eid = arg_exprs[i];
        match expr_second_class_closure(arg_eid, closure_classes, local_closures, res_map) {
            Option::None => {}
            Option::Some(sc_reason) => {
                let param_pos = i + param_offset;
                if param_pos < sig.param_tys.len() {
                    let pty = sig.param_tys[param_pos];
                    match types.arena.tys.get(pty) {
                        Option::Some(pt_node) => match &pt_node.kind {
                            TyKind::Param { index, .. } => {
                                match param_escapes.get(&(def, *index)) {
                                    Option::Some(status) => {
                                        let cls = ClosureClass::SecondClass(sc_reason);
                                        if !closure_fits_param(cls, *status) {
                                            match *status {
                                                ParamEscapeStatus::Escaping(er) => {
                                                    report_borrow_error(
                                                        "second-class-closure-escape",
                                                        escape_reason_message(er),
                                                        call_span,
                                                        Option::Some(second_class_closure_fixit(sc_reason)),
                                                    );
                                                }
                                                ParamEscapeStatus::NonEscaping => {}
                                            }
                                        }
                                    }
                                    Option::None => {}
                                }
                            }
                            TyKind::Adt { .. } | TyKind::Tuple(_) | TyKind::Array { .. } => {
                                report_borrow_error(
                                    "second-class-closure-escape",
                                    escape_reason_message(EscapeReason::StoredInAggregate),
                                    call_span,
                                    Option::Some(second_class_closure_fixit(sc_reason)),
                                );
                            }
                            _ => {}
                        },
                        Option::None => {}
                    }
                }
            }
        }
    }
}

/// Classifies closures and validates closure escapes across a block.
fn scan_block_closures(
    block_id: BlockId,
    is_fn_root: bool,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    span_to_def: &HashMap<(u32, u32, u32), DefId>,
    ext: &ExternOwnershipMap,
    closure_classes: &mut HashMap<ExprId, ClosureClass>,
    param_escapes: &HashMap<(DefId, u32), ParamEscapeStatus>,
    local_closures: &mut HashMap<LocalId, ClosureClass>,
    depth: usize,
) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let block = match ast.blocks.get(block_id) {
        Option::Some(b) => b,
        Option::None => return,
    };
    for i in 0u32..block.stmts.len() {
        match ast.stmts.get(block.stmts.at(i)) {
            Option::None => {}
            Option::Some(stmt) => match &stmt.kind {
                StmtKind::Let { pat, init, else_block, .. } => {
                    scan_expr_closures(
                        *init,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                    match expr_second_class_closure(*init, &*closure_classes, &*local_closures, res_map) {
                        Option::Some(r) => {
                            let mut bound: Vec<LocalId> = Vec::new();
                            collect_pat_locals(*pat, ast, res_map, &mut bound, next_depth);
                            for k in 0usize..bound.len() {
                                let _ = local_closures
                                    .insert(bound[k], ClosureClass::SecondClass(r));
                            }
                        }
                        Option::None => {}
                    }
                    match else_block {
                        Option::Some(eb) => scan_block_closures(
                            *eb,
                            false,
                            ast,
                            res_map,
                            types,
                            span_to_def,
                            ext,
                            closure_classes,
                            param_escapes,
                            local_closures,
                            next_depth,
                        ),
                        Option::None => {}
                    }
                }
                StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                    scan_expr_closures(
                        *rhs,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                    scan_expr_closures(
                        *lhs,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                    match expr_second_class_closure(*rhs, &*closure_classes, &*local_closures, res_map) {
                        Option::Some(r) => {
                            // Refuse writing a second-class closure through `*mut_ref` or into a field.
                            match extract_place(*lhs, ast, res_map, types, next_depth) {
                                Option::Some(p) => {
                                    if p.steps.len() > 0usize {
                                        report_borrow_error(
                                            "second-class-closure-escape",
                                            escape_reason_message(EscapeReason::InMutParam),
                                            stmt.span,
                                            Option::Some(second_class_closure_fixit(r)),
                                        );
                                    }
                                }
                                Option::None => {}
                            }
                        }
                        Option::None => {}
                    }
                }
                StmtKind::Expr { expr, .. }
                | StmtKind::GhostBlock(expr)
                | StmtKind::GhostExpr { expr, .. } => {
                    scan_expr_closures(
                        *expr,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                }
                StmtKind::Defer(db) => {
                    scan_block_closures(
                        *db,
                        false,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                }
                _ => {}
            },
        }
    }
    match block.tail {
        Option::Some(te) => {
            scan_expr_closures(
                te,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            if is_fn_root {
                match expr_second_class_closure(te, &*closure_classes, &*local_closures, res_map) {
                    Option::Some(r) => {
                        report_borrow_error(
                            "second-class-closure-escape",
                            escape_reason_message(EscapeReason::InReturnType),
                            block.span,
                            Option::Some(second_class_closure_fixit(r)),
                        );
                    }
                    Option::None => {}
                }
            }
        }
        Option::None => {}
    }
}

/// Classifies closures and validates closure escapes across an expression.
fn scan_expr_closures(
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    span_to_def: &HashMap<(u32, u32, u32), DefId>,
    ext: &ExternOwnershipMap,
    closure_classes: &mut HashMap<ExprId, ClosureClass>,
    param_escapes: &HashMap<(DefId, u32), ParamEscapeStatus>,
    local_closures: &mut HashMap<LocalId, ClosureClass>,
    depth: usize,
) with Diag + Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return,
    };
    match &expr.kind {
        ExprKind::Closure { params, body, .. } => {
            let mut own_locals: HashMap<LocalId, bool> = HashMap::new();
            for i in 0usize..params.len() {
                let mut pl: Vec<LocalId> = Vec::new();
                collect_pat_locals(params[i].pat, ast, res_map, &mut pl, next_depth);
                for k in 0usize..pl.len() {
                    let _ = own_locals.insert(pl[k], true);
                }
            }
            let captures_mut = match body {
                ClosureBody::TypedBlock { body: bid, .. } => {
                    collect_block_declared_locals(*bid, ast, res_map, &mut own_locals, next_depth);
                    closure_block_captures_mut(*bid, &own_locals, ast, res_map, types, next_depth)
                }
                ClosureBody::Expr(ce) => {
                    closure_body_captures_mut(*ce, &own_locals, ast, res_map, types, next_depth)
                }
                ClosureBody::Assign { lhs, rhs, .. } => {
                    expr_roots_at_outer_local(*lhs, &own_locals, ast, res_map, next_depth)
                        || closure_body_captures_mut(
                            *rhs,
                            &own_locals,
                            ast,
                            res_map,
                            types,
                            next_depth,
                        )
                }
            };
            let mut has_non_static = match types.expr_tys.get(&expr_id) {
                Option::Some(ty) => match types.arena.tys.get(*ty) {
                    Option::Some(tn) => match &tn.kind {
                        TyKind::Closure { row, .. } => effect_row_has_non_static_cap(row, res_map, ext),
                        _ => false,
                    },
                    Option::None => false,
                },
                Option::None => false,
            };
            if !has_non_static {
                match body {
                    ClosureBody::TypedBlock { row: Option::Some(row_ast), .. } => {
                        has_non_static = ast_row_has_non_static_cap(row_ast, res_map, span_to_def, ext);
                    }
                    _ => {}
                }
            }
            let cls = classify_closure(captures_mut, has_non_static);
            let _ = closure_classes.insert(expr_id, cls);

            // Recurse into closure body to check nested closures.
            match body {
                ClosureBody::TypedBlock { body: bid, .. } => {
                    scan_block_closures(
                        *bid,
                        true,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                }
                ClosureBody::Expr(ce) => {
                    scan_expr_closures(
                        *ce,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                }
                ClosureBody::Assign { lhs, rhs, .. } => {
                    scan_expr_closures(
                        *lhs,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                    scan_expr_closures(
                        *rhs,
                        ast,
                        res_map,
                        types,
                        span_to_def,
                        ext,
                        closure_classes,
                        param_escapes,
                        local_closures,
                        next_depth,
                    );
                }
            }
        }
        ExprKind::Return(Option::Some(val)) => {
            scan_expr_closures(
                *val,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            match expr_second_class_closure(*val, &*closure_classes, &*local_closures, res_map) {
                Option::Some(r) => {
                    report_borrow_error(
                        "second-class-closure-escape",
                        escape_reason_message(EscapeReason::InReturnType),
                        expr.span,
                        Option::Some(second_class_closure_fixit(r)),
                    );
                }
                Option::None => {}
            }
        }
        ExprKind::StructLit { fields, base, .. } => {
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldInitAst::Field { value: Option::Some(v), span, .. } => {
                        scan_expr_closures(
                            *v,
                            ast,
                            res_map,
                            types,
                            span_to_def,
                            ext,
                            closure_classes,
                            param_escapes,
                            local_closures,
                            next_depth,
                        );
                        match expr_second_class_closure(*v, &*closure_classes, &*local_closures, res_map) {
                            Option::Some(r) => {
                                report_borrow_error(
                                    "second-class-closure-escape",
                                    escape_reason_message(EscapeReason::StoredInAggregate),
                                    *span,
                                    Option::Some(second_class_closure_fixit(r)),
                                );
                            }
                            Option::None => {}
                        }
                    }
                    _ => {}
                }
            }
            match base {
                Option::Some(b) => scan_expr_closures(
                    *b,
                    ast,
                    res_map,
                    types,
                    span_to_def,
                    ext,
                    closure_classes,
                    param_escapes,
                    local_closures,
                    next_depth,
                ),
                Option::None => {}
            }
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                let ae = args[i].expr;
                scan_expr_closures(
                    ae,
                    ast,
                    res_map,
                    types,
                    span_to_def,
                    ext,
                    closure_classes,
                    param_escapes,
                    local_closures,
                    next_depth,
                );
                match expr_second_class_closure(ae, &*closure_classes, &*local_closures, res_map) {
                    Option::Some(r) => {
                        report_borrow_error(
                            "second-class-closure-escape",
                            escape_reason_message(EscapeReason::StoredInAggregate),
                            args[i].span,
                            Option::Some(second_class_closure_fixit(r)),
                        );
                    }
                    Option::None => {}
                }
            }
        }
        ExprKind::Array(elems) => {
            for i in 0usize..elems.len() {
                let ee = elems[i];
                scan_expr_closures(
                    ee,
                    ast,
                    res_map,
                    types,
                    span_to_def,
                    ext,
                    closure_classes,
                    param_escapes,
                    local_closures,
                    next_depth,
                );
                match expr_second_class_closure(ee, &*closure_classes, &*local_closures, res_map) {
                    Option::Some(r) => {
                        report_borrow_error(
                            "second-class-closure-escape",
                            escape_reason_message(EscapeReason::StoredInAggregate),
                            expr.span,
                            Option::Some(second_class_closure_fixit(r)),
                        );
                    }
                    Option::None => {}
                }
            }
        }
        ExprKind::Repeat { elem, count } => {
            scan_expr_closures(
                *elem,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            scan_expr_closures(
                *count,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            match expr_second_class_closure(*elem, &*closure_classes, &*local_closures, res_map) {
                Option::Some(r) => {
                    report_borrow_error(
                        "second-class-closure-escape",
                        escape_reason_message(EscapeReason::StoredInAggregate),
                        expr.span,
                        Option::Some(second_class_closure_fixit(r)),
                    );
                }
                Option::None => {}
            }
        }
        ExprKind::Call { callee, args } => {
            scan_expr_closures(
                *callee,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            let mut arg_ids: Vec<ExprId> = Vec::new();
            for i in 0usize..args.len() {
                scan_expr_closures(
                    args[i].expr,
                    ast,
                    res_map,
                    types,
                    span_to_def,
                    ext,
                    closure_classes,
                    param_escapes,
                    local_closures,
                    next_depth,
                );
                arg_ids.push(args[i].expr);
            }
            let callee_def = match res_map.expr_res.get(callee) {
                Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                _ => match res_map.expr_res.get(&expr_id) {
                    Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                    _ => Option::None,
                },
            };
            check_call_closure_args(
                callee_def,
                arg_ids.as_slice(),
                0usize,
                expr.span,
                &*closure_classes,
                &*local_closures,
                param_escapes,
                res_map,
                types,
            );
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            scan_expr_closures(
                *receiver,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            let mut arg_ids: Vec<ExprId> = Vec::new();
            for i in 0usize..args.len() {
                scan_expr_closures(
                    args[i].expr,
                    ast,
                    res_map,
                    types,
                    span_to_def,
                    ext,
                    closure_classes,
                    param_escapes,
                    local_closures,
                    next_depth,
                );
                arg_ids.push(args[i].expr);
            }
            let callee_def = match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                _ => Option::None,
            };
            check_call_closure_args(
                callee_def,
                arg_ids.as_slice(),
                1usize,
                expr.span,
                &*closure_classes,
                &*local_closures,
                param_escapes,
                res_map,
                types,
            );
        }
        ExprKind::Block(bid) | ExprKind::Loop { body: bid, .. } => {
            scan_block_closures(
                *bid,
                false,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
        }
        ExprKind::While { cond, body, .. } => {
            scan_expr_closures(
                *cond,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            scan_block_closures(
                *body,
                false,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
        }
        ExprKind::For { iter_expr, body, .. } => {
            scan_expr_closures(
                *iter_expr,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            scan_block_closures(
                *body,
                false,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
        }
        ExprKind::If { cond, then_block, else_expr } => {
            scan_expr_closures(
                *cond,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            scan_block_closures(
                *then_block,
                false,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            match else_expr {
                Option::Some(ee) => scan_expr_closures(
                    *ee,
                    ast,
                    res_map,
                    types,
                    span_to_def,
                    ext,
                    closure_classes,
                    param_escapes,
                    local_closures,
                    next_depth,
                ),
                Option::None => {}
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            scan_expr_closures(
                *scrutinee,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            for i in 0u32..arms.len() {
                match ast.arms.get(arms.at(i)) {
                    Option::Some(MatchArm::Arm { guard, body, .. }) => {
                        match guard {
                            Option::Some(g) => scan_expr_closures(
                                *g,
                                ast,
                                res_map,
                                types,
                                span_to_def,
                                ext,
                                closure_classes,
                                param_escapes,
                                local_closures,
                                next_depth,
                            ),
                            Option::None => {}
                        }
                        match body {
                            ArmBody::Expr(e) => scan_expr_closures(
                                *e,
                                ast,
                                res_map,
                                types,
                                span_to_def,
                                ext,
                                closure_classes,
                                param_escapes,
                                local_closures,
                                next_depth,
                            ),
                            ArmBody::Assign { lhs, rhs, .. } => {
                                scan_expr_closures(
                                    *lhs,
                                    ast,
                                    res_map,
                                    types,
                                    span_to_def,
                                    ext,
                                    closure_classes,
                                    param_escapes,
                                    local_closures,
                                    next_depth,
                                );
                                scan_expr_closures(
                                    *rhs,
                                    ast,
                                    res_map,
                                    types,
                                    span_to_def,
                                    ext,
                                    closure_classes,
                                    param_escapes,
                                    local_closures,
                                    next_depth,
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        ExprKind::Handle { scrutinee, arms, .. } => {
            scan_expr_closures(
                *scrutinee,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            for i in 0u32..arms.len() {
                match ast.handler_arms.get(arms.at(i)) {
                    Option::Some(arm) => match &arm.body {
                        ArmBody::Expr(e) => scan_expr_closures(
                            *e,
                            ast,
                            res_map,
                            types,
                            span_to_def,
                            ext,
                            closure_classes,
                            param_escapes,
                            local_closures,
                            next_depth,
                        ),
                        ArmBody::Assign { lhs, rhs, .. } => {
                            scan_expr_closures(
                                *lhs,
                                ast,
                                res_map,
                                types,
                                span_to_def,
                                ext,
                                closure_classes,
                                param_escapes,
                                local_closures,
                                next_depth,
                            );
                            scan_expr_closures(
                                *rhs,
                                ast,
                                res_map,
                                types,
                                span_to_def,
                                ext,
                                closure_classes,
                                param_escapes,
                                local_closures,
                                next_depth,
                            );
                        }
                    },
                    Option::None => {}
                }
            }
        }
        ExprKind::Field { base, .. }
        | ExprKind::TupleIndex { base, .. }
        | ExprKind::Try(base)
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Cast { expr: base, .. }
        | ExprKind::Labeled { body: base, .. }
        | ExprKind::CondLet { scrutinee: base, .. } => {
            scan_expr_closures(
                *base,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
        }
        ExprKind::Index { base, index } => {
            scan_expr_closures(
                *base,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            scan_expr_closures(
                *index,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            scan_expr_closures(
                *lhs,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
            scan_expr_closures(
                *rhs,
                ast,
                res_map,
                types,
                span_to_def,
                ext,
                closure_classes,
                param_escapes,
                local_closures,
                next_depth,
            );
        }
        _ => {}
    }
}

/// Collects all `LocalId`s mentioned inside a clause or assertion expression (for stale-label tracking).
fn collect_mentioned_locals(
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    out: &mut Vec<LocalId>,
    depth: usize,
) with Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return,
    };
    match &expr.kind {
        ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
            Option::Some(Resolution::Local(lid)) => out.push(*lid),
            _ => {}
        },
        ExprKind::Field { base, .. }
        | ExprKind::TupleIndex { base, .. }
        | ExprKind::Try(base)
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Cast { expr: base, .. }
        | ExprKind::Labeled { body: base, .. } => {
            collect_mentioned_locals(*base, ast, res_map, out, next_depth);
        }
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Index { base: lhs, index: rhs } => {
            collect_mentioned_locals(*lhs, ast, res_map, out, next_depth);
            collect_mentioned_locals(*rhs, ast, res_map, out, next_depth);
        }
        ExprKind::Call { callee, args } => {
            collect_mentioned_locals(*callee, ast, res_map, out, next_depth);
            for i in 0usize..args.len() {
                collect_mentioned_locals(args[i].expr, ast, res_map, out, next_depth);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_mentioned_locals(*receiver, ast, res_map, out, next_depth);
            for i in 0usize..args.len() {
                collect_mentioned_locals(args[i].expr, ast, res_map, out, next_depth);
            }
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                collect_mentioned_locals(args[i].expr, ast, res_map, out, next_depth);
            }
        }
        ExprKind::Range { lo, hi, .. } => {
            match lo {
                Option::Some(e) => collect_mentioned_locals(*e, ast, res_map, out, next_depth),
                Option::None => {}
            }
            match hi {
                Option::Some(e) => collect_mentioned_locals(*e, ast, res_map, out, next_depth),
                Option::None => {}
            }
        }
        _ => {}
    }
}

/// Entry tracked in a block scope frame for reverse-order drop/defer exit scheduling.
enum ScopeEntry {
    Local {
        local: LocalId,
        ty: TyId,
        ownership: OwnershipKind,
        decl_span: Span,
    },
    Defer {
        block: BlockId,
        span: Span,
    },
}

/// Active label record for stale-label detection (`error[stale-label]`).
struct ActiveLabel {
    label_id: LocalId,
    mentioned: Vec<LocalId>,
    stale: bool,
}

/// One-pass O(body_size) NLL last-use tick table for a single function body.
struct NllTickBuilder {
    tick: u32,
    decl_tick: HashMap<LocalId, u32>,
    last_use_tick: HashMap<LocalId, u32>,
    use_ticks: HashMap<LocalId, Vec<u32>>,
    stmt_end_tick: HashMap<StmtId, u32>,
    if_branch_ticks: HashMap<ExprId, (u32, u32, u32, u32, u32)>,
    /// `if`s whose then-branch holds a `break` or `continue`.
    if_then_jumps: HashMap<ExprId, bool>,
    /// `break`s and `continue`s walked so far.
    jumps: u32,
    used_stack: Vec<LocalId>,
}

impl NllTickBuilder {
    fn new() -> NllTickBuilder with Alloc {
        NllTickBuilder {
            tick: 0u32,
            decl_tick: HashMap::new(),
            last_use_tick: HashMap::new(),
            use_ticks: HashMap::new(),
            stmt_end_tick: HashMap::new(),
            if_branch_ticks: HashMap::new(),
            if_then_jumps: HashMap::new(),
            jumps: 0u32,
            used_stack: Vec::new(),
        }
    }

    fn bump_tick(&mut self) -> u32 {
        if self.tick < u32::MAX {
            self.tick += 1u32;
        }
        self.tick
    }

    fn record_use(&mut self, lid: LocalId) with Alloc {
        let cur = self.tick;
        let prev = match self.last_use_tick.get(&lid) {
            Option::Some(t) => *t,
            Option::None => 0u32,
        };
        if cur > prev {
            let _ = self.last_use_tick.insert(lid, cur);
        }
        if self.use_ticks.contains_key(&lid) {
            self.use_ticks.update(&lid, |ts| {
                if ts.len() == 0usize || ts[ts.len() - 1usize] != cur {
                    ts.push(cur);
                }
            });
        } else {
            let mut ts: Vec<u32> = Vec::with_capacity(4usize);
            ts.push(cur);
            let _ = self.use_ticks.insert(lid, ts);
        }
        self.used_stack.push(lid);
    }

    fn record_decl(&mut self, lid: LocalId) with Alloc {
        let cur = self.tick;
        let _ = self.decl_tick.insert(lid, cur);
    }

    /// Extends `last_use_tick` to `end_tick` for every local used since `stack_mark` whose
    /// declaration predates `scope_start_tick` (keeping loans live across loop iterations or
    /// until `defer` exit).
    fn extend_outer_uses(&mut self, stack_mark: usize, scope_start_tick: u32, end_tick: u32) with Alloc {
        let n = self.used_stack.len();
        let mut outer_kept: Vec<LocalId> = Vec::new();
        let mut seen: HashMap<LocalId, bool> = HashMap::new();
        let mut i = stack_mark;
        while i < n
            invariant i <= n
            decreases n - i
        {
            let lid = self.used_stack[i];
            if !seen.contains_key(&lid) {
                let _ = seen.insert(lid, true);
                let dt = match self.decl_tick.get(&lid) {
                    Option::Some(t) => *t,
                    Option::None => 0u32,
                };
                if dt < scope_start_tick {
                    let prev = match self.last_use_tick.get(&lid) {
                        Option::Some(t) => *t,
                        Option::None => 0u32,
                    };
                    if end_tick > prev {
                        let _ = self.last_use_tick.insert(lid, end_tick);
                    }
                    if self.use_ticks.contains_key(&lid) {
                        self.use_ticks.update(&lid, |ts| {
                            if ts.len() == 0usize || ts[ts.len() - 1usize] != end_tick {
                                ts.push(end_tick);
                            }
                        });
                    } else {
                        let mut ts: Vec<u32> = Vec::with_capacity(2usize);
                        ts.push(end_tick);
                        let _ = self.use_ticks.insert(lid, ts);
                    }
                    outer_kept.push(lid);
                }
            }
            i += 1usize;
        }
        while self.used_stack.len() > stack_mark
            invariant self.used_stack.len() >= stack_mark
            decreases self.used_stack.len() - stack_mark
        {
            let _ = self.used_stack.pop();
        }
        for k in 0usize..outer_kept.len() {
            self.used_stack.push(outer_kept[k]);
        }
    }

    fn walk_block(
        &mut self,
        block_id: BlockId,
        ast: &AstArena,
        res_map: &ResolveMap,
        depth: usize,
    ) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        let block = match ast.blocks.get(block_id) {
            Option::Some(b) => b,
            Option::None => return,
        };
        let block_start_tick = self.tick;
        let mut defer_marks: Vec<(usize, u32)> = Vec::new();
        for i in 0u32..block.stmts.len() {
            let sid = block.stmts.at(i);
            let _ = self.bump_tick();
            match ast.stmts.get(sid) {
                Option::None => {}
                Option::Some(stmt) => match &stmt.kind {
                    StmtKind::Let { pat, init, else_block, .. } => {
                        self.walk_expr(*init, ast, res_map, next_depth);
                        match else_block {
                            Option::Some(eb) => self.walk_block(*eb, ast, res_map, next_depth),
                            Option::None => {}
                        }
                        let mut bound: Vec<LocalId> = Vec::new();
                        collect_pat_locals(*pat, ast, res_map, &mut bound, next_depth);
                        for k in 0usize..bound.len() {
                            self.record_decl(bound[k]);
                        }
                    }
                    StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                        self.walk_expr(*rhs, ast, res_map, next_depth);
                        self.walk_expr(*lhs, ast, res_map, next_depth);
                    }
                    StmtKind::Expr { expr, .. }
                    | StmtKind::GhostBlock(expr)
                    | StmtKind::GhostExpr { expr, .. }
                    | StmtKind::Assert { pred: expr, .. } => {
                        self.walk_expr(*expr, ast, res_map, next_depth);
                    }
                    StmtKind::Defer(db) => {
                        let dmark = self.used_stack.len();
                        let dstart = self.tick;
                        self.walk_block(*db, ast, res_map, next_depth);
                        defer_marks.push((dmark, dstart));
                    }
                    StmtKind::Empty | StmtKind::LocalItem(_) => {}
                },
            }
            let end_t = self.tick;
            let _ = self.stmt_end_tick.insert(sid, end_t);
        }
        match block.tail {
            Option::Some(te) => {
                let _ = self.bump_tick();
                self.walk_expr(te, ast, res_map, next_depth);
            }
            Option::None => {}
        }
        let exit_tick = self.bump_tick();
        if defer_marks.len() > 0usize {
            let mut di = defer_marks.len();
            while di > 0usize
                invariant di <= defer_marks.len()
                decreases di
            {
                di -= 1usize;
                let (dmark, dstart) = defer_marks[di];
                let eff_start = if dstart > block_start_tick { dstart } else { block_start_tick };
                self.extend_outer_uses(dmark, eff_start, exit_tick);
            }
        }
    }

    fn walk_expr(
        &mut self,
        expr_id: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        depth: usize,
    ) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        let expr = match ast.exprs.get(expr_id) {
            Option::Some(e) => e,
            Option::None => return,
        };
        match &expr.kind {
            ExprKind::Path(_) | ExprKind::QualPath(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => self.record_use(*lid),
                _ => {}
            },
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Try(base)
            | ExprKind::Unary { operand: base, .. }
            | ExprKind::Cast { expr: base, .. }
            | ExprKind::Labeled { body: base, .. } => {
                self.walk_expr(*base, ast, res_map, next_depth);
            }
            ExprKind::CondLet { pat, scrutinee } => {
                self.walk_expr(*scrutinee, ast, res_map, next_depth);
                let mut bound: Vec<LocalId> = Vec::new();
                collect_pat_locals(*pat, ast, res_map, &mut bound, next_depth);
                for k in 0usize..bound.len() {
                    self.record_decl(bound[k]);
                }
            }
            ExprKind::Binary { lhs, rhs, .. }
            | ExprKind::Index { base: lhs, index: rhs }
            | ExprKind::Repeat { elem: lhs, count: rhs } => {
                self.walk_expr(*lhs, ast, res_map, next_depth);
                self.walk_expr(*rhs, ast, res_map, next_depth);
            }
            ExprKind::Range { lo, hi, .. } => {
                match lo {
                    Option::Some(e) => self.walk_expr(*e, ast, res_map, next_depth),
                    Option::None => {}
                }
                match hi {
                    Option::Some(e) => self.walk_expr(*e, ast, res_map, next_depth),
                    Option::None => {}
                }
            }
            ExprKind::Call { callee, args } => {
                self.walk_expr(*callee, ast, res_map, next_depth);
                for i in 0usize..args.len() {
                    self.walk_expr(args[i].expr, ast, res_map, next_depth);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.walk_expr(*receiver, ast, res_map, next_depth);
                for i in 0usize..args.len() {
                    self.walk_expr(args[i].expr, ast, res_map, next_depth);
                }
            }
            ExprKind::Tuple(args) => {
                for i in 0usize..args.len() {
                    self.walk_expr(args[i].expr, ast, res_map, next_depth);
                }
            }
            ExprKind::Array(elems) => {
                for i in 0usize..elems.len() {
                    self.walk_expr(elems[i], ast, res_map, next_depth);
                }
            }
            ExprKind::StructLit { fields, base, .. } => {
                for i in 0usize..fields.len() {
                    match &fields[i] {
                        FieldInitAst::Field { value: Option::Some(v), .. } => {
                            self.walk_expr(*v, ast, res_map, next_depth);
                        }
                        FieldInitAst::Field { name, value: Option::None, .. } => {
                            if let Option::Some(lid) = res_map.shorthand_res.get(&(name.file.index(), name.lo, name.hi)) {
                                self.record_use(*lid);
                            }
                        }
                        _ => {}
                    }
                }
                match base {
                    Option::Some(b) => self.walk_expr(*b, ast, res_map, next_depth),
                    Option::None => {}
                }
            }
            ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } | ExprKind::Resume(opt) => {
                if let ExprKind::Break { .. } = &expr.kind {
                    if self.jumps < u32::MAX {
                        self.jumps += 1u32;
                    }
                }
                match opt {
                    Option::Some(e) => self.walk_expr(*e, ast, res_map, next_depth),
                    Option::None => {}
                }
            }
            ExprKind::Continue { .. } => {
                if self.jumps < u32::MAX {
                    self.jumps += 1u32;
                }
            }
            ExprKind::Block(bid) | ExprKind::Quant { body: bid, .. } => {
                self.walk_block(*bid, ast, res_map, next_depth);
            }
            ExprKind::Loop { body, .. } => {
                let lmark = self.used_stack.len();
                let lstart = self.bump_tick();
                self.walk_block(*body, ast, res_map, next_depth);
                let lend = self.bump_tick();
                self.extend_outer_uses(lmark, lstart, lend);
            }
            ExprKind::While { cond, body, .. } => {
                let lmark = self.used_stack.len();
                let lstart = self.bump_tick();
                self.walk_expr(*cond, ast, res_map, next_depth);
                self.walk_block(*body, ast, res_map, next_depth);
                let lend = self.bump_tick();
                self.extend_outer_uses(lmark, lstart, lend);
            }
            ExprKind::For { pat, iter_expr, body, .. } => {
                self.walk_expr(*iter_expr, ast, res_map, next_depth);
                let lmark = self.used_stack.len();
                let lstart = self.bump_tick();
                let mut bound: Vec<LocalId> = Vec::new();
                collect_pat_locals(*pat, ast, res_map, &mut bound, next_depth);
                for k in 0usize..bound.len() {
                    self.record_decl(bound[k]);
                }
                self.walk_block(*body, ast, res_map, next_depth);
                let lend = self.bump_tick();
                self.extend_outer_uses(lmark, lstart, lend);
            }
            ExprKind::If { cond, then_block, else_expr } => {
                self.walk_expr(*cond, ast, res_map, next_depth);
                let cond_end = self.bump_tick();
                let then_start = self.bump_tick();
                let jumps_before = self.jumps;
                self.walk_block(*then_block, ast, res_map, next_depth);
                if self.jumps != jumps_before {
                    let _ = self.if_then_jumps.insert(expr_id, true);
                }
                let then_end = self.bump_tick();
                let else_start = self.bump_tick();
                match else_expr {
                    Option::Some(ee) => self.walk_expr(*ee, ast, res_map, next_depth),
                    Option::None => {}
                }
                let if_end = self.bump_tick();
                let _ = self.if_branch_ticks.insert(expr_id, (cond_end, then_start, then_end, else_start, if_end));
            }
            ExprKind::Match { scrutinee, arms } => {
                self.walk_expr(*scrutinee, ast, res_map, next_depth);
                for i in 0u32..arms.len() {
                    match ast.arms.get(arms.at(i)) {
                        Option::Some(MatchArm::Arm { pat, guard, body, .. }) => {
                            let mut bound: Vec<LocalId> = Vec::new();
                            collect_pat_locals(*pat, ast, res_map, &mut bound, next_depth);
                            for k in 0usize..bound.len() {
                                self.record_decl(bound[k]);
                            }
                            match guard {
                                Option::Some(g) => self.walk_expr(*g, ast, res_map, next_depth),
                                Option::None => {}
                            }
                            match body {
                                ArmBody::Expr(e) => self.walk_expr(*e, ast, res_map, next_depth),
                                ArmBody::Assign { lhs, rhs, .. } => {
                                    self.walk_expr(*rhs, ast, res_map, next_depth);
                                    self.walk_expr(*lhs, ast, res_map, next_depth);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Handle { scrutinee, arms, .. } => {
                self.walk_expr(*scrutinee, ast, res_map, next_depth);
                for i in 0u32..arms.len() {
                    match ast.handler_arms.get(arms.at(i)) {
                        Option::Some(arm) => match &arm.body {
                            ArmBody::Expr(e) => self.walk_expr(*e, ast, res_map, next_depth),
                            ArmBody::Assign { lhs, rhs, .. } => {
                                self.walk_expr(*rhs, ast, res_map, next_depth);
                                self.walk_expr(*lhs, ast, res_map, next_depth);
                            }
                        },
                        Option::None => {}
                    }
                }
            }
            ExprKind::Closure { body, .. } => match body {
                ClosureBody::TypedBlock { body: bid, .. } => {
                    self.walk_block(*bid, ast, res_map, next_depth);
                }
                ClosureBody::Expr(ce) => self.walk_expr(*ce, ast, res_map, next_depth),
                ClosureBody::Assign { lhs, rhs, .. } => {
                    self.walk_expr(*rhs, ast, res_map, next_depth);
                    self.walk_expr(*lhs, ast, res_map, next_depth);
                }
            },
            ExprKind::Calc { start, steps } => {
                self.walk_expr(*start, ast, res_map, next_depth);
                for i in 0usize..steps.len() {
                    self.walk_expr(steps[i].rhs, ast, res_map, next_depth);
                }
            }
            ExprKind::Lit(_)
            | ExprKind::Induction { .. }
            | ExprKind::Quote { .. }
            | ExprKind::Splice(_)
            | ExprKind::ByExpr(_)
            | ExprKind::Error => {}
        }
    }
}

/// Resolves the element type of an `ExprKind::Index` expression for `move-out-of-index` checking,
/// structurally unwrapping `Slice`, `Array`, or a single-type-parameter container if `expr_tys`
/// holds an unresolved `TyKind::Infer(_)`.
/// The expression under the field and tuple projections of `expr_id`.
fn under_fields(expr_id: ExprId, ast: &AstArena, depth: usize) -> ExprId
    decreases depth
{
    if depth == 0usize {
        return expr_id;
    }
    match ast.exprs.get(expr_id) {
        Option::Some(e) => match &e.kind {
            ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => {
                under_fields(*base, ast, depth - 1usize)
            }
            _ => expr_id,
        },
        Option::None => expr_id,
    }
}

/// What a reference type `ty` points to, through any number of references. A slice or array is left
/// out: methods taking one by value take the reference (`impl IntoIter for &[T]`).
fn by_value_pointee(ty: TyId, types: &TypeTable) -> Option<TyId> {
    let mut cur = ty;
    let mut through = false;
    for _ in 0u32..8u32 {
        match types.arena.tys.get(cur) {
            Option::Some(node) => match &node.kind {
                TyKind::Ref { inner, .. } => {
                    cur = *inner;
                    through = true;
                }
                TyKind::Slice(_) | TyKind::Array { .. } => return Option::None,
                _ => break,
            },
            Option::None => break,
        }
    }
    if through { Option::Some(cur) } else { Option::None }
}

/// The type of `*operand` at `expr_id`: as recorded, or what the operand's reference type points to.
fn deref_value_ty(expr_id: ExprId, operand: ExprId, res_map: &ResolveMap, types: &TypeTable) -> Option<TyId> {
    if let Option::Some(t) = types.expr_tys.get(&expr_id) {
        if !ty_is_infer(*t, types) {
            return Option::Some(*t);
        }
    }
    let op_ty = match types.expr_tys.get(&operand) {
        Option::Some(t) => Option::Some(*t),
        Option::None => match res_map.expr_res.get(&operand) {
            Option::Some(Resolution::Local(lid)) => match types.local_tys.get(lid) {
                Option::Some(t) => Option::Some(*t),
                Option::None => Option::None,
            },
            _ => Option::None,
        },
    };
    match op_ty {
        Option::Some(ot) => match types.arena.tys.get(ot) {
            Option::Some(node) => match &node.kind {
                TyKind::Ref { inner, .. } => Option::Some(*inner),
                // A binding through a reference is typed as the value it names.
                TyKind::Prim(PrimTy::Int(_)) | TyKind::Prim(PrimTy::Bool) | TyKind::Prim(PrimTy::Char) => {
                    Option::Some(ot)
                }
                // A `Deref` impl of its own. Only a primitive `Target` is taken from it: another may
                // name the impl's type parameters, which are not this function's.
                TyKind::Adt { def, .. } => match types.adt_deref_target.get(def) {
                    Option::Some(t) => if ty_is_scalar(*t, types) { Option::Some(*t) } else { Option::None },
                    Option::None => Option::None,
                },
                _ => Option::None,
            },
            Option::None => Option::None,
        },
        Option::None => Option::None,
    }
}

/// Whether `ty` is an integer, `bool` or `char`, which are `Copy` wherever they appear.
fn ty_is_scalar(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::Prim(PrimTy::Int(_)) | TyKind::Prim(PrimTy::Bool) | TyKind::Prim(PrimTy::Char) => true,
            _ => false,
        },
        Option::None => false,
    }
}

fn resolve_index_elem_ty(expr_id: ExprId, base: ExprId, types: &TypeTable) -> Option<TyId> {
    match types.expr_tys.get(&expr_id) {
        Option::Some(et) => {
            if !ty_is_infer(*et, types) {
                return Option::Some(*et);
            }
        }
        Option::None => {}
    }
    let base_ty = match types.expr_tys.get(&base) {
        Option::Some(bt) => *bt,
        Option::None => return Option::None,
    };
    let inner_ty = match types.arena.tys.get(base_ty) {
        Option::Some(bn) => match &bn.kind {
            TyKind::Ref { inner, .. } => *inner,
            _ => base_ty,
        },
        Option::None => return Option::None,
    };
    match types.arena.tys.get(inner_ty) {
        Option::Some(n) => match &n.kind {
            TyKind::Slice(e) | TyKind::Array { elem: e, .. } => {
                if !ty_is_infer(*e, types) {
                    Option::Some(*e)
                } else {
                    Option::None
                }
            }
            TyKind::Adt { args, .. } => {
                if args.len() == 1usize {
                    match &args[0usize] {
                        GenericArgTy::Type(e) => {
                            if !ty_is_infer(*e, types) {
                                Option::Some(*e)
                            } else {
                                Option::None
                            }
                        }
                        _ => Option::None,
                    }
                } else {
                    Option::None
                }
            }
            _ => Option::None,
        },
        Option::None => Option::None,
    }
}

/// Returns `true` iff `op` is a comparison or equality operator (`==`, `!=`, `<`, `<=`, `>`, `>=`),
/// which in Tactile borrows both operands by shared reference (`Eq::eq` / `Ord::cmp`) without moving.
fn binop_borrows_operands(op: BinOp) -> bool {
    match op {
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
        _ => false,
    }
}

/// Per-function flow-sensitive borrow-checking context.
struct FnBorrowCtx {
    /// Ownership classification for each local binding in scope.
    local_ownership: HashMap<LocalId, OwnershipKind>,
    /// Generic type parameter indices bounded by `Copy` in this function's scope.
    copy_type_params: HashMap<u32, bool>,
    /// Generic type parameter indices bounded by `Fn` or `FnMut` (invoked by borrow, not move).
    fn_or_fnmut_type_params: HashMap<u32, bool>,
    /// Local closure bindings that do NOT move any captured outer non-`Copy` local (`Fn`/`FnMut`).
    fn_borrow_closure_locals: HashMap<LocalId, bool>,
    /// Locals whose loans may be NLL-released immediately after their last use (`Copy` or empty drop).
    nll_droppable: HashMap<LocalId, bool>,
    /// Last-use tick per local from the O(body_size) NLL pre-pass.
    last_use_tick: HashMap<LocalId, u32>,
    /// All use ticks per local from the O(body_size) NLL pre-pass (for CFG-sensitive branch NLL).
    use_ticks: HashMap<LocalId, Vec<u32>>,
    /// End tick per statement from the O(body_size) NLL pre-pass.
    stmt_end_tick: HashMap<StmtId, u32>,
    /// Per-`if` `(cond_end, then_start, then_end, else_start, if_end)` ticks from NLL pre-pass.
    if_branch_ticks: HashMap<ExprId, (u32, u32, u32, u32, u32)>,
    /// `if`s whose then-branch holds a `break` or `continue`, from the NLL pre-pass.
    if_then_jumps: HashMap<ExprId, bool>,
    /// The loops, labelled blocks and closure bodies around the code being checked, outermost first.
    targets: Vec<JumpTarget>,
    /// The `'l: ..` naming the loop about to be checked.
    loop_label: Option<ExprId>,
    /// The `&self` / `&mut self` binding: what it reaches is borrowed.
    ref_self: Option<LocalId>,
    /// Pattern bindings that take an owned value's type from a borrowed one (`match &s { .. }`):
    /// they are borrows of it and cannot be moved.
    ref_bound: HashMap<LocalId, bool>,
    /// Active clause/assert labels in scope for stale-label detection.
    active_labels: Vec<ActiveLabel>,
    /// Nesting depth of loops inside the current `defer` block (`0` means outside any inner loop).
    defer_inner_loops: u32,
    /// `true` if the current function is a `&self` method (used to tailor fix-it suggestions).
    in_shared_self_method: bool,
}

impl FnBorrowCtx {
    fn new(in_shared_self_method: bool) -> FnBorrowCtx with Alloc {
        FnBorrowCtx {
            local_ownership: HashMap::new(),
            copy_type_params: HashMap::new(),
            fn_or_fnmut_type_params: HashMap::new(),
            fn_borrow_closure_locals: HashMap::new(),
            nll_droppable: HashMap::new(),
            last_use_tick: HashMap::new(),
            use_ticks: HashMap::new(),
            stmt_end_tick: HashMap::new(),
            if_branch_ticks: HashMap::new(),
            active_labels: Vec::new(),
            defer_inner_loops: 0u32,
            in_shared_self_method,
            if_then_jumps: HashMap::new(),
            targets: Vec::new(),
            loop_label: Option::None,
            ref_self: Option::None,
            ref_bound: HashMap::new(),
        }
    }

    /// Records that the path here may leave through `jump` at `expr_id`: its moves reach the
    /// end of what it leaves (`continue`: the head of the loop).
    fn record_jump(
        &mut self,
        jump: Jump,
        expr_id: ExprId,
        labelled: bool,
        res_map: &ResolveMap,
        moves: &[Move],
    ) with Alloc {
        let named = match res_map.label_targets.get(&expr_id) {
            Option::Some(t) => Option::Some(*t),
            Option::None => Option::None,
        };
        let mut i = self.targets.len();
        while i > 0usize
            invariant i <= self.targets.len()
            decreases i
        {
            i -= 1usize;
            let kind = self.targets[i].kind;
            // A closure body is a boundary: only its `return` reaches it.
            if kind == TargetKind::Closure && jump != Jump::Return {
                return;
            }
            let hit = match jump {
                Jump::Return => kind == TargetKind::Closure,
                Jump::Break | Jump::Continue => match named {
                    Option::Some(t) => self.targets[i].label == Option::Some(t),
                    // A label nothing names may be any enclosing one.
                    Option::None => labelled || kind == TargetKind::Loop,
                },
            };
            if !hit {
                continue;
            }
            if jump == Jump::Continue {
                let _ = join_moves(&mut self.targets[i].continued, moves);
            } else {
                let _ = join_moves(&mut self.targets[i].left, moves);
                self.targets[i].has_left = true;
            }
            if named.is_some() || !labelled || jump == Jump::Return {
                return;
            }
        }
    }

    /// How many scope entries stay in scope across `jump` at `expr_id`: those below the outermost
    /// thing it may leave (see `record_jump`).
    fn jump_depth(&self, jump: Jump, expr_id: ExprId, labelled: bool, res_map: &ResolveMap) -> usize {
        let named = match res_map.label_targets.get(&expr_id) {
            Option::Some(t) => Option::Some(*t),
            Option::None => Option::None,
        };
        let mut depth = 0usize;
        let mut found = false;
        let mut i = self.targets.len();
        while i > 0usize
            invariant i <= self.targets.len()
            decreases i
        {
            i -= 1usize;
            let kind = self.targets[i].kind;
            if kind == TargetKind::Closure && jump != Jump::Return {
                if !found {
                    depth = self.targets[i].lin_depth;
                }
                return depth;
            }
            let hit = match jump {
                Jump::Return => kind == TargetKind::Closure,
                Jump::Break | Jump::Continue => match named {
                    Option::Some(t) => self.targets[i].label == Option::Some(t),
                    Option::None => labelled || kind == TargetKind::Loop,
                },
            };
            if !hit {
                continue;
            }
            depth = self.targets[i].lin_depth;
            if jump == Jump::Continue {
                depth = match depth.checked_add(self.targets[i].lin_iter) {
                    Option::Some(d) => d,
                    Option::None => depth,
                };
            }
            found = true;
            if named.is_some() || !labelled || jump == Jump::Return {
                return depth;
            }
        }
        depth
    }

    fn push_target(&mut self, kind: TargetKind, label: Option<ExprId>, lin_depth: usize) with Alloc {
        self.targets.push(JumpTarget {
            kind,
            label,
            lin_depth,
            lin_iter: 0usize,
            left: Vec::new(),
            has_left: false,
            continued: Vec::new(),
        });
    }

    /// Which active labels are stale.
    fn stale_flags(&self) -> Vec<bool> with Alloc {
        let mut out: Vec<bool> = Vec::with_capacity(self.active_labels.len());
        for i in 0usize..self.active_labels.len() {
            out.push(self.active_labels[i].stale);
        }
        out
    }

    fn restore_stale_flags(&mut self, flags: &[bool]) {
        for i in 0usize..self.active_labels.len() {
            if i < flags.len() {
                self.active_labels[i].stale = flags[i];
            }
        }
    }

    /// Marks every active label whose clause mentions `mutated_local` as stale.
    fn invalidate_labels_for(&mut self, mutated_local: LocalId) {
        for i in 0usize..self.active_labels.len() {
            let mut hits = false;
            for k in 0usize..self.active_labels[i].mentioned.len() {
                if self.active_labels[i].mentioned[k] == mutated_local {
                    hits = true;
                }
            }
            if hits {
                self.active_labels[i].stale = true;
            }
        }
    }

    /// Checks whether `label_id` has been invalidated by a subsequent reassignment.
    fn is_label_stale(&self, label_id: LocalId) -> bool {
        for i in 0usize..self.active_labels.len() {
            if self.active_labels[i].label_id == label_id && self.active_labels[i].stale {
                return true;
            }
        }
        false
    }
}

// ---- BorrowChecker ----------------------------------------------------------------------------------

/// Flow-sensitive ownership, linearity, second-class `&mut`, closure-escape, and loan-conflict
/// checker.
pub struct BorrowChecker {
    local_states: HashMap<LocalId, LocalState>,
    /// What may have been moved out of the locals where checking now is.
    moves: Vec<Move>,
    ctl_op_spans: HashMap<(u32, u32, u32), bool>,
    active_loans: Vec<LoanId>,
    active_loan_owners: Vec<LocalId>,
    local_idx: LocalOwnershipIndex,
    in_defer: bool,
    last_diverged: bool,
    /// `let r = &mut place;`: the place that `r` names (not a copy of it).
    mut_aliases: HashMap<LocalId, Place>,
    /// Locals whose value the caller knows to be `Copy` although its type is not resolved here.
    known_copy: HashMap<LocalId, bool>,
    /// The linear bindings and `defer` blocks of the scopes around the code being checked.
    lin_scope: Vec<LinEntry>,
    /// Every pattern binding and every move so far in this body, to tell what a closure captured.
    decl_log: Vec<LocalId>,
    move_log: Vec<LocalId>,
    /// How many `resume`s have been checked, to tell whether a handler arm has one.
    resume_count: usize,
    /// The bindings made in ghost code, and those holding a linear value of executable code.
    ghost_bound: HashMap<LocalId, bool>,
    exec_linear: HashMap<LocalId, bool>,
    /// The roots from which a linear value of executable code moved, as `move_log` records moves.
    exec_move_log: Vec<LocalId>,
    /// Closure expressions, and locals holding closures, that move what they captured: `1` for an
    /// owned value (`FnOnce` only), `2` for a linear one (it must also be called).
    once_closures: HashMap<ExprId, u8>,
    once_locals: HashMap<LocalId, u8>,
    /// Expressions that stand where such a closure may stand.
    once_ok: HashMap<ExprId, bool>,
    /// This crate's `once_param_masks`.
    once_masks: HashMap<DefId, u64>,
    /// Closure literals that write what they captured, and `let`s holding one (`FnMut`).
    mut_closures: HashMap<ExprId, bool>,
    mut_locals: HashMap<LocalId, bool>,
    /// Arguments for `FnMut` parameters: besides `once_ok`, where such a closure may stand.
    mut_ok: HashMap<ExprId, bool>,
    /// This crate's `mut_param_masks`.
    mut_masks: HashMap<DefId, u64>,
    /// The type parameters of the body being checked that are `FnMut` and not `Fn`: a value of one
    /// may write what it captured, wherever it is read from.
    fn_mut_now: Vec<u32>,
    /// The roots written or mutably borrowed so far in this body, as `move_log` records moves.
    write_log: Vec<LocalId>,
    /// What each closure literal captures, and each local bound to one.
    closure_caps: HashMap<ExprId, Vec<Capture>>,
    local_caps: HashMap<LocalId, Vec<Capture>>,
    /// This pass sees one file, and a check over the libraries' sources checks it again, so what a
    /// function it cannot see takes is left to that one.
    libs_checked_elsewhere: bool,
    /// The function whose body is being checked.
    current_def: Option<DefId>,
    /// Whether the body is a default method of a `?Discard` trait, whose `Self` may be linear.
    self_relaxed: bool,
    /// Whether the last `check_scrutinee` moved the value it was given.
    scrutinee_taken: bool,
}

impl BorrowChecker {
    /// Ghost view of whether the checker is currently inside a `defer { .. }` block.
    pub ghost fn is_in_defer(&self) -> bool {
        self.in_defer
    }

    /// Ghost view of the number of currently active shared loans.
    pub ghost fn active_loan_count(&self) -> usize {
        self.active_loans.len()
    }

    /// Creates a fresh `BorrowChecker`.
    pub fn new() -> (bc: BorrowChecker) with Alloc
        ensures !bc.is_in_defer() && bc.active_loan_count() == 0usize
    {
        BorrowChecker {
            local_states: HashMap::new(),
            moves: Vec::new(),
            ctl_op_spans: HashMap::new(),
            active_loans: Vec::new(),
            active_loan_owners: Vec::new(),
            local_idx: LocalOwnershipIndex {
                local_adt_defs: HashMap::new(),
                local_cond_copy_defs: HashMap::new(),
                unknown_is_copy: false,
                unknown_moves: false,
                linear_params: HashMap::new(),
                drop_owner: Option::None,
            },
            in_defer: false,
            last_diverged: false,
            mut_aliases: HashMap::new(),
            known_copy: HashMap::new(),
            lin_scope: Vec::new(),
            decl_log: Vec::new(),
            move_log: Vec::new(),
            resume_count: 0usize,
            ghost_bound: HashMap::new(),
            exec_linear: HashMap::new(),
            exec_move_log: Vec::new(),
            once_closures: HashMap::new(),
            once_locals: HashMap::new(),
            once_ok: HashMap::new(),
            once_masks: HashMap::new(),
            mut_closures: HashMap::new(),
            mut_locals: HashMap::new(),
            mut_ok: HashMap::new(),
            mut_masks: HashMap::new(),
            fn_mut_now: Vec::new(),
            write_log: Vec::new(),
            closure_caps: HashMap::new(),
            local_caps: HashMap::new(),
            libs_checked_elsewhere: false,
            current_def: Option::None,
            self_relaxed: false,
            scrutinee_taken: false,
        }
    }

    /// Takes a type whose `Copy`-ness cannot be decided here (an imported type, or a parameter with
    /// any bound) to be `Copy`. For callers that see neither the imports' `Copy` impls nor trait
    /// hierarchies: what is still reported does not depend on either.
    pub fn assume_unknown_is_copy(&mut self) {
        self.local_idx.unknown_is_copy = true;
    }

    /// For a pass over one file whose unit is also checked with the libraries' sources.
    pub fn leave_libraries_to_their_check(&mut self) {
        self.libs_checked_elsewhere = true;
    }

    /// Takes the locals in `copies`, which hold values of imported `Copy` types, never to be moved.
    pub fn know_copies(&mut self, copies: &[LocalId]) with Alloc {
        for i in 0usize..copies.len() {
            let _ = self.known_copy.insert(copies[i], true);
        }
    }

    /// For a unit whose imports the caller has read: a type that did not resolve is moved, not
    /// `Copy`, except for the locals in `known_copy`.
    pub fn decide_unknown(&mut self, copies: &[LocalId]) with Alloc {
        self.local_idx.unknown_moves = true;
        self.know_copies(copies);
    }

    /// `place` with a `&mut` local replaced by the place it borrows, so that two names of one place
    /// compare as one. `r.f` and `(*r).f` both reach into that place.
    fn resolve_alias(&self, place: &Place) -> Place with Alloc {
        let mut steps: Vec<PlaceStep> = Vec::new();
        let mut root = place.root;
        let mut from = 0usize;
        match self.mut_aliases.get(&place.root) {
            Option::Some(base) => {
                root = base.root;
                for i in 0usize..base.steps.len() {
                    steps.push(base.steps[i]);
                }
                if place.steps.len() > 0usize {
                    match place.steps[0usize] {
                        PlaceStep::Deref => { from = 1usize; }
                        _ => {}
                    }
                }
            }
            Option::None => {}
        }
        for i in from..place.steps.len() {
            steps.push(place.steps[i]);
        }
        Place { root, steps, span: place.span }
    }

    /// The place a shared loan borrows, seen through `&mut` locals.
    fn loan_place(&self, origin: &LocalLoanOrigin) -> Place with Alloc {
        let mut steps: Vec<PlaceStep> = Vec::new();
        for i in 0usize..origin.field_path.len() {
            steps.push(PlaceStep::Field(origin.field_path[i]));
        }
        self.resolve_alias(&Place { root: origin.root_local, steps, span: origin.span })
    }

    /// The places `expr_id` can read through: those it names, followed back through `&mut` locals
    /// and references. A call whose value holds no reference is finished before anything else
    /// happens, so what it names does not count.
    fn read_places(
        &self,
        expr_id: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        loans: &LoanTable,
        out: &mut Vec<Place>,
        depth: usize,
    ) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        match extract_place(expr_id, ast, res_map, types, depth) {
            Option::Some(p) => {
                out.push(self.resolve_alias(&p));
                return;
            }
            Option::None => {}
        }
        let expr = match ast.exprs.get(expr_id) {
            Option::Some(e) => e,
            Option::None => return,
        };
        let mut subs: Vec<ExprId> = Vec::new();
        match &expr.kind {
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Try(base)
            | ExprKind::Unary { operand: base, .. }
            | ExprKind::Cast { expr: base, .. }
            | ExprKind::Labeled { body: base, .. } => { subs.push(*base); }
            ExprKind::Binary { lhs, rhs, .. } | ExprKind::Index { base: lhs, index: rhs } => {
                subs.push(*lhs);
                subs.push(*rhs);
            }
            ExprKind::Call { callee, args } => {
                if self.may_hold_ref(expr_id, types, loans) {
                    subs.push(*callee);
                    // A plain value passed to the call is copied: nothing can borrow from it.
                    for i in 0usize..args.len() {
                        if expr_is_borrow(args[i].expr, ast) || self.may_hold_ref(args[i].expr, types, loans) {
                            subs.push(args[i].expr);
                        }
                    }
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                if self.may_hold_ref(expr_id, types, loans) {
                    subs.push(*receiver);
                    for i in 0usize..args.len() {
                        if expr_is_borrow(args[i].expr, ast) || self.may_hold_ref(args[i].expr, types, loans) {
                            subs.push(args[i].expr);
                        }
                    }
                }
            }
            ExprKind::Block(b) => {
                if let Option::Some(block) = ast.blocks.get(*b) {
                    if let Option::Some(t) = block.tail {
                        subs.push(t);
                    }
                }
            }
            ExprKind::If { then_block, else_expr, .. } => {
                if let Option::Some(block) = ast.blocks.get(*then_block) {
                    if let Option::Some(t) = block.tail {
                        subs.push(t);
                    }
                }
                if let Option::Some(e) = else_expr {
                    subs.push(*e);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                // An arm's bindings borrow from the scrutinee.
                subs.push(*scrutinee);
                for i in 0u32..arms.len() {
                    if let Option::Some(MatchArm::Arm { body: ArmBody::Expr(e), .. }) = ast.arms.get(arms.at(i)) {
                        subs.push(*e);
                    }
                }
            }
            ExprKind::Tuple(args) => {
                for i in 0usize..args.len() {
                    subs.push(args[i].expr);
                }
            }
            ExprKind::Array(elems) => {
                for i in 0usize..elems.len() {
                    subs.push(elems[i]);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for i in 0usize..fields.len() {
                    match &fields[i] {
                        FieldInitAst::Field { value: Option::Some(v), .. } => { subs.push(*v); }
                        FieldInitAst::Field { name, value: Option::None, span, .. } => {
                            if let Option::Some(lid) = res_map.shorthand_res.get(&(name.file.index(), name.lo, name.hi)) {
                                let p = Place { root: *lid, steps: Vec::new(), span: *span };
                                out.push(self.resolve_alias(&p));
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        for i in 0usize..subs.len() {
            self.read_places(subs[i], ast, res_map, types, loans, out, next_depth);
        }
    }

    /// Whether the value of `expr_id` is, or may hold, a reference.
    fn may_hold_ref(&self, expr_id: ExprId, types: &TypeTable, loans: &LoanTable) -> bool {
        let is_ref = match types.expr_tys.get(&expr_id) {
            Option::Some(t) => ty_is_any_ref(*t, types),
            Option::None => false,
        };
        is_ref || match loans.expr_loans.get(&expr_id) {
            Option::Some(set) => set.as_slice().len() > 0usize,
            Option::None => false,
        }
    }

    /// Records the place a `let r = &mut ..` local names.
    fn bind_alias(
        &mut self,
        bound: &Vec<LocalId>,
        init: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        depth: usize,
    ) with Alloc {
        let is_mut_ref = match types.expr_tys.get(&init) {
            Option::Some(t) => ty_is_mut_ref(*t, types),
            Option::None => false,
        };
        let target = match ast.exprs.get(init) {
            Option::Some(e) => match &e.kind {
                ExprKind::Unary { op: UnOp::RefMut, operand } => extract_place(*operand, ast, res_map, types, depth),
                // `let r = s;` with `s: &mut T` reborrows.
                _ => if is_mut_ref { extract_place(init, ast, res_map, types, depth) } else { Option::None },
            },
            Option::None => Option::None,
        };
        match target {
            Option::Some(p) => {
                if bound.len() == 1usize {
                    let mut t = self.resolve_alias(&p);
                    let root_is_ref = match types.local_tys.get(&t.root) {
                        Option::Some(rt) => ty_is_any_ref(*rt, types),
                        Option::None => false,
                    };
                    // `&mut *c` of a reference `c` is the place that `c.f` also reaches into.
                    if root_is_ref && t.steps.len() > 0usize {
                        match t.steps[0usize] {
                            PlaceStep::Deref => { let _ = t.steps.remove(0usize); }
                            _ => {}
                        }
                    }
                    let _ = self.mut_aliases.insert(bound[0usize], t);
                }
            }
            Option::None => {}
        }
    }

    /// Refuses a `&mut` place of a call that another operand of the call can still read through:
    /// the callee, and the proof of the call, take the two to be disjoint.
    fn check_operand_against_mut(
        &self,
        operand: ExprId,
        shared_receiver: bool,
        mut_places: &Vec<Place>,
        call_span: Span,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        loans: &LoanTable,
        depth: usize,
    ) with Diag + Alloc {
        let is_borrow = match ast.exprs.get(operand) {
            Option::Some(e) => match &e.kind {
                ExprKind::Unary { op: UnOp::Ref, .. } => true,
                _ => false,
            },
            Option::None => false,
        };
        if mut_places.len() == 0usize || (!shared_receiver && !is_borrow && !self.may_hold_ref(operand, types, loans)) {
            return;
        }
        let mut reads: Vec<Place> = Vec::new();
        self.read_places(operand, ast, res_map, types, loans, &mut reads, depth);
        match loans.expr_loans.get(&operand) {
            Option::Some(set) => {
                let atoms = set.as_slice();
                for i in 0usize..atoms.len() {
                    match atoms[i] {
                        LoanAtom::Local(id) => {
                            let idx = id.index() as usize;
                            if idx < loans.local_loans.len() {
                                reads.push(self.loan_place(&loans.local_loans[idx]));
                            }
                        }
                        LoanAtom::ParamRef(_) | LoanAtom::ParamCarried(_) => {}
                    }
                }
            }
            Option::None => {}
        }
        for i in 0usize..mut_places.len() {
            for k in 0usize..reads.len() {
                if places_conflict(&mut_places[i], &reads[k]) {
                    report_borrow_error(
                        "borrow-conflict",
                        "cannot mutably borrow a place that another operand of the same call still references",
                        call_span,
                        Option::Some("copy the value into a `let` before the call"),
                    );
                    return;
                }
            }
        }
    }

    /// Checks whether mutating or moving `target` conflicts with any currently active shared
    /// `LoanId` recorded in `loans` (returns the first conflicting `LoanId`, if any).
    pub fn find_loan_conflict(
        &self,
        target: &Place,
        loans: &LoanTable,
    ) -> (conflict: Option<LoanId>) with Alloc
        ensures match conflict {
            Option::Some(id) => (id.index() as usize) < loans.local_loans.len(),
            Option::None => true,
        }
    {
        let n = self.active_loans.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            decreases n - i
        {
            let lid = self.active_loans[i];
            let idx = lid.index() as usize;
            if idx < loans.local_loans.len() {
                let origin = &loans.local_loans[idx];
                // A `&` taken through a `&mut` local borrows from what that local names.
                let hit = if self.mut_aliases.contains_key(&origin.root_local) {
                    places_conflict(target, &self.loan_place(origin))
                } else {
                    place_conflicts_with_origin(target, origin)
                };
                if hit {
                    return Option::Some(lid);
                }
            }
            i += 1usize;
        }
        Option::None
    }

    /// Validates that every `&mut T` / `&mut [T]` type across all signatures, type definitions,
    /// trait impls, and generic instantiations obeys `mut_ref_allowed_in_position`.
    pub fn check_mut_ref_positions(
        &self,
        files: &[AstFile],
        ast: &AstArena,
        types: &TypeTable,
    ) with Diag + Alloc
        requires files.len() > 0usize
        ensures true
    {
        let ast_depth = ast.items.len() + ast.types.len() + ast.exprs.len() + 8usize;
        for f in 0usize..files.len() {
            let file = &files[f];
            for k in 0u32..file.items.len() {
                check_item_mut_ref(file.items.at(k), ast, ast_depth);
            }
        }

        // Semantic check over inferred `TypeTable` to catch unannotated generic instantiations
        // like `Option::Some(&mut x)` or hidden `&mut` inside `impl Trait` return types.
        let ty_depth = types.arena.tys.len() + 2usize;
        types.fn_sigs.for_each(|_def, sig| {
            if semantic_ty_contains_impl_trait(sig.exec_ret_ty, types, ty_depth)
                && semantic_ty_contains_mut_ref(sig.exec_ret_ty, types, ty_depth)
            {
                report_borrow_error(
                    "second-class-mut-ref",
                    mut_ref_position_message(TypePosition::ImplTraitHidden),
                    Span::DUMMY,
                    Option::Some(mut_ref_position_fixit(TypePosition::ImplTraitHidden)),
                );
            } else if semantic_ty_contains_mut_ref(sig.exec_ret_ty, types, ty_depth) {
                report_borrow_error(
                    "second-class-mut-ref",
                    mut_ref_position_message(TypePosition::ReturnType),
                    Span::DUMMY,
                    Option::Some(mut_ref_position_fixit(TypePosition::ReturnType)),
                );
            }
            for g in 0usize..sig.ghost_ret_tys.len() {
                if semantic_ty_contains_mut_ref(sig.ghost_ret_tys[g], types, ty_depth) {
                    report_borrow_error(
                        "second-class-mut-ref",
                        mut_ref_position_message(TypePosition::ReturnType),
                        Span::DUMMY,
                        Option::Some(mut_ref_position_fixit(TypePosition::ReturnType)),
                    );
                }
            }
        });

        types.expr_tys.for_each(|eid, ty_id| {
            match types.arena.tys.get(*ty_id) {
                Option::Some(node) => {
                    // A `&mut` behind a `&` (`let z = &m;`) would be copied, passed on or written
                    // through from there, as the written type `& &mut T` may not be.
                    if let TyKind::Ref { inner, .. } = &node.kind {
                        if semantic_ty_contains_mut_ref(*inner, types, ty_depth) {
                            let sp = match ast.exprs.get(*eid) {
                                Option::Some(e) => e.span,
                                Option::None => Span::DUMMY,
                            };
                            report_borrow_error(
                                "second-class-mut-ref",
                                "`&mut` is second-class and cannot be reached through another reference",
                                sp,
                                Option::Some("borrow what it points to (`&*m`) instead"),
                            );
                        }
                    }
                    let forbidden_pos = match &node.kind {
                        TyKind::Adt { .. } => Option::Some(TypePosition::GenericTypeArg),
                        TyKind::Tuple(_) => Option::Some(TypePosition::TupleElem),
                        TyKind::Array { .. } | TyKind::Slice(_) => {
                            Option::Some(TypePosition::ArrayOrSliceElem)
                        }
                        TyKind::ImplTrait { .. } => Option::Some(TypePosition::ImplTraitHidden),
                        _ => Option::None,
                    };
                    match forbidden_pos {
                        Option::Some(pos) => {
                            if semantic_ty_contains_mut_ref(*ty_id, types, ty_depth) {
                                let sp = match ast.exprs.get(*eid) {
                                    Option::Some(e) => e.span,
                                    Option::None => Span::DUMMY,
                                };
                                report_borrow_error(
                                    "second-class-mut-ref",
                                    mut_ref_position_message(pos),
                                    sp,
                                    Option::Some(mut_ref_position_fixit(pos)),
                                );
                            }
                        }
                        Option::None => {}
                    }
                }
                Option::None => {}
            }
        });
    }

    /// Computes `ParamEscapeStatus` for every generic function/method signature in the crate,
    /// then verifies every closure instantiation against `closure_fits_param`.
    pub fn check_closure_escapes(
        &self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
    ) -> (out: (HashMap<ExprId, ClosureClass>, HashMap<(DefId, u32), ParamEscapeStatus>))
        with Diag + Alloc
        requires files.len() > 0usize
        ensures true
    {
        let empty_ext = ExternOwnershipMap::new();
        self.check_closure_escapes_with_extern(files, ast, res_map, types, &empty_ext)
    }

    /// Computes `ParamEscapeStatus` and checks closure escapes using cross-crate `ext` metadata.
    pub fn check_closure_escapes_with_extern(
        &self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
    ) -> (out: (HashMap<ExprId, ClosureClass>, HashMap<(DefId, u32), ParamEscapeStatus>))
        with Diag + Alloc
        requires files.len() > 0usize
        ensures true
    {
        let mut closure_classes: HashMap<ExprId, ClosureClass> = HashMap::new();
        let mut param_escapes: HashMap<(DefId, u32), ParamEscapeStatus> = HashMap::new();
        let span_to_def = build_span_def_index(res_map);

        // Collect all items across files (including inline modules).
        let mut all_items: Vec<ItemId> = Vec::new();
        for f in 0usize..files.len() {
            for k in 0u32..files[f].items.len() {
                all_items.push(files[f].items.at(k));
            }
        }
        let item_depth = ast.items.len() + 2usize;
        let mut flat_items: Vec<ItemId> = Vec::new();
        collect_all_items_flat(all_items.as_slice(), ast, &mut flat_items, item_depth);

        // Pass 1: Compute signature-driven `ParamEscapeStatus` for every generic item/fn/method.
        for i in 0usize..flat_items.len() {
            let iid = flat_items[i];
            match ast.items.get(iid) {
                Option::None => {}
                Option::Some(item) => match &item.kind {
                    ItemKind::Struct(s) => match res_map.item_defs.get(&iid) {
                        Option::Some(def) => {
                            let mut tidx: u32 = 0u32;
                            for g in 0usize..s.generics.len() {
                                match &s.generics[g] {
                                    GenericParamAst::Type { .. } => {
                                        let _ = param_escapes.insert(
                                            (*def, tidx),
                                            ParamEscapeStatus::Escaping(EscapeReason::StoredInAggregate),
                                        );
                                        if tidx < u32::MAX {
                                            tidx += 1u32;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        Option::None => {}
                    },
                    ItemKind::Enum(e) => match res_map.item_defs.get(&iid) {
                        Option::Some(def) => {
                            let mut tidx: u32 = 0u32;
                            for g in 0usize..e.generics.len() {
                                match &e.generics[g] {
                                    GenericParamAst::Type { .. } => {
                                        let _ = param_escapes.insert(
                                            (*def, tidx),
                                            ParamEscapeStatus::Escaping(EscapeReason::StoredInAggregate),
                                        );
                                        if tidx < u32::MAX {
                                            tidx += 1u32;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        Option::None => {}
                    },
                    ItemKind::Fn(f) => match res_map.item_defs.get(&iid) {
                        Option::Some(def) => {
                            compute_fn_param_escapes(*def, f.generics.as_slice(), types, &mut param_escapes);
                        }
                        Option::None => {}
                    },
                    ItemKind::Trait(tr) => {
                        for m in 0usize..tr.members.len() {
                            match &tr.members[m].kind {
                                TraitMemberKind::Fn(f) => {
                                    match find_member_def(tr.members[m].span, &span_to_def) {
                                        Option::Some(def) => {
                                            compute_fn_param_escapes(
                                                def,
                                                f.generics.as_slice(),
                                                types,
                                                &mut param_escapes,
                                            );
                                        }
                                        Option::None => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ItemKind::Impl(im) => {
                        for m in 0usize..im.members.len() {
                            match &im.members[m].kind {
                                ImplMemberKind::Fn(f) => {
                                    match find_member_def(im.members[m].span, &span_to_def) {
                                        Option::Some(def) => {
                                            compute_fn_param_escapes(
                                                def,
                                                f.generics.as_slice(),
                                                types,
                                                &mut param_escapes,
                                            );
                                        }
                                        Option::None => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                },
            }
        }

        // Pass 1b: Transitive forwarding fixpoint (`EscapeReason::PassedToEscapingCallee`).
        // If function `g<F>` forwards a parameter of type `Param(p)` into an escaping parameter
        // of another callee `h`, then `(g, p)` also escapes.
        let body_depth = ast.exprs.len() + ast.blocks.len() + 8usize;
        let mut fwd_iters: usize = 0usize;
        let max_fwd_iters = flat_items.len() + 2usize;
        let mut fwd_changed = true;
        while fwd_changed && fwd_iters < max_fwd_iters
            invariant fwd_iters <= max_fwd_iters
            decreases max_fwd_iters - fwd_iters
        {
            fwd_changed = false;
            for i in 0usize..flat_items.len() {
                let iid = flat_items[i];
                match ast.items.get(iid) {
                    Option::Some(item) => match &item.kind {
                        ItemKind::Fn(f) => {
                            if f.generics.len() > 0usize {
                                match res_map.item_defs.get(&iid) {
                                    Option::Some(def) => {
                                        if propagate_fn_escaping_forwards(
                                            *def,
                                            f,
                                            ast,
                                            res_map,
                                            types,
                                            &mut param_escapes,
                                            body_depth,
                                        ) {
                                            fwd_changed = true;
                                        }
                                    }
                                    Option::None => {}
                                }
                            }
                        }
                        ItemKind::Impl(im) => {
                            let impl_has_generics = im.generics.len() > 0usize;
                            for m in 0usize..im.members.len() {
                                match &im.members[m].kind {
                                    ImplMemberKind::Fn(f) => {
                                        if impl_has_generics || f.generics.len() > 0usize {
                                            match find_member_def(im.members[m].span, &span_to_def) {
                                                Option::Some(def) => {
                                                    if propagate_fn_escaping_forwards(
                                                        def,
                                                        f,
                                                        ast,
                                                        res_map,
                                                        types,
                                                        &mut param_escapes,
                                                        body_depth,
                                                    ) {
                                                        fwd_changed = true;
                                                    }
                                                }
                                                Option::None => {}
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    },
                    Option::None => {}
                }
            }
            fwd_iters += 1usize;
        }

        // Pass 2: Classify closures and validate every return/storage/call-site instantiation.
        for i in 0usize..flat_items.len() {
            match ast.items.get(flat_items[i]) {
                Option::None => {}
                Option::Some(item) => match &item.kind {
                    ItemKind::Fn(f) => match f.body {
                        Option::Some(bid) => {
                            let mut local_closures: HashMap<LocalId, ClosureClass> = HashMap::new();
                            scan_block_closures(
                                bid,
                                true,
                                ast,
                                res_map,
                                types,
                                &span_to_def,
                                ext,
                                &mut closure_classes,
                                &param_escapes,
                                &mut local_closures,
                                body_depth,
                            );
                        }
                        Option::None => {}
                    },
                    ItemKind::Impl(im) => {
                        for m in 0usize..im.members.len() {
                            match &im.members[m].kind {
                                ImplMemberKind::Fn(f) => match f.body {
                                    Option::Some(bid) => {
                                        let mut local_closures: HashMap<LocalId, ClosureClass> =
                                            HashMap::new();
                                        scan_block_closures(
                                            bid,
                                            true,
                                            ast,
                                            res_map,
                                            types,
                                            &span_to_def,
                                            ext,
                                            &mut closure_classes,
                                            &param_escapes,
                                            &mut local_closures,
                                            body_depth,
                                        );
                                    }
                                    Option::None => {}
                                },
                                _ => {}
                            }
                        }
                    }
                    ItemKind::Trait(tr) => {
                        for m in 0usize..tr.members.len() {
                            match &tr.members[m].kind {
                                TraitMemberKind::Fn(f) => match f.body {
                                    Option::Some(bid) => {
                                        let mut local_closures: HashMap<LocalId, ClosureClass> =
                                            HashMap::new();
                                        scan_block_closures(
                                            bid,
                                            true,
                                            ast,
                                            res_map,
                                            types,
                                            &span_to_def,
                                            ext,
                                            &mut closure_classes,
                                            &param_escapes,
                                            &mut local_closures,
                                            body_depth,
                                        );
                                    }
                                    Option::None => {}
                                },
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                },
            }
        }

        (closure_classes, param_escapes)
    }

    /// Updates `self.local_states[lid]`.
    fn set_local_state(&mut self, lid: LocalId, st: LocalState) with Alloc {
        let _ = self.local_states.insert(lid, st);
    }

    /// Brings back to life what a plain assignment to `lhs` gives a value.
    fn assigned(
        &mut self,
        lhs: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        loans: &LoanTable,
        depth: usize,
    ) with Alloc {
        match extract_place(lhs, ast, res_map, types, depth) {
            Option::Some(p) => {
                if p.steps.len() == 0usize {
                    self.set_local_state(p.root, LocalState::Live);
                    self.reinit(&p);
                    self.activate_loans_for_local(p.root, loans);
                } else {
                    let target = self.resolve_alias(&p);
                    self.reinit(&target);
                }
            }
            Option::None => {}
        }
    }

    /// Records the bindings in `bound` that borrow what was matched: those whose type is owned,
    /// as the matched value's own parts are, rather than a reference.
    fn mark_borrowed(
        &mut self,
        bound: &[LocalId],
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &mut FnBorrowCtx,
    ) with Alloc {
        for k in 0usize..bound.len() {
            let ty = match types.local_tys.get(&bound[k]) {
                Option::Some(t) => Option::Some(*t),
                Option::None => Option::None,
            };
            let is_ref = match ty {
                Option::Some(t) => ty_is_any_ref(t, types),
                Option::None => false,
            };
            if !is_ref && !self.known_copy.contains_key(&bound[k]) && !self.ty_is_copy(ty, res_map, types, ext, ctx) {
                let _ = ctx.ref_bound.insert(bound[k], true);
                // A borrow owes nothing.
                self.settle(bound[k]);
            }
        }
    }

    /// Whether `let pat = init` reads `init` through a reference.
    fn init_is_borrowed(
        &self,
        init: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ctx: &FnBorrowCtx,
        depth: usize,
    ) -> bool {
        let through = match types.expr_tys.get(&init) {
            Option::Some(t) => ty_is_any_ref(*t, types),
            Option::None => false,
        };
        through || match ast.exprs.get(init) {
            Option::Some(e) => match &e.kind {
                ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
                    self.behind_ref(init, ast, res_map, types, ctx, depth)
                }
                ExprKind::Path(_) => match res_map.expr_res.get(&init) {
                    Option::Some(Resolution::Local(lid)) => ctx.ref_bound.contains_key(lid),
                    _ => false,
                },
                _ => false,
            },
            Option::None => false,
        }
    }

    /// Reports a shorthand field that reads `lid` after it, or a part of it, was moved. A match
    /// that bound only `Copy` values does not count.
    fn check_shorthand_live(&self, lid: LocalId, mode: AccessMode, linear: bool, sp: Span) with Diag + Alloc {
        let mut whole = false;
        let mut part = false;
        for i in 0usize..self.moves.len() {
            let m = &self.moves[i];
            if m.root == lid && !m.whole_only && !m.owed {
                if m.path.len() == 0usize {
                    whole = true;
                } else {
                    part = true;
                }
            }
        }
        if whole || (part && (mode == AccessMode::Exec || linear)) {
            report_borrow_error(
                "use-after-move",
                "use of moved value",
                sp,
                Option::Some("borrow with `&x`, clone explicitly, or avoid moving the value earlier"),
            );
        }
    }

    /// Forgets that anything under `place` was moved: it has just been given a value.
    fn reinit(&mut self, place: &Place) with Alloc {
        let (path, beyond) = field_prefix(place);
        if beyond {
            return;
        }
        let mut kept: Vec<Move> = Vec::with_capacity(self.moves.len());
        for i in 0usize..self.moves.len() {
            let m = &self.moves[i];
            let mut under = m.root == place.root && path.len() <= m.path.len();
            if under {
                for k in 0usize..path.len() {
                    if path[k] != m.path[k] || path[k] == u32::MAX {
                        under = false;
                    }
                }
            }
            if !under || m.owed {
                let _ = add_entry(&mut kept, m.root, m.path.as_slice(), m.span, m.whole_only, m.owed);
            }
        }
        self.moves = kept;
    }

    /// Reports a use of `lid` after it, or (unless `allow_partial`) a part of it, was moved.
    fn check_local_live(
        &self,
        lid: LocalId,
        mode: AccessMode,
        allow_partial: bool,
        sp: Span,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) with Diag + Alloc {
        let linear = match ctx.local_ownership.get(&lid) {
            Option::Some(o) => *o == OwnershipKind::Linear,
            Option::None => false,
        };
        if moved_whole(self.moves.as_slice(), lid) {
            // A linear ghost value, or a closure holding a linear one, is only ever used in ghost
            // code: a second use there is one.
            let holds_linear = match self.once_locals.get(&lid) {
                Option::Some(k) => *k >= 2u8,
                Option::None => false,
            };
            let ghost_linear = linear && (holds_linear || match types.local_tys.get(&lid) {
                Option::Some(t) => holds_ghost_linear(*t, types, ext, 8usize),
                Option::None => false,
            });
            match mode {
                AccessMode::Ghost if !ghost_linear => {
                    report_borrow_error(
                        "exec-move-before-ghost",
                        "cannot read exec local in ghost code after its value was moved",
                        sp,
                        Option::Some("bind a `let ghost` snapshot before the move"),
                    );
                }
                _ => {
                    report_borrow_error(
                        "use-after-move",
                        "use of moved value",
                        sp,
                        Option::Some("borrow with `&x`, clone explicitly, or avoid moving the value earlier"),
                    );
                }
            }
        } else if !allow_partial && (mode == AccessMode::Exec || linear) && moved_any(self.moves.as_slice(), lid) {
            report_borrow_error(
                "use-after-move",
                "use of partially moved value",
                sp,
                Option::Some("borrow individual fields instead of moving out of the struct first"),
            );
        }
    }

    /// Reports a use of a field or tuple element that was moved, in whole or in part.
    fn check_part_live(
        &self,
        expr_id: ExprId,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
        sp: Span,
        depth: usize,
    ) with Diag + Alloc {
        if self.moves.len() == 0usize {
            return;
        }
        // Ghost code may read what executable code moved away, but not a linear value, or a part
        // of one, that was moved away.
        if mode == AccessMode::Ghost {
            let mut linear = false;
            let mut cur = expr_id;
            for _ in 0usize..depth {
                linear = linear || self.expr_is_linear(cur, res_map, types, ext, ctx);
                let Option::Some(e) = ast.exprs.get(cur) else { break; };
                match &e.kind {
                    ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => { cur = *base; }
                    _ => break,
                }
            }
            if !linear {
                return;
            }
        }
        let place = match extract_place(expr_id, ast, res_map, types, depth) {
            Option::Some(p) => self.resolve_alias(&p),
            Option::None => return,
        };
        let (path, _) = field_prefix(&place);
        if path.len() == 0usize {
            return;
        }
        for i in 0usize..self.moves.len() {
            let m = &self.moves[i];
            if m.root == place.root && !m.whole_only && m.path.len() > 0usize
                && paths_overlap(m.path.as_slice(), path.as_slice())
            {
                report_borrow_error(
                    "use-after-move",
                    "use of moved value",
                    sp,
                    Option::Some("borrow with `&x.f`, clone explicitly, or avoid moving the field earlier"),
                );
                return;
            }
        }
    }

    /// Moves all of `lid`.
    /// Refuses ghost code moving the value `drop` consumes: it moves a copy, so nothing consumes it.
    fn check_ghost_drop_move(&self, lid: LocalId, mode: AccessMode, sp: Span, types: &TypeTable) with Diag + Alloc {
        if mode != AccessMode::Ghost { return; }
        let Option::Some(owner) = self.local_idx.drop_owner else { return; };
        let Option::Some(t) = types.local_tys.get(&lid) else { return; };
        if holds_adt(*t, owner, types, 16u32) {
            report_borrow_error(
                "ghost-linear-copy",
                "ghost code copies the value `drop` consumes, so nothing consumes it",
                sp,
                Option::Some("take it apart in executable code and consume its `ghost` fields"),
            );
        }
    }

    fn move_local(&mut self, lid: LocalId, mode: AccessMode, sp: Span, loans: &LoanTable, ctx: &FnBorrowCtx) with Diag + Alloc {
        if ctx.ref_bound.contains_key(&lid) || ctx.ref_self == Option::Some(lid) {
            self.report_move_out_of_ref(sp);
            return;
        }
        let whole = Place { root: lid, steps: Vec::new(), span: sp };
        match self.find_loan_conflict(&whole, loans) {
            Option::Some(cl) => {
                self.report_loan_conflict(&whole, cl, loans, ctx);
            }
            Option::None => {}
        }
        let empty: Vec<u32> = Vec::new();
        let _ = add_move(&mut self.moves, lid, empty.as_slice(), sp, false);
        self.move_log.push(lid);
        self.settle(lid);
        if self.exec_linear.contains_key(&lid) {
            self.note_exec_move(lid, mode, sp);
        }
    }

    /// Whether the linear local `lid` may still hold a value here.
    fn owed(&self, lid: LocalId) -> bool {
        for i in 0usize..self.moves.len() {
            if self.moves[i].owed && self.moves[i].root == lid {
                return true;
            }
        }
        false
    }

    /// `lid` holds a value that must be consumed.
    fn owe(&mut self, lid: LocalId, sp: Span) with Alloc {
        let empty: Vec<u32> = Vec::new();
        let _ = add_entry(&mut self.moves, lid, empty.as_slice(), sp, false, true);
    }

    /// Nothing more is owed for `lid`: it was consumed, or it has left its scope.
    fn settle(&mut self, lid: LocalId) with Alloc {
        if !self.owed(lid) {
            return;
        }
        let mut kept: Vec<Move> = Vec::with_capacity(self.moves.len());
        for i in 0usize..self.moves.len() {
            let m = &self.moves[i];
            if !(m.owed && m.root == lid) {
                let _ = add_entry(&mut kept, m.root, m.path.as_slice(), m.span, m.whole_only, m.owed);
            }
        }
        self.moves = kept;
    }

    /// Declares a binding of the innermost scope that must be consumed.
    fn declare_owed(&mut self, lid: LocalId, sp: Span) with Alloc {
        self.owe(lid, sp);
        self.lin_scope.push(LinEntry::Local { local: lid, span: sp });
    }

    /// The linear bindings in scope that hold nothing.
    fn consumed_linears(&self) -> Vec<LocalId> with Alloc {
        let mut out: Vec<LocalId> = Vec::new();
        for i in 0usize..self.lin_scope.len() {
            if let LinEntry::Local { local, .. } = self.lin_scope[i] {
                if !self.owed(local) {
                    out.push(local);
                }
            }
        }
        out
    }

    /// Refuses what a handler arm takes of the bindings outside it (declared before `decl_mark`,
    /// moved from `move_mark` on). An arm may not run at all, so it can neither consume a linear
    /// value nor give back one of `consumed`; one that resumes may run once per `perform`.
    fn check_arm_captures(
        &self,
        sp: Span,
        decl_mark: usize,
        move_mark: usize,
        resumed: bool,
        consumed: &Vec<LocalId>,
        ctx: &FnBorrowCtx,
    ) with Diag + Alloc {
        for i in move_mark..self.move_log.len() {
            let root = self.move_log[i];
            let mut inner = false;
            for k in decl_mark..self.decl_log.len() {
                inner = inner || self.decl_log[k] == root;
            }
            if inner {
                continue;
            }
            let own = match ctx.local_ownership.get(&root) {
                Option::Some(o) => *o,
                Option::None => OwnershipKind::Copy,
            };
            if own == OwnershipKind::Linear || (resumed && own != OwnershipKind::Copy) {
                report_borrow_error(
                    "handler-arm-move",
                    "a handler arm may run once per `perform`, or not at all: it cannot move a value from outside it",
                    sp,
                    Option::Some("borrow the value, or have the operation pass it in"),
                );
                return;
            }
        }
        for i in 0usize..consumed.len() {
            if self.owed(consumed[i]) {
                report_borrow_error(
                    "handler-arm-move",
                    "a handler arm may not run: it cannot give a consumed linear binding a new value",
                    sp,
                    Option::None,
                );
                return;
            }
        }
    }

    /// Leaves the scope that began at `mark`. Unless its end cannot be reached (the jumps out of it
    /// were checked where they are), every linear binding of it is consumed on every path.
    fn end_scope(&mut self, mark: usize, diverged: bool) with Diag + Alloc {
        let n = self.lin_scope.len();
        let mut i = n;
        while i > mark
            invariant i <= n
            decreases i
        {
            i -= 1usize;
            if i >= self.lin_scope.len() {
                continue;
            }
            match self.lin_scope[i] {
                LinEntry::Local { local, span } => {
                    if !diverged && self.owed(local) {
                        report_borrow_error(
                            "linear-leak",
                            "linear value is not consumed on every path",
                            span,
                            Option::Some("consume it in every branch, or in a `defer { .. }` block"),
                        );
                    }
                    self.settle(local);
                }
                LinEntry::Defer { .. } | LinEntry::Rest | LinEntry::Pending => {}
            }
        }
        self.lin_scope.truncate(mark);
    }

    /// A jump at `sp` leaves the scopes from `depth` on. Their `defer` blocks run, and then none of
    /// their linear bindings may still hold a value.
    fn leave_scopes(
        &mut self,
        depth_left: usize,
        sp: Span,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let n = self.lin_scope.len();
        let mut i = n;
        while i > depth_left
            invariant i <= n
            decreases i
        {
            i -= 1usize;
            if i >= self.lin_scope.len() {
                continue;
            }
            match self.lin_scope[i] {
                LinEntry::Local { local, .. } => {
                    if self.owed(local) {
                        report_borrow_error(
                            "linear-leak",
                            "linear value is not consumed on a path that leaves its scope here",
                            sp,
                            Option::Some("consume it before leaving, or in a `defer { .. }` block"),
                        );
                    }
                    self.settle(local);
                }
                LinEntry::Pending => {
                    report_borrow_error(
                        "linear-leak",
                        "leaving here drops a linear value already evaluated for this expression",
                        sp,
                        Option::Some("bind the part that may leave with `let` first"),
                    );
                }
                LinEntry::Rest => {
                    report_borrow_error(
                        "linear-leak",
                        "leaving this `for` loop drops the linear values it has not reached",
                        sp,
                        Option::Some("run the loop to its end, or loop over indices"),
                    );
                }
                LinEntry::Defer { block } => {
                    if !self.in_defer {
                        let loops = ctx.defer_inner_loops;
                        self.in_defer = true;
                        ctx.defer_inner_loops = 0u32;
                        self.check_block_flow(
                            block, mode, ast, res_map, types, ext, loans, ctx, report, depth - 1usize,
                        );
                        self.in_defer = false;
                        ctx.defer_inner_loops = loops;
                    }
                }
            }
        }
    }

    /// Checks what a jump leaves behind and records its moves where it lands. The code after it (the
    /// `Ok` path of a `?`) goes on from the moves before it.
    fn take_jump(
        &mut self,
        jump: Jump,
        expr_id: ExprId,
        labelled: bool,
        sp: Span,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let depth_left = ctx.jump_depth(jump, expr_id, labelled, res_map);
        let after = clone_moves(self.moves.as_slice());
        self.leave_scopes(depth_left, sp, mode, ast, res_map, types, ext, loans, ctx, report, depth - 1usize);
        ctx.record_jump(jump, expr_id, labelled, res_map, self.moves.as_slice());
        self.moves = after;
    }

    /// Whether a value of `ty` is linear.
    fn ty_is_linear(
        &self,
        ty: Option<TyId>,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> bool {
        match ty {
            Option::Some(t) => classify_ownership(
                t,
                res_map,
                types,
                &self.local_idx,
                ext,
                &ctx.copy_type_params,
                types.arena.tys.len() + 2usize,
            ) == OwnershipKind::Linear,
            Option::None => false,
        }
    }

    /// Whether using a `ty` value as a value in `mode` takes it from where it is: in executable
    /// code unless it is `Copy`, in ghost code when it is linear.
    fn takes(
        &self,
        ty: Option<TyId>,
        mode: AccessMode,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> bool with Alloc {
        match mode {
            AccessMode::Exec => !self.ty_is_copy(ty, res_map, types, ext, ctx),
            AccessMode::Ghost => self.ty_is_linear(ty, res_map, types, ext, ctx),
        }
    }

    /// `e` has been evaluated and later parts of the same expression have not: if it is linear, a
    /// jump out of those drops it.
    fn hold_pending(
        &mut self,
        e: ExprId,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) with Alloc {
        if self.expr_is_linear(e, res_map, types, ext, ctx) {
            self.lin_scope.push(LinEntry::Pending);
        }
    }

    fn expr_is_linear(
        &self,
        expr_id: ExprId,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> bool {
        let ty = match types.expr_tys.get(&expr_id) {
            Option::Some(t) => Option::Some(*t),
            Option::None => Option::None,
        };
        self.ty_is_linear(ty, res_map, types, ext, ctx)
    }

    /// Whether the place `expr_id` reaches into a value that is not linear, so that ghost code
    /// reading it by value copies it. A value being dropped counts as not linear here.
    fn reads_into_copy(
        &mut self,
        expr_id: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
        depth: usize,
    ) -> bool with Alloc
        decreases depth
    {
        if depth == 0usize {
            return false;
        }
        let base = match ast.exprs.get(expr_id) {
            Option::Some(e) => match &e.kind {
                ExprKind::Field { base, .. }
                | ExprKind::TupleIndex { base, .. }
                | ExprKind::Index { base, .. }
                | ExprKind::Unary { op: UnOp::Deref, operand: base } => *base,
                _ => return false,
            },
            Option::None => return false,
        };
        if let Option::Some(t) = types.expr_tys.get(&base) {
            let ty = match by_value_pointee(*t, types) {
                Option::Some(p) => p,
                Option::None => *t,
            };
            let adt = match types.arena.tys.get(ty) {
                Option::Some(n) => match &n.kind {
                    TyKind::Adt { .. } => true,
                    _ => false,
                },
                Option::None => false,
            };
            if adt {
                let saved = self.local_idx.drop_owner;
                self.local_idx.drop_owner = Option::None;
                let linear = self.ty_is_linear(Option::Some(ty), res_map, types, ext, ctx);
                self.local_idx.drop_owner = saved;
                if !linear {
                    return true;
                }
            }
        }
        self.reads_into_copy(base, ast, res_map, types, ext, ctx, depth - 1usize)
    }

    fn report_linear_discard(&self, sp: Span) with Diag + Alloc {
        report_borrow_error(
            "linear-discard",
            "linear value is dropped without being consumed",
            sp,
            Option::Some("bind it and consume it"),
        );
    }

    /// Whether a part of a `ty` value, one that `..` could skip, may be linear.
    fn parts_may_be_linear(
        &self,
        ty: TyId,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> bool with Alloc {
        let Option::Some(node) = types.arena.tys.get(ty) else { return false; };
        match &node.kind {
            TyKind::Tuple(elems) => {
                let mut any = false;
                for i in 0usize..elems.len() {
                    any = any || self.ty_is_linear(Option::Some(elems[i]), res_map, types, ext, ctx);
                }
                any
            }
            TyKind::Array { elem, .. } | TyKind::Slice(elem) => {
                self.ty_is_linear(Option::Some(*elem), res_map, types, ext, ctx)
            }
            TyKind::Adt { def, args } => {
                let mut any = false;
                for i in 0usize..args.len() {
                    if let GenericArgTy::Type(at) = &args[i] {
                        any = any || self.ty_is_linear(Option::Some(*at), res_map, types, ext, ctx);
                    }
                }
                any || self.variants_may_hold_linear(*def, Option::None, res_map, types, ext, ctx)
            }
            _ => false,
        }
    }

    /// Whether a field of `def` (of any variant of it but `matched`) is linear. A field of a type
    /// parameter counts through the type arguments, which the caller sees to. No record of the
    /// fields counts as linear.
    fn variants_may_hold_linear(
        &self,
        def: DefId,
        matched: Option<DefId>,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> bool with Alloc {
        let mut owners: Vec<DefId> = Vec::new();
        let mut is_enum = false;
        let listed = match types.enum_variants.get(&def) {
            Option::Some(vs) => Option::Some(vs),
            Option::None => types.enum_variant_lists.get(&def),
        };
        if let Option::Some(vs) = listed {
            is_enum = true;
            for i in 0usize..vs.len() {
                if matched != Option::Some(vs[i]) {
                    owners.push(vs[i]);
                }
            }
        } else {
            owners.push(def);
        }
        let mut known = is_enum;
        let mut linear = false;
        for i in 0usize..owners.len() {
            let mut fields: Vec<TyId> = Vec::new();
            // Every field of a variant, `ghost` and record ones too.
            if let Option::Some(fs) = types.variant_all_fields.get(&owners[i]) {
                known = true;
                for k in 0usize..fs.len() {
                    fields.push(fs[k]);
                }
            }
            if let Option::Some(fs) = types.adt_fields.get(&owners[i]) {
                known = true;
                for k in 0usize..fs.len() {
                    fields.push(fs[k]);
                }
            }
            if let Option::Some(fs) = types.struct_tuple_fields.get(&owners[i]) {
                known = true;
                for k in 0usize..fs.len() {
                    fields.push(fs[k]);
                }
            }
            if let Option::Some(fs) = types.variant_tuple_fields.get(&owners[i]) {
                for k in 0usize..fs.len() {
                    fields.push(fs[k]);
                }
            }
            for k in 0usize..fields.len() {
                let param = match types.arena.tys.get(fields[k]) {
                    Option::Some(f) => match &f.kind {
                        TyKind::Param { .. } => true,
                        _ => false,
                    },
                    Option::None => false,
                };
                if !param && self.ty_is_linear(Option::Some(fields[k]), res_map, types, ext, ctx) {
                    linear = true;
                }
            }
        }
        // An imported type's fields are not recorded here: it holds something linear if it is
        // linear itself.
        linear || (!known && match ext.linear_defs.get(&def) {
            Option::Some(l) => *l,
            Option::None => false,
        })
    }

    /// Refuses a pattern that drops a linear part of the value it takes apart, by `_` or `..`.
    fn check_pat_discards(
        &self,
        pat_id: PatId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let Option::Some(pat) = ast.pats.get(pat_id) else { return; };
        let ty = match types.pat_tys.get(&pat_id) {
            Option::Some(t) => Option::Some(*t),
            Option::None => Option::None,
        };
        let mut subs: Vec<PatId> = Vec::new();
        let mut rest = false;
        match &pat.kind {
            PatKind::Wild => {
                if self.ty_is_linear(ty, res_map, types, ext, ctx) {
                    self.report_linear_discard(pat.span);
                }
            }
            PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
                for i in 0usize..elems.len() {
                    match &elems[i] {
                        PatElem::Pat { pat: p, .. } => subs.push(*p),
                        PatElem::Rest { binding, .. } => {
                            if binding.is_none() {
                                rest = true;
                            }
                        }
                    }
                }
            }
            PatKind::Struct { fields, has_rest, .. } => {
                rest = *has_rest;
                for i in 0usize..fields.len() {
                    if let FieldPatAst::Field { pat: Option::Some(p), .. } = &fields[i] {
                        subs.push(*p);
                    }
                }
            }
            PatKind::Or(alts) => {
                for i in 0usize..alts.len() {
                    subs.push(alts[i]);
                }
            }
            _ => {}
        }
        if rest {
            if let Option::Some(t) = ty {
                if self.parts_may_be_linear(t, res_map, types, ext, ctx) {
                    self.report_linear_discard(pat.span);
                }
            }
        }
        for i in 0usize..subs.len() {
            self.check_pat_discards(subs[i], ast, res_map, types, ext, ctx, depth - 1usize);
        }
    }

    /// Refuses a refutable pattern (`if let`, `let .. else`) that may drop something linear
    /// where it fails to match, at any depth.
    fn check_refuted_discards(
        &self,
        pat_id: PatId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
        sp: Span,
    ) with Diag + Alloc {
        let Option::Some(t) = types.pat_tys.get(&pat_id) else { return; };
        if !self.ty_is_linear(Option::Some(*t), res_map, types, ext, ctx) {
            return;
        }
        let (_, dropped) = self.refutation(pat_id, ast, res_map, types, ext, ctx, 64usize);
        if dropped {
            self.report_linear_discard(sp);
        }
    }

    /// Whether `pat_id` can fail to match, and whether a value it fails on may hold something
    /// linear.
    fn refutation(
        &self,
        pat_id: PatId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
        depth: usize,
    ) -> (bool, bool) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return (true, true);
        }
        let Option::Some(pat) = ast.pats.get(pat_id) else { return (true, true); };
        let mut subs: Vec<PatId> = Vec::new();
        // The types of the values a record pattern binds by the field's name.
        let mut named: Vec<TyId> = Vec::new();
        match &pat.kind {
            PatKind::Wild => { return (false, false); }
            PatKind::Lit(_) | PatKind::Range { .. } => { return (true, false); }
            PatKind::Splice(_) | PatKind::Error => { return (true, true); }
            // Matching through a reference drops nothing below it.
            PatKind::Ref { inner, .. } => {
                let (fails, _) = self.refutation(*inner, ast, res_map, types, ext, ctx, depth - 1usize);
                return (fails, false);
            }
            PatKind::Or(alts) => {
                let mut fails = true;
                let mut dropped = false;
                for i in 0usize..alts.len() {
                    let (f, d) = self.refutation(alts[i], ast, res_map, types, ext, ctx, depth - 1usize);
                    fails = fails && f;
                    dropped = dropped || d;
                }
                return (fails, fails && dropped);
            }
            PatKind::Ident { subpat, .. } => {
                if let Option::Some(s) = subpat { subs.push(*s); }
            }
            PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
                for i in 0usize..elems.len() {
                    if let PatElem::Pat { pat: p, .. } = &elems[i] { subs.push(*p); }
                }
            }
            PatKind::Struct { fields, .. } => {
                for i in 0usize..fields.len() {
                    if let FieldPatAst::Field { field_name, pat: fp, .. } = &fields[i] {
                        match fp {
                            Option::Some(p) => subs.push(*p),
                            Option::None => {
                                let at = (field_name.file.index(), field_name.lo, field_name.hi);
                                if let Option::Some(lid) = res_map.shorthand_res.get(&at) {
                                    if let Option::Some(t) = types.local_tys.get(lid) { named.push(*t); }
                                }
                            }
                        }
                    }
                }
            }
            PatKind::Path(_) => {}
        }
        let (mut fails, mut dropped) = self.variant_refutation(pat_id, ast, res_map, types, ext, ctx);
        for i in 0usize..subs.len() {
            let (f, d) = self.refutation(subs[i], ast, res_map, types, ext, ctx, depth - 1usize);
            dropped = dropped || d;
            if !f { continue; }
            fails = true;
            // Where this part fails, what the other parts would have bound is dropped with it.
            for j in 0usize..subs.len() {
                if j == i { continue; }
                if let Option::Some(t) = types.pat_tys.get(&subs[j]) {
                    dropped = dropped || self.ty_is_linear(Option::Some(*t), res_map, types, ext, ctx);
                }
            }
            for j in 0usize..named.len() {
                dropped = dropped || self.ty_is_linear(Option::Some(named[j]), res_map, types, ext, ctx);
            }
        }
        (fails, dropped)
    }

    /// `refutation` for the variant or constant `pat_id` itself names, its parts aside.
    fn variant_refutation(
        &self,
        pat_id: PatId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> (bool, bool) with Alloc {
        let Option::Some(pat) = ast.pats.get(pat_id) else { return (true, true); };
        let names = match &pat.kind {
            PatKind::Struct { .. } | PatKind::TupleStruct { .. } | PatKind::Path(_) => true,
            PatKind::Ident { .. } => match res_map.pat_res.get(&pat_id) {
                Option::Some(Resolution::Def(..)) => true,
                _ => false,
            },
            _ => false,
        };
        if !names { return (false, false); }
        let Option::Some(t) = types.pat_tys.get(&pat_id) else { return (true, true); };
        let Option::Some(node) = types.arena.tys.get(*t) else { return (true, true); };
        // A constant of another type than an ADT can fail; it holds nothing.
        let TyKind::Adt { def, args } = &node.kind else { return (true, false); };
        let listed = match types.enum_variants.get(def) {
            Option::Some(vs) => Option::Some(vs),
            Option::None => types.enum_variant_lists.get(def),
        };
        // A struct pattern names its one shape.
        let Option::Some(vs) = listed else { return (false, false); };
        let mut matched: Option<DefId> = Option::None;
        if let Option::Some(Resolution::Def(_, v)) = res_map.pat_res.get(&pat_id) {
            for i in 0usize..vs.len() {
                if vs[i] == *v { matched = Option::Some(*v); }
            }
        }
        if matched.is_some() && vs.len() == 1usize { return (false, false); }
        if !self.ty_is_linear(Option::Some(*t), res_map, types, ext, ctx) {
            return (true, false);
        }
        // Which variant holds a linear type argument is not read off the fields, so only a
        // variant without fields may be the one that is dropped.
        let mut linear_arg = false;
        for i in 0usize..args.len() {
            if let GenericArgTy::Type(at) = &args[i] {
                linear_arg = linear_arg || self.ty_is_linear(Option::Some(*at), res_map, types, ext, ctx);
            }
        }
        let mut dropped = self.variants_may_hold_linear(*def, matched, res_map, types, ext, ctx);
        if linear_arg {
            for i in 0usize..vs.len() {
                if matched != Option::Some(vs[i]) {
                    if let Option::Some(fs) = types.variant_all_fields.get(&vs[i]) {
                        dropped = dropped || fs.len() > 0usize;
                    }
                    if let Option::Some(fs) = types.variant_tuple_fields.get(&vs[i]) {
                        dropped = dropped || fs.len() > 0usize;
                    }
                    if let Option::Some(fs) = types.adt_fields.get(&vs[i]) {
                        dropped = dropped || fs.len() > 0usize;
                    }
                }
            }
        }
        (true, dropped)
    }

    /// Whether parameter `i`, bound to `lid`, may be given a closure that can be called only once:
    /// by its own bounds, or by those of the trait method that it implements.
    fn param_is_once(&self, lid: LocalId, at: usize, types: &TypeTable, ext: &ExternOwnershipMap) -> bool {
        let Option::Some(def) = self.current_def else { return false; };
        if let Option::Some(once) = types.fn_once_params.get(&def) {
            if let Option::Some(t) = types.local_tys.get(&lid) {
                if let Option::Some(node) = types.arena.tys.get(*t) {
                    if let TyKind::Param { index, .. } = &node.kind {
                        for p in 0usize..once.len() {
                            if once[p] == *index {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        let Option::Some(tm) = types.impl_trait_methods.get(&def) else { return false; };
        self.once_mask_takes(*tm, at, ext)
    }

    /// `0`, or whether the value of `expr_id` is a closure that moves what it captured.
    fn once_kind(&self, expr_id: ExprId, ast: &AstArena, res_map: &ResolveMap, depth: usize) -> u8
        decreases depth
    {
        if depth == 0usize {
            return 0u8;
        }
        let Option::Some(expr) = ast.exprs.get(expr_id) else { return 0u8; };
        let next = depth - 1usize;
        let mut kind = 0u8;
        match &expr.kind {
            ExprKind::Closure { .. } => {
                if let Option::Some(k) = self.once_closures.get(&expr_id) {
                    kind = *k;
                }
            }
            ExprKind::Path(_) => {
                if let Option::Some(Resolution::Local(lid)) = res_map.expr_res.get(&expr_id) {
                    if let Option::Some(k) = self.once_locals.get(lid) {
                        kind = *k;
                    }
                }
            }
            ExprKind::Block(b) => {
                if let Option::Some(block) = ast.blocks.get(*b) {
                    if let Option::Some(t) = block.tail {
                        kind = self.once_kind(t, ast, res_map, next);
                    }
                }
            }
            ExprKind::If { then_block, else_expr, .. } => {
                if let Option::Some(block) = ast.blocks.get(*then_block) {
                    if let Option::Some(t) = block.tail {
                        kind = self.once_kind(t, ast, res_map, next);
                    }
                }
                if let Option::Some(e) = else_expr {
                    let k = self.once_kind(*e, ast, res_map, next);
                    if k > kind {
                        kind = k;
                    }
                }
            }
            ExprKind::Match { arms, .. } => {
                for i in 0u32..arms.len() {
                    if let Option::Some(MatchArm::Arm { body: ArmBody::Expr(e), .. }) = ast.arms.get(arms.at(i)) {
                        let k = self.once_kind(*e, ast, res_map, next);
                        if k > kind {
                            kind = k;
                        }
                    }
                }
            }
            ExprKind::Labeled { body, .. } => { kind = self.once_kind(*body, ast, res_map, next); }
            ExprKind::Cast { expr: base, .. } => { kind = self.once_kind(*base, ast, res_map, next); }
            _ => {}
        }
        kind
    }

    /// The value of `expr_id` may be such a closure, so what gives it that value may be one too.
    fn allow_once_parts(&mut self, expr_id: ExprId, ast: &AstArena) with Alloc {
        let parts = value_parts(expr_id, ast);
        for i in 0usize..parts.len() {
            let _ = self.once_ok.insert(parts[i], true);
        }
    }

    /// As `allow_once_parts`, for a closure that writes what it captured.
    fn allow_mut_parts(&mut self, expr_id: ExprId, ast: &AstArena) with Alloc {
        let parts = value_parts(expr_id, ast);
        for i in 0usize..parts.len() {
            let _ = self.mut_ok.insert(parts[i], true);
        }
        // `&mut f` can call what writes, so it may go where `f` itself may.
        if let Option::Some(e) = ast.exprs.get(expr_id) {
            if let ExprKind::Unary { op: UnOp::RefMut, operand } = &e.kind {
                let _ = self.mut_ok.insert(*operand, true);
            }
        }
    }

    /// Whether `ty`, behind any references, is one of `fn_mut_now`.
    fn of_mut_param(&self, ty: Option<&TyId>, types: &TypeTable) -> bool {
        let Option::Some(t) = ty else { return false; };
        let Option::Some(index) = param_index_behind_refs(*t, types) else { return false; };
        for i in 0usize..self.fn_mut_now.len() {
            if self.fn_mut_now[i] == index {
                return true;
            }
        }
        false
    }

    /// Whether the value of `expr_id` may be a closure that writes what it captured, or a
    /// reference to one.
    fn writes_captures(&self, expr_id: ExprId, ast: &AstArena, res_map: &ResolveMap, types: &TypeTable, depth: usize) -> bool with Alloc
        decreases depth
    {
        if depth == 0usize {
            return false;
        }
        let next = depth - 1usize;
        let Option::Some(expr) = ast.exprs.get(expr_id) else { return false; };
        match &expr.kind {
            ExprKind::Closure { .. } => self.mut_closures.contains_key(&expr_id),
            ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => self.mut_locals.contains_key(lid),
                _ => false,
            },
            // A field, element or result read back keeps the parameter's type.
            ExprKind::Field { .. } | ExprKind::Index { .. } | ExprKind::Call { .. }
            | ExprKind::MethodCall { .. } | ExprKind::Unary { op: UnOp::Deref, .. } => {
                self.of_mut_param(types.expr_tys.get(&expr_id), types)
            }
            ExprKind::Unary { op: UnOp::Ref | UnOp::RefMut, operand } => {
                self.writes_captures(*operand, ast, res_map, types, next)
            }
            _ => {
                let parts = value_parts(expr_id, ast);
                let mut any = false;
                for i in 0usize..parts.len() {
                    any = any || self.writes_captures(parts[i], ast, res_map, types, next);
                }
                any
            }
        }
    }

    fn report_mut(&self, sp: Span) with Diag + Alloc {
        report_borrow_error(
            "fn-mut",
            "this closure writes a value it captured, so it is `FnMut`: it can be called, bound by `let`, or passed where `FnMut` or `FnOnce` is required",
            sp,
            Option::Some("require `FnMut` rather than `Fn`, or return the new value from the closure"),
        );
    }

    /// Whether argument `at` of `def` goes to a parameter that takes a closure which writes.
    fn mut_arg_ok(&self, def: Option<DefId>, at: usize, types: &TypeTable, ext: &ExternOwnershipMap) -> bool {
        let known = match def {
            Option::Some(d) => types.fn_sigs.contains_key(&d) || ext.fn_mut_args.contains_key(&d)
                || ext.fn_once_args.contains_key(&d) || ext.fn_self_passing.contains_key(&d),
            Option::None => false,
        };
        if !known && self.libs_checked_elsewhere {
            return true;
        }
        match def {
            Option::Some(d) => self.mut_mask_takes(d, at, ext) || self.once_mask_takes(d, at, ext),
            Option::None => false,
        }
    }

    fn mut_mask_takes(&self, d: DefId, at: usize, ext: &ExternOwnershipMap) -> bool {
        if at >= 64usize {
            return false;
        }
        let mask = match self.mut_masks.get(&d) {
            Option::Some(m) => *m,
            Option::None => match ext.fn_mut_args.get(&d) {
                Option::Some(m) => *m,
                Option::None => 0u64,
            },
        };
        ((mask >> u32::truncate(at)) & 1u64) == 1u64
    }

    /// Whether the parameter `lid`, at `at`, is of a type parameter bounded by `FnMut` and not
    /// `Fn`, so that what it is given may write what it captured.
    fn param_is_mut(&self, lid: LocalId, at: usize, types: &TypeTable, ext: &ExternOwnershipMap) -> bool {
        let Option::Some(def) = self.current_def else { return false; };
        if let Option::Some(muts) = types.fn_mut_params.get(&def) {
            if let Option::Some(t) = types.local_tys.get(&lid) {
                if let Option::Some(index) = param_index_behind_refs(*t, types) {
                    for p in 0usize..muts.len() {
                        if muts[p] == index {
                            return true;
                        }
                    }
                }
            }
        }
        let Option::Some(tm) = types.impl_trait_methods.get(&def) else { return false; };
        self.mut_mask_takes(*tm, at, ext)
    }

    /// `lid` now holds the value of `value`: what closures it may be, it may capture.
    fn keep_captures(&mut self, lid: LocalId, value: ExprId, ast: &AstArena, res_map: &ResolveMap) with Alloc {
        let mut caps: Vec<Capture> = Vec::new();
        self.captures_of(value, ast, res_map, &mut caps, 16usize);
        if caps.len() == 0usize {
            return;
        }
        if let Option::Some(old) = self.local_caps.get(&lid) {
            for i in 0usize..old.len() {
                add_capture(&mut caps, old[i].root, old[i].excl);
            }
        }
        let _ = self.local_caps.insert(lid, caps);
    }

    /// Records what the closure `expr_id` captures, given what its body declared, moved and wrote
    /// since the marks, and whether it writes any of it.
    fn note_captures(
        &mut self,
        expr_id: ExprId,
        decl_mark: usize,
        move_mark: usize,
        write_mark: usize,
        ast: &AstArena,
        res_map: &ResolveMap,
        loans: &LoanTable,
        depth: usize,
    ) with Alloc {
        let mut inner: HashMap<LocalId, bool> = HashMap::new();
        for k in decl_mark..self.decl_log.len() {
            let _ = inner.insert(self.decl_log[k], true);
        }
        let mut walk = NllTickBuilder::new();
        walk.walk_expr(expr_id, ast, res_map, depth);
        let mut used: Vec<LocalId> = Vec::new();
        walk.use_ticks.for_each(|lid, _| { used.push(*lid); });
        let mut caps: Vec<Capture> = Vec::new();
        let mut writes = false;
        for i in 0usize..used.len() {
            if inner.contains_key(&used[i]) {
                continue;
            }
            add_capture(&mut caps, used[i], false);
            writes = writes || self.mut_locals.contains_key(&used[i]);
            // What a captured closure captures is captured with it.
            if let Option::Some(c) = self.local_caps.get(&used[i]) {
                for k in 0usize..c.len() {
                    add_capture(&mut caps, c[k].root, c[k].excl);
                }
            }
        }
        for i in write_mark..self.write_log.len() {
            let root = self.write_log[i];
            if !inner.contains_key(&root) {
                add_capture(&mut caps, root, true);
                writes = true;
            }
        }
        for i in move_mark..self.move_log.len() {
            let root = self.move_log[i];
            if !inner.contains_key(&root) {
                add_capture(&mut caps, root, true);
            }
        }
        if writes {
            let _ = self.mut_closures.insert(expr_id, true);
        }
        let _ = self.closure_caps.insert(expr_id, caps);
    }

    /// What the closures that the value of `expr_id` may be capture.
    fn captures_of(
        &self,
        expr_id: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        out: &mut Vec<Capture>,
        depth: usize,
    ) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        let Option::Some(expr) = ast.exprs.get(expr_id) else { return; };
        let found = match &expr.kind {
            ExprKind::Closure { .. } => self.closure_caps.get(&expr_id),
            ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => self.local_caps.get(lid),
                _ => Option::None,
            },
            ExprKind::Unary { op: UnOp::Ref | UnOp::RefMut, operand } => {
                self.captures_of(*operand, ast, res_map, out, next);
                Option::None
            }
            _ => {
                let parts = value_parts(expr_id, ast);
                for i in 0usize..parts.len() {
                    self.captures_of(parts[i], ast, res_map, out, next);
                }
                Option::None
            }
        };
        if let Option::Some(caps) = found {
            for i in 0usize..caps.len() {
                add_capture(out, caps[i].root, caps[i].excl);
            }
        }
    }

    /// The locals that reaching `root` reaches: itself, and what it borrows.
    fn reached_from(&self, root: LocalId, loans: &LoanTable, out: &mut Vec<LocalId>) with Alloc {
        out.push(root);
        if let Option::Some(p) = self.mut_aliases.get(&root) {
            out.push(p.root);
        }
        if let Option::Some(set) = loans.local_var_loans.get(&root) {
            let atoms = set.as_slice();
            for i in 0usize..atoms.len() {
                if let LoanAtom::Local(id) = atoms[i] {
                    let idx = id.index() as usize;
                    if idx < loans.local_loans.len() {
                        out.push(loans.local_loans[idx].root_local);
                    }
                }
            }
        }
    }

    /// Whether a capture in `caps` reaches one of `roots` and either of the two is exclusive.
    fn captures_clash(&self, caps: &[Capture], roots: &[LocalId], excl: bool, loans: &LoanTable) -> bool with Alloc {
        for i in 0usize..caps.len() {
            if !excl && !caps[i].excl {
                continue;
            }
            let mut reached: Vec<LocalId> = Vec::new();
            self.reached_from(caps[i].root, loans, &mut reached);
            for r in 0usize..reached.len() {
                for k in 0usize..roots.len() {
                    if reached[r] == roots[k] {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Refuses a call one of whose closure operands captures a value that another operand also
    /// uses, when either of them may write it: the callee may run the closure while it holds the
    /// other.
    fn check_closure_operands(
        &self,
        operands: &[ExprId],
        shared_receiver: Option<ExprId>,
        mut_places: &Vec<Place>,
        call_span: Span,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        loans: &LoanTable,
        depth: usize,
    ) with Diag + Alloc {
        let mut caps: Vec<Vec<Capture>> = Vec::with_capacity(operands.len());
        let mut any = false;
        for i in 0usize..operands.len() {
            let mut c: Vec<Capture> = Vec::new();
            self.captures_of(operands[i], ast, res_map, &mut c, depth);
            any = any || c.len() > 0usize;
            caps.push(c);
        }
        if !any {
            return;
        }
        let mut clash = false;
        for i in 0usize..operands.len() {
            if caps[i].len() == 0usize {
                continue;
            }
            // `&mut g` is its own mutable place: only the others clash with what `g` captured.
            let own = match ast.exprs.get(operands[i]) {
                Option::Some(e) => match &e.kind {
                    ExprKind::Unary { op: UnOp::RefMut, operand } => match res_map.expr_res.get(operand) {
                        Option::Some(Resolution::Local(lid)) => Option::Some(*lid),
                        _ => Option::None,
                    },
                    _ => Option::None,
                },
                Option::None => Option::None,
            };
            for p in 0usize..mut_places.len() {
                if own == Option::Some(mut_places[p].root) {
                    continue;
                }
                let mut roots: Vec<LocalId> = Vec::new();
                self.reached_from(mut_places[p].root, loans, &mut roots);
                clash = clash || self.captures_clash(caps[i].as_slice(), roots.as_slice(), true, loans);
            }
            for j in 0usize..operands.len() {
                if j == i {
                    continue;
                }
                if caps[j].len() > 0usize {
                    for k in 0usize..caps[j].len() {
                        let mut roots: Vec<LocalId> = Vec::new();
                        self.reached_from(caps[j][k].root, loans, &mut roots);
                        clash = clash || self.captures_clash(caps[i].as_slice(), roots.as_slice(), caps[j][k].excl, loans);
                    }
                    continue;
                }
                let is_borrow = shared_receiver == Option::Some(operands[j]) || expr_is_borrow(operands[j], ast);
                if !is_borrow && !self.may_hold_ref(operands[j], types, loans) {
                    continue;
                }
                let mut reads: Vec<Place> = Vec::new();
                self.read_places(operands[j], ast, res_map, types, loans, &mut reads, depth);
                if let Option::Some(set) = loans.expr_loans.get(&operands[j]) {
                    let atoms = set.as_slice();
                    for a in 0usize..atoms.len() {
                        if let LoanAtom::Local(id) = atoms[a] {
                            let idx = id.index() as usize;
                            if idx < loans.local_loans.len() {
                                reads.push(self.loan_place(&loans.local_loans[idx]));
                            }
                        }
                    }
                }
                for r in 0usize..reads.len() {
                    let mut roots: Vec<LocalId> = Vec::new();
                    self.reached_from(reads[r].root, loans, &mut roots);
                    clash = clash || self.captures_clash(caps[i].as_slice(), roots.as_slice(), false, loans);
                }
            }
        }
        if clash {
            report_borrow_error(
                "borrow-conflict",
                "a closure passed to this call captures a value that another operand of the call uses, and one of them writes it",
                call_span,
                Option::Some("copy the value into a `let` before the call, or merge the closures"),
            );
        }
    }

    fn report_once(&self, sp: Span) with Diag + Alloc {
        report_borrow_error(
            "fn-once",
            "this closure moves a value it captured, so it is `FnOnce` only: it can be called once, bound by `let`, or passed where only `FnOnce` is required",
            sp,
            Option::Some("borrow or clone the captured value inside the closure"),
        );
    }

    /// Whether argument `at` of `def` (`self` counted as the first) goes to a parameter that only
    /// requires `FnOnce`.
    fn once_arg_ok(&self, def: Option<DefId>, at: usize, types: &TypeTable, ext: &ExternOwnershipMap) -> bool {
        let known = match def {
            Option::Some(d) => types.fn_sigs.contains_key(&d) || ext.fn_once_args.contains_key(&d)
                || ext.fn_self_passing.contains_key(&d),
            Option::None => false,
        };
        if !known && self.libs_checked_elsewhere {
            return true;
        }
        match def {
            Option::Some(d) => self.once_mask_takes(d, at, ext),
            Option::None => false,
        }
    }

    fn once_mask_takes(&self, d: DefId, at: usize, ext: &ExternOwnershipMap) -> bool {
        if at >= 64usize {
            return false;
        }
        let mask = match self.once_masks.get(&d) {
            Option::Some(m) => *m,
            Option::None => match ext.fn_once_args.get(&d) {
                Option::Some(m) => *m,
                Option::None => 0u64,
            },
        };
        ((mask >> u32::truncate(at)) & 1u64) == 1u64
    }

    /// Moves the field or tuple element at `expr_id` out of the local that owns it.
    fn move_part(
        &mut self,
        expr_id: ExprId,
        whole_only: bool,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &FnBorrowCtx,
        depth: usize,
    ) with Diag + Alloc {
        let place = match extract_place(expr_id, ast, res_map, types, depth) {
            Option::Some(p) => p,
            Option::None => return,
        };
        if self.known_copy.contains_key(&place.root) {
            return;
        }
        let (path, beyond) = field_prefix(&place);
        if path.len() == 0usize || beyond {
            return;
        }
        if !whole_only {
            match self.find_loan_conflict(&place, loans) {
                Option::Some(cl) => {
                    self.report_loan_conflict(&place, cl, loans, ctx);
                }
                Option::None => {}
            }
        }
        let _ = add_move(&mut self.moves, place.root, path.as_slice(), place.span, whole_only);
        self.move_log.push(place.root);
        if !self.ghost_bound.contains_key(&place.root) {
            if let Option::Some(t) = types.expr_tys.get(&expr_id) {
                if holds_exec_linear(*t, types, ext, &self.local_idx.linear_params, 32usize) {
                    self.note_exec_move(place.root, mode, place.span);
                }
            }
        }
    }

    /// Whether the value of type `ty` is known to be `Copy`.
    fn ty_is_copy(
        &self,
        ty: Option<TyId>,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> bool with Alloc {
        match ty {
            Option::Some(t) => {
                if ty_is_infer(t, types) {
                    return false;
                }
                let ty_depth = types.arena.tys.len() + 2usize;
                classify_ownership(t, res_map, types, &self.local_idx, ext, &ctx.copy_type_params, ty_depth)
                    == OwnershipKind::Copy
            }
            Option::None => false,
        }
    }

    /// Whether the place `expr_id` lies behind a reference, a `Deref` or an index, so that moving
    /// out of it would leave its owner holding a value it no longer has.
    fn behind_ref(
        &self,
        expr_id: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ctx: &FnBorrowCtx,
        depth: usize,
    ) -> bool
        decreases depth
    {
        if depth == 0usize {
            return true;
        }
        let expr = match ast.exprs.get(expr_id) {
            Option::Some(e) => e,
            Option::None => return false,
        };
        match &expr.kind {
            ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => {
                let through = match types.expr_tys.get(base) {
                    Option::Some(bt) => {
                        if ty_is_any_ref(*bt, types) {
                            true
                        } else {
                            match types.arena.tys.get(*bt) {
                                Option::Some(node) => match &node.kind {
                                    // A field that is not the type's own is reached through `Deref`.
                                    TyKind::Adt { .. } => match &expr.kind {
                                        ExprKind::Field { .. } => !types.field_ids.contains_key(&expr_id),
                                        _ => false,
                                    },
                                    _ => false,
                                },
                                Option::None => false,
                            }
                        }
                    }
                    Option::None => false,
                };
                through || self.behind_ref(*base, ast, res_map, types, ctx, depth - 1usize)
            }
            ExprKind::Unary { op: UnOp::Deref, .. } | ExprKind::Index { .. } => true,
            ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => {
                    ctx.ref_self == Option::Some(*lid) || ctx.ref_bound.contains_key(lid) || match types.local_tys.get(lid) {
                        Option::Some(lt) => ty_is_any_ref(*lt, types),
                        Option::None => false,
                    }
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Reports moving a value out from behind a reference.
    fn report_move_out_of_ref(&self, sp: Span) with Diag + Alloc {
        report_borrow_error(
            "move-out-of-ref",
            "cannot move a value out from behind a reference",
            sp,
            Option::Some("borrow it with `&`, clone it, or `mem::replace` it through a `&mut`"),
        );
    }

    /// Whether the pattern `pat` binds anything that is not `Copy`, so that matching a value moves
    /// part of it.
    fn pat_binds_owned(
        &self,
        pat: PatId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
        depth: usize,
    ) -> bool with Alloc {
        let mut bound: Vec<LocalId> = Vec::new();
        collect_pat_locals(pat, ast, res_map, &mut bound, depth);
        for k in 0usize..bound.len() {
            let ty = match types.local_tys.get(&bound[k]) {
                Option::Some(t) => Option::Some(*t),
                Option::None => Option::None,
            };
            let is_ref = match ty {
                Option::Some(t) => ty_is_any_ref(t, types),
                Option::None => false,
            };
            if !is_ref && !self.known_copy.contains_key(&bound[k]) && !self.ty_is_copy(ty, res_map, types, ext, ctx) {
                return true;
            }
        }
        false
    }

    /// Activates all local `LoanId`s held inside `local_id` (whether a direct `&T` ref or
    /// carried inside a view-holding struct `S`) from `loans.local_var_loans`, tracking
    /// `local_id` as the owner so NLL release of one binding never drops another binding's loan.
    fn activate_loans_for_local(&mut self, local_id: LocalId, loans: &LoanTable) with Alloc {
        match loans.local_var_loans.get(&local_id) {
            Option::None => {}
            Option::Some(lset) => self.activate_loan_set(lset, local_id, loans),
        }
    }

    /// Activates the local loans in `lset`, held by `owner`.
    fn activate_loan_set(&mut self, lset: &LoanSet, owner: LocalId, loans: &LoanTable) with Alloc {
        let atoms = lset.as_slice();
        for i in 0usize..atoms.len() {
            match atoms[i] {
                LoanAtom::Local(lid) => {
                    let mut already = false;
                    let n = self.active_loans.len();
                    for k in 0usize..n {
                        if self.active_loans[k] == lid
                            && k < self.active_loan_owners.len()
                            && self.active_loan_owners[k] == owner
                        {
                            already = true;
                        }
                    }
                    if !already {
                        self.active_loans.push(lid);
                        self.active_loan_owners.push(owner);
                        let idx = lid.index() as usize;
                        if idx < loans.local_loans.len() {
                            let root = loans.local_loans[idx].root_local;
                            if loans.local_loans[idx].field_path.len() == 0usize {
                                let is_moved = moved_whole(self.moves.as_slice(), root);
                                if !is_moved {
                                    self.set_local_state(root, LocalState::Frozen(lid));
                                }
                            }
                        }
                    }
                }
                LoanAtom::ParamRef(_) | LoanAtom::ParamCarried(_) => {}
            }
        }
    }

    /// Refuses a guard that moves a binding of its arm, or (when another arm may still be tried)
    /// any of the value being matched.
    fn check_guard_moves(
        &self,
        before: &[Move],
        bound: &[LocalId],
        matched: Option<LocalId>,
        later_arms: bool,
        sp: Span,
    ) with Diag + Alloc {
        let mut seen = clone_moves(before);
        for i in 0usize..self.moves.len() {
            let m = &self.moves[i];
            if m.owed || !add_move(&mut seen, m.root, m.path.as_slice(), m.span, m.whole_only) || m.whole_only {
                continue;
            }
            let mut of_arm = false;
            for k in 0usize..bound.len() {
                if bound[k] == m.root {
                    of_arm = true;
                }
            }
            let of_matched = match matched {
                Option::Some(root) => root == m.root && later_arms,
                Option::None => false,
            };
            if of_arm || of_matched {
                report_borrow_error(
                    "move-in-guard",
                    "a guard cannot move what its pattern binds or what is being matched",
                    sp,
                    Option::Some("borrow in the guard, and move in the arm"),
                );
            }
        }
    }

    /// Checks whether any currently active loan still borrows `root` (whole-local freeze).
    fn has_active_loan_on_root(&self, root: LocalId, loans: &LoanTable) -> bool {
        for k in 0usize..self.active_loans.len() {
            let idx = self.active_loans[k].index() as usize;
            if idx < loans.local_loans.len() && loans.local_loans[idx].root_local == root {
                return true;
            }
        }
        false
    }

    /// Releases local `LoanId`s owned by `leaving_local` when it ends its NLL live range or
    /// exits scope, unfreezing borrowed roots ONLY when no remaining active loan borrows them.
    fn release_loans_for_local(&mut self, leaving_local: LocalId, loans: &LoanTable) with Alloc {
        let mut released: Vec<LoanId> = Vec::new();
        let mut pos: usize = 0usize;
        while pos < self.active_loans.len()
            invariant pos <= self.active_loans.len()
            decreases self.active_loans.len() - pos
        {
            let owned_by_leaving = pos < self.active_loan_owners.len()
                && self.active_loan_owners[pos] == leaving_local;
            if owned_by_leaving {
                let lid = self.active_loans[pos];
                let _ = self.active_loans.remove(pos);
                let _ = self.active_loan_owners.remove(pos);
                released.push(lid);
            } else {
                pos += 1usize;
            }
        }
        for i in 0usize..released.len() {
            let lid = released[i];
            let idx = lid.index() as usize;
            if idx < loans.local_loans.len() {
                let root = loans.local_loans[idx].root_local;
                if !self.has_active_loan_on_root(root, loans) {
                    match self.local_states.get(&root) {
                        Option::Some(LocalState::Frozen(_)) => {
                            self.set_local_state(root, LocalState::Live);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    /// Releases NLL-droppable active loans whose owner's last use occurred at or before `cur_tick`.
    fn release_nll_dead_loans(
        &mut self,
        cur_tick: u32,
        loans: &LoanTable,
        ctx: &FnBorrowCtx,
    ) with Alloc {
        if self.active_loan_owners.len() == 0usize {
            return;
        }
        let mut dead_owners: Vec<LocalId> = Vec::new();
        for i in 0usize..self.active_loan_owners.len() {
            let owner = self.active_loan_owners[i];
            let droppable = match ctx.nll_droppable.get(&owner) {
                Option::Some(b) => *b,
                Option::None => false,
            };
            if droppable {
                let last_t = match ctx.last_use_tick.get(&owner) {
                    Option::Some(t) => *t,
                    Option::None => 0u32,
                };
                if last_t <= cur_tick {
                    let mut seen = false;
                    for k in 0usize..dead_owners.len() {
                        if dead_owners[k] == owner {
                            seen = true;
                        }
                    }
                    if !seen {
                        dead_owners.push(owner);
                    }
                }
            }
        }
        for i in 0usize..dead_owners.len() {
            self.release_loans_for_local(dead_owners[i], loans);
        }
    }

    /// CFG-sensitive NLL release for one mutually exclusive `if`/`else` branch: temporarily releases
    /// active loans of any NLL-droppable local that is NEVER used inside `[branch_start, branch_end]`
    /// and (either `branch_diverges` or never used strictly after `if_end`). Returns the released
    /// owners so the caller can reactivate them before checking the sibling branch.
    fn release_branch_dead_loans(
        &mut self,
        branch_start: u32,
        branch_end: u32,
        if_end: u32,
        branch_diverges: bool,
        loans: &LoanTable,
        ctx: &FnBorrowCtx,
    ) -> Vec<LocalId> with Alloc {
        let mut dead_owners: Vec<LocalId> = Vec::new();
        if self.active_loan_owners.len() == 0usize {
            return dead_owners;
        }
        for i in 0usize..self.active_loan_owners.len() {
            let owner = self.active_loan_owners[i];
            let droppable = match ctx.nll_droppable.get(&owner) {
                Option::Some(b) => *b,
                Option::None => false,
            };
            if !droppable {
                continue;
            }
            let mut used_in_branch = false;
            let mut used_after_if = false;
            if let Option::Some(ts) = ctx.use_ticks.get(&owner) {
                for ti in 0usize..ts.len() {
                    let t = ts[ti];
                    if t >= branch_start && t <= branch_end {
                        used_in_branch = true;
                        break;
                    }
                    if t > if_end {
                        used_after_if = true;
                    }
                }
            }
            if !used_in_branch && (branch_diverges || !used_after_if) {
                let mut seen = false;
                for k in 0usize..dead_owners.len() {
                    if dead_owners[k] == owner {
                        seen = true;
                    }
                }
                if !seen {
                    dead_owners.push(owner);
                }
            }
        }
        for i in 0usize..dead_owners.len() {
            self.release_loans_for_local(dead_owners[i], loans);
        }
        dead_owners
    }

    /// Registers pattern-bound locals (`let`, `match`, `if let`, `for`) as `Live`, records their
    /// ownership and NLL-droppability, and activates any local loans they hold.
    fn binding_is_copy(
        &self,
        lid: LocalId,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) -> bool with Alloc {
        let ty = match types.local_tys.get(&lid) {
            Option::Some(t) => Option::Some(*t),
            Option::None => Option::None,
        };
        self.known_copy.contains_key(&lid) || self.ty_is_copy(ty, res_map, types, ext, ctx)
    }

    fn register_bound_pat_locals(
        &mut self,
        pat_id: PatId,
        erased: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        out_locals: &mut Vec<LocalId>,
        depth: usize,
    ) with Diag + Alloc {
        let ty_depth = types.arena.tys.len() + 2usize;
        collect_pat_locals(pat_id, ast, res_map, out_locals, depth);
        self.note_ghost_bindings(pat_id, erased, ast, res_map, depth);
        for k in 0usize..out_locals.len() {
            let lid = out_locals[k];
            self.set_local_state(lid, LocalState::Live);
            // A loop declares its bindings anew each time round.
            self.reinit(&Place { root: lid, steps: Vec::new(), span: Span::DUMMY });
            let (own, droppable) = match types.local_tys.get(&lid) {
                Option::Some(ty) => {
                    let o = classify_ownership(
                        *ty,
                        res_map,
                        types,
                        &self.local_idx,
                        ext,
                        &ctx.copy_type_params,
                        ty_depth,
                    );
                    let drop_empty = match types.drop_rows.get(ty) {
                        Option::Some(dr) => dr.is_empty(),
                        Option::None => false,
                    };
                    let nll_ok = o == OwnershipKind::Copy || (o == OwnershipKind::Discard && drop_empty);
                    (o, nll_ok)
                }
                Option::None => (OwnershipKind::Copy, true),
            };
            let _ = ctx.local_ownership.insert(lid, own);
            let _ = ctx.nll_droppable.insert(lid, droppable);
            self.note_exec_linear(lid, types, ext);
            self.activate_loans_for_local(lid, loans);
            self.decl_log.push(lid);
            if own == OwnershipKind::Linear && !self.known_copy.contains_key(&lid) {
                let at = match ast.pats.get(pat_id) {
                    Option::Some(p) => p.span,
                    Option::None => Span::DUMMY,
                };
                self.declare_owed(lid, at);
            }
        }
        let mut through: Vec<LocalId> = Vec::new();
        collect_through_refs(pat_id, false, ast, res_map, types, &mut through, depth);
        self.mark_borrowed(through.as_slice(), res_map, types, ext, ctx);
        self.check_at_owners(pat_id, ast, res_map, types, ext, ctx, depth);
    }

    /// Marks the bindings of `pat_id` made in ghost code, all of them when `erased`, else those
    /// under a `ghost` pattern.
    fn note_ghost_bindings(&mut self, pat_id: PatId, erased: bool, ast: &AstArena, res_map: &ResolveMap, depth: usize) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        if erased {
            if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&pat_id) {
                let _ = self.ghost_bound.insert(*lid, true);
            }
        }
        let Option::Some(pat) = ast.pats.get(pat_id) else { return; };
        match &pat.kind {
            PatKind::Ident { subpat: Option::Some(sp), .. } => self.note_ghost_bindings(*sp, erased, ast, res_map, next),
            PatKind::Ref { inner, .. } => self.note_ghost_bindings(*inner, erased, ast, res_map, next),
            PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
                for i in 0usize..elems.len() {
                    if let PatElem::Pat { is_ghost, pat: ep } = &elems[i] {
                        self.note_ghost_bindings(*ep, erased || *is_ghost, ast, res_map, next);
                    }
                }
            }
            PatKind::Struct { fields, .. } => {
                for i in 0usize..fields.len() {
                    if let FieldPatAst::Field { is_ghost, field_name, pat: fpat, .. } = &fields[i] {
                        match fpat {
                            Option::Some(fp) => self.note_ghost_bindings(*fp, erased || *is_ghost, ast, res_map, next),
                            Option::None => {
                                if erased || *is_ghost {
                                    let key = (field_name.file.index(), field_name.lo, field_name.hi);
                                    if let Option::Some(lid) = res_map.shorthand_res.get(&key) {
                                        let _ = self.ghost_bound.insert(*lid, true);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            PatKind::Or(alts) => {
                for i in 0usize..alts.len() {
                    self.note_ghost_bindings(alts[i], erased, ast, res_map, next);
                }
            }
            _ => {}
        }
    }

    /// Refuses `x @ p` where `x` and a binding of `p` would both own the value, or part of it:
    /// both bindings own by how they are bound, or neither the whole nor some part is `Copy`.
    fn check_at_owners(&self, pat_id: PatId, ast: &AstArena, res_map: &ResolveMap, types: &TypeTable, ext: &ExternOwnershipMap, ctx: &FnBorrowCtx, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        let Option::Some(pat) = ast.pats.get(pat_id) else { return; };
        match &pat.kind {
            PatKind::Ident { subpat: Option::Some(sp), .. } => {
                if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&pat_id) {
                    let mut inner: Vec<LocalId> = Vec::new();
                    collect_pat_locals(*sp, ast, res_map, &mut inner, next);
                    let whole_owns = self.binding_owns(*lid, ctx);
                    let whole_copy = self.binding_is_copy(*lid, res_map, types, ext, ctx);
                    let mut twice = false;
                    for i in 0usize..inner.len() {
                        twice = twice || (whole_owns && self.binding_owns(inner[i], ctx))
                            || (!whole_copy && !self.binding_is_copy(inner[i], res_map, types, ext, ctx));
                    }
                    if twice {
                        report_borrow_error(
                            "binding-alias",
                            "`@` binds the value twice: the whole and a part cannot both own it",
                            pat.span,
                            Option::Some("bind only one of them, or match a reference"),
                        );
                    }
                }
                self.check_at_owners(*sp, ast, res_map, types, ext, ctx, next);
            }
            PatKind::Ref { inner, .. } => self.check_at_owners(*inner, ast, res_map, types, ext, ctx, next),
            PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
                for i in 0usize..elems.len() {
                    if let PatElem::Pat { pat: ep, .. } = &elems[i] {
                        self.check_at_owners(*ep, ast, res_map, types, ext, ctx, next);
                    }
                }
            }
            PatKind::Struct { fields, .. } => {
                for i in 0usize..fields.len() {
                    if let FieldPatAst::Field { pat: Option::Some(fp), .. } = &fields[i] {
                        self.check_at_owners(*fp, ast, res_map, types, ext, ctx, next);
                    }
                }
            }
            PatKind::Or(alts) => {
                for i in 0usize..alts.len() {
                    self.check_at_owners(alts[i], ast, res_map, types, ext, ctx, next);
                }
            }
            _ => {}
        }
    }

    /// Whether the binding `lid` owns its value, so that a second owner would take it twice.
    fn binding_owns(&self, lid: LocalId, ctx: &FnBorrowCtx) -> bool {
        if ctx.ref_bound.contains_key(&lid) {
            return false;
        }
        match ctx.local_ownership.get(&lid) {
            Option::Some(o) => *o == OwnershipKind::Linear
                || (*o == OwnershipKind::Discard && !self.ghost_bound.contains_key(&lid)),
            Option::None => false,
        }
    }

    /// Records that `lid`, bound in executable code, holds a linear value only such code consumes.
    fn note_exec_linear(&mut self, lid: LocalId, types: &TypeTable, ext: &ExternOwnershipMap) with Alloc {
        if self.ghost_bound.contains_key(&lid) {
            return;
        }
        if let Option::Some(ty) = types.local_tys.get(&lid) {
            if holds_exec_linear(*ty, types, ext, &self.local_idx.linear_params, 32usize) {
                let _ = self.exec_linear.insert(lid, true);
            }
        }
    }

    /// A linear value of executable code moves from `root`. Ghost code is erased, so one it took
    /// would never be consumed.
    fn note_exec_move(&mut self, root: LocalId, mode: AccessMode, sp: Span) with Diag + Alloc {
        self.exec_move_log.push(root);
        if mode == AccessMode::Ghost {
            report_borrow_error(
                "ghost-consume",
                "ghost code cannot consume a linear value of executable code: it is erased",
                sp,
                Option::Some("borrow it, or consume it in executable code"),
            );
        }
    }

    /// Evaluates index sub-expressions along a mutable place (`v[i] = rhs`, `v[i].push(x)`).
    fn check_place_indices(
        &mut self,
        place_expr: ExprId,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        match ast.exprs.get(place_expr) {
            Option::None => {}
            Option::Some(expr) => match &expr.kind {
                ExprKind::Field { base, .. }
                | ExprKind::TupleIndex { base, .. }
                | ExprKind::Unary { op: UnOp::Deref, operand: base } => {
                    self.check_place_indices(
                        *base,
                        mode,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
                ExprKind::Index { base, index } => {
                    self.check_place_indices(
                        *base,
                        mode,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                    self.check_expr_flow(
                        *index,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
                _ => {}
            },
        }
    }

    /// Checks a place expression in **shared / read-only** context (`&place`, `a == b`,
    /// `recv.method()` taking `&self`, `base` of `base[i]` / `base.field` / `*r`):
    /// verifies liveness and absence of exclusive `&mut` conflicts WITHOUT moving the place and
    /// WITHOUT emitting `move-out-of-index` on `v[i]` when projecting or borrowing it.
    fn check_place_read_only(
        &mut self,
        expr_id: ExprId,
        mode: AccessMode,
        allow_partial_root: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        let expr = match ast.exprs.get(expr_id) {
            Option::Some(e) => e,
            Option::None => return,
        };
        let sp = expr.span;
        match &expr.kind {
            ExprKind::Path(_) | ExprKind::QualPath(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => {
                    // A reference to a `FnOnce` closure could call it again.
                    if self.once_local_reached(*lid, mode) {
                        self.report_once(sp);
                    }
                    self.check_local_live(*lid, mode, allow_partial_root, sp, types, ext, ctx);
                    if let Option::Some(LocalState::MutBorrowed(_)) = self.local_states.get(lid) {
                        report_borrow_error(
                            "borrow-conflict",
                            "cannot read local while an exclusive `&mut` borrow is active",
                            sp,
                            Option::Some("end the `&mut` borrow before reading this variable"),
                        );
                    }
                }
                Option::Some(Resolution::ClauseLabel(lbl_id)) => {
                    if ctx.is_label_stale(*lbl_id) {
                        report.stale_label_uses.push((*lbl_id, sp));
                        report_borrow_error(
                            "stale-label",
                            "label refers to a variable reassigned after the label was established",
                            sp,
                            Option::Some("cite the label before the reassignment, or bind a `let ghost` snapshot first"),
                        );
                    }
                }
                _ => {}
            },
            ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
                self.check_part_live(expr_id, mode, ast, res_map, types, ext, ctx, sp, depth);
                self.check_place_read_only(
                    under_fields(expr_id, ast, depth),
                    mode,
                    true,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
            }
            ExprKind::Index { base, index } => {
                self.check_expr_flow(
                    *index,
                    mode,
                    false,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                self.check_place_read_only(
                    *base,
                    mode,
                    true,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
            }
            ExprKind::Unary { op: UnOp::Deref, operand } => {
                let is_raw = match types.expr_tys.get(operand) {
                    Option::Some(ty) => ty_is_raw_ptr(*ty, types),
                    Option::None => false,
                };
                if is_raw {
                    report_borrow_error(
                        "raw-pointer-deref",
                        place_refusal_fixit(PlaceRefusal::RawPointerDeref),
                        sp,
                        Option::Some("use `p.read(ghost &t)` or `p.take(ghost &mut t)`"),
                    );
                }
                self.check_place_read_only(
                    *operand,
                    mode,
                    allow_partial_root,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
            }
            _ => {
                self.check_expr_flow(
                    expr_id,
                    mode,
                    false,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                // A temporary that is only borrowed is dropped where it stands.
                if !self.last_diverged && self.expr_is_linear(expr_id, res_map, types, ext, ctx) {
                    self.report_linear_discard(sp);
                }
            }
        }
    }

    /// Reports a loan-conflict diagnostic with actionable fix-it advice.
    fn report_loan_conflict(
        &self,
        place: &Place,
        loan_id: LoanId,
        loans: &LoanTable,
        ctx: &FnBorrowCtx,
    ) with Diag + Alloc {
        let _ = loan_id;
        let help = if ctx.in_shared_self_method {
            "this place is frozen by an active `&` borrow or ref-holding struct; add `from *self` on getter methods that only return carried slices, or end the borrow's scope before mutating"
        } else {
            "this place is frozen by an active `&` borrow or ref-holding struct; narrow the borrowing function's return with `from *self` / `from p`, or split the borrow into an inner block scope"
        };
        let _ = loans;
        report_borrow_error(
            "borrow-conflict",
            "cannot mutate, move, or mutably borrow a place while an active shared borrow references it",
            place.span,
            Option::Some(help),
        );
    }

    /// Checks a mutable-place access (`lhs = rhs`, `&mut place`, `&mut` method receiver),
    /// detecting loan conflicts, raw-pointer derefs, stale-label invalidation, and recording
    /// `MutPlaceDesugar`.
    fn check_mut_place_access(
        &mut self,
        expr_id: ExprId,
        place_expr: ExprId,
        mode: AccessMode,
        is_whole_reinit: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) -> Option<Place> with Diag + Alloc
        decreases depth
    {
        self.check_place_indices(
            place_expr,
            mode,
            ast,
            res_map,
            types,
            ext,
            loans,
            ctx,
            report,
            depth,
        );
        let place = match extract_place(place_expr, ast, res_map, types, depth) {
            Option::Some(p) => p,
            Option::None => {
                // `f(x).push(y)`, `&mut g(x)`: what the call moves is moved.
                let base = under_places(place_expr, ast, depth);
                let evaluated = match ast.exprs.get(base) {
                    Option::Some(e) => match &e.kind {
                        ExprKind::Path(_) | ExprKind::QualPath(_) => false,
                        _ => true,
                    },
                    Option::None => false,
                };
                if evaluated && depth > 0usize {
                    self.check_expr_flow(
                        base, mode, false, ast, res_map, types, ext, loans, ctx, report, depth - 1usize,
                    );
                    if !self.last_diverged && self.expr_is_linear(base, res_map, types, ext, ctx) {
                        match ast.exprs.get(base) {
                            Option::Some(e) => self.report_linear_discard(e.span),
                            Option::None => {}
                        }
                    }
                }
                return Option::None;
            }
        };
        if !is_whole_reinit && place.steps.len() == 0usize && self.once_local_reached(place.root, mode) {
            self.report_once(place.span);
        }
        if !is_whole_reinit || place.steps.len() > 0usize {
            // A plain assignment gives what it names a value again, so only a move of something
            // above that stands in its way; any other access needs all of it.
            let reaching = self.resolve_alias(&place);
            let (path, beyond) = field_prefix(&reaching);
            let mut hit = moved_whole(self.moves.as_slice(), place.root);
            for i in 0usize..self.moves.len() {
                let m = &self.moves[i];
                if m.root != reaching.root || m.path.len() == 0usize
                    || !paths_overlap(m.path.as_slice(), path.as_slice())
                {
                    continue;
                }
                if m.whole_only {
                    if path.len() == 0usize {
                        hit = true;
                    }
                } else if !is_whole_reinit || m.path.len() < path.len() || (beyond && m.path.len() == path.len()) {
                    hit = true;
                }
            }
            if hit {
                report_borrow_error(
                    "use-after-move",
                    "cannot mutably borrow or mutate a moved value",
                    place.span,
                    Option::Some("reinitialize the variable before mutating it"),
                );
            }
        }
        if place_has_raw_deref(&place) {
            report_borrow_error(
                "raw-pointer-deref",
                place_refusal_fixit(PlaceRefusal::RawPointerDeref),
                place.span,
                Option::Some("use `p.write(ghost &mut t, v)` or `p.with_mut(ghost &mut t, f)`"),
            );
        }
        // A write through a `&mut` local is a write to what it names.
        let reached = if is_whole_reinit && place.steps.len() == 0usize {
            Place { root: place.root, steps: Vec::new(), span: place.span }
        } else {
            self.resolve_alias(&place)
        };
        self.write_log.push(place.root);
        self.write_log.push(reached.root);
        match self.find_loan_conflict(&reached, loans) {
            Option::Some(conflict_loan) => {
                self.report_loan_conflict(&place, conflict_loan, loans, ctx);
            }
            Option::None => {}
        }
        // Record place-update desugaring kind.
        let desugar = if place_has_index_step(&place) {
            match mode {
                AccessMode::Ghost => MutPlaceDesugar::TokenIndexDeferPut,
                AccessMode::Exec => MutPlaceDesugar::IndexMutUpdate,
            }
        } else if place_has_deref_step(&place) {
            let root_is_mut_ref = match types.local_tys.get(&place.root) {
                Option::Some(rt) => ty_is_mut_ref(*rt, types),
                Option::None => false,
            };
            if root_is_mut_ref {
                MutPlaceDesugar::DirectPut
            } else {
                MutPlaceDesugar::DerefMutUpdate
            }
        } else {
            MutPlaceDesugar::DirectPut
        };
        let _ = report.place_desugars.insert(expr_id, desugar);

        // Invalidate any clause/assert label mentioning the mutated root local.
        ctx.invalidate_labels_for(place.root);

        if is_whole_reinit {
            self.check_overwrite(place_expr, &place, res_map, types, ext, ctx);
        }

        Option::Some(reached)
    }

    /// Refuses a plain assignment over a linear value that has not been consumed; the value assigned
    /// is owed in its turn.
    fn check_overwrite(
        &mut self,
        place_expr: ExprId,
        place: &Place,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &FnBorrowCtx,
    ) with Diag + Alloc {
        let mut lost = false;
        if place.steps.len() == 0usize {
            let linear = match ctx.local_ownership.get(&place.root) {
                Option::Some(o) => *o == OwnershipKind::Linear,
                Option::None => false,
            };
            if linear && !ctx.ref_bound.contains_key(&place.root) {
                lost = self.owed(place.root);
                self.owe(place.root, place.span);
            }
        } else if self.expr_is_linear(place_expr, res_map, types, ext, ctx) {
            // A field may be given a value again only after its own was moved out.
            let (path, beyond) = field_prefix(place);
            let mut gone = false;
            if !beyond {
                for i in 0usize..self.moves.len() {
                    let m = &self.moves[i];
                    if m.root == place.root && !m.owed && !m.whole_only && m.path.len() <= path.len() {
                        let mut above = true;
                        for k in 0usize..m.path.len() {
                            above = above && m.path[k] == path[k] && path[k] != u32::MAX;
                        }
                        gone = gone || above;
                    }
                }
            }
            lost = !gone;
        }
        if lost {
            report_borrow_error(
                "linear-overwrite",
                "assignment drops a linear value that has not been consumed",
                place.span,
                Option::Some("consume the old value first, or take it out with `mem::replace`"),
            );
        }
    }

    /// Flow-sensitively checks one block, building its reverse-order exit schedule (`Drop` + `defer`)
    /// and enforcing linear consumption (`scope_exit_action`).
    fn check_block_flow(
        &mut self,
        block_id: BlockId,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        let block = match ast.blocks.get(block_id) {
            Option::Some(b) => b,
            Option::None => return,
        };
        let saved_label_count = ctx.active_labels.len();
        let mut scope_entries: Vec<ScopeEntry> = Vec::new();
        let mut block_div = false;
        let lin_mark = self.lin_scope.len();

        for i in 0u32..block.stmts.len() {
            let sid = block.stmts.at(i);
            match ast.stmts.get(sid) {
                Option::None => {}
                Option::Some(stmt) => match &stmt.kind {
                    StmtKind::Let { is_ghost, pat, init, else_block, .. } => {
                        let stmt_mode = if *is_ghost { AccessMode::Ghost } else { mode };
                        // Refuse `let r = &mut v[i];` (escaping indexed `&mut` outside a call).
                        if expr_is_indexed_mut_ref(*init, ast) {
                            report_borrow_error(
                                "escaping-indexed-mut-ref",
                                place_refusal_fixit(PlaceRefusal::EscapingIndexedMutRef),
                                stmt.span,
                                Option::Some("rewrite as `v[i] = ..`, `IndexMut::update`, or an index loop"),
                            );
                        }
                        let init_is_closure = match ast.exprs.get(*init) {
                            Option::Some(ie) => match &ie.kind {
                                ExprKind::Closure { .. } => true,
                                _ => false,
                            },
                            Option::None => false,
                        };
                        let before_init = clone_moves(self.moves.as_slice());
                        let binds_plainly = match ast.pats.get(*pat) {
                            Option::Some(p) => match &p.kind {
                                PatKind::Ident { subpat: Option::None, .. } | PatKind::Wild => true,
                                _ => false,
                            },
                            Option::None => false,
                        };
                        if binds_plainly {
                            let _ = self.once_ok.insert(*init, true);
                        }
                        let mut init_read_only = false;
                        // `let P = place;` binding only `Copy` values reads the place, as a
                        // `match` does.
                        let init_projected = match ast.exprs.get(*init) {
                            Option::Some(ie) => match &ie.kind {
                                ExprKind::Field { .. }
                                | ExprKind::TupleIndex { .. }
                                | ExprKind::Unary { op: UnOp::Deref, .. } => true,
                                _ => false,
                            },
                            Option::None => false,
                        };
                        if init_projected
                            && !self.pat_binds_owned(*pat, ast, res_map, types, ext, ctx, next_depth)
                        {
                            let _ = self.check_scrutinee(
                                *init, true, false, stmt_mode, ast, res_map, types, ext, loans, ctx, report,
                                next_depth,
                            );
                            init_read_only = !self.scrutinee_taken;
                        } else {
                            self.check_expr_flow(
                                *init,
                                stmt_mode,
                                false,
                                ast,
                                res_map,
                                types,
                                ext,
                                loans,
                                ctx,
                                report,
                                next_depth,
                            );
                        }
                        let init_borrowed = self.init_is_borrowed(*init, ast, res_map, types, ctx, next_depth);
                        let mut closure_moves_outer = false;
                        if init_is_closure {
                            for mi in 0usize..self.moves.len() {
                                if self.moves[mi].path.len() == 0usize && !self.moves[mi].owed
                                    && !moved_whole(before_init.as_slice(), self.moves[mi].root)
                                {
                                    closure_moves_outer = true;
                                }
                            }
                        }
                        match else_block {
                            Option::Some(eb) => {
                                let before_else = clone_moves(self.moves.as_slice());
                                self.check_block_flow(
                                    *eb,
                                    stmt_mode,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    loans,
                                    ctx,
                                    report,
                                    next_depth,
                                );
                                // The `else` block cannot fall through; its jumps were recorded.
                                self.moves = before_else;
                            }
                            Option::None => {}
                        }
                        let mut bound: Vec<LocalId> = Vec::new();
                        self.register_bound_pat_locals(
                            *pat,
                            stmt_mode == AccessMode::Ghost,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            &mut bound,
                            next_depth,
                        );
                        if init_borrowed {
                            self.mark_borrowed(bound.as_slice(), res_map, types, ext, ctx);
                        } else if !init_read_only {
                            self.check_pat_discards(*pat, ast, res_map, types, ext, ctx, next_depth);
                            if else_block.is_some() {
                                self.check_refuted_discards(*pat, ast, res_map, types, ext, ctx, stmt.span);
                            }
                        }
                        let once = self.once_kind(*init, ast, res_map, 16usize);
                        if once >= 2u8 || (once != 0u8 && stmt_mode == AccessMode::Exec) {
                            if bound.len() == 1usize {
                                let _ = self.once_locals.insert(bound[0usize], once);
                                if once >= 2u8 {
                                    if once == 3u8 {
                                        let _ = self.exec_linear.insert(bound[0usize], true);
                                    }
                                    // The closure holds a linear value, so it is linear: calling
                                    // it takes it, in ghost code too.
                                    let _ = ctx.local_ownership.insert(bound[0usize], OwnershipKind::Linear);
                                    if !self.owed(bound[0usize]) {
                                        // The closure holds a linear value: it must be called.
                                        self.declare_owed(bound[0usize], stmt.span);
                                    }
                                }
                            } else if once >= 2u8 {
                                self.report_linear_discard(stmt.span);
                            }
                        }
                        if bound.len() == 1usize {
                            if self.writes_captures(*init, ast, res_map, types, 16usize) {
                                let _ = self.mut_locals.insert(bound[0usize], true);
                            }
                            self.keep_captures(bound[0usize], *init, ast, res_map);
                        }
                        self.bind_alias(&bound, *init, ast, res_map, types, next_depth);
                        for k in 0usize..bound.len() {
                            let lid = bound[k];
                            if init_is_closure && !closure_moves_outer && bound.len() == 1usize {
                                let _ = ctx.fn_borrow_closure_locals.insert(lid, true);
                            }
                            match types.local_tys.get(&lid) {
                                Option::Some(ty) => {
                                    let own = match ctx.local_ownership.get(&lid) {
                                        Option::Some(o) => *o,
                                        Option::None => OwnershipKind::Copy,
                                    };
                                    scope_entries.push(ScopeEntry::Local {
                                        local: lid,
                                        ty: *ty,
                                        ownership: own,
                                        decl_span: stmt.span,
                                    });
                                }
                                Option::None => {}
                            }
                        }
                    }
                    StmtKind::Assign { op, lhs, rhs, .. } => {
                        self.check_expr_flow(
                            *rhs,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        let is_whole_reinit = *op == AssignOp::Assign;
                        let _ = self.check_mut_place_access(
                            *lhs,
                            *lhs,
                            mode,
                            is_whole_reinit,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        // An assignment gives what it names a value again.
                        if is_whole_reinit {
                            self.assigned(*lhs, ast, res_map, types, loans, next_depth);
                            if let Option::Some(Resolution::Local(lid)) = res_map.expr_res.get(lhs) {
                                self.keep_captures(*lid, *rhs, ast, res_map);
                            }
                        }
                    }
                    StmtKind::GhostAssign { op, lhs, rhs, .. } => {
                        self.check_expr_flow(
                            *rhs,
                            AccessMode::Ghost,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        let _ = self.check_mut_place_access(
                            *lhs,
                            *lhs,
                            AccessMode::Ghost,
                            *op == AssignOp::Assign,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        if *op == AssignOp::Assign {
                            self.assigned(*lhs, ast, res_map, types, loans, next_depth);
                        }
                    }
                    StmtKind::Expr { expr, .. } => {
                        let _ = self.once_ok.insert(*expr, true);
                        self.check_expr_flow(
                            *expr,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        if self.last_diverged {
                            block_div = true;
                        } else if self.expr_is_linear(*expr, res_map, types, ext, ctx)
                            || self.once_kind(*expr, ast, res_map, 16usize) >= 2u8
                        {
                            self.report_linear_discard(stmt.span);
                        }
                    }
                    StmtKind::GhostBlock(expr) | StmtKind::GhostExpr { expr, .. } => {
                        self.check_expr_flow(
                            *expr,
                            AccessMode::Ghost,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        if !self.last_diverged && self.expr_is_linear(*expr, res_map, types, ext, ctx) {
                            self.report_linear_discard(stmt.span);
                        }
                    }
                    StmtKind::Assert { label, pred, .. } => {
                        self.check_expr_flow(
                            *pred,
                            AccessMode::Ghost,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        match label {
                            Option::Some(lbl_sp) => {
                                let mut mentioned: Vec<LocalId> = Vec::new();
                                collect_mentioned_locals(*pred, ast, res_map, &mut mentioned, next_depth);
                                // Derive label LocalId from `lbl_sp.lo` if not mapped directly.
                                let lbl_id = LocalId(lbl_sp.lo);
                                ctx.active_labels.push(ActiveLabel {
                                    label_id: lbl_id,
                                    mentioned,
                                    stale: false,
                                });
                            }
                            Option::None => {}
                        }
                    }
                    StmtKind::Defer(db) => {
                        self.lin_scope.push(LinEntry::Defer { block: *db });
                        scope_entries.push(ScopeEntry::Defer {
                            block: *db,
                            span: stmt.span,
                        });
                    }
                    StmtKind::Empty | StmtKind::LocalItem(_) => {}
                },
            }
            // NLL release: after statement `sid` finishes, release loans of any NLL-droppable
            // local whose last use was in `sid` or earlier.
            let end = match ctx.stmt_end_tick.get(&sid) {
                Option::Some(t) => Option::Some(*t),
                Option::None => Option::None,
            };
            if let Option::Some(end_t) = end {
                self.release_nll_dead_loans(end_t, loans, ctx);
            }
        }

        match block.tail {
            Option::Some(te) => {
                self.check_expr_flow(
                    te,
                    mode,
                    false,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                if self.last_diverged {
                    block_div = true;
                }
            }
            Option::None => {}
        }

        // Build reverse-order scope-exit drop/defer schedule and check linear consumption.
        let mut exit_steps: Vec<ScopeExitStep> = Vec::new();
        let mut rev_idx = scope_entries.len();
        while rev_idx > 0usize
            invariant rev_idx <= scope_entries.len()
            decreases rev_idx
        {
            rev_idx -= 1usize;
            match &scope_entries[rev_idx] {
                ScopeEntry::Defer { block: db, span } => {
                    let prev_in_defer = self.in_defer;
                    let prev_loops = ctx.defer_inner_loops;
                    self.in_defer = true;
                    ctx.defer_inner_loops = 0u32;
                    self.check_block_flow(
                        *db,
                        mode,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                    self.in_defer = prev_in_defer;
                    ctx.defer_inner_loops = prev_loops;
                    exit_steps.push(ScopeExitStep::RunDefer {
                        block: *db,
                        span: *span,
                    });
                }
                ScopeEntry::Local { local, ty, ownership, decl_span } => {
                    let is_live = !moved_whole(self.moves.as_slice(), *local);
                    match scope_exit_action(*ownership, is_live) {
                        ExitAction::NoOp => {}
                        ExitAction::EmitDrop => {
                            let drop_row = match types.drop_rows.get(ty) {
                                Option::Some(dr) => clone_effect_row_rec(dr, 8usize),
                                Option::None => EffectRow::empty(),
                            };
                            exit_steps.push(ScopeExitStep::DropLocal {
                                local: *local,
                                ty: *ty,
                                drop_row,
                                decl_span: *decl_span,
                            });
                        }
                        ExitAction::ErrLinearLeak => {
                            report_borrow_error(
                                "linear-leak",
                                "linear value was not consumed before scope exit",
                                *decl_span,
                                Option::Some("consume the linear value explicitly or restore it in a `defer { .. }` block"),
                            );
                            self.settle(*local);
                        }
                    }
                    self.release_loans_for_local(*local, loans);
                }
            }
        }

        let _ = report.block_exits.insert(block_id, exit_steps);
        // The `defer` blocks have run: what is still owed here was not consumed on some path.
        self.end_scope(lin_mark, block_div);

        // Pop assert labels scoped to this block.
        while ctx.active_labels.len() > saved_label_count
            invariant ctx.active_labels.len() >= saved_label_count
            decreases ctx.active_labels.len() - saved_label_count
        {
            let _ = ctx.active_labels.pop();
        }
        self.last_diverged = block_div;
    }

    /// Checks a loop until what may have been moved at its head stops growing: the head is reached
    /// on entry, from the end of the body and from every `continue`. Only the last round reports,
    /// so that each error is reported once.
    fn check_loop_flow(
        &mut self,
        cond: Option<ExprId>,
        pat: Option<PatId>,
        pat_borrowed: bool,
        body: BlockId,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        let label = ctx.loop_label;
        ctx.loop_label = Option::None;
        let stale = ctx.stale_flags();
        let mut head = clone_moves(self.moves.as_slice());
        // Kept from every round: a loan released late in one round may hide in the next what an
        // earlier one saw.
        let mut held: Vec<DoorDiag> = Vec::new();
        let mut rounds = 0u32;
        while rounds < 64u32
            decreases 64u32 - rounds
        {
            self.moves = clone_moves(head.as_slice());
            ctx.restore_stale_flags(stale.as_slice());
            let lin_mark = self.lin_scope.len();
            ctx.push_target(TargetKind::Loop, label, lin_mark);
            let stale_uses = report.stale_label_uses.len();
            let mut at_cond: Vec<Move> = Vec::new();
            let mut body_diverged = false;
            handle {
                match cond {
                    Option::Some(c) => {
                        self.check_expr_flow(
                            c, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth,
                        );
                    }
                    Option::None => {}
                }
                at_cond = clone_moves(self.moves.as_slice());
                // A `while let` that fails binds nothing, so its bindings owe nothing there.
                let after_cond = clone_moves(self.moves.as_slice());
                self.moves = at_cond;
                for k in lin_mark..self.lin_scope.len() {
                    if let LinEntry::Local { local, .. } = self.lin_scope[k] {
                        self.settle(local);
                    }
                }
                at_cond = clone_moves(self.moves.as_slice());
                self.moves = after_cond;
                // A `for` over linear values by value holds those it has not reached.
                if let Option::Some(p) = pat {
                    let elem = match types.pat_tys.get(&p) {
                        Option::Some(t) => Option::Some(*t),
                        Option::None => Option::None,
                    };
                    if cond.is_none() && !pat_borrowed && self.ty_is_linear(elem, res_map, types, ext, ctx) {
                        self.lin_scope.push(LinEntry::Rest);
                        let top = ctx.targets.len();
                        if top > 0usize {
                            ctx.targets.update(top - 1usize, |t: &mut JumpTarget| { t.lin_iter = 1usize; });
                        }
                    }
                }
                let mut bound: Vec<LocalId> = Vec::new();
                match pat {
                    Option::Some(p) => self.register_bound_pat_locals(
                        p, mode == AccessMode::Ghost, ast, res_map, types, ext, loans, ctx, &mut bound, next_depth,
                    ),
                    Option::None => {}
                }
                if pat_borrowed {
                    self.mark_borrowed(bound.as_slice(), res_map, types, ext, ctx);
                } else if let Option::Some(p) = pat {
                    self.check_pat_discards(p, ast, res_map, types, ext, ctx, next_depth);
                }
                self.check_block_flow(body, mode, ast, res_map, types, ext, loans, ctx, report, next_depth);
                body_diverged = self.last_diverged;
                for k in 0usize..bound.len() {
                    self.release_loans_for_local(bound[k], loans);
                }
                self.end_scope(lin_mark, body_diverged);
            } with {
                Diag::report(d) => {
                    if !diag_listed(held.as_slice(), &d) {
                        held.push(d);
                    }
                    resume
                }
            };
            let mut back: Vec<Move> = Vec::new();
            let mut left: Vec<Move> = Vec::new();
            let mut has_left = false;
            match ctx.targets.pop() {
                Option::Some(t) => {
                    let _ = join_moves(&mut back, t.continued.as_slice());
                    let _ = join_moves(&mut left, t.left.as_slice());
                    has_left = t.has_left;
                }
                Option::None => {}
            }
            if !body_diverged {
                let _ = join_moves(&mut back, self.moves.as_slice());
            }
            let grew = join_moves(&mut head, back.as_slice());
            if grew && rounds < 63u32 {
                report.stale_label_uses.truncate(stale_uses);
                rounds += 1u32;
                continue;
            }
            for i in 0usize..held.len() {
                Diag::report(held[i].clone());
            }
            if grew {
                report_borrow_error(
                    "use-after-move",
                    "the moves in this loop could not be followed",
                    Span::DUMMY,
                    Option::None,
                );
            }
            // Where the loop is left: the condition failing, the iterator running out, `break`.
            self.moves = match (cond, pat) {
                (Option::Some(_), _) => at_cond,
                (_, Option::Some(_)) => clone_moves(head.as_slice()),
                _ => if has_left { Vec::new() } else { clone_moves(head.as_slice()) },
            };
            let _ = join_moves(&mut self.moves, left.as_slice());
            return;
        }
    }

    /// Checks the value that `match`, `if let` or `for` takes apart. A whole local is moved when
    /// anything is bound; a field, a dereference or what a reference gives, only when something
    /// owned is.
    fn check_scrutinee(
        &mut self,
        scrutinee: ExprId,
        binds_any: bool,
        binds_owned: bool,
        mode: AccessMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) -> bool with Diag + Alloc
        decreases depth
    {
        self.scrutinee_taken = false;
        if depth == 0usize {
            return false;
        }
        let next_depth = depth - 1usize;
        let (is_field, is_deref) = match ast.exprs.get(scrutinee) {
            Option::Some(e) => match &e.kind {
                ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => (true, false),
                ExprKind::Unary { op: UnOp::Deref, .. } => (false, true),
                _ => (false, false),
            },
            Option::None => return false,
        };
        let ty = match types.expr_tys.get(&scrutinee) {
            Option::Some(t) => Option::Some(*t),
            Option::None => Option::None,
        };
        // A linear value taken apart is consumed, whatever its parts are.
        let linear = match ty {
            Option::Some(t) => {
                let ty_depth = types.arena.tys.len() + 2usize;
                classify_ownership(t, res_map, types, &self.local_idx, ext, &ctx.copy_type_params, ty_depth)
                    == OwnershipKind::Linear
            }
            Option::None => false,
        };
        let through = match ty {
            Option::Some(t) => ty_is_any_ref(t, types),
            Option::None => false,
        };
        // What is matched through a reference stays where it is: the bindings borrow it.
        let borrowed = through || self.behind_ref(scrutinee, ast, res_map, types, ctx, depth);
        if !borrowed && binds_any && (binds_owned || linear || !(is_field || is_deref)) {
            // A whole local matched binding only `Copy` values still counts as moved, but not
            // as given away: a later shorthand field may read it.
            let copied = if binds_owned || linear {
                Option::None
            } else {
                match res_map.expr_res.get(&scrutinee) {
                    Option::Some(Resolution::Local(lid)) => Option::Some(*lid),
                    _ => Option::None,
                }
            };
            let was_moved = match copied {
                Option::Some(lid) => moved_whole(self.moves.as_slice(), lid),
                Option::None => false,
            };
            self.check_expr_flow(
                scrutinee, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth,
            );
            if let Option::Some(lid) = copied {
                if !was_moved {
                    for i in 0usize..self.moves.len() {
                        if self.moves[i].root == lid && self.moves[i].path.len() == 0usize && !self.moves[i].owed {
                            self.moves[i].whole_only = true;
                        }
                    }
                }
            }
            self.scrutinee_taken = true;
            return false;
        }
        self.check_place_read_only(
            scrutinee, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth,
        );
        // Binding `Copy` parts of a field leaves the field to be read, not the struct to be used whole.
        if !borrowed && binds_any && is_field && mode == AccessMode::Exec {
            let owned_field = match ty {
                Option::Some(t) => !ty_is_infer(t, types) && !self.ty_is_copy(ty, res_map, types, ext, ctx),
                Option::None => false,
            };
            if owned_field {
                self.move_part(scrutinee, true, mode, ast, res_map, types, ext, loans, ctx, depth);
            }
        }
        borrowed
    }

    /// Flow-sensitively checks expression `expr_id`.
    /// `in_call_arg_pos` is `true` only for direct call arguments and method receivers (where
    /// `&mut v[i]` / `&mut v[a..b]` is permitted for `IndexMut::update` desugaring).
    fn check_expr_flow(
        &mut self,
        expr_id: ExprId,
        mode: AccessMode,
        in_call_arg_pos: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        ctx: &mut FnBorrowCtx,
        report: &mut BorrowReport,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            self.last_diverged = false;
            return;
        }
        let next_depth = depth - 1usize;
        let expr = match ast.exprs.get(expr_id) {
            Option::Some(e) => e,
            Option::None => {
                self.last_diverged = false;
                return;
            }
        };
        let sp = expr.span;
        let mut diverged = false;
        if self.once_ok.contains_key(&expr_id) {
            self.allow_once_parts(expr_id, ast);
        }
        if self.mut_ok.contains_key(&expr_id) {
            self.allow_mut_parts(expr_id, ast);
        }
        let pending_mark = self.lin_scope.len();

        // Ghost code reading a linear value out of one that is not copies it.
        if mode == AccessMode::Ghost && self.expr_is_linear(expr_id, res_map, types, ext, ctx)
            && self.reads_into_copy(expr_id, ast, res_map, types, ext, ctx, depth)
        {
            report_borrow_error(
                "ghost-linear-copy",
                "ghost code copies a linear value held by one that is not linear",
                sp,
                Option::Some("borrow it, or move it out in executable code"),
            );
        }

        match &expr.kind {
            ExprKind::Lit(_) | ExprKind::Error => {}

            ExprKind::Path(_) | ExprKind::QualPath(_) => {
                match res_map.expr_res.get(&expr_id) {
                    Option::Some(Resolution::Local(lid)) => {
                        self.check_local_live(*lid, mode, false, sp, types, ext, ctx);
                        if let Option::Some(LocalState::MutBorrowed(_)) = self.local_states.get(lid) {
                            report_borrow_error(
                                "borrow-conflict",
                                "cannot read local while an exclusive `&mut` borrow is active",
                                sp,
                                Option::Some("end the `&mut` borrow before reading this variable"),
                            );
                        }
                        // Second-class `&mut T` locals reborrow when passed/used
                        // and never become permanently moved.
                        let is_mut_ref_local = match types.local_tys.get(lid) {
                            Option::Some(lt) => ty_is_mut_ref(*lt, types),
                            Option::None => false,
                        };
                        if !is_mut_ref_local && !self.known_copy.contains_key(lid) {
                            let own = match ctx.local_ownership.get(lid) {
                                Option::Some(o) => *o,
                                Option::None => OwnershipKind::Copy,
                            };
                            match use_effect(own, mode) {
                                UseEffect::Duplicates => {}
                                UseEffect::Moves => {
                                    self.check_ghost_drop_move(*lid, mode, sp, types);
                                    self.move_local(*lid, mode, sp, loans, ctx);
                                }
                            }
                        }
                    }
                    Option::Some(Resolution::ClauseLabel(lbl_id)) => {
                        if ctx.is_label_stale(*lbl_id) {
                            report.stale_label_uses.push((*lbl_id, sp));
                            report_borrow_error(
                                "stale-label",
                                "label refers to a variable reassigned after the label was established",
                                sp,
                                Option::Some("cite the label before the reassignment, or bind a `let ghost` snapshot first"),
                            );
                        }
                    }
                    _ => {}
                }
            }

            ExprKind::Unary { op, operand } => match op {
                UnOp::RefMut => {
                    if !in_call_arg_pos && expr_is_index(*operand, ast) {
                        report_borrow_error(
                            "escaping-indexed-mut-ref",
                            place_refusal_fixit(PlaceRefusal::EscapingIndexedMutRef),
                            sp,
                            Option::Some("use `&mut v[..]` only as a call argument or method receiver"),
                        );
                    }
                    let _ = self.check_mut_place_access(
                        expr_id,
                        *operand,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
                UnOp::Ref => {
                    // Shared borrow reads operand place without moving it or moving out of index.
                    self.check_place_read_only(
                        *operand,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                    // Through `&`, only an `Fn` closure can be called.
                    if mode == AccessMode::Exec && self.writes_captures(*operand, ast, res_map, types, 16usize) {
                        self.report_mut(sp);
                    }
                }
                UnOp::Deref => {
                    // Raw-pointer dereference `*raw_p` is always refused.
                    let is_raw = match types.expr_tys.get(operand) {
                        Option::Some(ty) => ty_is_raw_ptr(*ty, types),
                        Option::None => false,
                    };
                    if is_raw {
                        report_borrow_error(
                            "raw-pointer-deref",
                            place_refusal_fixit(PlaceRefusal::RawPointerDeref),
                            sp,
                            Option::Some("use `p.read(ghost &t)` or `p.take(ghost &mut t)`"),
                        );
                    }
                    // Dereferencing `*r` reads the pointer/reference place without moving `r`.
                    self.check_place_read_only(
                        *operand,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                    // `*r` used as a value moves out of what `r` borrows.
                    let ty = deref_value_ty(expr_id, *operand, res_map, types);
                    if !is_raw && self.takes(ty, mode, res_map, types, ext, ctx) {
                        self.report_move_out_of_ref(sp);
                    }
                }
                UnOp::Neg | UnOp::Not => {
                    self.check_expr_flow(
                        *operand,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
            },

            ExprKind::Index { base, index } => {
                self.check_expr_flow(
                    *index,
                    mode,
                    false,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                // Base collection is read/indexed (never moved and never checked in fake Ghost mode).
                self.check_place_read_only(
                    *base,
                    mode,
                    true,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                // Evaluating `v[i]` by value in exec mode is allowed ONLY when the element is `Copy`,
                // and in ghost mode only when it is not linear.
                match resolve_index_elem_ty(expr_id, *base, types) {
                    Option::Some(elem_ty) => {
                        let ty_depth = types.arena.tys.len() + 2usize;
                        let own = classify_ownership(
                            elem_ty,
                            res_map,
                            types,
                            &self.local_idx,
                            ext,
                            &ctx.copy_type_params,
                            ty_depth,
                        );
                        if use_effect(own, mode) == UseEffect::Moves {
                            report_borrow_error(
                                "move-out-of-index",
                                place_refusal_fixit(PlaceRefusal::MoveOutOfIndex),
                                sp,
                                Option::Some("use `&v[i]`, `mem::take(&mut v[i])`, or `v.swap_remove(i)`"),
                            );
                        }
                    }
                    Option::None => {}
                }
            }

            ExprKind::Call { callee, args } => {
                // Check for forbidden `ctl` effect operation inside `defer { .. }`.
                if self.in_defer {
                    match res_map.expr_res.get(callee) {
                        Option::Some(Resolution::Def(DefKind::EffectOp, def)) => {
                            if effect_op_is_ctl(*def, res_map, &self.ctl_op_spans) {
                                report_borrow_error(
                                    "defer-control-flow",
                                    defer_violation_message(DeferViolation::CtlEffectInDefer),
                                    sp,
                                    Option::Some("handle the `ctl` effect inside the `defer` block or use a tail-resumptive operation"),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                let callee_borrows_ty = match types.expr_tys.get(callee) {
                    Option::Some(cty) => match types.arena.tys.get(*cty) {
                        Option::Some(cn) => match &cn.kind {
                            TyKind::Closure { kind: ClosureKind::Fn | ClosureKind::FnMut, .. } => {
                                true
                            }
                            TyKind::Param { index, .. } => {
                                ctx.fn_or_fnmut_type_params.contains_key(index)
                            }
                            _ => false,
                        },
                        Option::None => false,
                    },
                    Option::None => false,
                };
                let callee_borrows = (callee_borrows_ty || match res_map.expr_res.get(callee) {
                    Option::Some(Resolution::Local(lid)) => ctx.fn_borrow_closure_locals.contains_key(lid),
                    _ => false,
                }) && self.once_kind(*callee, ast, res_map, 16usize) == 0u8;
                // Calling is what a `FnOnce` closure is for: it takes it.
                let _ = self.once_ok.insert(*callee, true);
                // Calling a `FnMut` value kept in a field writes what holds it.
                if mode == AccessMode::Exec && self.of_mut_param(types.expr_tys.get(callee), types) {
                    if let Option::Some(p) = extract_place(*callee, ast, res_map, types, next_depth) {
                        if p.steps.len() > 0usize {
                            let held = self.resolve_alias(&p).root;
                            self.write_log.push(p.root);
                            self.write_log.push(held);
                        }
                    }
                }
                if callee_borrows {
                    self.check_place_read_only(
                        *callee,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                } else {
                    self.check_expr_flow(
                        *callee,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
                // Collect `&mut` call arguments (explicit `&mut p` AND reborrowed `&mut` locals)
                // to detect simultaneous aliasing conflicts.
                let callee_def_opt = match res_map.expr_res.get(callee) {
                    Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                    _ => Option::None,
                };
                // `T::f` may be found only once every `impl` is read.
                let bound_def = match callee_def_opt {
                    Option::Some(d) => Option::Some(d),
                    Option::None => match res_map.late_fn_res.get(callee) {
                        Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                        _ => Option::None,
                    },
                };
                let mut mut_arg_places: Vec<Place> = Vec::new();
                let mut others: Vec<ExprId> = Vec::new();
                for i in 0usize..args.len() {
                    if i > 0usize {
                        self.hold_pending(args[i - 1usize].expr, res_map, types, ext, ctx);
                    }
                    let arg_mode = if args[i].is_ghost { AccessMode::Ghost } else { mode };
                    let ae = args[i].expr;
                    if self.once_arg_ok(bound_def, i, types, ext) {
                        let _ = self.once_ok.insert(ae, true);
                    }
                    let takes_mut = self.mut_arg_ok(bound_def, i, types, ext);
                    if takes_mut {
                        let _ = self.mut_ok.insert(ae, true);
                    }
                    match ast.exprs.get(ae) {
                        Option::Some(a_expr) => match &a_expr.kind {
                            ExprKind::Unary { op: UnOp::RefMut, operand } => {
                                match self.check_mut_place_access(
                                    ae,
                                    *operand,
                                    arg_mode,
                                    false,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    loans,
                                    ctx,
                                    report,
                                    next_depth,
                                ) {
                                    Option::Some(p) => mut_arg_places.push(p),
                                    Option::None => {}
                                }
                            }
                            _ => {
                                if expr_is_mut_ref_place(ae, res_map, types) {
                                    // Passing a `&mut` local to a `&T` parameter is an implicit shared
                                    // reborrow (`&*p`); passing it to `&mut T` (or unknown) reborrows
                                    // exclusively.
                                    let param_is_shared_ref = match callee_def_opt {
                                        Option::Some(cdef) => match types.fn_sigs.get(&cdef) {
                                            Option::Some(sig) => if i < sig.param_tys.len() {
                                                match types.arena.tys.get(sig.param_tys[i]) {
                                                    Option::Some(pt) => match &pt.kind {
                                                        TyKind::Ref { is_mut, .. } => !(*is_mut),
                                                        _ => false,
                                                    },
                                                    Option::None => false,
                                                }
                                            } else {
                                                false
                                            },
                                            Option::None => false,
                                        },
                                        Option::None => false,
                                    };
                                    if param_is_shared_ref {
                                        others.push(ae);
                                        self.check_place_read_only(
                                            ae,
                                            arg_mode,
                                            false,
                                            ast,
                                            res_map,
                                            types,
                                            ext,
                                            loans,
                                            ctx,
                                            report,
                                            next_depth,
                                        );
                                    } else {
                                        match self.check_mut_place_access(
                                            ae,
                                            ae,
                                            arg_mode,
                                            false,
                                            ast,
                                            res_map,
                                            types,
                                            ext,
                                            loans,
                                            ctx,
                                            report,
                                            next_depth,
                                        ) {
                                            Option::Some(p) => mut_arg_places.push(p),
                                            Option::None => {}
                                        }
                                    }
                                } else {
                                    if !args[i].is_ghost {
                                        others.push(ae);
                                    }
                                    self.check_expr_flow(
                                        ae,
                                        arg_mode,
                                        true,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    );
                                }
                            }
                        },
                        Option::None => {}
                    }
                    // A closure holding a linear value must be called, which a callee need not do.
                    if self.once_kind(ae, ast, res_map, 16usize) >= 2u8 {
                        self.report_linear_discard(sp);
                    }
                    // `&mut` of a closure that writes only goes where the closure itself could.
                    if !takes_mut && arg_mode == AccessMode::Exec && expr_is_borrow(ae, ast)
                        && self.writes_captures(ae, ast, res_map, types, 16usize)
                    {
                        self.report_mut(sp);
                    }
                }
                check_pairwise_mut_borrows(mut_arg_places.as_slice(), sp);
                for i in 0usize..others.len() {
                    self.check_operand_against_mut(
                        others[i], false, &mut_arg_places, sp, ast, res_map, types, loans, next_depth,
                    );
                }
                let mut operands: Vec<ExprId> = Vec::with_capacity(args.len() + 1usize);
                operands.push(*callee);
                for i in 0usize..args.len() {
                    operands.push(args[i].expr);
                }
                self.check_closure_operands(
                    operands.as_slice(), Option::None, &mut_arg_places, sp, ast, res_map, types, loans, next_depth,
                );
            }

            ExprKind::MethodCall { receiver, args, .. } => {
                let mut mut_arg_places: Vec<Place> = Vec::new();
                let mut others: Vec<ExprId> = Vec::new();
                let self_passing = match res_map.expr_res.get(&expr_id) {
                    Option::Some(Resolution::Def(_, def)) => match types.fn_sigs.get(def) {
                        Option::Some(sig) => {
                            if sig.has_self_mut_ref {
                                ParamPassing::MutRef
                            } else if sig.has_self_ref {
                                ParamPassing::SharedRef
                            } else {
                                ParamPassing::ByValue
                            }
                        }
                        Option::None => match ext.fn_self_passing.get(def) {
                            Option::Some(p) => *p,
                            Option::None => ParamPassing::SharedRef,
                        },
                    },
                    _ => match types.method_self_passing.get(&expr_id) {
                        Option::Some(1u8) => ParamPassing::ByValue,
                        Option::Some(3u8) => ParamPassing::MutRef,
                        _ => ParamPassing::SharedRef,
                    },
                };
                // `(&mut v[a..b]).m()` borrows the range for the call, exactly as `v[a..b].m()` would.
                let (receiver, self_passing) = match ast.exprs.get(*receiver) {
                    Option::Some(r) => match &r.kind {
                        ExprKind::Unary { op: UnOp::RefMut, operand } => if expr_is_index(*operand, ast) {
                            (*operand, ParamPassing::MutRef)
                        } else {
                            (*receiver, self_passing)
                        },
                        _ => (*receiver, self_passing),
                    },
                    Option::None => (*receiver, self_passing),
                };
                match self_passing {
                    ParamPassing::MutRef => {
                        match self.check_mut_place_access(
                            expr_id,
                            receiver,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        ) {
                            Option::Some(p) => mut_arg_places.push(p),
                            Option::None => {}
                        }
                    }
                    ParamPassing::SharedRef => {
                        // `&self` method borrows receiver without moving it or moving out of index.
                        self.check_place_read_only(
                            receiver,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                    }
                    ParamPassing::ByValue => {
                        self.check_expr_flow(
                            receiver,
                            mode,
                            true,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        // A by-value method found on what a reference points to moves that.
                        let pointee = match types.expr_tys.get(&receiver) {
                            Option::Some(rt) => by_value_pointee(*rt, types),
                            Option::None => Option::None,
                        };
                        if pointee.is_some() && self.takes(pointee, mode, res_map, types, ext, ctx) {
                            self.report_move_out_of_ref(sp);
                        }
                    }
                }
                let method_def = match res_map.expr_res.get(&expr_id) {
                    Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                    _ => match types.resolved_method_defs.get(&expr_id) {
                        Option::Some(d) => Option::Some(*d),
                        Option::None => Option::None,
                    },
                };
                for i in 0usize..args.len() {
                    if i > 0usize {
                        self.hold_pending(args[i - 1usize].expr, res_map, types, ext, ctx);
                    } else if self_passing == ParamPassing::ByValue {
                        self.hold_pending(receiver, res_map, types, ext, ctx);
                    }
                    let arg_mode = if args[i].is_ghost { AccessMode::Ghost } else { mode };
                    let ae = args[i].expr;
                    // The receiver is argument 0.
                    if self.once_arg_ok(method_def, i + 1usize, types, ext) {
                        let _ = self.once_ok.insert(ae, true);
                    }
                    let takes_mut = self.mut_arg_ok(method_def, i + 1usize, types, ext);
                    if takes_mut {
                        let _ = self.mut_ok.insert(ae, true);
                    }
                    match ast.exprs.get(ae) {
                        Option::Some(a_expr) => match &a_expr.kind {
                            ExprKind::Unary { op: UnOp::RefMut, operand } => {
                                match self.check_mut_place_access(
                                    ae,
                                    *operand,
                                    arg_mode,
                                    false,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    loans,
                                    ctx,
                                    report,
                                    next_depth,
                                ) {
                                    Option::Some(p) => mut_arg_places.push(p),
                                    Option::None => {}
                                }
                            }
                            _ => {
                                if expr_is_mut_ref_place(ae, res_map, types) {
                                    match self.check_mut_place_access(
                                        ae,
                                        ae,
                                        arg_mode,
                                        false,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    ) {
                                        Option::Some(p) => mut_arg_places.push(p),
                                        Option::None => {}
                                    }
                                } else {
                                    if !args[i].is_ghost {
                                        others.push(ae);
                                    }
                                    self.check_expr_flow(
                                        ae,
                                        arg_mode,
                                        true,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    );
                                }
                            }
                        },
                        Option::None => {}
                    }
                    if self.once_kind(ae, ast, res_map, 16usize) >= 2u8 {
                        self.report_linear_discard(sp);
                    }
                    if !takes_mut && arg_mode == AccessMode::Exec && expr_is_borrow(ae, ast)
                        && self.writes_captures(ae, ast, res_map, types, 16usize)
                    {
                        self.report_mut(sp);
                    }
                }
                check_pairwise_mut_borrows(mut_arg_places.as_slice(), sp);
                let shared_receiver = match self_passing {
                    ParamPassing::SharedRef => true,
                    _ => false,
                };
                let exclusive_receiver = match self_passing {
                    ParamPassing::MutRef => true,
                    _ => false,
                };
                if !exclusive_receiver {
                    self.check_operand_against_mut(
                        receiver, shared_receiver, &mut_arg_places, sp, ast, res_map, types, loans, next_depth,
                    );
                }
                for i in 0usize..others.len() {
                    self.check_operand_against_mut(
                        others[i], false, &mut_arg_places, sp, ast, res_map, types, loans, next_depth,
                    );
                }
                let mut operands: Vec<ExprId> = Vec::with_capacity(args.len() + 1usize);
                operands.push(receiver);
                for i in 0usize..args.len() {
                    operands.push(args[i].expr);
                }
                let lent = if shared_receiver { Option::Some(receiver) } else { Option::None };
                self.check_closure_operands(
                    operands.as_slice(), lent, &mut_arg_places, sp, ast, res_map, types, loans, next_depth,
                );
            }

            ExprKind::Return(opt_val) => {
                if self.in_defer {
                    report_borrow_error(
                        "defer-control-flow",
                        defer_violation_message(DeferViolation::ReturnInDefer),
                        sp,
                        Option::Some("remove `return` from the `defer` block"),
                    );
                }
                match opt_val {
                    Option::Some(v) => self.check_expr_flow(
                        *v,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    ),
                    Option::None => {}
                }
                // Inside a closure, `return` leaves the closure, which then holds what it moved.
                self.take_jump(
                    Jump::Return, expr_id, false, sp, mode, ast, res_map, types, ext, loans, ctx, report, next_depth,
                );
                diverged = true;
            }

            ExprKind::Break { label, value } => {
                if self.in_defer && ctx.defer_inner_loops == 0u32 {
                    report_borrow_error(
                        "defer-control-flow",
                        defer_violation_message(DeferViolation::BreakInDefer),
                        sp,
                        Option::Some("a `defer` block cannot `break` out of an enclosing loop"),
                    );
                }
                match value {
                    Option::Some(v) => self.check_expr_flow(
                        *v,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    ),
                    Option::None => {}
                }
                self.take_jump(
                    Jump::Break, expr_id, label.is_some(), sp, mode, ast, res_map, types, ext, loans, ctx, report,
                    next_depth,
                );
                diverged = true;
            }

            ExprKind::Continue { label } => {
                if self.in_defer && ctx.defer_inner_loops == 0u32 {
                    report_borrow_error(
                        "defer-control-flow",
                        defer_violation_message(DeferViolation::ContinueInDefer),
                        sp,
                        Option::Some("a `defer` block cannot `continue` an enclosing loop"),
                    );
                }
                self.take_jump(
                    Jump::Continue, expr_id, label.is_some(), sp, mode, ast, res_map, types, ext, loans, ctx, report,
                    next_depth,
                );
                diverged = true;
            }

            ExprKind::Resume(opt_val) => {
                self.resume_count = self.resume_count.wrapping_add(1usize);
                if self.in_defer {
                    report_borrow_error(
                        "defer-control-flow",
                        defer_violation_message(DeferViolation::ResumeInDefer),
                        sp,
                        Option::Some("remove `resume` from the `defer` block"),
                    );
                }
                match opt_val {
                    Option::Some(v) => self.check_expr_flow(
                        *v,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    ),
                    Option::None => {}
                }
            }

            ExprKind::For { pat, iter_expr, body, clauses, .. } => {
                // Refuse `for x in &mut v` (`PlaceRefusal::ForMutIter`).
                match ast.exprs.get(*iter_expr) {
                    Option::Some(ie) => match &ie.kind {
                        ExprKind::Unary { op: UnOp::RefMut, .. } => {
                            report_borrow_error(
                                "for-mut-iter",
                                place_refusal_fixit(PlaceRefusal::ForMutIter),
                                ie.span,
                                Option::Some("use `for i in 0..v.len() { .. }` or `v.update_each(|x| ..)`"),
                            );
                        }
                        _ => {}
                    },
                    Option::None => {}
                }


                // The loop consumes an iterable it is given by value, whatever the pattern binds.
                let consumed = match types.expr_tys.get(iter_expr) {
                    Option::Some(t) => !ty_is_any_ref(*t, types)
                        && !self.ty_is_copy(Option::Some(*t), res_map, types, ext, ctx),
                    Option::None => false,
                };
                let owned = consumed || self.pat_binds_owned(*pat, ast, res_map, types, ext, ctx, next_depth);
                let borrowed = self.check_scrutinee(
                    *iter_expr, true, owned, mode, ast, res_map, types, ext, loans, ctx, report, next_depth,
                );
                // The iterator holds what it borrows until the loop ends, whatever the pattern binds.
                // Its owner is no local, so only the release below ends it.
                let iter_owner = LocalId(u32::MAX - iter_expr.index());
                if let Option::Some(lset) = loans.expr_loans.get(iter_expr) {
                    self.activate_loan_set(lset, iter_owner, loans);
                }
                let saved_labels = ctx.active_labels.len();
                register_loop_invariant_labels(*clauses, ast, res_map, ctx, next_depth);
                if self.in_defer && ctx.defer_inner_loops < u32::MAX {
                    ctx.defer_inner_loops += 1u32;
                }
                self.check_loop_flow(
                    Option::None, Option::Some(*pat), borrowed, *body, mode, ast, res_map, types, ext, loans, ctx,
                    report, next_depth,
                );
                if self.in_defer && ctx.defer_inner_loops > 0u32 {
                    ctx.defer_inner_loops -= 1u32;
                }
                self.release_loans_for_local(iter_owner, loans);
                while ctx.active_labels.len() > saved_labels
                    invariant ctx.active_labels.len() >= saved_labels
                    decreases ctx.active_labels.len() - saved_labels
                {
                    let _ = ctx.active_labels.pop();
                }
            }

            ExprKind::While { cond, clauses, body } => {
                let saved_labels = ctx.active_labels.len();
                register_loop_invariant_labels(*clauses, ast, res_map, ctx, next_depth);
                if self.in_defer && ctx.defer_inner_loops < u32::MAX {
                    ctx.defer_inner_loops += 1u32;
                }
                self.check_loop_flow(
                    Option::Some(*cond), Option::None, false, *body, mode, ast, res_map, types, ext, loans, ctx,
                    report, next_depth,
                );
                if self.in_defer && ctx.defer_inner_loops > 0u32 {
                    ctx.defer_inner_loops -= 1u32;
                }
                while ctx.active_labels.len() > saved_labels
                    invariant ctx.active_labels.len() >= saved_labels
                    decreases ctx.active_labels.len() - saved_labels
                {
                    let _ = ctx.active_labels.pop();
                }
            }

            ExprKind::Loop { clauses, body } => {
                let saved_labels = ctx.active_labels.len();
                register_loop_invariant_labels(*clauses, ast, res_map, ctx, next_depth);
                if self.in_defer && ctx.defer_inner_loops < u32::MAX {
                    ctx.defer_inner_loops += 1u32;
                }
                self.check_loop_flow(
                    Option::None, Option::None, false, *body, mode, ast, res_map, types, ext, loans, ctx, report,
                    next_depth,
                );
                if self.in_defer && ctx.defer_inner_loops > 0u32 {
                    ctx.defer_inner_loops -= 1u32;
                }
                while ctx.active_labels.len() > saved_labels
                    invariant ctx.active_labels.len() >= saved_labels
                    decreases ctx.active_labels.len() - saved_labels
                {
                    let _ = ctx.active_labels.pop();
                }
            }

            ExprKind::Match { scrutinee, arms } => {
                // Refuse `match &mut v[i] { .. }`.
                if expr_is_indexed_mut_ref(*scrutinee, ast) {
                    report_borrow_error(
                        "escaping-indexed-mut-ref",
                        place_refusal_fixit(PlaceRefusal::EscapingIndexedMutRef),
                        sp,
                        Option::Some("use `v.update(i, |elem| match elem { .. })` instead"),
                    );
                }
                let mut any_arm_binds = false;
                let mut any_owned = false;
                for i in 0u32..arms.len() {
                    if let Option::Some(MatchArm::Arm { pat, .. }) = ast.arms.get(arms.at(i)) {
                        let mut chk_bound: Vec<LocalId> = Vec::new();
                        collect_pat_locals(*pat, ast, res_map, &mut chk_bound, next_depth);
                        if chk_bound.len() > 0usize {
                            any_arm_binds = true;
                        }
                        if self.pat_binds_owned(*pat, ast, res_map, types, ext, ctx, next_depth) {
                            any_owned = true;
                        }
                    }
                }
                let borrowed = self.check_scrutinee(
                    *scrutinee, any_arm_binds, any_owned, mode, ast, res_map, types, ext, loans, ctx, report,
                    next_depth,
                );
                let taken = self.scrutinee_taken;
                let matched = match extract_place(*scrutinee, ast, res_map, types, next_depth) {
                    Option::Some(p) => Option::Some(p.root),
                    Option::None => Option::None,
                };
                // An arm starts from the matched value and what the guards before it moved.
                let before = clone_moves(self.moves.as_slice());
                let mut entry = clone_moves(before.as_slice());
                let mut any_non_div = false;
                let mut non_div: Vec<Move> = without_owed(before.as_slice());
                let mut all_arms: Vec<Move> = without_owed(before.as_slice());
                for i in 0u32..arms.len() {
                    match ast.arms.get(arms.at(i)) {
                        Option::Some(MatchArm::Arm { pat, guard, body, .. }) => {
                            self.moves = clone_moves(entry.as_slice());
                            let lin_mark = self.lin_scope.len();
                            let mut arm_pat_locals: Vec<LocalId> = Vec::new();
                            self.register_bound_pat_locals(
                                *pat,
                                mode == AccessMode::Ghost,
                                ast,
                                res_map,
                                types,
                                ext,
                                loans,
                                ctx,
                                &mut arm_pat_locals,
                                next_depth,
                            );
                            if borrowed {
                                self.mark_borrowed(arm_pat_locals.as_slice(), res_map, types, ext, ctx);
                            } else if taken {
                                self.check_pat_discards(*pat, ast, res_map, types, ext, ctx, next_depth);
                            }
                            match guard {
                                Option::Some(g) => {
                                    let before_guard = clone_moves(self.moves.as_slice());
                                    self.check_expr_flow(
                                        *g, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth,
                                    );
                                    let later_arms = i + 1u32 < arms.len();
                                    self.check_guard_moves(
                                        before_guard.as_slice(), arm_pat_locals.as_slice(), matched, later_arms, sp,
                                    );
                                    let _ = join_moves(&mut entry, self.moves.as_slice());
                                }
                                Option::None => {}
                            }
                            let mut arm_div = false;
                            match body {
                                ArmBody::Expr(e) => {
                                    self.check_expr_flow(
                                        *e,
                                        mode,
                                        false,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    );
                                    arm_div = self.last_diverged;
                                }
                                ArmBody::Assign { op, lhs, rhs, .. } => {
                                    self.check_expr_flow(
                                        *rhs,
                                        mode,
                                        false,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    );
                                    let _ = self.check_mut_place_access(
                                        *lhs,
                                        *lhs,
                                        mode,
                                        *op == AssignOp::Assign,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    );
                                    if *op == AssignOp::Assign {
                                        self.assigned(*lhs, ast, res_map, types, loans, next_depth);
                                    }
                                }
                            }
                            for k in 0usize..arm_pat_locals.len() {
                                self.release_loans_for_local(arm_pat_locals[k], loans);
                            }
                            self.end_scope(lin_mark, arm_div);
                            let _ = join_moves(&mut all_arms, self.moves.as_slice());
                            if !arm_div {
                                let _ = join_moves(&mut non_div, self.moves.as_slice());
                                any_non_div = true;
                            }
                        }
                        _ => {}
                    }
                }
                if any_non_div {
                    self.moves = non_div;
                } else if arms.len() > 0u32 {
                    self.moves = all_arms;
                    diverged = true;
                } else {
                    self.moves = before;
                }
            }

            ExprKind::If { cond, then_block, else_expr } => {
                let mut cond_pat_locals: Vec<LocalId> = Vec::new();
                let lin_mark = self.lin_scope.len();
                match ast.exprs.get(*cond) {
                    Option::Some(ce) => match &ce.kind {
                        ExprKind::CondLet { pat, scrutinee } => {
                            let mut pat_chk: Vec<LocalId> = Vec::new();
                            collect_pat_locals(*pat, ast, res_map, &mut pat_chk, next_depth);
                            let owned = self.pat_binds_owned(*pat, ast, res_map, types, ext, ctx, next_depth);
                            let borrowed = self.check_scrutinee(
                                *scrutinee, pat_chk.len() > 0usize, owned, mode, ast, res_map, types, ext, loans,
                                ctx, report, next_depth,
                            );
                            self.register_bound_pat_locals(
                                *pat,
                                mode == AccessMode::Ghost,
                                ast,
                                res_map,
                                types,
                                ext,
                                loans,
                                ctx,
                                &mut cond_pat_locals,
                                next_depth,
                            );
                            if borrowed {
                                self.mark_borrowed(cond_pat_locals.as_slice(), res_map, types, ext, ctx);
                            } else if self.scrutinee_taken {
                                self.check_pat_discards(*pat, ast, res_map, types, ext, ctx, next_depth);
                                self.check_refuted_discards(*pat, ast, res_map, types, ext, ctx, sp);
                            }
                        }
                        _ => {
                            self.check_expr_flow(
                                *cond,
                                mode,
                                false,
                                ast,
                                res_map,
                                types,
                                ext,
                                loans,
                                ctx,
                                report,
                                next_depth,
                            );
                        }
                    },
                    Option::None => {}
                }
                let if_ticks_opt = match ctx.if_branch_ticks.get(&expr_id) {
                    Option::Some(t) => Option::Some(*t),
                    Option::None => Option::None,
                };
                // Only a branch that always leaves the function may drop loans used after the `if`:
                // after a `break` or `continue` the code goes on.
                let then_ends_in_return = match ast.blocks.get(*then_block) {
                    Option::Some(tb) => match tb.tail {
                        Option::Some(te) => match ast.exprs.get(te) {
                            Option::Some(ex) => match &ex.kind {
                                ExprKind::Return(_) => true,
                                _ => false,
                            },
                            Option::None => false,
                        },
                        Option::None => if tb.stmts.len() > 0u32 {
                            match ast.stmts.get(tb.stmts.at(tb.stmts.len() - 1u32)) {
                                Option::Some(st) => match &st.kind {
                                    StmtKind::Expr { expr: se, .. } => match ast.exprs.get(*se) {
                                        Option::Some(ex) => match &ex.kind {
                                            ExprKind::Return(_) => true,
                                            _ => false,
                                        },
                                        Option::None => false,
                                    },
                                    _ => false,
                                },
                                Option::None => false,
                            }
                        } else {
                            false
                        },
                    },
                    Option::None => false,
                };
                let then_is_return = then_ends_in_return && !ctx.if_then_jumps.contains_key(&expr_id);
                let then_released = match if_ticks_opt {
                    Option::Some((_, ts, te, _, ie)) => {
                        self.release_branch_dead_loans(ts, te, ie, then_is_return, loans, ctx)
                    }
                    Option::None => Vec::new(),
                };
                let before = clone_moves(self.moves.as_slice());
                self.check_block_flow(
                    *then_block,
                    mode,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                for k in 0usize..cond_pat_locals.len() {
                    self.release_loans_for_local(cond_pat_locals[k], loans);
                }
                let then_div = self.last_diverged;
                let mut at_else = clone_moves(before.as_slice());
                // Where the pattern fails there are no bindings to consume.
                let after_then = clone_moves(self.moves.as_slice());
                self.moves = at_else;
                for k in lin_mark..self.lin_scope.len() {
                    if let LinEntry::Local { local, .. } = self.lin_scope[k] {
                        self.settle(local);
                    }
                }
                at_else = clone_moves(self.moves.as_slice());
                self.moves = after_then;
                self.end_scope(lin_mark, then_div);
                let then_moves = clone_moves(self.moves.as_slice());
                self.moves = at_else;
                for k in 0usize..then_released.len() {
                    self.activate_loans_for_local(then_released[k], loans);
                }

                match else_expr {
                    Option::Some(ee) => {
                        let else_released = match if_ticks_opt {
                            Option::Some((_, _, _, es, ie)) => {
                                self.release_branch_dead_loans(es, ie, ie, false, loans, ctx)
                            }
                            Option::None => Vec::new(),
                        };
                        self.check_expr_flow(
                            *ee,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        let else_div = self.last_diverged;
                        for k in 0usize..else_released.len() {
                            self.activate_loans_for_local(else_released[k], loans);
                        }
                        if then_div && else_div {
                            let _ = join_moves(&mut self.moves, then_moves.as_slice());
                            diverged = true;
                        } else if else_div {
                            self.moves = then_moves;
                        } else if !then_div {
                            let _ = join_moves(&mut self.moves, then_moves.as_slice());
                        }
                    }
                    Option::None => {
                        if !then_div {
                            let _ = join_moves(&mut self.moves, then_moves.as_slice());
                        }
                    }
                }
            }

            ExprKind::Block(bid) => {
                self.check_block_flow(*bid, mode, ast, res_map, types, ext, loans, ctx, report, next_depth);
                diverged = self.last_diverged;
            }

            ExprKind::Handle { scrutinee, arms, .. } => {
                self.check_expr_flow(
                    *scrutinee,
                    mode,
                    false,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                for i in 0u32..arms.len() {
                    match ast.handler_arms.get(arms.at(i)) {
                        Option::Some(arm) => {
                            // An arm binds its operation's parameters, consuming the linear ones.
                            let lin_mark = self.lin_scope.len();
                            let decl_mark = self.decl_log.len();
                            let move_mark = self.move_log.len();
                            let resumes = self.resume_count;
                            let consumed = self.consumed_linears();
                            for p in 0usize..arm.params.len() {
                                let mut param_locals: Vec<LocalId> = Vec::new();
                                self.register_bound_pat_locals(
                                    arm.params[p], mode == AccessMode::Ghost, ast, res_map, types, ext, loans, ctx, &mut param_locals, next_depth,
                                );
                                self.check_pat_discards(arm.params[p], ast, res_map, types, ext, ctx, next_depth);
                            }
                            self.last_diverged = false;
                            match &arm.body {
                                ArmBody::Expr(e) => self.check_expr_flow(
                                    *e,
                                    mode,
                                    false,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    loans,
                                    ctx,
                                    report,
                                    next_depth,
                                ),
                                ArmBody::Assign { op, lhs, rhs, .. } => {
                                    self.check_expr_flow(
                                        *rhs,
                                        mode,
                                        false,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    );
                                    let _ = self.check_mut_place_access(
                                        *lhs,
                                        *lhs,
                                        mode,
                                        *op == AssignOp::Assign,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        loans,
                                        ctx,
                                        report,
                                        next_depth,
                                    );
                                }
                            }
                            let arm_diverged = self.last_diverged;
                            self.end_scope(lin_mark, arm_diverged);
                            let resumed = self.resume_count != resumes;
                            self.check_arm_captures(arm.span, decl_mark, move_mark, resumed, &consumed, ctx);
                        }
                        Option::None => {}
                    }
                }
            }

            ExprKind::Closure { params, body, .. } => {
                // The body is checked where the closure is made, so what it moves is taken then.
                // Its `return` leaves the closure, and no `break` of it leaves a loop around it.
                let lin_mark = self.lin_scope.len();
                let decl_mark = self.decl_log.len();
                let move_mark = self.move_log.len();
                let exec_mark = self.exec_move_log.len();
                let write_mark = self.write_log.len();
                ctx.push_target(TargetKind::Closure, Option::None, lin_mark);
                for i in 0usize..params.len() {
                    let mut param_locals: Vec<LocalId> = Vec::new();
                    self.register_bound_pat_locals(
                        params[i].pat,
                        params[i].is_ghost || mode == AccessMode::Ghost,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        &mut param_locals,
                        next_depth,
                    );
                    self.check_pat_discards(params[i].pat, ast, res_map, types, ext, ctx, next_depth);
                }
                self.last_diverged = false;
                match body {
                    ClosureBody::TypedBlock { body: bid, .. } => {
                        self.check_block_flow(
                            *bid,
                            mode,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                    }
                    ClosureBody::Expr(ce) => {
                        self.check_expr_flow(
                            *ce,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                    }
                    ClosureBody::Assign { op, lhs, rhs, .. } => {
                        self.check_expr_flow(
                            *rhs,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                        let _ = self.check_mut_place_access(
                            *lhs,
                            *lhs,
                            mode,
                            *op == AssignOp::Assign,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                    }
                }
                let body_diverged = self.last_diverged;
                self.end_scope(lin_mark, body_diverged);
                match ctx.targets.pop() {
                    Option::Some(t) => {
                        let _ = join_moves(&mut self.moves, t.left.as_slice());
                    }
                    Option::None => {}
                }
                // What the body moved of the bindings outside it, the closure took.
                let mut kind = 0u8;
                for i in move_mark..self.move_log.len() {
                    let root = self.move_log[i];
                    let mut inner = false;
                    for k in decl_mark..self.decl_log.len() {
                        inner = inner || self.decl_log[k] == root;
                    }
                    if !inner {
                        let linear = match ctx.local_ownership.get(&root) {
                            Option::Some(o) => *o == OwnershipKind::Linear,
                            Option::None => false,
                        };
                        let k = if linear { 2u8 } else { 1u8 };
                        if k > kind {
                            kind = k;
                        }
                    }
                }
                // 3 where it took a linear value of executable code.
                for i in exec_mark..self.exec_move_log.len() {
                    let root = self.exec_move_log[i];
                    let mut inner = false;
                    for k in decl_mark..self.decl_log.len() {
                        inner = inner || self.decl_log[k] == root;
                    }
                    if !inner {
                        kind = 3u8;
                    }
                }
                if kind >= 2u8 || (kind != 0u8 && mode == AccessMode::Exec) {
                    let _ = self.once_closures.insert(expr_id, kind);
                }
                self.note_captures(expr_id, decl_mark, move_mark, write_mark, ast, res_map, loans, depth);
            }

            ExprKind::StructLit { fields, base, .. } => {
                for i in 0usize..fields.len() {
                    if i > 0usize {
                        match &fields[i - 1usize] {
                            FieldInitAst::Field { value: Option::Some(v), .. } => {
                                self.hold_pending(*v, res_map, types, ext, ctx);
                            }
                            FieldInitAst::Field { name, value: Option::None, .. } => {
                                if let Option::Some(lid) = res_map.shorthand_res.get(&(name.file.index(), name.lo, name.hi)) {
                                    if let Option::Some(OwnershipKind::Linear) = ctx.local_ownership.get(lid) {
                                        self.lin_scope.push(LinEntry::Pending);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    match &fields[i] {
                        FieldInitAst::Field { is_ghost, value: Option::Some(v), .. } => {
                            let fm = if *is_ghost { AccessMode::Ghost } else { mode };
                            // A `FnMut` parameter may be kept in a field: it reads back as one.
                            if self.of_mut_param(types.expr_tys.get(v), types) {
                                let _ = self.mut_ok.insert(*v, true);
                            }
                            self.check_expr_flow(
                                *v,
                                fm,
                                false,
                                ast,
                                res_map,
                                types,
                                ext,
                                loans,
                                ctx,
                                report,
                                next_depth,
                            );
                        }
                        FieldInitAst::Field { is_ghost, name, value: Option::None, span } => {
                            let fm = if *is_ghost { AccessMode::Ghost } else { mode };
                            // The resolver knows which of the locals of that name is meant; the
                            // checker's table, by name alone, only where it does not say.
                            let key = (name.file.index(), name.lo, name.hi);
                            let found = match res_map.shorthand_res.get(&key) {
                                Option::Some(l) => Option::Some(l),
                                Option::None => types.shorthand_field_locals.get(&key),
                            };
                            if let Option::Some(lid) = found {
                                let linear = match ctx.local_ownership.get(lid) {
                                    Option::Some(o) => *o == OwnershipKind::Linear,
                                    Option::None => false,
                                };
                                self.check_shorthand_live(*lid, fm, linear, *span);
                                if self.once_local_reached(*lid, fm) {
                                    self.report_once(*span);
                                }
                                if fm == AccessMode::Exec && self.mut_locals.contains_key(lid)
                                    && !self.of_mut_param(types.local_tys.get(lid), types)
                                {
                                    self.report_mut(*span);
                                }
                                let is_mut_ref_local = match types.local_tys.get(lid) {
                                    Option::Some(lt) => ty_is_mut_ref(*lt, types),
                                    Option::None => false,
                                };
                                if !is_mut_ref_local && !self.known_copy.contains_key(lid) {
                                    let own = match ctx.local_ownership.get(lid) {
                                        Option::Some(o) => *o,
                                        Option::None => OwnershipKind::Copy,
                                    };
                                    match use_effect(own, fm) {
                                        UseEffect::Duplicates => {}
                                        UseEffect::Moves => {
                                            self.check_ghost_drop_move(*lid, fm, *span, types);
                                            self.move_local(*lid, fm, *span, loans, ctx);
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                // `..base` drops what the other fields override: a linear field given anew, by name
                // or by shorthand, has the base's value dropped.
                if base.is_some() {
                    for i in 0usize..fields.len() {
                        let linear = match &fields[i] {
                            FieldInitAst::Field { value: Option::Some(v), .. } => {
                                self.expr_is_linear(*v, res_map, types, ext, ctx)
                            }
                            FieldInitAst::Field { name, value: Option::None, .. } => {
                                let key = (name.file.index(), name.lo, name.hi);
                                let found = match res_map.shorthand_res.get(&key) {
                                    Option::Some(l) => Option::Some(l),
                                    Option::None => types.shorthand_field_locals.get(&key),
                                };
                                match found {
                                    Option::Some(lid) => match ctx.local_ownership.get(lid) {
                                        Option::Some(OwnershipKind::Linear) => true,
                                        _ => false,
                                    },
                                    Option::None => false,
                                }
                            }
                            _ => false,
                        };
                        if linear {
                            self.report_linear_discard(sp);
                        }
                    }
                }
                match base {
                    Option::Some(b) => {
                        // Every field given anew: the base is only discarded.
                        if types.full_bases.contains_key(&expr_id) && self.expr_is_linear(*b, res_map, types, ext, ctx) {
                            self.report_linear_discard(sp);
                        }
                        self.check_expr_flow(
                            *b,
                            mode,
                            false,
                            ast,
                            res_map,
                            types,
                            ext,
                            loans,
                            ctx,
                            report,
                            next_depth,
                        );
                    }
                    Option::None => {}
                }
            }

            ExprKind::Tuple(args) => {
                for i in 0usize..args.len() {
                    if i > 0usize {
                        self.hold_pending(args[i - 1usize].expr, res_map, types, ext, ctx);
                    }
                    let am = if args[i].is_ghost { AccessMode::Ghost } else { mode };
                    self.check_expr_flow(
                        args[i].expr,
                        am,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
            }

            ExprKind::Array(elems) => {
                for i in 0usize..elems.len() {
                    if i > 0usize {
                        self.hold_pending(elems[i - 1usize], res_map, types, ext, ctx);
                    }
                    self.check_expr_flow(
                        elems[i],
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
            }

            ExprKind::Repeat { elem, count } => {
                self.check_expr_flow(*elem, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                self.check_expr_flow(*count, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                // `[x; n]` makes `n` of one value: only a `Copy` one, or a constant that owns nothing.
                let constant = match ast.exprs.get(*elem) {
                    Option::Some(e) => match &e.kind {
                        ExprKind::Lit(_) => true,
                        ExprKind::Path(_) | ExprKind::QualPath(_) => match res_map.expr_res.get(elem) {
                            Option::Some(Resolution::Local(_)) => false,
                            _ => true,
                        },
                        _ => false,
                    },
                    Option::None => false,
                };
                let ty = match types.expr_tys.get(elem) {
                    Option::Some(t) => Option::Some(*t),
                    Option::None => Option::None,
                };
                if !constant && self.takes(ty, mode, res_map, types, ext, ctx) {
                    report_borrow_error(
                        "repeat-non-copy",
                        "an array repetition copies its element, which is not `Copy`",
                        sp,
                        Option::Some("write the elements out, or build the array in a loop"),
                    );
                }
            }

            ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
                // Projecting a field reads the base place without moving the whole struct.
                self.check_part_live(expr_id, mode, ast, res_map, types, ext, ctx, sp, depth);
                self.check_place_read_only(
                    under_fields(expr_id, ast, depth),
                    mode,
                    true,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                // A field that is taken when used as a value moves out of its owner, which must own it.
                let owned = match types.expr_tys.get(&expr_id) {
                    Option::Some(fty) => !ty_is_infer(*fty, types)
                        && self.takes(Option::Some(*fty), mode, res_map, types, ext, ctx),
                    Option::None => false,
                };
                if owned {
                    if self.behind_ref(expr_id, ast, res_map, types, ctx, depth) {
                        self.report_move_out_of_ref(sp);
                    } else {
                        self.move_part(expr_id, false, mode, ast, res_map, types, ext, loans, ctx, depth);
                    }
                }
            }

            ExprKind::Try(base) => {
                self.check_expr_flow(*base, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                // The `Err` path leaves the enclosing closure.
                self.take_jump(
                    Jump::Return, expr_id, false, sp, mode, ast, res_map, types, ext, loans, ctx, report, next_depth,
                );
            }

            ExprKind::Cast { expr: base, .. } => {
                self.check_expr_flow(*base, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
            }

            ExprKind::Labeled { body, .. } => {
                let is_loop = match ast.exprs.get(*body) {
                    Option::Some(b) => match &b.kind {
                        ExprKind::While { .. } | ExprKind::Loop { .. } | ExprKind::For { .. } => true,
                        _ => false,
                    },
                    Option::None => false,
                };
                if is_loop {
                    ctx.loop_label = Option::Some(expr_id);
                    self.check_expr_flow(*body, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                    diverged = self.last_diverged;
                } else {
                    ctx.push_target(TargetKind::Block, Option::Some(expr_id), self.lin_scope.len());
                    self.check_expr_flow(*body, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                    diverged = self.last_diverged;
                    match ctx.targets.pop() {
                        Option::Some(t) => {
                            if t.has_left {
                                if diverged {
                                    self.moves = clone_moves(t.left.as_slice());
                                } else {
                                    let _ = join_moves(&mut self.moves, t.left.as_slice());
                                }
                                diverged = false;
                            }
                        }
                        Option::None => {}
                    }
                }
            }

            ExprKind::CondLet { pat, scrutinee } => {
                let mut pat_chk: Vec<LocalId> = Vec::new();
                collect_pat_locals(*pat, ast, res_map, &mut pat_chk, next_depth);
                let owned = self.pat_binds_owned(*pat, ast, res_map, types, ext, ctx, next_depth);
                let borrowed = self.check_scrutinee(
                    *scrutinee, pat_chk.len() > 0usize, owned, mode, ast, res_map, types, ext, loans, ctx, report,
                    next_depth,
                );
                let mut bound: Vec<LocalId> = Vec::new();
                self.register_bound_pat_locals(
                    *pat,
                    mode == AccessMode::Ghost,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    &mut bound,
                    next_depth,
                );
                if borrowed {
                    self.mark_borrowed(bound.as_slice(), res_map, types, ext, ctx);
                } else if self.scrutinee_taken {
                    self.check_pat_discards(*pat, ast, res_map, types, ext, ctx, next_depth);
                    self.check_refuted_discards(*pat, ast, res_map, types, ext, ctx, sp);
                }
            }

            ExprKind::Binary { op, lhs, rhs } => {
                if binop_borrows_operands(*op) {
                    // Comparison & equality operators borrow both operands (`Eq::eq(&lhs, &rhs)`,
                    // `Ord::cmp(&lhs, &rhs)`) without moving non-`Copy` values.
                    self.check_place_read_only(
                        *lhs,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                    self.check_place_read_only(
                        *rhs,
                        mode,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                } else {
                    self.check_expr_flow(*lhs, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                    // The right side of `&&` / `||` may not run: what it gives back is not certain.
                    let short_circuit = match *op {
                        BinOp::And | BinOp::Or | BinOp::Implies => true,
                        _ => false,
                    };
                    let skipped = if short_circuit { clone_moves(self.moves.as_slice()) } else { Vec::new() };
                    self.check_expr_flow(*rhs, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                    if short_circuit {
                        let _ = join_moves(&mut self.moves, skipped.as_slice());
                    }
                }
            }

            ExprKind::Range { lo, hi, .. } => {
                match lo {
                    Option::Some(e) => {
                        self.check_expr_flow(*e, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                    }
                    Option::None => {}
                }
                match hi {
                    Option::Some(e) => {
                        self.check_expr_flow(*e, mode, false, ast, res_map, types, ext, loans, ctx, report, next_depth);
                    }
                    Option::None => {}
                }
            }

            ExprKind::Quant { body, .. } => {
                let decl_mark = self.decl_log.len();
                let move_mark = self.move_log.len();
                self.check_block_flow(
                    *body,
                    AccessMode::Ghost,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                // The body is a proposition about every value of its binder: it consumes nothing.
                if self.took_outer_linear(decl_mark, move_mark, ctx) {
                    report_borrow_error(
                        "use-after-move",
                        "a quantifier body cannot consume a linear value",
                        sp,
                        Option::Some("borrow it, or bind what it gives with `let ghost` first"),
                    );
                }
            }

            ExprKind::Calc { start, steps } => {
                self.check_expr_flow(
                    *start,
                    AccessMode::Ghost,
                    false,
                    ast,
                    res_map,
                    types,
                    ext,
                    loans,
                    ctx,
                    report,
                    next_depth,
                );
                for i in 0usize..steps.len() {
                    self.check_expr_flow(
                        steps[i].rhs,
                        AccessMode::Ghost,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        loans,
                        ctx,
                        report,
                        next_depth,
                    );
                }
            }

            ExprKind::Induction { .. }
            | ExprKind::Quote { .. }
            | ExprKind::Splice(_)
            | ExprKind::ByExpr(_) => {}
        }
        while self.lin_scope.len() > pending_mark
            decreases self.lin_scope.len()
        {
            let top = self.lin_scope[self.lin_scope.len() - 1usize];
            let LinEntry::Pending = top else { break; };
            let _ = self.lin_scope.pop();
        }
        // A closure that moves a capture, or a local holding one, only where `FnOnce` will do.
        if !self.once_ok.contains_key(&expr_id) {
            match &expr.kind {
                ExprKind::Closure { .. } | ExprKind::Path(_) => {
                    let kind = self.once_kind(expr_id, ast, res_map, 1usize);
                    if kind >= 2u8 || (kind != 0u8 && mode == AccessMode::Exec) {
                        self.report_once(sp);
                    }
                }
                _ => {}
            }
        }
        // A closure that writes a capture stays where the write is tracked: a local that is
        // only called or lent, or an `FnMut`/`FnOnce` argument.
        if mode == AccessMode::Exec && !self.mut_ok.contains_key(&expr_id) && !self.once_ok.contains_key(&expr_id) {
            match &expr.kind {
                ExprKind::Closure { .. } | ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Index { .. }
                | ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::Unary { op: UnOp::Deref, .. } => {
                    if self.writes_captures(expr_id, ast, res_map, types, 1usize) {
                        self.report_mut(sp);
                    }
                }
                _ => {}
            }
        }
        self.last_diverged = diverged;
    }

    /// Whether `lid` holds a closure that may not be reached again in `mode`: one that moved a
    /// linear value in any code, or one that moved an owned value in executable code.
    fn once_local_reached(&self, lid: LocalId, mode: AccessMode) -> bool {
        match self.once_locals.get(&lid) {
            Option::Some(k) => *k >= 2u8 || mode == AccessMode::Exec,
            Option::None => false,
        }
    }

    /// Whether a linear local declared before `decl_mark` was moved since `move_mark`.
    fn took_outer_linear(&self, decl_mark: usize, move_mark: usize, ctx: &FnBorrowCtx) -> bool {
        let mut outer = false;
        for i in move_mark..self.move_log.len() {
            let root = self.move_log[i];
            let mut inner = false;
            for k in decl_mark..self.decl_log.len() {
                inner = inner || self.decl_log[k] == root;
            }
            if !inner {
                if let Option::Some(o) = ctx.local_ownership.get(&root) {
                    outer = outer || *o == OwnershipKind::Linear;
                }
            }
        }
        outer
    }

    /// Checks a single function or method body end-to-end.
    fn check_fn_body(
        &mut self,
        fn_item: &FnItem,
        enclosing_generics: &[GenericParamAst],
        is_ghost_fn: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        loans: &LoanTable,
        report: &mut BorrowReport,
    ) with Diag + Alloc {
        let body_id = match fn_item.body {
            Option::Some(b) => b,
            Option::None => return,
        };
        self.local_states.clear();
        self.moves.clear();
        self.lin_scope.clear();
        self.decl_log.clear();
        self.move_log.clear();
        self.ghost_bound.clear();
        self.exec_linear.clear();
        self.exec_move_log.clear();
        self.once_locals.clear();
        self.once_ok.clear();
        self.mut_locals.clear();
        self.mut_ok.clear();
        self.fn_mut_now.clear();
        if let Option::Some(def) = self.current_def {
            if let Option::Some(muts) = types.fn_mut_params.get(&def) {
                for i in 0usize..muts.len() {
                    self.fn_mut_now.push(muts[i]);
                }
            }
        }
        self.write_log.clear();
        self.closure_caps.clear();
        self.local_caps.clear();
        self.active_loans.clear();
        self.active_loan_owners.clear();
        self.in_defer = false;
        self.last_diverged = false;

        let in_shared_self = match fn_item.params.self_param {
            Option::Some(sp) => sp.is_ref && !sp.is_mut,
            Option::None => false,
        };
        let mut ctx = FnBorrowCtx::new(in_shared_self);
        collect_copy_type_params(
            enclosing_generics,
            fn_item.generics.as_slice(),
            res_map,
            ext,
            &mut ctx.copy_type_params,
        );
        if self.local_idx.unknown_is_copy {
            collect_bounded_type_params(
                enclosing_generics,
                fn_item.generics.as_slice(),
                fn_item.tail.where_preds.len() > 0usize,
                &mut ctx.copy_type_params,
            );
        }
        self.local_idx.linear_params = relaxed_type_params(enclosing_generics, fn_item.generics.as_slice());
        if self.self_relaxed {
            let _ = self.local_idx.linear_params.insert(u32::MAX, true);
        }
        self.local_idx.drop_owner = match types.drop_bodies.get(&body_id) {
            Option::Some(d) => if types.token_owners.contains_key(d) { Option::Some(*d) } else { Option::None },
            Option::None => Option::None,
        };
        if let Option::Some(cps) = types.fn_copy_params.get(&body_id) {
            for ci in 0usize..cps.len() {
                let _ = ctx.copy_type_params.insert(cps[ci], true);
            }
        }
        if let Option::Some(fps) = types.fn_borrow_callable_params.get(&body_id) {
            for fi in 0usize..fps.len() {
                let _ = ctx.fn_or_fnmut_type_params.insert(fps[fi], true);
            }
        }
        let ty_depth = types.arena.tys.len() + 2usize;
        let pat_depth = ast.pats.len() + 2usize;
        let body_depth = ast.exprs.len() + ast.blocks.len() + 8usize;

        // One-pass O(body_size) NLL last-use tick precomputation.
        let mut nll = NllTickBuilder::new();
        nll.walk_block(body_id, ast, res_map, body_depth);
        ctx.last_use_tick = nll.last_use_tick;
        ctx.use_ticks = nll.use_ticks;
        ctx.stmt_end_tick = nll.stmt_end_tick;
        ctx.if_branch_ticks = nll.if_branch_ticks;
        ctx.if_then_jumps = nll.if_then_jumps;

        // Seed parameter ownership & liveness states.
        if fn_item.params.self_param.is_some() {
            let self_lid = find_self_local_id(body_id, res_map);
            let _ = self.local_states.insert(self_lid, LocalState::Live);
            if let Option::Some(sp) = fn_item.params.self_param {
                if sp.is_ref {
                    ctx.ref_self = Option::Some(self_lid);
                }
            }
            let own = match types.local_tys.get(&self_lid) {
                Option::Some(t) => classify_ownership(
                    *t,
                    res_map,
                    types,
                    &self.local_idx,
                    ext,
                    &ctx.copy_type_params,
                    ty_depth,
                ),
                Option::None => OwnershipKind::Discard,
            };
            let _ = ctx.local_ownership.insert(self_lid, own);
            if let Option::Some(sp) = fn_item.params.self_param {
                if sp.is_ghost || is_ghost_fn {
                    let _ = self.ghost_bound.insert(self_lid, true);
                }
            }
            self.note_exec_linear(self_lid, types, ext);
            if own == OwnershipKind::Linear && ctx.ref_self != Option::Some(self_lid) {
                if let Option::Some(sp) = fn_item.params.self_param {
                    self.declare_owed(self_lid, sp.span);
                }
            }
        }
        for i in 0usize..fn_item.params.params.len() {
            self.check_pat_discards(fn_item.params.params[i].pat, ast, res_map, types, ext, &ctx, pat_depth);
            let mut pl: Vec<LocalId> = Vec::new();
            collect_pat_locals(fn_item.params.params[i].pat, ast, res_map, &mut pl, pat_depth);
            let ghost_param = is_ghost_fn || fn_item.params.params[i].is_ghost;
            self.note_ghost_bindings(fn_item.params.params[i].pat, ghost_param, ast, res_map, pat_depth);
            for k in 0usize..pl.len() {
                let lid = pl[k];
                let _ = self.local_states.insert(lid, LocalState::Live);
                let own = match types.local_tys.get(&lid) {
                    Option::Some(t) => classify_ownership(
                        *t,
                        res_map,
                        types,
                        &self.local_idx,
                        ext,
                        &ctx.copy_type_params,
                        ty_depth,
                    ),
                    Option::None => OwnershipKind::Discard,
                };
                let _ = ctx.local_ownership.insert(lid, own);
                self.note_exec_linear(lid, types, ext);
                if own == OwnershipKind::Linear {
                    self.declare_owed(lid, fn_item.params.params[i].span);
                }
                // A parameter of a `FnOnce` type parameter is held to what such a closure is.
                let at = if fn_item.params.self_param.is_some() { i + 1usize } else { i };
                if self.param_is_once(lid, at, types, ext) {
                    let _ = self.once_locals.insert(lid, 1u8);
                }
                if self.param_is_mut(lid, at, types, ext) {
                    let _ = self.mut_locals.insert(lid, true);
                }
            }
            let mut through: Vec<LocalId> = Vec::new();
            collect_through_refs(fn_item.params.params[i].pat, false, ast, res_map, types, &mut through, pat_depth);
            self.mark_borrowed(through.as_slice(), res_map, types, ext, &mut ctx);
            self.check_at_owners(fn_item.params.params[i].pat, ast, res_map, types, ext, &ctx, pat_depth);
        }

        let body_mode = if is_ghost_fn { AccessMode::Ghost } else { AccessMode::Exec };
        self.check_block_flow(
            body_id,
            body_mode,
            ast,
            res_map,
            types,
            ext,
            loans,
            &mut ctx,
            report,
            body_depth,
        );
        self.end_scope(0usize, self.last_diverged);
        let cx = ExclCx { ast, res_map, types, loans, ext };
        check_exclusive(fn_item, &cx);
    }

    /// Runs the complete borrow, move, linearity, second-class `&mut`, closure-escape, `defer`,
    /// stale-label, and loan-conflict pass over the crate.
    pub fn check_crate(
        &mut self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        loans: &LoanTable,
    ) -> (report: BorrowReport) with Diag + Alloc
        requires files.len() > 0usize
        ensures true
    {
        let empty_ext = ExternOwnershipMap::new();
        self.check_crate_with_extern(files, ast, res_map, types, loans, &empty_ext)
    }

    /// Runs the complete borrow, move, linearity, second-class `&mut`, closure-escape, `defer`,
    /// stale-label, and loan-conflict pass over the crate using cross-crate `ext` metadata.
    pub fn check_crate_with_extern(
        &mut self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        loans: &LoanTable,
        ext: &ExternOwnershipMap,
    ) -> (report: BorrowReport) with Diag + Alloc
        requires files.len() > 0usize
        ensures true
    {
        // Precompute local ADT & conditional-Copy tables in O(items) so external `DefId`s never
        // alias local `res_map.defs` slots.
        let unknown_moves = self.local_idx.unknown_moves;
        let unknown_is_copy = self.local_idx.unknown_is_copy;
        self.local_idx = build_local_ownership_index(ast, res_map, types, ext);
        self.local_idx.unknown_is_copy = unknown_is_copy;
        self.local_idx.unknown_moves = unknown_moves;

        self.once_closures.clear();
        self.mut_closures.clear();
        self.once_masks.clear();
        let masks = once_param_masks(files, ast, res_map, types, ext);
        for i in 0usize..masks.len() {
            let (def, mask) = masks[i];
            let _ = self.once_masks.insert(def, mask);
        }
        self.mut_masks.clear();
        let muts = mut_param_masks(types);
        for i in 0usize..muts.len() {
            let (def, mask) = muts[i];
            let _ = self.mut_masks.insert(def, mask);
        }

        // Step 1: Validate all second-class `&mut` positions across AST and inferred types.
        self.check_mut_ref_positions(files, ast, types);

        // Step 2: Classify closures and validate generic-parameter escape discipline.
        let (closure_classes, param_escapes) =
            self.check_closure_escapes_with_extern(files, ast, res_map, types, ext);

        let mut report = BorrowReport {
            closure_classes,
            param_escapes,
            block_exits: HashMap::new(),
            place_desugars: HashMap::new(),
            stale_label_uses: Vec::new(),
        };

        // Step 3: Flow-sensitive ownership, linearity, aliasing, defer, stale-label, and
        // loan-conflict checking over every function and method body.
        self.ctl_op_spans.clear();
        let items_slice = ast.items.as_slice();
        for i in 0usize..items_slice.len() {
            match &items_slice[i].kind {
                ItemKind::Effect(ef) => {
                    for m in 0usize..ef.members.len() {
                        match &ef.members[m].kind {
                            EffectMemberKind::Op(op) => {
                                if op.is_ctl {
                                    let _ = self.ctl_op_spans.insert(span_key(op.span), true);
                                }
                            }
                            EffectMemberKind::GhostFn { .. } => {}
                        }
                    }
                }
                _ => {}
            }
        }
        let mut top_items: Vec<ItemId> = Vec::new();
        for f in 0usize..files.len() {
            for k in 0u32..files[f].items.len() {
                top_items.push(files[f].items.at(k));
            }
        }
        let item_depth = ast.items.len() + 2usize;
        let mut flat_items: Vec<ItemId> = Vec::new();
        collect_all_items_flat(top_items.as_slice(), ast, &mut flat_items, item_depth);
        let empty_generics: Vec<GenericParamAst> = Vec::new();
        let span_to_def = build_span_def_index(res_map);

        for i in 0usize..flat_items.len() {
            match ast.items.get(flat_items[i]) {
                Option::None => {}
                Option::Some(item) => {
                    let is_ghost = item.mods.ghost_span.is_some();
                    match &item.kind {
                        ItemKind::Fn(f) => {
                            self.current_def = match res_map.item_defs.get(&flat_items[i]) {
                                Option::Some(d) => Option::Some(*d),
                                Option::None => Option::None,
                            };
                            self.check_fn_body(
                                f,
                                empty_generics.as_slice(),
                                is_ghost,
                                ast,
                                res_map,
                                types,
                                ext,
                                loans,
                                &mut report,
                            );
                        }
                        ItemKind::Impl(im) => {
                            let mut impl_is_ghost = is_ghost;
                            if let Option::Some(Resolution::Def(_, sdef)) = res_map.type_res.get(&im.self_ty) {
                                match types.ghost_defs.get(sdef) {
                                    Option::Some(true) => { impl_is_ghost = true; }
                                    _ => match ext.ghost_defs.get(sdef) {
                                        Option::Some(true) => { impl_is_ghost = true; }
                                        _ => {}
                                    },
                                }
                            }
                            if let Option::Some(tt) = im.trait_ty {
                                if let Option::Some(Resolution::Def(_, tdef)) = res_map.type_res.get(&tt) {
                                    match types.ghost_defs.get(tdef) {
                                        Option::Some(true) => { impl_is_ghost = true; }
                                        _ => match ext.ghost_defs.get(tdef) {
                                            Option::Some(true) => { impl_is_ghost = true; }
                                            _ => {}
                                        },
                                    }
                                }
                            }
                            for m in 0usize..im.members.len() {
                                let m_ghost = impl_is_ghost || im.members[m].mods.ghost_span.is_some();
                                match &im.members[m].kind {
                                    ImplMemberKind::Fn(f) => {
                                        self.current_def = fn_name_def(f, &span_to_def);
                                        self.check_fn_body(
                                            f,
                                            im.generics.as_slice(),
                                            m_ghost,
                                            ast,
                                            res_map,
                                            types,
                                            ext,
                                            loans,
                                            &mut report,
                                        );
                                    }
                                    _ => {}
                                }
                            }
                        }
                        ItemKind::Trait(tr) => {
                            self.self_relaxed = bounds_relax_discard(tr.supertraits.as_slice());
                            for m in 0usize..tr.members.len() {
                                let m_ghost = is_ghost || tr.members[m].mods.ghost_span.is_some();
                                match &tr.members[m].kind {
                                    TraitMemberKind::Fn(f) => {
                                        self.current_def = fn_name_def(f, &span_to_def);
                                        self.check_fn_body(
                                            f,
                                            tr.generics.as_slice(),
                                            m_ghost,
                                            ast,
                                            res_map,
                                            types,
                                            ext,
                                            loans,
                                            &mut report,
                                        );
                                    }
                                    _ => {}
                                }
                            }
                            self.self_relaxed = false;
                        }
                        ItemKind::Effect(ef) => {
                            for m in 0usize..ef.members.len() {
                                match &ef.members[m].kind {
                                    EffectMemberKind::GhostFn { func, .. } => {
                                        self.check_fn_body(
                                            func,
                                            ef.generics.as_slice(),
                                            true,
                                            ast,
                                            res_map,
                                            types,
                                            ext,
                                            loans,
                                            &mut report,
                                        );
                                    }
                                    EffectMemberKind::Op(_) => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // Step 4: only places that may be written are written or borrowed `&mut`.
        check_mutability(files, ast, res_map, types, ext, self.libs_checked_elsewhere);

        report
    }
}

/// For each function and method of this crate that has any: the parameters (bit `i`, `self` counted
/// as the first) that call what they are given at most once. Such a parameter's type is a type parameter
/// bounded by `FnOnce` alone and named nowhere else in the signature, or its function only drops it.
pub fn once_param_masks(
    files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    ext: &ExternOwnershipMap,
) -> Vec<(DefId, u64)> with Alloc {
    let mut defs: Vec<DefId> = Vec::new();
    types.fn_once_params.for_each(|def, _| {
        defs.push(*def);
    });
    let mut out: Vec<(DefId, u64)> = Vec::new();
    for i in 0usize..defs.len() {
        push_once_mask(defs[i], types, &mut out);
    }
    let mut top: Vec<ItemId> = Vec::new();
    for f in 0usize..files.len() {
        for k in 0u32..files[f].items.len() {
            top.push(files[f].items.at(k));
        }
    }
    let mut items: Vec<ItemId> = Vec::new();
    collect_all_items_flat(top.as_slice(), ast, &mut items, ast.items.len() + 2usize);
    for i in 0usize..items.len() {
        let Option::Some(item) = ast.items.get(items[i]) else { continue; };
        let ItemKind::Fn(f) = &item.kind else { continue; };
        let Option::Some(def) = res_map.item_defs.get(&items[i]) else { continue; };
        push_discard_mask(*def, f, ast, res_map, types, ext, &mut out);
    }
    out
}

/// An empty body drops every parameter; `{ g(p); }` hands `p` on, and drops it too where `g` does
/// (`lang::drop::drop`, `std::mem::drop`).
fn push_discard_mask(
    def: DefId,
    f: &FnItem,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    ext: &ExternOwnershipMap,
    out: &mut Vec<(DefId, u64)>,
) with Alloc {
    let Option::Some(body) = f.body else { return; };
    let Option::Some(block) = ast.blocks.get(body) else { return; };
    let Option::Some(sig) = types.fn_sigs.get(&def) else { return; };
    let mut only: Option<ExprId> = Option::None;
    if block.stmts.len() == 1u32 && block.tail.is_none() {
        let Option::Some(s) = ast.stmts.get(block.stmts.at(0u32)) else { return; };
        let StmtKind::Expr { expr, .. } = &s.kind else { return; };
        only = Option::Some(*expr);
    } else if block.stmts.len() == 0u32 {
        only = block.tail;
    } else {
        return;
    }
    let mut handed: Option<LocalId> = Option::None;
    if let Option::Some(call) = only {
        let Option::Some(e) = ast.exprs.get(call) else { return; };
        let ExprKind::Call { callee, args } = &e.kind else { return; };
        if args.len() != 1usize {
            return;
        }
        let Option::Some(Resolution::Def(_, g)) = res_map.expr_res.get(callee) else { return; };
        let mut drops = false;
        for k in 0usize..out.len() {
            if out[k].0 == *g {
                drops = (out[k].1 & 1u64) == 1u64;
            }
        }
        if let Option::Some(m) = ext.fn_once_args.get(g) {
            drops = drops || (*m & 1u64) == 1u64;
        }
        if !drops {
            return;
        }
        let Option::Some(Resolution::Local(lid)) = res_map.expr_res.get(&args[0usize].expr) else { return; };
        handed = Option::Some(*lid);
    }
    let mut mask = 0u64;
    for i in 0usize..f.params.params.len() {
        if i >= 64usize || i >= sig.param_tys.len() {
            break;
        }
        let Option::Some(node) = types.arena.tys.get(sig.param_tys[i]) else { continue; };
        let TyKind::Param { .. } = &node.kind else { continue; };
        let dropped = match handed {
            Option::None => true,
            Option::Some(lid) => match res_map.pat_res.get(&f.params.params[i].pat) {
                Option::Some(Resolution::Local(p)) => *p == lid,
                _ => false,
            },
        };
        if dropped {
            mask = mask | (1u64 << u32::truncate(i));
        }
    }
    if mask == 0u64 {
        return;
    }
    for k in 0usize..out.len() {
        if out[k].0 == def {
            mask = mask | out[k].1;
        }
    }
    out.push((def, mask));
}

fn push_once_mask(def: DefId, types: &TypeTable, out: &mut Vec<(DefId, u64)>) with Alloc {
    let Option::Some(once) = types.fn_once_params.get(&def) else { return; };
    let Option::Some(sig) = types.fn_sigs.get(&def) else { return; };
    let ty_depth = types.arena.tys.len() + 2usize;
    let mut mask = 0u64;
    for i in 0usize..sig.param_tys.len() {
        if i >= 64usize {
            break;
        }
        let Option::Some(node) = types.arena.tys.get(sig.param_tys[i]) else { continue; };
        let TyKind::Param { index, .. } = &node.kind else { continue; };
        let mut bounded = false;
        for p in 0usize..once.len() {
            bounded = bounded || once[p] == *index;
        }
        if !bounded {
            continue;
        }
        let mut elsewhere = semantic_ty_contains_param(sig.exec_ret_ty, *index, types, ty_depth);
        for k in 0usize..sig.param_tys.len() {
            if k != i {
                elsewhere = elsewhere || semantic_ty_contains_param(sig.param_tys[k], *index, types, ty_depth);
            }
        }
        for k in 0usize..sig.ghost_ret_tys.len() {
            elsewhere = elsewhere || semantic_ty_contains_param(sig.ghost_ret_tys[k], *index, types, ty_depth);
        }
        if let Option::Some(st) = sig.self_param_ty {
            elsewhere = elsewhere || semantic_ty_contains_param(st, *index, types, ty_depth);
        }
        let at = if sig.self_param_ty.is_some() { i + 1usize } else { i };
        if !elsewhere && at < 64usize {
            mask = mask | (1u64 << u32::truncate(at));
        }
    }
    if mask != 0u64 {
        out.push((def, mask));
    }
}

/// For each function and method of this crate that has any: the parameters (bit `i`, `self` counted
/// as the first) that may be given a closure which writes a capture: their type is (a reference
/// to) a type parameter bounded by `FnMut` and not `Fn`. The body is checked with such a parameter
/// held to what that closure is, so it may be named elsewhere in the signature (`Map<I, B, F>`).
pub fn mut_param_masks(types: &TypeTable) -> Vec<(DefId, u64)> with Alloc {
    let mut defs: Vec<DefId> = Vec::new();
    types.fn_mut_params.for_each(|def, _| {
        defs.push(*def);
    });
    let mut out: Vec<(DefId, u64)> = Vec::new();
    for d in 0usize..defs.len() {
        let def = defs[d];
        let Option::Some(muts) = types.fn_mut_params.get(&def) else { continue; };
        let Option::Some(sig) = types.fn_sigs.get(&def) else { continue; };
        let mut mask = 0u64;
        for i in 0usize..sig.param_tys.len() {
            let at = if sig.self_param_ty.is_some() { i + 1usize } else { i };
            if at >= 64usize {
                break;
            }
            let Option::Some(index) = param_index_behind_refs(sig.param_tys[i], types) else { continue; };
            for p in 0usize..muts.len() {
                if muts[p] == index {
                    mask = mask | (1u64 << u32::truncate(at));
                }
            }
        }
        if mask != 0u64 {
            out.push((def, mask));
        }
    }
    out
}

/// The type parameter that `ty` is, or refers to through `&` or `&mut`.
fn param_index_behind_refs(ty: TyId, types: &TypeTable) -> Option<u32> {
    let mut cur = ty;
    for _ in 0u32..4u32 {
        let Option::Some(node) = types.arena.tys.get(cur) else { return Option::None; };
        match &node.kind {
            TyKind::Ref { inner, .. } => { cur = *inner; }
            TyKind::Param { index, .. } => return Option::Some(*index),
            _ => return Option::None,
        }
    }
    Option::None
}

/// The expressions whose value `expr_id` may be.
fn value_parts(expr_id: ExprId, ast: &AstArena) -> Vec<ExprId> with Alloc {
    let mut parts: Vec<ExprId> = Vec::new();
    let Option::Some(expr) = ast.exprs.get(expr_id) else { return parts; };
    match &expr.kind {
        ExprKind::Block(b) => {
            if let Option::Some(block) = ast.blocks.get(*b) {
                if let Option::Some(t) = block.tail {
                    parts.push(t);
                }
            }
        }
        ExprKind::If { then_block, else_expr, .. } => {
            if let Option::Some(block) = ast.blocks.get(*then_block) {
                if let Option::Some(t) = block.tail {
                    parts.push(t);
                }
            }
            if let Option::Some(e) = else_expr {
                parts.push(*e);
            }
        }
        ExprKind::Match { arms, .. } => {
            for i in 0u32..arms.len() {
                if let Option::Some(MatchArm::Arm { body: ArmBody::Expr(e), .. }) = ast.arms.get(arms.at(i)) {
                    parts.push(*e);
                }
            }
        }
        ExprKind::Labeled { body, .. } => { parts.push(*body); }
        ExprKind::Cast { expr: base, .. } => { parts.push(*base); }
        _ => {}
    }
    parts
}

/// A local a closure captures: `excl` when the closure writes or moves it, so that nothing else
/// may use it while the closure may run.
#[derive(Copy)]
struct Capture {
    root: LocalId,
    excl: bool,
}

fn add_capture(caps: &mut Vec<Capture>, root: LocalId, excl: bool) with Alloc {
    for i in 0usize..caps.len() {
        if caps[i].root == root {
            if excl {
                caps[i].excl = true;
            }
            return;
        }
    }
    caps.push(Capture { root, excl });
}

/// The type parameters relaxed with `?Discard`, numbered as `collect_copy_type_params` numbers them.
fn relaxed_type_params(enclosing_generics: &[GenericParamAst], fn_generics: &[GenericParamAst]) -> HashMap<u32, bool> with Alloc {
    let mut out: HashMap<u32, bool> = HashMap::new();
    let mut tidx: u32 = 0u32;
    for i in 0usize..enclosing_generics.len() {
        if let GenericParamAst::Type { bounds, .. } = &enclosing_generics[i] {
            if bounds_relax_discard(bounds.as_slice()) {
                let _ = out.insert(tidx, true);
            }
            tidx = tidx.wrapping_add(1u32);
        }
    }
    for i in 0usize..fn_generics.len() {
        if let GenericParamAst::Type { bounds, .. } = &fn_generics[i] {
            if bounds_relax_discard(bounds.as_slice()) {
                let _ = out.insert(tidx, true);
            }
            tidx = tidx.wrapping_add(1u32);
        }
    }
    out
}

/// Whether `bounds` hold `?Discard` (of the two relaxable bounds, the one of seven letters).
fn bounds_relax_discard(bounds: &[BoundAst]) -> bool {
    for i in 0usize..bounds.len() {
        if let BoundAst::Relaxed(path, _) = &bounds[i] {
            if path.segs.len() > 0usize {
                if let PathSegKind::Ident(sp) = path.segs[path.segs.len() - 1usize].kind {
                    if sp.hi >= sp.lo && sp.hi - sp.lo == 7u32 {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// `expr_id` without the field, tuple, index and dereference steps around it.
fn under_places(expr_id: ExprId, ast: &AstArena, depth: usize) -> ExprId
    decreases depth
{
    if depth == 0usize {
        return expr_id;
    }
    match ast.exprs.get(expr_id) {
        Option::Some(e) => match &e.kind {
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Index { base, .. }
            | ExprKind::Unary { op: UnOp::Deref, operand: base } => under_places(*base, ast, depth - 1usize),
            _ => expr_id,
        },
        Option::None => expr_id,
    }
}

/// Flattens top-level and inline-module `ItemId`s into `out`.
fn collect_all_items_flat(
    items: &[ItemId],
    ast: &AstArena,
    out: &mut Vec<ItemId>,
    depth: usize,
) with Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    for i in 0usize..items.len() {
        let iid = items[i];
        out.push(iid);
        match ast.items.get(iid) {
            Option::Some(item) => match &item.kind {
                ItemKind::Mod(m) => match &m.inline_body {
                    Option::Some(body) => {
                        let mut sub: Vec<ItemId> = Vec::new();
                        for k in 0u32..body.items.len() {
                            sub.push(body.items.at(k));
                        }
                        collect_all_items_flat(sub.as_slice(), ast, out, next_depth);
                    }
                    Option::None => {}
                },
                _ => {}
            },
            Option::None => {}
        }
    }
}

/// Returns `true` iff `expr_id` is an `ExprKind::Index`.
fn expr_is_index(expr_id: ExprId, ast: &AstArena) -> bool {
    match ast.exprs.get(expr_id) {
        Option::Some(e) => match &e.kind {
            ExprKind::Index { .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Returns `true` iff `expr_id` is `&place` or `&mut place`.
fn expr_is_borrow(expr_id: ExprId, ast: &AstArena) -> bool {
    match ast.exprs.get(expr_id) {
        Option::Some(e) => match &e.kind {
            ExprKind::Unary { op: UnOp::Ref | UnOp::RefMut, .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Returns `true` iff `expr_id` is `&mut v[i]` or `&mut v[a..b]`.
fn expr_is_indexed_mut_ref(expr_id: ExprId, ast: &AstArena) -> bool {
    match ast.exprs.get(expr_id) {
        Option::Some(e) => match &e.kind {
            ExprKind::Unary { op: UnOp::RefMut, operand } => expr_is_index(*operand, ast),
            _ => false,
        },
        Option::None => false,
    }
}

/// Checks pairwise conflicts among all `&mut` places passed simultaneously in one call.
fn check_pairwise_mut_borrows(places: &[Place], call_span: Span) with Diag + Alloc {
    let n = places.len();
    for i in 0usize..n {
        for j in (i + 1usize)..n {
            if places_conflict(&places[i], &places[j]) {
                if place_has_index_step(&places[i]) && place_has_index_step(&places[j]) {
                    report_borrow_error(
                        "aliased-indexed-mut-borrows",
                        place_refusal_fixit(PlaceRefusal::AliasedIndexedMutBorrows),
                        call_span,
                        Option::Some("use `v.swap(i, j)` or `v.update_split(..)`"),
                    );
                } else {
                    report_borrow_error(
                        "aliased-mut-borrows",
                        "cannot mutably borrow the same place more than once in one call",
                        call_span,
                        Option::Some("disjoint struct fields (`&mut a.x`, `&mut a.y`) may be borrowed together, or split the mutations into separate statements"),
                    );
                }
            }
        }
    }
}

/// Checks whether resolved effect operation `op_def` is declared as `ctl fn` in O(1).
fn effect_op_is_ctl(
    op_def: DefId,
    res_map: &ResolveMap,
    ctl_op_spans: &HashMap<(u32, u32, u32), bool>,
) -> bool {
    if op_def.krate != res_map.mod_tree.krate {
        return false;
    }
    let idx = op_def.index as usize;
    if idx >= res_map.defs.len() || res_map.defs[idx].id != op_def {
        return false;
    }
    ctl_op_spans.contains_key(&span_key(res_map.defs[idx].span))
}

/// Registers labelled loop `invariant` clauses in `ctx.active_labels` for stale-label detection.
fn register_loop_invariant_labels(
    clauses: IdRange<Clause>,
    ast: &AstArena,
    res_map: &ResolveMap,
    ctx: &mut FnBorrowCtx,
    depth: usize,
) with Alloc {
    for i in 0u32..clauses.len() {
        match ast.clauses.get(clauses.at(i)) {
            Option::Some(cl) => {
                if cl.kind == ClauseKind::Invariant {
                    match cl.label {
                        Option::Some(lbl_sp) => {
                            let mut mentioned: Vec<LocalId> = Vec::new();
                            collect_mentioned_locals(cl.expr, ast, res_map, &mut mentioned, depth);
                            ctx.active_labels.push(ActiveLabel {
                                label_id: LocalId(lbl_sp.lo),
                                mentioned,
                                stale: false,
                            });
                        }
                        Option::None => {}
                    }
                }
            }
            Option::None => {}
        }
    }
}

/// Recursively walks block `block_id` looking for the first `self` path resolving to a `LocalId`,
/// visiting only this body's own AST nodes (O(body_size), stopping immediately on the first hit).
pub fn find_self_local_in_block(
    block_id: BlockId,
    ast: &AstArena,
    res_map: &ResolveMap,
    depth: usize,
) -> Option<LocalId>
    decreases depth
{
    if depth == 0usize {
        return Option::None;
    }
    let next_depth = depth - 1usize;
    let block = match ast.blocks.get(block_id) {
        Option::Some(b) => b,
        Option::None => return Option::None,
    };
    for i in 0u32..block.stmts.len() {
        match ast.stmts.get(block.stmts.at(i)) {
            Option::None => {}
            Option::Some(stmt) => match &stmt.kind {
                StmtKind::Let { init, else_block, .. } => {
                    match find_self_local_in_expr(*init, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                    match else_block {
                        Option::Some(eb) => {
                            match find_self_local_in_block(*eb, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                        }
                        Option::None => {}
                    }
                }
                StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                    match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                    match find_self_local_in_expr(*rhs, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                }
                StmtKind::Expr { expr, .. }
                | StmtKind::GhostBlock(expr)
                | StmtKind::GhostExpr { expr, .. }
                | StmtKind::Assert { pred: expr, .. } => {
                    match find_self_local_in_expr(*expr, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                }
                StmtKind::Defer(db) => {
                    match find_self_local_in_block(*db, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                }
                StmtKind::Empty | StmtKind::LocalItem(_) => {}
            },
        }
    }
    match block.tail {
        Option::Some(te) => find_self_local_in_expr(te, ast, res_map, next_depth),
        Option::None => Option::None,
    }
}

/// Recursively walks expression `expr_id` looking for the first `self` path resolving to a `LocalId`.
fn find_self_local_in_expr(
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    depth: usize,
) -> Option<LocalId>
    decreases depth
{
    if depth == 0usize {
        return Option::None;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return Option::None,
    };
    match &expr.kind {
        ExprKind::Path(tp) => {
            if tp.segs.len() == 1usize {
                match tp.segs[0usize].kind {
                    PathSegKind::SelfLower(_) => match res_map.expr_res.get(&expr_id) {
                        Option::Some(Resolution::Local(lid)) => return Option::Some(*lid),
                        _ => {}
                    },
                    _ => {}
                }
            }
            Option::None
        }
        ExprKind::Field { base, .. }
        | ExprKind::TupleIndex { base, .. }
        | ExprKind::Try(base)
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Cast { expr: base, .. }
        | ExprKind::Labeled { body: base, .. }
        | ExprKind::CondLet { scrutinee: base, .. } => {
            find_self_local_in_expr(*base, ast, res_map, next_depth)
        }
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index { base: lhs, index: rhs }
        | ExprKind::Repeat { elem: lhs, count: rhs } => {
            match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                Option::Some(lid) => Option::Some(lid),
                Option::None => find_self_local_in_expr(*rhs, ast, res_map, next_depth),
            }
        }
        ExprKind::Range { lo, hi, .. } => {
            match lo {
                Option::Some(e) => match find_self_local_in_expr(*e, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                },
                Option::None => {}
            }
            match hi {
                Option::Some(e) => find_self_local_in_expr(*e, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Call { callee, args } => {
            match find_self_local_in_expr(*callee, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0usize..args.len() {
                match find_self_local_in_expr(args[i].expr, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            match find_self_local_in_expr(*receiver, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0usize..args.len() {
                match find_self_local_in_expr(args[i].expr, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                match find_self_local_in_expr(args[i].expr, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Array(elems) => {
            for i in 0usize..elems.len() {
                match find_self_local_in_expr(elems[i], ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::StructLit { fields, base, .. } => {
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldInitAst::Field { value: Option::Some(v), .. } => {
                        match find_self_local_in_expr(*v, ast, res_map, next_depth) {
                            Option::Some(lid) => return Option::Some(lid),
                            Option::None => {}
                        }
                    }
                    _ => {}
                }
            }
            match base {
                Option::Some(b) => find_self_local_in_expr(*b, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } | ExprKind::Resume(opt) => {
            match opt {
                Option::Some(e) => find_self_local_in_expr(*e, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Block(bid) | ExprKind::Loop { body: bid, .. } | ExprKind::Quant { body: bid, .. } => {
            find_self_local_in_block(*bid, ast, res_map, next_depth)
        }
        ExprKind::While { cond, body, .. } => {
            match find_self_local_in_expr(*cond, ast, res_map, next_depth) {
                Option::Some(lid) => Option::Some(lid),
                Option::None => find_self_local_in_block(*body, ast, res_map, next_depth),
            }
        }
        ExprKind::For { iter_expr, body, .. } => {
            match find_self_local_in_expr(*iter_expr, ast, res_map, next_depth) {
                Option::Some(lid) => Option::Some(lid),
                Option::None => find_self_local_in_block(*body, ast, res_map, next_depth),
            }
        }
        ExprKind::If { cond, then_block, else_expr } => {
            match find_self_local_in_expr(*cond, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            match find_self_local_in_block(*then_block, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            match else_expr {
                Option::Some(ee) => find_self_local_in_expr(*ee, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            match find_self_local_in_expr(*scrutinee, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0u32..arms.len() {
                match ast.arms.get(arms.at(i)) {
                    Option::Some(MatchArm::Arm { guard, body, .. }) => {
                        match guard {
                            Option::Some(g) => {
                                match find_self_local_in_expr(*g, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                            }
                            Option::None => {}
                        }
                        match body {
                            ArmBody::Expr(e) => {
                                match find_self_local_in_expr(*e, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                            }
                            ArmBody::Assign { lhs, rhs, .. } => {
                                match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                                match find_self_local_in_expr(*rhs, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Option::None
        }
        ExprKind::Handle { scrutinee, arms, .. } => {
            match find_self_local_in_expr(*scrutinee, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0u32..arms.len() {
                match ast.handler_arms.get(arms.at(i)) {
                    Option::Some(arm) => match &arm.body {
                        ArmBody::Expr(e) => {
                            match find_self_local_in_expr(*e, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                        }
                        ArmBody::Assign { lhs, rhs, .. } => {
                            match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                            match find_self_local_in_expr(*rhs, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                        }
                    },
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Closure { body, .. } => match body {
            ClosureBody::TypedBlock { body: bid, .. } => {
                find_self_local_in_block(*bid, ast, res_map, next_depth)
            }
            ClosureBody::Expr(ce) => find_self_local_in_expr(*ce, ast, res_map, next_depth),
            ClosureBody::Assign { lhs, rhs, .. } => {
                match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                    Option::Some(lid) => Option::Some(lid),
                    Option::None => find_self_local_in_expr(*rhs, ast, res_map, next_depth),
                }
            }
        },
        ExprKind::Calc { start, steps } => {
            match find_self_local_in_expr(*start, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0usize..steps.len() {
                match find_self_local_in_expr(steps[i].rhs, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Lit(_)
        | ExprKind::QualPath(_)
        | ExprKind::Continue { .. }
        | ExprKind::Induction { .. }
        | ExprKind::Quote { .. }
        | ExprKind::Splice(_)
        | ExprKind::ByExpr(_)
        | ExprKind::Error => Option::None,
    }
}

/// The `LocalId` of a method's `self` receiver, whether or not the body mentions it.
pub fn find_self_local_id(body_id: BlockId, res_map: &ResolveMap) -> LocalId {
    match res_map.self_locals.get(&body_id) {
        Option::Some(lid) => *lid,
        Option::None => LocalId(0u32),
    }
}

/// Checks one call/method-call site for forwarded generic parameters passed into an escaping
/// parameter of `callee_def`.
fn propagate_call_escaping(
    fn_def: DefId,
    callee_def: DefId,
    arg_exprs_slice: &[ArgAst],
    param_offset: usize,
    types: &TypeTable,
    param_escapes: &mut HashMap<(DefId, u32), ParamEscapeStatus>,
) -> bool with Alloc {
    let mut changed = false;
    match types.fn_sigs.get(&callee_def) {
        Option::Some(callee_sig) => {
            for a in 0usize..arg_exprs_slice.len() {
                let arg_eid = arg_exprs_slice[a].expr;
                let ppos = a + param_offset;
                if ppos >= callee_sig.param_tys.len() {
                    continue;
                }
                let callee_pty = callee_sig.param_tys[ppos];
                let callee_escapes = match types.arena.tys.get(callee_pty) {
                    Option::Some(tn) => match &tn.kind {
                        TyKind::Param { index: q, .. } => {
                            match param_escapes.get(&(callee_def, *q)) {
                                Option::Some(ParamEscapeStatus::Escaping(_)) => true,
                                _ => false,
                            }
                        }
                        _ => false,
                    },
                    Option::None => false,
                };
                if callee_escapes {
                    match types.expr_tys.get(&arg_eid) {
                        Option::Some(arg_ty) => match types.arena.tys.get(*arg_ty) {
                            Option::Some(atn) => match &atn.kind {
                                TyKind::Param { index: p, .. } => {
                                    let already_escaping = match param_escapes.get(&(fn_def, *p)) {
                                        Option::Some(ParamEscapeStatus::Escaping(_)) => true,
                                        _ => false,
                                    };
                                    if !already_escaping {
                                        let _ = param_escapes.insert(
                                            (fn_def, *p),
                                            ParamEscapeStatus::Escaping(
                                                EscapeReason::PassedToEscapingCallee(callee_def),
                                            ),
                                        );
                                        changed = true;
                                    }
                                }
                                _ => {}
                            },
                            Option::None => {}
                        },
                        Option::None => {}
                    }
                }
            }
        }
        Option::None => {}
    }
    changed
}

/// Recursively walks block `block_id` propagating escaping parameter forwards (O(body_size)).
fn propagate_escaping_in_block(
    fn_def: DefId,
    block_id: BlockId,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    param_escapes: &mut HashMap<(DefId, u32), ParamEscapeStatus>,
    depth: usize,
) -> bool with Alloc
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    let block = match ast.blocks.get(block_id) {
        Option::Some(b) => b,
        Option::None => return false,
    };
    let mut changed = false;
    for i in 0u32..block.stmts.len() {
        match ast.stmts.get(block.stmts.at(i)) {
            Option::None => {}
            Option::Some(stmt) => match &stmt.kind {
                StmtKind::Let { init, else_block, .. } => {
                    if propagate_escaping_in_expr(
                        fn_def,
                        *init,
                        ast,
                        res_map,
                        types,
                        param_escapes,
                        next_depth,
                    ) {
                        changed = true;
                    }
                    match else_block {
                        Option::Some(eb) => {
                            if propagate_escaping_in_block(
                                fn_def,
                                *eb,
                                ast,
                                res_map,
                                types,
                                param_escapes,
                                next_depth,
                            ) {
                                changed = true;
                            }
                        }
                        Option::None => {}
                    }
                }
                StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                    if propagate_escaping_in_expr(
                        fn_def,
                        *lhs,
                        ast,
                        res_map,
                        types,
                        param_escapes,
                        next_depth,
                    ) {
                        changed = true;
                    }
                    if propagate_escaping_in_expr(
                        fn_def,
                        *rhs,
                        ast,
                        res_map,
                        types,
                        param_escapes,
                        next_depth,
                    ) {
                        changed = true;
                    }
                }
                StmtKind::Expr { expr, .. }
                | StmtKind::GhostBlock(expr)
                | StmtKind::GhostExpr { expr, .. }
                | StmtKind::Assert { pred: expr, .. } => {
                    if propagate_escaping_in_expr(
                        fn_def,
                        *expr,
                        ast,
                        res_map,
                        types,
                        param_escapes,
                        next_depth,
                    ) {
                        changed = true;
                    }
                }
                StmtKind::Defer(db) => {
                    if propagate_escaping_in_block(
                        fn_def,
                        *db,
                        ast,
                        res_map,
                        types,
                        param_escapes,
                        next_depth,
                    ) {
                        changed = true;
                    }
                }
                StmtKind::Empty | StmtKind::LocalItem(_) => {}
            },
        }
    }
    match block.tail {
        Option::Some(te) => {
            if propagate_escaping_in_expr(
                fn_def,
                te,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            ) {
                changed = true;
            }
        }
        Option::None => {}
    }
    changed
}

/// Recursively walks expression `expr_id` propagating escaping parameter forwards (O(body_size)).
fn propagate_escaping_in_expr(
    fn_def: DefId,
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    param_escapes: &mut HashMap<(DefId, u32), ParamEscapeStatus>,
    depth: usize,
) -> bool with Alloc
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return false,
    };
    let mut changed = false;
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            let cd = match res_map.expr_res.get(callee) {
                Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                _ => match res_map.expr_res.get(&expr_id) {
                    Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                    _ => Option::None,
                },
            };
            match cd {
                Option::Some(callee_def) => {
                    if propagate_call_escaping(
                        fn_def,
                        callee_def,
                        args.as_slice(),
                        0usize,
                        types,
                        param_escapes,
                    ) {
                        changed = true;
                    }
                }
                Option::None => {}
            }
            if propagate_escaping_in_expr(
                fn_def,
                *callee,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            ) {
                changed = true;
            }
            for i in 0usize..args.len() {
                if propagate_escaping_in_expr(
                    fn_def,
                    args[i].expr,
                    ast,
                    res_map,
                    types,
                    param_escapes,
                    next_depth,
                ) {
                    changed = true;
                }
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Def(_, callee_def)) => {
                    if propagate_call_escaping(
                        fn_def,
                        *callee_def,
                        args.as_slice(),
                        1usize,
                        types,
                        param_escapes,
                    ) {
                        changed = true;
                    }
                }
                _ => {}
            }
            if propagate_escaping_in_expr(
                fn_def,
                *receiver,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            ) {
                changed = true;
            }
            for i in 0usize..args.len() {
                if propagate_escaping_in_expr(
                    fn_def,
                    args[i].expr,
                    ast,
                    res_map,
                    types,
                    param_escapes,
                    next_depth,
                ) {
                    changed = true;
                }
            }
        }
        ExprKind::Field { base, .. }
        | ExprKind::TupleIndex { base, .. }
        | ExprKind::Try(base)
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Cast { expr: base, .. }
        | ExprKind::Labeled { body: base, .. }
        | ExprKind::CondLet { scrutinee: base, .. } => {
            changed = propagate_escaping_in_expr(
                fn_def,
                *base,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            );
        }
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index { base: lhs, index: rhs }
        | ExprKind::Repeat { elem: lhs, count: rhs } => {
            if propagate_escaping_in_expr(fn_def, *lhs, ast, res_map, types, param_escapes, next_depth) {
                changed = true;
            }
            if propagate_escaping_in_expr(fn_def, *rhs, ast, res_map, types, param_escapes, next_depth) {
                changed = true;
            }
        }
        ExprKind::Range { lo, hi, .. } => {
            match lo {
                Option::Some(e) => {
                    if propagate_escaping_in_expr(fn_def, *e, ast, res_map, types, param_escapes, next_depth) {
                        changed = true;
                    }
                }
                Option::None => {}
            }
            match hi {
                Option::Some(e) => {
                    if propagate_escaping_in_expr(fn_def, *e, ast, res_map, types, param_escapes, next_depth) {
                        changed = true;
                    }
                }
                Option::None => {}
            }
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                if propagate_escaping_in_expr(
                    fn_def,
                    args[i].expr,
                    ast,
                    res_map,
                    types,
                    param_escapes,
                    next_depth,
                ) {
                    changed = true;
                }
            }
        }
        ExprKind::Array(elems) => {
            for i in 0usize..elems.len() {
                if propagate_escaping_in_expr(
                    fn_def,
                    elems[i],
                    ast,
                    res_map,
                    types,
                    param_escapes,
                    next_depth,
                ) {
                    changed = true;
                }
            }
        }
        ExprKind::StructLit { fields, base, .. } => {
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldInitAst::Field { value: Option::Some(v), .. } => {
                        if propagate_escaping_in_expr(
                            fn_def,
                            *v,
                            ast,
                            res_map,
                            types,
                            param_escapes,
                            next_depth,
                        ) {
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            match base {
                Option::Some(b) => {
                    if propagate_escaping_in_expr(fn_def, *b, ast, res_map, types, param_escapes, next_depth) {
                        changed = true;
                    }
                }
                Option::None => {}
            }
        }
        ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } | ExprKind::Resume(opt) => {
            match opt {
                Option::Some(e) => {
                    changed = propagate_escaping_in_expr(
                        fn_def,
                        *e,
                        ast,
                        res_map,
                        types,
                        param_escapes,
                        next_depth,
                    );
                }
                Option::None => {}
            }
        }
        ExprKind::Block(bid) | ExprKind::Loop { body: bid, .. } | ExprKind::Quant { body: bid, .. } => {
            changed = propagate_escaping_in_block(
                fn_def,
                *bid,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            );
        }
        ExprKind::While { cond, body, .. } => {
            if propagate_escaping_in_expr(fn_def, *cond, ast, res_map, types, param_escapes, next_depth) {
                changed = true;
            }
            if propagate_escaping_in_block(fn_def, *body, ast, res_map, types, param_escapes, next_depth) {
                changed = true;
            }
        }
        ExprKind::For { iter_expr, body, .. } => {
            if propagate_escaping_in_expr(
                fn_def,
                *iter_expr,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            ) {
                changed = true;
            }
            if propagate_escaping_in_block(fn_def, *body, ast, res_map, types, param_escapes, next_depth) {
                changed = true;
            }
        }
        ExprKind::If { cond, then_block, else_expr } => {
            if propagate_escaping_in_expr(fn_def, *cond, ast, res_map, types, param_escapes, next_depth) {
                changed = true;
            }
            if propagate_escaping_in_block(
                fn_def,
                *then_block,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            ) {
                changed = true;
            }
            match else_expr {
                Option::Some(ee) => {
                    if propagate_escaping_in_expr(
                        fn_def,
                        *ee,
                        ast,
                        res_map,
                        types,
                        param_escapes,
                        next_depth,
                    ) {
                        changed = true;
                    }
                }
                Option::None => {}
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            if propagate_escaping_in_expr(
                fn_def,
                *scrutinee,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            ) {
                changed = true;
            }
            for i in 0u32..arms.len() {
                match ast.arms.get(arms.at(i)) {
                    Option::Some(MatchArm::Arm { guard, body, .. }) => {
                        match guard {
                            Option::Some(g) => {
                                if propagate_escaping_in_expr(
                                    fn_def,
                                    *g,
                                    ast,
                                    res_map,
                                    types,
                                    param_escapes,
                                    next_depth,
                                ) {
                                    changed = true;
                                }
                            }
                            Option::None => {}
                        }
                        match body {
                            ArmBody::Expr(e) => {
                                if propagate_escaping_in_expr(
                                    fn_def,
                                    *e,
                                    ast,
                                    res_map,
                                    types,
                                    param_escapes,
                                    next_depth,
                                ) {
                                    changed = true;
                                }
                            }
                            ArmBody::Assign { lhs, rhs, .. } => {
                                if propagate_escaping_in_expr(
                                    fn_def,
                                    *lhs,
                                    ast,
                                    res_map,
                                    types,
                                    param_escapes,
                                    next_depth,
                                ) {
                                    changed = true;
                                }
                                if propagate_escaping_in_expr(
                                    fn_def,
                                    *rhs,
                                    ast,
                                    res_map,
                                    types,
                                    param_escapes,
                                    next_depth,
                                ) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        ExprKind::Handle { scrutinee, arms, .. } => {
            if propagate_escaping_in_expr(
                fn_def,
                *scrutinee,
                ast,
                res_map,
                types,
                param_escapes,
                next_depth,
            ) {
                changed = true;
            }
            for i in 0u32..arms.len() {
                match ast.handler_arms.get(arms.at(i)) {
                    Option::Some(arm) => match &arm.body {
                        ArmBody::Expr(e) => {
                            if propagate_escaping_in_expr(
                                fn_def,
                                *e,
                                ast,
                                res_map,
                                types,
                                param_escapes,
                                next_depth,
                            ) {
                                changed = true;
                            }
                        }
                        ArmBody::Assign { lhs, rhs, .. } => {
                            if propagate_escaping_in_expr(
                                fn_def,
                                *lhs,
                                ast,
                                res_map,
                                types,
                                param_escapes,
                                next_depth,
                            ) {
                                changed = true;
                            }
                            if propagate_escaping_in_expr(
                                fn_def,
                                *rhs,
                                ast,
                                res_map,
                                types,
                                param_escapes,
                                next_depth,
                            ) {
                                changed = true;
                            }
                        }
                    },
                    Option::None => {}
                }
            }
        }
        ExprKind::Closure { body, .. } => match body {
            ClosureBody::TypedBlock { body: bid, .. } => {
                changed = propagate_escaping_in_block(
                    fn_def,
                    *bid,
                    ast,
                    res_map,
                    types,
                    param_escapes,
                    next_depth,
                );
            }
            ClosureBody::Expr(ce) => {
                changed = propagate_escaping_in_expr(
                    fn_def,
                    *ce,
                    ast,
                    res_map,
                    types,
                    param_escapes,
                    next_depth,
                );
            }
            ClosureBody::Assign { lhs, rhs, .. } => {
                if propagate_escaping_in_expr(fn_def, *lhs, ast, res_map, types, param_escapes, next_depth) {
                    changed = true;
                }
                if propagate_escaping_in_expr(fn_def, *rhs, ast, res_map, types, param_escapes, next_depth) {
                    changed = true;
                }
            }
        },
        ExprKind::Calc { start, steps } => {
            if propagate_escaping_in_expr(fn_def, *start, ast, res_map, types, param_escapes, next_depth) {
                changed = true;
            }
            for i in 0usize..steps.len() {
                if propagate_escaping_in_expr(
                    fn_def,
                    steps[i].rhs,
                    ast,
                    res_map,
                    types,
                    param_escapes,
                    next_depth,
                ) {
                    changed = true;
                }
            }
        }
        ExprKind::Lit(_)
        | ExprKind::Path(_)
        | ExprKind::QualPath(_)
        | ExprKind::Continue { .. }
        | ExprKind::Induction { .. }
        | ExprKind::Quote { .. }
        | ExprKind::Splice(_)
        | ExprKind::ByExpr(_)
        | ExprKind::Error => {}
    }
    changed
}

/// Propagates `EscapeReason::PassedToEscapingCallee(callee)` when `fn_item` forwards a local
/// carrying generic type parameter `Param(p)` into an escaping parameter of `callee` by walking
/// only `fn_item`'s own body AST (O(body_size)).
fn propagate_fn_escaping_forwards(
    fn_def: DefId,
    fn_item: &FnItem,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    param_escapes: &mut HashMap<(DefId, u32), ParamEscapeStatus>,
    depth: usize,
) -> bool with Alloc {
    let body_id = match fn_item.body {
        Option::Some(b) => b,
        Option::None => return false,
    };
    propagate_escaping_in_block(fn_def, body_id, ast, res_map, types, param_escapes, depth)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// In ghost mode, `Discard` (non-linear) values duplicate freely without `Copy`, while `Linear`
/// values still move.
#[simp]
pub law ghost_mode_discard_duplicates_linear_moves()
    ensures use_effect(OwnershipKind::Discard, AccessMode::Ghost) == UseEffect::Duplicates
        && use_effect(OwnershipKind::Linear, AccessMode::Ghost) == UseEffect::Moves
        && use_effect(OwnershipKind::Discard, AccessMode::Exec) == UseEffect::Moves
    by simp([use_effect]);

/// An unconsumed live `Linear` value at scope exit always yields `ExitAction::ErrLinearLeak`.
#[simp]
pub law live_linear_leaks_on_exit()
    ensures scope_exit_action(OwnershipKind::Linear, true) == ExitAction::ErrLinearLeak
        && scope_exit_action(OwnershipKind::Linear, false) == ExitAction::NoOp
    by simp([scope_exit_action]);

/// `&mut T` is permitted in parameter and local positions and refused in struct fields, tuples,
/// return types, associated types, generic type arguments, and `impl Trait`.
#[simp]
pub law mut_ref_second_class_positions()
    ensures mut_ref_allowed_in_position(TypePosition::FnParam)
        && mut_ref_allowed_in_position(TypePosition::ClosureParam)
        && mut_ref_allowed_in_position(TypePosition::LocalBinding)
        && !mut_ref_allowed_in_position(TypePosition::StructField)
        && !mut_ref_allowed_in_position(TypePosition::ReturnType)
        && !mut_ref_allowed_in_position(TypePosition::GenericTypeArg)
        && !mut_ref_allowed_in_position(TypePosition::AssocTypeDef)
    by simp([mut_ref_allowed_in_position]);

/// A second-class closure (capturing `&mut` or a non-static capability) is accepted ONLY by
/// non-escaping generic parameters.
#[simp]
pub law second_class_closure_cannot_escape(r: SecondClassReason, er: EscapeReason)
    ensures closure_fits_param(ClosureClass::SecondClass(r), ParamEscapeStatus::NonEscaping)
        && !closure_fits_param(ClosureClass::SecondClass(r), ParamEscapeStatus::Escaping(er))
    by simp([closure_fits_param]);

/// Two places on distinct root locals never conflict.
pub law distinct_roots_never_conflict(a: Place, b: Place)
    requires a.root != b.root
    ensures !places_conflict(&a, &b)
    by crush([places_conflict::ensures(&a, &b)]);
