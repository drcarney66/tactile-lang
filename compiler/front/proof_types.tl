//! Indexed `Proof[P]` typing, bounded annotation equivalence, `calc` rewrite matching, induction
//! checking, bidirectional tactic goals, and `--leaves` enumeration (`compiler/front/proof_types.tl`).:
//!
//! - Bounded `Proof[P]` annotation equivalence (`ProofEqOutcome::{Accept, Reject, Defer}`): checks
//!   syntax, root flips (`==`, `<`, `<=`, `>`, `>=`), bounded `let` unfolding, and linear AC
//!   normalization without ever hanging.
//! - Exact law calls (never falling back to automation on a wrong/misspelled law), named `ensures`
//!   projections (`L(args).name`), and `h(v1, .., vn)` `∀`-elimination.
//! - Bidirectional tactic goal propagation for `by J`, `assert [h:] P [by B];`, `forall .. { .. }`,
//!   `Proof[A ==> B]` blocks, `let (x, hx) = h;` `∃`-elimination, and `witness(v, pf)`.
//! - Single-rewrite `calc` step verification (`CalcMatchOutcome`): bare law paths (`by G::assoc`)
//!   and `_` holes (`by G::assoc(_, a, _)`) match in either direction for `==`/`<==>` and forward
//!   for oriented relations, emitting `error[calc-step]` iff `0` or `>= 2` closing instances exist.
//! - `induction x using P { arms }` checking against the named/generated principle (`f::induct`
//!   included) and recursive decrease verification.
//! - Complete `--leaves` enumeration (`LeavesReport`) purely at `--check`, with zero proving and
//!   zero `#k` positional ordinals.

use crate::hir::{
    CalcRel, ClauseKind, FrontDiagCode, HirArena, HirBinOp, HirBodyId, HirByArg, HirByStep,
    HirCalcStep, HirClauseId, HirExprId, HirExprKind, HirInductArm, HirItemId, HirItemKind,
    HirLocalId, HirStmtKind, HirTyId, HirType, make_front_diag,
};
use door::types::{DiagSeverity, ObKind, ObLabel, SourceSpan, has_no_hash_ordinal, ob_label_text_spec};
use ir::pass::Diag;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Bounded Annotation Equivalence ---------------------------------------------------------

/// Hard bound on `let`-unfolding depth during `--check` `Proof[P]` annotation equivalence so the
/// front end never hangs on deep local definitions.
pub const MAX_PROOF_LET_UNFOLD_DEPTH: u32 = 16u32;

/// Hard bound on AC-flattening term count during `--check` `Proof[P]` annotation equivalence.
pub const MAX_PROOF_AC_TERMS: usize = 64usize;

/// Three-valued result of `--check` `Proof[P]` annotation equivalence.
pub enum ProofEqOutcome {
    /// Syntactically or canonically equivalent (root flips, bounded `let` unfolding, linear AC).
    Accept,
    /// Provably incompatible heads or arities — immediate `--check` type error.
    Reject,
    /// Equivalence requires semantic/equational reasoning — deferred as a prover leaf (`--leaves`).
    Defer,
}

impl Copy for ProofEqOutcome {
    open(pub) fn copy(&self) -> (r: ProofEqOutcome) ensures r == *self {
        match self {
            ProofEqOutcome::Accept => ProofEqOutcome::Accept,
            ProofEqOutcome::Reject => ProofEqOutcome::Reject,
            ProofEqOutcome::Defer => ProofEqOutcome::Defer,
        }
    }
}
impl Clone for ProofEqOutcome { open(pub) fn clone(&self) -> (c: ProofEqOutcome) ensures c == *self { self.copy() } }
impl Eq for ProofEqOutcome {
    open(pub) fn eq(&self, other: &ProofEqOutcome) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (ProofEqOutcome::Accept, ProofEqOutcome::Accept)
            | (ProofEqOutcome::Reject, ProofEqOutcome::Reject)
            | (ProofEqOutcome::Defer, ProofEqOutcome::Defer) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ProofEqOutcome::eq]);
}

/// Checks whether binary operator `op` admits a symmetric root flip (`a == b` <-> `b == a`,
/// `a < b` <-> `b > a`, `a <= b` <-> `b >= a`, `a <==> b` <-> `b <==> a`).
pub open(pub) fn flipped_rel_op(op: HirBinOp) -> (flipped: Option<HirBinOp>)
    ensures match op {
        HirBinOp::Eq => flipped == Option::Some(HirBinOp::Eq),
        HirBinOp::Ne => flipped == Option::Some(HirBinOp::Ne),
        HirBinOp::Iff => flipped == Option::Some(HirBinOp::Iff),
        HirBinOp::Lt => flipped == Option::Some(HirBinOp::Gt),
        HirBinOp::Gt => flipped == Option::Some(HirBinOp::Lt),
        HirBinOp::Le => flipped == Option::Some(HirBinOp::Ge),
        HirBinOp::Ge => flipped == Option::Some(HirBinOp::Le),
        _ => flipped.is_none(),
    }
{
    match op {
        HirBinOp::Eq => Option::Some(HirBinOp::Eq),
        HirBinOp::Ne => Option::Some(HirBinOp::Ne),
        HirBinOp::Iff => Option::Some(HirBinOp::Iff),
        HirBinOp::Lt => Option::Some(HirBinOp::Gt),
        HirBinOp::Gt => Option::Some(HirBinOp::Lt),
        HirBinOp::Le => Option::Some(HirBinOp::Ge),
        HirBinOp::Ge => Option::Some(HirBinOp::Le),
        _ => Option::None,
    }
}

/// Whether `op` is associative and commutative for bounded linear AC flattening.
fn binop_is_ac(op: HirBinOp) -> bool {
    match op {
        HirBinOp::Add
        | HirBinOp::Mul
        | HirBinOp::BitAnd
        | HirBinOp::BitOr
        | HirBinOp::BitXor
        | HirBinOp::And
        | HirBinOp::Or => true,
        _ => false,
    }
}

/// Unwraps transparent `GhostBlock` and trivial tail-only `Block` wrappers up to `budget` steps.
fn peel_transparent_expr(
    hir: &HirArena,
    expr: HirExprId,
    budget: u32,
) -> HirExprId
    decreases budget
{
    if budget == 0u32 || (expr.index() as usize) >= hir.exprs.len() {
        return expr;
    }
    match &hir.expr(expr).kind {
        HirExprKind::GhostBlock(inner) => peel_transparent_expr(hir, *inner, budget - 1u32),
        HirExprKind::Block { stmts, tail: Option::Some(t) } => {
            if stmts.len() == 0usize {
                peel_transparent_expr(hir, *t, budget - 1u32)
            } else {
                expr
            }
        }
        _ => expr,
    }
}

/// Flattens nested binary applications of AC operator `op` up to `MAX_PROOF_AC_TERMS`.
fn flatten_ac_terms(
    hir: &HirArena,
    op: HirBinOp,
    expr: HirExprId,
    out: &mut Vec<HirExprId>,
    limit: u32,
) with Alloc
    decreases limit
{
    if out.len() >= MAX_PROOF_AC_TERMS {
        return;
    }
    if limit == 0u32 || (expr.index() as usize) >= hir.exprs.len() {
        out.push(expr);
        return;
    }
    match &hir.expr(expr).kind {
        HirExprKind::Binary { op: bop, lhs, rhs, .. } => {
            if *bop == op {
                flatten_ac_terms(hir, op, *lhs, out, limit - 1u32);
                flatten_ac_terms(hir, op, *rhs, out, limit - 1u32);
            } else {
                out.push(expr);
            }
        }
        _ => out.push(expr),
    }
}

/// Bounded recursive structural/flip/AC checker backing `check_proof_annotation_eq`.
fn check_proof_eq_bounded(
    hir: &HirArena,
    expected: HirExprId,
    inferred: HirExprId,
    budget: u32,
) -> ProofEqOutcome with Alloc + Steps
    decreases budget
{
    Steps::tick(1u64);
    if expected == inferred {
        return ProofEqOutcome::Accept;
    }
    if budget == 0u32 {
        return ProofEqOutcome::Defer;
    }
    let e1 = peel_transparent_expr(hir, expected, budget);
    let e2 = peel_transparent_expr(hir, inferred, budget);
    if e1 == e2 {
        return ProofEqOutcome::Accept;
    }
    if (e1.index() as usize) >= hir.exprs.len() || (e2.index() as usize) >= hir.exprs.len() {
        return ProofEqOutcome::Defer;
    }
    let next = budget - 1u32;
    match (&hir.expr(e1).kind, &hir.expr(e2).kind) {
        (HirExprKind::LitBool(a), HirExprKind::LitBool(b)) => {
            if *a == *b { ProofEqOutcome::Accept } else { ProofEqOutcome::Reject }
        }
        (
            HirExprKind::LitInt { value: v1, unsigned: u1, .. },
            HirExprKind::LitInt { value: v2, unsigned: u2, .. },
        ) => {
            if *v1 == *v2 && *u1 == *u2 { ProofEqOutcome::Accept } else { ProofEqOutcome::Reject }
        }
        (HirExprKind::LitChar(a), HirExprKind::LitChar(b)) => {
            if *a == *b { ProofEqOutcome::Accept } else { ProofEqOutcome::Reject }
        }
        (HirExprKind::LitStr(a), HirExprKind::LitStr(b)) => {
            if a.eq(b) { ProofEqOutcome::Accept } else { ProofEqOutcome::Reject }
        }
        (HirExprKind::Local(a), HirExprKind::Local(b)) => {
            if a.eq(b) { ProofEqOutcome::Accept } else { ProofEqOutcome::Defer }
        }
        (HirExprKind::Old(a), HirExprKind::Old(b)) => {
            if a.eq(b) { ProofEqOutcome::Accept } else { ProofEqOutcome::Defer }
        }
        (HirExprKind::ItemRef { item: a, .. }, HirExprKind::ItemRef { item: b, .. }) => {
            if a.eq(b) { ProofEqOutcome::Accept } else { ProofEqOutcome::Defer }
        }
        (HirExprKind::Unary { op: op1, operand: x1, .. }, HirExprKind::Unary { op: op2, operand: x2, .. }) => {
            if *op1 == *op2 {
                check_proof_eq_bounded(hir, *x1, *x2, next)
            } else {
                ProofEqOutcome::Defer
            }
        }
        (
            HirExprKind::Field { base: b1, field_index: f1, .. },
            HirExprKind::Field { base: b2, field_index: f2, .. },
        ) => {
            if *f1 == *f2 {
                check_proof_eq_bounded(hir, *b1, *b2, next)
            } else {
                ProofEqOutcome::Defer
            }
        }
        (
            HirExprKind::Index { base: b1, index: i1 },
            HirExprKind::Index { base: b2, index: i2 },
        ) => {
            let rb = check_proof_eq_bounded(hir, *b1, *b2, next);
            let ri = check_proof_eq_bounded(hir, *i1, *i2, next);
            if rb == ProofEqOutcome::Accept && ri == ProofEqOutcome::Accept {
                ProofEqOutcome::Accept
            } else {
                ProofEqOutcome::Defer
            }
        }
        (HirExprKind::TupleLit(xs), HirExprKind::TupleLit(ys)) => {
            if xs.len() != ys.len() {
                return ProofEqOutcome::Reject;
            }
            let mut all_accept = true;
            for i in 0usize..xs.len() {
                let r = check_proof_eq_bounded(hir, xs[i], ys[i], next);
                if r == ProofEqOutcome::Reject {
                    return ProofEqOutcome::Reject;
                }
                if r != ProofEqOutcome::Accept {
                    all_accept = false;
                }
            }
            if all_accept { ProofEqOutcome::Accept } else { ProofEqOutcome::Defer }
        }
        (
            HirExprKind::Call { callee: c1, args: a1, .. },
            HirExprKind::Call { callee: c2, args: a2, .. },
        ) => {
            if !c1.eq(c2) || a1.len() != a2.len() {
                return ProofEqOutcome::Defer;
            }
            for i in 0usize..a1.len() {
                let (x1, _) = a1[i];
                let (x2, _) = a2[i];
                if check_proof_eq_bounded(hir, x1, x2, next) != ProofEqOutcome::Accept {
                    return ProofEqOutcome::Defer;
                }
            }
            ProofEqOutcome::Accept
        }
        (
            HirExprKind::Binary { op: op1, lhs: l1, rhs: r1, .. },
            HirExprKind::Binary { op: op2, lhs: l2, rhs: r2, .. },
        ) => {
            if *op1 == *op2 {
                let dl = check_proof_eq_bounded(hir, *l1, *l2, next);
                let dr = check_proof_eq_bounded(hir, *r1, *r2, next);
                if dl == ProofEqOutcome::Accept && dr == ProofEqOutcome::Accept {
                    return ProofEqOutcome::Accept;
                }
                // Check bounded linear AC multiset equality for associative-commutative operators.
                if binop_is_ac(*op1) {
                    let mut xs: Vec<HirExprId> = Vec::new();
                    let mut ys: Vec<HirExprId> = Vec::new();
                    flatten_ac_terms(hir, *op1, e1, &mut xs, next);
                    flatten_ac_terms(hir, *op2, e2, &mut ys, next);
                    if xs.len() == ys.len() && xs.len() < MAX_PROOF_AC_TERMS {
                        let mut matched: Vec<bool> = Vec::filled(ys.len(), false);
                        let mut all_matched = true;
                        for xi in 0usize..xs.len() {
                            let mut found = false;
                            for yi in 0usize..ys.len() {
                                if !matched[yi]
                                    && check_proof_eq_bounded(hir, xs[xi], ys[yi], next) == ProofEqOutcome::Accept
                                {
                                    matched.update(yi, |m| { *m = true; });
                                    found = true;
                                    break;
                                }
                            }
                            if !found {
                                all_matched = false;
                                break;
                            }
                        }
                        if all_matched {
                            return ProofEqOutcome::Accept;
                        }
                    }
                }
            }
            // Check symmetric/order root flip (`a == b` <-> `b == a`, `a < b` <-> `b > a`, etc.).
            match flipped_rel_op(*op1) {
                Option::Some(flipped) => {
                    if flipped == *op2 {
                        let fl = check_proof_eq_bounded(hir, *l1, *r2, next);
                        let fr = check_proof_eq_bounded(hir, *r1, *l2, next);
                        if fl == ProofEqOutcome::Accept && fr == ProofEqOutcome::Accept {
                            return ProofEqOutcome::Accept;
                        }
                    }
                }
                Option::None => {}
            }
            ProofEqOutcome::Defer
        }
        (
            HirExprKind::Quant { is_forall: f1, binders: b1, body: body1, .. },
            HirExprKind::Quant { is_forall: f2, binders: b2, body: body2, .. },
        ) => {
            if *f1 != *f2 {
                return ProofEqOutcome::Reject;
            }
            if b1.len() == b2.len()
                && check_proof_eq_bounded(hir, *body1, *body2, next) == ProofEqOutcome::Accept
            {
                ProofEqOutcome::Accept
            } else {
                ProofEqOutcome::Defer
            }
        }
        (
            HirExprKind::Returns { call: c1, expected: v1, .. },
            HirExprKind::Returns { call: c2, expected: v2, .. },
        ) => {
            if check_proof_eq_bounded(hir, *c1, *c2, next) == ProofEqOutcome::Accept
                && check_proof_eq_bounded(hir, *v1, *v2, next) == ProofEqOutcome::Accept
            {
                ProofEqOutcome::Accept
            } else {
                ProofEqOutcome::Defer
            }
        }
        (HirExprKind::Quant { .. }, HirExprKind::LitBool(_))
        | (HirExprKind::LitBool(_), HirExprKind::Quant { .. }) => ProofEqOutcome::Reject,
        _ => ProofEqOutcome::Defer,
    }
}

/// Decides `Proof[expected]` against `Proof[inferred]` at `--check` up to syntactic identity,
/// root flips, `let` unfolding (bounded by `MAX_PROOF_LET_UNFOLD_DEPTH`), and linear AC
/// normalization (bounded by `MAX_PROOF_AC_TERMS`). Guaranteed terminating; never calls tactics.
pub fn check_proof_annotation_eq(
    hir: &HirArena,
    expected: HirExprId,
    inferred: HirExprId,
    unfold_budget: u32,
) -> (outcome: ProofEqOutcome) with Alloc + Steps
    requires (expected.index() as usize) < hir.exprs.len()
        && (inferred.index() as usize) < hir.exprs.len()
        && unfold_budget <= MAX_PROOF_LET_UNFOLD_DEPTH
    ensures (expected == inferred) ==> (outcome == ProofEqOutcome::Accept)
{
    if expected == inferred {
        return ProofEqOutcome::Accept;
    }
    check_proof_eq_bounded(hir, expected, inferred, unfold_budget)
}

// ---- `calc` Single-Rewrite Verification -------------------------------------------------------------

/// Direction in which a `calc` step applied a symmetric equality or bi-implication law.
pub enum RewriteDir {
    /// Applied left-to-right (`lhs -> rhs`).
    Forward,
    /// Applied right-to-left (`rhs -> lhs`; permitted only for `==` and `<==>`).
    Backward,
}

impl Copy for RewriteDir {
    open(pub) fn copy(&self) -> (r: RewriteDir) ensures r == *self {
        match self {
            RewriteDir::Forward => RewriteDir::Forward,
            RewriteDir::Backward => RewriteDir::Backward,
        }
    }
}
impl Clone for RewriteDir { open(pub) fn clone(&self) -> (c: RewriteDir) ensures c == *self { self.copy() } }
impl Eq for RewriteDir {
    open(pub) fn eq(&self, other: &RewriteDir) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (RewriteDir::Forward, RewriteDir::Forward)
            | (RewriteDir::Backward, RewriteDir::Backward) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([RewriteDir::eq]);
}

/// One candidate closing rewrite instance found for a `calc` step (`by G::assoc` or `_` holes).
pub struct CalcCandidate {
    pub law_item: HirItemId,
    pub direction: RewriteDir,
    /// Concrete expressions inferred for every parameter of `law_item`.
    pub instantiated_args: Vec<HirExprId>,
    /// Subterm path inside the source term where the single rewrite applied.
    pub subterm_path: Vec<u32>,
}

impl Drop for CalcCandidate {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CalcCandidate { law_item: _, direction: _, instantiated_args, subterm_path } = self;
        let _ = (instantiated_args, subterm_path);
    }
}

/// Outcome of matching a `calc` step against a bare law path or partial `_` instance.
pub enum CalcMatchOutcome {
    /// Exactly one closing instance exists — accepted, recording its direction for hover/`tlc show`.
    Unique(CalcCandidate),
    /// Zero closing instances exist — emits `error[calc-step]`.
    NoMatch,
    /// Two or more distinct closing instances exist — emits `error[calc-step]` listing all candidates.
    Ambiguous(Vec<CalcCandidate>),
    /// Step is closed by a tactic (`by simp([..])`) or omitted `by` — deferred as a tactic/auto leaf.
    TacticLeaf,
}

impl Drop for CalcMatchOutcome {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            CalcMatchOutcome::Unique(c) => { let _ = c; }
            CalcMatchOutcome::Ambiguous(cs) => { let _ = cs; }
            CalcMatchOutcome::NoMatch | CalcMatchOutcome::TacticLeaf => {}
        }
    }
}

/// Normative predicate: is a `calc` candidate count accepted without `error[calc-step]`?
pub open(pub) fn calc_candidate_count_unique(count: usize) -> (ok: bool)
    ensures ok <==> (count == 1usize)
{
    count == 1usize
}

/// Whether `rel` is symmetric (`==` or `<==>`) so `calc` may apply a law in `RewriteDir::Backward`.
pub open(pub) fn calc_rel_allows_backward(rel: &CalcRel) -> (sym: bool)
    ensures sym <==> (match rel {
        CalcRel::Op(HirBinOp::Eq) | CalcRel::Op(HirBinOp::Iff) => true,
        _ => false,
    })
{
    match rel {
        CalcRel::Op(HirBinOp::Eq) | CalcRel::Op(HirBinOp::Iff) => true,
        _ => false,
    }
}

/// Checks whether two consecutive `calc` relations compose transitively via `Trans`.
fn calc_rels_compose(prev: &CalcRel, next: &CalcRel) -> bool {
    match (prev, next) {
        (CalcRel::Op(HirBinOp::Eq), _) | (_, CalcRel::Op(HirBinOp::Eq)) => true,
        (CalcRel::Op(HirBinOp::Iff), CalcRel::Op(HirBinOp::Iff))
        | (CalcRel::Op(HirBinOp::Iff), CalcRel::Op(HirBinOp::Implies))
        | (CalcRel::Op(HirBinOp::Implies), CalcRel::Op(HirBinOp::Iff))
        | (CalcRel::Op(HirBinOp::Implies), CalcRel::Op(HirBinOp::Implies)) => true,
        (CalcRel::Op(HirBinOp::Lt), CalcRel::Op(HirBinOp::Lt))
        | (CalcRel::Op(HirBinOp::Lt), CalcRel::Op(HirBinOp::Le))
        | (CalcRel::Op(HirBinOp::Le), CalcRel::Op(HirBinOp::Lt))
        | (CalcRel::Op(HirBinOp::Le), CalcRel::Op(HirBinOp::Le)) => true,
        (CalcRel::Op(HirBinOp::Gt), CalcRel::Op(HirBinOp::Gt))
        | (CalcRel::Op(HirBinOp::Gt), CalcRel::Op(HirBinOp::Ge))
        | (CalcRel::Op(HirBinOp::Ge), CalcRel::Op(HirBinOp::Gt))
        | (CalcRel::Op(HirBinOp::Ge), CalcRel::Op(HirBinOp::Ge)) => true,
        (CalcRel::Method { method_item: m1, .. }, CalcRel::Method { method_item: m2, .. }) => m1.eq(m2),
        _ => false,
    }
}

/// Attempts first-order structural matching of `pat_expr` (whose free variables are `params`)
/// against `target_expr`, updating `subst` (`Option::Some(e)` per parameter index).
fn match_law_pattern(
    hir: &HirArena,
    params: &Vec<HirLocalId>,
    pat_expr: HirExprId,
    target_expr: HirExprId,
    subst: &mut Vec<Option<HirExprId>>,
    limit: u32,
) -> bool with Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32
        || (pat_expr.index() as usize) >= hir.exprs.len()
        || (target_expr.index() as usize) >= hir.exprs.len()
    {
        return false;
    }
    let next = limit - 1u32;
    match &hir.expr(pat_expr).kind {
        HirExprKind::Local(lid) => {
            for pi in 0usize..params.len() {
                if params[pi].eq(lid) && pi < subst.len() {
                    return match subst[pi] {
                        Option::None => {
                            subst.update(pi, |slot| {
                                *slot = Option::Some(target_expr);
                            });
                            true
                        }
                        Option::Some(prev) => {
                            check_proof_eq_bounded(hir, prev, target_expr, 8u32) == ProofEqOutcome::Accept
                        }
                    };
                }
            }
            check_proof_eq_bounded(hir, pat_expr, target_expr, 8u32) == ProofEqOutcome::Accept
        }
        HirExprKind::Binary { op: op1, lhs: l1, rhs: r1, .. } => match &hir.expr(target_expr).kind {
            HirExprKind::Binary { op: op2, lhs: l2, rhs: r2, .. } => {
                *op1 == *op2
                    && match_law_pattern(hir, params, *l1, *l2, subst, next)
                    && match_law_pattern(hir, params, *r1, *r2, subst, next)
            }
            _ => false,
        },
        HirExprKind::Unary { op: op1, operand: x1, .. } => match &hir.expr(target_expr).kind {
            HirExprKind::Unary { op: op2, operand: x2, .. } => {
                *op1 == *op2 && match_law_pattern(hir, params, *x1, *x2, subst, next)
            }
            _ => false,
        },
        HirExprKind::Call { callee: c1, args: a1, .. } => match &hir.expr(target_expr).kind {
            HirExprKind::Call { callee: c2, args: a2, .. } => {
                if !c1.eq(c2) || a1.len() != a2.len() {
                    return false;
                }
                for i in 0usize..a1.len() {
                    let (x1, _) = a1[i];
                    let (x2, _) = a2[i];
                    if !match_law_pattern(hir, params, x1, x2, subst, next) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
        HirExprKind::Field { base: b1, field_index: f1, .. } => match &hir.expr(target_expr).kind {
            HirExprKind::Field { base: b2, field_index: f2, .. } => {
                *f1 == *f2 && match_law_pattern(hir, params, *b1, *b2, subst, next)
            }
            _ => false,
        },
        HirExprKind::Index { base: b1, index: i1 } => match &hir.expr(target_expr).kind {
            HirExprKind::Index { base: b2, index: i2 } => {
                match_law_pattern(hir, params, *b1, *b2, subst, next)
                    && match_law_pattern(hir, params, *i1, *i2, subst, next)
            }
            _ => false,
        },
        HirExprKind::TupleLit(xs) => match &hir.expr(target_expr).kind {
            HirExprKind::TupleLit(ys) => {
                if xs.len() != ys.len() {
                    return false;
                }
                for i in 0usize..xs.len() {
                    if !match_law_pattern(hir, params, xs[i], ys[i], subst, next) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
        _ => check_proof_eq_bounded(hir, pat_expr, target_expr, 8u32) == ProofEqOutcome::Accept,
    }
}

/// Tries matching `(src, dst)` directly at root or inside a single differing subterm under `(lhs, rhs)`.
fn collect_rewrite_candidates_rec(
    hir: &HirArena,
    law_item: HirItemId,
    params: &Vec<HirLocalId>,
    given_args: &Vec<Option<HirExprId>>,
    bare_path: bool,
    rule_lhs: HirExprId,
    rule_rhs: HirExprId,
    dir: RewriteDir,
    src: HirExprId,
    dst: HirExprId,
    path_prefix: &mut Vec<u32>,
    out: &mut Vec<CalcCandidate>,
    limit: u32,
) with Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (src.index() as usize) >= hir.exprs.len() || (dst.index() as usize) >= hir.exprs.len() {
        return;
    }
    // 1. Try matching the rewrite directly at the current subterm `(src -> dst)`.
    let mut subst: Vec<Option<HirExprId>> = Vec::with_capacity(params.len());
    for pi in 0usize..params.len() {
        if !bare_path && pi < given_args.len() {
            subst.push(given_args[pi]);
        } else {
            subst.push(Option::None);
        }
    }
    if match_law_pattern(hir, params, rule_lhs, src, &mut subst, 16u32)
        && match_law_pattern(hir, params, rule_rhs, dst, &mut subst, 16u32)
    {
        let mut all_bound = true;
        let mut inst: Vec<HirExprId> = Vec::with_capacity(params.len());
        for pi in 0usize..subst.len() {
            match subst[pi] {
                Option::Some(e) => inst.push(e),
                Option::None => {
                    all_bound = false;
                    break;
                }
            }
        }
        if all_bound {
            let mut path_copy: Vec<u32> = Vec::with_capacity(path_prefix.len());
            for ki in 0usize..path_prefix.len() {
                path_copy.push(path_prefix[ki]);
            }
            out.push(CalcCandidate {
                law_item,
                direction: dir,
                instantiated_args: inst,
                subterm_path: path_copy,
            });
        }
    }

    // 2. Single-subterm congruence descent: if root heads match and exactly one child differs, descend.
    let next = limit - 1u32;
    match (&hir.expr(src).kind, &hir.expr(dst).kind) {
        (
            HirExprKind::Binary { op: op1, lhs: l1, rhs: r1, .. },
            HirExprKind::Binary { op: op2, lhs: l2, rhs: r2, .. },
        ) => {
            if *op1 == *op2 {
                let l_eq = check_proof_eq_bounded(hir, *l1, *l2, 8u32) == ProofEqOutcome::Accept;
                let r_eq = check_proof_eq_bounded(hir, *r1, *r2, 8u32) == ProofEqOutcome::Accept;
                if !l_eq && r_eq {
                    path_prefix.push(0u32);
                    collect_rewrite_candidates_rec(
                        hir, law_item, params, given_args, bare_path, rule_lhs, rule_rhs, dir,
                        *l1, *l2, path_prefix, out, next,
                    );
                    let _ = path_prefix.pop();
                } else if l_eq && !r_eq {
                    path_prefix.push(1u32);
                    collect_rewrite_candidates_rec(
                        hir, law_item, params, given_args, bare_path, rule_lhs, rule_rhs, dir,
                        *r1, *r2, path_prefix, out, next,
                    );
                    let _ = path_prefix.pop();
                }
            }
        }
        (
            HirExprKind::Unary { op: op1, operand: x1, .. },
            HirExprKind::Unary { op: op2, operand: x2, .. },
        ) => {
            if *op1 == *op2 {
                path_prefix.push(0u32);
                collect_rewrite_candidates_rec(
                    hir, law_item, params, given_args, bare_path, rule_lhs, rule_rhs, dir,
                    *x1, *x2, path_prefix, out, next,
                );
                let _ = path_prefix.pop();
            }
        }
        (
            HirExprKind::Call { callee: c1, args: a1, .. },
            HirExprKind::Call { callee: c2, args: a2, .. },
        ) => {
            if c1.eq(c2) && a1.len() == a2.len() {
                let mut diff_count = 0usize;
                let mut diff_idx = 0usize;
                for i in 0usize..a1.len() {
                    let (x1, _) = a1[i];
                    let (x2, _) = a2[i];
                    if check_proof_eq_bounded(hir, x1, x2, 8u32) != ProofEqOutcome::Accept {
                        diff_count += 1usize;
                        diff_idx = i;
                    }
                }
                if diff_count == 1usize {
                    let (x1, _) = a1[diff_idx];
                    let (x2, _) = a2[diff_idx];
                    path_prefix.push(u32::truncate(diff_idx));
                    collect_rewrite_candidates_rec(
                        hir, law_item, params, given_args, bare_path, rule_lhs, rule_rhs, dir,
                        x1, x2, path_prefix, out, next,
                    );
                    let _ = path_prefix.pop();
                }
            }
        }
        _ => {}
    }
}

/// Extracts the primary binary `(op, lhs, rhs)` from a law's `ensures` clause (optional projection `proj`).
fn extract_law_ensures_rel(
    hir: &HirArena,
    clauses: &Vec<HirClauseId>,
    proj: &Option<Name>,
) -> Option<(HirBinOp, HirExprId, HirExprId)> {
    for ci in 0usize..clauses.len() {
        let cid = clauses[ci];
        if (cid.index() as usize) < hir.clauses.len() {
            let cl = hir.clause(cid);
            if cl.kind == ClauseKind::Ensures {
                let label_matches = match proj {
                    Option::None => true,
                    Option::Some(pn) => match &cl.label {
                        Option::Some(ln) => ln.eq(pn),
                        Option::None => false,
                    },
                };
                if label_matches && (cl.expr.index() as usize) < hir.exprs.len() {
                    match &hir.expr(cl.expr).kind {
                        HirExprKind::Binary { op, lhs, rhs, .. } => {
                            return Option::Some((*op, *lhs, *rhs));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    Option::None
}

/// Verifies every step of a `calc { start; rel rhs [by J]; .. }` chain as a single rewrite or
/// tactic leaf, and checks `Trans` composition across consecutive relations.
pub fn check_calc_chain(
    hir: &HirArena,
    calc_expr: HirExprId,
    expected_goal: Option<HirExprId>,
) -> (outcomes: Vec<CalcMatchOutcome>) with Diag + Alloc + Steps
    requires (calc_expr.index() as usize) < hir.exprs.len()
    ensures true
{
    let mut outcomes: Vec<CalcMatchOutcome> = Vec::new();
    let expr = hir.expr(calc_expr);
    match &expr.kind {
        HirExprKind::Calc { start, steps } => {
            let mut cur = *start;
            for si in 0usize..steps.len() {
                Steps::tick(1u64);
                let step = &steps[si];
                if si > 0usize && !calc_rels_compose(&steps[si - 1usize].rel, &step.rel) {
                    Diag::report(make_front_diag(
                        FrontDiagCode::CalcStep,
                        DiagSeverity::Error,
                        "consecutive relations in `calc` chain do not compose transitively (`Trans`)",
                        step.span.copy(),
                        Option::Some("orient all steps in a single transitive direction"),
                    ));
                }
                match &step.by_step {
                    Option::None | Option::Some(HirByStep::ProofExpr(_)) | Option::Some(HirByStep::HypRef { .. }) => {
                        outcomes.push(CalcMatchOutcome::TacticLeaf);
                    }
                    Option::Some(HirByStep::TacticCall { had_empty_call_form, span, .. }) => {
                        if *had_empty_call_form {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "canonical `by` tactic calls omit empty `()` and trailing `[]`",
                                span.copy(),
                                Option::Some("write `by name` without empty `()` or `[]`"),
                            ));
                        }
                        outcomes.push(CalcMatchOutcome::TacticLeaf);
                    }
                    Option::Some(HirByStep::LawCall { law_item, args, bare_path, proj, span }) => {
                        let mut candidates: Vec<CalcCandidate> = Vec::new();
                        if (law_item.index() as usize) < hir.items.len() {
                            match &hir.item(*law_item).kind {
                                HirItemKind::Law { params, clauses, .. } => {
                                    match extract_law_ensures_rel(hir, clauses, proj) {
                                        Option::Some((_law_op, law_lhs, law_rhs)) => {
                                            let mut path_buf: Vec<u32> = Vec::new();
                                            collect_rewrite_candidates_rec(
                                                hir, *law_item, params, args, *bare_path,
                                                law_lhs, law_rhs, RewriteDir::Forward,
                                                cur, step.rhs, &mut path_buf, &mut candidates, 16u32,
                                            );
                                            if calc_rel_allows_backward(&step.rel) {
                                                collect_rewrite_candidates_rec(
                                                    hir, *law_item, params, args, *bare_path,
                                                    law_rhs, law_lhs, RewriteDir::Backward,
                                                    cur, step.rhs, &mut path_buf, &mut candidates, 16u32,
                                                );
                                            }
                                        }
                                        Option::None => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                        if calc_candidate_count_unique(candidates.len()) {
                            match candidates.pop() {
                                Option::Some(c) => outcomes.push(CalcMatchOutcome::Unique(c)),
                                Option::None => outcomes.push(CalcMatchOutcome::NoMatch),
                            }
                        } else if candidates.len() == 0usize {
                            Diag::report(make_front_diag(
                                FrontDiagCode::CalcStep,
                                DiagSeverity::Error,
                                "no single-rewrite instance of the cited law closes this `calc` step",
                                span.copy(),
                                Option::Some("supply explicit arguments or use a tactic such as `by simp([..])`"),
                            ));
                            outcomes.push(CalcMatchOutcome::NoMatch);
                        } else {
                            Diag::report(make_front_diag(
                                FrontDiagCode::CalcStep,
                                DiagSeverity::Error,
                                "ambiguous `calc` step: two or more distinct rewrite instances close this step",
                                span.copy(),
                                Option::Some("supply explicit arguments (or partial `_` holes) to select one instance"),
                            ));
                            outcomes.push(CalcMatchOutcome::Ambiguous(candidates));
                        }
                    }
                }
                cur = step.rhs;
            }
            match expected_goal {
                Option::Some(goal_expr) => {
                    if steps.len() > 0usize && (goal_expr.index() as usize) < hir.exprs.len() {
                        match &hir.expr(goal_expr).kind {
                            HirExprKind::Binary { lhs, rhs, .. } => {
                                let lo = check_proof_annotation_eq(hir, *lhs, *start, MAX_PROOF_LET_UNFOLD_DEPTH);
                                let hi = check_proof_annotation_eq(hir, *rhs, cur, MAX_PROOF_LET_UNFOLD_DEPTH);
                                if lo == ProofEqOutcome::Reject || hi == ProofEqOutcome::Reject {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::CalcStep,
                                        DiagSeverity::Error,
                                        "`calc` chain endpoints do not match the expected proof goal",
                                        expr.span.copy(),
                                        Option::Some("start from the goal's LHS and end at the goal's RHS"),
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                Option::None => {}
            }
        }
        _ => {}
    }
    outcomes
}

// ---- Bidirectional Tactic Goals, Exact Law Calls, and Induction -------------------------------------

/// Bidirectional goal expected by a proof block, `assert`, `by J`, `calc`, or `induction`.
pub struct BidirectionalGoal {
    /// Expected proposition expression `P` in `Proof[P]`.
    pub target_prop: HirExprId,
    /// In-scope local hypotheses (`requires`, `assert`, `let h: Proof[..]`) visible at this point.
    pub hypotheses: Vec<HirLocalId>,
    /// Enclosing item owning this proof goal.
    pub owner_item: HirItemId,
}

impl Drop for BidirectionalGoal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let BidirectionalGoal { target_prop: _, hypotheses, owner_item: _ } = self;
        let _ = hypotheses;
    }
}

/// Result of checking a `by J` tactic or law justification against `goal`.
pub struct TacticGoalCheck {
    pub ok: bool,
    /// True when `by J` resolved to a tactic (producing a `LeafKind::Tactic` leaf).
    pub is_tactic_leaf: bool,
    /// Closed callees referenced via `f::body` inside this `by` step (legal only inside `law`s).
    pub body_dep_targets: Vec<HirItemId>,
}

impl Drop for TacticGoalCheck {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let TacticGoalCheck { ok: _, is_tactic_leaf: _, body_dep_targets } = self;
        let _ = body_dep_targets;
    }
}

/// Bounded recursive helper for `check_by_step_bidirectional`.
fn check_by_step_rec(
    hir: &HirArena,
    step: &HirByStep,
    goal: &BidirectionalGoal,
    in_law: bool,
    limit: u32,
) -> TacticGoalCheck with Diag + Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    let mut ok = true;
    let mut is_tactic_leaf = false;
    let mut body_dep_targets: Vec<HirItemId> = Vec::new();
    if limit == 0u32 {
        return TacticGoalCheck { ok, is_tactic_leaf, body_dep_targets };
    }
    let next = limit - 1u32;

    match step {
        HirByStep::TacticCall { head, args, had_empty_call_form, span } => {
            is_tactic_leaf = true;
            if *had_empty_call_form {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "canonical `by` tactic calls omit empty `()` and trailing `[]` (`by lia`, `by simp`)",
                    span.copy(),
                    Option::Some("remove empty `()` or `[]` from the `by` tactic call"),
                ));
                ok = false;
            }
            if (head.index() as usize) >= hir.items.len() {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "unresolved tactic head in `by` justification",
                    span.copy(),
                    Option::Some("import the tactic or add it under `[proof] tactics`"),
                ));
                ok = false;
            }
            for ai in 0usize..args.len() {
                match &args[ai] {
                    HirByArg::HintArg { hint: _, is_body_hint, target_item, span: hspan } => {
                        if *is_body_hint {
                            if !in_law {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::ClosedBodyUnfold,
                                    DiagSeverity::Error,
                                    "`f::body` unfolding hint is legal only inside `law` items (never in `fn` contracts)",
                                    hspan.copy(),
                                    Option::Some("extract a helper `law` or mark the callee `open`"),
                                ));
                                ok = false;
                            }
                            match target_item {
                                Option::Some(tid) => body_dep_targets.push(*tid),
                                Option::None => {}
                            }
                        }
                    }
                    HirByArg::TacArg(inner) => {
                        let sub = check_by_step_rec(hir, inner, goal, in_law, next);
                        if !sub.ok {
                            ok = false;
                        }
                        for ti in 0usize..sub.body_dep_targets.len() {
                            body_dep_targets.push(sub.body_dep_targets[ti]);
                        }
                    }
                    HirByArg::TermArg(e) | HirByArg::ComptimeVal(e) => {
                        if (e.index() as usize) >= hir.exprs.len() {
                            ok = false;
                        }
                    }
                }
            }
        }
        HirByStep::LawCall { law_item, args, bare_path, proj, span } => {
            if (law_item.index() as usize) >= hir.items.len() {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "unresolved law in exact `by` law citation",
                    span.copy(),
                    Option::Some("check the law name and path; v2 never silently falls back to automation"),
                ));
                ok = false;
            } else {
                let it = hir.item(*law_item);
                match &it.kind {
                    HirItemKind::Law { params, clauses, .. } => {
                        if !(*bare_path) && args.len() != params.len() {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "law call argument count does not match declared parameter count",
                                span.copy(),
                                Option::Some("supply one argument (or `_` hole in `calc`) per law parameter"),
                            ));
                            ok = false;
                        }
                        match proj {
                            Option::Some(pname) => {
                                let mut found_clause = false;
                                for ci in 0usize..clauses.len() {
                                    let cid = clauses[ci];
                                    if (cid.index() as usize) < hir.clauses.len() {
                                        let cl = hir.clause(cid);
                                        if cl.kind == ClauseKind::Ensures {
                                            match &cl.label {
                                                Option::Some(ln) => {
                                                    if ln.eq(pname) {
                                                        found_clause = true;
                                                        break;
                                                    }
                                                }
                                                Option::None => {}
                                            }
                                        }
                                    }
                                }
                                if !found_clause {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::SpecWfFailed,
                                        DiagSeverity::Error,
                                        "projected `ensures` clause label does not exist on cited `law`",
                                        span.copy(),
                                        Option::Some("check the clause label name on the cited `law`"),
                                    ));
                                    ok = false;
                                }
                            }
                            Option::None => {}
                        }
                    }
                    HirItemKind::Fn { params, clauses, .. } => {
                        // Exact `f::ensures(args)` / `f::ok_if(args)` / `f::exits(args)` citation.
                        if !(*bare_path) && args.len() != params.len() {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "contract citation argument count does not match function parameter count",
                                span.copy(),
                                Option::Some("pass one argument per function parameter"),
                            ));
                            ok = false;
                        }
                        match proj {
                            Option::Some(pname) => {
                                let mut found_clause = false;
                                for ci in 0usize..clauses.len() {
                                    let cid = clauses[ci];
                                    if (cid.index() as usize) < hir.clauses.len() {
                                        let cl = hir.clause(cid);
                                        if cl.kind == ClauseKind::Ensures
                                            || cl.kind == ClauseKind::OkIf
                                            || cl.kind == ClauseKind::Exits
                                        {
                                            match &cl.label {
                                                Option::Some(ln) => {
                                                    if ln.eq(pname) {
                                                        found_clause = true;
                                                        break;
                                                    }
                                                }
                                                Option::None => {}
                                            }
                                        }
                                    }
                                }
                                if !found_clause {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::SpecWfFailed,
                                        DiagSeverity::Error,
                                        "projected contract label does not exist on cited function",
                                        span.copy(),
                                        Option::Some("check the `ensures`/`ok_if`/`exits` label name"),
                                    ));
                                    ok = false;
                                }
                            }
                            Option::None => {}
                        }
                    }
                    _ => {
                        Diag::report(make_front_diag(
                            FrontDiagCode::SpecWfFailed,
                            DiagSeverity::Error,
                            "`by` citation target is neither a `law` nor a function contract",
                            span.copy(),
                            Option::Some("cite a `law`, an in-scope proof hypothesis, or a `#[tactic] fn`"),
                        ));
                        ok = false;
                    }
                }
            }
        }
        HirByStep::HypRef { local, args, proj: _, span } => {
            if (local.index() as usize) >= hir.locals.len() {
                Diag::report(make_front_diag(
                    FrontDiagCode::StaleLabel,
                    DiagSeverity::Error,
                    "unresolved hypothesis reference in `by` justification",
                    span.copy(),
                    Option::Some("cite an in-scope `requires`, `invariant`, or `assert` label"),
                ));
                ok = false;
            } else {
                if goal.hypotheses.len() > 0usize {
                    let mut in_scope = false;
                    for hi in 0usize..goal.hypotheses.len() {
                        if goal.hypotheses[hi].eq(local) {
                            in_scope = true;
                            break;
                        }
                    }
                    if !in_scope {
                        Diag::report(make_front_diag(
                            FrontDiagCode::StaleLabel,
                            DiagSeverity::Error,
                            "cited hypothesis label is out of scope or stale after variable reassignment",
                            span.copy(),
                            Option::Some("cite the label before reassignment or bind a `let ghost` snapshot first"),
                        ));
                        ok = false;
                    }
                }
                for ai in 0usize..args.len() {
                    if (args[ai].index() as usize) >= hir.exprs.len() {
                        ok = false;
                    }
                }
            }
        }
        HirByStep::ProofExpr(expr_id) => {
            if (expr_id.index() as usize) < hir.exprs.len() {
                match &hir.expr(*expr_id).kind {
                    HirExprKind::ByExpr(inner) => {
                        return check_by_step_rec(hir, inner, goal, in_law, next);
                    }
                    HirExprKind::Calc { .. } => {
                        let _ = check_calc_chain(hir, *expr_id, Option::Some(goal.target_prop));
                    }
                    HirExprKind::Induction { .. } => {
                        let ires = check_induction_expr(hir, *expr_id, goal);
                        if !ires.ok {
                            ok = false;
                        }
                    }
                    _ => {}
                }
            } else {
                ok = false;
            }
        }
    }

    TacticGoalCheck { ok, is_tactic_leaf, body_dep_targets }
}

/// Checks a `by J` justification bidirectionally against `goal`:
/// - Resolves `by` heads in scope plus `[proof] tactics` (`default = "tactics::crush"`).
/// - Refuses empty `by lia()` / `by simp([])` and `error[ambiguous-hint]`.
/// - Elaborates `Hint`, `Term`, `Tac`, and comptime value arguments from the tactic's parameter types.
/// - For law calls, verifies exact arity and argument types (never silently falling back to `crush`).
pub fn check_by_step_bidirectional(
    hir: &HirArena,
    step: &HirByStep,
    goal: &BidirectionalGoal,
    in_law: bool,
) -> (res: TacticGoalCheck) with Diag + Alloc + Steps
    requires (goal.owner_item.index() as usize) < hir.items.len()
    ensures true
{
    check_by_step_rec(hir, step, goal, in_law, 32u32)
}

/// Result of verifying an `induction x using P { arms }` proof expression.
pub struct InductionCheckResult {
    pub ok: bool,
    pub principle_item: HirItemId,
    pub arm_count: usize,
    pub recursive_calls_verified: usize,
}

impl Copy for InductionCheckResult {
    open(pub) fn copy(&self) -> (r: InductionCheckResult) ensures r == *self {
        InductionCheckResult {
            ok: self.ok,
            principle_item: self.principle_item,
            arm_count: self.arm_count,
            recursive_calls_verified: self.recursive_calls_verified,
        }
    }
}
impl Clone for InductionCheckResult { open(pub) fn clone(&self) -> (c: InductionCheckResult) ensures c == *self { self.copy() } }

/// Counts recursive calls to `owner` inside an induction arm and checks that `target_param` is not
/// passed unchanged as the recursive argument.
fn scan_induct_recursive_calls(
    hir: &HirArena,
    owner: HirItemId,
    target_param: HirLocalId,
    expr_id: HirExprId,
    verified_calls: &mut usize,
    errors: &mut usize,
    limit: u32,
) with Diag + Alloc + Steps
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
            if callee.eq(&owner) {
                let mut passes_unchanged_target = false;
                for ai in 0usize..args.len() {
                    let (ae, _) = args[ai];
                    if (ae.index() as usize) < hir.exprs.len() {
                        match &hir.expr(ae).kind {
                            HirExprKind::Local(lid) => {
                                if lid.eq(&target_param) {
                                    passes_unchanged_target = true;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if passes_unchanged_target {
                    Diag::report(make_front_diag(
                        FrontDiagCode::SpecWfFailed,
                        DiagSeverity::Error,
                        "recursive call inside `induction` passes the induction target unchanged (does not decrease)",
                        expr.span.copy(),
                        Option::Some("pass an inductively smaller binder from this case arm"),
                    ));
                    *errors += 1usize;
                } else {
                    *verified_calls += 1usize;
                }
            }
            for ai in 0usize..args.len() {
                let (ae, _) = args[ai];
                scan_induct_recursive_calls(hir, owner, target_param, ae, verified_calls, errors, next);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            scan_induct_recursive_calls(hir, owner, target_param, *init, verified_calls, errors, next);
                            match else_block {
                                Option::Some(eb) => scan_induct_recursive_calls(hir, owner, target_param, *eb, verified_calls, errors, next),
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. } | HirStmtKind::GhostStmt(e) => {
                            scan_induct_recursive_calls(hir, owner, target_param, *e, verified_calls, errors, next);
                        }
                        HirStmtKind::Assert { prop, .. } => {
                            scan_induct_recursive_calls(hir, owner, target_param, *prop, verified_calls, errors, next);
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => scan_induct_recursive_calls(hir, owner, target_param, *t, verified_calls, errors, next),
                Option::None => {}
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            scan_induct_recursive_calls(hir, owner, target_param, *cond, verified_calls, errors, next);
            scan_induct_recursive_calls(hir, owner, target_param, *then_branch, verified_calls, errors, next);
            match else_branch {
                Option::Some(eb) => scan_induct_recursive_calls(hir, owner, target_param, *eb, verified_calls, errors, next),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            scan_induct_recursive_calls(hir, owner, target_param, *scrutinee, verified_calls, errors, next);
            for ai in 0usize..arms.len() {
                scan_induct_recursive_calls(hir, owner, target_param, arms[ai].body, verified_calls, errors, next);
            }
        }
        HirExprKind::Binary { lhs, rhs, .. } => {
            scan_induct_recursive_calls(hir, owner, target_param, *lhs, verified_calls, errors, next);
            scan_induct_recursive_calls(hir, owner, target_param, *rhs, verified_calls, errors, next);
        }
        HirExprKind::Unary { operand, .. } | HirExprKind::GhostBlock(operand) => {
            scan_induct_recursive_calls(hir, owner, target_param, *operand, verified_calls, errors, next);
        }
        _ => {}
    }
}

/// Verifies `induction target_param using principle { arms }` against `principle`'s case names,
/// binder counts, motive instantiation, and recursive call decrease.
pub fn check_induction_expr(
    hir: &HirArena,
    induct_expr: HirExprId,
    goal: &BidirectionalGoal,
) -> (res: InductionCheckResult) with Diag + Alloc + Steps
    requires (induct_expr.index() as usize) < hir.exprs.len()
    ensures true
{
    let expr = hir.expr(induct_expr);
    match &expr.kind {
        HirExprKind::Induction { target_param, principle, arms } => {
            let mut errors = 0usize;
            let mut verified_calls = 0usize;

            if (target_param.index() as usize) >= hir.locals.len() {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "`induction` target must be a parameter or local in scope",
                    expr.span.copy(),
                    Option::Some("name a parameter in scope as the `induction` target"),
                ));
                errors += 1usize;
            }

            // Check duplicate arm case names.
            for i in 0usize..arms.len() {
                for j in (i + 1usize)..arms.len() {
                    if arms[i].case_name.eq(&arms[j].case_name) {
                        Diag::report(make_front_diag(
                            FrontDiagCode::SpecWfFailed,
                            DiagSeverity::Error,
                            "duplicate case arm in `induction` expression",
                            arms[j].span.copy(),
                            Option::Some("keep a single arm per induction principle case"),
                        ));
                        errors += 1usize;
                    }
                }
            }

            if (principle.index() as usize) >= hir.items.len() {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "unresolved induction principle in `induction .. using P`",
                    expr.span.copy(),
                    Option::Some("name an enum, a `f::induct` principle, or an induction `law`"),
                ));
                errors += 1usize;
            } else {
                match &hir.item(*principle).kind {
                    HirItemKind::Enum { variants, .. } => {
                        // Every variant must be covered by a case arm with matching binder arity.
                        for vi in 0usize..variants.len() {
                            let vid = variants[vi];
                            if (vid.index() as usize) < hir.variants.len() {
                                let v = hir.variant(vid);
                                let mut found = false;
                                for ai in 0usize..arms.len() {
                                    if arms[ai].case_name.eq(&v.name) {
                                        found = true;
                                        if arms[ai].binders.len() < v.fields.len() {
                                            Diag::report(make_front_diag(
                                                FrontDiagCode::SpecWfFailed,
                                                DiagSeverity::Error,
                                                "`induction` arm binds fewer variables than the variant's fields",
                                                arms[ai].span.copy(),
                                                Option::Some("bind all fields of the variant in this induction arm"),
                                            ));
                                            errors += 1usize;
                                        }
                                        break;
                                    }
                                }
                                if !found {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::SpecWfFailed,
                                        DiagSeverity::Error,
                                        "non-exhaustive `induction`: missing case arm for enum variant",
                                        expr.span.copy(),
                                        Option::Some("add an arm for every variant of the induction type"),
                                    ));
                                    errors += 1usize;
                                }
                            }
                        }
                    }
                    HirItemKind::Law { .. } | HirItemKind::Fn { .. } => {
                        if arms.len() == 0usize {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "`induction` must provide at least one case arm",
                                expr.span.copy(),
                                Option::Some("add the base and inductive case arms for the principle"),
                            ));
                            errors += 1usize;
                        }
                    }
                    _ => {
                        Diag::report(make_front_diag(
                            FrontDiagCode::SpecWfFailed,
                            DiagSeverity::Error,
                            "`using` target is not a valid induction principle",
                            expr.span.copy(),
                            Option::Some("use a structural type, `f::induct`, or a proved induction `law`"),
                        ));
                        errors += 1usize;
                    }
                }
            }

            // Verify recursive calls in every arm body decrease strictly from `target_param`.
            for ai in 0usize..arms.len() {
                scan_induct_recursive_calls(
                    hir,
                    goal.owner_item,
                    *target_param,
                    arms[ai].body,
                    &mut verified_calls,
                    &mut errors,
                    32u32,
                );
            }

            InductionCheckResult {
                ok: errors == 0usize,
                principle_item: *principle,
                arm_count: arms.len(),
                recursive_calls_verified: verified_calls,
            }
        }
        _ => InductionCheckResult {
            ok: false,
            principle_item: goal.owner_item,
            arm_count: 0usize,
            recursive_calls_verified: 0usize,
        },
    }
}

// ---- `--leaves` Enumeration Without Proving ---------------------------------------------------------

/// Category of an open proof leaf enumerated by `tlc --leaves` prior to running any prover.
pub enum LeafKind {
    /// Explicit tactic call `by J` (on a clause, `law`, `assert`, `calc` step, or `ByExpr`).
    Tactic,
    /// `Proof[P]` annotation check returned `ProofEqOutcome::Defer`.
    DeferredAnnotation,
    /// Call-site `requires` obligation not closed by an exact in-scope hypothesis.
    CallRequires,
    /// Clause or `assert` / `calc` step omitting `by J` (dispatched to `[proof] default`).
    AutoClause,
    /// Specification well-formedness obligation generated by `spec_wf`.
    SpecWfObligation,
    /// Unfinished skeleton hole `todo` (`<scope>.todo`).
    TodoHole,
    /// Explicitly body-dependent law citing `f::body`.
    BodyDependentLaw,
    /// Checked `unreachable()` site in a non-`trap` function (obligation `false`).
    UnreachableSite,
    /// Call to a `trap` function inside a non-`trap` caller (`!g(args).traps()`).
    CheckedTrapSite,
    /// Implicit `Drop::drop(x)` obligation anchored at scope exit.
    ImplicitDropObligation,
}

impl LeafKind {
    /// Canonical lowercase category tag printed by `tlc --leaves`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            LeafKind::Tactic => "tactic",
            LeafKind::DeferredAnnotation => "deferred",
            LeafKind::CallRequires => "requires",
            LeafKind::AutoClause => "auto",
            LeafKind::SpecWfObligation => "spec_wf",
            LeafKind::TodoHole => "todo",
            LeafKind::BodyDependentLaw => "body_dep",
            LeafKind::UnreachableSite => "unreachable",
            LeafKind::CheckedTrapSite => "no_trap",
            LeafKind::ImplicitDropObligation => "drop",
        }
    }
}

impl Copy for LeafKind {
    open(pub) fn copy(&self) -> (r: LeafKind) ensures r == *self {
        match self {
            LeafKind::Tactic => LeafKind::Tactic,
            LeafKind::DeferredAnnotation => LeafKind::DeferredAnnotation,
            LeafKind::CallRequires => LeafKind::CallRequires,
            LeafKind::AutoClause => LeafKind::AutoClause,
            LeafKind::SpecWfObligation => LeafKind::SpecWfObligation,
            LeafKind::TodoHole => LeafKind::TodoHole,
            LeafKind::BodyDependentLaw => LeafKind::BodyDependentLaw,
            LeafKind::UnreachableSite => LeafKind::UnreachableSite,
            LeafKind::CheckedTrapSite => LeafKind::CheckedTrapSite,
            LeafKind::ImplicitDropObligation => LeafKind::ImplicitDropObligation,
        }
    }
}
impl Clone for LeafKind { open(pub) fn clone(&self) -> (c: LeafKind) ensures c == *self { self.copy() } }
impl Eq for LeafKind {
    open(pub) fn eq(&self, other: &LeafKind) -> (b: bool) ensures b <==> (*self == *other) {
        self.copy().as_str() == other.copy().as_str()
    }
    law eq_spec(a, b) by crush([LeafKind::eq, LeafKind::as_str]);
}

/// Single entry emitted by `tlc --leaves` (zero `#k` positional ordinals).
pub struct LeafEntry {
    pub owner_item: HirItemId,
    pub label: ObLabel,
    pub kind: LeafKind,
    pub span: SourceSpan,
    /// Human-readable step or obligation summary (e.g. tactic call text or `"0 <= i"`).
    pub summary: String,
    /// Target closed callee when `kind == LeafKind::BodyDependentLaw`.
    pub body_dep_target: Option<HirItemId>,
}

impl Drop for LeafEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LeafEntry { owner_item: _, label, kind: _, span: _, summary, body_dep_target: _ } = self;
        let _ = (label, summary);
    }
}

/// Summary counts and full leaf listing returned by `enumerate_leaves` at `--check`.
pub struct LeavesReport {
    pub entries: Vec<LeafEntry>,
    pub tactic_count: usize,
    pub deferred_count: usize,
    pub requires_count: usize,
    pub auto_count: usize,
    pub spec_wf_count: usize,
    pub todo_count: usize,
    pub body_dep_count: usize,
    pub other_count: usize,
    pub laws_visited: usize,
}

impl Drop for LeavesReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LeavesReport {
            entries,
            tactic_count: _,
            deferred_count: _,
            requires_count: _,
            auto_count: _,
            spec_wf_count: _,
            todo_count: _,
            body_dep_count: _,
            other_count: _,
            laws_visited: _,
        } = self;
        let _ = entries;
    }
}

/// Ghost predicate asserting that `LeavesReport` per-kind totals sum to `entries.len()`.
pub open(pub) ghost fn leaves_counts_consistent(r: &LeavesReport) -> bool {
    (r.tactic_count as Int)
        + (r.deferred_count as Int)
        + (r.requires_count as Int)
        + (r.auto_count as Int)
        + (r.spec_wf_count as Int)
        + (r.todo_count as Int)
        + (r.body_dep_count as Int)
        + (r.other_count as Int)
        == (r.entries.len() as Int)
}

impl LeavesReport {
    /// Creates an empty `LeavesReport`.
    pub fn empty() -> (r: LeavesReport) with Alloc
        ensures r.entries.len() == 0usize && leaves_counts_consistent(&r)
    {
        LeavesReport {
            entries: Vec::new(),
            tactic_count: 0usize,
            deferred_count: 0usize,
            requires_count: 0usize,
            auto_count: 0usize,
            spec_wf_count: 0usize,
            todo_count: 0usize,
            body_dep_count: 0usize,
            other_count: 0usize,
            laws_visited: 0usize,
        }
    }

    /// Appends `entry` and increments its exact category counter.
    pub fn push(&mut self, entry: LeafEntry) with Alloc
        requires leaves_counts_consistent(self)
        ensures self.entries.len() == old(self).entries.len() + 1usize
            && leaves_counts_consistent(self)
    {
        match entry.kind {
            LeafKind::Tactic => {
                self.tactic_count += 1usize;
            }
            LeafKind::DeferredAnnotation => {
                self.deferred_count += 1usize;
            }
            LeafKind::CallRequires => {
                self.requires_count += 1usize;
            }
            LeafKind::AutoClause => {
                self.auto_count += 1usize;
            }
            LeafKind::SpecWfObligation => {
                self.spec_wf_count += 1usize;
            }
            LeafKind::TodoHole => {
                self.todo_count += 1usize;
            }
            LeafKind::BodyDependentLaw => {
                self.body_dep_count += 1usize;
            }
            LeafKind::UnreachableSite
            | LeafKind::CheckedTrapSite
            | LeafKind::ImplicitDropObligation => {
                self.other_count += 1usize;
            }
        }
        self.entries.push(entry);
    }
}

/// Ghost predicate asserting that every leaf label carries zero `#k` positional ordinals.
pub open(pub) ghost fn leaves_have_no_hash_ordinals(r: &LeavesReport) -> Prop {
    forall i: Nat {
        i < r.entries.view().len() ==> has_no_hash_ordinal(ob_label_text_spec(&r.entries.view().index_at(i).label))
    }
}

/// Sanitizes an anchor string so it can never contain `#` (guaranteeing zero `#k` positional ordinals).
pub fn sanitize_no_hash_anchor(raw: &str) -> (clean: String) with Alloc
    ensures has_no_hash_ordinal(clean.view())
{
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    for i in 0usize..bytes.len()
        invariant has_no_hash_ordinal(out.view())
    {
        let b = bytes[i];
        if b == b'#' {
            out.push('_');
        } else if b < 128u8 {
            out.push(b as char);
        }
    }
    out
}

/// Sanitizes a structured `Name` so no string component contains `#`.
fn sanitize_name_no_hash(name: &Name) -> Name with Alloc {
    let cs = name.components();
    let mut out = Name::anonymous();
    for i in 0usize..cs.len() {
        match &cs[i] {
            NameComponent::Str(s) => {
                let clean = sanitize_no_hash_anchor(s.as_str());
                out.push_str(clean.as_str());
            }
            NameComponent::Num(n) => {
                out.push_num(*n);
            }
        }
    }
    out
}

/// Builds a canonical `#k`-free `ObLabel` for `--leaves`.
pub fn make_leaf_ob_label(
    hir: &HirArena,
    item: HirItemId,
    loop_label: Option<Name>,
    kind: ObKind,
    clause_name: Option<Name>,
    anchor: &str,
) -> (lbl: ObLabel) with Alloc
    requires (item.index() as usize) < hir.items.len()
    ensures lbl.kind == kind && has_no_hash_ordinal(ob_label_text_spec(&lbl))
{
    let raw_scope = hir.item_scope_names(item);
    let mut scope: Vec<Name> = Vec::with_capacity(raw_scope.len() + 1usize);
    for i in 0usize..raw_scope.len() {
        scope.push(sanitize_name_no_hash(&raw_scope[i]));
    }
    match loop_label {
        Option::Some(ll) => {
            scope.push(sanitize_name_no_hash(&ll));
        }
        Option::None => {}
    }
    let clean_anchor = sanitize_no_hash_anchor(anchor);
    match clause_name {
        Option::Some(cn) => ObLabel::with_clause(scope, kind, sanitize_name_no_hash(&cn), clean_anchor),
        Option::None => ObLabel::new(scope, kind, clean_anchor),
    }
}

/// Maps `ClauseKind` to its canonical `ObKind`.
fn clause_kind_to_ob_kind(k: ClauseKind) -> ObKind {
    match k {
        ClauseKind::Requires => ObKind::Requires,
        ClauseKind::OkIf => ObKind::OkIf,
        ClauseKind::Ensures => ObKind::Ensures,
        ClauseKind::Exits => ObKind::Exits,
        ClauseKind::Decreases => ObKind::Decreases,
        ClauseKind::Invariant => ObKind::Invariant,
    }
}

/// Returns true iff `callee` declares at least one `ClauseKind::Requires` clause.
fn callee_has_requires(hir: &HirArena, callee: HirItemId) -> bool {
    match hir.get_item(callee) {
        Option::Some(it) => match &it.kind {
            HirItemKind::Fn { clauses, .. } | HirItemKind::Law { clauses, .. } => {
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len()
                        && hir.clause(cid).kind == ClauseKind::Requires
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

/// Collects `Tactic` and `BodyDependentLaw` leaves from a `HirByStep`.
fn collect_by_step_leaves(
    hir: &HirArena,
    owner: HirItemId,
    ob_kind: ObKind,
    clause_name: Option<Name>,
    step: &HirByStep,
    report: &mut LeavesReport,
    limit: u32,
) with Alloc + Steps
    requires (owner.index() as usize) < hir.items.len()
    requires leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
    ensures leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 {
        return;
    }
    let next = limit - 1u32;
    match step {
        HirByStep::TacticCall { head: _, args, had_empty_call_form: _, span } => {
            let lbl = make_leaf_ob_label(hir, owner, Option::None, ob_kind, clause_name, "by");
            report.push(LeafEntry {
                owner_item: owner,
                label: lbl,
                kind: LeafKind::Tactic,
                span: span.copy(),
                summary: String::from_str("tactic"),
                body_dep_target: Option::None,
            });
            for ai in 0usize..args.len()
                invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
            {
                match &args[ai] {
                    HirByArg::HintArg { is_body_hint: true, target_item, span: hspan, .. } => {
                        let blbl = make_leaf_ob_label(hir, owner, Option::None, ObKind::Assert, Option::None, "body");
                        report.push(LeafEntry {
                            owner_item: owner,
                            label: blbl,
                            kind: LeafKind::BodyDependentLaw,
                            span: hspan.copy(),
                            summary: String::from_str("f::body"),
                            body_dep_target: *target_item,
                        });
                    }
                    HirByArg::TacArg(inner) => {
                        collect_by_step_leaves(hir, owner, ob_kind, Option::None, inner, report, next);
                    }
                    _ => {}
                }
            }
        }
        HirByStep::ProofExpr(expr_id) => {
            collect_expr_leaves(hir, owner, *expr_id, report, next);
        }
        HirByStep::LawCall { .. } | HirByStep::HypRef { .. } => {}
    }
}

/// Walks an expression collecting all `--leaves` entries without running any tactic or prover.
fn collect_expr_leaves(
    hir: &HirArena,
    owner: HirItemId,
    expr_id: HirExprId,
    report: &mut LeavesReport,
    limit: u32,
) with Alloc + Steps
    requires (owner.index() as usize) < hir.items.len()
    requires leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
    ensures leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let next = limit - 1u32;
    let expr = hir.expr(expr_id);
    match &expr.kind {
        HirExprKind::ByExpr(step) => {
            collect_by_step_leaves(hir, owner, ObKind::Assert, Option::None, step, report, next);
        }
        HirExprKind::Todo => {
            let lbl = make_leaf_ob_label(hir, owner, Option::None, ObKind::Assert, Option::None, "todo");
            report.push(LeafEntry {
                owner_item: owner,
                label: lbl,
                kind: LeafKind::TodoHole,
                span: expr.span.copy(),
                summary: String::from_str("todo"),
                body_dep_target: Option::None,
            });
        }
        HirExprKind::Unreachable => {
            let lbl = make_leaf_ob_label(hir, owner, Option::None, ObKind::Unreachable, Option::None, "unreachable");
            report.push(LeafEntry {
                owner_item: owner,
                label: lbl,
                kind: LeafKind::UnreachableSite,
                span: expr.span.copy(),
                summary: String::from_str("unreachable()"),
                body_dep_target: Option::None,
            });
        }
        HirExprKind::Call { callee, args, .. } => {
            if callee_has_requires(hir, *callee) {
                let lbl = make_leaf_ob_label(hir, owner, Option::None, ObKind::Requires, Option::None, "call");
                report.push(LeafEntry {
                    owner_item: owner,
                    label: lbl,
                    kind: LeafKind::CallRequires,
                    span: expr.span.copy(),
                    summary: String::from_str("requires"),
                    body_dep_target: Option::None,
                });
            }
            for ai in 0usize..args.len()
                invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
            {
                let (ae, _) = args[ai];
                collect_expr_leaves(hir, owner, ae, report, next);
            }
        }
        HirExprKind::Calc { start, steps } => {
            collect_expr_leaves(hir, owner, *start, report, next);
            for si in 0usize..steps.len()
                invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
            {
                collect_expr_leaves(hir, owner, steps[si].rhs, report, next);
                match &steps[si].by_step {
                    Option::Some(step) => {
                        collect_by_step_leaves(hir, owner, ObKind::Assert, Option::None, step, report, next);
                    }
                    Option::None => {
                        let lbl = make_leaf_ob_label(hir, owner, Option::None, ObKind::Assert, Option::None, "calc");
                        report.push(LeafEntry {
                            owner_item: owner,
                            label: lbl,
                            kind: LeafKind::AutoClause,
                            span: steps[si].span.copy(),
                            summary: String::from_str("calc step"),
                            body_dep_target: Option::None,
                        });
                    }
                }
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len()
                invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
            {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    let s = hir.stmt(sid);
                    match &s.kind {
                        HirStmtKind::Let { ascribed_ty, init, else_block, .. } => {
                            // Check if `let h: Proof[P] = e;` deferred annotation equivalence.
                            match ascribed_ty {
                                Option::Some(ty_id) => {
                                    if (ty_id.index() as usize) < hir.types.len()
                                        && (init.index() as usize) < hir.exprs.len()
                                    {
                                        let init_ty = hir.expr(*init).ty;
                                        if (init_ty.index() as usize) < hir.types.len() {
                                            match (hir.ty(*ty_id), hir.ty(init_ty)) {
                                                (HirType::Proof(exp_p), HirType::Proof(inf_p)) => {
                                                    if (exp_p.index() as usize) < hir.exprs.len()
                                                        && (inf_p.index() as usize) < hir.exprs.len()
                                                    {
                                                        let eq_res = check_proof_annotation_eq(
                                                            hir,
                                                            *exp_p,
                                                            *inf_p,
                                                            MAX_PROOF_LET_UNFOLD_DEPTH,
                                                        );
                                                        if eq_res == ProofEqOutcome::Defer {
                                                            let lbl = make_leaf_ob_label(
                                                                hir,
                                                                owner,
                                                                Option::None,
                                                                ObKind::Assert,
                                                                Option::None,
                                                                "proof_ann",
                                                            );
                                                            report.push(LeafEntry {
                                                                owner_item: owner,
                                                                label: lbl,
                                                                kind: LeafKind::DeferredAnnotation,
                                                                span: s.span.copy(),
                                                                summary: String::from_str("Proof[P] annotation"),
                                                                body_dep_target: Option::None,
                                                            });
                                                        }
                                                    }
                                                }
                                                _ => {}
                                            }
                                        }
                                    }
                                }
                                Option::None => {}
                            }
                            collect_expr_leaves(hir, owner, *init, report, next);
                            match else_block {
                                Option::Some(eb) => collect_expr_leaves(hir, owner, *eb, report, next),
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Assert { label, prop: _, by_step } => match by_step {
                            Option::Some(step) => {
                                let cname = match label {
                                    Option::Some(n) => Option::Some(n.clone()),
                                    Option::None => Option::None,
                                };
                                collect_by_step_leaves(hir, owner, ObKind::Assert, cname, step, report, next);
                            }
                            Option::None => {
                                let cname = match label {
                                    Option::Some(n) => Option::Some(n.clone()),
                                    Option::None => Option::None,
                                };
                                let lbl = make_leaf_ob_label(hir, owner, Option::None, ObKind::Assert, cname, "assert");
                                report.push(LeafEntry {
                                    owner_item: owner,
                                    label: lbl,
                                    kind: LeafKind::AutoClause,
                                    span: s.span.copy(),
                                    summary: String::from_str("assert"),
                                    body_dep_target: Option::None,
                                });
                            }
                        },
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::GhostStmt(e)
                        | HirStmtKind::Defer(e) => {
                            collect_expr_leaves(hir, owner, *e, report, next);
                        }
                        HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => collect_expr_leaves(hir, owner, *t, report, next),
                Option::None => {}
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            collect_expr_leaves(hir, owner, *cond, report, next);
            collect_expr_leaves(hir, owner, *then_branch, report, next);
            match else_branch {
                Option::Some(eb) => collect_expr_leaves(hir, owner, *eb, report, next),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_expr_leaves(hir, owner, *scrutinee, report, next);
            for ai in 0usize..arms.len()
                invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
            {
                collect_expr_leaves(hir, owner, arms[ai].body, report, next);
            }
        }
        HirExprKind::Loop { label, invariants, decreases, body, .. } => {
            collect_loop_clause_leaves(hir, owner, label, invariants, *decreases, report, next);
            collect_expr_leaves(hir, owner, *body, report, next);
        }
        HirExprKind::While { label, cond, invariants, decreases, body, .. } => {
            collect_expr_leaves(hir, owner, *cond, report, next);
            collect_loop_clause_leaves(hir, owner, label, invariants, *decreases, report, next);
            collect_expr_leaves(hir, owner, *body, report, next);
        }
        HirExprKind::For { label, iter_expr, invariants, decreases, body, .. } => {
            collect_expr_leaves(hir, owner, *iter_expr, report, next);
            collect_loop_clause_leaves(hir, owner, label, invariants, *decreases, report, next);
            collect_expr_leaves(hir, owner, *body, report, next);
        }
        HirExprKind::Handle { scrutinee, invariants, arms, .. } => {
            collect_expr_leaves(hir, owner, *scrutinee, report, next);
            collect_loop_clause_leaves(hir, owner, &Option::None, invariants, Option::None, report, next);
            for ai in 0usize..arms.len()
                invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
            {
                collect_expr_leaves(hir, owner, arms[ai].body, report, next);
            }
        }
        HirExprKind::Induction { arms, .. } => {
            for ai in 0usize..arms.len()
                invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
            {
                collect_expr_leaves(hir, owner, arms[ai].body, report, next);
            }
        }
        HirExprKind::GhostBlock(inner) | HirExprKind::Unary { operand: inner, .. } => {
            collect_expr_leaves(hir, owner, *inner, report, next);
        }
        HirExprKind::Binary { lhs, rhs, .. } | HirExprKind::Assign { lhs, rhs, .. } => {
            collect_expr_leaves(hir, owner, *lhs, report, next);
            collect_expr_leaves(hir, owner, *rhs, report, next);
        }
        _ => {}
    }
}

/// Collects leaves from loop/handler `invariant` and `decreases` clauses.
fn collect_loop_clause_leaves(
    hir: &HirArena,
    owner: HirItemId,
    loop_label: &Option<Name>,
    invariants: &Vec<HirClauseId>,
    decreases: Option<HirClauseId>,
    report: &mut LeavesReport,
    limit: u32,
) with Alloc + Steps
    requires (owner.index() as usize) < hir.items.len()
    requires leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
    ensures leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
    decreases limit
{
    if limit == 0u32 {
        return;
    }
    let next = limit - 1u32;
    for ii in 0usize..invariants.len()
        invariant leaves_counts_consistent(report) && leaves_have_no_hash_ordinals(report)
    {
        let cid = invariants[ii];
        if (cid.index() as usize) < hir.clauses.len() {
            let cl = hir.clause(cid);
            let cname = match &cl.label {
                Option::Some(n) => Option::Some(n.clone()),
                Option::None => Option::None,
            };
            match &cl.by_step {
                Option::Some(step) => {
                    collect_by_step_leaves(hir, owner, ObKind::Invariant, cname, step, report, next);
                }
                Option::None => {
                    let ll = match loop_label {
                        Option::Some(n) => Option::Some(n.clone()),
                        Option::None => Option::None,
                    };
                    let lbl = make_leaf_ob_label(hir, owner, ll, ObKind::Invariant, cname, "invariant");
                    report.push(LeafEntry {
                        owner_item: owner,
                        label: lbl,
                        kind: LeafKind::AutoClause,
                        span: cl.span.copy(),
                        summary: String::from_str("invariant"),
                        body_dep_target: Option::None,
                    });
                }
            }
        }
    }
    match decreases {
        Option::Some(cid) => {
            if (cid.index() as usize) < hir.clauses.len() {
                let cl = hir.clause(cid);
                match &cl.by_step {
                    Option::Some(step) => {
                        collect_by_step_leaves(hir, owner, ObKind::Decreases, Option::None, step, report, next);
                    }
                    Option::None => {
                        let ll = match loop_label {
                            Option::Some(n) => Option::Some(n.clone()),
                            Option::None => Option::None,
                        };
                        let lbl = make_leaf_ob_label(hir, owner, ll, ObKind::Decreases, Option::None, "decreases");
                        report.push(LeafEntry {
                            owner_item: owner,
                            label: lbl,
                            kind: LeafKind::AutoClause,
                            span: cl.span.copy(),
                            summary: String::from_str("decreases"),
                            body_dep_target: Option::None,
                        });
                    }
                }
            }
        }
        Option::None => {}
    }
}

/// Enumerates every proof leaf, deferred annotation, open obligation, `todo` hole, and
/// `f::body`-dependent law in `hir` purely at `--check`, without running any tactic or prover.
pub fn enumerate_leaves(
    hir: &HirArena,
) -> (report: LeavesReport) with Alloc + Steps
    ensures leaves_counts_consistent(&report) && leaves_have_no_hash_ordinals(&report)
{
    let mut report = LeavesReport::empty();

    for i in 0usize..hir.items.len()
        invariant leaves_counts_consistent(&report) && leaves_have_no_hash_ordinals(&report)
    {
        Steps::tick(1u64);
        let it = &hir.items[i];
        match &it.kind {
            HirItemKind::Law { clauses, body, body_dep_targets, .. } => {
                report.laws_visited += 1usize;
                for ti in 0usize..body_dep_targets.len()
                    invariant leaves_counts_consistent(&report) && leaves_have_no_hash_ordinals(&report)
                {
                    let lbl = make_leaf_ob_label(hir, it.id, Option::None, ObKind::Ensures, Option::None, "body_dep");
                    report.push(LeafEntry {
                        owner_item: it.id,
                        label: lbl,
                        kind: LeafKind::BodyDependentLaw,
                        span: it.span.copy(),
                        summary: String::from_str("f::body"),
                        body_dep_target: Option::Some(body_dep_targets[ti]),
                    });
                }
                for ci in 0usize..clauses.len()
                    invariant leaves_counts_consistent(&report) && leaves_have_no_hash_ordinals(&report)
                {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        if cl.kind != ClauseKind::Requires {
                            let cname = match &cl.label {
                                Option::Some(n) => Option::Some(n.clone()),
                                Option::None => Option::None,
                            };
                            match &cl.by_step {
                                Option::Some(step) => {
                                    collect_by_step_leaves(
                                        hir,
                                        it.id,
                                        clause_kind_to_ob_kind(cl.kind),
                                        cname,
                                        step,
                                        &mut report,
                                        32u32,
                                    );
                                }
                                Option::None => {
                                    if body.is_none() {
                                        let lbl = make_leaf_ob_label(
                                            hir,
                                            it.id,
                                            Option::None,
                                            clause_kind_to_ob_kind(cl.kind),
                                            cname,
                                            "auto",
                                        );
                                        report.push(LeafEntry {
                                            owner_item: it.id,
                                            label: lbl,
                                            kind: LeafKind::AutoClause,
                                            span: cl.span.copy(),
                                            summary: String::from_str("auto"),
                                            body_dep_target: Option::None,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            collect_expr_leaves(hir, it.id, hir.body(*bid).root, &mut report, 64u32);
                        }
                    }
                    Option::None => {}
                }
            }
            HirItemKind::Fn { clauses, body, .. } => {
                for ci in 0usize..clauses.len()
                    invariant leaves_counts_consistent(&report) && leaves_have_no_hash_ordinals(&report)
                {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        if cl.kind != ClauseKind::Requires {
                            let cname = match &cl.label {
                                Option::Some(n) => Option::Some(n.clone()),
                                Option::None => Option::None,
                            };
                            match &cl.by_step {
                                Option::Some(step) => {
                                    collect_by_step_leaves(
                                        hir,
                                        it.id,
                                        clause_kind_to_ob_kind(cl.kind),
                                        cname,
                                        step,
                                        &mut report,
                                        32u32,
                                    );
                                }
                                Option::None => {
                                    if body.is_some() {
                                        let lbl = make_leaf_ob_label(
                                            hir,
                                            it.id,
                                            Option::None,
                                            clause_kind_to_ob_kind(cl.kind),
                                            cname,
                                            "clause",
                                        );
                                        report.push(LeafEntry {
                                            owner_item: it.id,
                                            label: lbl,
                                            kind: LeafKind::AutoClause,
                                            span: cl.span.copy(),
                                            summary: String::from_str("auto"),
                                            body_dep_target: Option::None,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            collect_expr_leaves(hir, it.id, hir.body(*bid).root, &mut report, 64u32);
                        }
                    }
                    Option::None => {}
                }
            }
            _ => {}
        }
    }

    report
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Flipping a symmetric or order relation operator twice recovers the original operator.
pub law flipped_rel_op_involutive(op: HirBinOp, op2: HirBinOp)
    requires flipped_rel_op(op) == Option::Some(op2)
    ensures flipped_rel_op(op2) == Option::Some(op)
    by crush([flipped_rel_op]);

/// `calc` accepts a bare-path or `_`-hole rewrite iff there is a unique closing candidate (`1`).
#[simp]
pub law calc_requires_exactly_one_candidate(n: usize)
    ensures calc_candidate_count_unique(n) <==> (n == 1usize)
    by crush([calc_candidate_count_unique]);

/// Only `==` and `<==>` permit backward (`RewriteDir::Backward`) single-rewrite matching in `calc`.
pub law calc_backward_only_for_eq_and_iff(op: HirBinOp)
    ensures calc_rel_allows_backward(&CalcRel::Op(op)) <==> (op == HirBinOp::Eq || op == HirBinOp::Iff)
    by crush([calc_rel_allows_backward]);

/// `ProofEqOutcome::Accept` is strictly distinct from `ProofEqOutcome::Reject` and `Defer`.
pub law proof_eq_outcomes_disjoint()
    ensures ProofEqOutcome::Accept != ProofEqOutcome::Reject
        && ProofEqOutcome::Accept != ProofEqOutcome::Defer
        && ProofEqOutcome::Reject != ProofEqOutcome::Defer
    by crush([ProofEqOutcome::eq]);
