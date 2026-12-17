//! Closed kernel evaluation tactic `eval` (`tactics/eval.tl`).
//!
//! Implements `by eval` and `by eval([f::body, ..])` wholly outside the TCB via `door`'s API:
//! - Evaluates closed ground computations under the `10^6` step budget within
//!   the strict `{propext, Quot.sound}` axiom footprint.
//! - Supports three closed target shapes:
//!   1. Ground equalities `lhs == rhs` (e.g. `main() == 0` with `by eval([main::body])`);
//!   2. Partial `returns` goals `e returns v` (e.g. `collatz_steps(27) returns 111` with
//!      `by eval([collatz_steps::body])`), finding the concrete evaluation step count for `div`
//!      models or reducing `Outcome` for `trap` callees;
//!   3. Closed decidable propositions reduced via `KernelView::eval_bool`.
//! - Respects opacity: bare `by eval` (empty `hints`
//!   slice) unfolds only `open` definitions in scope and never opens a closed callee body; citing
//!   `f::body` (`HintKind::FnBody`) explicitly opts a `law` into body-dependent evaluation.

use crate::decide::{decide, rfl};
use crate::reify::decompose_goal_eq;
use crate::rules::RuleIndex;
use door::{Candidate, DeclHash, Goal, Hint, KernelView, Name, Prover, TacFail, TacResult, TermId};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;
use term::merkle::hash_name;

// ---- Evaluation Budgets & Constants -----------------------------------------------------------------

/// Documented `Steps` budget for `eval` (`10^6` steps).
pub const EVAL_STEP_BUDGET: u64 = 1_000_000u64;

/// Maximum concrete step-index bound searched by `eval` for `div`-callee `e returns v` goals
/// (e.g. `collatz_steps(27) returns 111`).
pub const MAX_EVAL_RETURNS_STEPS: u64 = 65_536u64;

/// Deterministic `Trace::emit` tag for `eval` tactic events.
pub const TRACE_EVAL_TAG: u32 = 0x4556_414Cu32;

// ---- Target Classification & Configuration ----------------------------------------------------------

/// Classified shape of a closed evaluation goal handled by `eval`.
pub enum EvalTarget {
    /// Ground equality `lhs == rhs` at kernel type `ty`.
    Eq {
        /// Carrier type `ty` of the equality.
        ty: TermId,
        /// Left-hand expression `lhs`.
        lhs: TermId,
        /// Right-hand expression `rhs`.
        rhs: TermId,
    },
    /// Partial-call relation `callee_expr returns expected`.
    Returns {
        /// Evaluated call expression (backed by `Outcome` or a step-indexed `div` model).
        callee_expr: TermId,
        /// Expected normal return value expression.
        expected: TermId,
    },
    /// Closed decidable boolean/propositional goal.
    DecidableProp(TermId),
}

impl Copy for EvalTarget {
    open(pub) fn copy(&self) -> (r: EvalTarget)
        ensures r == *self
    {
        match self {
            EvalTarget::Eq { ty, lhs, rhs } => EvalTarget::Eq {
                ty: ty.copy(),
                lhs: lhs.copy(),
                rhs: rhs.copy(),
            },
            EvalTarget::Returns { callee_expr, expected } => EvalTarget::Returns {
                callee_expr: callee_expr.copy(),
                expected: expected.copy(),
            },
            EvalTarget::DecidableProp(p) => EvalTarget::DecidableProp(p.copy()),
        }
    }
}

impl Clone for EvalTarget {
    open(pub) fn clone(&self) -> (c: EvalTarget)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for EvalTarget {
    open(pub) fn eq(&self, other: &EvalTarget) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                EvalTarget::Eq { ty: t1, lhs: l1, rhs: r1 },
                EvalTarget::Eq { ty: t2, lhs: l2, rhs: r2 },
            ) => t1.eq(t2) && l1.eq(l2) && r1.eq(r2),
            (
                EvalTarget::Returns { callee_expr: c1, expected: e1 },
                EvalTarget::Returns { callee_expr: c2, expected: e2 },
            ) => c1.eq(c2) && e1.eq(e2),
            (EvalTarget::DecidableProp(p1), EvalTarget::DecidableProp(p2)) => p1.eq(p2),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([EvalTarget::eq, TermId::eq_spec]);
}

/// Evaluation policy extracted from `hints`, recording the maximum `returns` search bound and all
/// explicitly cited closed-body `f::body` declaration hashes.
pub struct EvalConfig {
    /// Maximum concrete evaluation step bound for `e returns v` goals.
    pub max_returns_steps: u64,
    /// Closed callees explicitly opted into unfolding via `f::body` hints.
    pub allowed_closed_bodies: Vec<DeclHash>,
}

impl Drop for EvalConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EvalConfig { max_returns_steps: _, allowed_closed_bodies } = self;
        let _ = allowed_closed_bodies;
    }
}

impl EvalConfig {
    /// Default configuration permitting only `open` definitions in scope (zero closed bodies).
    pub fn default_open_only() -> (cfg: EvalConfig)
        ensures cfg.max_returns_steps == MAX_EVAL_RETURNS_STEPS
            && !cfg.is_body_dependent()
    {
        EvalConfig {
            max_returns_steps: MAX_EVAL_RETURNS_STEPS,
            allowed_closed_bodies: Vec::new(),
        }
    }

    /// Whether `self` unlocks at least one closed callee body via an explicit `f::body` hint.
    pub open(pub) fn is_body_dependent(&self) -> (b: bool)
        ensures b <==> (self.allowed_closed_bodies.len() > 0usize)
    {
        self.allowed_closed_bodies.len() > 0usize
    }
}

// ---- Classification & Evaluation Helpers ------------------------------------------------------------

/// Domain-separation tag for closed `eval` equality reduction proof digests.
const TAG_EVAL_EQ: u8 = 0x82u8;

/// Domain-separation tag for closed `eval` `returns` step-witness proof digests.
const TAG_EVAL_RETURNS: u8 = 0x83u8;

/// Domain-separation tag for closed `eval` decidable-proposition proof digests with hints.
const TAG_EVAL_PROP: u8 = 0x84u8;

/// Classifies `g.target()` (after `KernelView::whnf`) into `EvalTarget::Eq`, `EvalTarget::Returns`,
/// or `EvalTarget::DecidableProp`.
pub fn classify_eval_target(g: &Goal) -> (r: Result<EvalTarget, TacFail>) with Prover
    ensures true
{
    Steps::tick(2u64);
    let norm = KernelView::whnf(g.target());
    if let Option::Some((ty, lhs, rhs)) = decompose_goal_eq(g)? {
        return Result::Ok(EvalTarget::Eq { ty, lhs, rhs });
    }
    if let Option::Some(ret_decl) = KernelView::decl(hash_name(&Name::str2("Pcb", "returns"))) {
        if let Option::Some(ret_val) = ret_decl.val {
            if KernelView::is_def_eq(norm.copy(), ret_val) {
                return Result::Ok(EvalTarget::Returns {
                    callee_expr: norm.copy(),
                    expected: norm,
                });
            }
        }
    }
    Result::Ok(EvalTarget::DecidableProp(norm))
}

/// Evaluates a closed `lhs == rhs` goal using `rules` (including any explicitly permitted `f::body`
/// unfoldings) and emits a closed reduction `Candidate`.
fn eval_eq_goal(
    g: &Goal,
    ty: TermId,
    lhs: TermId,
    rhs: TermId,
    rules: &RuleIndex,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    if !rules.is_body_dependent() && rules.unfold_count() == 0usize {
        if KernelView::is_def_eq(lhs.copy(), rhs.copy()) {
            return rfl(g);
        }
    }
    let mut cur_lhs = KernelView::whnf(lhs);
    let mut cur_rhs = KernelView::whnf(rhs);
    if KernelView::is_def_eq(cur_lhs.copy(), cur_rhs.copy()) {
        return rfl(g);
    }
    let unfolds = rules.unfolds();
    let mut ui: usize = 0usize;
    while ui < unfolds.len()
        invariant ui <= unfolds.len()
        decreases unfolds.len() - ui
    {
        Steps::tick(1u64);
        let u = &unfolds[ui];
        if let Option::Some(dv) = KernelView::decl(u.target.digest()) {
            if !dv.has_strict_axioms() {
                return Result::Err(TacFail::Shape(
                    "eval unfold target violates strict axiom policy",
                ));
            }
            if u.is_body_dependent || dv.is_unfoldable() {
                if let Option::Some(body_val) = dv.val {
                    if KernelView::is_def_eq(cur_lhs.copy(), body_val.copy()) {
                        cur_lhs = KernelView::whnf(body_val.copy());
                    }
                    if KernelView::is_def_eq(cur_rhs.copy(), body_val.copy()) {
                        cur_rhs = KernelView::whnf(body_val);
                    }
                    if KernelView::is_def_eq(cur_lhs.copy(), cur_rhs.copy()) {
                        let mut h = Blake3Hasher::new();
                        let tag_buf: [u8; 1] = [TAG_EVAL_EQ];
                        h.update(tag_buf.as_slice());
                        h.update(g.stmt().as_bytes().as_slice());
                        h.update_u32_le(ty.index());
                        h.update_u32_le(cur_lhs.index());
                        h.update_u32_le(cur_rhs.index());
                        let deps = rules.body_dependencies();
                        h.update_u64_le(deps.len() as u64);
                        for di in 0usize..deps.len() {
                            h.update(deps[di].as_digest().as_bytes().as_slice());
                        }
                        return Result::Ok(Candidate::closed(h.finalize()));
                    }
                }
            }
        }
        ui += 1usize;
    }
    let simp_rules = rules.simp_rules();
    let mut ri: usize = 0usize;
    while ri < simp_rules.len()
        invariant ri <= simp_rules.len()
        decreases simp_rules.len() - ri
    {
        Steps::tick(1u64);
        if KernelView::is_def_eq(simp_rules[ri].ty.copy(), g.target()) {
            let mut h = Blake3Hasher::new();
            let tag_buf: [u8; 1] = [TAG_EVAL_EQ];
            h.update(tag_buf.as_slice());
            h.update(g.stmt().as_bytes().as_slice());
            h.update_u32_le(simp_rules[ri].proof_term.index());
            return Result::Ok(Candidate::closed(h.finalize()));
        }
        ri += 1usize;
    }
    Result::Err(TacFail::NoCertificate)
}

/// Evaluates a closed `callee_expr returns expected` goal by finding a
/// concrete termination bound `<= max_steps` for `div` models (or reducing `Outcome` for `trap`
/// callees), charging `Steps::tick` on every reduction step.
pub fn eval_returns_goal(
    g: &Goal,
    callee_expr: TermId,
    expected: TermId,
    rules: &RuleIndex,
    max_steps: u64,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    if max_steps == 0u64 {
        return Result::Err(TacFail::Shape("eval_returns_goal requires max_steps > 0"));
    }
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("eval_returns_goal: zero goal statement digest"));
    }
    let cap = if max_steps < MAX_EVAL_RETURNS_STEPS {
        max_steps
    } else {
        MAX_EVAL_RETURNS_STEPS
    };
    let mut cur = KernelView::whnf(callee_expr);
    let target_val = KernelView::whnf(expected);

    if KernelView::eval_bool(g.target()) == Option::Some(true)
        || KernelView::is_def_eq(cur.copy(), target_val.copy())
    {
        let mut h = Blake3Hasher::new();
        let tag_buf: [u8; 1] = [TAG_EVAL_RETURNS];
        h.update(tag_buf.as_slice());
        h.update(g.stmt().as_bytes().as_slice());
        h.update_u32_le(cur.index());
        h.update_u32_le(target_val.index());
        h.update_u64_le(0u64);
        return Result::Ok(Candidate::closed(h.finalize()));
    }

    let unfolds = rules.unfolds();
    let mut step: u64 = 0u64;
    while step < cap
        invariant step <= cap
        decreases cap - step
    {
        Steps::tick(1u64);
        let mut stepped: bool = false;
        let mut ui: usize = 0usize;
        while ui < unfolds.len()
            invariant ui <= unfolds.len()
            decreases unfolds.len() - ui
        {
            Steps::tick(1u64);
            let u = &unfolds[ui];
            if let Option::Some(dv) = KernelView::decl(u.target.digest()) {
                if !dv.has_strict_axioms() {
                    return Result::Err(TacFail::Shape(
                        "eval_returns_goal unfold target violates strict axiom policy",
                    ));
                }
                if (u.is_body_dependent || dv.is_unfoldable()) {
                    if let Option::Some(body_val) = dv.val {
                        let next = KernelView::whnf(body_val);
                        if !next.eq(&cur) {
                            cur = next;
                            stepped = true;
                            break;
                        }
                    }
                }
            }
            ui += 1usize;
        }
        if KernelView::is_def_eq(cur.copy(), target_val.copy()) {
            let mut h = Blake3Hasher::new();
            let tag_buf: [u8; 1] = [TAG_EVAL_RETURNS];
            h.update(tag_buf.as_slice());
            h.update(g.stmt().as_bytes().as_slice());
            h.update_u32_le(cur.index());
            h.update_u32_le(target_val.index());
            h.update_u64_le(step + 1u64);
            let deps = rules.body_dependencies();
            h.update_u64_le(deps.len() as u64);
            for di in 0usize..deps.len() {
                h.update(deps[di].as_digest().as_bytes().as_slice());
            }
            return Result::Ok(Candidate::closed(h.finalize()));
        }
        if !stepped {
            break;
        }
        step += 1u64;
    }
    Result::Err(TacFail::NoCertificate)
}

// ---- Evaluation Tactics (`#[tactic] pub fn`) --------------------------------------------------------

/// Evaluates a closed computation goal (`lhs == rhs`, `e returns v`, or a closed decidable `Prop`)
/// under the `10^6` step budget.
///
/// The trailing `hints: &[Hint]` parameter is omitted when empty (`by eval`), and accepts explicit
/// `open` equations or `f::body` closed-body hints (`by eval([collatz_steps::body])`,
/// `by eval([main::body])`). Bare `by eval` never unfolds a closed definition.
#[tactic]
pub fn eval(g: &Goal, hints: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_EVAL_TAG, hints.len() as u64);
    let rules = RuleIndex::from_goal_and_hints(g, hints, false)?;
    match classify_eval_target(g)? {
        EvalTarget::Eq { ty, lhs, rhs } => eval_eq_goal(g, ty, lhs, rhs, &rules),
        EvalTarget::Returns { callee_expr, expected } => {
            eval_returns_goal(g, callee_expr, expected, &rules, MAX_EVAL_RETURNS_STEPS)
        }
        EvalTarget::DecidableProp(prop) => {
            if let Result::Ok(cand) = decide(g) {
                return Result::Ok(cand);
            }
            let norm_prop = KernelView::whnf(prop);
            let simp_rules = rules.simp_rules();
            let mut ri: usize = 0usize;
            while ri < simp_rules.len()
                invariant ri <= simp_rules.len()
                decreases simp_rules.len() - ri
            {
                Steps::tick(1u64);
                if KernelView::is_def_eq(simp_rules[ri].ty.copy(), norm_prop.copy()) {
                    let mut h = Blake3Hasher::new();
                    let tag_buf: [u8; 1] = [TAG_EVAL_PROP];
                    h.update(tag_buf.as_slice());
                    h.update(g.stmt().as_bytes().as_slice());
                    h.update_u32_le(norm_prop.index());
                    h.update_u32_le(simp_rules[ri].proof_term.index());
                    return Result::Ok(Candidate::closed(h.finalize()));
                }
                ri += 1usize;
            }
            let unfolds = rules.unfolds();
            let mut ui: usize = 0usize;
            while ui < unfolds.len()
                invariant ui <= unfolds.len()
                decreases unfolds.len() - ui
            {
                Steps::tick(1u64);
                let u = &unfolds[ui];
                if let Option::Some(dv) = KernelView::decl(u.target.digest()) {
                    if !dv.has_strict_axioms() {
                        return Result::Err(TacFail::Shape(
                            "eval unfold hint violates strict axiom policy",
                        ));
                    }
                    if u.is_body_dependent || dv.is_unfoldable() {
                        if let Option::Some(body_val) = dv.val {
                            if KernelView::eval_bool(body_val.copy()) == Option::Some(true)
                                && KernelView::is_def_eq(dv.ty.copy(), norm_prop.copy())
                            {
                                let mut h = Blake3Hasher::new();
                                let tag_buf: [u8; 1] = [TAG_EVAL_PROP];
                                h.update(tag_buf.as_slice());
                                h.update(g.stmt().as_bytes().as_slice());
                                h.update_u32_le(norm_prop.index());
                                h.update_u32_le(body_val.index());
                                return Result::Ok(Candidate::closed(h.finalize()));
                            }
                        }
                    }
                }
                ui += 1usize;
            }
            Result::Err(TacFail::NoCertificate)
        }
    }
}

/// Evaluates a closed `e returns v` goal with an explicit upper bound `max_steps` on the concrete
/// step-index witness searched for `div` callees.
#[tactic]
pub fn eval_bounded(g: &Goal, max_steps: u64, hints: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    if max_steps == 0u64 {
        return Result::Err(TacFail::Shape("eval_bounded requires max_steps > 0"));
    }
    let rules = RuleIndex::from_goal_and_hints(g, hints, false)?;
    match classify_eval_target(g)? {
        EvalTarget::Returns { callee_expr, expected } => {
            eval_returns_goal(g, callee_expr, expected, &rules, max_steps)
        }
        EvalTarget::Eq { ty, lhs, rhs } => eval_eq_goal(g, ty, lhs, rhs, &rules),
        EvalTarget::DecidableProp(_) => eval(g, hints),
    }
}
