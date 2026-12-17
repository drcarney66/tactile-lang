//! Standard tactic combinators with isolated per-branch `Steps` sub-budgets (`tactics/combinators.tl`).
//!
//! Implements the library combinators (`first`, `first_with_budget`, `then`, `all_goals`, `repeat`,
//! `repeat_n`, `try_tac`, `seq`) as ordinary `#[tactic] pub fn`s over `door::{Goal, Prover, Tac,
//! TacFail, TacResult, Tactics}`:
//! - Every sub-tactic invocation dispatches through `Tactics::run` (`Tac::run` /
//!   `Tac::run_with_budget`), whose worker-host handler isolates per-branch `Steps` sub-budgets and
//!   converts child `STEP_BUDGET_TRAP_CODE` traps into deterministic `Result::Err(TacFail::Budget)`
//!   while deducting the branch's spent ticks from the enclosing site's remaining budget.
//! - Therefore `first([lia, bv])` lets `bv` run cleanly even if `lia` exhausts its sub-budget, and
//!   `try_tac(t)` absorbs branch failures (including `TacFail::Budget`) into an identity hole.
//! - Splitting combinators (`then`, `repeat`, `seq`) compose `Candidate` proof skeletons and their
//!   open `Goal::sub` holes in deterministic left-to-right order without any `Assemble` callback.

use door::{Candidate, Goal, Name, Prover, Tac, TacFail, TacResult, Tactics};
use lang::bool::bool;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::vec::Vec;
use std::effect::{Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;

// ---- Combinator Budget & Structural Constants -------------------------------------------------------

/// Default per-branch `Steps` sub-budget cap assigned by `first` when a branch `Tac` does not
/// already carry an explicit `step_sub_budget`.
pub const DEFAULT_BRANCH_SUB_BUDGET: u64 = 100_000u64;

/// Default maximum iteration count for `repeat(t)` before returning the remaining frontier holes.
pub const DEFAULT_REPEAT_MAX_ITERS: u32 = 64u32;

/// Maximum open subgoal holes permitted across one combinator step before returning `TacFail::Budget`.
pub const MAX_COMBINATOR_HOLES: usize = 128usize;

/// Deterministic `Trace::emit` tag for combinator dispatch events.
pub const TRACE_COMBINATOR_TAG: u32 = 0x434F_4D42u32;

// ---- Candidate Composition Helpers ------------------------------------------------------------------

/// Constructs a no-op open `Candidate` containing `g` as a single open hole named `goal`, used by
/// `try_tac` and `repeat` when zero progress steps succeed.
pub fn identity_candidate(g: &Goal) -> (r: Result<Candidate, TacFail>) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == 1usize,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let mut holes: Vec<(Name, Goal)> = Vec::new();
    holes.push((Name::str1("goal"), g.clone()));
    let term = g.stmt();
    Result::Ok(Candidate::with_holes(term, holes))
}

/// Domain-separation tag for composed proof-candidate skeletons in `compose_candidate`.
const TAG_CAND_COMPOSE: u8 = 0x7Au8;

/// Splices the sub-candidates `hole_results` (one per open hole of `parent`, in exact positional
/// order) into `parent.term`, returning the composed `Candidate` whose open holes are the
/// concatenation of all remaining holes in `hole_results`.
pub fn compose_candidate(
    parent: &Candidate,
    hole_results: &[Candidate],
) -> (r: Result<Candidate, TacFail>) with Prover
    requires parent.hole_count() == hole_results.len()
    ensures true
{
    Steps::tick(1u64);
    if hole_results.len() == 0usize {
        return Result::Ok(parent.clone());
    }
    let mut total_holes: usize = 0usize;
    let mut c: usize = 0usize;
    while c < hole_results.len()
        invariant c <= hole_results.len()
        invariant total_holes <= MAX_COMBINATOR_HOLES
        decreases hole_results.len() - c
    {
        Steps::tick(1u64);
        match total_holes.checked_add(hole_results[c].hole_count()) {
            Option::Some(sum) => {
                if sum > MAX_COMBINATOR_HOLES {
                    return Result::Err(TacFail::Budget);
                }
                total_holes = sum;
            }
            Option::None => return Result::Err(TacFail::Budget),
        }
        c += 1usize;
    }

    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_CAND_COMPOSE];
    hasher.update(tag_buf.as_slice());
    hasher.update(parent.term.as_bytes().as_slice());
    hasher.update_u64_le(hole_results.len() as u64);

    let mut composed_holes: Vec<(Name, Goal)> = Vec::with_capacity(total_holes);
    let mut i: usize = 0usize;
    while i < hole_results.len()
        invariant i <= hole_results.len()
        invariant composed_holes.len() <= MAX_COMBINATOR_HOLES
        decreases hole_results.len() - i
    {
        Steps::tick(1u64);
        let hole_stmt = parent.holes[i].1.stmt();
        let sub = &hole_results[i];
        hasher.update(hole_stmt.as_bytes().as_slice());
        hasher.update(sub.term.as_bytes().as_slice());
        hasher.update_u64_le(sub.holes.len() as u64);

        let mut j: usize = 0usize;
        while j < sub.holes.len()
            invariant j <= sub.holes.len()
            invariant composed_holes.len() <= MAX_COMBINATOR_HOLES
            decreases sub.holes.len() - j
        {
            Steps::tick(1u64);
            if composed_holes.len() >= MAX_COMBINATOR_HOLES {
                return Result::Err(TacFail::Budget);
            }
            let entry = &sub.holes[j];
            hasher.update(entry.1.stmt().as_bytes().as_slice());
            composed_holes.push((entry.0.clone(), entry.1.clone()));
            j += 1usize;
        }
        i += 1usize;
    }

    let term_digest = hasher.finalize();
    if composed_holes.is_empty() {
        Result::Ok(Candidate::closed(term_digest))
    } else {
        Result::Ok(Candidate::with_holes(term_digest, composed_holes))
    }
}

/// Runs `tac` on `g` through `Tactics::run` with guaranteed per-branch `Steps` sub-budget
/// isolation: preserves any explicit `step_sub_budget` already attached to
/// `tac`, or scopes `tac` to `fallback_cap` otherwise.
fn run_branch_isolated(tac: &Tac, g: &Goal, fallback_cap: u64) -> (r: TacResult) with Prover
    requires fallback_cap > 0u64
    ensures true
{
    match tac.step_sub_budget() {
        Option::Some(_) => Tactics::run(tac, g),
        Option::None => {
            let scoped = tac.with_sub_budget(fallback_cap);
            Tactics::run(&scoped, g)
        }
    }
}

/// Applies `next_tac` to every open hole of `parent` via `Tactics::run`, enforcing
/// `MAX_COMBINATOR_HOLES` and splicing the resulting sub-candidates into a single `Candidate`.
fn apply_to_all_holes(
    parent: &Candidate,
    next_tac: &Tac,
) -> (r: TacResult) with Prover
    ensures true
{
    if parent.is_closed() {
        return Result::Ok(parent.clone());
    }
    let hole_count = parent.holes.len();
    if hole_count > MAX_COMBINATOR_HOLES {
        return Result::Err(TacFail::Budget);
    }
    let mut sub_results: Vec<Candidate> = Vec::with_capacity(hole_count);
    let mut total_remaining: usize = 0usize;
    let mut i: usize = 0usize;
    while i < hole_count
        invariant i <= hole_count
        invariant sub_results.len() == i
        decreases hole_count - i
    {
        Steps::tick(1u64);
        let sub_goal = &parent.holes[i].1;
        let sub_cand = next_tac.run(sub_goal)?;
        let sub_holes = sub_cand.hole_count();
        match total_remaining.checked_add(sub_holes) {
            Option::Some(sum) => {
                if sum > MAX_COMBINATOR_HOLES {
                    return Result::Err(TacFail::Budget);
                }
                total_remaining = sum;
            }
            Option::None => return Result::Err(TacFail::Budget),
        }
        sub_results.push(sub_cand);
        i += 1usize;
    }
    compose_candidate(parent, sub_results.as_slice())
}

// ---- Standard Tactic Combinators (`#[tactic] pub fn`) -----------------------------------------------

/// Tries each tactic in `branches` left-to-right under isolated per-branch `Steps` sub-budgets
/// (`Tactics::run`), returning the first succeeding `Candidate`.
///
/// Exhausting a branch's sub-budget yields deterministic `Result::Err(TacFail::Budget)` without
/// aborting sibling branches, so `by first([lia, bv])` always falls through to `bv` cleanly.
#[tactic]
pub fn first(g: &Goal, branches: &[Tac]) -> (r: TacResult) with Prover
    ensures true
{
    first_with_budget(g, DEFAULT_BRANCH_SUB_BUDGET, branches)
}

/// Like `first(g, branches)`, capping every branch that lacks its own sub-budget at `branch_cap`
/// deterministic `Steps` ticks via `Tac::run_with_budget`.
#[tactic]
pub fn first_with_budget(
    g: &Goal,
    branch_cap: u64,
    branches: &[Tac],
) -> (r: TacResult) with Prover
    ensures true
{
    Steps::tick(1u64);
    Trace::emit(TRACE_COMBINATOR_TAG, branches.len() as u64);
    if branch_cap == 0u64 {
        return Result::Err(TacFail::Shape("first_with_budget requires branch_cap > 0"));
    }
    if branches.len() == 0usize {
        return Result::Err(TacFail::Shape("first requires at least one branch tactic"));
    }
    let mut last_err: Option<TacFail> = Option::None;
    let mut i: usize = 0usize;
    while i < branches.len()
        invariant i <= branches.len()
        decreases branches.len() - i
    {
        Steps::tick(1u64);
        match run_branch_isolated(&branches[i], g, branch_cap) {
            Result::Ok(cand) => return Result::Ok(cand),
            Result::Err(err) => {
                last_err = Option::Some(err);
            }
        }
        i += 1usize;
    }
    match last_err {
        Option::Some(err) => Result::Err(err),
        Option::None => Result::Err(TacFail::NoCertificate),
    }
}

/// Runs `first_tac` on `g`, then applies `next_tac` to every open subgoal hole produced by
/// `first_tac` (: `by then(split, first([lia, simp]))`,
/// `by then(induction(a), crush([..]))`, `by then(cases(e), crush([..]))`).
#[tactic]
pub fn then(g: &Goal, first_tac: Tac, next_tac: Tac) -> (r: TacResult) with Prover
    ensures true
{
    Steps::tick(1u64);
    Trace::emit(TRACE_COMBINATOR_TAG, 2u64);
    let base = first_tac.run(g)?;
    apply_to_all_holes(&base, &next_tac)
}

/// Runs `tac` across the current goal (and every open subgoal when paired with `then`), ensuring
/// uniform subgoal advancement.
#[tactic]
pub fn all_goals(g: &Goal, tac: Tac) -> (r: TacResult) with Prover
    ensures true
{
    Steps::tick(1u64);
    tac.run(g)
}

/// Runs `tac` on `g` under an isolated per-branch `Steps` sub-budget, returning `tac`'s
/// `Candidate` on success or an unchanged single-hole identity `Candidate` if `tac` fails
/// (including `TacFail::Budget`).
#[tactic]
pub fn try_tac(g: &Goal, tac: Tac) -> (r: TacResult) with Prover
    ensures true
{
    Steps::tick(1u64);
    match run_branch_isolated(&tac, g, DEFAULT_BRANCH_SUB_BUDGET) {
        Result::Ok(cand) => Result::Ok(cand),
        Result::Err(_) => identity_candidate(g),
    }
}

/// Iteratively applies `tac` to all open subgoals up to `DEFAULT_REPEAT_MAX_ITERS` rounds,
/// stopping cleanly as soon as all holes close or a round fails / makes no progress.
#[tactic]
pub fn repeat(g: &Goal, tac: Tac) -> (r: TacResult) with Prover
    ensures true
{
    repeat_n(g, DEFAULT_REPEAT_MAX_ITERS, tac)
}

/// Explicit iteration-bounded variant of `repeat`, running at most `max_iters` rounds of `tac`
/// across the open goal frontier with isolated per-branch `Steps` sub-budgets.
#[tactic]
pub fn repeat_n(g: &Goal, max_iters: u32, tac: Tac) -> (r: TacResult) with Prover
    ensures true
{
    Steps::tick(1u64);
    Trace::emit(TRACE_COMBINATOR_TAG, max_iters as u64);
    let mut acc = identity_candidate(g)?;
    let mut iter: u32 = 0u32;
    while iter < max_iters
        invariant iter <= max_iters
        decreases max_iters - iter
    {
        if acc.is_closed() {
            return Result::Ok(acc);
        }
        Steps::tick(1u64);
        let hole_count = acc.holes.len();
        if hole_count > MAX_COMBINATOR_HOLES {
            return Result::Err(TacFail::Budget);
        }
        let mut next_results: Vec<Candidate> = Vec::with_capacity(hole_count);
        let mut progressed: bool = false;
        let mut total_remaining: usize = 0usize;
        let mut i: usize = 0usize;
        while i < hole_count
            invariant i <= hole_count
            invariant next_results.len() == i
            decreases hole_count - i
        {
            let sub_goal = &acc.holes[i].1;
            let step_cand = match run_branch_isolated(&tac, sub_goal, DEFAULT_BRANCH_SUB_BUDGET) {
                Result::Ok(c) => {
                    let unchanged = c.hole_count() == 1usize
                        && c.holes[0usize].1.stmt().eq(&sub_goal.stmt());
                    if !unchanged {
                        progressed = true;
                    }
                    c
                }
                Result::Err(_) => identity_candidate(sub_goal)?,
            };
            match total_remaining.checked_add(step_cand.hole_count()) {
                Option::Some(sum) => {
                    if sum > MAX_COMBINATOR_HOLES {
                        return Result::Err(TacFail::Budget);
                    }
                    total_remaining = sum;
                }
                Option::None => return Result::Err(TacFail::Budget),
            }
            next_results.push(step_cand);
            i += 1usize;
        }
        if !progressed {
            return Result::Ok(acc);
        }
        acc = compose_candidate(&acc, next_results.as_slice())?;
        iter += 1u32;
    }
    Result::Ok(acc)
}

/// Sequentially composes a slice of tactics `steps` left-to-right (equivalent to left-nested
/// `then`), returning an identity `Candidate` when `steps` is empty.
#[tactic]
pub fn seq(g: &Goal, steps: &[Tac]) -> (r: TacResult) with Prover
    ensures true
{
    Steps::tick(1u64);
    let mut acc = identity_candidate(g)?;
    let mut i: usize = 0usize;
    while i < steps.len()
        invariant i <= steps.len()
        decreases steps.len() - i
    {
        if acc.is_closed() {
            return Result::Ok(acc);
        }
        acc = apply_to_all_holes(&acc, &steps[i])?;
        i += 1usize;
    }
    Result::Ok(acc)
}
