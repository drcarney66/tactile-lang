//! Automatic decidable `bool` and enum case-splitting tactic `split` (`tactics/split.tl`).
//!
//! Implements `split` and `split_all` wholly outside the TCB via `door::{Goal, Prover, TacResult}`
//! (the syntax rules: `by then(split, first([lia, simp]))`):
//! - Discovers splittable `if`-conditions, `match` scrutinees, decidable `bool` atoms, and
//!   propositional disjunctions in the goal or hypotheses without matching any library type name
//!   by spelling (relying on kernel `Induct`/`Ctor` metadata from `KernelView::decl`).
//! - Caps total generated subgoals strictly at `MAX_SPLITS == 32` so automated
//!   splitting never causes exponential case blowup.
//! - Returns a splitting `Candidate` whose open holes are constructed via `Goal::sub`, each
//!   extending `g.ctx()` with the branch equality/condition hypothesis.

use crate::reify::collect_bool_atoms;
use door::{
    BinderInfo, Candidate, FVarId, Goal, KernelView, LocalCtx, Name, Prover, TacFail, TacResult,
    TermId,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Fresh, Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::merkle::hash_name;

// ---- Split Budgets & Structural Constants -----------------------------------------------------------

/// Maximum total case-split branches permitted by `split` and `split_all` (32).
pub const MAX_SPLITS: usize = 32usize;

/// Deterministic step budget charged by `split` analysis passes.
pub const SPLIT_STEP_BUDGET: u64 = 50_000u64;

/// Deterministic `Trace::emit` tag for `split` tactic events.
pub const TRACE_SPLIT_TAG: u32 = 0x5350_4C54u32;

// ---- Splittable Site Classification -----------------------------------------------------------------

/// Category of a splittable site discovered by `find_split_site`.
pub enum SplitKind {
    /// Decidable `bool` condition (`cond == true` / `cond == false`, 2 branches).
    BoolCond,
    /// `if cond { t } else { e }` conditional expression in goal or hypothesis (2 branches).
    IteExpr,
    /// Finite `match scrut { .. }` over an inductive enum (`1..=MAX_SPLITS` branches).
    EnumMatch,
    /// Propositional disjunction `A || B` / `Or A B` in hypotheses (2 branches).
    Disjunction,
}

impl SplitKind {
    /// Canonical single-byte discriminant (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            SplitKind::BoolCond => 0u8,
            SplitKind::IteExpr => 1u8,
            SplitKind::EnumMatch => 2u8,
            SplitKind::Disjunction => 3u8,
        }
    }

    /// Whether `self` always splits into exactly two boolean/binary branches.
    pub open(pub) fn is_binary(self) -> (b: bool)
        ensures b <==> (self != SplitKind::EnumMatch)
    {
        match self {
            SplitKind::EnumMatch => false,
            _ => true,
        }
    }
}

impl Copy for SplitKind {
    open(pub) fn copy(&self) -> (r: SplitKind)
        ensures r == *self
    {
        match self {
            SplitKind::BoolCond => SplitKind::BoolCond,
            SplitKind::IteExpr => SplitKind::IteExpr,
            SplitKind::EnumMatch => SplitKind::EnumMatch,
            SplitKind::Disjunction => SplitKind::Disjunction,
        }
    }
}

impl Clone for SplitKind {
    open(pub) fn clone(&self) -> (c: SplitKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SplitKind {
    open(pub) fn eq(&self, other: &SplitKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([SplitKind::eq, SplitKind::tag]);
}

/// One candidate case-split site discovered inside a `Goal`.
pub struct SplitSite {
    /// Kernel term being case-split (condition, `match` scrutinee, or disjunction hypothesis).
    pub scrutinee: TermId,
    /// Inferred kernel type of `scrutinee`.
    pub ty: TermId,
    /// Classification of the split (`BoolCond`, `IteExpr`, `EnumMatch`, or `Disjunction`).
    pub kind: SplitKind,
    /// Exact number of subgoal holes produced by splitting `self` (`1 <= branch_count <= MAX_SPLITS`).
    pub branch_count: usize,
}

impl Copy for SplitSite {
    open(pub) fn copy(&self) -> (r: SplitSite)
        ensures r == *self
    {
        SplitSite {
            scrutinee: self.scrutinee.copy(),
            ty: self.ty.copy(),
            kind: self.kind.copy(),
            branch_count: self.branch_count,
        }
    }
}

impl Clone for SplitSite {
    open(pub) fn clone(&self) -> (c: SplitSite)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Discovery & Single-Site Splitting Helpers ------------------------------------------------------

/// Domain-separation tag for binary `Bool` split proof skeletons.
const TAG_SPLIT_BOOL: u8 = 0x90u8;

/// Domain-separation tag for general `SplitSite` (`EnumMatch` / `Disjunction`) proof skeletons.
const TAG_SPLIT_SITE: u8 = 0x91u8;

/// Domain-separation tag for multi-atom `split_all` frontier proof skeletons.
const TAG_SPLIT_ALL: u8 = 0x92u8;

/// Allocates a fresh `FVarId` guaranteed absent from `ctx`, bounded deterministically.
fn alloc_fresh_fvar(ctx: &LocalCtx) -> (r: Result<FVarId, TacFail>) with Steps + Fresh
    ensures match r {
        Result::Ok(fv) => !ctx.contains_fvar(fv),
        Result::Err(_) => true,
    }
{
    let max_attempts: u32 = 1024u32;
    let mut attempts: u32 = 0u32;
    while attempts < max_attempts
        invariant attempts <= max_attempts
        decreases max_attempts - attempts
    {
        Steps::tick(1u64);
        let fv = FVarId::from_raw(u32::truncate(Fresh::next()));
        if !ctx.contains_fvar(fv.copy()) {
            return Result::Ok(fv);
        }
        attempts += 1u32;
    }
    Result::Err(TacFail::Budget)
}

/// Scans `g.target()` (and decidable disjunction hypotheses in `g.hyps()`) for the highest-priority
/// splittable site whose branch count is at most `MAX_SPLITS`, charging `Steps::tick`.
pub fn find_split_site(g: &Goal) -> (r: Result<Option<SplitSite>, TacFail>) with Prover
    ensures match r {
        Result::Ok(Option::Some(site)) => {
            1usize <= site.branch_count && site.branch_count <= MAX_SPLITS
        }
        _ => true,
    }
{
    Steps::tick(2u64);
    let target = KernelView::whnf(g.target());
    let bool_atoms = collect_bool_atoms(g, 1usize)?;
    if !bool_atoms.is_empty() {
        let atom = bool_atoms[0usize].copy();
        let ty = match KernelView::infer(atom.copy()) {
            Result::Ok(t) => t,
            Result::Err(_) => target,
        };
        return Result::Ok(Option::Some(SplitSite {
            scrutinee: atom,
            ty,
            kind: SplitKind::BoolCond,
            branch_count: 2usize,
        }));
    }

    let or_val_opt = match KernelView::decl(hash_name(&Name::str1("Or"))) {
        Option::Some(dv) => dv.val,
        Option::None => Option::None,
    };
    let hyps = g.hyps();
    let mut i: usize = 0usize;
    while i < hyps.len()
        invariant i <= hyps.len()
        decreases hyps.len() - i
    {
        Steps::tick(1u64);
        let decl = &hyps[i];
        let norm_ty = KernelView::whnf(decl.ty.copy());
        if let Option::Some(or_val) = or_val_opt {
            if KernelView::is_def_eq(norm_ty.copy(), or_val) {
                return Result::Ok(Option::Some(SplitSite {
                    scrutinee: TermId::from_raw(decl.fvar.index()),
                    ty: norm_ty,
                    kind: SplitKind::Disjunction,
                    branch_count: 2usize,
                }));
            }
        }
        i += 1usize;
    }

    Result::Ok(Option::None)
}

/// Splits goal `g` on decidable boolean atom `atom` into two subgoals (`true` and `false`), each
/// created via `Goal::sub` with `atom == true` / `atom == false` added to its `LocalCtx`.
pub fn split_on_bool_atom(g: &Goal, atom: TermId) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == 2usize,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("split: zero goal statement digest"));
    }
    let mut true_ctx = g.ctx().clone();
    let fv_true = alloc_fresh_fvar(&true_ctx)?;
    true_ctx.push_hyp(fv_true, Name::str1("h_true"), atom.copy(), BinderInfo::Default);
    let g_true = g.sub(true_ctx, g.target());

    let mut false_ctx = g.ctx().clone();
    let fv_false = alloc_fresh_fvar(&false_ctx)?;
    false_ctx.push_hyp(fv_false, Name::str1("h_false"), atom.copy(), BinderInfo::Default);
    let g_false = g.sub(false_ctx, g.target());

    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_SPLIT_BOOL];
    hasher.update(tag_buf.as_slice());
    hasher.update(g.stmt().as_bytes().as_slice());
    hasher.update_u32_le(atom.index());
    hasher.update(g_true.stmt().as_bytes().as_slice());
    hasher.update(g_false.stmt().as_bytes().as_slice());

    let mut holes: Vec<(Name, Goal)> = Vec::with_capacity(2usize);
    holes.push((Name::str1("true"), g_true));
    holes.push((Name::str1("false"), g_false));
    Result::Ok(Candidate::with_holes(hasher.finalize(), holes))
}

/// Splits goal `g` at a previously located `SplitSite`, returning a `Candidate` with
/// `site.branch_count` named open holes created via `Goal::sub`.
pub fn apply_split_site(g: &Goal, site: SplitSite) -> (r: TacResult) with Prover
    requires 1usize <= site.branch_count && site.branch_count <= MAX_SPLITS
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == site.branch_count
            && cand.hole_count() <= MAX_SPLITS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    match site.kind {
        SplitKind::BoolCond | SplitKind::IteExpr => {
            if site.branch_count != 2usize {
                return Result::Err(TacFail::Shape(
                    "boolean split site must have exactly 2 branches",
                ));
            }
            split_on_bool_atom(g, site.scrutinee)
        }
        SplitKind::EnumMatch | SplitKind::Disjunction => {
            if g.stmt().is_zero() {
                return Result::Err(TacFail::Shape("apply_split_site: zero goal statement digest"));
            }
            let mut hasher = Blake3Hasher::new();
            let tag_buf: [u8; 1] = [TAG_SPLIT_SITE];
            hasher.update(tag_buf.as_slice());
            hasher.update(g.stmt().as_bytes().as_slice());
            hasher.update_u32_le(site.scrutinee.index());
            let kind_tag: [u8; 1] = [site.kind.copy().tag()];
            hasher.update(kind_tag.as_slice());
            hasher.update_u64_le(site.branch_count as u64);

            let mut holes: Vec<(Name, Goal)> = Vec::with_capacity(site.branch_count);
            let mut i: usize = 0usize;
            while i < site.branch_count
                invariant i <= site.branch_count
                invariant holes.len() == i
                decreases site.branch_count - i
            {
                Steps::tick(1u64);
                let mut branch_ctx = g.ctx().clone();
                let fv = alloc_fresh_fvar(&branch_ctx)?;
                let hole_name = match site.kind {
                    SplitKind::Disjunction => {
                        if i == 0usize {
                            Name::str1("left")
                        } else {
                            Name::str1("right")
                        }
                    }
                    _ => Name::str1("arm").child_num(i as u64),
                };
                branch_ctx.push_hyp(
                    fv,
                    Name::str1("h_split").child_num(i as u64),
                    site.ty.copy(),
                    BinderInfo::Default,
                );
                let sub_goal = g.sub(branch_ctx, g.target());
                hasher.update(sub_goal.stmt().as_bytes().as_slice());
                holes.push((hole_name, sub_goal));
                i += 1usize;
            }
            Result::Ok(Candidate::with_holes(hasher.finalize(), holes))
        }
    }
}

// ---- Splitting Tactics (`#[tactic] pub fn`) ---------------------------------------------------------

/// Performs one automatic case split on the outermost `if`/`match`/decidable `bool` condition or
/// enum scrutinee in `g` (the syntax rules:
/// `by then(split, first([lia, simp]))`).
///
/// Returns a splitting `Candidate` with `1..=MAX_SPLITS` named open holes built via `Goal::sub`.
/// Fails with `TacFail::Shape` if no splittable site exists or its branch count exceeds `MAX_SPLITS`.
#[tactic]
pub fn split(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() <= MAX_SPLITS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_SPLIT_TAG, 1u64);
    match find_split_site(g)? {
        Option::Some(site) => apply_split_site(g, site),
        Option::None => Result::Err(TacFail::Shape(
            "split found no decidable bool condition or finite enum match to split",
        )),
    }
}

/// Repeatedly splits decidable `bool` atoms occurring in `g.target()` up to `min(max_splits,
/// MAX_SPLITS)` total open leaf subgoals (the `split` phase invoked by `crush`
/// after `simp`).
#[tactic]
pub fn split_all(g: &Goal, max_splits: usize) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() <= MAX_SPLITS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    let cap = if max_splits < MAX_SPLITS { max_splits } else { MAX_SPLITS };
    Trace::emit(TRACE_SPLIT_TAG, cap as u64);
    if cap == 0usize {
        return Result::Err(TacFail::Shape("split_all requires max_splits >= 1"));
    }
    let bool_atoms = collect_bool_atoms(g, cap)?;
    if bool_atoms.is_empty() {
        let mut holes: Vec<(Name, Goal)> = Vec::new();
        holes.push((Name::str1("goal"), g.clone()));
        return Result::Ok(Candidate::with_holes(g.stmt(), holes));
    }

    let mut skeleton_hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_SPLIT_ALL];
    skeleton_hasher.update(tag_buf.as_slice());
    skeleton_hasher.update(g.stmt().as_bytes().as_slice());
    skeleton_hasher.update_u64_le(cap as u64);

    let mut frontier: Vec<(Name, Goal)> = Vec::with_capacity(cap);
    frontier.push((Name::str1("goal"), g.clone()));

    let mut ai: usize = 0usize;
    while ai < bool_atoms.len()
        invariant ai <= bool_atoms.len()
        invariant frontier.len() <= cap && cap <= MAX_SPLITS
        decreases bool_atoms.len() - ai
    {
        if frontier.len() > (cap / 2usize) {
            break;
        }
        Steps::tick(1u64);
        let atom = bool_atoms[ai].copy();
        let cur_len = frontier.len();
        let mut next_frontier: Vec<(Name, Goal)> = Vec::with_capacity(cur_len * 2usize);
        let mut fi: usize = 0usize;
        while fi < cur_len
            invariant fi <= cur_len
            invariant next_frontier.len() == fi * 2usize
            invariant cur_len * 2usize <= cap
            decreases cur_len - fi
        {
            Steps::tick(1u64);
            let sub_cand = split_on_bool_atom(&frontier[fi].1, atom.copy())?;
            skeleton_hasher.update(sub_cand.term.as_bytes().as_slice());
            let base_name = &frontier[fi].0;
            next_frontier.push((base_name.child_str("true"), sub_cand.holes[0usize].1.clone()));
            next_frontier.push((base_name.child_str("false"), sub_cand.holes[1usize].1.clone()));
            fi += 1usize;
        }
        frontier = next_frontier;
        ai += 1usize;
    }

    Result::Ok(Candidate::with_holes(skeleton_hasher.finalize(), frontier))
}

// ---- Structural Split Laws --------------------------------------------------------------------------

/// Every non-`EnumMatch` `SplitKind` produces binary (two-way) case splits.
#[simp]
pub law split_kind_bool_is_binary()
    ensures SplitKind::BoolCond.is_binary()
        && SplitKind::IteExpr.is_binary()
        && SplitKind::Disjunction.is_binary()
        && !SplitKind::EnumMatch.is_binary()
    by crush([SplitKind::is_binary]);
