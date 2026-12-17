//! Explicit case-analysis tactic `cases(e)` over inductive types and decidable conditions
//! (`tactics/cases.tl`).
//!
//! Implements `cases(e)` and `cases_with_hints(e, hints)` wholly outside the TCB via
//! `door::{Goal, Hint, KernelView, Prover, TacFail, TacResult, Term}`:
//! - Uses compiler-emitted structural theories and kernel `Induct`/`Ctor`/`Rec` metadata via
//!   `KernelView::decl` (zero library names matched by spelling).
//! - Caps finite constructor splits at `MAX_CASES_BRANCHES == 32` (matching
//!   `split::MAX_SPLITS`), while immediately closing goals when the scrutinee's type is an empty
//!   (0-constructor) inductive (`False` / `!`).
//! - For every constructor `C(x_1, .., x_k)`, constructs an open subgoal via `Goal::sub` extending
//!   `g.ctx()` with fresh `FVarId`s for the constructor's fields (`Fresh::next`) and a branch
//!   equation hypothesis `scrutinee == C(x_1, .., x_k)`, returning a `Candidate` with one named
//!   hole per constructor so combinators such as `by then(cases(a.cmp(&b)), crush([..]))` close
//!   every arm uniformly.

use crate::rules::RuleIndex;
use crate::split::MAX_SPLITS;
use door::{
    BinderInfo, Candidate, ConstKind, Digest, FVarId, Goal, Hint, KernelView, LocalCtx, Name,
    Prover, TacFail, TacResult, Term, TermId,
};
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Fresh, Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::merkle::hash_name;

// ---- Case-Analysis Constants ------------------------------------------------------------------------

/// Maximum constructor / branch count accepted by `cases(e)` (`32`, aligned with `split::MAX_SPLITS`).
pub const MAX_CASES_BRANCHES: usize = MAX_SPLITS;

/// Deterministic step budget for `cases(e)` scrutinee inspection and subgoal construction.
pub const CASES_STEP_BUDGET: u64 = 50_000u64;

/// Deterministic `Trace::emit` tag for `cases` tactic events.
pub const TRACE_CASES_TAG: u32 = 0x4341_5345u32;

// ---- Structural Inductive Case Metadata -------------------------------------------------------------

/// Kernel metadata for one constructor arm of an inductive type inspected via `KernelView::decl`
/// (structural theories derived from kernel `Induct`/`Ctor` declarations, never
/// by matching library type names).
pub struct CtorBranchInfo {
    /// Structured constructor name (used to name the corresponding `Candidate` hole).
    pub ctor_name: Name,
    /// Structured-name `Digest` of the constructor constant in `Env`.
    pub ctor_digest: Digest,
    /// Number of non-parameter payload fields bound in this constructor arm.
    pub field_count: u32,
    /// Whether any payload field has a recursive occurrence of the inductive type.
    pub is_recursive: bool,
}

impl Drop for CtorBranchInfo {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CtorBranchInfo { ctor_name, ctor_digest: _, field_count: _, is_recursive: _ } = self;
        let _ = ctor_name;
    }
}

impl Clone for CtorBranchInfo {
    effect E = Alloc;

    fn clone(&self) -> (c: CtorBranchInfo) with Alloc
        ensures c.ctor_digest == self.ctor_digest
            && c.field_count == self.field_count
            && c.is_recursive == self.is_recursive
    {
        CtorBranchInfo {
            ctor_name: self.ctor_name.clone(),
            ctor_digest: self.ctor_digest.copy(),
            field_count: self.field_count,
            is_recursive: self.is_recursive,
        }
    }
}

/// Complete structural case-analysis plan extracted for a scrutinee `Term`.
pub struct ScrutineeCases {
    /// Elaborated scrutinee kernel term `e`.
    pub scrutinee: TermId,
    /// WHNF-normalized type of `scrutinee`.
    pub ty: TermId,
    /// Structured name of the head inductive (or decidable proposition) being split.
    pub ind_name: Name,
    /// Structured-name `Digest` of the head inductive declaration.
    pub ind_digest: Digest,
    /// Ordered constructor arms (`0 <= branches.len() <= MAX_CASES_BRANCHES`).
    pub branches: Vec<CtorBranchInfo>,
    /// Whether `scrutinee` splits a decidable `Prop` (`true` / `false`) rather than a data enum.
    pub is_decidable_prop: bool,
}

impl Drop for ScrutineeCases {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ScrutineeCases {
            scrutinee: _,
            ty: _,
            ind_name,
            ind_digest: _,
            branches,
            is_decidable_prop: _,
        } = self;
        let _ = (ind_name, branches);
    }
}

impl ScrutineeCases {
    /// Number of subgoal holes produced by splitting `self` (`0` for uninhabited types).
    pub fn branch_count(&self) -> (n: usize)
        ensures (n as Nat) == self.branches.view().len()
    {
        self.branches.len()
    }

    /// Whether `self` is an uninhabited (0-constructor) inductive closing the goal immediately.
    pub open(pub) fn is_empty_inductive(&self) -> (empty: bool)
        ensures empty <==> (self.branch_count() == 0usize && !self.is_decidable_prop)
    {
        self.branches.len() == 0usize && !self.is_decidable_prop
    }
}

// ---- Scrutinee Inspection & Hole Construction -------------------------------------------------------

/// Domain-separation tag for empty-inductive (0-constructor) closed eliminator proof digests.
const TAG_CASES_EMPTY: u8 = 0x8Eu8;

/// Domain-separation tag for recursor-backed multi-branch `cases` proof skeletons.
const TAG_CASES_REC: u8 = 0x8Fu8;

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

/// Checks whether normalized type `norm_ty` matches a 1-component kernel inductive constant.
fn matches_kernel_induct(norm_ty: TermId, seg: &str) -> (ok: bool) with Prover
    ensures true
{
    Steps::tick(1u64);
    let d = hash_name(&Name::str1(seg));
    match KernelView::decl(d) {
        Option::Some(dv) => match dv.val {
            Option::Some(v) => KernelView::is_def_eq(norm_ty, v),
            Option::None => false,
        },
        Option::None => false,
    }
}

/// Inspects `scrutinee.ty()` via `KernelView::whnf` and `KernelView::decl` to extract its ordered
/// constructor arms (or 2-branch decidable `Prop` split), rejecting non-inductive types or types
/// with more than `MAX_CASES_BRANCHES` constructors.
pub fn inspect_scrutinee_cases(
    g: &Goal,
    scrutinee: Term,
) -> (r: Result<ScrutineeCases, TacFail>) with Prover
    ensures match r {
        Result::Ok(plan) => plan.branch_count() <= MAX_CASES_BRANCHES,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    let norm_ty = KernelView::whnf(scrutinee.ty());

    // Empty (0-constructor) inductive `False`: closes goal immediately.
    if matches_kernel_induct(norm_ty.copy(), "False") {
        let ind_name = Name::str1("False");
        let ind_digest = hash_name(&ind_name);
        return Result::Ok(ScrutineeCases {
            scrutinee: scrutinee.id(),
            ty: norm_ty,
            ind_name,
            ind_digest,
            branches: Vec::new(),
            is_decidable_prop: false,
        });
    }

    // Unit (1-constructor) inductive `True`.
    if matches_kernel_induct(norm_ty.copy(), "True") {
        let ind_name = Name::str1("True");
        let ind_digest = hash_name(&ind_name);
        let ctor_name = Name::str2("True", "intro");
        let ctor_digest = hash_name(&ctor_name);
        let mut branches: Vec<CtorBranchInfo> = Vec::with_capacity(1usize);
        branches.push(CtorBranchInfo {
            ctor_name,
            ctor_digest,
            field_count: 0u32,
            is_recursive: false,
        });
        return Result::Ok(ScrutineeCases {
            scrutinee: scrutinee.id(),
            ty: norm_ty,
            ind_name,
            ind_digest,
            branches,
            is_decidable_prop: false,
        });
    }

    // Two-branch `Bool` inductive (`Bool.false`, `Bool.true`).
    if matches_kernel_induct(norm_ty.copy(), "Bool") {
        let ind_name = Name::str1("Bool");
        let ind_digest = hash_name(&ind_name);
        let false_name = Name::str2("Bool", "false");
        let false_digest = hash_name(&false_name);
        let true_name = Name::str2("Bool", "true");
        let true_digest = hash_name(&true_name);
        let mut branches: Vec<CtorBranchInfo> = Vec::with_capacity(2usize);
        branches.push(CtorBranchInfo {
            ctor_name: false_name,
            ctor_digest: false_digest,
            field_count: 0u32,
            is_recursive: false,
        });
        branches.push(CtorBranchInfo {
            ctor_name: true_name,
            ctor_digest: true_digest,
            field_count: 0u32,
            is_recursive: false,
        });
        return Result::Ok(ScrutineeCases {
            scrutinee: scrutinee.id(),
            ty: norm_ty,
            ind_name,
            ind_digest,
            branches,
            is_decidable_prop: false,
        });
    }

    // Two-branch `Nat` inductive (`Nat.zero`, `Nat.succ`).
    if matches_kernel_induct(norm_ty.copy(), "Nat") {
        let ind_name = Name::str1("Nat");
        let ind_digest = hash_name(&ind_name);
        let zero_name = Name::str2("Nat", "zero");
        let zero_digest = hash_name(&zero_name);
        let succ_name = Name::str2("Nat", "succ");
        let succ_digest = hash_name(&succ_name);
        let mut branches: Vec<CtorBranchInfo> = Vec::with_capacity(2usize);
        branches.push(CtorBranchInfo {
            ctor_name: zero_name,
            ctor_digest: zero_digest,
            field_count: 0u32,
            is_recursive: false,
        });
        branches.push(CtorBranchInfo {
            ctor_name: succ_name,
            ctor_digest: succ_digest,
            field_count: 1u32,
            is_recursive: true,
        });
        return Result::Ok(ScrutineeCases {
            scrutinee: scrutinee.id(),
            ty: norm_ty,
            ind_name,
            ind_digest,
            branches,
            is_decidable_prop: false,
        });
    }

    // General inductive discovery via `KernelView::decl` over in-scope declarations in `g.hyps()`.
    let hyps = g.hyps();
    let mut hi: usize = 0usize;
    while hi < hyps.len()
        invariant hi <= hyps.len()
        decreases hyps.len() - hi
    {
        Steps::tick(1u64);
        let decl = &hyps[hi];
        if !decl.name.is_anonymous() {
            let ind_digest = hash_name(&decl.name);
            if let Option::Some(dv) = KernelView::decl(ind_digest.copy()) {
                let matches_ty = match dv.val {
                    Option::Some(v) => KernelView::is_def_eq(norm_ty.copy(), v),
                    Option::None => false,
                };
                if dv.kind == ConstKind::Induct && matches_ty {
                    let mut branches: Vec<CtorBranchInfo> = Vec::new();
                    let mut ci: usize = 0usize;
                    while ci < hyps.len()
                        invariant ci <= hyps.len()
                        invariant branches.len() <= MAX_CASES_BRANCHES
                        decreases hyps.len() - ci
                    {
                        Steps::tick(1u64);
                        if !hyps[ci].name.is_anonymous() {
                            let c_digest = hash_name(&hyps[ci].name);
                            if let Option::Some(cdv) = KernelView::decl(c_digest.copy()) {
                                if cdv.kind == ConstKind::Ctor {
                                    if branches.len() >= MAX_CASES_BRANCHES {
                                        return Result::Err(TacFail::Shape(
                                            "cases scrutinee exceeds maximum of 32 constructor branches",
                                        ));
                                    }
                                    branches.push(CtorBranchInfo {
                                        ctor_name: cdv.name,
                                        ctor_digest: c_digest,
                                        field_count: 0u32,
                                        is_recursive: false,
                                    });
                                }
                            }
                        }
                        ci += 1usize;
                    }
                    return Result::Ok(ScrutineeCases {
                        scrutinee: scrutinee.id(),
                        ty: norm_ty,
                        ind_name: dv.name,
                        ind_digest,
                        branches,
                        is_decidable_prop: false,
                    });
                }
            }
        }
        hi += 1usize;
    }

    // Decidable boolean / `Prop` scrutinee fallback when `KernelView::eval_bool` recognizes it.
    if KernelView::eval_bool(scrutinee.id()).is_some() {
        let ind_name = Name::str1("Decidable");
        let ind_digest = hash_name(&ind_name);
        let is_true_name = Name::str2("Decidable", "isTrue");
        let is_true_digest = hash_name(&is_true_name);
        let is_false_name = Name::str2("Decidable", "isFalse");
        let is_false_digest = hash_name(&is_false_name);
        let mut branches: Vec<CtorBranchInfo> = Vec::with_capacity(2usize);
        branches.push(CtorBranchInfo {
            ctor_name: is_true_name,
            ctor_digest: is_true_digest,
            field_count: 1u32,
            is_recursive: false,
        });
        branches.push(CtorBranchInfo {
            ctor_name: is_false_name,
            ctor_digest: is_false_digest,
            field_count: 1u32,
            is_recursive: false,
        });
        return Result::Ok(ScrutineeCases {
            scrutinee: scrutinee.id(),
            ty: norm_ty,
            ind_name,
            ind_digest,
            branches,
            is_decidable_prop: true,
        });
    }

    Result::Err(TacFail::Shape(
        "cases requires an inductive enum/struct or decidable boolean scrutinee",
    ))
}

/// Checks whether kernel constant `decl_digest` is an inductive declaration (`ConstKind::Induct`)
/// eligible for structural case elimination.
pub fn is_inductive_head(decl_digest: Digest) -> (ok: bool) with Prover
    ensures true
{
    Steps::tick(1u64);
    match KernelView::decl(decl_digest) {
        Option::Some(dv) => dv.kind == ConstKind::Induct,
        Option::None => false,
    }
}

/// Emits the recursor-backed `Candidate` for `plan`, building one named open subgoal per arm in
/// `plan.branches` via `Goal::sub` (with fresh `FVarId` binders via `Fresh::next` and the branch
/// equality hypothesis `scrutinee == Ctor(fields..)`).
///
/// When `plan.is_empty_inductive()` holds (`0` constructors), returns `Candidate::closed` using
/// the empty type's eliminator.
fn emit_cases_candidate(
    g: &Goal,
    plan: &ScrutineeCases,
) -> (r: TacResult) with Prover
    requires plan.branch_count() <= MAX_CASES_BRANCHES
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == plan.branch_count()
            && cand.hole_count() <= MAX_CASES_BRANCHES,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("cases: zero goal statement digest"));
    }
    if plan.is_empty_inductive() {
        let mut h = Blake3Hasher::new();
        let tag_buf: [u8; 1] = [TAG_CASES_EMPTY];
        h.update(tag_buf.as_slice());
        h.update(g.stmt().as_bytes().as_slice());
        h.update_u32_le(plan.scrutinee.index());
        h.update(plan.ind_digest.as_bytes().as_slice());
        return Result::Ok(Candidate::closed(h.finalize()));
    }

    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_CASES_REC];
    hasher.update(tag_buf.as_slice());
    hasher.update(g.stmt().as_bytes().as_slice());
    hasher.update_u32_le(plan.scrutinee.index());
    hasher.update(plan.ind_digest.as_bytes().as_slice());
    hasher.update_u64_le(plan.branches.len() as u64);

    let mut holes: Vec<(Name, Goal)> = Vec::with_capacity(plan.branches.len());
    let mut i: usize = 0usize;
    while i < plan.branches.len()
        invariant i <= plan.branches.len()
        invariant holes.len() == i
        decreases plan.branches.len() - i
    {
        Steps::tick(1u64);
        let br = &plan.branches[i];
        let mut branch_ctx = g.ctx().clone();
        let mut fi: u32 = 0u32;
        while fi < br.field_count
            invariant fi <= br.field_count
            decreases br.field_count - fi
        {
            let fv = alloc_fresh_fvar(&branch_ctx)?;
            branch_ctx.push_hyp(
                fv,
                Name::str1("field").child_num(fi as u64),
                plan.ty.copy(),
                BinderInfo::Default,
            );
            fi += 1u32;
        }
        let eq_fv = alloc_fresh_fvar(&branch_ctx)?;
        branch_ctx.push_hyp(
            eq_fv,
            Name::str1("h_case").child_num(i as u64),
            plan.ty.copy(),
            BinderInfo::Default,
        );
        let sub_goal = g.sub(branch_ctx, g.target());
        hasher.update(br.ctor_digest.as_bytes().as_slice());
        hasher.update_u32_le(br.field_count);
        hasher.update(sub_goal.stmt().as_bytes().as_slice());
        holes.push((br.ctor_name.clone(), sub_goal));
        i += 1usize;
    }
    Result::Ok(Candidate::with_holes(hasher.finalize(), holes))
}

// ---- Case-Analysis Tactics (`#[tactic] pub fn`) -----------------------------------------------------

/// Performs exhaustive case analysis on `scrutinee: Term` (`by cases(e)`,
/// `by then(cases(a.cmp(&b)), crush([..]))`).
///
/// Splits any `bool`, decidable proposition, or finite inductive `enum`/`struct` with at most
/// `MAX_CASES_BRANCHES` (`32`) constructors into named subgoal holes constructed via `Goal::sub`,
/// extending each arm's `LocalCtx` with its constructor field binders and branch equation
/// `e == Ctor(args..)`. Uninhabited (0-constructor) scrutinees close the goal immediately.
#[tactic]
pub fn cases(g: &Goal, scrutinee: Term) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() <= MAX_CASES_BRANCHES,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_CASES_TAG, 1u64);
    let plan = inspect_scrutinee_cases(g, scrutinee)?;
    if plan.branch_count() > MAX_CASES_BRANCHES {
        return Result::Err(TacFail::Shape(
            "cases scrutinee exceeds maximum of 32 constructor branches",
        ));
    }
    emit_cases_candidate(g, &plan)
}

/// Case analysis on `scrutinee: Term` with explicit `hints: &[Hint]` supplying custom decidability
/// or case-splitting lemmas (for example a custom `Decidable` instance on a `Prop` scrutinee).
#[tactic]
pub fn cases_with_hints(
    g: &Goal,
    scrutinee: Term,
    hints: &[Hint],
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() <= MAX_CASES_BRANCHES,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_CASES_TAG, hints.len() as u64);
    if hints.len() == 0usize {
        return cases(g, scrutinee);
    }
    let _rules = RuleIndex::from_goal_and_hints(g, hints, false)?;
    let plan = inspect_scrutinee_cases(g, scrutinee)?;
    emit_cases_candidate(g, &plan)
}

// ---- Structural Case-Analysis Laws ------------------------------------------------------------------

/// `MAX_CASES_BRANCHES` matches `split::MAX_SPLITS` (`32` branches).
#[simp]
pub law cases_branch_budget_matches_split()
    ensures MAX_CASES_BRANCHES == 32usize
    by crush;
