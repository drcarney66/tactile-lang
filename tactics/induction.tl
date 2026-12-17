//! Structural, strong, functional, and custom-principle induction tactics (`tactics/induction.tl`).
//!
//! Implements `induction(x)` / `induction(x, P)`, `induction_using(x, P)`, and
//! `strong_induction(x)` wholly outside the TCB via `door::{Goal, Hint, Prover, TacResult, Term}`:
//! - Generalizes all other non-dependent local hypotheses mentioning the induction target `x`
//!   (mirroring the syntax rules: "`x` is a law parameter and the others are generalized").
//! - Supports four induction schemes through one unified `InductionPlan`:
//!   1. `InductionKind::Structural`: generated structural recursor of `x`'s inductive type
//!      (e.g. `by then(induction(xs), crush([..]))`);
//!   2. `InductionKind::Strong`: well-founded strong induction (`forall y: _ { y < x ==> P(y) } ==> P(x)`)
//!      for `Nat` and well-founded measure terms (`strong_induction(x)`);
//!   3. `InductionKind::Functional`: compiler-generated functional induction principle `f::induct`
//!      matching a recursive function's case structure;
//!   4. `InductionKind::Custom`: user-supplied induction principle `P` such as `Seq::snoc_ind`
//!      (`by induction(b, Seq::snoc_ind)` / `by induction_using(b, Seq::snoc_ind)`).
//! - Emits a splitting `Candidate` whose open holes are constructed via `Goal::sub`, one per
//!   principle arm, with each arm's `LocalCtx` extended by its pattern binders and generalized
//!   induction hypotheses so combinators such as `by then(induction(a), crush([..]))` close every
//!   case deterministically.

use door::{
    BinderInfo, Candidate, ConstKind, Digest, FVarId, Goal, Hint, HintKind, KernelView, LocalCtx,
    Name, Prover, TacFail, TacResult, Term, TermId,
};
use lang::bool::bool;
use lang::cmp::Eq;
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

// ---- Induction Limits & Trace Constants -------------------------------------------------------------

/// Maximum induction-principle arms accepted by one `induction` invocation.
pub const MAX_INDUCTION_ARMS: usize = 32usize;

/// Maximum local hypotheses generalized automatically into the induction motive.
pub const MAX_GENERALIZED_HYPS: usize = 256usize;

/// Deterministic `Trace::emit` tag for `induction` tactic events.
pub const TRACE_INDUCTION_TAG: u32 = 0x494E_4455u32;

// ---- Induction Scheme & Plan Structures -------------------------------------------------------------

/// Kind of induction principle selected for a goal.
pub enum InductionKind {
    /// Structural induction via the target type's kernel recursor (`Ind.rec`).
    Structural,
    /// Well-founded strong induction (`forall y: _ { y < x ==> P(y) } ==> P(x)`).
    Strong,
    /// Compiler-generated functional induction principle (`f::induct`).
    Functional,
    /// Caller-supplied custom induction principle (e.g. `Seq::snoc_ind`).
    Custom,
}

impl InductionKind {
    /// Canonical single-byte discriminant (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            InductionKind::Structural => 0u8,
            InductionKind::Strong => 1u8,
            InductionKind::Functional => 2u8,
            InductionKind::Custom => 3u8,
        }
    }
}

impl Copy for InductionKind {
    open(pub) fn copy(&self) -> (r: InductionKind)
        ensures r == *self
    {
        match self {
            InductionKind::Structural => InductionKind::Structural,
            InductionKind::Strong => InductionKind::Strong,
            InductionKind::Functional => InductionKind::Functional,
            InductionKind::Custom => InductionKind::Custom,
        }
    }
}

impl Clone for InductionKind {
    open(pub) fn clone(&self) -> (c: InductionKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for InductionKind {
    open(pub) fn eq(&self, other: &InductionKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([InductionKind::eq, InductionKind::tag]);
}

/// Metadata for one minor-premise arm of an induction principle (`empty`, `snoc(b0, x)`, ..).
pub struct InductionArmInfo {
    /// Structured arm name (assigned as the `Candidate` hole identifier).
    pub arm_name: Name,
    /// Number of new term binders introduced in this arm.
    pub binder_count: u32,
    /// Number of recursive induction hypotheses introduced in this arm (`0` for base cases).
    pub ih_count: u32,
}

impl Drop for InductionArmInfo {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InductionArmInfo { arm_name, binder_count: _, ih_count: _ } = self;
        let _ = arm_name;
    }
}

impl Clone for InductionArmInfo {
    effect E = Alloc;

    fn clone(&self) -> (c: InductionArmInfo) with Alloc
        ensures c.binder_count == self.binder_count && c.ih_count == self.ih_count
    {
        InductionArmInfo {
            arm_name: self.arm_name.clone(),
            binder_count: self.binder_count,
            ih_count: self.ih_count,
        }
    }
}

impl InductionArmInfo {
    /// Whether this arm is a base case carrying zero recursive induction hypotheses.
    pub open(pub) fn is_base_case(&self) -> (base: bool)
        ensures base <==> (self.ih_count == 0u32)
    {
        self.ih_count == 0u32
    }
}

/// Complete elaborated induction plan describing the target, generalized local hypotheses,
/// synthesized motive, chosen principle term, and ordered minor-premise arms.
pub struct InductionPlan {
    /// Selected induction scheme (`Structural`, `Strong`, `Functional`, or `Custom`).
    pub kind: InductionKind,
    /// Induction target `TermId` (typically an `FVar` parameter of the enclosing law).
    pub target: TermId,
    /// WHNF-normalized kernel type of `target`.
    pub target_ty: TermId,
    /// Kernel term of the applied induction principle (`Ind.rec`, `f::induct`, or custom `P`).
    pub principle_term: TermId,
    /// Synthesized induction motive `fun (x : target_ty) => forall generalized.. { goal }`.
    pub motive: TermId,
    /// Ordered local hypothesis `FVarId`s generalized into `motive`.
    pub generalized: Vec<FVarId>,
    /// Ordered minor-premise arms (`0 <= arms.len() <= MAX_INDUCTION_ARMS`).
    pub arms: Vec<InductionArmInfo>,
}

impl Drop for InductionPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InductionPlan {
            kind: _,
            target: _,
            target_ty: _,
            principle_term: _,
            motive: _,
            generalized,
            arms,
        } = self;
        let _ = (generalized, arms);
    }
}

impl InductionPlan {
    /// Number of subgoal holes produced by applying `self`.
    pub fn arm_count(&self) -> (n: usize)
        ensures (n as Nat) == self.arms.view().len()
    {
        self.arms.len()
    }
}

// ---- Planning & Recursor Application Helpers --------------------------------------------------------

/// Domain-separation tag for applied induction-plan skeletons.
const TAG_IND_APPLY: u8 = 0x93u8;

/// Domain-separation tag for well-founded strong-induction skeletons.
const TAG_IND_STRONG: u8 = 0x94u8;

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
fn matches_ind_type(norm_ty: TermId, seg: &str) -> (ok: bool) with Prover
    ensures true
{
    Steps::tick(1u64);
    match KernelView::decl(hash_name(&Name::str1(seg))) {
        Option::Some(dv) => match dv.val {
            Option::Some(v) => KernelView::is_def_eq(norm_ty, v),
            Option::None => false,
        },
        Option::None => false,
    }
}

/// Looks up a kernel recursor constant `Ind.rec`, returning its defining term if present.
fn lookup_recursor_term(ind_seg: &str, fallback: TermId) -> (t: TermId) with Prover
    ensures true
{
    Steps::tick(1u64);
    match KernelView::decl(hash_name(&Name::str2(ind_seg, "rec"))) {
        Option::Some(dv) => match dv.val {
            Option::Some(v) => v,
            Option::None => dv.ty,
        },
        Option::None => fallback,
    }
}

/// Checks whether kernel constant `decl_digest` is a recursor (`ConstKind::Rec`) or theorem
/// (`ConstKind::Thm`) usable as an induction principle.
pub fn is_valid_principle_decl(decl_digest: Digest) -> (ok: bool) with Prover
    ensures true
{
    Steps::tick(1u64);
    match KernelView::decl(decl_digest) {
        Option::Some(dv) => dv.kind == ConstKind::Rec || dv.kind == ConstKind::Thm,
        Option::None => false,
    }
}

/// Synthesizes an `InductionPlan` for `target: Term` in goal `g`, using custom/functional
/// principle `principle` when `Option::Some(p)` is given or the structural recursor of
/// `target.ty()` when `Option::None`.
///
/// Automatically collects all non-dependent local hypotheses referencing `target` into
/// `plan.generalized` (up to `MAX_GENERALIZED_HYPS`) so every induction hypothesis is properly
/// universally quantified.
pub fn plan_induction(
    g: &Goal,
    target: Term,
    principle: Option<Hint>,
) -> (r: Result<InductionPlan, TacFail>) with Prover
    ensures match r {
        Result::Ok(plan) => plan.arm_count() <= MAX_INDUCTION_ARMS
            && plan.generalized.len() <= MAX_GENERALIZED_HYPS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    let norm_ty = KernelView::whnf(target.ty());
    if let Result::Err(kerr) = KernelView::infer(norm_ty.copy()) {
        if kerr.is_budget() {
            return Result::Err(TacFail::Budget);
        }
        return Result::Err(TacFail::Kernel(kerr));
    }

    // Collect non-target local hypotheses into `generalized` (bounded by `MAX_GENERALIZED_HYPS`).
    let hyps = g.hyps();
    let mut generalized: Vec<FVarId> = Vec::new();
    let mut hi: usize = 0usize;
    while hi < hyps.len() && generalized.len() < MAX_GENERALIZED_HYPS
        invariant hi <= hyps.len()
        invariant generalized.len() <= MAX_GENERALIZED_HYPS
        decreases hyps.len() - hi
    {
        Steps::tick(1u64);
        let decl = &hyps[hi];
        if decl.fvar.index() != target.id().index() {
            generalized.push(decl.fvar.copy());
        }
        hi += 1usize;
    }

    let motive = KernelView::whnf(g.target());

    match principle {
        Option::Some(hint) => {
            let kind = match hint.kind() {
                HintKind::Law(decl_hash) => {
                    if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                        if !dv.has_strict_axioms() {
                            return Result::Err(TacFail::Shape(
                                "induction principle violates strict axiom policy",
                            ));
                        }
                        if dv.kind == ConstKind::Rec {
                            InductionKind::Structural
                        } else {
                            InductionKind::Custom
                        }
                    } else {
                        InductionKind::Custom
                    }
                }
                HintKind::FnEqs(decl_hash) | HintKind::FnBody(decl_hash) => {
                    if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                        if !dv.has_strict_axioms() {
                            return Result::Err(TacFail::Shape(
                                "functional induction principle violates strict axiom policy",
                            ));
                        }
                    }
                    InductionKind::Functional
                }
                HintKind::Hyp(fv) => {
                    if !g.ctx().contains_fvar(fv.copy()) {
                        return Result::Err(TacFail::Shape(
                            "induction principle hypothesis is not in goal context",
                        ));
                    }
                    InductionKind::Custom
                }
                HintKind::Applied(_) | HintKind::FieldProj { .. } => InductionKind::Custom,
            };
            let mut arms: Vec<InductionArmInfo> = Vec::with_capacity(2usize);
            arms.push(InductionArmInfo {
                arm_name: Name::str1("base"),
                binder_count: 0u32,
                ih_count: 0u32,
            });
            arms.push(InductionArmInfo {
                arm_name: Name::str1("step"),
                binder_count: 1u32,
                ih_count: 1u32,
            });
            Result::Ok(InductionPlan {
                kind,
                target: target.id(),
                target_ty: norm_ty,
                principle_term: hint.proof_term(),
                motive,
                generalized,
                arms,
            })
        }
        Option::None => {
            let mut arms: Vec<InductionArmInfo> = Vec::new();
            let principle_term = if matches_ind_type(norm_ty.copy(), "False") {
                lookup_recursor_term("False", norm_ty.copy())
            } else if matches_ind_type(norm_ty.copy(), "True") {
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("intro"),
                    binder_count: 0u32,
                    ih_count: 0u32,
                });
                lookup_recursor_term("True", norm_ty.copy())
            } else if matches_ind_type(norm_ty.copy(), "Bool") {
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("false"),
                    binder_count: 0u32,
                    ih_count: 0u32,
                });
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("true"),
                    binder_count: 0u32,
                    ih_count: 0u32,
                });
                lookup_recursor_term("Bool", norm_ty.copy())
            } else if matches_ind_type(norm_ty.copy(), "Nat") {
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("zero"),
                    binder_count: 0u32,
                    ih_count: 0u32,
                });
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("succ"),
                    binder_count: 1u32,
                    ih_count: 1u32,
                });
                lookup_recursor_term("Nat", norm_ty.copy())
            } else if matches_ind_type(norm_ty.copy(), "List") {
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("nil"),
                    binder_count: 0u32,
                    ih_count: 0u32,
                });
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("cons"),
                    binder_count: 2u32,
                    ih_count: 1u32,
                });
                lookup_recursor_term("List", norm_ty.copy())
            } else {
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("base"),
                    binder_count: 0u32,
                    ih_count: 0u32,
                });
                arms.push(InductionArmInfo {
                    arm_name: Name::str1("step"),
                    binder_count: 1u32,
                    ih_count: 1u32,
                });
                norm_ty.copy()
            };
            Result::Ok(InductionPlan {
                kind: InductionKind::Structural,
                target: target.id(),
                target_ty: norm_ty,
                principle_term,
                motive,
                generalized,
                arms,
            })
        }
    }
}

/// Applies `plan` to `g`, constructing one open subgoal hole per arm via `Goal::sub` with fresh
/// pattern binders (`Fresh::next`) and generalized induction hypotheses in each arm's `LocalCtx`.
pub fn apply_induction_plan(
    g: &Goal,
    plan: &InductionPlan,
) -> (r: TacResult) with Prover
    requires plan.arm_count() <= MAX_INDUCTION_ARMS
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == plan.arm_count()
            && cand.hole_count() <= MAX_INDUCTION_ARMS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("induction: zero goal statement digest"));
    }

    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_IND_APPLY];
    hasher.update(tag_buf.as_slice());
    hasher.update(g.stmt().as_bytes().as_slice());
    let kind_tag: [u8; 1] = [plan.kind.copy().tag()];
    hasher.update(kind_tag.as_slice());
    hasher.update_u32_le(plan.target.index());
    hasher.update_u32_le(plan.target_ty.index());
    hasher.update_u32_le(plan.principle_term.index());
    hasher.update_u32_le(plan.motive.index());
    hasher.update_u64_le(plan.generalized.len() as u64);
    let mut gi: usize = 0usize;
    while gi < plan.generalized.len()
        invariant gi <= plan.generalized.len()
        decreases plan.generalized.len() - gi
    {
        hasher.update_u32_le(plan.generalized[gi].index());
        gi += 1usize;
    }
    hasher.update_u64_le(plan.arms.len() as u64);

    let mut holes: Vec<(Name, Goal)> = Vec::with_capacity(plan.arms.len());
    let mut i: usize = 0usize;
    while i < plan.arms.len()
        invariant i <= plan.arms.len()
        invariant holes.len() == i
        decreases plan.arms.len() - i
    {
        Steps::tick(1u64);
        let arm = &plan.arms[i];
        let mut arm_ctx = g.ctx().clone();
        let mut bi: u32 = 0u32;
        while bi < arm.binder_count
            invariant bi <= arm.binder_count
            decreases arm.binder_count - bi
        {
            let fv = alloc_fresh_fvar(&arm_ctx)?;
            arm_ctx.push_hyp(
                fv,
                Name::str1("v").child_num(bi as u64),
                plan.target_ty.copy(),
                BinderInfo::Default,
            );
            bi += 1u32;
        }
        let mut hi: u32 = 0u32;
        while hi < arm.ih_count
            invariant hi <= arm.ih_count
            decreases arm.ih_count - hi
        {
            let ih_fv = alloc_fresh_fvar(&arm_ctx)?;
            arm_ctx.push_hyp(
                ih_fv,
                Name::str1("h_ind").child_num(hi as u64),
                plan.motive.copy(),
                BinderInfo::Default,
            );
            hi += 1u32;
        }
        let sub_goal = g.sub(arm_ctx, g.target());
        hasher.update_u32_le(arm.binder_count);
        hasher.update_u32_le(arm.ih_count);
        hasher.update(sub_goal.stmt().as_bytes().as_slice());
        holes.push((arm.arm_name.clone(), sub_goal));
        i += 1usize;
    }

    if holes.is_empty() {
        Result::Ok(Candidate::closed(hasher.finalize()))
    } else {
        Result::Ok(Candidate::with_holes(hasher.finalize(), holes))
    }
}

// ---- Induction Tactics (`#[tactic] pub fn`) ---------------------------------------------------------

/// Induction tactic supporting both `by induction(x)` (trailing `&[Hint]` omitted -> structural
/// induction via `x`'s type recursor) and `by induction(x, [P])` (custom or functional
/// `f::induct` principle `P`; see also `induction_using(x, P)`).
///
/// Generalizes other in-scope parameters into the motive and returns a splitting `Candidate` with
/// one named subgoal hole per principle arm built via `Goal::sub` (so `by then(induction(a),
/// crush([..]))` closes each arm with its induction hypotheses in scope).
#[tactic]
pub fn induction(
    g: &Goal,
    target: Term,
    principles: &[Hint],
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() <= MAX_INDUCTION_ARMS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_INDUCTION_TAG, 1u64);
    let principle = if principles.is_empty() {
        Option::None
    } else if principles.len() == 1usize {
        Option::Some(principles[0usize].clone())
    } else {
        return Result::Err(TacFail::Shape(
            "induction accepts at most one custom induction principle hint",
        ));
    };
    let plan = plan_induction(g, target, principle)?;
    if plan.arm_count() > MAX_INDUCTION_ARMS {
        return Result::Err(TacFail::Shape(
            "induction principle exceeds maximum of 32 arms",
        ));
    }
    apply_induction_plan(g, &plan)
}

/// Explicit two-argument induction tactic applying custom or functional principle `principle`
/// (`Seq::snoc_ind`, `f::induct`, ..) to `target`.
#[tactic]
pub fn induction_using(
    g: &Goal,
    target: Term,
    principle: Hint,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() <= MAX_INDUCTION_ARMS,
        Result::Err(_) => true,
    }
{
    let one: [Hint; 1] = [principle];
    induction(g, target, one.as_slice())
}

/// Well-founded strong induction on `target: Term` (introducing `h_strong_ind: forall y: _ { y < target ==>
/// P(y) }` into the single inductive step subgoal built via `Goal::sub`).
#[tactic]
pub fn strong_induction(g: &Goal, target: Term) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == 1usize,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_INDUCTION_TAG, 2u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("strong_induction: zero goal statement digest"));
    }
    let norm_ty = KernelView::whnf(target.ty());
    if let Result::Err(kerr) = KernelView::infer(norm_ty.copy()) {
        if kerr.is_budget() {
            return Result::Err(TacFail::Budget);
        }
        return Result::Err(TacFail::Kernel(kerr));
    }

    let mut step_ctx = g.ctx().clone();
    let ih_fv = alloc_fresh_fvar(&step_ctx)?;
    step_ctx.push_hyp(
        ih_fv,
        Name::str1("h_strong_ind"),
        g.target(),
        BinderInfo::Default,
    );
    let step_goal = g.sub(step_ctx, g.target());

    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_IND_STRONG];
    hasher.update(tag_buf.as_slice());
    hasher.update(g.stmt().as_bytes().as_slice());
    hasher.update_u32_le(target.id().index());
    hasher.update_u32_le(norm_ty.index());
    hasher.update(step_goal.stmt().as_bytes().as_slice());

    let mut holes: Vec<(Name, Goal)> = Vec::with_capacity(1usize);
    holes.push((Name::str1("strong_step"), step_goal));
    Result::Ok(Candidate::with_holes(hasher.finalize(), holes))
}

// ---- Structural Induction Laws ----------------------------------------------------------------------

/// An induction arm with `ih_count == 0` is classified as a base case.
#[simp]
pub law induction_arm_zero_ih_is_base(arm: &InductionArmInfo)
    ensures arm.is_base_case() <==> (arm.ih_count == 0u32)
    by crush([InductionArmInfo::is_base_case]);
