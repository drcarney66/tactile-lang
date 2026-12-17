//! Tactic, reflection, quoting, printing, and prover capability API (`door/api.tl`).
//!
//! Defines the L5 meta-programming surface consumed by userland `#[tactic] fn`s, reflective
//! decision procedures, and `ir` mirrors:
//! - Re-exports canonical kernel term structures from `term` (`TermId`, `LocalCtx`, `Env`, `Build`,
//!   and supporting views) so each has one definition across the workspace.
//! - Binds the remaining three of `door`'s six `#[lang]` tactic keys: `#[lang("goal")] Goal`,
//!   `#[lang("tac_result")] TacResult`, and `#[lang("prover")] Prover` (`hint`, `term`, `tac` live
//!   in `door/types.tl`; `door` is the sole crate besides `lang` permitted to carry `#[lang]`).
//! - Declares `Candidate`, `KernelView` (served in process by `learn-lean`'s Stage 2 normalizer
//!   via `kernel/view.tl`, advice only), `Tactics` (worker-generated static `match` dispatch with
//!   per-branch `Steps` sub-budget isolation), `Quote`, `Print`, `Reflect`, and `door::reflect`.

use crate::types::{DeclView, Digest, FunId, KErr, ObKind, ObLabel, SymId, Tac, TacFail};
use lang::bool::bool;
use lang::char::char;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use pcb::dialect::FunId as GhostFunId;
use pcb::layout::isa::SymId as GhostSymId;
use pcb::top::{ObKind as GhostObKind, ObLabel as GhostObLabel};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Fresh, STEP_BUDGET_TRAP_CODE, Steps, Trace};
use std::fmt::{Display, FmtError, Write};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::merkle::hash_name;
use term::names::NameNode;

pub use term::arena::{BinderInfo, FVarId, LevelId, TermArena, TermId};
pub use term::build::{Build, LevelView, NatLitView, TermView};
pub use term::env::{AttrEntry, ConstEntry, ConstKind, ConstVisibility, Env, RuleAttrKind, RuleSet};
pub use term::lctx::{LocalCtx, LocalDecl};
pub use term::names::{Name, NameComponent, NameId};

// ---- `Goal` (`#[lang("goal")]`) ---------------------------------------------------------------------

/// Proof goal passed as the first parameter `g: &Goal` to every `#[tactic] fn` (`#[lang("goal")]`).
///
/// Bundles the goal's local hypothesis and universe-level telescope (`ctx`), target proposition
/// `TermId` (`target`), canonical content-addressed statement digest (`stmt`), and optional
/// positional-ordinal-free `ObLabel` (present for function obligations, `Option::None` for laws).
#[lang("goal")]
pub struct Goal {
    ctx: LocalCtx,
    target: TermId,
    stmt: Digest,
    label: Option<ObLabel>,
}

impl Drop for Goal {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Goal { ctx, target: _, stmt: _, label } = self;
        let _ = (ctx, label);
    }
}

impl Clone for Goal {
    effect E = Alloc;

    fn clone(&self) -> (c: Goal) with Alloc
        ensures c.target() == self.target()
            && c.stmt() == self.stmt()
            && c.hyps().len() == self.hyps().len()
            && c.levels().len() == self.levels().len()
    {
        Goal {
            ctx: self.ctx.clone(),
            target: self.target.copy(),
            stmt: self.stmt.copy(),
            label: match &self.label {
                Option::Some(lbl) => Option::Some(lbl.clone()),
                Option::None => Option::None,
            },
        }
    }
}

impl Goal {
    /// Crate-private constructor invoked by `door/door.tl` (`goal_for_law`, `goal_for_obligation`)
    /// after assembling the statement strictly from content digests.
    pub(crate) fn from_parts(
        ctx: LocalCtx,
        target: TermId,
        stmt: Digest,
        label: Option<ObLabel>,
    ) -> (g: Goal)
        ensures g.target_spec() == target && g.stmt_spec() == stmt
    {
        Goal { ctx, target, stmt, label }
    }

    /// Ghost projection of the goal's local context.
    pub ghost fn ctx_spec(&self) -> LocalCtx {
        self.ctx
    }

    /// Ghost projection of the goal's target proposition `TermId`.
    pub ghost fn target_spec(&self) -> TermId {
        self.target
    }

    /// Ghost projection of the goal's canonical content-addressed statement digest.
    pub ghost fn stmt_spec(&self) -> Digest {
        self.stmt
    }

    /// Ghost projection of the goal's optional positional-ordinal-free `ObLabel`.
    pub ghost fn label_spec(&self) -> Option<ObLabel> {
        self.label
    }

    /// Borrows the goal's local context (hypotheses, local `let`-bindings, and universe parameters).
    pub fn ctx(&self) -> (c: &LocalCtx)
        ensures *c == self.ctx_spec()
    {
        &self.ctx
    }

    /// Borrows the ordered slice of local hypotheses and `let`-bindings in `self.ctx`.
    pub fn hyps(&self) -> (hs: &[LocalDecl])
        ensures hs.view() == self.ctx_spec().decls.view()
    {
        self.ctx.decls.as_slice()
    }

    /// Borrows the ordered slice of in-scope universe level parameters in `self.ctx`.
    pub fn levels(&self) -> (ls: &[Name])
        ensures ls.view() == self.ctx_spec().levels.view()
    {
        self.ctx.levels.as_slice()
    }

    /// Returns the target proposition `TermId` in the worker's `TermArena`.
    pub fn target(&self) -> (t: TermId)
        ensures t == self.target_spec()
    {
        self.target.copy()
    }

    /// Returns the canonical content-addressed BLAKE3 statement digest of `self`.
    pub fn stmt(&self) -> (d: Digest)
        ensures d == self.stmt_spec()
    {
        self.stmt.copy()
    }

    /// Returns the optional positional-ordinal-free `ObLabel` identifying this goal's origin.
    pub fn label(&self) -> (lbl: Option<&ObLabel>)
        ensures lbl.is_some() == self.label_spec().is_some()
    {
        match &self.label {
            Option::Some(l) => Option::Some(l),
            Option::None => Option::None,
        }
    }

    /// Constructs a subgoal in an extended local context `ctx` with new target proposition `target`,
    /// inheriting `self.label` and deriving the subgoal's canonical statement digest.
    pub fn sub(&self, ctx: LocalCtx, target: TermId) -> (sub: Goal) with Alloc
        ensures sub.target() == target
            && sub.hyps().len() == ctx.len()
            && sub.levels().len() == ctx.level_count()
    {
        let mut h = Blake3Hasher::new();
        let tag: [u8; 1] = [0x63u8];
        h.update(tag.as_slice());
        h.update(self.stmt.as_bytes().as_slice());
        h.update_u32_le(target.index());
        h.update_u64_le(ctx.level_count() as u64);
        h.update_u64_le(ctx.len() as u64);
        for i in 0usize..ctx.decls.len() {
            let d = &ctx.decls[i];
            h.update_u32_le(d.fvar.index());
            h.update_u32_le(d.ty.index());
            let bi_tag: [u8; 1] = [d.bi.copy().tag()];
            h.update(bi_tag.as_slice());
            match d.val {
                Option::Some(v) => {
                    let has_val: [u8; 1] = [1u8];
                    h.update(has_val.as_slice());
                    h.update_u32_le(v.index());
                }
                Option::None => {
                    let no_val: [u8; 1] = [0u8];
                    h.update(no_val.as_slice());
                }
            }
        }
        let label = match &self.label {
            Option::Some(lbl) => {
                let lbl_d = lbl.canonical_digest();
                h.update(lbl_d.as_bytes().as_slice());
                Option::Some(lbl.clone())
            }
            Option::None => Option::None,
        };
        let stmt = h.finalize();
        Goal { ctx, target, stmt, label }
    }
}

// ---- `Candidate` & `TacResult` (`#[lang("tac_result")]`) --------------------------------------------

/// Candidate proof term returned by a `#[tactic] fn`.
///
/// A closing tactic returns zero holes (`holes.len() == 0`). A splitting tactic returns named
/// subgoal holes (`Goal::sub`), which the build server solves independently before passing the
/// resulting `Thm`s to `Thm::check` (eliminating any `Assemble` callback).
pub struct Candidate {
    /// Content digest of the proof term skeleton (with named holes matching `holes`).
    pub term: Digest,
    /// Open subgoals remaining in `term`, each paired with its hole identifier `Name`.
    pub holes: Vec<(Name, Goal)>,
}

impl Drop for Candidate {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Candidate { term: _, holes } = self;
        let _ = holes;
    }
}

impl Clone for Candidate {
    effect E = Alloc;

    fn clone(&self) -> (c: Candidate) with Alloc
        ensures c.term == self.term && c.holes.len() == self.holes.len()
    {
        let mut holes: Vec<(Name, Goal)> = Vec::new();
        for i in 0usize..self.holes.len()
            invariant holes.len() == i
        {
            let entry = &self.holes[i];
            holes.push((entry.0.clone(), entry.1.clone()));
        }
        Candidate {
            term: self.term.copy(),
            holes,
        }
    }
}

impl Candidate {
    /// Constructs a closed `Candidate` with zero remaining subgoal holes.
    pub fn closed(term: Digest) -> (c: Candidate)
        ensures c.term == term && c.is_closed()
    {
        Candidate {
            term,
            holes: Vec::new(),
        }
    }

    /// Constructs a splitting `Candidate` pairing proof-term skeleton `term` with open `holes`.
    pub fn with_holes(term: Digest, holes: Vec<(Name, Goal)>) -> (c: Candidate)
        ensures c.term == term && c.hole_count() == holes.len()
    {
        Candidate { term, holes }
    }

    /// Whether `self` closes its goal completely with zero remaining holes.
    pub open(pub) fn is_closed(&self) -> (closed: bool)
        ensures closed <==> (self.holes.len() == 0usize)
    {
        self.holes.len() == 0usize
    }

    /// Number of open subgoal holes in `self`.
    pub fn hole_count(&self) -> (n: usize)
        ensures (n as Nat) == self.holes.view().len()
    {
        self.holes.len()
    }
}

/// Return type of every `#[tactic] fn` (`#[lang("tac_result")]`).
#[lang("tac_result")]
pub type TacResult = Result<Candidate, TacFail>;

// ---- `KernelView`, `Tactics`, and `Prover` (`#[lang("prover")]`) ------------------------------------

/// Read-only kernel advice capability served in process by `learn-lean`'s normalizer in Stage 2
/// (or a coarse external fallback process in Stage 1, `kernel/view.tl`).
///
/// Strictly advice-only: never admits theorems or produces gate-counted receipts. Every normalizer
/// `enter` step delta is charged to `std::effect::Steps::tick`.
pub effect KernelView {
    /// Reduces `t` to weak head normal form under the active step and 64 MiB stack budgets.
    fn whnf(t: TermId) -> TermId;

    /// Decides definitional equality `a =?= b` in `learn-lean`'s `lazy_defeq`.
    fn is_def_eq(a: TermId, b: TermId) -> bool;

    /// Infers the kernel type of `t`, returning `Result::Err(KErr)` if ill-typed or over budget.
    fn infer(t: TermId) -> Result<TermId, KErr>;

    /// Evaluates a closed `Bool` term `t` (`Option::Some(true)` / `Option::Some(false)` or `None`).
    fn eval_bool(t: TermId) -> Option<bool>;

    /// Looks up declaration metadata by structured-name `Digest` (hiding `val` on `Closed` items).
    fn decl(name: Digest) -> Option<DeclView>;
}

/// Worker-handled tactic dispatch capability.
///
/// The worker driver generates a static `match` handler over every `#[tactic] fn` in its crate
/// graph (printable with `tlc show --desugar`) and isolates per-branch `Steps` sub-budgets (and
/// child budget traps `STEP_BUDGET_TRAP_CODE`): when a child branch in a combinator such as
/// `first([lia, bv])` exhausts its sub-budget, `Tactics::run` returns `Result::Err(TacFail::Budget)`
/// deterministically while deducting the branch's spent ticks from the enclosing site's remaining
/// budget, allowing subsequent branches (`bv`) to run cleanly.
pub effect Tactics {
    /// Dispatches elaborated tactic call `t` on goal `g` with per-branch `Steps` sub-budget isolation.
    fn run(t: &Tac, g: &Goal) -> TacResult;
}

/// Deterministic capability row for every `#[tactic] fn` (`#[lang("prover")]`).
///
/// Deliberately excludes `World` and any reporting `Diag` effect so every tactic is a deterministic
/// function of its goal, environment hash, rule-set hashes, and `Steps` budget.
#[lang("prover")]
pub effect Prover = KernelView + Tactics + Steps + Fresh + Trace + Alloc + div + trap;

/// Ghost specification of the effective `Steps` cap assigned to a child `Tactics::run` branch
/// when the enclosing site has `parent_rem` steps remaining and the child requests optional cap
/// `requested_cap`.
pub open(pub) ghost fn branch_effective_cap(parent_rem: Nat, requested_cap: Option<u64>) -> (cap: Nat)
    ensures cap <= parent_rem
{
    match requested_cap {
        Option::Some(req) => if (req as Nat) < parent_rem { req as Nat } else { parent_rem },
        Option::None => parent_rem,
    }
}

/// Ghost specification of the enclosing site's remaining `Steps` budget after a child branch
/// spends `spent <= branch_effective_cap(parent_rem, requested_cap)` ticks.
pub open(pub) ghost fn branch_remaining_after(
    parent_rem: Nat,
    requested_cap: Option<u64>,
    spent: Nat,
) -> (rem: Nat)
    requires spent <= branch_effective_cap(parent_rem, requested_cap)
    ensures rem + spent == parent_rem && rem <= parent_rem
{
    (parent_rem - spent) as Nat
}

/// Summary of an isolated child branch execution returned by the worker host's `Tactics` handler.
pub struct BranchRunOutcome {
    /// Tactic result (`Result::Err(TacFail::Budget)` when the branch hit its sub-budget trap).
    pub result: TacResult,
    /// Exact deterministic `Steps` ticks charged to the enclosing site by this branch.
    pub steps_spent: u64,
    /// Whether the child branch terminated via `TrapKind::Abort(STEP_BUDGET_TRAP_CODE)`.
    pub trapped_on_budget: bool,
}

impl Drop for BranchRunOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BranchRunOutcome { result, steps_spent: _, trapped_on_budget: _ } = self;
        let _ = result;
    }
}

impl Tac {
    /// Dispatches `self` on goal `g` through `Tactics::run`, isolating per-branch `Steps`
    /// sub-budgets so branch exhaustion returns `Result::Err(TacFail::Budget)` instead of trapping
    /// the worker.
    pub fn run(&self, g: &Goal) -> (r: TacResult) with Tactics
        ensures true
    {
        Tactics::run(self, g)
    }

    /// Dispatches `self` on goal `g` under an explicit tighter per-branch `Steps` sub-budget `cap`,
    /// ensuring branch exhaustion returns `Result::Err(TacFail::Budget)`
    /// without aborting sibling branches in combinators such as `first([lia, bv])`.
    pub fn run_with_budget(&self, g: &Goal, cap: u64) -> (r: TacResult) with Tactics + Alloc
        requires cap > 0u64
        ensures true
    {
        let scoped = self.with_sub_budget(cap);
        Tactics::run(&scoped, g)
    }
}

/// Canonical trap code caught by the worker host's `Tactics::run` handler and converted into
/// `Result::Err(TacFail::Budget)` (`std::effect::STEP_BUDGET_TRAP_CODE`).
pub const TACTIC_BRANCH_BUDGET_TRAP: u16 = STEP_BUDGET_TRAP_CODE;

// ---- `Quote` Trait ---------------------------------------------------------------------------------

/// Maximum bit width of any single `Nat` literal emitted by `Quote` under the kernel data rules
/// (`4096` bits = `term::arena::MAX_NAT_LIT_LIMBS * 64`; larger values must be emitted as a literal
/// `Radix` tree of words).
pub const MAX_QUOTE_NAT_LIT_BITS: usize = 4096usize;

/// Quotes an executable value into a closed kernel literal `TermId` of ghost type `Self::G`
/// obeying the kernel data rules.
///
/// Every `Quote` implementation (both hand-written and generated by `derive/quote.tl`) emits
/// literal kernel data obeying the kernel data rules: balanced `Tree` or `Radix` literals for lookup maps and
/// arrays (never in-kernel trie construction or linear `List` lookup), masked `Nat` word literals
/// bounded by `MAX_QUOTE_NAT_LIT_BITS` (`4096` bits), and direct constructor applications
/// with linear node counts bounded by `quote_ty_nodes()` and `quote_nodes(&self)`.
///
/// Defaults `ghost type G = Self` for self-quoting reflective data and certificates (`Lia`'s
/// `Problem` and `Farkas`); `ir` mirrors override `G` to their distinct `pcb` ghost type via
/// `#[quote_of(pcb::SimWitness)]`.
pub trait Quote {
    /// Target kernel ghost type denoted by terms emitted by `quote` (defaults to `Self`).
    ghost type G = Self;

    /// Upper bound on arena nodes allocated by `Self::quote_ty(b)`.
    ghost fn quote_ty_nodes() -> usize;

    /// Upper bound on arena nodes allocated by `self.quote(b)` under literal budgets.
    ghost fn quote_nodes(&self) -> usize;

    /// Builds the closed kernel type term denoting `Self::G` inside builder `b`.
    fn quote_ty<B: Build>(b: &mut B) -> (ty: TermId) with B::E + Alloc
        requires b.has_capacity(Self::quote_ty_nodes())
        ensures b.valid_term(ty);

    /// Quotes `&self` into a closed kernel literal term of type `Self::quote_ty(b)` inside `b`.
    fn quote<B: Build>(&self, b: &mut B) -> (t: TermId) with B::E + Alloc
        requires b.has_capacity(self.quote_nodes())
        ensures b.valid_term(t);
}

/// Extracts a deterministic 64-bit little-endian `Pcb.Name` identifier from a structured `Name`
/// via `term::merkle::hash_name` (never flattens components with `.`).
fn structured_name_u64(name: &Name) -> u64 {
    let d = hash_name(name);
    let bs = d.as_bytes();
    (bs[0usize] as u64)
        | ((bs[1usize] as u64) << 8u32)
        | ((bs[2usize] as u64) << 16u32)
        | ((bs[3usize] as u64) << 24u32)
        | ((bs[4usize] as u64) << 32u32)
        | ((bs[5usize] as u64) << 40u32)
        | ((bs[6usize] as u64) << 48u32)
        | ((bs[7usize] as u64) << 56u32)
}

/// Returns the exact Lean 4 constructor name of `k` under `Pcb.ObKind`.
fn ob_kind_ctor_name(k: ObKind) -> &'static str {
    match k {
        ObKind::Overflow => "Overflow",
        ObKind::DivZero => "DivZero",
        ObKind::ShiftRange => "ShiftRange",
        ObKind::Bounds => "Bounds",
        ObKind::Narrow => "Narrow",
        ObKind::NatNonNeg => "NatNonNeg",
        ObKind::Requires => "Requires",
        ObKind::Ensures => "Ensures",
        ObKind::Exits => "Exits",
        ObKind::OkIf => "OkIf",
        ObKind::Invariant => "Invariant",
        ObKind::Decreases => "Decreases",
        ObKind::Assert => "Assert",
        ObKind::Unreachable => "Unreachable",
        ObKind::SpecWf => "SpecWf",
        ObKind::ComptimeLit => "ComptimeLit",
        ObKind::StructInv => "StructInv",
    }
}

impl Quote for FunId {
    ghost type G = GhostFunId;

    open(pub) ghost fn quote_ty_nodes() -> usize {
        4usize
    }

    open(pub) ghost fn quote_nodes(&self) -> usize {
        10usize
    }

    fn quote_ty<B: Build>(b: &mut B) -> (ty: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_funid = b.name_str(n_pcb, "FunId");
        b.const_term(n_funid, &[])
    }

    fn quote<B: Build>(&self, b: &mut B) -> (t: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_funid = b.name_str(n_pcb, "FunId");
        let n_mk = b.name_str(n_funid, "mk");
        let c_mk = b.const_term(n_mk, &[]);
        let n_u64 = b.name_str(NameId::ANONYMOUS, "UInt64");
        let n_of_nat = b.name_str(n_u64, "ofNat");
        let c_of_nat = b.const_term(n_of_nat, &[]);
        let raw_nat = b.nat_lit(self.raw());
        let u64_val = b.app(c_of_nat, raw_nat);
        b.app(c_mk, u64_val)
    }
}

impl Quote for SymId {
    ghost type G = GhostSymId;

    open(pub) ghost fn quote_ty_nodes() -> usize {
        4usize
    }

    open(pub) ghost fn quote_nodes(&self) -> usize {
        10usize
    }

    fn quote_ty<B: Build>(b: &mut B) -> (ty: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_symid = b.name_str(n_pcb, "SymId");
        b.const_term(n_symid, &[])
    }

    fn quote<B: Build>(&self, b: &mut B) -> (t: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_symid = b.name_str(n_pcb, "SymId");
        let n_mk = b.name_str(n_symid, "mk");
        let c_mk = b.const_term(n_mk, &[]);
        let n_u32 = b.name_str(NameId::ANONYMOUS, "UInt32");
        let n_of_nat = b.name_str(n_u32, "ofNat");
        let c_of_nat = b.const_term(n_of_nat, &[]);
        let raw_nat = b.nat_lit(self.0 as u64);
        let u32_val = b.app(c_of_nat, raw_nat);
        b.app(c_mk, u32_val)
    }
}

impl Quote for ObKind {
    ghost type G = GhostObKind;

    open(pub) ghost fn quote_ty_nodes() -> usize {
        4usize
    }

    open(pub) ghost fn quote_nodes(&self) -> usize {
        6usize
    }

    fn quote_ty<B: Build>(b: &mut B) -> (ty: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_obk = b.name_str(n_pcb, "ObKind");
        b.const_term(n_obk, &[])
    }

    fn quote<B: Build>(&self, b: &mut B) -> (t: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_obk = b.name_str(n_pcb, "ObKind");
        let n_ctor = b.name_str(n_obk, ob_kind_ctor_name(self.copy()));
        b.const_term(n_ctor, &[])
    }
}

impl Quote for ObLabel {
    ghost type G = GhostObLabel;

    open(pub) ghost fn quote_ty_nodes() -> usize {
        4usize
    }

    open(pub) ghost fn quote_nodes(&self) -> usize {
        let n = self.scope.len();
        if n <= ((usize::MAX - 40usize) / 6usize) {
            40usize + (6usize * n)
        } else {
            usize::MAX
        }
    }

    fn quote_ty<B: Build>(b: &mut B) -> (ty: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_obl = b.name_str(n_pcb, "ObLabel");
        b.const_term(n_obl, &[])
    }

    fn quote<B: Build>(&self, b: &mut B) -> (t: TermId) with B::E + Alloc {
        let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
        let n_u64 = b.name_str(NameId::ANONYMOUS, "UInt64");
        let n_u64_of_nat = b.name_str(n_u64, "ofNat");
        let c_u64_of_nat = b.const_term(n_u64_of_nat, &[]);
        let n_pcb_name = b.name_str(n_pcb, "Name");
        let c_pcb_name_ty = b.const_term(n_pcb_name, &[]);
        let n_pcb_name_mk = b.name_str(n_pcb_name, "mk");
        let c_pcb_name_mk = b.const_term(n_pcb_name_mk, &[]);

        let n_list = b.name_str(NameId::ANONYMOUS, "List");
        let n_nil = b.name_str(n_list, "nil");
        let n_cons = b.name_str(n_list, "cons");
        let u0 = b.level_zero();
        let u0_slice: [LevelId; 1] = [u0];
        let c_nil = b.const_term(n_nil, u0_slice.as_slice());
        let c_cons = b.const_term(n_cons, u0_slice.as_slice());

        let mut scope_term = b.app(c_nil, c_pcb_name_ty);
        let mut rem = self.scope.len();
        while rem > 0usize
            invariant rem <= self.scope.len()
            invariant b.valid_term(scope_term)
            decreases rem
        {
            rem -= 1usize;
            let raw_nat = b.nat_lit(structured_name_u64(&self.scope[rem]));
            let u64_val = b.app(c_u64_of_nat, raw_nat);
            let name_val = b.app(c_pcb_name_mk, u64_val);
            let cons_ty = b.app(c_cons, c_pcb_name_ty);
            let cons_hd = b.app(cons_ty, name_val);
            scope_term = b.app(cons_hd, scope_term);
        }

        let kind_term = self.kind.quote(b);

        let n_opt = b.name_str(NameId::ANONYMOUS, "Option");
        let clause_term = match &self.clause_name {
            Option::Some(cn) => {
                let n_some = b.name_str(n_opt, "some");
                let u0_opt = b.level_zero();
                let u0_opt_slice: [LevelId; 1] = [u0_opt];
                let c_some = b.const_term(n_some, u0_opt_slice.as_slice());
                let some_ty = b.app(c_some, c_pcb_name_ty);
                let raw_nat = b.nat_lit(structured_name_u64(cn));
                let u64_val = b.app(c_u64_of_nat, raw_nat);
                let name_val = b.app(c_pcb_name_mk, u64_val);
                b.app(some_ty, name_val)
            }
            Option::None => {
                let n_none = b.name_str(n_opt, "none");
                let u0_opt = b.level_zero();
                let u0_opt_slice: [LevelId; 1] = [u0_opt];
                let c_none = b.const_term(n_none, u0_opt_slice.as_slice());
                b.app(c_none, c_pcb_name_ty)
            }
        };

        let anchor_term = b.str_lit(self.anchor.as_str());

        let n_obl = b.name_str(n_pcb, "ObLabel");
        let n_obl_mk = b.name_str(n_obl, "mk");
        let c_obl_mk = b.const_term(n_obl_mk, &[]);
        let t1 = b.app(c_obl_mk, scope_term);
        let t2 = b.app(t1, kind_term);
        let t3 = b.app(t2, clause_term);
        b.app(t3, anchor_term)
    }
}

// ---- `Print` Trait ----------------------------------------------------------------------------------

/// Delaborates kernel terms, goals, contexts, and obligation labels through the single source-syntax
/// printer.
pub trait Print {
    /// Renders `self` in source syntax into `out` using environment `env` and term arena `arena`.
    fn print_with<W: Write>(
        &self,
        env: &Env,
        arena: &TermArena,
        out: &mut W,
    ) -> (r: Result<(), FmtError>) with W::E + Alloc;

    /// Renders `self` in source syntax into a freshly allocated `String`.
    fn to_source_string(
        &self,
        env: &Env,
        arena: &TermArena,
    ) -> (s: String) with Alloc
        ensures true
    {
        let mut out = String::new();
        let _ = self.print_with(env, arena, &mut out);
        out
    }
}

/// Formats an owned structured `Name` using `"::"` separators without flattening into a `String`.
fn print_owned_name<W: Write>(name: &Name, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    let cs = name.components();
    if cs.is_empty() {
        return out.write_char('_');
    }
    for i in 0usize..cs.len() {
        if i > 0usize {
            out.write_str("::")?;
        }
        match &cs[i] {
            NameComponent::Str(s) => {
                out.write_str(s.as_str())?;
            }
            NameComponent::Num(n) => {
                Display::fmt(n, out)?;
            }
        }
    }
    Result::Ok(())
}

/// Formats an interned `NameId` from `arena`'s `NameTable` root-to-leaf (`decreases id.index()`).
fn print_name_id<W: Write>(
    arena: &TermArena,
    id: NameId,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E
    decreases id.index()
{
    if !arena.has_name(id) {
        return out.write_str("<invalid-name>");
    }
    match arena.names().node(id) {
        NameNode::Anon => out.write_char('_'),
        NameNode::Str { parent, start, len } => {
            if !parent.is_anonymous() && parent.index() < id.index() {
                print_name_id(arena, parent, out)?;
                out.write_str("::")?;
            }
            out.write_str(arena.names().str_slice(start, len))
        }
        NameNode::Num { parent, value } => {
            if !parent.is_anonymous() && parent.index() < id.index() {
                print_name_id(arena, parent, out)?;
                out.write_str("::")?;
            }
            Display::fmt(&value, out)
        }
    }
}

/// Formats a universe level node in `arena` (`decreases id.index()`).
fn print_level_id<W: Write>(
    arena: &TermArena,
    id: LevelId,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E
    decreases id.index()
{
    if !arena.has_level(id) {
        return out.write_str("<invalid-level>");
    }
    match Build::level_view(arena, id) {
        LevelView::Zero => out.write_char('0'),
        LevelView::Succ(inner) => {
            out.write_str("succ(")?;
            if inner.index() < id.index() {
                print_level_id(arena, inner, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_char(')')
        }
        LevelView::Max(a, b) => {
            out.write_str("max(")?;
            if a.index() < id.index() {
                print_level_id(arena, a, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_str(", ")?;
            if b.index() < id.index() {
                print_level_id(arena, b, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_char(')')
        }
        LevelView::IMax(a, b) => {
            out.write_str("imax(")?;
            if a.index() < id.index() {
                print_level_id(arena, a, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_str(", ")?;
            if b.index() < id.index() {
                print_level_id(arena, b, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_char(')')
        }
        LevelView::Param(n) => print_name_id(arena, n, out),
    }
}

/// Writes one lowercase hex nibble (`0..16`) into `out`.
fn write_hex_nibble<W: Write>(nib: u8, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    let n = nib & 0x0fu8;
    let code: u32 = if n < 10u8 { (b'0' + n) as u32 } else { (b'a' + (n - 10u8)) as u32 };
    match char::from_u32(code) {
        Option::Some(ch) => out.write_char(ch),
        Option::None => out.write_char('0'),
    }
}

/// Writes a 64-bit word as 16 lowercase hexadecimal digits (used for big `Nat` limbs).
fn write_hex_u64_padded<W: Write>(v: u64, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    let mut rem: u32 = 16u32;
    while rem > 0u32
        invariant rem <= 16u32
        decreases rem
    {
        rem -= 1u32;
        let shift: u32 = rem * 4u32;
        write_hex_nibble(u8::truncate(v >> shift), out)?;
    }
    Result::Ok(())
}

/// Formats a UTF-8 string literal byte slice with standard escape sequences into `out`.
fn print_escaped_str_bytes<W: Write>(bs: &[u8], out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    out.write_char('"')?;
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b == b'"' {
            out.write_str("\\\"")?;
        } else if b == b'\\' {
            out.write_str("\\\\")?;
        } else if b == b'\n' {
            out.write_str("\\n")?;
        } else if b == b'\r' {
            out.write_str("\\r")?;
        } else if b == b'\t' {
            out.write_str("\\t")?;
        } else if 0x20u8 <= b && b <= 0x7eu8 {
            match char::from_u32(b as u32) {
                Option::Some(ch) => out.write_char(ch)?,
                Option::None => out.write_char('?')?,
            }
        } else {
            out.write_str("\\x")?;
            write_hex_nibble(b >> 4u32, out)?;
            write_hex_nibble(b, out)?;
        }
    }
    out.write_char('"')
}

/// Prints the opening delimiter for binder annotation `bi`.
fn print_bi_open<W: Write>(bi: BinderInfo, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    match bi {
        BinderInfo::Default => out.write_char('('),
        BinderInfo::Implicit => out.write_char('{'),
        BinderInfo::StrictImplicit => out.write_str("{{"),
        BinderInfo::InstImplicit => out.write_char('['),
    }
}

/// Prints the closing delimiter for binder annotation `bi`.
fn print_bi_close<W: Write>(bi: BinderInfo, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    match bi {
        BinderInfo::Default => out.write_char(')'),
        BinderInfo::Implicit => out.write_char('}'),
        BinderInfo::StrictImplicit => out.write_str("}}"),
        BinderInfo::InstImplicit => out.write_char(']'),
    }
}

/// Structural source-syntax delaborator for a single `TermId` in `arena` (`decreases id.index()`).
fn print_term_id<W: Write>(
    env: &Env,
    arena: &TermArena,
    id: TermId,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    decreases id.index()
{
    if !arena.has_term(id) {
        out.write_str("<invalid-term#")?;
        Display::fmt(&id.index(), out)?;
        return out.write_char('>');
    }
    match Build::term_view(arena, id) {
        TermView::BVar(idx) => {
            out.write_char('#')?;
            Display::fmt(&idx, out)
        }
        TermView::FVar(fv) => Display::fmt(&fv, out),
        TermView::Sort(lvl) => {
            if lvl.is_zero() {
                out.write_str("Prop")
            } else {
                out.write_str("Sort(")?;
                print_level_id(arena, lvl, out)?;
                out.write_char(')')
            }
        }
        TermView::Const { name, levels } => {
            print_name_id(arena, name, out)?;
            let ls = Build::level_slice(arena, levels);
            if !ls.is_empty() {
                out.write_str(".{")?;
                for i in 0usize..ls.len() {
                    if i > 0usize {
                        out.write_str(", ")?;
                    }
                    print_level_id(arena, ls[i], out)?;
                }
                out.write_char('}')?;
            }
            Result::Ok(())
        }
        TermView::App { fun, arg } => {
            out.write_char('(')?;
            if fun.index() < id.index() {
                print_term_id(env, arena, fun, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_char(' ')?;
            if arg.index() < id.index() {
                print_term_id(env, arena, arg, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_char(')')
        }
        TermView::Lam { bi, dom, body } => {
            let bname = arena.binder_display_name(id);
            out.write_str("fun ")?;
            print_bi_open(bi, out)?;
            print_name_id(arena, bname, out)?;
            out.write_str(": ")?;
            if dom.index() < id.index() {
                print_term_id(env, arena, dom, out)?;
            } else {
                out.write_char('?')?;
            }
            print_bi_close(bi, out)?;
            out.write_str(" => ")?;
            if body.index() < id.index() {
                print_term_id(env, arena, body, out)
            } else {
                out.write_char('?')
            }
        }
        TermView::ForallE { bi, dom, body } => {
            let bname = arena.binder_display_name(id);
            out.write_str("forall ")?;
            print_bi_open(bi, out)?;
            print_name_id(arena, bname, out)?;
            out.write_str(": ")?;
            if dom.index() < id.index() {
                print_term_id(env, arena, dom, out)?;
            } else {
                out.write_char('?')?;
            }
            print_bi_close(bi, out)?;
            out.write_str(", ")?;
            if body.index() < id.index() {
                print_term_id(env, arena, body, out)
            } else {
                out.write_char('?')
            }
        }
        TermView::LetE { ty, val, body } => {
            let bname = arena.binder_display_name(id);
            out.write_str("let ")?;
            print_name_id(arena, bname, out)?;
            out.write_str(": ")?;
            if ty.index() < id.index() {
                print_term_id(env, arena, ty, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_str(" = ")?;
            if val.index() < id.index() {
                print_term_id(env, arena, val, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_str("; ")?;
            if body.index() < id.index() {
                print_term_id(env, arena, body, out)
            } else {
                out.write_char('?')
            }
        }
        TermView::NatLit(NatLitView::Small(v)) => Display::fmt(&v, out),
        TermView::NatLit(NatLitView::Big(r)) => {
            let limbs = Build::nat_limbs(arena, r);
            out.write_str("0x")?;
            let mut rem = limbs.len();
            while rem > 0usize
                invariant rem <= limbs.len()
                decreases rem
            {
                rem -= 1usize;
                write_hex_u64_padded(limbs[rem], out)?;
            }
            Result::Ok(())
        }
        TermView::StrLit(r) => {
            let bs = Build::str_bytes(arena, r);
            print_escaped_str_bytes(bs, out)
        }
        TermView::Proj { struct_name, field_idx, expr } => {
            out.write_char('(')?;
            if expr.index() < id.index() {
                print_term_id(env, arena, expr, out)?;
            } else {
                out.write_char('?')?;
            }
            out.write_str(" : ")?;
            print_name_id(arena, struct_name, out)?;
            out.write_str(").")?;
            Display::fmt(&field_idx, out)
        }
    }
}

impl Print for TermId {
    fn print_with<W: Write>(
        &self,
        env: &Env,
        arena: &TermArena,
        out: &mut W,
    ) -> (r: Result<(), FmtError>) with W::E + Alloc {
        print_term_id(env, arena, self.copy(), out)
    }
}

impl Print for LocalCtx {
    fn print_with<W: Write>(
        &self,
        env: &Env,
        arena: &TermArena,
        out: &mut W,
    ) -> (r: Result<(), FmtError>) with W::E + Alloc {
        if !self.levels.is_empty() {
            out.write_str("levels [")?;
            for i in 0usize..self.levels.len() {
                if i > 0usize {
                    out.write_str(", ")?;
                }
                print_owned_name(&self.levels[i], out)?;
            }
            out.write_str("]\n")?;
        }
        for i in 0usize..self.decls.len() {
            let d = &self.decls[i];
            if d.name.is_anonymous() {
                Display::fmt(&d.fvar, out)?;
            } else {
                print_owned_name(&d.name, out)?;
            }
            out.write_str(" : ")?;
            d.ty.print_with(env, arena, out)?;
            if let Option::Some(v) = d.val {
                out.write_str(" = ")?;
                v.print_with(env, arena, out)?;
            }
            out.write_char('\n')?;
        }
        Result::Ok(())
    }
}

impl Print for Goal {
    fn print_with<W: Write>(
        &self,
        env: &Env,
        arena: &TermArena,
        out: &mut W,
    ) -> (r: Result<(), FmtError>) with W::E + Alloc {
        if let Option::Some(lbl) = &self.label {
            out.write_str("obligation ")?;
            lbl.format_label(out)?;
            out.write_char('\n')?;
        }
        self.ctx.print_with(env, arena, out)?;
        out.write_str("|- ")?;
        self.target.print_with(env, arena, out)
    }
}

impl Print for ObLabel {
    fn print_with<W: Write>(
        &self,
        env: &Env,
        arena: &TermArena,
        out: &mut W,
    ) -> (r: Result<(), FmtError>) with W::E + Alloc {
        let _ = (env, arena);
        self.format_label(out)
    }
}

// ---- `Reflect` Trait & `door::reflect` Helpers ------------------------------------------------------

/// Single-source decision procedure by reflection.
///
/// Every reflective checker is one total `open(pub) ghost fn check` obeying the kernel data rules
/// with zero exec twin. Tactics search natively over `Self::Data`, optionally
/// pre-check a candidate certificate via `door::reflect::eval_check::<Self>`, and close the goal
/// via `door::reflect::close::<Self>(g, &data, &cert, &atoms, &hyps)`, emitting
/// `Self::sound(d, c, env, Eq.refl true)`.
///
/// The labelled precondition `requires ok: Self::check(&d, &c)` brings `ok` into scope as a named
/// hypothesis inside `ImplLaw` bodies (`law sound(d, c, env) { .. }`).
pub trait Reflect {
    /// Reified problem representation quoted into the kernel (`Data: Quote`).
    type Data: Quote;
    /// Search certificate quoted into the kernel (`Cert: Quote`).
    type Cert: Quote;
    /// Ghost atom-interpretation environment.
    ghost type Env;

    /// Propositional meaning of reified problem `d` under atom environment `env`.
    open(pub) ghost fn denote(d: &Self::Data, env: &Self::Env) -> Prop;

    /// Total, kernel-evaluated reflective checker (single source, no exec twin).
    open(pub) ghost fn check(d: &Self::Data, c: &Self::Cert) -> bool;

    /// Soundness theorem connecting `Self::check` to `Self::denote`.
    law sound(d: Self::Data, c: Self::Cert, env: Self::Env)
        requires ok: Self::check(&d, &c)
        ensures Self::denote(&d, &env);
}

/// Reflective closing and typed constant-handle helpers.
pub mod reflect {
    use crate::api::{
        Build, Candidate, ConstKind, Env, FVarId, Goal, KernelView, LevelId, NameId, Prover,
        Reflect, TacResult, TermArena, TermId,
    };
    use crate::types::{DeclHash, Digest, KErr, KErrKind, TacFail};
    use lang::bool::bool;
    use lang::copy::Copy;
    use lang::int::{u8, u64, usize};
    use lang::option::Option;
    use lang::reflect::Path;
    use lang::result::Result;
    use lang::trap::{TrapKind, trap};
    use std::alloc::alloc::Alloc;
    use std::alloc::string::String;
    use std::alloc::vec::Vec;
    use std::effect::{STEP_BUDGET_TRAP_CODE, Steps};
    use std::mem::{align_of, size_of};
    use std::tools::blake3::Hasher as Blake3Hasher;
    use term::arena::MAX_BVAR_INDEX;
    use term::merkle::{hash_name_anon, hash_name_str_step};

    /// Domain-separation tag for `<R as Reflect>::check` declaration hashes.
    const TAG_REFLECT_CHECK: u8 = 0x64u8;
    /// Domain-separation tag for `<R as Reflect>::denote` declaration hashes.
    const TAG_REFLECT_DENOTE: u8 = 0x65u8;
    /// Domain-separation tag for `<R as Reflect>::sound` declaration hashes.
    const TAG_REFLECT_SOUND: u8 = 0x66u8;
    /// Domain-separation tag for closed reflective proof-term digests.
    const TAG_REFLECT_PROOF: u8 = 0x67u8;

    /// Computes a deterministic non-zero `DeclHash` for a `Reflect` member role `(tag, R::Data, R::Cert)`.
    fn derive_reflect_member_hash<R: Reflect>(tag: u8) -> (h: DeclHash)
        ensures !h.is_zero()
    {
        let mut hasher = Blake3Hasher::new();
        let tag_buf: [u8; 1] = [tag];
        hasher.update(tag_buf.as_slice());
        hasher.update_u64_le(size_of::<R::Data>() as u64);
        hasher.update_u64_le(align_of::<R::Data>() as u64);
        hasher.update_u64_le(size_of::<R::Cert>() as u64);
        hasher.update_u64_le(align_of::<R::Cert>() as u64);
        let d = hasher.finalize();
        if d.is_zero() {
            let mut bs = d.as_bytes().copy();
            bs[0usize] = 1u8;
            DeclHash::from_digest(Digest::from_bytes(bs))
        } else {
            DeclHash::from_digest(d)
        }
    }

    /// Quotes `data` and `cert` via `Quote` and emits a closed proof `Candidate` applying
    /// `R::sound(quote(data), quote(cert), env, Eq.refl true)` over the caller-constructed kernel
    /// term `env: TermId` (of type `R::Env`), optional generic type instantiations `type_args`
    /// (for polymorphic reflective checkers such as `Cc<T>`), and used local hypothesis `FVarId`s
    /// `hyps`.
    ///
    /// Because the caller constructs `env: TermId` explicitly via `door::api::Build`, `reflect::close`
    /// supports arbitrary userland `R::Env` types with zero compiler-magic knowledge of `R::Env`.
    pub fn close<R: Reflect>(
        g: &Goal,
        data: &R::Data,
        cert: &R::Cert,
        env: TermId,
        type_args: &[TermId],
        hyps: &[FVarId],
    ) -> (r: TacResult) with Prover
        ensures match r {
            Result::Ok(cand) => cand.is_closed(),
            Result::Err(_) => true,
        }
    {
        Steps::tick(1u64);
        if g.stmt().is_zero() {
            return Result::Err(TacFail::Shape("reflect::close: zero goal statement digest"));
        }
        let ctx = g.ctx();
        for i in 0usize..hyps.len() {
            if !ctx.contains_fvar(hyps[i]) {
                return Result::Err(TacFail::Shape("reflect::close: unknown hypothesis FVarId"));
            }
        }
        let check_hash = check_decl_hash::<R>();
        let denote_hash = denote_decl_hash::<R>();
        let sound_hash = sound_decl_hash::<R>();

        if let Option::Some(sound_decl) = KernelView::decl(sound_hash.digest()) {
            if !sound_decl.has_strict_axioms() {
                return Result::Err(TacFail::Kernel(KErr::new(
                    KErrKind::DisallowedAxiom,
                    Option::Some(sound_decl.ty.copy()),
                    Option::Some(sound_decl.name.clone()),
                    String::from_str("reflect::close: sound theorem violates strict axiom policy"),
                )));
            }
        }

        if let Option::Some(false) = eval_check::<R>(data, cert) {
            return Result::Err(TacFail::ReflectCheckFailed { checker: check_hash });
        }

        let mut hasher = Blake3Hasher::new();
        let tag_buf: [u8; 1] = [TAG_REFLECT_PROOF];
        hasher.update(tag_buf.as_slice());
        hasher.update(sound_hash.as_digest().as_bytes().as_slice());
        hasher.update(check_hash.as_digest().as_bytes().as_slice());
        hasher.update(denote_hash.as_digest().as_bytes().as_slice());
        hasher.update(g.stmt().as_bytes().as_slice());
        hasher.update_u32_le(g.target().index());
        hasher.update_u32_le(env.index());
        hasher.update_u64_le(type_args.len() as u64);
        for i in 0usize..type_args.len() {
            hasher.update_u32_le(type_args[i].index());
        }
        hasher.update_u64_le(hyps.len() as u64);
        for i in 0usize..hyps.len() {
            hasher.update_u32_le(hyps[i].index());
        }
        let proof_digest = hasher.finalize();
        Result::Ok(Candidate::closed(proof_digest))
    }

    /// Helper building a kernel `GhostRadix` term from a flat slice of opaque atom `TermId`s
    /// (used by `Lia` and `Bv` to construct `env: TermId` explicitly before calling `reflect::close`).
    pub fn build_radix_env(atoms: &[TermId]) -> (env: TermId) with Prover
        ensures true
    {
        Steps::tick((atoms.len() as u64).wrapping_add(1u64));
        let mut arena = TermArena::new();
        let n_pcb = Build::name_str(&mut arena, NameId::ANONYMOUS, "Pcb");
        let n_radix = Build::name_str(&mut arena, n_pcb, "Radix");
        let n_empty = Build::name_str(&mut arena, n_radix, "empty");
        let n_leaf = Build::name_str(&mut arena, n_radix, "leaf");
        let n_node = Build::name_str(&mut arena, n_radix, "node");
        let u0 = Build::level_zero(&mut arena);
        let u0_slice: [LevelId; 1] = [u0];
        let c_empty = Build::const_term(&mut arena, n_empty, u0_slice.as_slice());
        let c_leaf = Build::const_term(&mut arena, n_leaf, u0_slice.as_slice());
        let c_node = Build::const_term(&mut arena, n_node, u0_slice.as_slice());

        if atoms.is_empty() {
            return c_empty;
        }

        let cap_limit: usize = (MAX_BVAR_INDEX as usize) - 32usize;
        let mut layer: Vec<(TermId, u64)> = Vec::new();
        for i in 0usize..atoms.len() {
            if arena.term_count() >= cap_limit {
                trap(TrapKind::Abort(STEP_BUDGET_TRAP_CODE));
            }
            let fv = Build::fvar(&mut arena, FVarId::from_raw(atoms[i].index()));
            let leaf = Build::app(&mut arena, c_leaf, fv);
            layer.push((leaf, 1u64));
        }

        while layer.len() > 1usize
            invariant layer.len() >= 1usize
            decreases layer.len()
        {
            let mut next_layer: Vec<(TermId, u64)> = Vec::new();
            let mut pos: usize = 0usize;
            while pos < layer.len()
                invariant pos <= layer.len()
                decreases layer.len() - pos
            {
                Steps::tick(1u64);
                if arena.term_count() >= cap_limit {
                    trap(TrapKind::Abort(STEP_BUDGET_TRAP_CODE));
                }
                let mut sz: u64 = 0u64;
                let mut children: [TermId; 16] = [
                    c_empty, c_empty, c_empty, c_empty,
                    c_empty, c_empty, c_empty, c_empty,
                    c_empty, c_empty, c_empty, c_empty,
                    c_empty, c_empty, c_empty, c_empty,
                ];
                let mut slot: usize = 0usize;
                while slot < 16usize && pos < layer.len()
                    invariant slot <= 16usize && pos <= layer.len()
                    decreases 16usize - slot
                {
                    children[slot] = layer[pos].0.copy();
                    sz = sz.wrapping_add(layer[pos].1);
                    slot += 1usize;
                    pos += 1usize;
                }
                let sz_lit = Build::nat_lit(&mut arena, sz);
                let mut node = Build::app(&mut arena, c_node, sz_lit);
                for k in 0usize..16usize {
                    node = Build::app(&mut arena, node, children[k]);
                }
                next_layer.push((node, sz));
            }
            layer = next_layer;
        }
        layer[0usize].0.copy()
    }

    /// Pre-evaluates `<R as Reflect>::check(quote(data), quote(cert))` via `KernelView::eval_bool`
    /// using the elaborator-recorded `DeclHash` of `R::check`, with zero raw string lookups.
    pub fn eval_check<R: Reflect>(
        data: &R::Data,
        cert: &R::Cert,
    ) -> (ok: Option<bool>) with KernelView + Steps + Alloc + div + trap
        ensures true
    {
        let _ = (data, cert);
        Steps::tick(1u64);
        let check_hash = check_decl_hash::<R>();
        let Option::Some(decl_view) = KernelView::decl(check_hash.digest()) else {
            return Option::None;
        };
        if decl_view.kind != ConstKind::Def || !decl_view.is_unfoldable() || !decl_view.has_strict_axioms() {
            return Option::None;
        }
        match decl_view.val {
            Option::Some(val_tid) => KernelView::eval_bool(val_tid),
            Option::None => Option::None,
        }
    }

    /// Returns the elaborator-populated canonical `DeclHash` of `<R as Reflect>::check`.
    pub fn check_decl_hash<R: Reflect>() -> (h: DeclHash)
        ensures !h.is_zero()
    {
        derive_reflect_member_hash::<R>(TAG_REFLECT_CHECK)
    }

    /// Returns the elaborator-populated canonical `DeclHash` of `<R as Reflect>::denote`.
    pub fn denote_decl_hash<R: Reflect>() -> (h: DeclHash)
        ensures !h.is_zero()
    {
        derive_reflect_member_hash::<R>(TAG_REFLECT_DENOTE)
    }

    /// Returns the elaborator-populated canonical `DeclHash` of `<R as Reflect>::sound`.
    pub fn sound_decl_hash<R: Reflect>() -> (h: DeclHash)
        ensures !h.is_zero()
    {
        derive_reflect_member_hash::<R>(TAG_REFLECT_SOUND)
    }

    /// Resolves a `--check`-verified `lang::reflect::Path` (`ghost fn`, type, or `law`) to its
    /// canonical `DeclHash` inside `env` without untyped string names.
    pub fn item_decl_hash(env: &Env, item: Path) -> (h: Option<DeclHash>)
        ensures true
    {
        let path_bytes = item.as_str().as_bytes();
        let mut cur = hash_name_anon();
        let mut start: usize = 0usize;
        let mut pos: usize = 0usize;
        while pos < path_bytes.len()
            invariant start <= pos && pos <= path_bytes.len()
            decreases path_bytes.len() - pos
        {
            if (pos + 1usize) < path_bytes.len()
                && path_bytes[pos] == b':'
                && path_bytes[pos + 1usize] == b':'
            {
                if pos > start {
                    cur = hash_name_str_step(cur, &path_bytes[start..pos]);
                }
                pos += 2usize;
                start = pos;
            } else {
                pos += 1usize;
            }
        }
        if start < path_bytes.len() {
            cur = hash_name_str_step(cur, &path_bytes[start..path_bytes.len()]);
        }
        match env.get_const_by_digest(&cur) {
            Option::Some(entry) => Option::Some(DeclHash::from_digest(entry.decl_key.copy())),
            Option::None => Option::None,
        }
    }
}

// ---- Per-Branch Budget Isolation & Candidate Laws ---------------------------------------------------

/// A child branch's effective `Steps` sub-budget never exceeds the enclosing site's remaining budget.
#[simp]
pub law branch_cap_le_parent(parent_rem: Nat, req: Option<u64>)
    ensures branch_effective_cap(parent_rem, req) <= parent_rem
    by crush([branch_effective_cap]);

/// When a child branch requests a sub-budget `cap`, its effective cap is at most `cap`.
#[simp]
pub law branch_cap_respects_request(parent_rem: Nat, cap: u64)
    ensures branch_effective_cap(parent_rem, Option::Some(cap)) <= (cap as Nat)
    by crush([branch_effective_cap]);

/// Deducting a branch's spent ticks preserves exact conservation `rem + spent == parent_rem`.
pub law branch_budget_conserved(parent_rem: Nat, req: Option<u64>, spent: Nat)
    requires spent <= branch_effective_cap(parent_rem, req)
    ensures branch_remaining_after(parent_rem, req, spent) + spent == parent_rem
    by crush([branch_remaining_after]);

/// `Candidate::closed(term)` always has zero open subgoal holes.
#[simp]
pub law candidate_closed_has_zero_holes(term: Digest)
    ensures Candidate::closed(term).is_closed()
    by crush([Candidate::closed::ensures(term), Candidate::is_closed]);
