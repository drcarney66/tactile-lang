//! Reflective commutative-semiring and ring normalizer tactic (`ring`) (`tactics/ring.tl`).
//!
//! Implements the L8 reflective polynomial normalizer:
//! - Reifies `Nat` commutative-semiring (`+`, `*`, literals, `.pow(e)`) and `Int` commutative-ring
//!   (`+`, `-`, unary `-`, `*`, literals, `.pow(e)`) equality goals and hypotheses into
//!   `tactics::reflect::ring_check::RingProblem` (`Radix<RingNode>`, `Radix<ExpNode>`, `Radix<RingEq>`).
//! - Supports BOTH literal exponents (up to `MAX_RING_LIT_EXP`) and additive symbolic exponents
//!   (`base.pow(e1 + e2 + k)` normalizing via `base.pow(e1) * base.pow(e2) * base.pow(k)` with
//!   product distribution `(a * b).pow(e) == a.pow(e) * b.pow(e)`, closing limb-radix and modular
//!   hash polynomials directly without manual `calc` chains).
//! - Synthesizes an empty `RingCert` for pure polynomial identities or a bounded Nullstellensatz
//!   cofactor certificate `RingCert { cofactors, cofactor_count }` when polynomial equality hypotheses
//!   participate, pre-evaluates `Ring::check` via `door::reflect::eval_check::<Ring>`, and
//!   closes the goal via `door::reflect::close::<Ring>`.

use crate::reflect::ring_check::{
    ExpNode, MAX_RING_LIT_EXP, Ring, RingCert, RingCofactor, RingDomain, RingNode, RingProblem,
};
use crate::reify::reify_ring;
use door::{FVarId, Goal, Prover, TacFail, TacResult, TermId, reflect};
use ir::dialect::Radix;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Steps, Trace};
use tactics_api::attrs::simp;

// ---- Budget & Certificate Limit Constants -----------------------------------------------------------

/// Default deterministic `Steps` budget for `ring` (`10^5` steps).
pub const RING_STEP_BUDGET: u64 = 100_000u64;

/// Maximum Nullstellensatz cofactor terms synthesized from equality hypotheses per `ring` call.
pub const RING_MAX_COFACTORS: u32 = 32u32;

/// Maximum literal exponent expanded on a composite polynomial sum (matches `ring_check::MAX_RING_LIT_EXP`).
pub const RING_MAX_LIT_EXP: u32 = MAX_RING_LIT_EXP;

/// Structured `Trace::emit` tag recorded when `ring` begins reifying a polynomial goal.
pub const TRACE_RING_START: u32 = 0x5249_0001u32;

/// Structured `Trace::emit` tag recorded when `ring` closes a goal via `reflect::close::<Ring>`.
pub const TRACE_RING_CLOSED: u32 = 0x5249_0002u32;

// ---- Configuration & Reified Problem Carrier --------------------------------------------------------

/// Configuration controlling `ring` normalization, cofactor search, and kernel pre-evaluation.
pub struct RingConfig {
    /// Deterministic `Steps` cap allocated to polynomial normalization (`RING_STEP_BUDGET`).
    pub step_budget: u64,
    /// Maximum Nullstellensatz cofactors over same-domain equality hypotheses (`RING_MAX_COFACTORS`).
    pub max_cofactors: u32,
    /// Whether to include same-domain equality hypotheses from `Goal::hyps()` for cofactor reduction.
    pub use_hyps: bool,
    /// Whether to pre-evaluate `Ring::check(quote(prob), quote(cert))` via `reflect::eval_check::<Ring>`
    /// before emitting the closing proof term.
    pub precheck_in_kernel: bool,
}

impl Copy for RingConfig {
    open(pub) fn copy(&self) -> (r: RingConfig)
        ensures r == *self
    {
        RingConfig {
            step_budget: self.step_budget,
            max_cofactors: self.max_cofactors,
            use_hyps: self.use_hyps,
            precheck_in_kernel: self.precheck_in_kernel,
        }
    }
}

impl Clone for RingConfig {
    open(pub) fn clone(&self) -> (c: RingConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RingConfig {
    open(pub) fn eq(&self, other: &RingConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.step_budget == other.step_budget
            && self.max_cofactors == other.max_cofactors
            && self.use_hyps == other.use_hyps
            && self.precheck_in_kernel == other.precheck_in_kernel
    }
    law eq_spec(a, b) by crush([RingConfig::eq]);
}

impl RingConfig {
    /// Default configuration for `by ring` and `crush`'s pre-`lia` ring stage (`10^5` steps).
    pub open(pub) fn default_ring() -> (cfg: RingConfig)
        ensures cfg.step_budget == RING_STEP_BUDGET
            && cfg.max_cofactors == RING_MAX_COFACTORS
            && cfg.use_hyps
            && cfg.precheck_in_kernel
    {
        RingConfig {
            step_budget: RING_STEP_BUDGET,
            max_cofactors: RING_MAX_COFACTORS,
            use_hyps: true,
            precheck_in_kernel: true,
        }
    }
}

/// Output of reifying a `Nat` or `Int` polynomial equality goal into `RingProblem`.
pub struct ReifiedRing {
    /// Reified polynomial DAG, additive exponent DAG, and hypotheses (`Ring::Data`).
    pub prob: RingProblem,
    /// Opaque carrier atom terms (`Nat` or `Int` matching `prob.domain`) plus exponent variable terms
    /// ordered deterministically for `RingEnv` construction by `door::reflect::close::<Ring>`.
    pub atoms: Vec<TermId>,
    /// Opaque `Nat` exponent variable terms indexed by `ExpNode::Var(v)`.
    pub exp_atoms: Vec<TermId>,
    /// Local equality hypothesis `FVarId`s corresponding to `prob.hyps[0 .. prob.hyp_count]`.
    pub hyps: Vec<FVarId>,
}

impl Drop for ReifiedRing {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedRing { prob, atoms, exp_atoms, hyps } = self;
        let _ = (prob, atoms, exp_atoms, hyps);
    }
}

// ---- Goal Reification, Cofactor Search & Reflective Closing -----------------------------------------

/// Reifies a `Nat` or `Int` equality goal `lhs == rhs` (together with additive `pow` exponent
/// expressions and optional same-domain equality hypotheses) into `ReifiedRing`.
///
/// Returns `Result::Err(TacFail::Shape(..))` when the goal target is not a `Nat` or `Int` equality.
pub fn reify_ring_goal(
    g: &Goal,
    cfg: &RingConfig,
) -> (r: Result<ReifiedRing, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let raw = reify_ring(g, &[])?;
    let node_count = raw.prob.nodes.len();
    if node_count == 0usize
        || (raw.prob.lhs as usize) >= node_count
        || (raw.prob.rhs as usize) >= node_count
    {
        return Result::Err(TacFail::Shape("ring: goal target is not a valid polynomial equality"));
    }
    let mut prob = raw.prob;
    let mut hyps = raw.hyps;
    if !cfg.use_hyps {
        prob.hyps = Radix::new();
        prob.hyp_count = 0u32;
        hyps = Vec::new();
    }
    Result::Ok(ReifiedRing {
        prob,
        atoms: raw.atoms,
        exp_atoms: raw.exp_atoms,
        hyps,
    })
}

/// Constructs an empty `RingCert` (zero cofactors) suitable for pure commutative-semiring/ring
/// identities whose canonical sparse forms cancel directly (`norm(lhs) - norm(rhs) == 0`).
pub fn empty_ring_cert() -> (c: RingCert)
    ensures c.cofactor_count == 0u32 && c.cofactors.is_empty()
{
    RingCert {
        cofactors: Radix::new(),
        cofactor_count: 0u32,
    }
}

/// Searches for a bounded Nullstellensatz cofactor certificate (`RingCert`) reducing
/// `norm(prob.lhs) - norm(prob.rhs)` modulo `prob.hyps[0 .. prob.hyp_count]`.
///
/// Always tries the zero-cofactor identity first; only allocates cofactors (up to
/// `cfg.max_cofactors`) when equality hypotheses are required to cancel the remainder.
pub fn search_ring_cert(
    prob: &RingProblem,
    cfg: &RingConfig,
) -> (r: Result<RingCert, TacFail>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(cert) => cert.cofactor_count <= cfg.max_cofactors,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if !cfg.use_hyps || prob.hyp_count == 0u32 {
        return Result::Ok(empty_ring_cert());
    }
    search_ring_cofactors(prob, cfg)
}

/// Executes the full reflective `ring` pipeline under `cfg`:
/// 1. Reifies `g` into `RingProblem` over `RingDomain::Nat` or `RingDomain::Int` (including
///    literal and additive symbolic `pow` exponents).
/// 2. Synthesizes `RingCert` (empty for pure identities, or Nullstellensatz cofactors from hyps).
/// 3. Pre-evaluates `Ring::check(quote(prob), quote(cert))` via `door::reflect::eval_check::<Ring>`.
/// 4. Closes `g` via `door::reflect::close::<Ring>`.
pub fn ring_with_config(g: &Goal, cfg: &RingConfig) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    Trace::emit(TRACE_RING_START, g.hyps().len() as u64);
    let reified = reify_ring_goal(g, cfg)?;
    let cert = search_ring_cert(&reified.prob, cfg)?;
    if cfg.precheck_in_kernel {
        Steps::tick(1u64);
        match reflect::eval_check::<Ring>(&reified.prob, &cert) {
            Option::Some(true) => {}
            Option::Some(false) => {
                return Result::Err(TacFail::ReflectCheckFailed {
                    checker: reflect::check_decl_hash::<Ring>(),
                });
            }
            Option::None => return Result::Err(TacFail::Budget),
        }
    }
    let env_term = reflect::build_radix_env(reified.atoms.as_slice());
    let cand = reflect::close::<Ring>(
        g,
        &reified.prob,
        &cert,
        env_term,
        &[],
        reified.hyps.as_slice(),
    )?;
    let domain_tag: u64 = match reified.prob.domain {
        RingDomain::Nat => 0u64,
        RingDomain::Int => 1u64,
    };
    Trace::emit(TRACE_RING_CLOSED, domain_tag);
    Result::Ok(cand)
}

// ---- Public `#[tactic]` Entry Point -----------------------------------------------------------------

/// Reflective commutative-semiring/ring normalizer over `Nat` and `Int` with literal and additive
/// symbolic `pow` exponents (`by ring`).
///
/// Runs under a deterministic `10^5` `Steps` budget, pre-evaluates `Ring::check` via
/// `KernelView::eval_bool`, and closes the goal via `door::reflect::close::<Ring>`.
#[tactic]
pub fn ring(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let cfg = RingConfig::default_ring();
    ring_with_config(g, &cfg)
}

// ---- Internal Executable Canonical Polynomial Normalizer & Cofactor Search --------------------------

/// Maximum monomial terms kept in one intermediate polynomial during cofactor search.
const RING_MAX_POLY_TERMS: usize = 512usize;

/// Executable mirror of `ring_check::FactorKey`.
enum ExecFactorKey {
    Atom(u32),
    SymPow(u32, u32),
}

impl Copy for ExecFactorKey {
    open(pub) fn copy(&self) -> (r: ExecFactorKey)
        ensures r == *self
    {
        match self {
            ExecFactorKey::Atom(a) => ExecFactorKey::Atom(*a),
            ExecFactorKey::SymPow(b, e) => ExecFactorKey::SymPow(*b, *e),
        }
    }
}

impl Clone for ExecFactorKey {
    open(pub) fn clone(&self) -> (c: ExecFactorKey)
        ensures c == *self
    {
        self.copy()
    }
}

/// Strict total order matching `ring_check::factor_lt`.
fn exec_factor_lt(a: ExecFactorKey, b: ExecFactorKey) -> bool {
    match (a, b) {
        (ExecFactorKey::Atom(x), ExecFactorKey::Atom(y)) => x < y,
        (ExecFactorKey::Atom(_), ExecFactorKey::SymPow(_, _)) => true,
        (ExecFactorKey::SymPow(_, _), ExecFactorKey::Atom(_)) => false,
        (ExecFactorKey::SymPow(b1, e1), ExecFactorKey::SymPow(b2, e2)) => {
            b1 < b2 || (b1 == b2 && e1 < e2)
        }
    }
}

/// Strictly sorted executable monomial product `prod_i key_i^exp_i` (`exp_i > 0`).
struct ExecMono {
    factors: Vec<(ExecFactorKey, u32)>,
}

impl Drop for ExecMono {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExecMono { factors } = self;
        let _ = factors;
    }
}

impl Clone for ExecMono {
    effect E = Alloc;

    fn clone(&self) -> (c: ExecMono) with Alloc
        ensures c.factors.len() == self.factors.len()
    {
        let mut factors: Vec<(ExecFactorKey, u32)> = Vec::with_capacity(self.factors.len());
        let mut i: usize = 0usize;
        while i < self.factors.len()
            invariant i <= self.factors.len()
            invariant factors.len() == i
            decreases self.factors.len() - i
        {
            factors.push((self.factors[i].0.copy(), self.factors[i].1));
            i += 1usize;
        }
        ExecMono { factors }
    }
}

/// Strict lexicographic order matching `ring_check::mono_lt`.
fn exec_mono_lt(a: &ExecMono, b: &ExecMono) -> bool {
    let min_len = if a.factors.len() < b.factors.len() {
        a.factors.len()
    } else {
        b.factors.len()
    };
    let mut i: usize = 0usize;
    while i < min_len
        invariant i <= min_len
        decreases min_len - i
    {
        let ka = a.factors[i].0.copy();
        let kb = b.factors[i].0.copy();
        if exec_factor_lt(ka, kb) {
            return true;
        }
        if exec_factor_lt(kb, ka) {
            return false;
        }
        let ea = a.factors[i].1;
        let eb = b.factors[i].1;
        if ea < eb {
            return true;
        }
        if eb < ea {
            return false;
        }
        i += 1usize;
    }
    a.factors.len() < b.factors.len()
}

/// Merges two sorted monomials, summing exponents of matching factor keys.
fn exec_mono_mul(a: &ExecMono, b: &ExecMono) -> Option<ExecMono> with Alloc {
    let mut out: Vec<(ExecFactorKey, u32)> = Vec::new();
    let mut i: usize = 0usize;
    let mut j: usize = 0usize;
    while i < a.factors.len() || j < b.factors.len()
        invariant i <= a.factors.len() && j <= b.factors.len()
        decreases (a.factors.len() - i) + (b.factors.len() - j)
    {
        if i < a.factors.len()
            && (j == b.factors.len() || exec_factor_lt(a.factors[i].0.copy(), b.factors[j].0.copy()))
        {
            out.push((a.factors[i].0.copy(), a.factors[i].1));
            i += 1usize;
        } else if j < b.factors.len()
            && (i == a.factors.len() || exec_factor_lt(b.factors[j].0.copy(), a.factors[i].0.copy()))
        {
            out.push((b.factors[j].0.copy(), b.factors[j].1));
            j += 1usize;
        } else {
            let Option::Some(sum_e) = a.factors[i].1.checked_add(b.factors[j].1) else {
                return Option::None;
            };
            out.push((a.factors[i].0.copy(), sum_e));
            i += 1usize;
            j += 1usize;
        }
    }
    Option::Some(ExecMono { factors: out })
}

/// Strictly sorted canonical sparse polynomial over `i64` (non-zero coefficients, ascending `ExecMono`).
struct ExecPoly {
    terms: Vec<(i64, ExecMono)>,
}

impl Drop for ExecPoly {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExecPoly { terms } = self;
        let _ = terms;
    }
}

impl Clone for ExecPoly {
    effect E = Alloc;

    fn clone(&self) -> (c: ExecPoly) with Alloc
        ensures c.terms.len() == self.terms.len()
    {
        let mut terms: Vec<(i64, ExecMono)> = Vec::with_capacity(self.terms.len());
        let mut i: usize = 0usize;
        while i < self.terms.len()
            invariant i <= self.terms.len()
            invariant terms.len() == i
            decreases self.terms.len() - i
        {
            terms.push((self.terms[i].0, self.terms[i].1.clone()));
            i += 1usize;
        }
        ExecPoly { terms }
    }
}

fn exec_poly_zero() -> ExecPoly {
    ExecPoly { terms: Vec::new() }
}

fn exec_poly_const(c: i64) -> ExecPoly with Alloc {
    if c == 0i64 {
        exec_poly_zero()
    } else {
        let mut terms: Vec<(i64, ExecMono)> = Vec::with_capacity(1usize);
        terms.push((c, ExecMono { factors: Vec::new() }));
        ExecPoly { terms }
    }
}

fn exec_poly_factor(key: ExecFactorKey, exp: u32) -> ExecPoly with Alloc {
    if exp == 0u32 {
        exec_poly_const(1i64)
    } else {
        let mut factors: Vec<(ExecFactorKey, u32)> = Vec::with_capacity(1usize);
        factors.push((key, exp));
        let mut terms: Vec<(i64, ExecMono)> = Vec::with_capacity(1usize);
        terms.push((1i64, ExecMono { factors }));
        ExecPoly { terms }
    }
}

fn exec_poly_neg(p: &ExecPoly) -> Option<ExecPoly> with Alloc {
    let mut terms: Vec<(i64, ExecMono)> = Vec::with_capacity(p.terms.len());
    let mut i: usize = 0usize;
    while i < p.terms.len()
        invariant i <= p.terms.len()
        decreases p.terms.len() - i
    {
        let Option::Some(nc) = p.terms[i].0.checked_neg() else {
            return Option::None;
        };
        terms.push((nc, p.terms[i].1.clone()));
        i += 1usize;
    }
    Option::Some(ExecPoly { terms })
}

fn exec_poly_add(a: &ExecPoly, b: &ExecPoly) -> Option<ExecPoly> with Alloc {
    let mut terms: Vec<(i64, ExecMono)> = Vec::new();
    let mut i: usize = 0usize;
    let mut j: usize = 0usize;
    while i < a.terms.len() || j < b.terms.len()
        invariant i <= a.terms.len() && j <= b.terms.len()
        decreases (a.terms.len() - i) + (b.terms.len() - j)
    {
        if terms.len() >= RING_MAX_POLY_TERMS {
            return Option::None;
        }
        if i < a.terms.len() && (j == b.terms.len() || exec_mono_lt(&a.terms[i].1, &b.terms[j].1)) {
            terms.push((a.terms[i].0, a.terms[i].1.clone()));
            i += 1usize;
        } else if j < b.terms.len()
            && (i == a.terms.len() || exec_mono_lt(&b.terms[j].1, &a.terms[i].1))
        {
            terms.push((b.terms[j].0, b.terms[j].1.clone()));
            j += 1usize;
        } else {
            let Option::Some(sum) = a.terms[i].0.checked_add(b.terms[j].0) else {
                return Option::None;
            };
            if sum != 0i64 {
                terms.push((sum, a.terms[i].1.clone()));
            }
            i += 1usize;
            j += 1usize;
        }
    }
    Option::Some(ExecPoly { terms })
}

fn exec_poly_sub(a: &ExecPoly, b: &ExecPoly) -> Option<ExecPoly> with Alloc {
    let Option::Some(nb) = exec_poly_neg(b) else {
        return Option::None;
    };
    exec_poly_add(a, &nb)
}

fn exec_poly_mul(a: &ExecPoly, b: &ExecPoly) -> Option<ExecPoly> with Steps + Alloc {
    let mut acc = exec_poly_zero();
    let mut i: usize = 0usize;
    while i < a.terms.len()
        invariant i <= a.terms.len()
        decreases a.terms.len() - i
    {
        let ca = a.terms[i].0;
        let ma = &a.terms[i].1;
        let mut j: usize = 0usize;
        while j < b.terms.len()
            invariant j <= b.terms.len()
            decreases b.terms.len() - j
        {
            Steps::tick(1u64);
            let Option::Some(cp) = ca.checked_mul(b.terms[j].0) else {
                return Option::None;
            };
            let Option::Some(mp) = exec_mono_mul(ma, &b.terms[j].1) else {
                return Option::None;
            };
            let mut single: Vec<(i64, ExecMono)> = Vec::with_capacity(1usize);
            single.push((cp, mp));
            let Option::Some(next_acc) = exec_poly_add(&acc, &ExecPoly { terms: single }) else {
                return Option::None;
            };
            acc = next_acc;
            j += 1usize;
        }
        i += 1usize;
    }
    Option::Some(acc)
}

fn exec_poly_pow_lit(p: &ExecPoly, exp: u32) -> Option<ExecPoly> with Steps + Alloc
    decreases exp
{
    if exp == 0u32 {
        Option::Some(exec_poly_const(1i64))
    } else if exp == 1u32 {
        Option::Some(p.clone())
    } else {
        let Option::Some(half) = exec_poly_pow_lit(p, exp / 2u32) else {
            return Option::None;
        };
        let Option::Some(sq) = exec_poly_mul(&half, &half) else {
            return Option::None;
        };
        if (exp % 2u32) == 0u32 {
            Option::Some(sq)
        } else {
            exec_poly_mul(&sq, p)
        }
    }
}

/// Decomposed additive exponent `const_part + sum(vars)` matching `ring_check::SplitExp`.
struct ExecSplitExp {
    const_part: u32,
    vars: Vec<u32>,
}

impl Drop for ExecSplitExp {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExecSplitExp { const_part: _, vars } = self;
        let _ = vars;
    }
}

impl Clone for ExecSplitExp {
    effect E = Alloc;

    fn clone(&self) -> (c: ExecSplitExp) with Alloc
        ensures c.const_part == self.const_part && c.vars.len() == self.vars.len()
    {
        let mut vars: Vec<u32> = Vec::with_capacity(self.vars.len());
        let mut i: usize = 0usize;
        while i < self.vars.len()
            invariant i <= self.vars.len()
            invariant vars.len() == i
            decreases self.vars.len() - i
        {
            vars.push(self.vars[i]);
            i += 1usize;
        }
        ExecSplitExp {
            const_part: self.const_part,
            vars,
        }
    }
}

/// Bottom-up memoization of `prob.exps` matching `ring_check::split_exp_upto`.
fn build_split_exp_table(prob: &RingProblem) -> Vec<ExecSplitExp> with Steps + Alloc {
    let n = prob.exps.len();
    let mut tbl: Vec<ExecSplitExp> = Vec::with_capacity(n);
    let mut k: usize = 0usize;
    while k < n
        invariant k <= n
        invariant tbl.len() == k
        decreases n - k
    {
        Steps::tick(1u64);
        let entry = match prob.exps.get(k).copied() {
            Option::Some(ExpNode::Const(c)) => ExecSplitExp {
                const_part: c,
                vars: Vec::new(),
            },
            Option::Some(ExpNode::Var(v)) => {
                let mut vs: Vec<u32> = Vec::with_capacity(1usize);
                vs.push(v);
                ExecSplitExp {
                    const_part: 0u32,
                    vars: vs,
                }
            }
            Option::Some(ExpNode::Add(x, y)) if (x as usize) < k && (y as usize) < k => {
                let sx = &tbl[x as usize];
                let sy = &tbl[y as usize];
                let mut vs: Vec<u32> = Vec::with_capacity(sx.vars.len().saturating_add(sy.vars.len()));
                let mut i: usize = 0usize;
                while i < sx.vars.len()
                    invariant i <= sx.vars.len()
                    decreases sx.vars.len() - i
                {
                    vs.push(sx.vars[i]);
                    i += 1usize;
                }
                let mut j: usize = 0usize;
                while j < sy.vars.len()
                    invariant j <= sy.vars.len()
                    decreases sy.vars.len() - j
                {
                    vs.push(sy.vars[j]);
                    j += 1usize;
                }
                ExecSplitExp {
                    const_part: sx.const_part.saturating_add(sy.const_part),
                    vars: vs,
                }
            }
            _ => ExecSplitExp {
                const_part: 0u32,
                vars: Vec::new(),
            },
        };
        tbl.push(entry);
        k += 1usize;
    }
    tbl
}

/// Normalizes `base.pow(se)` matching `ring_check::ring_norm_pow_memo`.
fn exec_norm_pow(
    prob: &RingProblem,
    base: u32,
    se: &ExecSplitExp,
    poly_tbl: &[Option<ExecPoly>],
) -> Option<ExecPoly> with Steps + Alloc
    decreases base
{
    Steps::tick(1u64);
    match prob.nodes.get(base as usize).copied() {
        Option::Some(RingNode::Atom(a)) => {
            let mut acc = exec_poly_factor(ExecFactorKey::Atom(a), se.const_part);
            let mut vi: usize = 0usize;
            while vi < se.vars.len()
                invariant vi <= se.vars.len()
                decreases se.vars.len() - vi
            {
                let sym = exec_poly_factor(ExecFactorKey::SymPow(a, se.vars[vi]), 1u32);
                let Option::Some(next) = exec_poly_mul(&acc, &sym) else {
                    return Option::None;
                };
                acc = next;
                vi += 1usize;
            }
            Option::Some(acc)
        }
        Option::Some(RingNode::Mul(x, y)) if x < base && y < base => {
            let Option::Some(px) = exec_norm_pow(prob, x, se, poly_tbl) else {
                return Option::None;
            };
            let Option::Some(py) = exec_norm_pow(prob, y, se, poly_tbl) else {
                return Option::None;
            };
            exec_poly_mul(&px, &py)
        }
        _ => {
            if se.vars.len() == 0usize && se.const_part <= MAX_RING_LIT_EXP {
                if (base as usize) < poly_tbl.len() {
                    match &poly_tbl[base as usize] {
                        Option::Some(pb) => exec_poly_pow_lit(pb, se.const_part),
                        Option::None => Option::None,
                    }
                } else {
                    Option::None
                }
            } else {
                Option::None
            }
        }
    }
}

/// Bottom-up memoized polynomial normalizer over `prob.nodes` matching `ring_check::ring_norm_upto`.
fn build_norm_poly_table(
    prob: &RingProblem,
    exp_tbl: &[ExecSplitExp],
) -> Vec<Option<ExecPoly>> with Steps + Alloc {
    let n = prob.nodes.len();
    let mut tbl: Vec<Option<ExecPoly>> = Vec::with_capacity(n);
    let mut k: usize = 0usize;
    while k < n
        invariant k <= n
        invariant tbl.len() == k
        decreases n - k
    {
        Steps::tick(1u64);
        let poly_opt: Option<ExecPoly> = match prob.nodes.get(k).copied() {
            Option::Some(RingNode::Atom(a)) => {
                Option::Some(exec_poly_factor(ExecFactorKey::Atom(a), 1u32))
            }
            Option::Some(RingNode::NatLit(c)) => {
                if c <= i64::MAX.cast_unsigned() {
                    Option::Some(exec_poly_const(c.cast_signed()))
                } else {
                    Option::None
                }
            }
            Option::Some(RingNode::IntLit(c)) => match prob.domain {
                RingDomain::Int => Option::Some(exec_poly_const(c)),
                RingDomain::Nat => Option::None,
            },
            Option::Some(RingNode::Neg(x)) if (x as usize) < k => match prob.domain {
                RingDomain::Int => match &tbl[x as usize] {
                    Option::Some(px) => exec_poly_neg(px),
                    Option::None => Option::None,
                },
                RingDomain::Nat => Option::None,
            },
            Option::Some(RingNode::Add(x, y)) if (x as usize) < k && (y as usize) < k => {
                match (&tbl[x as usize], &tbl[y as usize]) {
                    (Option::Some(px), Option::Some(py)) => exec_poly_add(px, py),
                    _ => Option::None,
                }
            }
            Option::Some(RingNode::Sub(x, y)) if (x as usize) < k && (y as usize) < k => {
                match prob.domain {
                    RingDomain::Int => match (&tbl[x as usize], &tbl[y as usize]) {
                        (Option::Some(px), Option::Some(py)) => exec_poly_sub(px, py),
                        _ => Option::None,
                    },
                    RingDomain::Nat => Option::None,
                }
            }
            Option::Some(RingNode::Mul(x, y)) if (x as usize) < k && (y as usize) < k => {
                match (&tbl[x as usize], &tbl[y as usize]) {
                    (Option::Some(px), Option::Some(py)) => exec_poly_mul(px, py),
                    _ => Option::None,
                }
            }
            Option::Some(RingNode::Pow(base, exp_idx)) if (base as usize) < k => {
                if (exp_idx as usize) < exp_tbl.len() {
                    exec_norm_pow(prob, base, &exp_tbl[exp_idx as usize], tbl.as_slice())
                } else {
                    let zero_se = ExecSplitExp {
                        const_part: 0u32,
                        vars: Vec::new(),
                    };
                    exec_norm_pow(prob, base, &zero_se, tbl.as_slice())
                }
            }
            _ => Option::None,
        };
        tbl.push(poly_opt);
        k += 1usize;
    }
    tbl
}

/// Computes a non-negative norm score `(term_count, max_abs_coef)` for greedy remainder reduction.
fn poly_measure(p: &ExecPoly) -> (usize, u64) {
    let mut max_c: u64 = 0u64;
    let mut i: usize = 0usize;
    while i < p.terms.len()
        invariant i <= p.terms.len()
        decreases p.terms.len() - i
    {
        let c = p.terms[i].0;
        let abs_c: u64 = if c >= 0i64 {
            c.cast_unsigned()
        } else if c == i64::MIN {
            9_223_372_036_854_775_808u64
        } else {
            (-c).cast_unsigned()
        };
        if abs_c > max_c {
            max_c = abs_c;
        }
        i += 1usize;
    }
    (p.terms.len(), max_c)
}

/// Bounded Nullstellensatz cofactor search over `prob.hyps[0 .. prob.hyp_count]`.
fn search_ring_cofactors(
    prob: &RingProblem,
    cfg: &RingConfig,
) -> (r: Result<RingCert, TacFail>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(cert) => cert.cofactor_count <= cfg.max_cofactors,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let exp_tbl = build_split_exp_table(prob);
    let poly_tbl = build_norm_poly_table(prob, exp_tbl.as_slice());

    if (prob.lhs as usize) >= poly_tbl.len() || (prob.rhs as usize) >= poly_tbl.len() {
        return Result::Err(TacFail::NoCertificate);
    }
    let Option::Some(pl) = &poly_tbl[prob.lhs as usize] else {
        return Result::Err(TacFail::NoCertificate);
    };
    let Option::Some(pr) = &poly_tbl[prob.rhs as usize] else {
        return Result::Err(TacFail::NoCertificate);
    };
    let Option::Some(mut rem) = exec_poly_sub(pl, pr) else {
        return Result::Err(TacFail::Budget);
    };

    // Pure polynomial identity: zero cofactors needed.
    if rem.terms.len() == 0usize {
        return Result::Ok(empty_ring_cert());
    }
    if cfg.max_cofactors == 0u32 || prob.hyp_count == 0u32 {
        return Result::Err(TacFail::NoCertificate);
    }

    // Precompute normalized difference `norm(h.lhs) - norm(h.rhs)` for each non-trivial hypothesis.
    let mut hyp_diffs: Vec<(u32, ExecPoly)> = Vec::new();
    let mut hi: u32 = 0u32;
    while hi < prob.hyp_count
        invariant hi <= prob.hyp_count
        decreases prob.hyp_count - hi
    {
        Steps::tick(1u64);
        if let Option::Some(eq) = prob.hyps.get(hi as usize).copied() {
            if (eq.lhs as usize) < poly_tbl.len() && (eq.rhs as usize) < poly_tbl.len() {
                if let (Option::Some(hl), Option::Some(hr)) =
                    (&poly_tbl[eq.lhs as usize], &poly_tbl[eq.rhs as usize])
                {
                    if let Option::Some(diff) = exec_poly_sub(hl, hr) {
                        if diff.terms.len() > 0usize {
                            hyp_diffs.push((hi, diff));
                        }
                    }
                }
            }
        }
        hi += 1u32;
    }

    // Collect non-zero normalized candidate factor node IDs from `prob.nodes`.
    let mut factor_nodes: Vec<u32> = Vec::new();
    let mut ni: usize = 0usize;
    while ni < poly_tbl.len() && ni < (u32::MAX as usize)
        invariant ni <= poly_tbl.len()
        decreases poly_tbl.len() - ni
    {
        if let Option::Some(pf) = &poly_tbl[ni] {
            if pf.terms.len() > 0usize {
                factor_nodes.push(u32::narrow(ni));
            }
        }
        ni += 1usize;
    }

    if hyp_diffs.len() == 0usize || factor_nodes.len() == 0usize {
        return Result::Err(TacFail::NoCertificate);
    }

    let mut cofactors: Vec<RingCofactor> = Vec::new();
    let mut steps_used: u64 = 0u64;
    let mut round: u32 = 0u32;
    while round < cfg.max_cofactors && rem.terms.len() > 0usize && steps_used < cfg.step_budget
        invariant round <= cfg.max_cofactors
        invariant cofactors.len() == (round as usize)
        decreases cfg.max_cofactors - round
    {
        let cur_m = poly_measure(&rem);
        let mut best_cf: Option<RingCofactor> = Option::None;
        let mut best_next: Option<ExecPoly> = Option::None;
        let mut best_m = cur_m;

        let mut hdi: usize = 0usize;
        while hdi < hyp_diffs.len() && steps_used < cfg.step_budget
            invariant hdi <= hyp_diffs.len()
            decreases hyp_diffs.len() - hdi
        {
            let hyp_id = hyp_diffs[hdi].0;
            let h_diff = &hyp_diffs[hdi].1;
            let mut fni: usize = 0usize;
            while fni < factor_nodes.len() && steps_used < cfg.step_budget
                invariant fni <= factor_nodes.len()
                decreases factor_nodes.len() - fni
            {
                Steps::tick(1u64);
                steps_used += 1u64;
                let f_node = factor_nodes[fni];
                if let Option::Some(pf) = &poly_tbl[f_node as usize] {
                    if let Option::Some(prod) = exec_poly_mul(pf, h_diff) {
                        if let Option::Some(cand_rem) = exec_poly_sub(&rem, &prod) {
                            let cand_m = poly_measure(&cand_rem);
                            if cand_m.0 == 0usize {
                                cofactors.push(RingCofactor {
                                    hyp: hyp_id,
                                    factor: f_node,
                                });
                                let count = u32::narrow(cofactors.len());
                                return Result::Ok(RingCert {
                                    cofactors: Radix::from_vec(cofactors),
                                    cofactor_count: count,
                                });
                            }
                            if cand_m.0 < best_m.0
                                || (cand_m.0 == best_m.0 && cand_m.1 < best_m.1)
                            {
                                best_m = cand_m;
                                best_cf = Option::Some(RingCofactor {
                                    hyp: hyp_id,
                                    factor: f_node,
                                });
                                best_next = Option::Some(cand_rem);
                            }
                        }
                    }
                }
                fni += 1usize;
            }
            hdi += 1usize;
        }

        match (best_cf, best_next) {
            (Option::Some(cf), Option::Some(next_rem)) => {
                cofactors.push(cf);
                rem = next_rem;
                round += 1u32;
            }
            _ => return Result::Err(TacFail::NoCertificate),
        }
    }

    if rem.terms.len() == 0usize {
        let count = u32::narrow(cofactors.len());
        Result::Ok(RingCert {
            cofactors: Radix::from_vec(cofactors),
            cofactor_count: count,
        })
    } else {
        Result::Err(TacFail::NoCertificate)
    }
}

// ---- Configuration Laws -----------------------------------------------------------------------------

/// `empty_ring_cert()` carries zero cofactors and an empty cofactor radix table.
#[simp]
pub law empty_ring_cert_zero_cofactors()
    ensures empty_ring_cert().cofactor_count == 0u32
    by crush([empty_ring_cert::ensures()]);

/// Default `ring` configuration enables kernel pre-checking with positive step and cofactor budgets.
#[simp]
pub law ring_default_config_valid()
    ensures RingConfig::default_ring().step_budget == RING_STEP_BUDGET
        && RingConfig::default_ring().max_cofactors > 0u32
        && RingConfig::default_ring().precheck_in_kernel
    by crush([RingConfig::default_ring]);
