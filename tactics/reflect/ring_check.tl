//! Reflective commutative-semiring normalizer (`Ring`) over `Nat` and `Int` with literal and
//! additive `pow` exponents (`tactics/reflect/ring_check.tl`).
//!
//! Implements `door::api::Reflect` for `Ring`:
//! - Reified polynomial DAG (`RingProblem`) and optional Nullstellensatz cofactor certificate
//!   (`RingCert`) derive `Quote`, storing every indexed table (`nodes`, `exps`, `hyps`, `cofactors`)
//!   in `ir::dialect::Radix` (16-way literal `pcb::radix::Radix` trees under the kernel data rules, zero linear
//!   `List` lookup, zero `Nat` literals above 4 Kbit).
//! - Handles BOTH `RingDomain::Nat` (commutative semiring `+`, `*`, `u64` literals, `.pow(e)`) and
//!   `RingDomain::Int` (commutative ring `+`, `-`, unary `-`, `*`, `i64` literals, `.pow(e)`).
//! - Supports BOTH literal `pow` exponents (fast binary squaring on composite bases, O(1) exponent
//!   recording on atomic bases) AND additive symbolic `pow` exponents (`base.pow(e1 + e2 + k)` ->
//!   `base.pow(e1) * base.pow(e2) * base.pow(k)` with multiplicative distribution over products,
//!   closing limb-radix and hash polynomial goals directly).
//! - Canonical sparse polynomials use unnested ghost inductives (`FactorKey`, `Mono`, `Poly`,
//!   `numNested == 0`, direct structural recursion, zero `Seq::index_at`, zero `Seq::set`).

use derive::copy::derive;
use door::api::{Quote, Reflect};
use ir::dialect::Radix;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use pcb::pack::bits_test;
use pcb::radix::{Radix as GhostRadix, radix_le_pow_tier_for, radix_tier_for};
use std::alloc::alloc::Alloc;
use std::clone::Clone;
use std::spec::arith::{
    int_add_mul, int_pow_add, int_pow_one, int_pow_succ, int_pow_zero, nat_pow_succ, nat_pow_zero,
};
use tactics_api::attrs::simp;

// ---- Reified Ring Problem & Cofactor Certificate (`#[derive(Quote)]`) ------------------------

/// Maximum literal exponent expanded on a composite polynomial sum via repeated squaring.
pub const MAX_RING_LIT_EXP: u32 = 64u32;

/// Algebraic carrier domain for `RingProblem` (`Nat` commutative semiring or `Int` commutative ring).
#[derive(Copy, Clone, Eq, Quote)]
pub enum RingDomain {
    /// Non-negative commutative semiring `Nat` (`+`, `*`, `NatLit`, `Pow`; rejects `Neg`/`Sub`/`IntLit`).
    Nat,
    /// Signed commutative ring `Int` (`+`, `-`, unary `-`, `*`, `IntLit`, `NatLit`, `Pow`).
    Int,
}

/// One node of an additive `Nat` exponent expression DAG (`RingProblem.exps`).
///
/// Children always carry strictly smaller indices than their parent (`x < i`, `y < i`).
#[derive(Copy, Clone, Eq, Quote)]
pub enum ExpNode {
    /// Constant natural exponent literal `k`.
    Const(u32),
    /// Opaque natural exponent variable `v` (`env.exp_atoms.get(v)`).
    Var(u32),
    /// Additive exponent combination `exp(x) + exp(y)` (`x < i && y < i`).
    Add(u32, u32),
}

/// One node of a commutative-(semi)ring polynomial expression DAG (`RingProblem.nodes`).
///
/// Children always carry strictly smaller indices than their parent (`x < i`, `y < i`).
#[derive(Copy, Clone, Eq, Quote)]
pub enum RingNode {
    /// Opaque carrier atom `a` (`env.nat_atoms[a]` on `Nat`, `env.int_atoms[a]` on `Int`).
    Atom(u32),
    /// Non-negative 64-bit constant literal (valid in both `Nat` and `Int` domains).
    NatLit(u64),
    /// Signed 64-bit constant literal (`Int` domain only).
    IntLit(i64),
    /// Unary negation `-x` (`Int` domain only, `x < i`).
    Neg(u32),
    /// Addition `x + y` (`x < i && y < i`).
    Add(u32, u32),
    /// Subtraction `x - y` (`Int` domain only, `x < i && y < i`).
    Sub(u32, u32),
    /// Multiplication `x * y` (`x < i && y < i`).
    Mul(u32, u32),
    /// Exponentiation `base.pow(exp_node)` (`base < i`, `exp_node` indexes `RingProblem.exps`).
    Pow(u32, u32),
}

/// One polynomial equality hypothesis `lhs == rhs` inside `RingProblem.hyps`.
#[derive(Copy, Clone, Eq, Quote)]
pub struct RingEq {
    /// Left-hand polynomial node index in `RingProblem.nodes`.
    pub lhs: u32,
    /// Right-hand polynomial node index in `RingProblem.nodes`.
    pub rhs: u32,
}

/// Reified commutative-(semi)ring identity obligation (`hyps ==> (lhs == rhs)` over `Nat` or `Int`).
///
/// All indexed tables (`nodes`, `exps`, `hyps`) use `ir::dialect::Radix`, quoting directly to
/// 16-way literal `pcb::radix::Radix` trees under the kernel data rules.
#[derive(Clone, Eq, Quote)]
pub struct RingProblem {
    /// Algebraic domain (`RingDomain::Nat` or `RingDomain::Int`).
    pub domain: RingDomain,
    /// Topological polynomial expression DAG (`children < parent`).
    pub nodes: Radix<RingNode>,
    /// Topological additive exponent DAG (`children < parent`).
    pub exps: Radix<ExpNode>,
    /// Optional equality hypotheses `lhs == rhs` usable via `RingCert.cofactors`.
    pub hyps: Radix<RingEq>,
    /// Number of active hypothesis entries in `hyps` (`0 .. hyp_count`).
    pub hyp_count: u32,
    /// Left-hand target polynomial node index.
    pub lhs: u32,
    /// Right-hand target polynomial node index.
    pub rhs: u32,
}

impl Drop for RingProblem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RingProblem { domain: _, nodes, exps, hyps, hyp_count: _, lhs: _, rhs: _ } = self;
        let _ = (nodes, exps, hyps);
    }
}

/// One Nullstellensatz cofactor entry pairing hypothesis `hyp` with multiplier node `factor`.
#[derive(Copy, Clone, Eq, Quote)]
pub struct RingCofactor {
    /// Index into `RingProblem.hyps` (`hyp < hyp_count`).
    pub hyp: u32,
    /// Cofactor polynomial node index in `RingProblem.nodes`.
    pub factor: u32,
}

/// Reflective `Ring` certificate.
///
/// For pure polynomial identities (no hypotheses needed), `cofactor_count == 0u32` and `Ring::check`
/// checks `norm(lhs) - norm(rhs) == 0`. With polynomial equality hypotheses `p_i == q_i`,
/// `cofactors` supplies multiplier polynomials `c_k` witnessing
/// `norm(lhs) - norm(rhs) - sum_k norm(c_k) * (norm(p_{h_k}) - norm(q_{h_k})) == 0`.
#[derive(Clone, Eq, Quote)]
pub struct RingCert {
    /// Cofactor entries quoted as a 16-way `Radix` literal (empty for pure ring identities).
    pub cofactors: Radix<RingCofactor>,
    /// Number of active cofactor entries in `cofactors` (`0 .. cofactor_count`).
    pub cofactor_count: u32,
}

impl Drop for RingCert {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RingCert { cofactors, cofactor_count: _ } = self;
        let _ = cofactors;
    }
}

// ---- Ghost Environment & Unnested Canonical Polynomial Representation -----------------------

/// Ghost atom valuation environment for `Ring` over `Nat`, `Int`, and `Nat` exponent variables.
pub ghost struct RingEnv {
    /// Valuation of opaque `Int` carrier atoms (`RingDomain::Int`).
    pub int_atoms: GhostRadix<Int>,
    /// Valuation of opaque `Nat` carrier atoms (`RingDomain::Nat`).
    pub nat_atoms: GhostRadix<Nat>,
    /// Valuation of opaque `Nat` exponent variables referenced by `ExpNode::Var`.
    pub exp_atoms: GhostRadix<Nat>,
}

/// Generalized monomial factor key (unnested inductive).
///
/// Represents either an atomic variable `Atom(a)` (`val(a)`) or an irreducible symbolic power
/// `SymPow(base_atom, exp_var)` (`val(base_atom).pow(exp(exp_var))`), allowing additive exponents
/// such as `B.pow(i + 1)` to normalize to `B * (B^i)` canonically.
pub ghost enum FactorKey {
    /// Plain carrier atom `a`.
    Atom(u32),
    /// Symbolic power `atom(base).pow(exp_var(e))`.
    SymPow(u32, u32),
}

/// Strictly sorted canonical monomial product (`numNested == 0`, direct structural recursion).
///
/// Invariant: factors appear in strictly ascending `factor_lt` order with exponents `e > 0`.
pub ghost enum Mono {
    /// Multiplicative identity `1`.
    One,
    /// Product `key^exp * rest` (`exp > 0`, `key < head(rest)`).
    Factor(FactorKey, Nat, Mono),
}

/// Strictly sorted canonical sparse polynomial over `Int` (`numNested == 0`).
///
/// Invariant: monomials appear in strictly ascending `mono_lt` order with non-zero coefficients.
pub ghost enum Poly {
    /// Additive identity `0`.
    Zero,
    /// Sum `coef * mono + rest` (`coef != 0`, `mono < head(rest)`).
    Term(Int, Mono, Poly),
}

/// Canonical decomposition of an additive exponent expression `const_part + sum(vars)` (`numNested == 0`).
pub ghost enum ExpVars {
    /// No symbolic exponent variables.
    Nil,
    /// One symbolic exponent variable `v` followed by `rest`.
    Cons(u32, ExpVars),
}

/// Decomposed additive exponent `const_part + sum(vars)` produced from `ExpNode`.
pub ghost struct SplitExp {
    /// Constant literal summand of the exponent.
    pub const_part: Nat,
    /// Additive symbolic exponent variable factors (each contributes `base.pow(exp_atoms[v])`).
    pub vars: ExpVars,
}

// ---- Radix Readers & Semantics (`denote` Helpers, `open(pub)`) -------------------------------

/// Reads polynomial node `i` from `p.nodes` via O(log_16 N) radix lookup.
pub open(pub) ghost fn ring_node_at(p: &RingProblem, i: u32) -> Option<RingNode> {
    match p.nodes.get(i as usize) {
        Option::Some(n) => Option::Some(*n),
        Option::None => Option::None,
    }
}

/// Reads exponent node `i` from `p.exps` via O(log_16 N) radix lookup.
pub open(pub) ghost fn ring_exp_at(p: &RingProblem, i: u32) -> Option<ExpNode> {
    match p.exps.get(i as usize) {
        Option::Some(e) => Option::Some(*e),
        Option::None => Option::None,
    }
}

/// Reads hypothesis equality `h` from `p.hyps` via O(log_16 N) radix lookup.
pub open(pub) ghost fn ring_hyp_at(p: &RingProblem, h: u32) -> Option<RingEq> {
    if h < p.hyp_count {
        match p.hyps.get(h as usize) {
            Option::Some(eq) => Option::Some(*eq),
            Option::None => Option::None,
        }
    } else {
        Option::None
    }
}

/// Reads cofactor entry `k` from `c.cofactors` via O(log_16 N) radix lookup.
pub open(pub) ghost fn ring_cofactor_at(c: &RingCert, k: u32) -> Option<RingCofactor> {
    if k < c.cofactor_count {
        match c.cofactors.get(k as usize) {
            Option::Some(cf) => Option::Some(*cf),
            Option::None => Option::None,
        }
    } else {
        Option::None
    }
}

/// Reads an `Int` atom from `r`, defaulting absent entries to `0`.
pub open(pub) ghost fn ring_get_int(r: GhostRadix<Int>, a: Nat) -> Int {
    match r.get(a) {
        Option::Some(v) => v,
        Option::None => 0,
    }
}

/// Reads a `Nat` atom from `r`, defaulting absent entries to `0`.
pub open(pub) ghost fn ring_get_nat(r: GhostRadix<Nat>, a: Nat) -> Nat {
    match r.get(a) {
        Option::Some(v) => v,
        Option::None => 0,
    }
}

/// Evaluates additive exponent node `i` of `p` to an exact `Nat` under `env.exp_atoms`.
pub open(pub) ghost fn ring_eval_exp(p: &RingProblem, i: u32, env: &RingEnv) -> Nat
    decreases i
{
    match ring_exp_at(p, i) {
        Option::Some(ExpNode::Const(k)) => k as Nat,
        Option::Some(ExpNode::Var(v)) => ring_get_nat(env.exp_atoms, v as Nat),
        Option::Some(ExpNode::Add(x, y)) if x < i && y < i => {
            ring_eval_exp(p, x, env) + ring_eval_exp(p, y, env)
        }
        _ => 0,
    }
}

/// Evaluates polynomial node `i` of `p` in `RingDomain::Int` under `env`.
pub open(pub) ghost fn ring_eval_int(p: &RingProblem, i: u32, env: &RingEnv) -> Int
    decreases i
{
    match ring_node_at(p, i) {
        Option::Some(RingNode::Atom(a)) => ring_get_int(env.int_atoms, a as Nat),
        Option::Some(RingNode::NatLit(k)) => k as Int,
        Option::Some(RingNode::IntLit(k)) => k as Int,
        Option::Some(RingNode::Neg(x)) if x < i => -ring_eval_int(p, x, env),
        Option::Some(RingNode::Add(x, y)) if x < i && y < i => {
            ring_eval_int(p, x, env) + ring_eval_int(p, y, env)
        }
        Option::Some(RingNode::Sub(x, y)) if x < i && y < i => {
            ring_eval_int(p, x, env) - ring_eval_int(p, y, env)
        }
        Option::Some(RingNode::Mul(x, y)) if x < i && y < i => {
            ring_eval_int(p, x, env) * ring_eval_int(p, y, env)
        }
        Option::Some(RingNode::Pow(base, exp)) if base < i => {
            ring_eval_int(p, base, env).pow(ring_eval_exp(p, exp, env))
        }
        _ => 0,
    }
}

/// Evaluates polynomial node `i` of `p` in `RingDomain::Nat` under `env`.
pub open(pub) ghost fn ring_eval_nat(p: &RingProblem, i: u32, env: &RingEnv) -> Nat
    decreases i
{
    match ring_node_at(p, i) {
        Option::Some(RingNode::Atom(a)) => ring_get_nat(env.nat_atoms, a as Nat),
        Option::Some(RingNode::NatLit(k)) => k as Nat,
        Option::Some(RingNode::Add(x, y)) if x < i && y < i => {
            ring_eval_nat(p, x, env) + ring_eval_nat(p, y, env)
        }
        Option::Some(RingNode::Mul(x, y)) if x < i && y < i => {
            ring_eval_nat(p, x, env) * ring_eval_nat(p, y, env)
        }
        Option::Some(RingNode::Pow(base, exp)) if base < i => {
            ring_eval_nat(p, base, env).pow(ring_eval_exp(p, exp, env))
        }
        _ => 0,
    }
}

/// Evaluates one `RingEq` equality in `p.domain`.
pub open(pub) ghost fn ring_eq_holds(p: &RingProblem, eq: RingEq, env: &RingEnv) -> Prop {
    match p.domain {
        RingDomain::Nat => ring_eval_nat(p, eq.lhs, env) == ring_eval_nat(p, eq.rhs, env),
        RingDomain::Int => ring_eval_int(p, eq.lhs, env) == ring_eval_int(p, eq.rhs, env),
    }
}

/// Propositional conjunction of all active polynomial equality hypotheses `0 .. p.hyp_count`.
pub open(pub) ghost fn ring_hyps_hold(p: &RingProblem, env: &RingEnv) -> Prop {
    forall h: u32 {
        match ring_hyp_at(p, h) {
            Option::Some(eq) => ring_eq_holds(p, eq, env),
            Option::None => true,
        }
    }
}

// ---- Canonical Order, Monomial & Polynomial Arithmetic (`open(pub)`) -------------------------

/// Boolean equality on `FactorKey`.
pub open(pub) ghost fn factor_eq(a: FactorKey, b: FactorKey) -> bool {
    match (a, b) {
        (FactorKey::Atom(x), FactorKey::Atom(y)) => x == y,
        (FactorKey::SymPow(b1, e1), FactorKey::SymPow(b2, e2)) => b1 == b2 && e1 == e2,
        _ => false,
    }
}

/// Strict total order on `FactorKey` (`Atom` before `SymPow`, then lexicographic on `u32` IDs).
pub open(pub) ghost fn factor_lt(a: FactorKey, b: FactorKey) -> bool {
    match (a, b) {
        (FactorKey::Atom(x), FactorKey::Atom(y)) => x < y,
        (FactorKey::Atom(_), FactorKey::SymPow(_, _)) => true,
        (FactorKey::SymPow(_, _), FactorKey::Atom(_)) => false,
        (FactorKey::SymPow(b1, e1), FactorKey::SymPow(b2, e2)) => {
            b1 < b2 || (b1 == b2 && e1 < e2)
        }
    }
}

/// Structural equality on canonical monomials `Mono`.
pub open(pub) ghost fn mono_eq(a: Mono, b: Mono) -> bool
    decreases a
{
    match (a, b) {
        (Mono::One, Mono::One) => true,
        (Mono::Factor(ka, ea, ra), Mono::Factor(kb, eb, rb)) => {
            factor_eq(ka, kb) && ea == eb && mono_eq(ra, rb)
        }
        _ => false,
    }
}

/// Strict total lexicographic order on canonical monomials `Mono`.
pub open(pub) ghost fn mono_lt(a: Mono, b: Mono) -> bool
    decreases a
{
    match (a, b) {
        (Mono::One, Mono::One) => false,
        (Mono::One, Mono::Factor(_, _, _)) => true,
        (Mono::Factor(_, _, _), Mono::One) => false,
        (Mono::Factor(ka, ea, ra), Mono::Factor(kb, eb, rb)) => {
            if factor_lt(ka, kb) {
                true
            } else if factor_lt(kb, ka) {
                false
            } else if ea < eb {
                true
            } else if eb < ea {
                false
            } else {
                mono_lt(ra, rb)
            }
        }
    }
}

/// Structural merge multiplying two sorted canonical monomials, adding exponents of matching keys.
pub open(pub) ghost fn mono_mul(a: Mono, b: Mono) -> Mono
    decreases (a, b)
{
    match (a, b) {
        (Mono::One, rhs) => rhs,
        (lhs, Mono::One) => lhs,
        (Mono::Factor(ka, ea, ra), Mono::Factor(kb, eb, rb)) => {
            if factor_lt(ka, kb) {
                Mono::Factor(ka, ea, mono_mul(ra, Mono::Factor(kb, eb, rb)))
            } else if factor_lt(kb, ka) {
                Mono::Factor(kb, eb, mono_mul(Mono::Factor(ka, ea, ra), rb))
            } else {
                Mono::Factor(ka, ea + eb, mono_mul(ra, rb))
            }
        }
    }
}

/// Constant polynomial `c` (`Poly::Zero` when `c == 0`).
pub open(pub) ghost fn poly_const(c: Int) -> Poly {
    if c == 0 { Poly::Zero } else { Poly::Term(c, Mono::One, Poly::Zero) }
}

/// Single-factor polynomial `1 * key^exp` (`1` when `exp == 0`).
pub open(pub) ghost fn poly_factor(key: FactorKey, exp: Nat) -> Poly {
    if exp == 0 {
        Poly::Term(1, Mono::One, Poly::Zero)
    } else {
        Poly::Term(1, Mono::Factor(key, exp, Mono::One), Poly::Zero)
    }
}

/// Structural negation `-p` of a canonical polynomial.
pub open(pub) ghost fn poly_neg(p: Poly) -> Poly
    decreases p
{
    match p {
        Poly::Zero => Poly::Zero,
        Poly::Term(c, m, r) => Poly::Term(-c, m, poly_neg(r)),
    }
}

/// Structural merge adding two sorted canonical polynomials, dropping zero-coefficient cancellations.
pub open(pub) ghost fn poly_add(a: Poly, b: Poly) -> Poly
    decreases (a, b)
{
    match (a, b) {
        (Poly::Zero, rhs) => rhs,
        (lhs, Poly::Zero) => lhs,
        (Poly::Term(ca, ma, ra), Poly::Term(cb, mb, rb)) => {
            if mono_lt(ma, mb) {
                Poly::Term(ca, ma, poly_add(ra, Poly::Term(cb, mb, rb)))
            } else if mono_lt(mb, ma) {
                Poly::Term(cb, mb, poly_add(Poly::Term(ca, ma, ra), rb))
            } else {
                let sum = ca + cb;
                let rest = poly_add(ra, rb);
                if sum == 0 { rest } else { Poly::Term(sum, ma, rest) }
            }
        }
    }
}

/// Canonical polynomial subtraction `a - b == poly_add(a, poly_neg(b))`.
pub open(pub) ghost fn poly_sub(a: Poly, b: Poly) -> Poly {
    poly_add(a, poly_neg(b))
}

/// Inserts a single scaled term `(c, m)` into a canonical polynomial in sorted order.
pub open(pub) ghost fn poly_insert_term(c: Int, m: Mono, p: Poly) -> Poly
    decreases p
{
    if c == 0 {
        p
    } else {
        match p {
            Poly::Zero => Poly::Term(c, m, Poly::Zero),
            Poly::Term(cp, mp, rp) => {
                if mono_lt(m, mp) {
                    Poly::Term(c, m, Poly::Term(cp, mp, rp))
                } else if mono_lt(mp, m) {
                    Poly::Term(cp, mp, poly_insert_term(c, m, rp))
                } else {
                    let sum = c + cp;
                    if sum == 0 { rp } else { Poly::Term(sum, m, rp) }
                }
            }
        }
    }
}

/// Multiplies every term of `p` by `(c, m)` while preserving canonical monomial ordering.
pub open(pub) ghost fn poly_scale_mono(c: Int, m: Mono, p: Poly) -> Poly
    decreases p
{
    if c == 0 {
        Poly::Zero
    } else {
        match p {
            Poly::Zero => Poly::Zero,
            Poly::Term(cp, mp, rp) => {
                poly_insert_term(c * cp, mono_mul(m, mp), poly_scale_mono(c, m, rp))
            }
        }
    }
}

/// Canonical polynomial multiplication `a * b`.
pub open(pub) ghost fn poly_mul(a: Poly, b: Poly) -> Poly
    decreases a
{
    match a {
        Poly::Zero => Poly::Zero,
        Poly::Term(ca, ma, ra) => poly_add(poly_scale_mono(ca, ma, b), poly_mul(ra, b)),
    }
}

/// Binary exponentiation `p^exp` on canonical polynomials for literal exponent `exp`.
pub open(pub) ghost fn poly_pow_lit(p: Poly, exp: Nat) -> Poly
    decreases exp
{
    if exp == 0 {
        poly_const(1)
    } else if exp == 1 {
        p
    } else {
        let half = poly_pow_lit(p, exp / 2);
        let sq = poly_mul(half, half);
        if exp % 2 == 0 { sq } else { poly_mul(sq, p) }
    }
}

/// Structural check whether canonical polynomial `p` is identically zero.
pub open(pub) ghost fn poly_is_zero(p: Poly) -> bool {
    match p {
        Poly::Zero => true,
        Poly::Term(_, _, _) => false,
    }
}

// ---- Additive Exponent Splitting & Polynomial Normalization (`open(pub)`) ---------------------------

/// Appends two `ExpVars` lists structurally.
pub open(pub) ghost fn exp_vars_append(a: ExpVars, b: ExpVars) -> ExpVars
    decreases a
{
    match a {
        ExpVars::Nil => b,
        ExpVars::Cons(v, rest) => ExpVars::Cons(v, exp_vars_append(rest, b)),
    }
}

/// Splits additive exponent node `i` into `const_part + sum(vars)`.
pub open(pub) ghost fn split_exp(p: &RingProblem, i: u32) -> SplitExp
    decreases i
{
    match ring_exp_at(p, i) {
        Option::Some(ExpNode::Const(k)) => SplitExp { const_part: k as Nat, vars: ExpVars::Nil },
        Option::Some(ExpNode::Var(v)) => {
            SplitExp { const_part: 0, vars: ExpVars::Cons(v, ExpVars::Nil) }
        }
        Option::Some(ExpNode::Add(x, y)) if x < i && y < i => {
            let sx = split_exp(p, x);
            let sy = split_exp(p, y);
            SplitExp {
                const_part: sx.const_part + sy.const_part,
                vars: exp_vars_append(sx.vars, sy.vars),
            }
        }
        _ => SplitExp { const_part: 0, vars: ExpVars::Nil },
    }
}

/// Multiplies `acc` by `FactorKey::SymPow(base_atom, v)` for every variable `v` in `vars`.
pub open(pub) ghost fn mul_sym_pows(base_atom: u32, vars: ExpVars, acc: Poly) -> Poly
    decreases vars
{
    match vars {
        ExpVars::Nil => acc,
        ExpVars::Cons(v, rest) => {
            mul_sym_pows(
                base_atom,
                rest,
                poly_mul(acc, poly_factor(FactorKey::SymPow(base_atom, v), 1)),
            )
        }
    }
}

/// Checks whether node `i` is well-formed for `RingDomain::Nat` (no `IntLit`, `Neg`, or `Sub`).
pub open(pub) ghost fn ring_nat_valid(p: &RingProblem, i: u32) -> bool
    decreases i
{
    match ring_node_at(p, i) {
        Option::Some(RingNode::Atom(_)) => true,
        Option::Some(RingNode::NatLit(_)) => true,
        Option::Some(RingNode::Add(x, y)) if x < i && y < i => {
            ring_nat_valid(p, x) && ring_nat_valid(p, y)
        }
        Option::Some(RingNode::Mul(x, y)) if x < i && y < i => {
            ring_nat_valid(p, x) && ring_nat_valid(p, y)
        }
        Option::Some(RingNode::Pow(base, _)) if base < i => ring_nat_valid(p, base),
        _ => false,
    }
}

/// Normalizes `base.pow(exp_idx)` using literal exponent expansion and additive exponent splitting.
///
/// - On `Atom(a)` with exponent `c + v_1 + .. + v_k`, produces `a^c * (a^v_1) * .. * (a^v_k)` in O(k).
/// - On `Mul(x, y)`, distributes `(x * y)^e == x^e * y^e` recursively.
/// - On a composite sum with pure literal exponent `c <= MAX_RING_LIT_EXP` and empty `vars`, expands
///   via binary exponentiation `poly_pow_lit`.
pub open(pub) ghost fn ring_norm_pow(p: &RingProblem, base: u32, exp_idx: u32) -> Option<Poly>
    decreases (base, 1u32)
{
    let se = split_exp(p, exp_idx);
    match ring_node_at(p, base) {
        Option::Some(RingNode::Atom(a)) => {
            let lit_part = poly_factor(FactorKey::Atom(a), se.const_part);
            Option::Some(mul_sym_pows(a, se.vars, lit_part))
        }
        Option::Some(RingNode::Mul(x, y)) if x < base && y < base => {
            match (ring_norm_pow(p, x, exp_idx), ring_norm_pow(p, y, exp_idx)) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_mul(px, py)),
                _ => Option::None,
            }
        }
        _ => match se.vars {
            ExpVars::Nil => {
                if se.const_part <= (MAX_RING_LIT_EXP as Nat) {
                    match ring_norm(p, base) {
                        Option::Some(pb) => Option::Some(poly_pow_lit(pb, se.const_part)),
                        Option::None => Option::None,
                    }
                } else {
                    Option::None
                }
            }
            ExpVars::Cons(_, _) => Option::None,
        },
    }
}

/// Normalizes polynomial node `i` of `p` into canonical sparse form `Poly`.
pub open(pub) ghost fn ring_norm(p: &RingProblem, i: u32) -> Option<Poly>
    decreases (i, 0u32)
{
    match ring_node_at(p, i) {
        Option::Some(RingNode::Atom(a)) => Option::Some(poly_factor(FactorKey::Atom(a), 1)),
        Option::Some(RingNode::NatLit(k)) => Option::Some(poly_const(k as Int)),
        Option::Some(RingNode::IntLit(k)) => match p.domain {
            RingDomain::Int => Option::Some(poly_const(k as Int)),
            RingDomain::Nat => Option::None,
        },
        Option::Some(RingNode::Neg(x)) if x < i => match p.domain {
            RingDomain::Int => match ring_norm(p, x) {
                Option::Some(px) => Option::Some(poly_neg(px)),
                Option::None => Option::None,
            },
            RingDomain::Nat => Option::None,
        },
        Option::Some(RingNode::Add(x, y)) if x < i && y < i => {
            match (ring_norm(p, x), ring_norm(p, y)) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_add(px, py)),
                _ => Option::None,
            }
        }
        Option::Some(RingNode::Sub(x, y)) if x < i && y < i => match p.domain {
            RingDomain::Int => match (ring_norm(p, x), ring_norm(p, y)) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_sub(px, py)),
                _ => Option::None,
            },
            RingDomain::Nat => Option::None,
        },
        Option::Some(RingNode::Mul(x, y)) if x < i && y < i => {
            match (ring_norm(p, x), ring_norm(p, y)) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_mul(px, py)),
                _ => Option::None,
            }
        }
        Option::Some(RingNode::Pow(base, exp_idx)) if base < i => ring_norm_pow(p, base, exp_idx),
        _ => Option::None,
    }
}

/// Bottom-up memoized table for `split_exp` across exponent DAG nodes `0 ..= k` (linear O(|exps| log_16 N),
/// eliminating O(2^d) DAG-diamond re-traversal).
pub open(pub) ghost fn split_exp_upto(
    p: &RingProblem,
    exp_tier: Nat,
    k: u32,
) -> GhostRadix<SplitExp>
    decreases k
{
    let prev = if k == 0u32 {
        GhostRadix::Empty
    } else {
        split_exp_upto(p, exp_tier, k - 1u32)
    };
    let entry = match ring_exp_at(p, k) {
        Option::Some(ExpNode::Const(c)) => SplitExp { const_part: c as Nat, vars: ExpVars::Nil },
        Option::Some(ExpNode::Var(v)) => {
            SplitExp { const_part: 0, vars: ExpVars::Cons(v, ExpVars::Nil) }
        }
        Option::Some(ExpNode::Add(x, y)) if x < k && y < k => {
            let sx = match prev.get(x as Nat) {
                Option::Some(s) => s,
                Option::None => SplitExp { const_part: 0, vars: ExpVars::Nil },
            };
            let sy = match prev.get(y as Nat) {
                Option::Some(s) => s,
                Option::None => SplitExp { const_part: 0, vars: ExpVars::Nil },
            };
            SplitExp {
                const_part: sx.const_part + sy.const_part,
                vars: exp_vars_append(sx.vars, sy.vars),
            }
        }
        _ => SplitExp { const_part: 0, vars: ExpVars::Nil },
    };
    prev.put(exp_tier, k as Nat, entry)
}

/// Computes the maximum `RingProblem.nodes` index referenced by `lhs`, `rhs`, and all `rem` cofactors.
pub open(pub) ghost fn ring_max_node_idx(p: &RingProblem, c: &RingCert, rem: u32, cur: u32) -> u32
    decreases rem
{
    if rem == 0u32 {
        cur
    } else {
        let k = rem - 1u32;
        let next = match ring_cofactor_at(c, k) {
            Option::Some(cf) => {
                let m1 = if cf.factor > cur { cf.factor } else { cur };
                match ring_hyp_at(p, cf.hyp) {
                    Option::Some(eq) => {
                        let m2 = if eq.lhs > m1 { eq.lhs } else { m1 };
                        if eq.rhs > m2 { eq.rhs } else { m2 }
                    }
                    Option::None => m1,
                }
            }
            Option::None => cur,
        };
        ring_max_node_idx(p, c, k, next)
    }
}

/// Computes the maximum `RingProblem.exps` index referenced by any `Pow(_, exp_idx)` in `0 ..= k`.
pub open(pub) ghost fn ring_max_exp_idx(p: &RingProblem, k: u32, cur: u32) -> u32
    decreases k
{
    let next = match ring_node_at(p, k) {
        Option::Some(RingNode::Pow(_, exp_idx)) if exp_idx > cur => exp_idx,
        _ => cur,
    };
    if k == 0u32 { next } else { ring_max_exp_idx(p, k - 1u32, next) }
}

/// Checks that a `Mul`-chain base of `Pow` has no repeated `Mul` node (preventing O(2^d) blowup
/// when distributing `(x * x)^e`), using a packed `Nat` bitmask.
pub open(pub) ghost fn ring_pow_mul_tree_ok(p: &RingProblem, base: u32, seen: Nat) -> Option<Nat>
    decreases base
{
    match ring_node_at(p, base) {
        Option::Some(RingNode::Mul(x, y)) if x < base && y < base => {
            if bits_test(seen, base as Nat) {
                Option::None
            } else {
                match ring_pow_mul_tree_ok(p, x, seen + (2 as Nat).pow(base as Nat)) {
                    Option::Some(seen1) => ring_pow_mul_tree_ok(p, y, seen1),
                    Option::None => Option::None,
                }
            }
        }
        _ => Option::Some(seen),
    }
}

/// Normalizes `base.pow(exp_idx)` using pre-memoized `exp_tbl` and `poly_tbl` (no recursive `ring_norm`
/// or `split_exp` re-traversal).
pub open(pub) ghost fn ring_norm_pow_memo(
    p: &RingProblem,
    base: u32,
    se: SplitExp,
    poly_tbl: &GhostRadix<Poly>,
) -> Option<Poly>
    decreases base
{
    match ring_node_at(p, base) {
        Option::Some(RingNode::Atom(a)) => {
            let lit_part = poly_factor(FactorKey::Atom(a), se.const_part);
            Option::Some(mul_sym_pows(a, se.vars, lit_part))
        }
        Option::Some(RingNode::Mul(x, y)) if x < base && y < base => {
            match (
                ring_norm_pow_memo(p, x, se, poly_tbl),
                ring_norm_pow_memo(p, y, se, poly_tbl),
            ) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_mul(px, py)),
                _ => Option::None,
            }
        }
        _ => match se.vars {
            ExpVars::Nil => {
                if se.const_part <= (MAX_RING_LIT_EXP as Nat) {
                    match poly_tbl.get(base as Nat) {
                        Option::Some(pb) => Option::Some(poly_pow_lit(pb, se.const_part)),
                        Option::None => Option::None,
                    }
                } else {
                    Option::None
                }
            }
            ExpVars::Cons(_, _) => Option::None,
        },
    }
}

/// Bottom-up memoized polynomial normalizer across DAG nodes `0 ..= k` (linear O(|nodes| log_16 N),
/// eliminating O(2^d) DAG-diamond re-traversal).
pub open(pub) ghost fn ring_norm_upto(
    p: &RingProblem,
    exp_tbl: &GhostRadix<SplitExp>,
    node_tier: Nat,
    k: u32,
) -> GhostRadix<Poly>
    decreases k
{
    let prev = if k == 0u32 {
        GhostRadix::Empty
    } else {
        ring_norm_upto(p, exp_tbl, node_tier, k - 1u32)
    };
    let poly_opt: Option<Poly> = match ring_node_at(p, k) {
        Option::Some(RingNode::Atom(a)) => Option::Some(poly_factor(FactorKey::Atom(a), 1)),
        Option::Some(RingNode::NatLit(c)) => Option::Some(poly_const(c as Int)),
        Option::Some(RingNode::IntLit(c)) => match p.domain {
            RingDomain::Int => Option::Some(poly_const(c as Int)),
            RingDomain::Nat => Option::None,
        },
        Option::Some(RingNode::Neg(x)) if x < k => match p.domain {
            RingDomain::Int => match prev.get(x as Nat) {
                Option::Some(px) => Option::Some(poly_neg(px)),
                Option::None => Option::None,
            },
            RingDomain::Nat => Option::None,
        },
        Option::Some(RingNode::Add(x, y)) if x < k && y < k => {
            match (prev.get(x as Nat), prev.get(y as Nat)) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_add(px, py)),
                _ => Option::None,
            }
        }
        Option::Some(RingNode::Sub(x, y)) if x < k && y < k => match p.domain {
            RingDomain::Int => match (prev.get(x as Nat), prev.get(y as Nat)) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_sub(px, py)),
                _ => Option::None,
            },
            RingDomain::Nat => Option::None,
        },
        Option::Some(RingNode::Mul(x, y)) if x < k && y < k => {
            match (prev.get(x as Nat), prev.get(y as Nat)) {
                (Option::Some(px), Option::Some(py)) => Option::Some(poly_mul(px, py)),
                _ => Option::None,
            }
        }
        Option::Some(RingNode::Pow(base, exp_idx)) if base < k => {
            if ring_pow_mul_tree_ok(p, base, 0).is_none() {
                Option::None
            } else {
                let se = match exp_tbl.get(exp_idx as Nat) {
                    Option::Some(s) => s,
                    Option::None => SplitExp { const_part: 0, vars: ExpVars::Nil },
                };
                ring_norm_pow_memo(p, base, se, &prev)
            }
        }
        _ => Option::None,
    };
    match poly_opt {
        Option::Some(poly) => prev.put(node_tier, k as Nat, poly),
        Option::None => prev,
    }
}

/// Subtracts `sum_{k < rem} poly_tbl[factor_k] * (poly_tbl[h_k.lhs] - poly_tbl[h_k.rhs])` from `acc`
/// using O(log_16 N) lookups into the bottom-up memoized table `poly_tbl`.
pub open(pub) ghost fn ring_apply_cofactors_memo(
    p: &RingProblem,
    c: &RingCert,
    poly_tbl: &GhostRadix<Poly>,
    rem: u32,
    acc: Poly,
) -> Option<Poly>
    decreases rem
{
    if rem == 0u32 {
        Option::Some(acc)
    } else {
        let k = rem - 1u32;
        match ring_cofactor_at(c, k) {
            Option::None => Option::None,
            Option::Some(cf) => match ring_hyp_at(p, cf.hyp) {
                Option::None => Option::None,
                Option::Some(eq) => {
                    match (
                        poly_tbl.get(cf.factor as Nat),
                        poly_tbl.get(eq.lhs as Nat),
                        poly_tbl.get(eq.rhs as Nat),
                    ) {
                        (Option::Some(pf), Option::Some(pl), Option::Some(pr)) => {
                            let next = poly_sub(acc, poly_mul(pf, poly_sub(pl, pr)));
                            ring_apply_cofactors_memo(p, c, poly_tbl, k, next)
                        }
                        _ => Option::None,
                    }
                }
            },
        }
    }
}

/// Subtracts `sum_{k < rem} norm(factor_k) * (norm(h_k.lhs) - norm(h_k.rhs))` from `acc`.
pub open(pub) ghost fn ring_apply_cofactors(
    p: &RingProblem,
    c: &RingCert,
    rem: u32,
    acc: Poly,
) -> Option<Poly>
    decreases rem
{
    if rem == 0u32 {
        Option::Some(acc)
    } else {
        let k = rem - 1u32;
        match ring_cofactor_at(c, k) {
            Option::None => Option::None,
            Option::Some(cf) => match ring_hyp_at(p, cf.hyp) {
                Option::None => Option::None,
                Option::Some(eq) => {
                    match (ring_norm(p, cf.factor), ring_norm(p, eq.lhs), ring_norm(p, eq.rhs)) {
                        (Option::Some(pf), Option::Some(pl), Option::Some(pr)) => {
                            let next = poly_sub(acc, poly_mul(pf, poly_sub(pl, pr)));
                            ring_apply_cofactors(p, c, k, next)
                        }
                        _ => Option::None,
                    }
                }
            },
        }
    }
}

// ---- Soundness Evaluation & Proofs (Module-Private Ghost Specs & Laws) ------------------------------

/// Unified `Int`-valued carrier lookup (`nat_atoms[a] as Int` on `Nat`, `int_atoms[a]` on `Int`).
ghost fn carrier_atom_int(domain: RingDomain, env: RingEnv, a: u32) -> Int {
    match domain {
        RingDomain::Nat => ring_get_nat(env.nat_atoms, a as Nat) as Int,
        RingDomain::Int => ring_get_int(env.int_atoms, a as Nat),
    }
}

ghost fn eval_factor(domain: RingDomain, env: RingEnv, key: FactorKey) -> Int {
    match key {
        FactorKey::Atom(a) => carrier_atom_int(domain, env, a),
        FactorKey::SymPow(base_atom, exp_var) => {
            carrier_atom_int(domain, env, base_atom).pow(ring_get_nat(env.exp_atoms, exp_var as Nat))
        }
    }
}

ghost fn eval_mono(domain: RingDomain, env: RingEnv, m: Mono) -> Int
    decreases m
{
    match m {
        Mono::One => 1,
        Mono::Factor(key, exp, rest) => eval_factor(domain, env, key).pow(exp) * eval_mono(domain, env, rest),
    }
}

ghost fn eval_poly(domain: RingDomain, env: RingEnv, p: Poly) -> Int
    decreases p
{
    match p {
        Poly::Zero => 0,
        Poly::Term(c, m, rest) => c * eval_mono(domain, env, m) + eval_poly(domain, env, rest),
    }
}

ghost fn eval_exp_vars(env: RingEnv, vs: ExpVars) -> Nat
    decreases vs
{
    match vs {
        ExpVars::Nil => 0,
        ExpVars::Cons(v, rest) => ring_get_nat(env.exp_atoms, v as Nat) + eval_exp_vars(env, rest),
    }
}

ghost fn eval_node_unified(p: RingProblem, i: u32, env: RingEnv) -> Int {
    match p.domain {
        RingDomain::Nat => ring_eval_nat(&p, i, &env) as Int,
        RingDomain::Int => ring_eval_int(&p, i, &env),
    }
}

law int_mul_pow_law(a: Int, b: Int, n: Nat)
    ensures (a * b).pow(n) == a.pow(n) * b.pow(n)
    decreases n
{
    if n == 0 {
        by crush([int_pow_zero])
    } else {
        int_mul_pow_law(a, b, n - 1);
        by crush([int_pow_succ, Int::mul_assoc, Int::mul_comm, Int::mul_left_comm])
    }
}

law nat_pow_as_int(a: Nat, n: Nat)
    ensures (a.pow(n) as Int) == (a as Int).pow(n)
    decreases n
{
    if n == 0 {
        by crush([nat_pow_zero, int_pow_zero])
    } else {
        nat_pow_as_int(a, n - 1);
        by crush([nat_pow_succ, int_pow_succ])
    }
}

law factor_lt_irrefl(a: FactorKey, b: FactorKey)
    requires !factor_lt(a, b) && !factor_lt(b, a)
    ensures a == b
    by crush([factor_lt]);

law mono_lt_irrefl(a: Mono, b: Mono)
    requires !mono_lt(a, b) && !mono_lt(b, a)
    ensures a == b
    decreases a
{
    match (a, b) {
        (Mono::One, Mono::One) => by crush,
        (Mono::Factor(ka, ea, ra), Mono::Factor(kb, eb, rb)) => {
            factor_lt_irrefl(ka, kb);
            mono_lt_irrefl(ra, rb);
            by crush([mono_lt])
        }
        _ => by crush([mono_lt]),
    }
}

law mono_mul_sound(domain: RingDomain, env: RingEnv, a: Mono, b: Mono)
    ensures eval_mono(domain, env, mono_mul(a, b))
        == eval_mono(domain, env, a) * eval_mono(domain, env, b)
    decreases (a, b)
{
    match (a, b) {
        (Mono::One, _) => by crush([mono_mul, eval_mono]),
        (_, Mono::One) => by crush([mono_mul, eval_mono]),
        (Mono::Factor(ka, ea, ra), Mono::Factor(kb, eb, rb)) => {
            if factor_lt(ka, kb) {
                mono_mul_sound(domain, env, ra, Mono::Factor(kb, eb, rb));
                by crush([mono_mul, eval_mono, Int::mul_assoc])
            } else if factor_lt(kb, ka) {
                mono_mul_sound(domain, env, Mono::Factor(ka, ea, ra), rb);
                by crush([mono_mul, eval_mono, Int::mul_assoc, Int::mul_left_comm])
            } else {
                factor_lt_irrefl(ka, kb);
                mono_mul_sound(domain, env, ra, rb);
                int_pow_add(eval_factor(domain, env, ka), ea, eb);
                by crush([mono_mul, eval_mono, Int::mul_assoc, Int::mul_left_comm])
            }
        }
    }
}

law poly_neg_sound(domain: RingDomain, env: RingEnv, p: Poly)
    ensures eval_poly(domain, env, poly_neg(p)) == -eval_poly(domain, env, p)
    decreases p
{
    match p {
        Poly::Zero => by crush([poly_neg, eval_poly]),
        Poly::Term(_, _, r) => {
            poly_neg_sound(domain, env, r);
            by crush([poly_neg, eval_poly])
        }
    }
}

law poly_add_sound(domain: RingDomain, env: RingEnv, a: Poly, b: Poly)
    ensures eval_poly(domain, env, poly_add(a, b))
        == eval_poly(domain, env, a) + eval_poly(domain, env, b)
    decreases (a, b)
{
    match (a, b) {
        (Poly::Zero, _) => by crush([poly_add, eval_poly]),
        (_, Poly::Zero) => by crush([poly_add, eval_poly]),
        (Poly::Term(ca, ma, ra), Poly::Term(cb, mb, rb)) => {
            if mono_lt(ma, mb) {
                poly_add_sound(domain, env, ra, Poly::Term(cb, mb, rb));
                by crush([poly_add, eval_poly])
            } else if mono_lt(mb, ma) {
                poly_add_sound(domain, env, Poly::Term(ca, ma, ra), rb);
                by crush([poly_add, eval_poly])
            } else {
                mono_lt_irrefl(ma, mb);
                poly_add_sound(domain, env, ra, rb);
                by crush([poly_add, eval_poly, int_add_mul])
            }
        }
    }
}

law poly_sub_sound(domain: RingDomain, env: RingEnv, a: Poly, b: Poly)
    ensures eval_poly(domain, env, poly_sub(a, b))
        == eval_poly(domain, env, a) - eval_poly(domain, env, b)
{
    poly_add_sound(domain, env, a, poly_neg(b));
    poly_neg_sound(domain, env, b);
    by crush([poly_sub])
}

law poly_insert_term_sound(domain: RingDomain, env: RingEnv, c: Int, m: Mono, p: Poly)
    ensures eval_poly(domain, env, poly_insert_term(c, m, p))
        == c * eval_mono(domain, env, m) + eval_poly(domain, env, p)
    decreases p
{
    if c == 0 {
        by crush([poly_insert_term])
    } else {
        match p {
            Poly::Zero => by crush([poly_insert_term, eval_poly]),
            Poly::Term(_, mp, rp) => {
                if mono_lt(m, mp) {
                    by crush([poly_insert_term, eval_poly])
                } else if mono_lt(mp, m) {
                    poly_insert_term_sound(domain, env, c, m, rp);
                    by crush([poly_insert_term, eval_poly])
                } else {
                    mono_lt_irrefl(m, mp);
                    by crush([poly_insert_term, eval_poly, int_add_mul])
                }
            }
        }
    }
}

law poly_scale_mono_sound(domain: RingDomain, env: RingEnv, c: Int, m: Mono, p: Poly)
    ensures eval_poly(domain, env, poly_scale_mono(c, m, p))
        == (c * eval_mono(domain, env, m)) * eval_poly(domain, env, p)
    decreases p
{
    if c == 0 {
        by crush([poly_scale_mono, eval_poly])
    } else {
        match p {
            Poly::Zero => by crush([poly_scale_mono, eval_poly]),
            Poly::Term(cp, mp, rp) => {
                poly_scale_mono_sound(domain, env, c, m, rp);
                poly_insert_term_sound(domain, env, c * cp, mono_mul(m, mp), poly_scale_mono(c, m, rp));
                mono_mul_sound(domain, env, m, mp);
                by crush([poly_scale_mono, eval_poly, Int::mul_add, Int::mul_assoc, Int::mul_left_comm])
            }
        }
    }
}

law poly_mul_sound(domain: RingDomain, env: RingEnv, a: Poly, b: Poly)
    ensures eval_poly(domain, env, poly_mul(a, b))
        == eval_poly(domain, env, a) * eval_poly(domain, env, b)
    decreases a
{
    match a {
        Poly::Zero => by crush([poly_mul, eval_poly]),
        Poly::Term(ca, ma, ra) => {
            poly_mul_sound(domain, env, ra, b);
            poly_scale_mono_sound(domain, env, ca, ma, b);
            poly_add_sound(domain, env, poly_scale_mono(ca, ma, b), poly_mul(ra, b));
            by crush([poly_mul, eval_poly, int_add_mul])
        }
    }
}

law poly_pow_lit_sound(domain: RingDomain, env: RingEnv, p: Poly, exp: Nat)
    ensures eval_poly(domain, env, poly_pow_lit(p, exp)) == eval_poly(domain, env, p).pow(exp)
    decreases exp
{
    if exp == 0 {
        by crush([poly_pow_lit, poly_const, eval_poly, eval_mono, int_pow_zero])
    } else if exp == 1 {
        by crush([poly_pow_lit, int_pow_one])
    } else {
        let half = poly_pow_lit(p, exp / 2);
        poly_pow_lit_sound(domain, env, p, exp / 2);
        poly_mul_sound(domain, env, half, half);
        let sq = poly_mul(half, half);
        int_pow_add(eval_poly(domain, env, p), exp / 2, exp / 2);
        if exp % 2 == 0 {
            by crush([poly_pow_lit])
        } else {
            poly_mul_sound(domain, env, sq, p);
            int_pow_succ(eval_poly(domain, env, p), 2 * (exp / 2));
            by crush([poly_pow_lit])
        }
    }
}

law exp_vars_append_sound(env: RingEnv, a: ExpVars, b: ExpVars)
    ensures eval_exp_vars(env, exp_vars_append(a, b))
        == eval_exp_vars(env, a) + eval_exp_vars(env, b)
    decreases a
{
    match a {
        ExpVars::Nil => by crush([exp_vars_append, eval_exp_vars]),
        ExpVars::Cons(_, r) => {
            exp_vars_append_sound(env, r, b);
            by crush([exp_vars_append, eval_exp_vars])
        }
    }
}

law split_exp_sound(p: RingProblem, i: u32, env: RingEnv)
    ensures {
        let se = split_exp(&p, i);
        se.const_part + eval_exp_vars(env, se.vars) == ring_eval_exp(&p, i, &env)
    }
    decreases i
{
    match ring_exp_at(&p, i) {
        Option::Some(ExpNode::Const(_)) => by crush([split_exp, ring_eval_exp, eval_exp_vars]),
        Option::Some(ExpNode::Var(_)) => by crush([split_exp, ring_eval_exp, eval_exp_vars]),
        Option::Some(ExpNode::Add(x, y)) if x < i && y < i => {
            split_exp_sound(p, x, env);
            split_exp_sound(p, y, env);
            exp_vars_append_sound(env, split_exp(&p, x).vars, split_exp(&p, y).vars);
            by crush([split_exp, ring_eval_exp])
        }
        _ => by crush([split_exp, ring_eval_exp, eval_exp_vars]),
    }
}

law mul_sym_pows_sound(domain: RingDomain, env: RingEnv, base_atom: u32, vars: ExpVars, acc: Poly)
    ensures eval_poly(domain, env, mul_sym_pows(base_atom, vars, acc))
        == eval_poly(domain, env, acc)
            * carrier_atom_int(domain, env, base_atom).pow(eval_exp_vars(env, vars))
    decreases vars
{
    match vars {
        ExpVars::Nil => by crush([mul_sym_pows, eval_exp_vars, int_pow_zero]),
        ExpVars::Cons(v, rest) => {
            let step_poly = poly_factor(FactorKey::SymPow(base_atom, v), 1);
            let next = poly_mul(acc, step_poly);
            poly_mul_sound(domain, env, acc, step_poly);
            mul_sym_pows_sound(domain, env, base_atom, rest, next);
            int_pow_add(
                carrier_atom_int(domain, env, base_atom),
                ring_get_nat(env.exp_atoms, v as Nat),
                eval_exp_vars(env, rest),
            );
            by crush([mul_sym_pows, eval_exp_vars, poly_factor, eval_poly, eval_mono, eval_factor, int_pow_one, Int::mul_assoc])
        }
    }
}

law ring_norm_pow_sound(p: RingProblem, base: u32, exp_idx: u32, env: RingEnv, out: Poly)
    requires ring_norm_pow(&p, base, exp_idx) == Option::Some(out)
    ensures eval_poly(p.domain, env, out)
        == eval_node_unified(p, base, env).pow(ring_eval_exp(&p, exp_idx, &env))
    decreases (base, 1u32)
{
    let se = split_exp(&p, exp_idx);
    split_exp_sound(p, exp_idx, env);
    match ring_node_at(&p, base) {
        Option::Some(RingNode::Atom(a)) => {
            let lit_part = poly_factor(FactorKey::Atom(a), se.const_part);
            mul_sym_pows_sound(p.domain, env, a, se.vars, lit_part);
            int_pow_add(carrier_atom_int(p.domain, env, a), se.const_part, eval_exp_vars(env, se.vars));
            by crush([
                ring_norm_pow, poly_factor, eval_poly, eval_mono, eval_factor,
                eval_node_unified, ring_eval_nat, ring_eval_int, carrier_atom_int, int_pow_zero,
            ])
        }
        Option::Some(RingNode::Mul(x, y)) if x < base && y < base => {
            let Option::Some(px) = ring_norm_pow(&p, x, exp_idx) else {
                by crush([ring_norm_pow])
            };
            let Option::Some(py) = ring_norm_pow(&p, y, exp_idx) else {
                by crush([ring_norm_pow])
            };
            ring_norm_pow_sound(p, x, exp_idx, env, px);
            ring_norm_pow_sound(p, y, exp_idx, env, py);
            poly_mul_sound(p.domain, env, px, py);
            int_mul_pow_law(
                eval_node_unified(p, x, env),
                eval_node_unified(p, y, env),
                ring_eval_exp(&p, exp_idx, &env),
            );
            by crush([ring_norm_pow, eval_node_unified, ring_eval_nat, ring_eval_int])
        }
        _ => {
            let Option::Some(pb) = ring_norm(&p, base) else {
                by crush([ring_norm_pow])
            };
            ring_norm_sound(p, base, env, pb);
            poly_pow_lit_sound(p.domain, env, pb, se.const_part);
            by crush([ring_norm_pow, eval_exp_vars])
        }
    }
}

law ring_norm_sound(p: RingProblem, i: u32, env: RingEnv, out: Poly)
    requires ring_norm(&p, i) == Option::Some(out)
    ensures eval_poly(p.domain, env, out) == eval_node_unified(p, i, env)
    decreases (i, 0u32)
{
    match ring_node_at(&p, i) {
        Option::Some(RingNode::Atom(_)) => {
            by crush([
                ring_norm, poly_factor, eval_poly, eval_mono, eval_factor,
                eval_node_unified, ring_eval_nat, ring_eval_int, carrier_atom_int, int_pow_one,
            ])
        }
        Option::Some(RingNode::NatLit(_)) | Option::Some(RingNode::IntLit(_)) => {
            by crush([ring_norm, poly_const, eval_poly, eval_mono, eval_node_unified, ring_eval_nat, ring_eval_int])
        }
        Option::Some(RingNode::Neg(x)) if x < i => {
            let Option::Some(px) = ring_norm(&p, x) else {
                by crush([ring_norm])
            };
            ring_norm_sound(p, x, env, px);
            poly_neg_sound(p.domain, env, px);
            by crush([ring_norm, eval_node_unified, ring_eval_int])
        }
        Option::Some(RingNode::Add(x, y)) if x < i && y < i => {
            let Option::Some(px) = ring_norm(&p, x) else {
                by crush([ring_norm])
            };
            let Option::Some(py) = ring_norm(&p, y) else {
                by crush([ring_norm])
            };
            ring_norm_sound(p, x, env, px);
            ring_norm_sound(p, y, env, py);
            poly_add_sound(p.domain, env, px, py);
            by crush([ring_norm, eval_node_unified, ring_eval_nat, ring_eval_int])
        }
        Option::Some(RingNode::Sub(x, y)) if x < i && y < i => {
            let Option::Some(px) = ring_norm(&p, x) else {
                by crush([ring_norm])
            };
            let Option::Some(py) = ring_norm(&p, y) else {
                by crush([ring_norm])
            };
            ring_norm_sound(p, x, env, px);
            ring_norm_sound(p, y, env, py);
            poly_sub_sound(p.domain, env, px, py);
            by crush([ring_norm, eval_node_unified, ring_eval_int])
        }
        Option::Some(RingNode::Mul(x, y)) if x < i && y < i => {
            let Option::Some(px) = ring_norm(&p, x) else {
                by crush([ring_norm])
            };
            let Option::Some(py) = ring_norm(&p, y) else {
                by crush([ring_norm])
            };
            ring_norm_sound(p, x, env, px);
            ring_norm_sound(p, y, env, py);
            poly_mul_sound(p.domain, env, px, py);
            by crush([ring_norm, eval_node_unified, ring_eval_nat, ring_eval_int])
        }
        Option::Some(RingNode::Pow(base, exp_idx)) if base < i => {
            ring_norm_pow_sound(p, base, exp_idx, env, out);
            match p.domain {
                RingDomain::Nat => {
                    nat_pow_as_int(ring_eval_nat(&p, base, &env), ring_eval_exp(&p, exp_idx, &env));
                    by crush([ring_norm, eval_node_unified, ring_eval_nat])
                }
                RingDomain::Int => by crush([ring_norm, eval_node_unified, ring_eval_int]),
            }
        }
        _ => by crush([ring_norm]),
    }
}

law ring_apply_cofactors_sound(
    p: RingProblem,
    c: RingCert,
    rem: u32,
    acc: Poly,
    env: RingEnv,
    out: Poly,
)
    requires ring_hyps_hold(&p, &env)
        && ring_apply_cofactors(&p, &c, rem, acc) == Option::Some(out)
    ensures eval_poly(p.domain, env, out) == eval_poly(p.domain, env, acc)
    decreases rem
{
    if rem == 0u32 {
        by crush([ring_apply_cofactors])
    } else {
        let k = rem - 1u32;
        let Option::Some(cf) = ring_cofactor_at(&c, k) else {
            by crush([ring_apply_cofactors])
        };
        let Option::Some(eq) = ring_hyp_at(&p, cf.hyp) else {
            by crush([ring_apply_cofactors])
        };
        let Option::Some(pf) = ring_norm(&p, cf.factor) else {
            by crush([ring_apply_cofactors])
        };
        let Option::Some(pl) = ring_norm(&p, eq.lhs) else {
            by crush([ring_apply_cofactors])
        };
        let Option::Some(pr) = ring_norm(&p, eq.rhs) else {
            by crush([ring_apply_cofactors])
        };
        ring_norm_sound(p, cf.factor, env, pf);
        ring_norm_sound(p, eq.lhs, env, pl);
        ring_norm_sound(p, eq.rhs, env, pr);
        poly_sub_sound(p.domain, env, pl, pr);
        poly_mul_sound(p.domain, env, pf, poly_sub(pl, pr));
        let next = poly_sub(acc, poly_mul(pf, poly_sub(pl, pr)));
        poly_sub_sound(p.domain, env, acc, poly_mul(pf, poly_sub(pl, pr)));
        ring_apply_cofactors_sound(p, c, k, next, env, out);
        by crush([ring_apply_cofactors, ring_hyps_hold, ring_eq_holds, eval_node_unified])
    }
}

law split_exp_upto_agrees(p: RingProblem, exp_tier: Nat, k: u32, j: u32)
    requires j <= k && ((k as Nat) + 1) <= (16 as Nat).pow(exp_tier)
    ensures split_exp_upto(&p, exp_tier, k).get(j as Nat) == Option::Some(split_exp(&p, j))
    decreases k
{
    if k == 0u32 {
        by crush([split_exp_upto, split_exp, radix_get_put_self])
    } else if j == k {
        by crush([split_exp_upto, split_exp, radix_get_put_self, split_exp_upto_agrees])
    } else {
        split_exp_upto_agrees(p, exp_tier, k - 1u32, j);
        by crush([split_exp_upto, radix_get_put_ne])
    }
}

law ring_norm_upto_sound(
    p: RingProblem,
    exp_tbl: GhostRadix<SplitExp>,
    node_tier: Nat,
    k: u32,
    j: u32,
    env: RingEnv,
    out: Poly,
)
    requires j <= k
        && ((k as Nat) + 1) <= (16 as Nat).pow(node_tier)
        && (forall e: u32 { exp_tbl.get(e as Nat) == Option::Some(split_exp(&p, e)) })
        && ring_norm_upto(&p, &exp_tbl, node_tier, k).get(j as Nat) == Option::Some(out)
    ensures eval_poly(p.domain, env, out) == eval_node_unified(p, j, env)
    decreases k
{
    if k == 0u32 {
        by crush([
            ring_norm_upto, ring_norm_pow_memo, ring_norm_sound, split_exp_sound,
            eval_poly, eval_node_unified, radix_get_put_self,
        ])
    } else if j == k {
        by crush([
            ring_norm_upto, ring_norm_pow_memo, ring_norm_sound, split_exp_sound,
            poly_add_sound, poly_sub_sound, poly_neg_sound, poly_mul_sound, poly_pow_lit_sound,
            eval_poly, eval_node_unified, radix_get_put_self, ring_norm_upto_sound,
        ])
    } else {
        ring_norm_upto_sound(p, exp_tbl, node_tier, k - 1u32, j, env, out);
        by crush([ring_norm_upto, radix_get_put_ne])
    }
}

// ---- `Ring` Implementation of `door::api::Reflect` --------------------------------------------------

/// Reflective commutative-semiring normalizer over `Nat` and `Int` (`by ring`).
pub struct Ring;

law ring_sound_under_hyps(d: RingProblem, c: RingCert, env: RingEnv)
    requires ok: Ring::check(&d, &c)
    requires hyps: ring_hyps_hold(&d, &env)
    ensures ring_eq_holds(&d, RingEq { lhs: d.lhs, rhs: d.rhs }, &env)
{
    let max_lr = if d.lhs >= d.rhs { d.lhs } else { d.rhs };
    let max_node = ring_max_node_idx(&d, &c, c.cofactor_count, max_lr);
    let max_exp = ring_max_exp_idx(&d, max_node, 0u32);
    let exp_tier = radix_tier_for((max_exp as Nat) + 1);
    let node_tier = radix_tier_for((max_node as Nat) + 1);
    radix_le_pow_tier_for((max_exp as Nat) + 1);
    radix_le_pow_tier_for((max_node as Nat) + 1);
    let exp_tbl = split_exp_upto(&d, exp_tier, max_exp);
    let poly_tbl = ring_norm_upto(&d, &exp_tbl, node_tier, max_node);
    let Option::Some(pl) = poly_tbl.get(d.lhs as Nat) else {
        by crush([ok, Ring::check])
    };
    let Option::Some(pr) = poly_tbl.get(d.rhs as Nat) else {
        by crush([ok, Ring::check])
    };
    let diff = poly_sub(pl, pr);
    let Option::Some(rem_poly) =
        ring_apply_cofactors_memo(&d, &c, &poly_tbl, c.cofactor_count, diff)
    else {
        by crush([ok, Ring::check])
    };
    ring_norm_upto_sound(d, exp_tbl, node_tier, max_node, d.lhs, env, pl);
    ring_norm_upto_sound(d, exp_tbl, node_tier, max_node, d.rhs, env, pr);
    poly_sub_sound(d.domain, env, pl, pr);
    by crush([
        ok, hyps, Ring::check, ring_eq_holds, eval_node_unified,
        ring_apply_cofactors_memo, split_exp_upto_agrees, ring_norm_upto_sound,
        poly_is_zero, eval_poly, poly_sub_sound, poly_mul_sound,
    ])
}

impl Reflect for Ring {
    type Data = RingProblem;
    type Cert = RingCert;
    ghost type Env = RingEnv;

    /// Under any valuation `env`, the polynomial equality hypotheses imply `lhs == rhs` in `d.domain`.
    open(pub) ghost fn denote(d: &RingProblem, env: &RingEnv) -> Prop {
        ring_hyps_hold(d, env) ==> ring_eq_holds(d, RingEq { lhs: d.lhs, rhs: d.rhs }, env)
    }

    /// Total commutative-(semi)ring normalizer using bottom-up DAG memoization
    /// (`split_exp_upto`, `ring_norm_upto`) so every node is normalized at most once in O(|nodes| log_16 N),
    /// checking that `norm(lhs) - norm(rhs) - sum_k norm(cofactor_k) * (norm(h_k.lhs) - norm(h_k.rhs))`
    /// reduces to `Poly::Zero`.
    open(pub) ghost fn check(d: &RingProblem, c: &RingCert) -> bool {
        let max_lr = if d.lhs >= d.rhs { d.lhs } else { d.rhs };
        let max_node = ring_max_node_idx(d, c, c.cofactor_count, max_lr);
        let max_exp = ring_max_exp_idx(d, max_node, 0u32);
        let exp_tier = radix_tier_for((max_exp as Nat) + 1);
        let node_tier = radix_tier_for((max_node as Nat) + 1);
        let exp_tbl = split_exp_upto(d, exp_tier, max_exp);
        let poly_tbl = ring_norm_upto(d, &exp_tbl, node_tier, max_node);
        match (poly_tbl.get(d.lhs as Nat), poly_tbl.get(d.rhs as Nat)) {
            (Option::Some(pl), Option::Some(pr)) => {
                match ring_apply_cofactors_memo(d, c, &poly_tbl, c.cofactor_count, poly_sub(pl, pr))
                {
                    Option::Some(rem_poly) => poly_is_zero(rem_poly),
                    Option::None => false,
                }
            }
            _ => false,
        }
    }

    law sound(d, c, env) {
        by crush([ok, Ring::denote, ring_sound_under_hyps])
    }
}

/// Normalizing a `Poly::Zero` polynomial satisfies `poly_is_zero`.
#[simp]
pub law poly_is_zero_zero()
    ensures poly_is_zero(Poly::Zero)
    by simp([poly_is_zero]);
