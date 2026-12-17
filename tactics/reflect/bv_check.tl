//! Reflective fixed-width bit-vector (`Bv`) checker and soundness proof (`tactics/reflect/bv_check.tl`).
//!
//! Implements `door::api::Reflect` for `Bv`:
//! - Reified bit-vector DAG (`BvProblem`) and certificate (`BvCert`) derive `Quote`, storing
//!   indexed tables in `ir::dialect::Radix` (16-way literal `pcb::radix::Radix` trees under the kernel data rules,
//!   zero linear `List` lookup, zero `Nat` literals above 4 Kbit).
//! - All checker arithmetic operates on masked `Nat` values (`pcb::pack::{bits_inter, bits_union,
//!   bits_diff, bits_test, bits_mask}`) with pre-folded width moduli (`2^8..2^64`), never
//!   invoking `bv_decide` or `Lean.ofReduceBool` (strict `{propext, Quot.sound}` axiom budget).
//! - Supports three sound certificate modes:
//!   1. `BvCert::Exhaustive`: pure kernel-reduced bit-blasting for small domains (`atoms * bits <= 12`).
//!   2. `BvCert::Bitwise`: bit-slice truth-table verification for arbitrary-width (`W8..W64`) purely
//!      bitwise identities (`Atom`, `Const`, `Not`, `And`, `Or`, `Xor`) across all `w.bits()` slices.
//!   3. `BvCert::Proof`: single-pass bottom-up algebraic & bitwise normalization DAG cached in a
//!      16-way `GhostRadix<BvFact>` (covering `MulPow2IsShl`, `BitAndLeLeft`/`Right`, `LshrLe`,
//!      wrapping ring/bitwise laws, constant folding, and congruence).

use derive::copy::derive;
use door::api::{Quote, Reflect};
use ir::dialect::{Radix, W};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use pcb::pack::{bits_diff, bits_inter, bits_mask, bits_test, bits_union};
use pcb::radix::{
    Radix as GhostRadix, radix_bounded_tier_empty, radix_bounded_tier_put, radix_get_empty,
    radix_get_put_ne, radix_get_put_self, radix_le_pow_tier_for, radix_tier_for,
};
use std::alloc::alloc::Alloc;
use std::clone::Clone;
use std::spec::arith::{nat_div_le_self, nat_mod_lt, nat_pow_add, pow2_pos};
use tactics_api::attrs::simp;

// ---- Masked-`Nat` Width Constants & Word Arithmetic (`open(pub)`) --------------------------------

/// Maximum total input bit count permitted by `BvCert::Exhaustive` (`2^12 == 4096` states).
pub const MAX_BV_EXHAUSTIVE_BITS: u8 = 12u8;

/// Maximum distinct atoms permitted by `BvCert::Bitwise` (`2^6 == 64` truth-table rows per bit slice).
pub const MAX_BV_BITWISE_ATOMS: u8 = 6u8;

/// Bit width `8`, `16`, `32`, or `64` as exact `Nat`.
pub open(pub) ghost fn bv_bits(w: W) -> Nat {
    match w {
        W::W8 => 8,
        W::W16 => 16,
        W::W32 => 32,
        W::W64 => 64,
    }
}

/// Pre-folded modulus `2^bv_bits(w)` as a compact `Nat` literal (`<= 65` bits).
pub open(pub) ghost fn bv_modulus(w: W) -> Nat {
    match w {
        W::W8 => 256,
        W::W16 => 65536,
        W::W32 => 4294967296,
        W::W64 => 18446744073709551616,
    }
}

/// Pre-folded unsigned bitmask `2^bv_bits(w) - 1` (`<= 64` bits).
pub open(pub) ghost fn bv_max_val(w: W) -> Nat {
    match w {
        W::W8 => 255,
        W::W16 => 65535,
        W::W32 => 4294967295,
        W::W64 => 18446744073709551615,
    }
}

/// Pre-folded two's-complement sign weight `2^(bv_bits(w) - 1)`.
pub open(pub) ghost fn bv_half(w: W) -> Nat {
    match w {
        W::W8 => 128,
        W::W16 => 32768,
        W::W32 => 2147483648,
        W::W64 => 9223372036854775808,
    }
}

/// Masks `x` to the low `bv_bits(w)` bits via GMP-accelerated `bits_inter`.
pub open(pub) ghost fn bv_mask(w: W, x: Nat) -> Nat {
    bits_inter(x, bv_max_val(w))
}

/// Two's-complement signed interpretation of a `w`-bit masked `Nat` value.
pub open(pub) ghost fn bv_to_signed(w: W, x: Nat) -> Int {
    let m = bv_mask(w, x);
    if m < bv_half(w) {
        m as Int
    } else {
        (m as Int) - (bv_modulus(w) as Int)
    }
}

/// Bitwise complement `~x & mask(w)` using pure GMP `bits_diff`.
pub open(pub) ghost fn bv_not(w: W, x: Nat) -> Nat {
    bits_diff(bv_max_val(w), bv_mask(w, x))
}

/// Two's-complement wrapping negation `(-x) mod 2^w`.
pub open(pub) ghost fn bv_neg(w: W, x: Nat) -> Nat {
    let m = bv_mask(w, x);
    if m == 0 { 0 } else { bv_modulus(w).saturating_sub(m) }
}

/// Wrapping addition `(x + y) mod 2^w`.
pub open(pub) ghost fn bv_add(w: W, x: Nat, y: Nat) -> Nat {
    bv_mask(w, bv_mask(w, x) + bv_mask(w, y))
}

/// Wrapping subtraction `(x - y) mod 2^w`.
pub open(pub) ghost fn bv_sub(w: W, x: Nat, y: Nat) -> Nat {
    bv_mask(w, bv_mask(w, x) + bv_modulus(w).saturating_sub(bv_mask(w, y)))
}

/// Wrapping multiplication `(x * y) mod 2^w`.
pub open(pub) ghost fn bv_mul(w: W, x: Nat, y: Nat) -> Nat {
    bv_mask(w, bv_mask(w, x) * bv_mask(w, y))
}

/// Bitwise AND `(x & y)` on `w`-bit masked `Nat` values.
pub open(pub) ghost fn bv_and(w: W, x: Nat, y: Nat) -> Nat {
    bits_inter(bv_mask(w, x), bv_mask(w, y))
}

/// Bitwise OR `(x | y)` on `w`-bit masked `Nat` values.
pub open(pub) ghost fn bv_or(w: W, x: Nat, y: Nat) -> Nat {
    bits_union(bv_mask(w, x), bv_mask(w, y))
}

/// Bitwise XOR `(x ^ y)` on `w`-bit masked `Nat` values via `bits_union`/`bits_diff`.
pub open(pub) ghost fn bv_xor(w: W, x: Nat, y: Nat) -> Nat {
    let mx = bv_mask(w, x);
    let my = bv_mask(w, y);
    bits_union(bits_diff(mx, my), bits_diff(my, mx))
}

/// Wrapping left shift `x << (k mod w)` on `w`-bit masked `Nat` values.
pub open(pub) ghost fn bv_shl(w: W, x: Nat, k: Nat) -> Nat {
    let shift = k % bv_bits(w);
    bv_mask(w, bv_mask(w, x) * (2 as Nat).pow(shift))
}

/// Wrapping logical right shift `x >> (k mod w)` on `w`-bit masked `Nat` values.
pub open(pub) ghost fn bv_lshr(w: W, x: Nat, k: Nat) -> Nat {
    let shift = k % bv_bits(w);
    bv_mask(w, x) / (2 as Nat).pow(shift)
}

/// Wrapping arithmetic right shift on `w`-bit masked `Nat` values.
pub open(pub) ghost fn bv_ashr(w: W, x: Nat, k: Nat) -> Nat {
    let shift = k % bv_bits(w);
    let mx = bv_mask(w, x);
    let q = mx / (2 as Nat).pow(shift);
    if shift == 0 || !bits_test(mx, bv_bits(w).saturating_sub(1)) {
        q
    } else {
        let keep = bv_bits(w).saturating_sub(shift);
        let fill = bits_diff(bv_max_val(w), bits_mask(keep));
        bits_union(q, fill)
    }
}

// ---- Reified Bit-Vector Problem & Certificate (`#[derive(Quote)]`) ---------------------------

/// One node of a fixed-width bit-vector expression and formula DAG (`BvProblem.nodes`).
///
/// Children always carry strictly smaller indices than their parent (`x < i`, `y < i`).
#[derive(Copy, Clone, Eq, Quote)]
pub enum BvNode {
    /// Opaque `w`-bit word atom `a` (`env.get(a) & mask(w)`).
    Atom(u32, W),
    /// Constant `w`-bit word literal (`val & mask(w)`).
    Const(u64, W),
    /// Bitwise complement `~x` at width `w`.
    Not(W, u32),
    /// Wrapping two's-complement negation `-x` at width `w`.
    Neg(W, u32),
    /// Wrapping addition `(x + y) mod 2^w`.
    Add(W, u32, u32),
    /// Wrapping subtraction `(x - y) mod 2^w`.
    Sub(W, u32, u32),
    /// Wrapping multiplication `(x * y) mod 2^w`.
    Mul(W, u32, u32),
    /// Bitwise AND `x & y` at width `w`.
    And(W, u32, u32),
    /// Bitwise OR `x | y` at width `w`.
    Or(W, u32, u32),
    /// Bitwise XOR `x ^ y` at width `w`.
    Xor(W, u32, u32),
    /// Logical left shift `x << (k mod w)` at width `w`.
    Shl(W, u32, u32),
    /// Logical right shift `x >> (k mod w)` at width `w`.
    Lshr(W, u32, u32),
    /// Arithmetic right shift `x >>a (k mod w)` at width `w`.
    Ashr(W, u32, u32),
    /// Zero-extension of `x` from its source width to `w_to`.
    Zext(W, u32),
    /// Low-bit truncation of `x` to width `w_to`.
    Trunc(W, u32),
    /// Unsigned comparison `x <= y` at width `w`.
    Ule(W, u32, u32),
    /// Unsigned comparison `x < y` at width `w`.
    Ult(W, u32, u32),
    /// Signed comparison `x <=s y` at width `w`.
    Sle(W, u32, u32),
    /// Signed comparison `x <s y` at width `w`.
    Slt(W, u32, u32),
    /// Bit-vector equality `x == y` at width `w`.
    Eq(W, u32, u32),
    /// Constant `true` boolean formula.
    Tt,
    /// Boolean negation `!p`.
    BoolNot(u32),
    /// Boolean conjunction `p && q`.
    BoolAnd(u32, u32),
    /// Boolean disjunction `p || q`.
    BoolOr(u32, u32),
}

/// Reified fixed-width bit-vector obligation (`hyps ==> goal`).
///
/// `nodes` and `hyps` use `ir::dialect::Radix`, quoting directly to 16-way literal
/// `pcb::radix::Radix` trees under the kernel data rules.
#[derive(Clone, Eq, Quote)]
pub struct BvProblem {
    /// Topological bit-vector expression and formula DAG (`children < parent`).
    pub nodes: Radix<BvNode>,
    /// Indexed table of assumed boolean hypothesis node IDs (`0 .. hyp_count`).
    pub hyps: Radix<u32>,
    /// Number of active hypothesis entries in `hyps`.
    pub hyp_count: u32,
    /// Root boolean formula node index of the goal proposition.
    pub goal: u32,
}

impl Drop for BvProblem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BvProblem { nodes, hyps, hyp_count: _, goal: _ } = self;
        let _ = (nodes, hyps);
    }
}

/// One derived fact stored in the bottom-up `BvProof` verification table.
#[derive(Copy, Clone, Eq, Quote)]
pub enum BvFact {
    /// Proven word-value equality `bv_val(d, lhs, env) == bv_val(d, rhs, env)`.
    WordEq(u32, u32),
    /// Proven boolean formula `bv_prop(d, node, env) == true`.
    PropTrue(u32),
}

/// One topological step in an algebraic/bitwise bit-vector proof DAG (`BvProof.steps`).
#[derive(Copy, Clone, Eq, Quote)]
pub enum BvStep {
    /// Reflexivity: derives `WordEq(x, x)`.
    Refl(u32),
    /// Symmetry from earlier `WordEq(a, b)` step `s < k`: derives `WordEq(b, a)`.
    Sym(u32),
    /// Transitivity from earlier `WordEq(a, b)` and `WordEq(b, c)` steps `s1, s2 < k`.
    Trans(u32, u32),
    /// Hypothesis lookup at `h < hyp_count`: derives `PropTrue(hyps[h])`.
    Hyp(u32),
    /// Unary congruence for `Not`/`Neg`/`Zext`/`Trunc` nodes `n1, n2` from `sx < k`.
    Cong1(u32, u32, u32),
    /// Binary congruence for matching binary word nodes `n1, n2` from `sx, sy < k`.
    Cong2(u32, u32, u32, u32),
    /// Constant folding: verifies closed node `n` equals `Const(val, w)` node `c_node`.
    ConstFold(u32, u32),
    /// Derives `PropTrue(u)` where `u = Ule(w, And(w, x, y), x)`.
    BitAndLeLeft(u32),
    /// Derives `PropTrue(u)` where `u = Ule(w, And(w, x, y), y)`.
    BitAndLeRight(u32),
    /// Derives `PropTrue(u)` where `u = Ule(w, Lshr(w, x, k), x)`.
    LshrLe(u32),
    /// Wrapping addition commutativity: `Add(w, x, y) == Add(w, y, x)`.
    AddComm(u32, u32),
    /// Wrapping addition zero identity: `Add(w, x, Const(0, w)) == x` (for masked `x`).
    AddZero(u32, u32),
    /// Wrapping multiplication commutativity: `Mul(w, x, y) == Mul(w, y, x)`.
    MulComm(u32, u32),
    /// Bitwise AND commutativity: `And(w, x, y) == And(w, y, x)`.
    AndComm(u32, u32),
    /// Bitwise OR commutativity: `Or(w, x, y) == Or(w, y, x)`.
    OrComm(u32, u32),
    /// Bitwise XOR commutativity: `Xor(w, x, y) == Xor(w, y, x)`.
    XorComm(u32, u32),
    /// Bitwise self-XOR cancellation: `Xor(w, x, x) == Const(0, w)`.
    XorSelf(u32, u32),
    /// Double bitwise complement: `Not(w, Not(w, x)) == x` (for `w`-masked node `x`).
    NotNot(u32, u32),
    /// Power-of-two multiply as shift: `Mul(w, x, Const(2^k, w)) == Shl(w, x, Const(k, w))` (`k < w.bits()`).
    MulPow2IsShl(u32, u32),
    /// Unsigned reflexivity: `PropTrue(Ule(w, x, x))`.
    UleRefl(u32),
    /// Unsigned transitivity from `PropTrue(Ule(w, a, b))` and `PropTrue(Ule(w, b, c))`.
    UleTrans(u32, u32, u32),
    /// Evaluates constant comparison `Ule`/`Ult`/`Eq` on two `Const` operands.
    CmpConst(u32),
    /// Lifts `WordEq(a, b)` into `PropTrue(Eq(w, a, b))` when both operands are `w`-masked.
    PropFromEq(u32, u32),
    /// Extracts `WordEq(a, b)` from `PropTrue(Eq(w, a, b))` when both operands are `w`-masked.
    EqFromProp(u32),
}

/// Topological proof-DAG certificate for algebraic/bitwise bit-vector identities.
#[derive(Clone, Eq, Quote)]
pub struct BvProof {
    /// Proof-step DAG (`refs < step_idx`), quoted as a 16-way `Radix` literal.
    pub steps: Radix<BvStep>,
    /// Final proof step deriving `BvFact::PropTrue(d.goal)`.
    pub root: u32,
}

impl Drop for BvProof {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BvProof { steps, root: _ } = self;
        let _ = steps;
    }
}

/// Reflective bit-vector certificate.
#[derive(Clone, Eq, Quote)]
pub enum BvCert {
    /// Pure kernel-reduced exhaustive truth-table check over `num_atoms` atoms of `atom_bits` bits
    /// (`num_atoms * atom_bits <= MAX_BV_EXHAUSTIVE_BITS`, `<= 4096` states).
    Exhaustive {
        /// Number of distinct atoms `0 .. num_atoms` occurring in the problem.
        num_atoms: u8,
        /// Uniform bit width (`<= 8`) of each atom in the exhaustive sweep.
        atom_bits: u8,
    },
    /// Bit-slice truth-table check across all `w.bits()` slices for purely bitwise `Eq(w, lhs, rhs)`
    /// targets (`num_atoms <= MAX_BV_BITWISE_ATOMS`).
    Bitwise {
        /// Number of distinct atoms `0 .. num_atoms` (`<= 6`) in the bitwise identity.
        num_atoms: u8,
    },
    /// Bottom-up algebraic and bitwise proof DAG verified in a single pass.
    Proof(BvProof),
}

impl Drop for BvCert {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            BvCert::Exhaustive { num_atoms: _, atom_bits: _ } => {}
            BvCert::Bitwise { num_atoms: _ } => {}
            BvCert::Proof(p) => {
                let _ = p;
            }
        }
    }
}

// ---- Bit-Vector Semantics (`denote` Helpers, `open(pub)`) ------------------------------------

/// Reads node `i` from `p.nodes` via O(log_16 N) radix lookup.
pub open(pub) ghost fn bv_node_at(p: &BvProblem, i: u32) -> Option<BvNode> {
    match p.nodes.get(i as usize) {
        Option::Some(n) => Option::Some(*n),
        Option::None => Option::None,
    }
}

/// Reads hypothesis node index `h` from `p.hyps` via O(log_16 N) radix lookup.
pub open(pub) ghost fn bv_hyp_at(p: &BvProblem, h: u32) -> Option<u32> {
    if h < p.hyp_count {
        match p.hyps.get(h as usize) {
            Option::Some(id) => Option::Some(*id),
            Option::None => Option::None,
        }
    } else {
        Option::None
    }
}

/// Reads atom `a` from `env`, defaulting absent entries to `0`.
pub open(pub) ghost fn bv_env_get(env: GhostRadix<Nat>, a: Nat) -> Nat {
    match env.get(a) {
        Option::Some(v) => v,
        Option::None => 0,
    }
}

/// Evaluates word node `i` of `p` to a masked `Nat` value under atom environment `env`.
pub open(pub) ghost fn bv_val(p: &BvProblem, i: u32, env: &GhostRadix<Nat>) -> Nat
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Atom(a, w)) => bv_mask(w, bv_env_get(*env, a as Nat)),
        Option::Some(BvNode::Const(k, w)) => bv_mask(w, k as Nat),
        Option::Some(BvNode::Not(w, x)) if x < i => bv_not(w, bv_val(p, x, env)),
        Option::Some(BvNode::Neg(w, x)) if x < i => bv_neg(w, bv_val(p, x, env)),
        Option::Some(BvNode::Add(w, x, y)) if x < i && y < i => {
            bv_add(w, bv_val(p, x, env), bv_val(p, y, env))
        }
        Option::Some(BvNode::Sub(w, x, y)) if x < i && y < i => {
            bv_sub(w, bv_val(p, x, env), bv_val(p, y, env))
        }
        Option::Some(BvNode::Mul(w, x, y)) if x < i && y < i => {
            bv_mul(w, bv_val(p, x, env), bv_val(p, y, env))
        }
        Option::Some(BvNode::And(w, x, y)) if x < i && y < i => {
            bv_and(w, bv_val(p, x, env), bv_val(p, y, env))
        }
        Option::Some(BvNode::Or(w, x, y)) if x < i && y < i => {
            bv_or(w, bv_val(p, x, env), bv_val(p, y, env))
        }
        Option::Some(BvNode::Xor(w, x, y)) if x < i && y < i => {
            bv_xor(w, bv_val(p, x, env), bv_val(p, y, env))
        }
        Option::Some(BvNode::Shl(w, x, k)) if x < i && k < i => {
            bv_shl(w, bv_val(p, x, env), bv_val(p, k, env))
        }
        Option::Some(BvNode::Lshr(w, x, k)) if x < i && k < i => {
            bv_lshr(w, bv_val(p, x, env), bv_val(p, k, env))
        }
        Option::Some(BvNode::Ashr(w, x, k)) if x < i && k < i => {
            bv_ashr(w, bv_val(p, x, env), bv_val(p, k, env))
        }
        Option::Some(BvNode::Zext(w_to, x)) if x < i => bv_mask(w_to, bv_val(p, x, env)),
        Option::Some(BvNode::Trunc(w_to, x)) if x < i => bv_mask(w_to, bv_val(p, x, env)),
        _ => 0,
    }
}

/// Evaluates boolean formula node `i` of `p` under atom environment `env`.
pub open(pub) ghost fn bv_prop(p: &BvProblem, i: u32, env: &GhostRadix<Nat>) -> bool
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Tt) => true,
        Option::Some(BvNode::Ule(w, x, y)) if x < i && y < i => {
            bv_mask(w, bv_val(p, x, env)) <= bv_mask(w, bv_val(p, y, env))
        }
        Option::Some(BvNode::Ult(w, x, y)) if x < i && y < i => {
            bv_mask(w, bv_val(p, x, env)) < bv_mask(w, bv_val(p, y, env))
        }
        Option::Some(BvNode::Sle(w, x, y)) if x < i && y < i => {
            bv_to_signed(w, bv_val(p, x, env)) <= bv_to_signed(w, bv_val(p, y, env))
        }
        Option::Some(BvNode::Slt(w, x, y)) if x < i && y < i => {
            bv_to_signed(w, bv_val(p, x, env)) < bv_to_signed(w, bv_val(p, y, env))
        }
        Option::Some(BvNode::Eq(w, x, y)) if x < i && y < i => {
            bv_mask(w, bv_val(p, x, env)) == bv_mask(w, bv_val(p, y, env))
        }
        Option::Some(BvNode::BoolNot(x)) if x < i => !bv_prop(p, x, env),
        Option::Some(BvNode::BoolAnd(x, y)) if x < i && y < i => {
            bv_prop(p, x, env) && bv_prop(p, y, env)
        }
        Option::Some(BvNode::BoolOr(x, y)) if x < i && y < i => {
            bv_prop(p, x, env) || bv_prop(p, y, env)
        }
        _ => false,
    }
}

/// Propositional conjunction of all active hypotheses `0 .. p.hyp_count` in `p`.
pub open(pub) ghost fn bv_hyps_hold(p: &BvProblem, env: &GhostRadix<Nat>) -> Prop {
    forall h: u32 {
        match bv_hyp_at(p, h) {
            Option::Some(id) => bv_prop(p, id, env),
            Option::None => true,
        }
    }
}

/// Checks whether word node `i` is guaranteed to produce a `w`-masked value (`< bv_modulus(w)`).
pub open(pub) ghost fn bv_node_has_width(p: &BvProblem, i: u32, w: W) -> bool {
    match bv_node_at(p, i) {
        Option::Some(BvNode::Atom(_, wn)) => wn == w,
        Option::Some(BvNode::Const(_, wn)) => wn == w,
        Option::Some(BvNode::Not(wn, _)) => wn == w,
        Option::Some(BvNode::Neg(wn, _)) => wn == w,
        Option::Some(BvNode::Add(wn, _, _)) => wn == w,
        Option::Some(BvNode::Sub(wn, _, _)) => wn == w,
        Option::Some(BvNode::Mul(wn, _, _)) => wn == w,
        Option::Some(BvNode::And(wn, _, _)) => wn == w,
        Option::Some(BvNode::Or(wn, _, _)) => wn == w,
        Option::Some(BvNode::Xor(wn, _, _)) => wn == w,
        Option::Some(BvNode::Shl(wn, _, _)) => wn == w,
        Option::Some(BvNode::Lshr(wn, _, _)) => wn == w,
        Option::Some(BvNode::Ashr(wn, _, _)) => wn == w,
        Option::Some(BvNode::Zext(wn, _)) => wn == w,
        Option::Some(BvNode::Trunc(wn, _)) => wn == w,
        _ => false,
    }
}

/// Checks whether word node `i` contains zero `Atom` leaves (closed constant expression).
pub open(pub) ghost fn bv_is_closed(p: &BvProblem, i: u32) -> bool
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Const(_, _)) => true,
        Option::Some(BvNode::Not(_, x)) if x < i => bv_is_closed(p, x),
        Option::Some(BvNode::Neg(_, x)) if x < i => bv_is_closed(p, x),
        Option::Some(BvNode::Add(_, x, y)) if x < i && y < i => {
            bv_is_closed(p, x) && bv_is_closed(p, y)
        }
        Option::Some(BvNode::Sub(_, x, y)) if x < i && y < i => {
            bv_is_closed(p, x) && bv_is_closed(p, y)
        }
        Option::Some(BvNode::Mul(_, x, y)) if x < i && y < i => {
            bv_is_closed(p, x) && bv_is_closed(p, y)
        }
        Option::Some(BvNode::And(_, x, y)) if x < i && y < i => {
            bv_is_closed(p, x) && bv_is_closed(p, y)
        }
        Option::Some(BvNode::Or(_, x, y)) if x < i && y < i => {
            bv_is_closed(p, x) && bv_is_closed(p, y)
        }
        Option::Some(BvNode::Xor(_, x, y)) if x < i && y < i => {
            bv_is_closed(p, x) && bv_is_closed(p, y)
        }
        Option::Some(BvNode::Shl(_, x, k)) if x < i && k < i => {
            bv_is_closed(p, x) && bv_is_closed(p, k)
        }
        Option::Some(BvNode::Lshr(_, x, k)) if x < i && k < i => {
            bv_is_closed(p, x) && bv_is_closed(p, k)
        }
        Option::Some(BvNode::Ashr(_, x, k)) if x < i && k < i => {
            bv_is_closed(p, x) && bv_is_closed(p, k)
        }
        Option::Some(BvNode::Zext(_, x)) if x < i => bv_is_closed(p, x),
        Option::Some(BvNode::Trunc(_, x)) if x < i => bv_is_closed(p, x),
        _ => false,
    }
}

// ---- Mode 1: Pure Kernel-Reduced Exhaustive Checker (`open(pub)`) ----------------------------

/// Verifies every `Atom(a, w)` reachable from node `i` has `a < num_atoms` and `bv_bits(w) <= atom_bits`.
pub open(pub) ghost fn bv_atoms_bounded(
    p: &BvProblem,
    i: u32,
    num_atoms: Nat,
    atom_bits: Nat,
) -> bool
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Atom(a, w)) => (a as Nat) < num_atoms && bv_bits(w) <= atom_bits,
        Option::Some(BvNode::Const(_, _)) => true,
        Option::Some(BvNode::Tt) => true,
        Option::Some(BvNode::Not(_, x)) if x < i => bv_atoms_bounded(p, x, num_atoms, atom_bits),
        Option::Some(BvNode::Neg(_, x)) if x < i => bv_atoms_bounded(p, x, num_atoms, atom_bits),
        Option::Some(BvNode::Zext(_, x)) if x < i => bv_atoms_bounded(p, x, num_atoms, atom_bits),
        Option::Some(BvNode::Trunc(_, x)) if x < i => bv_atoms_bounded(p, x, num_atoms, atom_bits),
        Option::Some(BvNode::BoolNot(x)) if x < i => bv_atoms_bounded(p, x, num_atoms, atom_bits),
        Option::Some(BvNode::Add(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Sub(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Mul(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::And(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Or(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Xor(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Shl(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Lshr(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Ashr(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Ule(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Ult(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Sle(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Slt(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::Eq(_, x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::BoolAnd(x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        Option::Some(BvNode::BoolOr(x, y)) if x < i && y < i => {
            bv_atoms_bounded(p, x, num_atoms, atom_bits)
                && bv_atoms_bounded(p, y, num_atoms, atom_bits)
        }
        _ => false,
    }
}

/// Checks that all active hypotheses `0 .. h_rem` satisfy `bv_atoms_bounded`.
pub open(pub) ghost fn bv_hyps_atoms_bounded(
    p: &BvProblem,
    h_rem: u32,
    num_atoms: Nat,
    atom_bits: Nat,
) -> bool
    decreases h_rem
{
    if h_rem == 0u32 {
        true
    } else {
        let h = h_rem - 1u32;
        let ok_here = match bv_hyp_at(p, h) {
            Option::Some(id) => bv_atoms_bounded(p, id, num_atoms, atom_bits),
            Option::None => true,
        };
        ok_here && bv_hyps_atoms_bounded(p, h, num_atoms, atom_bits)
    }
}

/// Verifies that no non-leaf node in the sub-DAG rooted at `i` is reached twice (linear O(N)
/// packed-`Nat` bitset check preventing O(2^d) DAG-diamond blowup in Mode 1 and `ConstFold`).
pub open(pub) ghost fn bv_tree_only_check(p: &BvProblem, i: u32, seen: Nat) -> Option<Nat>
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Atom(_, _))
        | Option::Some(BvNode::Const(_, _))
        | Option::Some(BvNode::Tt) => Option::Some(seen),
        Option::Some(BvNode::Not(_, x))
        | Option::Some(BvNode::Neg(_, x))
        | Option::Some(BvNode::Zext(_, x))
        | Option::Some(BvNode::Trunc(_, x))
        | Option::Some(BvNode::BoolNot(x)) if x < i => {
            if bits_test(seen, i as Nat) {
                Option::None
            } else {
                bv_tree_only_check(p, x, seen + (2 as Nat).pow(i as Nat))
            }
        }
        Option::Some(BvNode::Add(_, x, y))
        | Option::Some(BvNode::Sub(_, x, y))
        | Option::Some(BvNode::Mul(_, x, y))
        | Option::Some(BvNode::And(_, x, y))
        | Option::Some(BvNode::Or(_, x, y))
        | Option::Some(BvNode::Xor(_, x, y))
        | Option::Some(BvNode::Shl(_, x, y))
        | Option::Some(BvNode::Lshr(_, x, y))
        | Option::Some(BvNode::Ashr(_, x, y))
        | Option::Some(BvNode::Ule(_, x, y))
        | Option::Some(BvNode::Ult(_, x, y))
        | Option::Some(BvNode::Sle(_, x, y))
        | Option::Some(BvNode::Slt(_, x, y))
        | Option::Some(BvNode::Eq(_, x, y))
        | Option::Some(BvNode::BoolAnd(x, y))
        | Option::Some(BvNode::BoolOr(x, y)) if x < i && y < i => {
            if bits_test(seen, i as Nat) {
                Option::None
            } else {
                match bv_tree_only_check(p, x, seen + (2 as Nat).pow(i as Nat)) {
                    Option::Some(seen1) => bv_tree_only_check(p, y, seen1),
                    Option::None => Option::None,
                }
            }
        }
        _ => Option::None,
    }
}

/// Checks that all active hypotheses `0 .. h_rem` satisfy `bv_tree_only_check`.
pub open(pub) ghost fn bv_hyps_tree_only(p: &BvProblem, h_rem: u32) -> bool
    decreases h_rem
{
    if h_rem == 0u32 {
        true
    } else {
        let h = h_rem - 1u32;
        let ok_here = match bv_hyp_at(p, h) {
            Option::Some(id) => bv_tree_only_check(p, id, 0).is_some(),
            Option::None => true,
        };
        ok_here && bv_hyps_tree_only(p, h)
    }
}

/// Unpacks atom `a`'s `atom_bits`-wide slice from packed valuation counter `state`.
pub open(pub) ghost fn unpack_atom_state(state: Nat, a: Nat, atom_bits: Nat) -> Nat {
    bits_inter(state / (2 as Nat).pow(a * atom_bits), bits_mask(atom_bits))
}

/// Evaluates word node `i` directly over packed valuation `state` (zero `Radix` builds).
pub open(pub) ghost fn bv_val_packed(
    p: &BvProblem,
    i: u32,
    state: Nat,
    atom_bits: Nat,
) -> Nat
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Atom(a, w)) => {
            bv_mask(w, unpack_atom_state(state, a as Nat, atom_bits))
        }
        Option::Some(BvNode::Const(k, w)) => bv_mask(w, k as Nat),
        Option::Some(BvNode::Not(w, x)) if x < i => {
            bv_not(w, bv_val_packed(p, x, state, atom_bits))
        }
        Option::Some(BvNode::Neg(w, x)) if x < i => {
            bv_neg(w, bv_val_packed(p, x, state, atom_bits))
        }
        Option::Some(BvNode::Add(w, x, y)) if x < i && y < i => {
            bv_add(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Sub(w, x, y)) if x < i && y < i => {
            bv_sub(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Mul(w, x, y)) if x < i && y < i => {
            bv_mul(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::And(w, x, y)) if x < i && y < i => {
            bv_and(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Or(w, x, y)) if x < i && y < i => {
            bv_or(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Xor(w, x, y)) if x < i && y < i => {
            bv_xor(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Shl(w, x, k)) if x < i && k < i => {
            bv_shl(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, k, state, atom_bits))
        }
        Option::Some(BvNode::Lshr(w, x, k)) if x < i && k < i => {
            bv_lshr(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, k, state, atom_bits))
        }
        Option::Some(BvNode::Ashr(w, x, k)) if x < i && k < i => {
            bv_ashr(w, bv_val_packed(p, x, state, atom_bits), bv_val_packed(p, k, state, atom_bits))
        }
        Option::Some(BvNode::Zext(w_to, x)) if x < i => {
            bv_mask(w_to, bv_val_packed(p, x, state, atom_bits))
        }
        Option::Some(BvNode::Trunc(w_to, x)) if x < i => {
            bv_mask(w_to, bv_val_packed(p, x, state, atom_bits))
        }
        _ => 0,
    }
}

/// Evaluates boolean formula node `i` directly over packed valuation `state`.
pub open(pub) ghost fn bv_prop_packed(
    p: &BvProblem,
    i: u32,
    state: Nat,
    atom_bits: Nat,
) -> bool
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Tt) => true,
        Option::Some(BvNode::Ule(w, x, y)) if x < i && y < i => {
            bv_mask(w, bv_val_packed(p, x, state, atom_bits))
                <= bv_mask(w, bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Ult(w, x, y)) if x < i && y < i => {
            bv_mask(w, bv_val_packed(p, x, state, atom_bits))
                < bv_mask(w, bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Sle(w, x, y)) if x < i && y < i => {
            bv_to_signed(w, bv_val_packed(p, x, state, atom_bits))
                <= bv_to_signed(w, bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Slt(w, x, y)) if x < i && y < i => {
            bv_to_signed(w, bv_val_packed(p, x, state, atom_bits))
                < bv_to_signed(w, bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::Eq(w, x, y)) if x < i && y < i => {
            bv_mask(w, bv_val_packed(p, x, state, atom_bits))
                == bv_mask(w, bv_val_packed(p, y, state, atom_bits))
        }
        Option::Some(BvNode::BoolNot(x)) if x < i => !bv_prop_packed(p, x, state, atom_bits),
        Option::Some(BvNode::BoolAnd(x, y)) if x < i && y < i => {
            bv_prop_packed(p, x, state, atom_bits) && bv_prop_packed(p, y, state, atom_bits)
        }
        Option::Some(BvNode::BoolOr(x, y)) if x < i && y < i => {
            bv_prop_packed(p, x, state, atom_bits) || bv_prop_packed(p, y, state, atom_bits)
        }
        _ => false,
    }
}

/// Evaluates whether all active hypotheses `0 .. h_rem` hold directly over packed `state`.
pub open(pub) ghost fn bv_hyps_eval_packed(
    p: &BvProblem,
    h_rem: u32,
    state: Nat,
    atom_bits: Nat,
) -> bool
    decreases h_rem
{
    if h_rem == 0u32 {
        true
    } else {
        let h = h_rem - 1u32;
        let ok_here = match bv_hyp_at(p, h) {
            Option::Some(id) => bv_prop_packed(p, id, state, atom_bits),
            Option::None => true,
        };
        ok_here && bv_hyps_eval_packed(p, h, state, atom_bits)
    }
}

/// Sweeps every packed valuation `0 .. rem_states`, verifying `hyps ==> goal` directly over
/// packed `state` with zero in-kernel `Radix` construction.
pub open(pub) ghost fn bv_check_exhaustive_loop(
    d: &BvProblem,
    atom_bits: Nat,
    rem_states: Nat,
) -> bool
    decreases rem_states
{
    if rem_states == 0 {
        true
    } else {
        let state = rem_states - 1;
        let ok_state = !bv_hyps_eval_packed(d, d.hyp_count, state, atom_bits)
            || bv_prop_packed(d, d.goal, state, atom_bits);
        ok_state && bv_check_exhaustive_loop(d, atom_bits, state)
    }
}

/// Top-level Mode 1 (`BvCert::Exhaustive`) checker (: zero in-kernel `Radix` builds,
/// single-pass tree-only DAG guard prevents exponential diamond re-traversal).
pub open(pub) ghost fn bv_check_exhaustive(d: &BvProblem, num_atoms: u8, atom_bits: u8) -> bool {
    let total_bits: Nat = (num_atoms as Nat) * (atom_bits as Nat);
    if total_bits > (MAX_BV_EXHAUSTIVE_BITS as Nat) {
        false
    } else if !bv_atoms_bounded(d, d.goal, num_atoms as Nat, atom_bits as Nat)
        || !bv_hyps_atoms_bounded(d, d.hyp_count, num_atoms as Nat, atom_bits as Nat)
        || bv_tree_only_check(d, d.goal, 0).is_none()
        || !bv_hyps_tree_only(d, d.hyp_count)
    {
        false
    } else {
        bv_check_exhaustive_loop(d, atom_bits as Nat, (2 as Nat).pow(total_bits))
    }
}

// ---- Mode 2: Arbitrary-Width Per-Bit Truth-Table Checker (`open(pub)`) -----------------------

/// Checks that word node `i` is purely bitwise at width `w` with all atom indices `< num_atoms`.
pub open(pub) ghost fn bv_is_pure_bitwise(p: &BvProblem, i: u32, w: W, num_atoms: Nat) -> bool
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Atom(a, wn)) => wn == w && (a as Nat) < num_atoms,
        Option::Some(BvNode::Const(_, wn)) => wn == w,
        Option::Some(BvNode::Not(wn, x)) if x < i => wn == w && bv_is_pure_bitwise(p, x, w, num_atoms),
        Option::Some(BvNode::And(wn, x, y)) if x < i && y < i => {
            wn == w
                && bv_is_pure_bitwise(p, x, w, num_atoms)
                && bv_is_pure_bitwise(p, y, w, num_atoms)
        }
        Option::Some(BvNode::Or(wn, x, y)) if x < i && y < i => {
            wn == w
                && bv_is_pure_bitwise(p, x, w, num_atoms)
                && bv_is_pure_bitwise(p, y, w, num_atoms)
        }
        Option::Some(BvNode::Xor(wn, x, y)) if x < i && y < i => {
            wn == w
                && bv_is_pure_bitwise(p, x, w, num_atoms)
                && bv_is_pure_bitwise(p, y, w, num_atoms)
        }
        _ => false,
    }
}

/// Evaluates bit `bit_idx` of purely bitwise node `i` under packed 1-bit atom assignment `row`.
pub open(pub) ghost fn bv_eval_bit(p: &BvProblem, i: u32, bit_idx: Nat, row: Nat) -> bool
    decreases i
{
    match bv_node_at(p, i) {
        Option::Some(BvNode::Atom(a, _)) => bits_test(row, a as Nat),
        Option::Some(BvNode::Const(k, w)) => bits_test(bv_mask(w, k as Nat), bit_idx),
        Option::Some(BvNode::Not(_, x)) if x < i => !bv_eval_bit(p, x, bit_idx, row),
        Option::Some(BvNode::And(_, x, y)) if x < i && y < i => {
            bv_eval_bit(p, x, bit_idx, row) && bv_eval_bit(p, y, bit_idx, row)
        }
        Option::Some(BvNode::Or(_, x, y)) if x < i && y < i => {
            bv_eval_bit(p, x, bit_idx, row) || bv_eval_bit(p, y, bit_idx, row)
        }
        Option::Some(BvNode::Xor(_, x, y)) if x < i && y < i => {
            bv_eval_bit(p, x, bit_idx, row) != bv_eval_bit(p, y, bit_idx, row)
        }
        _ => false,
    }
}

/// Bottom-up packed-`Nat` bitset evaluator for bit slice `bit_idx` across nodes `0 ..= k`.
///
/// Bit `j` of the returned `Nat` holds `bv_eval_bit(p, j, bit_idx, row)`. Evaluating bottom-up
/// eliminates O(2^d) DAG-diamond re-traversal with zero in-kernel `Radix` construction.
pub open(pub) ghost fn bv_eval_bits_upto(
    p: &BvProblem,
    bit_idx: Nat,
    row: Nat,
    k: u32,
) -> Nat
    decreases k
{
    let prev = if k == 0u32 { 0 } else { bv_eval_bits_upto(p, bit_idx, row, k - 1u32) };
    let bit_k = match bv_node_at(p, k) {
        Option::Some(BvNode::Atom(a, _)) => bits_test(row, a as Nat),
        Option::Some(BvNode::Const(c, w)) => bits_test(bv_mask(w, c as Nat), bit_idx),
        Option::Some(BvNode::Not(_, x)) if x < k => !bits_test(prev, x as Nat),
        Option::Some(BvNode::And(_, x, y)) if x < k && y < k => {
            bits_test(prev, x as Nat) && bits_test(prev, y as Nat)
        }
        Option::Some(BvNode::Or(_, x, y)) if x < k && y < k => {
            bits_test(prev, x as Nat) || bits_test(prev, y as Nat)
        }
        Option::Some(BvNode::Xor(_, x, y)) if x < k && y < k => {
            bits_test(prev, x as Nat) != bits_test(prev, y as Nat)
        }
        _ => false,
    };
    if bit_k { prev + (2 as Nat).pow(k as Nat) } else { prev }
}

/// Checks bit slice `bit_idx` across all `rem_rows` 1-bit truth-table assignments using bottom-up
/// linear memoization `bv_eval_bits_upto`.
pub open(pub) ghost fn bv_check_bit_rows(
    d: &BvProblem,
    lhs: u32,
    rhs: u32,
    bit_idx: Nat,
    rem_rows: Nat,
) -> bool
    decreases rem_rows
{
    if rem_rows == 0 {
        true
    } else {
        let row = rem_rows - 1;
        let max_node = if lhs >= rhs { lhs } else { rhs };
        let memo = bv_eval_bits_upto(d, bit_idx, row, max_node);
        bits_test(memo, lhs as Nat) == bits_test(memo, rhs as Nat)
            && bv_check_bit_rows(d, lhs, rhs, bit_idx, row)
    }
}

/// Checks all bit slices `0 .. rem_bits` for purely bitwise equality `lhs == rhs`.
pub open(pub) ghost fn bv_check_all_bits(
    d: &BvProblem,
    lhs: u32,
    rhs: u32,
    rows: Nat,
    rem_bits: Nat,
) -> bool
    decreases rem_bits
{
    if rem_bits == 0 {
        true
    } else {
        let bit_idx = rem_bits - 1;
        bv_check_bit_rows(d, lhs, rhs, bit_idx, rows)
            && bv_check_all_bits(d, lhs, rhs, rows, bit_idx)
    }
}

/// Top-level Mode 2 (`BvCert::Bitwise`) checker for arbitrary-width (`W8..W64`) bitwise identities.
pub open(pub) ghost fn bv_check_bitwise(d: &BvProblem, num_atoms: u8) -> bool {
    if num_atoms > MAX_BV_BITWISE_ATOMS {
        false
    } else {
        match bv_node_at(d, d.goal) {
            Option::Some(BvNode::Eq(w, lhs, rhs)) if lhs < d.goal && rhs < d.goal => {
                bv_is_pure_bitwise(d, lhs, w, num_atoms as Nat)
                    && bv_is_pure_bitwise(d, rhs, w, num_atoms as Nat)
                    && bv_check_all_bits(
                        d,
                        lhs,
                        rhs,
                        (2 as Nat).pow(num_atoms as Nat),
                        bv_bits(w),
                    )
            }
            _ => false,
        }
    }
}

// ---- Mode 3: Single-Pass Bottom-Up Algebraic/Bitwise Proof DAG Checker (`open(pub)`) ---------

/// Reads proof step `k` from `p.steps` via O(log_16 N) radix lookup.
pub open(pub) ghost fn bv_step_at(p: &BvProof, k: u32) -> Option<BvStep> {
    match p.steps.get(k as usize) {
        Option::Some(st) => Option::Some(*st),
        Option::None => Option::None,
    }
}

/// Verifies one algebraic/bitwise proof step at index `k` against cached facts `derived`.
pub open(pub) ghost fn bv_verify_step(
    d: &BvProblem,
    step: BvStep,
    k: u32,
    derived: GhostRadix<BvFact>,
) -> Option<BvFact> {
    match step {
        BvStep::Refl(x) => Option::Some(BvFact::WordEq(x, x)),
        BvStep::Sym(s) if s < k => match derived.get(s as Nat) {
            Option::Some(BvFact::WordEq(a, b)) => Option::Some(BvFact::WordEq(b, a)),
            _ => Option::None,
        },
        BvStep::Trans(s1, s2) if s1 < k && s2 < k => {
            match (derived.get(s1 as Nat), derived.get(s2 as Nat)) {
                (Option::Some(BvFact::WordEq(a, b1)), Option::Some(BvFact::WordEq(b2, c))) => {
                    if b1 == b2 { Option::Some(BvFact::WordEq(a, c)) } else { Option::None }
                }
                _ => Option::None,
            }
        }
        BvStep::Hyp(h) => match bv_hyp_at(d, h) {
            Option::Some(id) => Option::Some(BvFact::PropTrue(id)),
            Option::None => Option::None,
        },
        BvStep::Cong1(n1, n2, sx) if sx < k => {
            match (bv_node_at(d, n1), bv_node_at(d, n2), derived.get(sx as Nat)) {
                (
                    Option::Some(BvNode::Not(w1, x1)),
                    Option::Some(BvNode::Not(w2, x2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                ) if w1 == w2 && x1 < n1 && x2 < n2 && px1 == x1 && px2 == x2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Neg(w1, x1)),
                    Option::Some(BvNode::Neg(w2, x2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                ) if w1 == w2 && x1 < n1 && x2 < n2 && px1 == x1 && px2 == x2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Zext(w1, x1)),
                    Option::Some(BvNode::Zext(w2, x2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                ) if w1 == w2 && x1 < n1 && x2 < n2 && px1 == x1 && px2 == x2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Trunc(w1, x1)),
                    Option::Some(BvNode::Trunc(w2, x2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                ) if w1 == w2 && x1 < n1 && x2 < n2 && px1 == x1 && px2 == x2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                _ => Option::None,
            }
        }
        BvStep::Cong2(n1, n2, sx, sy) if sx < k && sy < k => {
            match (
                bv_node_at(d, n1),
                bv_node_at(d, n2),
                derived.get(sx as Nat),
                derived.get(sy as Nat),
            ) {
                (
                    Option::Some(BvNode::Add(w1, x1, y1)),
                    Option::Some(BvNode::Add(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Sub(w1, x1, y1)),
                    Option::Some(BvNode::Sub(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Mul(w1, x1, y1)),
                    Option::Some(BvNode::Mul(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::And(w1, x1, y1)),
                    Option::Some(BvNode::And(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Or(w1, x1, y1)),
                    Option::Some(BvNode::Or(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Xor(w1, x1, y1)),
                    Option::Some(BvNode::Xor(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Shl(w1, x1, y1)),
                    Option::Some(BvNode::Shl(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Lshr(w1, x1, y1)),
                    Option::Some(BvNode::Lshr(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                (
                    Option::Some(BvNode::Ashr(w1, x1, y1)),
                    Option::Some(BvNode::Ashr(w2, x2, y2)),
                    Option::Some(BvFact::WordEq(px1, px2)),
                    Option::Some(BvFact::WordEq(py1, py2)),
                ) if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && px1 == x1 && px2 == x2 && py1 == y1 && py2 == y2 => {
                    Option::Some(BvFact::WordEq(n1, n2))
                }
                _ => Option::None,
            }
        }
        BvStep::ConstFold(n, c_node) => match bv_node_at(d, c_node) {
            Option::Some(BvNode::Const(val, w)) => {
                if bv_is_closed(d, n)
                    && bv_tree_only_check(d, n, 0).is_some()
                    && bv_val_packed(d, n, 0, 1) == bv_mask(w, val as Nat)
                {
                    Option::Some(BvFact::WordEq(n, c_node))
                } else {
                    Option::None
                }
            }
            _ => Option::None,
        },
        BvStep::BitAndLeLeft(u) => match bv_node_at(d, u) {
            Option::Some(BvNode::Ule(w, lhs, rhs)) if lhs < u && rhs < u => {
                match bv_node_at(d, lhs) {
                    Option::Some(BvNode::And(wa, x, y))
                        if wa == w && x < lhs && y < lhs && x == rhs =>
                    {
                        Option::Some(BvFact::PropTrue(u))
                    }
                    _ => Option::None,
                }
            }
            _ => Option::None,
        },
        BvStep::BitAndLeRight(u) => match bv_node_at(d, u) {
            Option::Some(BvNode::Ule(w, lhs, rhs)) if lhs < u && rhs < u => {
                match bv_node_at(d, lhs) {
                    Option::Some(BvNode::And(wa, x, y))
                        if wa == w && x < lhs && y < lhs && y == rhs =>
                    {
                        Option::Some(BvFact::PropTrue(u))
                    }
                    _ => Option::None,
                }
            }
            _ => Option::None,
        },
        BvStep::LshrLe(u) => match bv_node_at(d, u) {
            Option::Some(BvNode::Ule(w, lhs, rhs)) if lhs < u && rhs < u => {
                match bv_node_at(d, lhs) {
                    Option::Some(BvNode::Lshr(ws, x, sh))
                        if ws == w && x < lhs && sh < lhs && x == rhs =>
                    {
                        Option::Some(BvFact::PropTrue(u))
                    }
                    _ => Option::None,
                }
            }
            _ => Option::None,
        },
        BvStep::AddComm(n1, n2) => match (bv_node_at(d, n1), bv_node_at(d, n2)) {
            (Option::Some(BvNode::Add(w1, x1, y1)), Option::Some(BvNode::Add(w2, x2, y2)))
                if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && x1 == y2 && y1 == x2 =>
            {
                Option::Some(BvFact::WordEq(n1, n2))
            }
            _ => Option::None,
        },
        BvStep::AddZero(n, x) => match bv_node_at(d, n) {
            Option::Some(BvNode::Add(w, a, z)) if a < n && z < n && a == x => {
                match bv_node_at(d, z) {
                    Option::Some(BvNode::Const(0u64, wz))
                        if wz == w && bv_node_has_width(d, x, w) =>
                    {
                        Option::Some(BvFact::WordEq(n, x))
                    }
                    _ => Option::None,
                }
            }
            _ => Option::None,
        },
        BvStep::MulComm(n1, n2) => match (bv_node_at(d, n1), bv_node_at(d, n2)) {
            (Option::Some(BvNode::Mul(w1, x1, y1)), Option::Some(BvNode::Mul(w2, x2, y2)))
                if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && x1 == y2 && y1 == x2 =>
            {
                Option::Some(BvFact::WordEq(n1, n2))
            }
            _ => Option::None,
        },
        BvStep::AndComm(n1, n2) => match (bv_node_at(d, n1), bv_node_at(d, n2)) {
            (Option::Some(BvNode::And(w1, x1, y1)), Option::Some(BvNode::And(w2, x2, y2)))
                if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && x1 == y2 && y1 == x2 =>
            {
                Option::Some(BvFact::WordEq(n1, n2))
            }
            _ => Option::None,
        },
        BvStep::OrComm(n1, n2) => match (bv_node_at(d, n1), bv_node_at(d, n2)) {
            (Option::Some(BvNode::Or(w1, x1, y1)), Option::Some(BvNode::Or(w2, x2, y2)))
                if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && x1 == y2 && y1 == x2 =>
            {
                Option::Some(BvFact::WordEq(n1, n2))
            }
            _ => Option::None,
        },
        BvStep::XorComm(n1, n2) => match (bv_node_at(d, n1), bv_node_at(d, n2)) {
            (Option::Some(BvNode::Xor(w1, x1, y1)), Option::Some(BvNode::Xor(w2, x2, y2)))
                if w1 == w2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                    && x1 == y2 && y1 == x2 =>
            {
                Option::Some(BvFact::WordEq(n1, n2))
            }
            _ => Option::None,
        },
        BvStep::XorSelf(n, z) => match (bv_node_at(d, n), bv_node_at(d, z)) {
            (Option::Some(BvNode::Xor(w1, x, y)), Option::Some(BvNode::Const(0u64, w2)))
                if w1 == w2 && x < n && y < n && x == y =>
            {
                Option::Some(BvFact::WordEq(n, z))
            }
            _ => Option::None,
        },
        BvStep::NotNot(n, x) => match bv_node_at(d, n) {
            Option::Some(BvNode::Not(w1, inner)) if inner < n => match bv_node_at(d, inner) {
                Option::Some(BvNode::Not(w2, y))
                    if w1 == w2 && y < inner && y == x && bv_node_has_width(d, x, w1) =>
                {
                    Option::Some(BvFact::WordEq(n, x))
                }
                _ => Option::None,
            },
            _ => Option::None,
        },
        BvStep::MulPow2IsShl(n1, n2) => match (bv_node_at(d, n1), bv_node_at(d, n2)) {
            (
                Option::Some(BvNode::Mul(w1, x1, p_node)),
                Option::Some(BvNode::Shl(w2, x2, k_node)),
            ) if w1 == w2 && x1 < n1 && p_node < n1 && x2 < n2 && k_node < n2 && x1 == x2 => {
                match (bv_node_at(d, p_node), bv_node_at(d, k_node)) {
                    (Option::Some(BvNode::Const(pv, wp)), Option::Some(BvNode::Const(kv, wk)))
                        if wp == w1
                            && wk == w1
                            && (kv as Nat) < bv_bits(w1)
                            && bv_mask(w1, pv as Nat) == (2 as Nat).pow(kv as Nat) =>
                    {
                        Option::Some(BvFact::WordEq(n1, n2))
                    }
                    _ => Option::None,
                }
            }
            _ => Option::None,
        },
        BvStep::UleRefl(u) => match bv_node_at(d, u) {
            Option::Some(BvNode::Ule(_, x, y)) if x < u && y < u && x == y => {
                Option::Some(BvFact::PropTrue(u))
            }
            _ => Option::None,
        },
        BvStep::UleTrans(u, s1, s2) if s1 < k && s2 < k => {
            match (
                bv_node_at(d, u),
                derived.get(s1 as Nat),
                derived.get(s2 as Nat),
            ) {
                (
                    Option::Some(BvNode::Ule(w, a, c)),
                    Option::Some(BvFact::PropTrue(u1)),
                    Option::Some(BvFact::PropTrue(u2)),
                ) if a < u && c < u => match (bv_node_at(d, u1), bv_node_at(d, u2)) {
                    (
                        Option::Some(BvNode::Ule(w1, a1, b1)),
                        Option::Some(BvNode::Ule(w2, b2, c2)),
                    ) if w1 == w
                        && w2 == w
                        && a1 < u1
                        && b1 < u1
                        && b2 < u2
                        && c2 < u2
                        && a1 == a
                        && b1 == b2
                        && c2 == c =>
                    {
                        Option::Some(BvFact::PropTrue(u))
                    }
                    _ => Option::None,
                },
                _ => Option::None,
            }
        }
        BvStep::CmpConst(u) => match bv_node_at(d, u) {
            Option::Some(BvNode::Ule(w, x, y)) if x < u && y < u => {
                match (bv_node_at(d, x), bv_node_at(d, y)) {
                    (Option::Some(BvNode::Const(a, wx)), Option::Some(BvNode::Const(b, wy)))
                        if bv_mask(w, bv_mask(wx, a as Nat)) <= bv_mask(w, bv_mask(wy, b as Nat)) =>
                    {
                        Option::Some(BvFact::PropTrue(u))
                    }
                    _ => Option::None,
                }
            }
            Option::Some(BvNode::Ult(w, x, y)) if x < u && y < u => {
                match (bv_node_at(d, x), bv_node_at(d, y)) {
                    (Option::Some(BvNode::Const(a, wx)), Option::Some(BvNode::Const(b, wy)))
                        if bv_mask(w, bv_mask(wx, a as Nat)) < bv_mask(w, bv_mask(wy, b as Nat)) =>
                    {
                        Option::Some(BvFact::PropTrue(u))
                    }
                    _ => Option::None,
                }
            }
            Option::Some(BvNode::Eq(w, x, y)) if x < u && y < u => {
                match (bv_node_at(d, x), bv_node_at(d, y)) {
                    (Option::Some(BvNode::Const(a, wx)), Option::Some(BvNode::Const(b, wy)))
                        if bv_mask(w, bv_mask(wx, a as Nat)) == bv_mask(w, bv_mask(wy, b as Nat)) =>
                    {
                        Option::Some(BvFact::PropTrue(u))
                    }
                    _ => Option::None,
                }
            }
            _ => Option::None,
        },
        BvStep::PropFromEq(u, s) if s < k => {
            match (bv_node_at(d, u), derived.get(s as Nat)) {
                (Option::Some(BvNode::Eq(_, a, b)), Option::Some(BvFact::WordEq(pa, pb)))
                    if a < u && b < u && pa == a && pb == b =>
                {
                    Option::Some(BvFact::PropTrue(u))
                }
                _ => Option::None,
            }
        }
        BvStep::EqFromProp(s) if s < k => match derived.get(s as Nat) {
            Option::Some(BvFact::PropTrue(u)) => match bv_node_at(d, u) {
                Option::Some(BvNode::Eq(w, a, b))
                    if a < u
                        && b < u
                        && bv_node_has_width(d, a, w)
                        && bv_node_has_width(d, b, w) =>
                {
                    Option::Some(BvFact::WordEq(a, b))
                }
                _ => Option::None,
            },
            _ => Option::None,
        },
        _ => Option::None,
    }
}

/// Evaluates proof steps `0 ..= k` bottom-up into a 16-way `GhostRadix<BvFact>` table.
pub open(pub) ghost fn bv_run_upto(
    d: &BvProblem,
    p: &BvProof,
    tier: Nat,
    k: u32,
) -> Option<GhostRadix<BvFact>>
    decreases k
{
    let prev_opt = if k == 0u32 {
        Option::Some(GhostRadix::Empty)
    } else {
        bv_run_upto(d, p, tier, k - 1u32)
    };
    match prev_opt {
        Option::None => Option::None,
        Option::Some(derived) => match bv_step_at(p, k) {
            Option::None => Option::None,
            Option::Some(step) => match bv_verify_step(d, step, k, derived) {
                Option::None => Option::None,
                Option::Some(fact) => Option::Some(derived.put(tier, k as Nat, fact)),
            },
        },
    }
}

/// Top-level Mode 3 (`BvCert::Proof`) checker.
pub open(pub) ghost fn bv_check_proof(d: &BvProblem, p: &BvProof) -> bool {
    let tier = radix_tier_for((p.root as Nat) + 1);
    match bv_run_upto(d, p, tier, p.root) {
        Option::Some(derived) => match derived.get(p.root as Nat) {
            Option::Some(BvFact::PropTrue(g)) => g == d.goal,
            _ => false,
        },
        Option::None => false,
    }
}

// ---- Soundness Helpers (Module-Private Ghost Specs & Laws) ------------------------------------------

ghost fn bv_fact_holds(d: BvProblem, env: GhostRadix<Nat>, fact: BvFact) -> Prop {
    match fact {
        BvFact::WordEq(a, b) => bv_val(&d, a, &env) == bv_val(&d, b, &env),
        BvFact::PropTrue(u) => bv_prop(&d, u, &env),
    }
}

ghost fn bv_derived_sound(d: BvProblem, env: GhostRadix<Nat>, derived: GhostRadix<BvFact>) -> Prop {
    forall idx: Nat, f: BvFact {
        derived.get(idx) == Option::Some(f) ==> bv_fact_holds(d, env, f)
    }
}

/// Packs the first `rem` masked `atom_bits`-wide atom values of `env` into a single `Nat` state.
ghost fn pack_env_state(env: GhostRadix<Nat>, atom_bits: Nat, rem: Nat) -> Nat
    decreases rem
{
    if rem == 0 {
        0
    } else {
        let a = rem - 1;
        let low = pack_env_state(env, atom_bits, a);
        low + bits_inter(bv_env_get(env, a), bits_mask(atom_bits)) * (2 as Nat).pow(a * atom_bits)
    }
}

/// Packs bit `bit_idx` of atoms `0 .. rem` from `env` into a 1-bit truth-table row `Nat`.
ghost fn pack_bit_row(env: GhostRadix<Nat>, bit_idx: Nat, rem: Nat) -> Nat
    decreases rem
{
    if rem == 0 {
        0
    } else {
        let a = rem - 1;
        let bit_val: Nat = if bits_test(bv_env_get(env, a), bit_idx) { 1 } else { 0 };
        pack_bit_row(env, bit_idx, a) + bit_val * (2 as Nat).pow(a)
    }
}

law bv_mask_idempotent(w: W, x: Nat)
    ensures bv_mask(w, bv_mask(w, x)) == bv_mask(w, x)
    by crush([bv_mask, bv_max_val]);

law bv_node_has_width_masked(d: BvProblem, i: u32, w: W, env: GhostRadix<Nat>)
    requires bv_node_has_width(&d, i, w)
    ensures bv_mask(w, bv_val(&d, i, &env)) == bv_val(&d, i, &env)
    by crush([
        bv_node_has_width, bv_val, bv_mask, bv_not, bv_neg, bv_add, bv_sub, bv_mul,
        bv_and, bv_or, bv_xor, bv_shl, bv_lshr, bv_ashr, bv_mask_idempotent,
    ]);

law bv_closed_env_irrel(d: BvProblem, i: u32, env1: GhostRadix<Nat>, env2: GhostRadix<Nat>)
    requires bv_is_closed(&d, i)
    ensures bv_val(&d, i, &env1) == bv_val(&d, i, &env2)
    decreases i
{
    match bv_node_at(&d, i) {
        Option::Some(BvNode::Const(_, _)) => by crush([bv_val]),
        Option::Some(BvNode::Not(_, x)) | Option::Some(BvNode::Neg(_, x))
        | Option::Some(BvNode::Zext(_, x)) | Option::Some(BvNode::Trunc(_, x)) if x < i => {
            bv_closed_env_irrel(d, x, env1, env2);
            by crush([bv_is_closed, bv_val])
        }
        Option::Some(BvNode::Add(_, x, y)) | Option::Some(BvNode::Sub(_, x, y))
        | Option::Some(BvNode::Mul(_, x, y)) | Option::Some(BvNode::And(_, x, y))
        | Option::Some(BvNode::Or(_, x, y)) | Option::Some(BvNode::Xor(_, x, y))
        | Option::Some(BvNode::Shl(_, x, y)) | Option::Some(BvNode::Lshr(_, x, y))
        | Option::Some(BvNode::Ashr(_, x, y)) if x < i && y < i => {
            bv_closed_env_irrel(d, x, env1, env2);
            bv_closed_env_irrel(d, y, env1, env2);
            by crush([bv_is_closed, bv_val])
        }
        _ => by crush([bv_is_closed]),
    }
}

law bv_eval_bit_agrees(
    d: BvProblem,
    i: u32,
    w: W,
    num_atoms: Nat,
    bit_idx: Nat,
    env: GhostRadix<Nat>,
)
    requires bv_is_pure_bitwise(&d, i, w, num_atoms) && bit_idx < bv_bits(w)
    ensures bv_eval_bit(&d, i, bit_idx, pack_bit_row(env, bit_idx, num_atoms))
        == bits_test(bv_val(&d, i, &env), bit_idx)
    decreases i
{
    match bv_node_at(&d, i) {
        Option::Some(BvNode::Atom(_, _)) => {
            by crush([bv_is_pure_bitwise, bv_eval_bit, bv_val, bv_mask, pack_bit_row])
        }
        Option::Some(BvNode::Const(_, _)) => {
            by crush([bv_is_pure_bitwise, bv_eval_bit, bv_val, bv_mask])
        }
        Option::Some(BvNode::Not(_, x)) if x < i => {
            bv_eval_bit_agrees(d, x, w, num_atoms, bit_idx, env);
            by crush([bv_is_pure_bitwise, bv_eval_bit, bv_val, bv_not, bv_mask])
        }
        Option::Some(BvNode::And(_, x, y))
        | Option::Some(BvNode::Or(_, x, y))
        | Option::Some(BvNode::Xor(_, x, y)) if x < i && y < i => {
            bv_eval_bit_agrees(d, x, w, num_atoms, bit_idx, env);
            bv_eval_bit_agrees(d, y, w, num_atoms, bit_idx, env);
            by crush([bv_is_pure_bitwise, bv_eval_bit, bv_val, bv_and, bv_or, bv_xor, bv_mask])
        }
        _ => by crush([bv_is_pure_bitwise]),
    }
}

law bv_eval_bits_upto_agrees(
    d: BvProblem,
    bit_idx: Nat,
    row: Nat,
    k: u32,
    j: u32,
)
    requires j <= k
    ensures bits_test(bv_eval_bits_upto(&d, bit_idx, row, k), j as Nat)
        == bv_eval_bit(&d, j, bit_idx, row)
    decreases k
{
    if k == 0u32 {
        by crush([bv_eval_bits_upto, bv_eval_bit])
    } else if j == k {
        bv_eval_bits_upto_agrees(d, bit_idx, row, k - 1u32, j - 1u32);
        by crush([bv_eval_bits_upto, bv_eval_bit])
    } else {
        bv_eval_bits_upto_agrees(d, bit_idx, row, k - 1u32, j);
        by crush([bv_eval_bits_upto])
    }
}

law bv_check_bitwise_sound(d: BvProblem, num_atoms: u8, env: GhostRadix<Nat>)
    requires bv_check_bitwise(&d, num_atoms)
    ensures bv_prop(&d, d.goal, &env)
{
    let Option::Some(BvNode::Eq(w, lhs, rhs)) = bv_node_at(&d, d.goal) else {
        by crush([bv_check_bitwise])
    };
    let max_node = if lhs >= rhs { lhs } else { rhs };
    assert all_bits_match: forall b: Nat {
        b < bv_bits(w) ==> (bits_test(bv_val(&d, lhs, &env), b) == bits_test(bv_val(&d, rhs, &env), b))
    } by {
        forall b: Nat {
            if b < bv_bits(w) {
                let row = pack_bit_row(env, b, num_atoms as Nat);
                bv_eval_bits_upto_agrees(d, b, row, max_node, lhs);
                bv_eval_bits_upto_agrees(d, b, row, max_node, rhs);
                bv_eval_bit_agrees(d, lhs, w, num_atoms as Nat, b, env);
                bv_eval_bit_agrees(d, rhs, w, num_atoms as Nat, b, env);
                by crush([bv_check_bitwise, bv_check_all_bits, bv_check_bit_rows, pack_bit_row])
            } else {
                by crush
            }
        }
    };
    by crush([bv_prop, bv_mask, bv_bits, all_bits_match])
}

law bv_val_packed_agrees(
    d: BvProblem,
    i: u32,
    num_atoms: Nat,
    atom_bits: Nat,
    env: GhostRadix<Nat>,
)
    requires bv_atoms_bounded(&d, i, num_atoms, atom_bits)
    ensures bv_val_packed(&d, i, pack_env_state(env, atom_bits, num_atoms), atom_bits)
        == bv_val(&d, i, &env)
    decreases i
{
    match bv_node_at(&d, i) {
        Option::Some(BvNode::Atom(_, _)) => {
            by crush([bv_atoms_bounded, bv_val_packed, bv_val, bv_mask, unpack_atom_state, pack_env_state])
        }
        Option::Some(BvNode::Const(_, _)) => by crush([bv_val_packed, bv_val]),
        Option::Some(BvNode::Not(_, x)) | Option::Some(BvNode::Neg(_, x))
        | Option::Some(BvNode::Zext(_, x)) | Option::Some(BvNode::Trunc(_, x)) if x < i => {
            bv_val_packed_agrees(d, x, num_atoms, atom_bits, env);
            by crush([bv_atoms_bounded, bv_val_packed, bv_val])
        }
        Option::Some(BvNode::Add(_, x, y)) | Option::Some(BvNode::Sub(_, x, y))
        | Option::Some(BvNode::Mul(_, x, y)) | Option::Some(BvNode::And(_, x, y))
        | Option::Some(BvNode::Or(_, x, y)) | Option::Some(BvNode::Xor(_, x, y))
        | Option::Some(BvNode::Shl(_, x, y)) | Option::Some(BvNode::Lshr(_, x, y))
        | Option::Some(BvNode::Ashr(_, x, y)) if x < i && y < i => {
            bv_val_packed_agrees(d, x, num_atoms, atom_bits, env);
            bv_val_packed_agrees(d, y, num_atoms, atom_bits, env);
            by crush([bv_atoms_bounded, bv_val_packed, bv_val])
        }
        _ => by crush([bv_atoms_bounded, bv_val_packed, bv_val]),
    }
}

law bv_prop_packed_agrees(
    d: BvProblem,
    i: u32,
    num_atoms: Nat,
    atom_bits: Nat,
    env: GhostRadix<Nat>,
)
    requires bv_atoms_bounded(&d, i, num_atoms, atom_bits)
    ensures bv_prop_packed(&d, i, pack_env_state(env, atom_bits, num_atoms), atom_bits)
        == bv_prop(&d, i, &env)
    decreases i
{
    match bv_node_at(&d, i) {
        Option::Some(BvNode::Tt) => by crush([bv_prop_packed, bv_prop]),
        Option::Some(BvNode::Ule(_, x, y)) | Option::Some(BvNode::Ult(_, x, y))
        | Option::Some(BvNode::Sle(_, x, y)) | Option::Some(BvNode::Slt(_, x, y))
        | Option::Some(BvNode::Eq(_, x, y)) if x < i && y < i => {
            bv_val_packed_agrees(d, x, num_atoms, atom_bits, env);
            bv_val_packed_agrees(d, y, num_atoms, atom_bits, env);
            by crush([bv_atoms_bounded, bv_prop_packed, bv_prop])
        }
        Option::Some(BvNode::BoolNot(x)) if x < i => {
            bv_prop_packed_agrees(d, x, num_atoms, atom_bits, env);
            by crush([bv_atoms_bounded, bv_prop_packed, bv_prop])
        }
        Option::Some(BvNode::BoolAnd(x, y)) | Option::Some(BvNode::BoolOr(x, y)) if x < i && y < i => {
            bv_prop_packed_agrees(d, x, num_atoms, atom_bits, env);
            bv_prop_packed_agrees(d, y, num_atoms, atom_bits, env);
            by crush([bv_atoms_bounded, bv_prop_packed, bv_prop])
        }
        _ => by crush([bv_atoms_bounded, bv_prop_packed, bv_prop]),
    }
}

law bv_check_exhaustive_sound(
    d: BvProblem,
    num_atoms: u8,
    atom_bits: u8,
    env: GhostRadix<Nat>,
)
    requires bv_check_exhaustive(&d, num_atoms, atom_bits) && bv_hyps_hold(&d, &env)
    ensures bv_prop(&d, d.goal, &env)
{
    let total_bits: Nat = (num_atoms as Nat) * (atom_bits as Nat);
    let state = pack_env_state(env, atom_bits as Nat, num_atoms as Nat);
    pow2_pos(total_bits);
    assert state_in_range: state < (2 as Nat).pow(total_bits)
        by crush([pack_env_state, nat_pow_add]);
    assert hyps_match: bv_hyps_eval_packed(&d, d.hyp_count, state, atom_bits as Nat)
        by crush([bv_hyps_hold, bv_hyps_eval_packed, bv_hyps_atoms_bounded, bv_prop_packed_agrees]);
    assert goal_packed: bv_prop_packed(&d, d.goal, state, atom_bits as Nat)
        by crush([bv_check_exhaustive, bv_check_exhaustive_loop, state_in_range, hyps_match]);
    bv_prop_packed_agrees(d, d.goal, num_atoms as Nat, atom_bits as Nat, env);
    by crush([goal_packed])
}

law bv_verify_step_sound(
    d: BvProblem,
    env: GhostRadix<Nat>,
    step: BvStep,
    k: u32,
    derived: GhostRadix<BvFact>,
    fact: BvFact,
)
    requires bv_hyps_hold(&d, &env)
        && bv_derived_sound(d, env, derived)
        && bv_verify_step(&d, step, k, derived) == Option::Some(fact)
    ensures bv_fact_holds(d, env, fact)
{
    match step {
        BvStep::Refl(_) => by crush([bv_verify_step, bv_fact_holds]),
        BvStep::Sym(_) => by crush([bv_verify_step, bv_derived_sound, bv_fact_holds]),
        BvStep::Trans(_, _) => by crush([bv_verify_step, bv_derived_sound, bv_fact_holds]),
        BvStep::Hyp(_) => by crush([bv_verify_step, bv_hyps_hold, bv_fact_holds]),
        BvStep::Cong1(_, _, _) => by crush([bv_verify_step, bv_derived_sound, bv_fact_holds, bv_val]),
        BvStep::Cong2(_, _, _, _) => by crush([bv_verify_step, bv_derived_sound, bv_fact_holds, bv_val]),
        BvStep::ConstFold(n, _) => {
            bv_val_packed_agrees(d, n, 0, 1, GhostRadix::Empty);
            bv_closed_env_irrel(d, n, GhostRadix::Empty, env);
            by crush([bv_verify_step, bv_fact_holds, bv_val, bv_is_closed])
        }
        BvStep::BitAndLeLeft(_) => by crush([bv_verify_step, bv_fact_holds, bv_prop, bv_val, bv_and, bv_mask]),
        BvStep::BitAndLeRight(_) => by crush([bv_verify_step, bv_fact_holds, bv_prop, bv_val, bv_and, bv_mask]),
        BvStep::LshrLe(_) => {
            by crush([bv_verify_step, bv_fact_holds, bv_prop, bv_val, bv_lshr, bv_mask, nat_div_le_self, pow2_pos])
        }
        BvStep::AddComm(_, _) => by crush([bv_verify_step, bv_fact_holds, bv_val, bv_add]),
        BvStep::AddZero(_, x) => {
            by crush([bv_verify_step, bv_fact_holds, bv_val, bv_add, bv_mask, bv_node_has_width_masked])
        }
        BvStep::MulComm(_, _) => by crush([bv_verify_step, bv_fact_holds, bv_val, bv_mul]),
        BvStep::AndComm(_, _) => by crush([bv_verify_step, bv_fact_holds, bv_val, bv_and]),
        BvStep::OrComm(_, _) => by crush([bv_verify_step, bv_fact_holds, bv_val, bv_or]),
        BvStep::XorComm(_, _) => by crush([bv_verify_step, bv_fact_holds, bv_val, bv_xor]),
        BvStep::XorSelf(_, _) => by crush([bv_verify_step, bv_fact_holds, bv_val, bv_xor, bv_mask]),
        BvStep::NotNot(_, _) => {
            by crush([bv_verify_step, bv_fact_holds, bv_val, bv_not, bv_mask, bv_node_has_width_masked])
        }
        BvStep::MulPow2IsShl(_, _) => {
            by crush([bv_verify_step, bv_fact_holds, bv_val, bv_mul, bv_shl, bv_mask, nat_mod_lt])
        }
        BvStep::UleRefl(_) => by crush([bv_verify_step, bv_fact_holds, bv_prop]),
        BvStep::UleTrans(_, _, _) => by crush([bv_verify_step, bv_derived_sound, bv_fact_holds, bv_prop]),
        BvStep::CmpConst(_) => by crush([bv_verify_step, bv_fact_holds, bv_prop, bv_val, bv_mask_idempotent]),
        BvStep::PropFromEq(_, _) => by crush([bv_verify_step, bv_derived_sound, bv_fact_holds, bv_prop]),
        BvStep::EqFromProp(_) => {
            by crush([bv_verify_step, bv_derived_sound, bv_fact_holds, bv_prop, bv_node_has_width_masked])
        }
    }
}

law bv_run_upto_sound(
    d: BvProblem,
    p: BvProof,
    env: GhostRadix<Nat>,
    tier: Nat,
    k: u32,
    derived: GhostRadix<BvFact>,
)
    requires bv_hyps_hold(&d, &env)
        && (k as Nat) < (16 as Nat).pow(tier)
        && bv_run_upto(&d, &p, tier, k) == Option::Some(derived)
    ensures GhostRadix::bounded_tier(tier, derived) && bv_derived_sound(d, env, derived)
    decreases k
{
    if k == 0u32 {
        radix_bounded_tier_empty::<BvFact>(tier);
        assert empty_ok: bv_derived_sound(d, env, GhostRadix::Empty)
            by crush([bv_derived_sound, radix_get_empty]);
        let Option::Some(step) = bv_step_at(&p, 0u32) else {
            by crush([bv_run_upto])
        };
        let Option::Some(fact) = bv_verify_step(&d, step, 0u32, GhostRadix::Empty) else {
            by crush([bv_run_upto])
        };
        bv_verify_step_sound(d, env, step, 0u32, GhostRadix::Empty, fact);
        radix_bounded_tier_put(tier, GhostRadix::Empty, 0, fact);
        assert all_ok: bv_derived_sound(d, env, GhostRadix::Empty.put(tier, 0, fact)) by {
            forall idx: Nat, f: BvFact {
                if idx == 0 {
                    radix_get_put_self(tier, GhostRadix::Empty, 0, fact);
                    by crush([GhostRadix::put])
                } else {
                    radix_get_put_ne(tier, GhostRadix::Empty, 0, idx, fact);
                    by crush([GhostRadix::put, empty_ok, bv_derived_sound])
                }
            }
        };
        by crush([bv_run_upto, all_ok])
    } else {
        let Option::Some(prev_derived) = bv_run_upto(&d, &p, tier, k - 1u32) else {
            by crush([bv_run_upto])
        };
        bv_run_upto_sound(d, p, env, tier, k - 1u32, prev_derived);
        let Option::Some(step) = bv_step_at(&p, k) else {
            by crush([bv_run_upto])
        };
        let Option::Some(fact) = bv_verify_step(&d, step, k, prev_derived) else {
            by crush([bv_run_upto])
        };
        bv_verify_step_sound(d, env, step, k, prev_derived, fact);
        radix_bounded_tier_put(tier, prev_derived, k as Nat, fact);
        assert all_ok: bv_derived_sound(d, env, prev_derived.put(tier, k as Nat, fact)) by {
            forall idx: Nat, f: BvFact {
                if idx == (k as Nat) {
                    radix_get_put_self(tier, prev_derived, k as Nat, fact);
                    by crush([GhostRadix::put])
                } else {
                    radix_get_put_ne(tier, prev_derived, k as Nat, idx, fact);
                    by crush([GhostRadix::put, bv_derived_sound])
                }
            }
        };
        by crush([bv_run_upto, all_ok])
    }
}

// ---- `Bv` Implementation of `door::api::Reflect` ----------------------------------------------------

/// Reflective fixed-width bit-vector decision procedure (`by bv`).
pub struct Bv;

law bv_sound_under_hyps(d: BvProblem, c: BvCert, env: GhostRadix<Nat>)
    requires ok: Bv::check(&d, &c)
    requires hyps: bv_hyps_hold(&d, &env)
    ensures bv_prop(&d, d.goal, &env)
{
    match c {
        BvCert::Exhaustive { num_atoms, atom_bits } => {
            bv_check_exhaustive_sound(d, num_atoms, atom_bits, env);
            by crush([ok, hyps, Bv::check])
        }
        BvCert::Bitwise { num_atoms } => {
            bv_check_bitwise_sound(d, num_atoms, env);
            by crush([ok, hyps, Bv::check])
        }
        BvCert::Proof(p) => {
            let tier = radix_tier_for((p.root as Nat) + 1);
            radix_le_pow_tier_for((p.root as Nat) + 1);
            let Option::Some(derived) = bv_run_upto(&d, &p, tier, p.root) else {
                by crush([ok, Bv::check, bv_check_proof])
            };
            bv_run_upto_sound(d, p, env, tier, p.root, derived);
            by crush([ok, hyps, Bv::check, bv_check_proof, bv_derived_sound, bv_fact_holds])
        }
    }
}

impl Reflect for Bv {
    type Data = BvProblem;
    type Cert = BvCert;
    ghost type Env = GhostRadix<Nat>;

    /// Under any atom valuation `env`, the hypotheses imply `bv_prop(d, d.goal, env)`.
    open(pub) ghost fn denote(d: &BvProblem, env: &GhostRadix<Nat>) -> Prop {
        bv_hyps_hold(d, env) ==> bv_prop(d, d.goal, env)
    }

    /// Total bit-vector certificate verifier dispatching across exhaustive bit-blasting,
    /// per-bit truth tables, and bottom-up algebraic/bitwise proof DAGs.
    open(pub) ghost fn check(d: &BvProblem, c: &BvCert) -> bool {
        match c {
            BvCert::Exhaustive { num_atoms, atom_bits } => {
                bv_check_exhaustive(d, *num_atoms, *atom_bits)
            }
            BvCert::Bitwise { num_atoms } => bv_check_bitwise(d, *num_atoms),
            BvCert::Proof(p) => bv_check_proof(d, p),
        }
    }

    law sound(d, c, env) {
        by crush([ok, Bv::denote, bv_sound_under_hyps])
    }
}

/// Every `bv_modulus(w)` equals `2^bv_bits(w)` and exceeds `0`.
#[simp]
pub law bv_modulus_eq_pow(w: W)
    ensures bv_modulus(w) == (2 as Nat).pow(bv_bits(w)) && bv_modulus(w) > 0
    by crush([bv_modulus, bv_bits]);
