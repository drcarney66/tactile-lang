//! Executable-to-spec soundness proofs for arbitrary-precision `BigNat` (`kernel/proofs/bignat_sound.tl`).
//!
//! Connects the canonical little-endian base-`2^32` limb implementation in `crate::bignat`
//! (`BigNat::zero`, `is_zero`, `from_u64`, `cmp_bn`, `eq_bn`, `add`, `sub`, `mul`, `shl`, `shr`)
//! to mathematical `Nat` arithmetic via `limbs_denote`, `bignat_denote`, `limbs_bounded`,
//! `limbs_no_trailing_zero`, and `bignat_wf`.
//!
//! 100% ghost-only: zero executable items and zero upward crate dependencies.

use crate::bignat::{BigNat, trim_limbs_len};
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use std::cmp::View;
use std::spec::arith::{nat_pow_add, nat_pow_succ, nat_pow_zero, pow2_mono, pow2_pos};
use tactics_api::attrs::simp;

// ---- Base-2^32 Denotation & Canonical Invariant -----------------------------------------------------

/// Base-`2^32` radix of each little-endian `BigNat` limb.
pub ghost const BIGNAT_RADIX: Nat = 4_294_967_296;

/// Mathematical power of two `2^k` by structural recursion on `k: Nat`.
pub open(pub) ghost fn pow2(k: Nat) -> Nat decreases k {
    if k == 0 { 1 } else { 2 * pow2(k - 1) }
}

/// Widens an executable `Seq<u32>` limb vector view to mathematical `Seq<Nat>` limbs.
pub open(pub) ghost fn limbs_to_nat(s: Seq<u32>) -> (r: Seq<Nat>)
    ensures r.len() == s.len()
    ensures forall i: Nat { i < s.len() ==> r.index_at(i) == (s.index_at(i) as Nat) }
    decreases s.len()
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(s.index_at(0) as Nat, limbs_to_nat(s.subrange(1, s.len())))
    }
}

/// Mathematical `Seq<Nat>` limb view of an executable `BigNat`.
pub open(pub) ghost fn bignat_limbs(n: BigNat) -> Seq<Nat> {
    limbs_to_nat(n.limbs.view())
}

/// Little-endian base-`2^32` polynomial denotation of a limb sequence:
/// `limbs_denote([]) = 0`, `limbs_denote(lo :: rest) = lo + BIGNAT_RADIX * limbs_denote(rest)`.
pub open(pub) ghost fn limbs_denote(s: Seq<Nat>) -> Nat decreases s.len() {
    if s.len() == 0 { 0 } else { s.index_at(0) + BIGNAT_RADIX * limbs_denote(s.subrange(1, s.len())) }
}

/// Mathematical `Nat` denotation of an executable `BigNat`.
pub open(pub) ghost fn bignat_denote(n: BigNat) -> Nat { limbs_denote(bignat_limbs(n)) }

/// Every limb in `s` fits strictly below `BIGNAT_RADIX = 2^32`.
pub open(pub) ghost fn limbs_bounded(s: Seq<Nat>) -> Prop decreases s.len() {
    if s.len() == 0 {
        true
    } else {
        s.index_at(0) < BIGNAT_RADIX && limbs_bounded(s.subrange(1, s.len()))
    }
}

/// Canonical no-trailing-zero invariant on little-endian limb sequences.
pub open(pub) ghost fn limbs_no_trailing_zero(s: Seq<Nat>) -> Prop decreases s.len() {
    if s.len() == 0 {
        true
    } else {
        let rest: Seq<Nat> = s.subrange(1, s.len());
        if rest.len() == 0 {
            s.index_at(0) != 0
        } else {
            limbs_no_trailing_zero(rest)
        }
    }
}

/// Canonical well-formedness invariant: every limb is `< 2^32` and there is no trailing zero limb.
pub open(pub) ghost fn bignat_wf(s: Seq<Nat>) -> Prop {
    limbs_bounded(s) && limbs_no_trailing_zero(s)
}

// ---- Pure Functional Specifications of `crate::bignat` Limb Algorithms ------------------------------

/// Strips all trailing zero limbs (mirrors `crate::bignat::trim_limbs`).
pub open(pub) ghost fn trim_limbs_spec(s: Seq<Nat>) -> Seq<Nat> decreases s.len() {
    if s.len() == 0 {
        Seq::empty()
    } else {
        let lo: Nat = s.index_at(0);
        let rest: Seq<Nat> = trim_limbs_spec(s.subrange(1, s.len()));
        if rest.len() == 0 && lo == 0 {
            Seq::empty()
        } else {
            Seq::cons(lo, rest)
        }
    }
}

/// Encodes a 64-bit unsigned integer `v` into canonical base-`2^32` limbs (mirrors `BigNat::from_u64`).
pub open(pub) ghost fn limbs_from_u64(v: Nat) -> Seq<Nat> {
    if v == 0 {
        Seq::empty()
    } else if v < BIGNAT_RADIX {
        Seq::singleton(v)
    } else {
        let hi: Nat = v / BIGNAT_RADIX;
        let lo: Nat = v - BIGNAT_RADIX * hi;
        Seq::cons(lo, Seq::singleton(hi))
    }
}

/// Total order comparison on two `Nat` values.
pub open(pub) ghost fn cmp_nat(x: Nat, y: Nat) -> Ordering {
    if x < y { Ordering::Less } else if x == y { Ordering::Equal } else { Ordering::Greater }
}

/// Canonical lexicographic MSD-first comparison on little-endian limb sequences (mirrors `BigNat::cmp_bn`).
pub open(pub) ghost fn limbs_cmp(a: Seq<Nat>, b: Seq<Nat>) -> Ordering decreases a.len() {
    if a.len() == 0 {
        if b.len() == 0 { Ordering::Equal } else { Ordering::Less }
    } else {
        if b.len() == 0 {
            Ordering::Greater
        } else {
            let ha: Nat = a.index_at(0);
            let hb: Nat = b.index_at(0);
            let ta: Seq<Nat> = a.subrange(1, a.len());
            let tb: Seq<Nat> = b.subrange(1, b.len());
            match limbs_cmp(ta, tb) {
                Ordering::Less => Ordering::Less,
                Ordering::Greater => Ordering::Greater,
                Ordering::Equal => cmp_nat(ha, hb),
            }
        }
    }
}

/// Canonical equality decision predicate (mirrors `BigNat::eq_bn`).
pub open(pub) ghost fn limbs_eq(a: Seq<Nat>, b: Seq<Nat>) -> Prop {
    limbs_cmp(a, b) == Ordering::Equal
}

/// Propagates a `carry <= 1` into a single limb sequence.
pub open(pub) ghost fn limbs_add_carry_one(b: Seq<Nat>, carry: Nat) -> Seq<Nat> decreases b.len() {
    if b.len() == 0 {
        if carry == 0 { Seq::empty() } else { Seq::singleton(carry) }
    } else {
        let sum: Nat = b.index_at(0) + carry;
        let tb: Seq<Nat> = b.subrange(1, b.len());
        let c2: Nat = sum / BIGNAT_RADIX;
        let lo: Nat = sum - BIGNAT_RADIX * c2;
        Seq::cons(lo, limbs_add_carry_one(tb, c2))
    }
}

/// Ripple-carry base-`2^32` limb addition with incoming `carry <= 1` (mirrors `BigNat::add`).
pub open(pub) ghost fn limbs_add_carry(a: Seq<Nat>, b: Seq<Nat>, carry: Nat) -> Seq<Nat> decreases a.len() {
    if a.len() == 0 {
        limbs_add_carry_one(b, carry)
    } else {
        let ha: Nat = a.index_at(0);
        let ta: Seq<Nat> = a.subrange(1, a.len());
        if b.len() == 0 {
            limbs_add_carry_one(a, carry)
        } else {
            let hb: Nat = b.index_at(0);
            let tb: Seq<Nat> = b.subrange(1, b.len());
            let sum: Nat = ha + hb + carry;
            let c2: Nat = sum / BIGNAT_RADIX;
            let lo: Nat = sum - BIGNAT_RADIX * c2;
            Seq::cons(lo, limbs_add_carry(ta, tb, c2))
        }
    }
}

/// Canonical base-`2^32` addition (mirrors `BigNat::add`).
pub open(pub) ghost fn limbs_add(a: Seq<Nat>, b: Seq<Nat>) -> Seq<Nat> {
    trim_limbs_spec(limbs_add_carry(a, b, 0))
}

/// Propagates a `borrow <= 1` into a single limb sequence.
pub open(pub) ghost fn limbs_sub_borrow_one(a: Seq<Nat>, borrow: Nat) -> Seq<Nat> decreases a.len() {
    if a.len() == 0 {
        Seq::empty()
    } else {
        let ha: Nat = a.index_at(0);
        let ta: Seq<Nat> = a.subrange(1, a.len());
        if ha >= borrow {
            let d: Nat = ha - borrow;
            Seq::cons(d, limbs_sub_borrow_one(ta, 0))
        } else {
            let d: Nat = (BIGNAT_RADIX + ha).saturating_sub(borrow);
            Seq::cons(d, limbs_sub_borrow_one(ta, 1))
        }
    }
}

/// Ripple-borrow base-`2^32` subtraction with incoming `borrow <= 1` (mirrors `BigNat::sub`).
pub open(pub) ghost fn limbs_sub_borrow(a: Seq<Nat>, b: Seq<Nat>, borrow: Nat) -> Seq<Nat> decreases a.len() {
    if a.len() == 0 {
        Seq::empty()
    } else {
        let ha: Nat = a.index_at(0);
        let ta: Seq<Nat> = a.subrange(1, a.len());
        if b.len() == 0 {
            limbs_sub_borrow_one(a, borrow)
        } else {
            let hb: Nat = b.index_at(0);
            let tb: Seq<Nat> = b.subrange(1, b.len());
            if ha >= hb + borrow {
                let d: Nat = ha - (hb + borrow);
                Seq::cons(d, limbs_sub_borrow(ta, tb, 0))
            } else {
                let d: Nat = (BIGNAT_RADIX + ha).saturating_sub(hb + borrow);
                Seq::cons(d, limbs_sub_borrow(ta, tb, 1))
            }
        }
    }
}

/// Canonical base-`2^32` truncated subtraction (mirrors `BigNat::sub`: zero unless `a` exceeds `b`).
pub open(pub) ghost fn limbs_sub(a: Seq<Nat>, b: Seq<Nat>) -> Seq<Nat> {
    if limbs_denote(a) <= limbs_denote(b) { Seq::empty() }
    else { trim_limbs_spec(limbs_sub_borrow(a, b, 0)) }
}

/// Single-limb multiplication with incoming carry `< BIGNAT_RADIX` (mirrors inner loop of `BigNat::mul`).
pub open(pub) ghost fn limbs_mul_u32_carry(a: Seq<Nat>, m: Nat, carry: Nat) -> Seq<Nat> decreases a.len() {
    if a.len() == 0 {
        if carry == 0 { Seq::empty() } else { Seq::singleton(carry) }
    } else {
        let prod: Nat = a.index_at(0) * m + carry;
        let c2: Nat = prod / BIGNAT_RADIX;
        let lo: Nat = prod - BIGNAT_RADIX * c2;
        Seq::cons(lo, limbs_mul_u32_carry(a.subrange(1, a.len()), m, c2))
    }
}

/// Canonical single-limb multiplication `a * m`.
pub open(pub) ghost fn limbs_mul_u32(a: Seq<Nat>, m: Nat) -> Seq<Nat> {
    trim_limbs_spec(limbs_mul_u32_carry(a, m, 0))
}

/// Schoolbook polynomial multiplication across little-endian base-`2^32` limbs (mirrors `BigNat::mul`).
pub open(pub) ghost fn limbs_mul_raw(a: Seq<Nat>, b: Seq<Nat>) -> Seq<Nat> decreases a.len() {
    if a.len() == 0 {
        Seq::empty()
    } else {
        let lo_prod: Seq<Nat> = limbs_mul_u32(b, a.index_at(0));
        let hi_prod: Seq<Nat> = Seq::cons(0, limbs_mul_raw(a.subrange(1, a.len()), b));
        limbs_add(lo_prod, hi_prod)
    }
}

/// Canonical schoolbook multiplication `a * b` (mirrors `BigNat::mul`).
pub open(pub) ghost fn limbs_mul(a: Seq<Nat>, b: Seq<Nat>) -> Seq<Nat> {
    trim_limbs_spec(limbs_mul_raw(a, b))
}

/// Prepends `w` zero limbs (whole-word left shift by `32 * w` bits).
pub open(pub) ghost fn limbs_shl_words(a: Seq<Nat>, w: Nat) -> Seq<Nat> decreases w {
    if w == 0 { a } else { Seq::cons(0, limbs_shl_words(a, w - 1)) }
}

/// Canonical arbitrary left bit-shift `a << k` (mirrors `BigNat::shl` / `shl_limbs`).
pub open(pub) ghost fn limbs_shl(a: Seq<Nat>, k: Nat) -> Seq<Nat> {
    let words: Nat = k / 32;
    let bits: Nat = k - 32 * words;
    trim_limbs_spec(limbs_shl_words(limbs_mul_u32(a, pow2(bits)), words))
}

/// Drops `w` low limbs (whole-word right shift by `32 * w` bits).
pub open(pub) ghost fn limbs_drop_words(a: Seq<Nat>, w: Nat) -> Seq<Nat> decreases a.len() {
    if a.len() == 0 {
        Seq::empty()
    } else if w == 0 {
        a
    } else {
        limbs_drop_words(a.subrange(1, a.len()), w - 1)
    }
}

/// Sub-word right shift by `bits < 32` bits: `(lo >> bits) | (next_lo << (32 - bits))` (mirrors `shr_limbs`).
pub open(pub) ghost fn limbs_shr_bits(a: Seq<Nat>, bits: Nat) -> Seq<Nat> decreases a.len() {
    if a.len() == 0 {
        Seq::empty()
    } else {
        let lo: Nat = a.index_at(0);
        let rest: Seq<Nat> = a.subrange(1, a.len());
        let d: Nat = pow2(bits);
        let lo_part: Nat = lo / d;
        if rest.len() == 0 {
            Seq::singleton(lo_part)
        } else {
            let r0: Nat = rest.index_at(0);
            let r0_q: Nat = r0 / d;
            let r0_rem: Nat = r0 - d * r0_q;
            let out_lo: Nat = lo_part + r0_rem * pow2((32 as Nat).saturating_sub(bits));
            Seq::cons(out_lo, limbs_shr_bits(rest, bits))
        }
    }
}

/// Canonical arbitrary right bit-shift `a >> k` for any `k: Nat` (mirrors `BigNat::shr` / `shr_limbs`).
pub open(pub) ghost fn limbs_shr(a: Seq<Nat>, k: Nat) -> Seq<Nat> {
    let words: Nat = k / 32;
    let bits: Nat = k - 32 * words;
    trim_limbs_spec(limbs_shr_bits(limbs_drop_words(a, words), bits))
}

// ---- Power-of-Two & Limb-Denotation Helper Lemmas ---------------------------------------------------

/// `pow2(k)` agrees with kernel `Nat::pow(2, k)`.
#[simp]
pub law pow2_eq_nat_pow(k: Nat)
    ensures pow2(k) == (2 as Nat).pow(k)
    decreases k
{
    if k == 0 { by simp([pow2, nat_pow_zero]) }
    else { pow2_eq_nat_pow(k - 1); by crush([pow2, nat_pow_succ]) }
}

/// Every power of two is strictly positive (`pow2(k) > 0`).
#[simp]
pub law pow2_positive(k: Nat) ensures pow2(k) > 0 {
    pow2_eq_nat_pow(k); pow2_pos(k); by crush
}

/// Additive exponent law `pow2(m + n) == pow2(m) * pow2(n)`.
pub law pow2_add(m: Nat, n: Nat) ensures pow2(m + n) == pow2(m) * pow2(n) {
    pow2_eq_nat_pow(m + n); pow2_eq_nat_pow(m); pow2_eq_nat_pow(n); nat_pow_add(2, m, n); by crush
}

/// `pow2(32) == BIGNAT_RADIX` (`2^32 == 4_294_967_296`).
#[simp]
pub law pow2_32_eq_radix() ensures pow2(32) == BIGNAT_RADIX by crush([pow2]);

/// `pow2(32 * (k + 1)) == BIGNAT_RADIX * pow2(32 * k)`.
pub law pow2_mul_32_succ(k: Nat)
    ensures pow2(32 * (k + 1)) == BIGNAT_RADIX * pow2(32 * k)
{
    pow2_add(32, 32 * k);
    pow2_32_eq_radix();
    assert(32 * (k + 1) == 32 + 32 * k);
    by crush
}

/// Monotonicity of `pow2`: `m <= n ==> pow2(m) <= pow2(n)`.
pub law pow2_le_mono(m: Nat, n: Nat)
    requires m <= n
    ensures pow2(m) <= pow2(n)
{
    pow2_eq_nat_pow(m);
    pow2_eq_nat_pow(n);
    by crush
}

/// Doubling identity `2 * x == x + x`.
pub law nat_double(x: Nat)
    ensures 2 * x == x + x
{
    assert((1 + 1) * x == 1 * x + 1 * x);
    by crush
}

/// Strict monotonicity of `pow2` on `bits < 32`: `pow2(bits) < BIGNAT_RADIX`.
pub law pow2_lt_radix(bits: Nat)
    requires bits < 32
    ensures pow2(bits) < BIGNAT_RADIX
{
    assert(bits + 1 <= 32);
    pow2_le_mono(bits + 1, 32);
    pow2_positive(bits);
    pow2_32_eq_radix();
    nat_double(pow2(bits));
    assert(pow2(bits + 1) == 2 * pow2(bits));
    assert(pow2(bits + 1) == pow2(bits) + pow2(bits));
    assert(pow2(bits) < pow2(bits) + pow2(bits));
    assert(pow2(bits) < pow2(bits + 1));
    assert(BIGNAT_RADIX == pow2(32));
    assert(pow2(bits + 1) <= BIGNAT_RADIX);
    by crush
}

/// Factorization `pow2(bits) * pow2(32 - bits) == BIGNAT_RADIX` for `bits < 32`.
pub law pow2_split_radix(bits: Nat)
    requires bits < 32
    ensures pow2(bits) * pow2(32 - bits) == BIGNAT_RADIX
{
    pow2_add(bits, 32 - bits);
    assert(bits + (32 - bits) == 32);
    assert(pow2(bits + (32 - bits)) == pow2(32));
    pow2_32_eq_radix();
    by crush
}

/// Denotation of the empty limb sequence is `0`.
#[simp]
pub law limbs_denote_empty() ensures limbs_denote(Seq::empty()) == 0 by crush([limbs_denote, Seq::empty]);

/// Denotation of `Seq::cons(lo, rest)` unfolds to `lo + BIGNAT_RADIX * limbs_denote(rest)`.
pub law limbs_denote_cons(lo: Nat, rest: Seq<Nat>)
    ensures limbs_denote(Seq::cons(lo, rest)) == lo + BIGNAT_RADIX * limbs_denote(rest)
    by crush([limbs_denote, Seq::cons, Seq::subrange]);

/// Denotation of a single-limb sequence `[lo]` is `lo`.
#[simp]
pub law limbs_denote_single(lo: Nat)
    ensures limbs_denote(Seq::singleton(lo)) == lo
{
    limbs_denote_empty();
    by crush([limbs_denote, Seq::singleton, Seq::push])
}

/// Pushing a high limb `hi` onto `s` adds `hi * pow2(32 * s.len())`.
pub law limbs_denote_push(s: Seq<Nat>, hi: Nat)
    ensures limbs_denote(s.push(hi)) == limbs_denote(s) + hi * pow2(32 * s.len())
    decreases s.len()
{
    if s.len() == 0 {
        limbs_denote_empty();
        limbs_denote_single(hi);
        by crush([pow2, Seq::push, Seq::singleton])
    } else {
        let tail: Seq<Nat> = s.subrange(1, s.len());
        limbs_denote_push(tail, hi);
        pow2_mul_32_succ(tail.len());
        assert(pow2(32 * s.len()) == BIGNAT_RADIX * pow2(32 * tail.len()));
        by crush([limbs_denote, Seq::push, Seq::subrange])
    }
}

/// Concatenation denotation: `limbs_denote(a ++ b) == limbs_denote(a) + limbs_denote(b) * pow2(32 * a.len())`.
pub law limbs_denote_append(a: Seq<Nat>, b: Seq<Nat>)
    ensures limbs_denote(a ++ b) == limbs_denote(a) + limbs_denote(b) * pow2(32 * a.len())
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        by crush([pow2, Seq::empty_append])
    } else {
        let tail: Seq<Nat> = a.subrange(1, a.len());
        limbs_denote_append(tail, b);
        pow2_mul_32_succ(tail.len());
        assert(pow2(32 * a.len()) == BIGNAT_RADIX * pow2(32 * tail.len()));
        by crush([limbs_denote, Seq::len_append, Seq::subrange])
    }
}

/// Radix step inequality: `lo < R && hi < bound ==> lo + R * hi < R * bound`.
pub law radix_step_lt(lo: Nat, hi: Nat, bound: Nat)
    requires lo < BIGNAT_RADIX && hi < bound
    ensures lo + BIGNAT_RADIX * hi < BIGNAT_RADIX * bound
{
    assert(hi + 1 <= bound);
    assert(BIGNAT_RADIX * (hi + 1) <= BIGNAT_RADIX * bound);
    assert(lo + BIGNAT_RADIX * hi < BIGNAT_RADIX + BIGNAT_RADIX * hi);
    assert(BIGNAT_RADIX + BIGNAT_RADIX * hi == BIGNAT_RADIX * (hi + 1));
    assert(lo + BIGNAT_RADIX * hi < BIGNAT_RADIX * (hi + 1));
    by crush
}

/// Strict upper bound: every bounded `n`-limb sequence denotes strictly less than `2^(32 * n)`.
pub law limbs_denote_bound(s: Seq<Nat>)
    requires limbs_bounded(s)
    ensures limbs_denote(s) < pow2(32 * s.len())
    decreases s.len()
{
    if s.len() == 0 {
        limbs_denote_empty();
        by crush([pow2])
    } else {
        let tail: Seq<Nat> = s.subrange(1, s.len());
        limbs_denote_bound(tail);
        radix_step_lt(s.index_at(0), limbs_denote(tail), pow2(32 * tail.len()));
        pow2_mul_32_succ(tail.len());
        by crush([limbs_denote, limbs_bounded])
    }
}

/// Any non-zero `Nat` is strictly positive (`0 < x`).
pub law nat_pos_of_ne_zero(x: Nat)
    requires x != 0
    ensures 0 < x
{
    if x == 0 { assert(x == 0); by crush } else { by crush }
}

/// Lower bound for non-empty canonical limb sequences: `2^(32 * (n - 1)) <= limbs_denote(s)`.
pub law limbs_denote_lower_bound(s: Seq<Nat>)
    requires limbs_no_trailing_zero(s) && s.len() > 0
    ensures pow2(32 * (s.len() - 1)) <= limbs_denote(s)
    decreases s.len()
{
    if s.len() == 0 {
        by crush
    } else {
        let lo: Nat = s.index_at(0);
        let tail: Seq<Nat> = s.subrange(1, s.len());
        if tail.len() > 0 {
            assert(!(tail.len() == 0));
            assert(limbs_no_trailing_zero(tail));
            limbs_denote_lower_bound(tail);
            pow2_mul_32_succ(tail.len() - 1);
            assert(1 <= tail.len());
            assert((tail.len() - 1) + 1 == tail.len());
            assert(32 * (s.len() - 1) == 32 * tail.len());
            assert(32 * tail.len() == 32 * ((tail.len() - 1) + 1));
            assert(pow2(32 * (s.len() - 1)) == pow2(32 * ((tail.len() - 1) + 1)));
            assert(pow2(32 * (s.len() - 1)) == BIGNAT_RADIX * pow2(32 * (tail.len() - 1)));
            assert(BIGNAT_RADIX * pow2(32 * (tail.len() - 1)) <= BIGNAT_RADIX * limbs_denote(tail));
            assert(BIGNAT_RADIX * limbs_denote(tail) <= lo + BIGNAT_RADIX * limbs_denote(tail));
            by crush([limbs_denote, limbs_no_trailing_zero])
        } else {
            assert(tail.len() == 0);
            assert(lo != 0);
            nat_pos_of_ne_zero(lo);
            assert(1 <= lo);
            by crush([limbs_denote, pow2, limbs_no_trailing_zero])
        }
    }
}

/// Canonical zero characterization: a well-formed limb sequence denotes `0` iff it is empty.
pub law limbs_denote_zero_iff(s: Seq<Nat>)
    requires bignat_wf(s)
    ensures (limbs_denote(s) == 0) <==> (s.len() == 0)
{
    if s.len() == 0 {
        limbs_denote_empty();
        by crush
    } else {
        limbs_denote_lower_bound(s);
        pow2_positive(32 * (s.len() - 1));
        assert(0 < limbs_denote(s));
        assert(limbs_denote(s) != 0);
        by crush([bignat_wf])
    }
}

// ---- Executable & Functional Soundness Laws (`kernel/bignat.tl`) ---------------------------------

/// `limbs_to_nat` preserves sequence length.
pub law limbs_to_nat_len(s: Seq<u32>)
    ensures limbs_to_nat(s).len() == s.len()
    decreases s.len()
{
    if s.len() == 0 {
        by crush([limbs_to_nat])
    } else {
        let tail: Seq<u32> = s.subrange(1, s.len());
        limbs_to_nat_len(tail);
        by crush([limbs_to_nat])
    }
}

/// `BigNat::zero()` denotes `0` and is canonically well-formed.
pub law bignat_zero_sound()
    ensures bignat_denote(BigNat::zero()) == 0 && bignat_wf(bignat_limbs(BigNat::zero()))
{
    limbs_denote_empty();
    by crush([BigNat::zero::body, bignat_limbs, limbs_to_nat, bignat_denote, bignat_wf, limbs_bounded, limbs_no_trailing_zero])
}

/// `a.is_zero()` decides `bignat_denote(a) == 0` for every canonical `BigNat`.
pub law bignat_is_zero_sound(a: BigNat)
    requires bignat_wf(bignat_limbs(a))
    ensures a.is_zero() <==> (bignat_denote(a) == 0)
{
    limbs_to_nat_len(a.limbs.view());
    limbs_denote_zero_iff(bignat_limbs(a));
    assert(bignat_limbs(a).len() == a.limbs.view().len());
    if a.limbs.view().len() == 0 {
        assert(bignat_limbs(a).len() == 0);
        assert(bignat_denote(a) == 0);
        by crush([BigNat::is_zero::body, bignat_limbs, bignat_denote])
    } else {
        if bignat_limbs(a).len() == 0 {
            assert(a.limbs.view().len() == 0);
            by crush
        } else {
            assert(bignat_denote(a) != 0);
            by crush([BigNat::is_zero::body, bignat_limbs, bignat_denote])
        }
    }
}

/// Any zero-length limb sequence equals `Seq::empty()`.
pub law seq_eq_empty_of_len_zero(s: Seq<Nat>)
    requires s.len() == 0
    ensures s == Seq::empty()
{
    if s.len() == 0 { by crush } else { by crush }
}

/// `trim_limbs_spec(s)` preserves exact `limbs_denote`.
pub law trim_limbs_denote(s: Seq<Nat>)
    ensures limbs_denote(trim_limbs_spec(s)) == limbs_denote(s)
    decreases s.len()
{
    if s.len() == 0 {
        limbs_denote_empty();
        by crush([trim_limbs_spec])
    } else {
        let lo: Nat = s.index_at(0);
        let tail: Seq<Nat> = s.subrange(1, s.len());
        trim_limbs_denote(tail);
        let r: Seq<Nat> = trim_limbs_spec(tail);
        if r.len() == 0 {
            seq_eq_empty_of_len_zero(r);
            if lo == 0 {
                assert(r.len() == 0 && lo == 0);
                assert(trim_limbs_spec(s) == Seq::empty());
                limbs_denote_empty();
                assert(limbs_denote(r) == 0);
                assert(limbs_denote(tail) == 0);
                by crush([limbs_denote])
            } else {
                assert(!(r.len() == 0 && lo == 0));
                assert(trim_limbs_spec(s) == Seq::cons(lo, r));
                limbs_denote_cons(lo, r);
                by crush([limbs_denote])
            }
        } else {
            assert(!(r.len() == 0 && lo == 0));
            assert(trim_limbs_spec(s) == Seq::cons(lo, r));
            limbs_denote_cons(lo, r);
            by crush([limbs_denote])
        }
    }
}

/// `trim_limbs_spec(s)` establishes canonical well-formedness (`limbs_bounded` + `limbs_no_trailing_zero`).
pub law trim_limbs_wf(s: Seq<Nat>)
    requires limbs_bounded(s)
    ensures bignat_wf(trim_limbs_spec(s))
    decreases s.len()
{
    if s.len() == 0 {
        by crush([trim_limbs_spec, bignat_wf, limbs_bounded, limbs_no_trailing_zero])
    } else {
        let lo: Nat = s.index_at(0);
        let tail: Seq<Nat> = s.subrange(1, s.len());
        trim_limbs_wf(tail);
        let r: Seq<Nat> = trim_limbs_spec(tail);
        if r.len() == 0 {
            seq_eq_empty_of_len_zero(r);
            if lo == 0 {
                assert(r.len() == 0 && lo == 0);
                assert(trim_limbs_spec(s) == Seq::empty());
                by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero])
            } else {
                assert(!(r.len() == 0 && lo == 0));
                assert(trim_limbs_spec(s) == Seq::cons(lo, r));
                by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero])
            }
        } else {
            assert(!(r.len() == 0 && lo == 0));
            assert(trim_limbs_spec(s) == Seq::cons(lo, r));
            by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero])
        }
    }
}

/// If `0 < d <= x`, then `x / d != 0`.
pub law nat_div_ne_zero(x: Nat, d: Nat)
    requires 0 < d && d <= x
    ensures x / d != 0
{
    assert(x < d * ((x / d) + 1));
    assert((x / d == 0) ==> false) by {
        assert(d * ((x / d) + 1) == d);
        assert(x < d);
        by crush
    };
    by crush
}

/// Division-remainder decomposition: for `0 < d`, `(x - d * (x / d)) + d * (x / d) == x` and `x - d * (x / d) < d`.
pub law nat_rem_lt_and_eq(x: Nat, d: Nat)
    requires 0 < d
    ensures (x - d * (x / d)) + d * (x / d) == x && x - d * (x / d) < d
{
    assert(d * (x / d) <= x);
    assert((x - d * (x / d)) + d * (x / d) == x);
    assert(x < d * ((x / d) + 1));
    assert(d + d * (x / d) == d * ((x / d) + 1));
    assert(x < d + d * (x / d));
    by crush
}

/// `limbs_from_u64(v)` denotes `v` and is canonically well-formed for every 64-bit `v < 2^64`.
pub law bignat_from_u64_sound(v: Nat)
    requires v < BIGNAT_RADIX * BIGNAT_RADIX
    ensures limbs_denote(limbs_from_u64(v)) == v && bignat_wf(limbs_from_u64(v))
{
    if v == 0 {
        assert(limbs_from_u64(v) == Seq::empty());
        limbs_denote_empty();
        by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero])
    } else if v < BIGNAT_RADIX {
        assert(v != 0);
        assert(limbs_from_u64(v) == Seq::singleton(v));
        limbs_denote_single(v);
        assert(limbs_denote(Seq::singleton(v)) == v);
        assert(limbs_bounded(Seq::singleton(v)));
        assert(limbs_no_trailing_zero(Seq::singleton(v)));
        by crush([bignat_wf])
    } else {
        let hi: Nat = v / BIGNAT_RADIX;
        let lo: Nat = v - BIGNAT_RADIX * hi;
        assert(v != 0);
        assert(limbs_from_u64(v) == Seq::cons(lo, Seq::singleton(hi)));
        nat_rem_lt_and_eq(v, BIGNAT_RADIX);
        nat_div_ne_zero(v, BIGNAT_RADIX);
        assert(hi < BIGNAT_RADIX);
        limbs_denote_cons(lo, Seq::singleton(hi));
        limbs_denote_single(hi);
        assert(limbs_denote(Seq::cons(lo, Seq::singleton(hi))) == v);
        assert(limbs_bounded(Seq::cons(lo, Seq::singleton(hi))));
        assert(limbs_no_trailing_zero(Seq::cons(lo, Seq::singleton(hi))));
        by crush([bignat_wf])
    }
}

/// Strict order from weak order and disequality: `x <= y && y != x ==> x < y`.
pub law nat_lt_of_le_ne(x: Nat, y: Nat)
    requires x <= y && y != x
    ensures x < y
{
    if x < y {
        by crush
    } else {
        assert(y <= x);
        assert(y == x);
        by crush
    }
}

/// Trichotomy soundness of `cmp_nat`.
pub law cmp_nat_sound(x: Nat, y: Nat)
    ensures (cmp_nat(x, y) == Ordering::Equal ==> x == y)
        && (cmp_nat(x, y) == Ordering::Less ==> x < y)
        && (cmp_nat(x, y) == Ordering::Greater ==> y < x)
{
    if x < y {
        assert(cmp_nat(x, y) == Ordering::Less);
        by crush
    } else if x == y {
        assert(cmp_nat(x, y) == Ordering::Equal);
        by crush
    } else {
        assert(cmp_nat(x, y) == Ordering::Greater);
        assert(y <= x);
        nat_lt_of_le_ne(y, x);
        by crush
    }
}

/// Unfolding step of `limbs_cmp` when tails compare equal.
pub law limbs_cmp_cons_eq(ha: Nat, ta: Seq<Nat>, hb: Nat, tb: Seq<Nat>)
    requires limbs_cmp(ta, tb) == Ordering::Equal
    ensures limbs_cmp(Seq::cons(ha, ta), Seq::cons(hb, tb)) == cmp_nat(ha, hb)
    by crush([limbs_cmp]);

/// Equal-tail step of `bignat_cmp_sound`.
pub law limbs_cmp_cons_equal_step(ha: Nat, ta: Seq<Nat>, hb: Nat, tb: Seq<Nat>)
    requires limbs_cmp(ta, tb) == Ordering::Equal && limbs_denote(ta) == limbs_denote(tb)
    ensures (limbs_cmp(Seq::cons(ha, ta), Seq::cons(hb, tb)) == Ordering::Equal
                ==> limbs_denote(Seq::cons(ha, ta)) == limbs_denote(Seq::cons(hb, tb)))
        && (limbs_cmp(Seq::cons(ha, ta), Seq::cons(hb, tb)) == Ordering::Less
                ==> limbs_denote(Seq::cons(ha, ta)) < limbs_denote(Seq::cons(hb, tb)))
        && (limbs_cmp(Seq::cons(ha, ta), Seq::cons(hb, tb)) == Ordering::Greater
                ==> limbs_denote(Seq::cons(hb, tb)) < limbs_denote(Seq::cons(ha, ta)))
{
    limbs_denote_cons(ha, ta);
    limbs_denote_cons(hb, tb);
    limbs_cmp_cons_eq(ha, ta, hb, tb);
    if ha < hb {
        assert(cmp_nat(ha, hb) == Ordering::Less);
        assert(limbs_cmp(Seq::cons(ha, ta), Seq::cons(hb, tb)) == Ordering::Less);
        assert(ha + BIGNAT_RADIX * limbs_denote(tb) < hb + BIGNAT_RADIX * limbs_denote(tb));
        assert(limbs_denote(Seq::cons(ha, ta)) < limbs_denote(Seq::cons(hb, tb)));
        by crush
    } else if ha == hb {
        assert(cmp_nat(ha, hb) == Ordering::Equal);
        assert(limbs_cmp(Seq::cons(ha, ta), Seq::cons(hb, tb)) == Ordering::Equal);
        assert(limbs_denote(Seq::cons(ha, ta)) == limbs_denote(Seq::cons(hb, tb)));
        by crush
    } else {
        assert(cmp_nat(ha, hb) == Ordering::Greater);
        assert(limbs_cmp(Seq::cons(ha, ta), Seq::cons(hb, tb)) == Ordering::Greater);
        assert(hb <= ha);
        nat_lt_of_le_ne(hb, ha);
        assert(hb + BIGNAT_RADIX * limbs_denote(tb) < ha + BIGNAT_RADIX * limbs_denote(tb));
        assert(limbs_denote(Seq::cons(hb, tb)) < limbs_denote(Seq::cons(ha, ta)));
        by crush
    }
}

/// Complete trichotomy soundness of `limbs_cmp(a, b)` on canonical limb sequences.
pub law bignat_cmp_sound(a: Seq<Nat>, b: Seq<Nat>)
    requires bignat_wf(a) && bignat_wf(b)
    ensures (limbs_cmp(a, b) == Ordering::Equal ==> limbs_denote(a) == limbs_denote(b))
        && (limbs_cmp(a, b) == Ordering::Less ==> limbs_denote(a) < limbs_denote(b))
        && (limbs_cmp(a, b) == Ordering::Greater ==> limbs_denote(b) < limbs_denote(a))
    decreases a.len()
{
    if a.len() == 0 {
        if b.len() == 0 {
            assert(limbs_cmp(a, b) == Ordering::Equal);
            limbs_denote_empty();
            by crush
        } else {
            assert(limbs_cmp(a, b) == Ordering::Less);
            limbs_denote_empty();
            limbs_denote_lower_bound(b);
            pow2_positive(32 * (b.len() - 1));
            assert(0 < limbs_denote(b));
            by crush([bignat_wf])
        }
    } else {
        if b.len() == 0 {
            assert(limbs_cmp(a, b) == Ordering::Greater);
            limbs_denote_empty();
            limbs_denote_lower_bound(a);
            pow2_positive(32 * (a.len() - 1));
            assert(0 < limbs_denote(a));
            by crush([bignat_wf])
        } else {
            let ha: Nat = a.index_at(0);
            let hb: Nat = b.index_at(0);
            let ta: Seq<Nat> = a.subrange(1, a.len());
            let tb: Seq<Nat> = b.subrange(1, b.len());
            assert(bignat_wf(ta)) by {
                if ta.len() == 0 { by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero]) }
                else { assert(!(ta.len() == 0)); by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero]) }
            };
            assert(bignat_wf(tb)) by {
                if tb.len() == 0 { by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero]) }
                else { assert(!(tb.len() == 0)); by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero]) }
            };
            bignat_cmp_sound(ta, tb);
            match limbs_cmp(ta, tb) {
                Ordering::Less => {
                    assert(limbs_cmp(a, b) == Ordering::Less);
                    radix_step_lt(ha, limbs_denote(ta), limbs_denote(tb));
                    assert(BIGNAT_RADIX * limbs_denote(tb) <= hb + BIGNAT_RADIX * limbs_denote(tb));
                    by crush([limbs_denote, bignat_wf, limbs_bounded])
                }
                Ordering::Greater => {
                    assert(limbs_cmp(a, b) == Ordering::Greater);
                    radix_step_lt(hb, limbs_denote(tb), limbs_denote(ta));
                    assert(BIGNAT_RADIX * limbs_denote(ta) <= ha + BIGNAT_RADIX * limbs_denote(ta));
                    by crush([limbs_denote, bignat_wf, limbs_bounded])
                }
                Ordering::Equal => {
                    assert(limbs_denote(ta) == limbs_denote(tb));
                    limbs_cmp_cons_equal_step(ha, ta, hb, tb);
                    by crush
                }
            }
        }
    }
}

/// `limbs_cmp(a, b) == Ordering::Equal` iff `limbs_denote(a) == limbs_denote(b)`.
pub law bignat_cmp_eq_sound(a: Seq<Nat>, b: Seq<Nat>)
    requires bignat_wf(a) && bignat_wf(b)
    ensures (limbs_cmp(a, b) == Ordering::Equal) <==> (limbs_denote(a) == limbs_denote(b))
{
    bignat_cmp_sound(a, b);
    match limbs_cmp(a, b) {
        Ordering::Less => {
            assert(limbs_denote(a) < limbs_denote(b));
            assert(limbs_denote(a) != limbs_denote(b));
            by crush
        }
        Ordering::Equal => { by crush }
        Ordering::Greater => {
            assert(limbs_denote(b) < limbs_denote(a));
            assert(limbs_denote(a) != limbs_denote(b));
            by crush
        }
    }
}

/// `limbs_cmp(a, b) == Ordering::Less` iff `limbs_denote(a) < limbs_denote(b)`.
pub law bignat_cmp_lt_sound(a: Seq<Nat>, b: Seq<Nat>)
    requires bignat_wf(a) && bignat_wf(b)
    ensures (limbs_cmp(a, b) == Ordering::Less) <==> (limbs_denote(a) < limbs_denote(b))
{
    bignat_cmp_sound(a, b);
    match limbs_cmp(a, b) {
        Ordering::Less => { by crush }
        Ordering::Equal => {
            assert(limbs_denote(a) == limbs_denote(b));
            assert(!(limbs_denote(a) < limbs_denote(b)));
            by crush
        }
        Ordering::Greater => {
            assert(limbs_denote(b) < limbs_denote(a));
            assert(!(limbs_denote(a) < limbs_denote(b)));
            by crush
        }
    }
}

/// `limbs_eq(a, b)` decides mathematical equality on canonical `BigNat` limb sequences.
pub law bignat_eq_sound(a: Seq<Nat>, b: Seq<Nat>)
    requires bignat_wf(a) && bignat_wf(b)
    ensures limbs_eq(a, b) <==> (limbs_denote(a) == limbs_denote(b))
{
    bignat_cmp_eq_sound(a, b);
    by crush([limbs_eq])
}

/// Generic base-`r` carry-out bound: `ha < r && hb < r && carry <= 1 ==> (ha + hb + carry) / r <= 1`.
pub law nat_add_carry_div_le_one(ha: Nat, hb: Nat, carry: Nat, r: Nat)
    requires ha < r && hb < r && carry <= 1
    ensures (ha + hb + carry) / r <= 1
{
    assert(ha + 1 <= r);
    assert(ha + carry <= ha + 1);
    assert(ha + carry <= r);
    assert(hb + (ha + carry) <= hb + r);
    assert(hb + r < r + r);
    assert(hb + (ha + carry) < r + r);
    assert(ha + hb + carry == hb + (ha + carry));
    assert(0 <= ha);
    assert(0 < r);
    nat_double(r);
    assert(r * 2 == 2 * r);
    assert(r + r == r * 2);
    assert(ha + hb + carry < r * 2);
    assert((ha + hb + carry) / r < 2);
    if (ha + hb + carry) / r <= 1 {
        by crush
    } else {
        assert(2 <= (ha + hb + carry) / r);
        assert(!((ha + hb + carry) / r < 2));
        by crush
    }
}

/// Carry propagation soundness on a single bounded limb sequence (`carry <= 1`).
pub law limbs_add_carry_one_sound(b: Seq<Nat>, carry: Nat)
    requires limbs_bounded(b) && carry <= 1
    ensures limbs_denote(limbs_add_carry_one(b, carry)) == carry + limbs_denote(b)
        && limbs_bounded(limbs_add_carry_one(b, carry))
    decreases b.len()
{
    if b.len() == 0 {
        limbs_denote_empty();
        if carry == 0 {
            by crush([limbs_add_carry_one, limbs_bounded])
        } else {
            limbs_denote_single(carry);
            by crush([limbs_add_carry_one, limbs_bounded])
        }
    } else {
        let hb: Nat = b.index_at(0);
        let tb: Seq<Nat> = b.subrange(1, b.len());
        let sum: Nat = hb + carry;
        let c2: Nat = sum / BIGNAT_RADIX;
        let lo: Nat = sum - BIGNAT_RADIX * c2;
        nat_rem_lt_and_eq(sum, BIGNAT_RADIX);
        assert(c2 <= 1) by {
            assert(0 < BIGNAT_RADIX);
            nat_add_carry_div_le_one(0, hb, carry, BIGNAT_RADIX);
            assert(hb + carry == 0 + hb + carry);
            assert((hb + carry) / BIGNAT_RADIX == (0 + hb + carry) / BIGNAT_RADIX);
            by crush
        };
        limbs_add_carry_one_sound(tb, c2);
        assert(limbs_add_carry_one(b, carry) == Seq::cons(lo, limbs_add_carry_one(tb, c2)));
        limbs_denote_cons(lo, limbs_add_carry_one(tb, c2));
        limbs_denote_cons(hb, tb);
        assert(lo + BIGNAT_RADIX * (c2 + limbs_denote(tb))
            == (lo + BIGNAT_RADIX * c2) + BIGNAT_RADIX * limbs_denote(tb));
        assert(lo + BIGNAT_RADIX * (c2 + limbs_denote(tb))
            == sum + BIGNAT_RADIX * limbs_denote(tb));
        by crush([limbs_bounded])
    }
}

/// Ripple-carry limb addition soundness (`carry <= 1`).
pub law limbs_add_carry_sound(a: Seq<Nat>, b: Seq<Nat>, carry: Nat)
    requires limbs_bounded(a) && limbs_bounded(b) && carry <= 1
    ensures limbs_denote(limbs_add_carry(a, b, carry)) == carry + limbs_denote(a) + limbs_denote(b)
        && limbs_bounded(limbs_add_carry(a, b, carry))
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        limbs_add_carry_one_sound(b, carry);
        by crush([limbs_add_carry])
    } else {
        if b.len() == 0 {
            limbs_denote_empty();
            limbs_add_carry_one_sound(a, carry);
            assert(limbs_add_carry(a, b, carry) == limbs_add_carry_one(a, carry));
            by crush
        } else {
            let ha: Nat = a.index_at(0);
            let hb: Nat = b.index_at(0);
            let ta: Seq<Nat> = a.subrange(1, a.len());
            let tb: Seq<Nat> = b.subrange(1, b.len());
            let sum: Nat = ha + hb + carry;
            let c2: Nat = sum / BIGNAT_RADIX;
            let lo: Nat = sum - BIGNAT_RADIX * c2;
            nat_rem_lt_and_eq(sum, BIGNAT_RADIX);
            nat_add_carry_div_le_one(ha, hb, carry, BIGNAT_RADIX);
            assert(c2 <= 1);
            limbs_add_carry_sound(ta, tb, c2);
            assert(limbs_add_carry(a, b, carry) == Seq::cons(lo, limbs_add_carry(ta, tb, c2)));
            limbs_denote_cons(lo, limbs_add_carry(ta, tb, c2));
            limbs_denote_cons(ha, ta);
            limbs_denote_cons(hb, tb);
            assert(lo + BIGNAT_RADIX * (c2 + limbs_denote(ta) + limbs_denote(tb))
                == (lo + BIGNAT_RADIX * c2) + BIGNAT_RADIX * limbs_denote(ta) + BIGNAT_RADIX * limbs_denote(tb));
            assert(lo + BIGNAT_RADIX * (c2 + limbs_denote(ta) + limbs_denote(tb))
                == sum + BIGNAT_RADIX * limbs_denote(ta) + BIGNAT_RADIX * limbs_denote(tb));
            by crush([limbs_bounded])
        }
    }
}

/// `limbs_add(a, b)` computes exact `Nat` addition and preserves canonical well-formedness.
pub law bignat_add_sound(a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
    ensures limbs_denote(limbs_add(bignat_limbs(a), bignat_limbs(b))) == bignat_denote(a) + bignat_denote(b)
        && bignat_wf(limbs_add(bignat_limbs(a), bignat_limbs(b)))
{
    limbs_add_carry_sound(bignat_limbs(a), bignat_limbs(b), 0);
    trim_limbs_denote(limbs_add_carry(bignat_limbs(a), bignat_limbs(b), 0));
    trim_limbs_wf(limbs_add_carry(bignat_limbs(a), bignat_limbs(b), 0));
    by crush([limbs_add, bignat_denote, bignat_wf])
}

/// Tail borrow bound (no borrow): `ha < R && ha + R * ta_d >= (hb + R * tb_d) + borrow ==> tb_d <= ta_d`.
pub law sub_tail_ge(ha: Nat, ta_d: Nat, hb: Nat, tb_d: Nat, borrow: Nat)
    requires ha < BIGNAT_RADIX && ha + BIGNAT_RADIX * ta_d >= (hb + BIGNAT_RADIX * tb_d) + borrow
    ensures tb_d <= ta_d
{
    if ta_d < tb_d {
        radix_step_lt(ha, ta_d, tb_d);
        assert(BIGNAT_RADIX * tb_d <= hb + BIGNAT_RADIX * tb_d);
        assert(hb + BIGNAT_RADIX * tb_d <= (hb + BIGNAT_RADIX * tb_d) + borrow);
        assert(BIGNAT_RADIX * tb_d <= (hb + BIGNAT_RADIX * tb_d) + borrow);
        assert(ha + BIGNAT_RADIX * ta_d < (hb + BIGNAT_RADIX * tb_d) + borrow);
        assert(!(ha + BIGNAT_RADIX * ta_d < (hb + BIGNAT_RADIX * tb_d) + borrow));
        by crush
    } else {
        by crush
    }
}

/// Tail borrow bound (with borrow): `ha < hb + borrow && ha + R * ta_d >= (hb + R * tb_d) + borrow ==> tb_d + 1 <= ta_d`.
pub law sub_tail_ge_succ(ha: Nat, ta_d: Nat, hb: Nat, tb_d: Nat, borrow: Nat)
    requires ha < hb + borrow && ha + BIGNAT_RADIX * ta_d >= (hb + BIGNAT_RADIX * tb_d) + borrow
    ensures tb_d + 1 <= ta_d
{
    if ta_d <= tb_d {
        assert(BIGNAT_RADIX * ta_d <= BIGNAT_RADIX * tb_d);
        assert(ha + BIGNAT_RADIX * ta_d < (hb + borrow) + BIGNAT_RADIX * ta_d);
        assert((hb + borrow) + BIGNAT_RADIX * ta_d <= (hb + borrow) + BIGNAT_RADIX * tb_d);
        assert(ha + BIGNAT_RADIX * ta_d < (hb + borrow) + BIGNAT_RADIX * tb_d);
        assert((hb + BIGNAT_RADIX * tb_d) + borrow == (hb + borrow) + BIGNAT_RADIX * tb_d);
        assert(ha + BIGNAT_RADIX * ta_d < (hb + BIGNAT_RADIX * tb_d) + borrow);
        assert(!(ha + BIGNAT_RADIX * ta_d < (hb + BIGNAT_RADIX * tb_d) + borrow));
        by crush
    } else {
        by crush
    }
}

/// Arithmetic step for subtraction without borrow.
pub law sub_step_no_borrow(ha: Nat, ta_d: Nat, hb: Nat, tb_d: Nat, borrow: Nat, ds: Nat)
    requires ha >= hb + borrow && ds + tb_d + 0 == ta_d
    ensures (((ha - (hb + borrow)) + BIGNAT_RADIX * ds) + (hb + BIGNAT_RADIX * tb_d)) + borrow
        == ha + BIGNAT_RADIX * ta_d
{
    assert((ha - (hb + borrow)) + (hb + borrow) == ha);
    assert((((ha - (hb + borrow)) + BIGNAT_RADIX * ds) + (hb + BIGNAT_RADIX * tb_d)) + borrow
        == ((ha - (hb + borrow)) + (hb + borrow)) + BIGNAT_RADIX * (ds + tb_d + 0));
    by crush
}

/// Generic base-`r` single-sequence subtraction step with borrow.
pub law sub_step_with_borrow_one(ha: Nat, ta_d: Nat, borrow: Nat, ds: Nat, r: Nat)
    requires ha < borrow && 0 < r && borrow <= 1 && 1 + ds == ta_d
    ensures ((r + ha) - borrow) < r
        && (((r + ha) - borrow) + r * ds) + borrow == ha + r * ta_d
{
    assert(borrow <= r);
    assert(borrow <= r + ha);
    assert(r + ha < r + borrow);
    assert((r + ha) - borrow < r);
    assert(((r + ha) - borrow) + borrow == r + ha);
    assert((((r + ha) - borrow) + r * ds) + borrow == (((r + ha) - borrow) + borrow) + r * ds);
    assert((r + ha) + r * ds == ha + r * (1 + ds));
    assert((((r + ha) - borrow) + r * ds) + borrow == ha + r * (1 + ds));
    by crush
}

/// Generic base-`r` arithmetic step for subtraction with borrow.
pub law sub_step_with_borrow(ha: Nat, ta_d: Nat, hb: Nat, tb_d: Nat, borrow: Nat, ds: Nat, r: Nat)
    requires ha < hb + borrow && hb < r && borrow <= 1 && 1 + ds + tb_d == ta_d
    ensures ((r + ha) - (hb + borrow)) < r
        && ((((r + ha) - (hb + borrow)) + r * ds) + (hb + r * tb_d)) + borrow
            == ha + r * ta_d
{
    assert(hb + 1 <= r);
    assert(hb + borrow <= hb + 1);
    assert(hb + borrow <= r);
    assert(hb + borrow <= r + ha);
    assert(r + ha < r + (hb + borrow));
    assert((r + ha) - (hb + borrow) < r);
    assert(((r + ha) - (hb + borrow)) + (hb + borrow) == r + ha);
    assert(((((r + ha) - (hb + borrow)) + r * ds) + (hb + r * tb_d)) + borrow
        == (((r + ha) - (hb + borrow)) + (hb + borrow)) + r * ds + r * tb_d);
    assert((r + ha) + r * ds + r * tb_d == ha + r * (1 + ds + tb_d));
    assert(((((r + ha) - (hb + borrow)) + r * ds) + (hb + r * tb_d)) + borrow
        == ha + r * (1 + ds + tb_d));
    by crush
}

/// Single-sequence borrow propagation soundness (`borrow <= 1`, `denote(a) >= borrow`).
pub law limbs_sub_borrow_one_sound(a: Seq<Nat>, borrow: Nat)
    requires limbs_bounded(a) && borrow <= 1 && limbs_denote(a) >= borrow
    ensures limbs_denote(limbs_sub_borrow_one(a, borrow)) + borrow == limbs_denote(a)
        && limbs_bounded(limbs_sub_borrow_one(a, borrow))
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        assert(borrow <= 0);
        assert(borrow == 0);
        assert(limbs_sub_borrow_one(a, borrow) == Seq::empty());
        by crush([limbs_bounded])
    } else {
        let ha: Nat = a.index_at(0);
        let ta: Seq<Nat> = a.subrange(1, a.len());
        limbs_denote_cons(ha, ta);
        assert(ha + BIGNAT_RADIX * limbs_denote(ta) == limbs_denote(a));
        if ha >= borrow {
            limbs_sub_borrow_one_sound(ta, 0);
            let d: Nat = ha - borrow;
            assert(limbs_sub_borrow_one(a, borrow) == Seq::cons(d, limbs_sub_borrow_one(ta, 0)));
            limbs_denote_cons(d, limbs_sub_borrow_one(ta, 0));
            let ds: Nat = limbs_denote(limbs_sub_borrow_one(ta, 0));
            assert(ds == limbs_denote(ta));
            assert((ha - borrow) + borrow == ha);
            assert(((ha - borrow) + BIGNAT_RADIX * ds) + borrow == ((ha - borrow) + borrow) + BIGNAT_RADIX * ds);
            assert(ha - borrow <= ha);
            assert(ha - borrow < BIGNAT_RADIX);
            by crush([limbs_bounded])
        } else {
            assert(0 + borrow == borrow);
            assert(ha < 0 + borrow);
            assert(ha + BIGNAT_RADIX * limbs_denote(ta) >= (0 + BIGNAT_RADIX * 0) + borrow);
            sub_tail_ge_succ(ha, limbs_denote(ta), 0, 0, borrow);
            assert(1 <= limbs_denote(ta));
            limbs_sub_borrow_one_sound(ta, 1);
            let d: Nat = (BIGNAT_RADIX + ha).saturating_sub(borrow);
            assert(limbs_sub_borrow_one(a, borrow) == Seq::cons(d, limbs_sub_borrow_one(ta, 1)));
            limbs_denote_cons(d, limbs_sub_borrow_one(ta, 1));
            let ds: Nat = limbs_denote(limbs_sub_borrow_one(ta, 1));
            assert(1 + ds == ds + 1);
            assert(1 + ds == limbs_denote(ta));
            assert(0 < BIGNAT_RADIX);
            sub_step_with_borrow_one(ha, limbs_denote(ta), borrow, ds, BIGNAT_RADIX);
            by crush([limbs_bounded])
        }
    }
}

/// Ripple-borrow subtraction soundness (`borrow <= 1`, `denote(a) >= denote(b) + borrow`).
pub law limbs_sub_borrow_sound(a: Seq<Nat>, b: Seq<Nat>, borrow: Nat)
    requires limbs_bounded(a) && limbs_bounded(b) && borrow <= 1 && limbs_denote(a) >= limbs_denote(b) + borrow
    ensures limbs_denote(limbs_sub_borrow(a, b, borrow)) + limbs_denote(b) + borrow == limbs_denote(a)
        && limbs_bounded(limbs_sub_borrow(a, b, borrow))
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        assert(limbs_denote(b) + borrow <= 0);
        assert(limbs_denote(b) + borrow == 0);
        assert((0 + limbs_denote(b)) + borrow == limbs_denote(b) + borrow);
        assert(limbs_sub_borrow(a, b, borrow) == Seq::empty());
        by crush([limbs_bounded])
    } else {
        if b.len() == 0 {
            limbs_denote_empty();
            assert(limbs_denote(a) >= borrow) by {
                assert(borrow <= 0 + borrow);
                assert(limbs_denote(Seq::empty()) + borrow == 0 + borrow);
                assert(0 + borrow <= limbs_denote(a));
                by crush
            };
            limbs_sub_borrow_one_sound(a, borrow);
            assert(limbs_sub_borrow(a, b, borrow) == limbs_sub_borrow_one(a, borrow));
            by crush
        } else {
            let ha: Nat = a.index_at(0);
            let ta: Seq<Nat> = a.subrange(1, a.len());
            limbs_denote_cons(ha, ta);
            assert(ha + BIGNAT_RADIX * limbs_denote(ta) == limbs_denote(a));
            let hb: Nat = b.index_at(0);
            let tb: Seq<Nat> = b.subrange(1, b.len());
            limbs_denote_cons(hb, tb);
            assert(hb + BIGNAT_RADIX * limbs_denote(tb) == limbs_denote(b));
            assert(ha + BIGNAT_RADIX * limbs_denote(ta) >= (hb + BIGNAT_RADIX * limbs_denote(tb)) + borrow);
            if ha >= hb + borrow {
                sub_tail_ge(ha, limbs_denote(ta), hb, limbs_denote(tb), borrow);
                limbs_sub_borrow_sound(ta, tb, 0);
                let d: Nat = ha - (hb + borrow);
                assert(limbs_sub_borrow(a, b, borrow) == Seq::cons(d, limbs_sub_borrow(ta, tb, 0)));
                limbs_denote_cons(d, limbs_sub_borrow(ta, tb, 0));
                sub_step_no_borrow(ha, limbs_denote(ta), hb, limbs_denote(tb), borrow, limbs_denote(limbs_sub_borrow(ta, tb, 0)));
                assert(ha - (hb + borrow) <= ha);
                assert(ha - (hb + borrow) < BIGNAT_RADIX);
                by crush([limbs_bounded])
            } else {
                sub_tail_ge_succ(ha, limbs_denote(ta), hb, limbs_denote(tb), borrow);
                limbs_sub_borrow_sound(ta, tb, 1);
                let d: Nat = (BIGNAT_RADIX + ha).saturating_sub(hb + borrow);
                assert(limbs_sub_borrow(a, b, borrow) == Seq::cons(d, limbs_sub_borrow(ta, tb, 1)));
                limbs_denote_cons(d, limbs_sub_borrow(ta, tb, 1));
                assert(1 + limbs_denote(limbs_sub_borrow(ta, tb, 1)) + limbs_denote(tb)
                    == limbs_denote(limbs_sub_borrow(ta, tb, 1)) + limbs_denote(tb) + 1);
                assert(1 + limbs_denote(limbs_sub_borrow(ta, tb, 1)) + limbs_denote(tb) == limbs_denote(ta));
                sub_step_with_borrow(ha, limbs_denote(ta), hb, limbs_denote(tb), borrow, limbs_denote(limbs_sub_borrow(ta, tb, 1)), BIGNAT_RADIX);
                by crush([limbs_bounded])
            }
        }
    }
}

/// `limbs_sub(a, b)` computes `Nat` subtraction, truncated at zero, and preserves canonical
/// well-formedness.
pub law bignat_sub_sound(a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
    ensures limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)))
            == (if bignat_denote(a) <= bignat_denote(b) { 0 } else { bignat_denote(a) - bignat_denote(b) })
        && bignat_wf(limbs_sub(bignat_limbs(a), bignat_limbs(b)))
{
    if bignat_denote(a) <= bignat_denote(b) {
        limbs_denote_empty();
        assert(limbs_sub(bignat_limbs(a), bignat_limbs(b)) == Seq::empty()) by {
            by crush([limbs_sub, bignat_denote])
        };
        by crush([bignat_wf, limbs_bounded, limbs_no_trailing_zero])
    } else {
        limbs_sub_borrow_sound(bignat_limbs(a), bignat_limbs(b), 0);
        trim_limbs_denote(limbs_sub_borrow(bignat_limbs(a), bignat_limbs(b), 0));
        trim_limbs_wf(limbs_sub_borrow(bignat_limbs(a), bignat_limbs(b), 0));
        assert(limbs_sub(bignat_limbs(a), bignat_limbs(b))
            == trim_limbs_spec(limbs_sub_borrow(bignat_limbs(a), bignat_limbs(b), 0))) by {
            by crush([limbs_sub, bignat_denote])
        };
        let d_res: Nat = limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)));
        assert(d_res + bignat_denote(b) == bignat_denote(a));
        assert((d_res + bignat_denote(b)) - bignat_denote(b) == d_res);
        assert(bignat_denote(a) - bignat_denote(b) == (d_res + bignat_denote(b)) - bignat_denote(b));
        by crush([limbs_sub, bignat_denote, bignat_wf])
    }
}

/// Generic base-`r` single-limb product carry bound: `ha < r && m < r && carry < r ==> (ha * m + carry) / r < r`.
pub law nat_mul_carry_bound(ha: Nat, m: Nat, carry: Nat, r: Nat)
    requires ha < r && m < r && carry < r
    ensures (ha * m + carry) / r < r
{
    assert(m <= r);
    assert(ha * m <= ha * r);
    assert(ha * m + carry < ha * m + r);
    assert(ha * m + r <= ha * r + r);
    assert(ha + 1 <= r);
    assert((ha + 1) * r <= r * r);
    assert(ha * r + r == (ha + 1) * r);
    assert(ha * r + r <= r * r);
    assert(ha * m + r <= r * r);
    assert(ha * m + carry < r * r);
    by crush
}

/// Single-limb multiplication with carry soundness (`m < BIGNAT_RADIX`, `carry < BIGNAT_RADIX`).
pub law limbs_mul_u32_carry_sound(a: Seq<Nat>, m: Nat, carry: Nat)
    requires limbs_bounded(a) && m < BIGNAT_RADIX && carry < BIGNAT_RADIX
    ensures limbs_denote(limbs_mul_u32_carry(a, m, carry)) == limbs_denote(a) * m + carry
        && limbs_bounded(limbs_mul_u32_carry(a, m, carry))
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        if carry == 0 {
            by crush([limbs_mul_u32_carry, limbs_bounded])
        } else {
            limbs_denote_single(carry);
            by crush([limbs_mul_u32_carry, limbs_bounded])
        }
    } else {
        let ha: Nat = a.index_at(0);
        let ta: Seq<Nat> = a.subrange(1, a.len());
        let prod: Nat = ha * m + carry;
        let c2: Nat = prod / BIGNAT_RADIX;
        let lo: Nat = prod - BIGNAT_RADIX * c2;
        nat_rem_lt_and_eq(prod, BIGNAT_RADIX);
        nat_mul_carry_bound(ha, m, carry, BIGNAT_RADIX);
        assert(c2 < BIGNAT_RADIX);
        limbs_mul_u32_carry_sound(ta, m, c2);
        assert(limbs_mul_u32_carry(a, m, carry) == Seq::cons(lo, limbs_mul_u32_carry(ta, m, c2)));
        limbs_denote_cons(ha, ta);
        limbs_denote_cons(lo, limbs_mul_u32_carry(ta, m, c2));
        assert(lo + BIGNAT_RADIX * (limbs_denote(ta) * m + c2)
            == (lo + BIGNAT_RADIX * c2) + BIGNAT_RADIX * limbs_denote(ta) * m);
        assert(prod + BIGNAT_RADIX * limbs_denote(ta) * m
            == (ha + BIGNAT_RADIX * limbs_denote(ta)) * m + carry);
        assert(lo + BIGNAT_RADIX * (limbs_denote(ta) * m + c2)
            == (ha + BIGNAT_RADIX * limbs_denote(ta)) * m + carry);
        by crush([limbs_mul_u32_carry, limbs_bounded])
    }
}

/// Single-limb multiplication soundness: `limbs_mul_u32(a, m)` denotes `bignat_denote(a) * m`
/// and preserves canonical well-formedness.
pub law bignat_mul_u32_sound(a: BigNat, m: Nat)
    requires bignat_wf(bignat_limbs(a)) && m < BIGNAT_RADIX
    ensures limbs_denote(limbs_mul_u32(bignat_limbs(a), m)) == bignat_denote(a) * m
        && bignat_wf(limbs_mul_u32(bignat_limbs(a), m))
{
    limbs_mul_u32_carry_sound(bignat_limbs(a), m, 0);
    trim_limbs_denote(limbs_mul_u32_carry(bignat_limbs(a), m, 0));
    trim_limbs_wf(limbs_mul_u32_carry(bignat_limbs(a), m, 0));
    by crush([limbs_mul_u32, bignat_denote, bignat_wf])
}

/// Raw schoolbook multiplication soundness on bounded limb sequences.
pub law limbs_mul_raw_sound(a: Seq<Nat>, b: Seq<Nat>)
    requires limbs_bounded(a) && limbs_bounded(b)
    ensures limbs_denote(limbs_mul_raw(a, b)) == limbs_denote(a) * limbs_denote(b)
        && limbs_bounded(limbs_mul_raw(a, b))
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        by crush([limbs_mul_raw, limbs_bounded])
    } else {
        let ha: Nat = a.index_at(0);
        let ta: Seq<Nat> = a.subrange(1, a.len());
        limbs_mul_raw_sound(ta, b);
        limbs_mul_u32_carry_sound(b, ha, 0);
        trim_limbs_denote(limbs_mul_u32_carry(b, ha, 0));
        trim_limbs_wf(limbs_mul_u32_carry(b, ha, 0));
        let lo_prod: Seq<Nat> = limbs_mul_u32(b, ha);
        let hi_prod: Seq<Nat> = Seq::cons(0, limbs_mul_raw(ta, b));
        assert(limbs_mul_raw(a, b) == trim_limbs_spec(limbs_add_carry(lo_prod, hi_prod, 0)));
        assert(limbs_bounded(lo_prod));
        assert(limbs_denote(lo_prod) == limbs_denote(b) * ha);
        limbs_denote_cons(ha, ta);
        limbs_denote_cons(0, limbs_mul_raw(ta, b));
        assert(limbs_denote(hi_prod) == BIGNAT_RADIX * (limbs_denote(ta) * limbs_denote(b)));
        assert(limbs_bounded(hi_prod));
        limbs_add_carry_sound(lo_prod, hi_prod, 0);
        trim_limbs_denote(limbs_add_carry(lo_prod, hi_prod, 0));
        trim_limbs_wf(limbs_add_carry(lo_prod, hi_prod, 0));
        assert(limbs_denote(trim_limbs_spec(limbs_add_carry(lo_prod, hi_prod, 0)))
            == limbs_denote(lo_prod) + limbs_denote(hi_prod));
        assert(limbs_denote(limbs_mul_raw(a, b))
            == limbs_denote(b) * ha + BIGNAT_RADIX * (limbs_denote(ta) * limbs_denote(b)));
        by crush([limbs_bounded, bignat_wf])
    }
}

/// Schoolbook multiplication soundness: `limbs_mul(a, b)` computes exact `Nat` product
/// and preserves canonical well-formedness.
pub law bignat_mul_sound(a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
    ensures limbs_denote(limbs_mul(bignat_limbs(a), bignat_limbs(b))) == bignat_denote(a) * bignat_denote(b)
        && bignat_wf(limbs_mul(bignat_limbs(a), bignat_limbs(b)))
{
    limbs_mul_raw_sound(bignat_limbs(a), bignat_limbs(b));
    trim_limbs_denote(limbs_mul_raw(bignat_limbs(a), bignat_limbs(b)));
    trim_limbs_wf(limbs_mul_raw(bignat_limbs(a), bignat_limbs(b)));
    by crush([limbs_mul, bignat_denote, bignat_wf])
}

/// Whole-word left shift soundness: prepending `w` zero limbs multiplies by `2^(32 * w)`.
pub law limbs_shl_words_sound(a: Seq<Nat>, w: Nat)
    requires limbs_bounded(a)
    ensures limbs_denote(limbs_shl_words(a, w)) == limbs_denote(a) * pow2(32 * w)
        && limbs_bounded(limbs_shl_words(a, w))
    decreases w
{
    if w == 0 {
        by crush([limbs_shl_words, pow2])
    } else {
        limbs_shl_words_sound(a, w - 1);
        limbs_denote_cons(0, limbs_shl_words(a, w - 1));
        pow2_mul_32_succ(w - 1);
        assert(pow2(32 * w) == BIGNAT_RADIX * pow2(32 * (w - 1)));
        by crush([limbs_shl_words, limbs_bounded])
    }
}

/// Left bit-shift soundness for every shift:
/// `limbs_denote(limbs_shl(a, shift)) == bignat_denote(a) * pow2(bignat_denote(shift))`.
/// `BigNat::shl` returns this wherever it returns a value: it refuses some shifts (past
/// `MAX_SHIFT_BITS`, or a result past `MAX_NAT_LIMBS`) of a nonzero `a`, none of zero.
pub(crate) law bignat_shl_sound(a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
    ensures limbs_denote(limbs_shl(bignat_limbs(a), bignat_denote(shift)))
            == bignat_denote(a) * pow2(bignat_denote(shift))
        && bignat_wf(limbs_shl(bignat_limbs(a), bignat_denote(shift)))
{
    let k: Nat = bignat_denote(shift);
    let words: Nat = k / 32;
    let bits: Nat = k - 32 * words;
    nat_rem_lt_and_eq(k, 32);
    pow2_lt_radix(bits);
    bignat_mul_u32_sound(a, pow2(bits));
    limbs_shl_words_sound(limbs_mul_u32(bignat_limbs(a), pow2(bits)), words);
    trim_limbs_denote(limbs_shl_words(limbs_mul_u32(bignat_limbs(a), pow2(bits)), words));
    trim_limbs_wf(limbs_shl_words(limbs_mul_u32(bignat_limbs(a), pow2(bits)), words));
    pow2_add(bits, 32 * words);
    assert(pow2(bits + 32 * words) == pow2(k));
    assert(pow2(k) == pow2(bits) * pow2(32 * words));
    assert(limbs_denote(limbs_shl(bignat_limbs(a), k))
        == (bignat_denote(a) * pow2(bits)) * pow2(32 * words));
    by crush([limbs_shl, bignat_denote, bignat_wf])
}

/// Division by `1` is the identity (`x / 1 == x`).
pub law nat_div_one(x: Nat)
    ensures x / 1 == x
{
    assert(x / 1 <= x);
    assert(x < 1 * ((x / 1) + 1));
    assert((x / 1) + 1 == 1 * ((x / 1) + 1));
    assert(x < (x / 1) + 1);
    if x <= x / 1 {
        by crush
    } else {
        assert((x / 1) + 1 <= x);
        assert(!(x < (x / 1) + 1));
        by crush
    }
}

/// General quotient-addition law: `(x + d * q) / d == x / d + q` for any `0 < d`.
pub law nat_div_add_mul_general(x: Nat, d: Nat, q: Nat)
    requires 0 < d
    ensures (x + d * q) / d == x / d + q
{
    nat_rem_lt_and_eq(x, d);
    let r: Nat = x - d * (x / d);
    assert(r < d);
    assert(r + d * (x / d) == x);
    assert(d * (x / d) + d * q == d * (x / d + q));
    assert(x + d * q == (r + d * (x / d)) + d * q);
    assert((r + d * (x / d)) + d * q == r + (d * (x / d) + d * q));
    assert(r + (d * (x / d) + d * q) == r + d * (x / d + q));
    assert(x + d * q == r + d * (x / d + q));
    assert((r + d * (x / d + q)) / d == x / d + q);
    assert((x + d * q) / d == (r + d * (x / d + q)) / d);
    by crush
}

/// Whole-word right shift soundness: dropping `w` low limbs divides by `2^(32 * w)`.
pub law limbs_drop_words_sound(a: Seq<Nat>, w: Nat)
    requires limbs_bounded(a)
    ensures limbs_denote(limbs_drop_words(a, w)) == limbs_denote(a) / pow2(32 * w)
        && limbs_bounded(limbs_drop_words(a, w))
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        pow2_positive(32 * w);
        assert(0 / pow2(32 * w) == 0);
        assert(limbs_drop_words(a, w) == Seq::empty());
        by crush([limbs_bounded])
    } else {
        if w == 0 {
            assert(limbs_drop_words(a, w) == a);
            nat_div_one(limbs_denote(a));
            by crush([pow2])
        } else {
            let lo: Nat = a.index_at(0);
            let tail: Seq<Nat> = a.subrange(1, a.len());
            limbs_drop_words_sound(tail, w - 1);
            limbs_denote_cons(lo, tail);
            pow2_mul_32_succ(w - 1);
            assert(pow2(32 * w) == BIGNAT_RADIX * pow2(32 * (w - 1)));
            assert(((lo + BIGNAT_RADIX * limbs_denote(tail)) / BIGNAT_RADIX) / pow2(32 * (w - 1))
                == (lo + BIGNAT_RADIX * limbs_denote(tail)) / (BIGNAT_RADIX * pow2(32 * (w - 1))));
            assert((lo + BIGNAT_RADIX * limbs_denote(tail)) / BIGNAT_RADIX == limbs_denote(tail));
            assert(((lo + BIGNAT_RADIX * limbs_denote(tail)) / BIGNAT_RADIX) / pow2(32 * (w - 1))
                == limbs_denote(tail) / pow2(32 * (w - 1)));
            assert(limbs_denote(tail) / pow2(32 * (w - 1))
                == (lo + BIGNAT_RADIX * limbs_denote(tail)) / (BIGNAT_RADIX * pow2(32 * (w - 1))));
            assert(limbs_denote(a) / pow2(32 * w)
                == (lo + BIGNAT_RADIX * limbs_denote(tail)) / (BIGNAT_RADIX * pow2(32 * (w - 1))));
            assert(limbs_drop_words(a, w) == limbs_drop_words(tail, w - 1));
            by crush([limbs_bounded])
        }
    }
}

/// Pure `Nat` arithmetic step for sub-word right shift (`d * q_rad == BIGNAT_RADIX`).
pub law shr_bits_step_arith(lo: Nat, r0: Nat, rtail_d: Nat, d: Nat, q_rad: Nat)
    requires 0 < d && 0 < q_rad && d * q_rad == BIGNAT_RADIX && lo < BIGNAT_RADIX
    ensures ((lo / d) + (r0 - d * (r0 / d)) * q_rad) < BIGNAT_RADIX
        && ((lo / d) + (r0 - d * (r0 / d)) * q_rad) + BIGNAT_RADIX * ((r0 + BIGNAT_RADIX * rtail_d) / d)
            == (lo + BIGNAT_RADIX * (r0 + BIGNAT_RADIX * rtail_d)) / d
{
    let r0_q: Nat = r0 / d;
    let r0_rem: Nat = r0 - d * r0_q;
    let out_lo: Nat = (lo / d) + r0_rem * q_rad;
    let rest_d: Nat = r0 + BIGNAT_RADIX * rtail_d;
    nat_rem_lt_and_eq(r0, d);
    assert(r0_rem < d);
    assert(r0_rem + d * r0_q == r0);
    assert(out_lo < BIGNAT_RADIX) by {
        assert(r0_rem + 1 <= d);
        assert((r0_rem + 1) * q_rad <= d * q_rad);
        assert(lo < d * q_rad);
        assert(lo / d < q_rad);
        assert((lo / d) + r0_rem * q_rad < q_rad + r0_rem * q_rad);
        assert(q_rad + r0_rem * q_rad == (r0_rem + 1) * q_rad);
        assert(out_lo < (r0_rem + 1) * q_rad);
        assert((r0_rem + 1) * q_rad <= BIGNAT_RADIX);
        by crush
    };
    assert((lo + BIGNAT_RADIX * rest_d) / d == (lo / d) + q_rad * rest_d) by {
        assert(BIGNAT_RADIX * rest_d == (d * q_rad) * rest_d);
        assert((d * q_rad) * rest_d == d * (q_rad * rest_d));
        assert(BIGNAT_RADIX * rest_d == d * (q_rad * rest_d));
        assert(lo + BIGNAT_RADIX * rest_d == lo + d * (q_rad * rest_d));
        nat_div_add_mul_general(lo, d, q_rad * rest_d);
        by crush
    };
    assert(rest_d / d == r0_q + q_rad * rtail_d) by {
        assert(BIGNAT_RADIX * rtail_d == (d * q_rad) * rtail_d);
        assert((d * q_rad) * rtail_d == d * (q_rad * rtail_d));
        assert(BIGNAT_RADIX * rtail_d == d * (q_rad * rtail_d));
        assert(r0 + BIGNAT_RADIX * rtail_d == r0 + d * (q_rad * rtail_d));
        nat_div_add_mul_general(r0, d, q_rad * rtail_d);
        by crush
    };
    assert(out_lo + BIGNAT_RADIX * (r0_q + q_rad * rtail_d) == (lo / d) + q_rad * rest_d) by {
        assert(BIGNAT_RADIX * (r0_q + q_rad * rtail_d)
            == BIGNAT_RADIX * r0_q + BIGNAT_RADIX * (q_rad * rtail_d));
        assert(BIGNAT_RADIX * r0_q == (d * q_rad) * r0_q);
        assert((d * q_rad) * r0_q == (d * r0_q) * q_rad);
        assert(BIGNAT_RADIX * r0_q == (d * r0_q) * q_rad);
        assert(BIGNAT_RADIX * (q_rad * rtail_d) == q_rad * (BIGNAT_RADIX * rtail_d));
        assert(r0_rem * q_rad + (d * r0_q) * q_rad == (r0_rem + d * r0_q) * q_rad);
        assert((r0_rem + d * r0_q) * q_rad == r0 * q_rad);
        assert(r0 * q_rad + q_rad * (BIGNAT_RADIX * rtail_d)
            == q_rad * (r0 + BIGNAT_RADIX * rtail_d));
        assert(r0_rem * q_rad + BIGNAT_RADIX * (r0_q + q_rad * rtail_d)
            == (r0_rem * q_rad + (d * r0_q) * q_rad) + q_rad * (BIGNAT_RADIX * rtail_d));
        assert(r0_rem * q_rad + BIGNAT_RADIX * (r0_q + q_rad * rtail_d) == q_rad * rest_d);
        assert(out_lo + BIGNAT_RADIX * (r0_q + q_rad * rtail_d)
            == (lo / d) + (r0_rem * q_rad + BIGNAT_RADIX * (r0_q + q_rad * rtail_d)));
        by crush
    };
    by crush
}

/// Sub-word right shift soundness for `bits < 32`:
/// `limbs_denote(limbs_shr_bits(a, bits)) == limbs_denote(a) / pow2(bits)` and `limbs_bounded`.
pub law limbs_shr_bits_sound(a: Seq<Nat>, bits: Nat)
    requires limbs_bounded(a) && bits < 32
    ensures limbs_denote(limbs_shr_bits(a, bits)) == limbs_denote(a) / pow2(bits)
        && limbs_bounded(limbs_shr_bits(a, bits))
    decreases a.len()
{
    if a.len() == 0 {
        limbs_denote_empty();
        pow2_positive(bits);
        assert(0 / pow2(bits) == 0);
        by crush([limbs_shr_bits, limbs_bounded])
    } else {
        let lo: Nat = a.index_at(0);
        let rest: Seq<Nat> = a.subrange(1, a.len());
        limbs_shr_bits_sound(rest, bits);
        if rest.len() == 0 {
            let d: Nat = pow2(bits);
            pow2_positive(bits);
            limbs_denote_single(lo);
            let q: Nat = lo / d;
            assert(limbs_shr_bits(a, bits) == Seq::singleton(q));
            limbs_denote_single(q);
            assert(limbs_denote(a) == lo);
            assert(limbs_denote(a) / d == lo / d);
            assert(1 <= d);
            assert((lo / d) * 1 <= (lo / d) * d);
            assert((lo / d) * d <= lo);
            assert(lo / d == (lo / d) * 1);
            assert(lo / d <= lo);
            assert(lo / d < BIGNAT_RADIX);
            by crush([limbs_bounded])
        } else {
            let r0: Nat = rest.index_at(0);
            let rtail: Seq<Nat> = rest.subrange(1, rest.len());
            let d: Nat = pow2(bits);
            let q_rad: Nat = pow2(32 - bits);
            pow2_positive(bits);
            pow2_positive(32 - bits);
            pow2_split_radix(bits);
            let r0_q: Nat = r0 / d;
            let r0_rem: Nat = r0 - d * r0_q;
            let out_lo: Nat = (lo / d) + r0_rem * q_rad;
            limbs_denote_cons(lo, rest);
            limbs_denote_cons(r0, rtail);
            assert(limbs_shr_bits(a, bits) == Seq::cons(out_lo, limbs_shr_bits(rest, bits)));
            limbs_denote_cons(out_lo, limbs_shr_bits(rest, bits));
            shr_bits_step_arith(lo, r0, limbs_denote(rtail), d, q_rad);
            assert(limbs_denote(limbs_shr_bits(a, bits))
                == out_lo + BIGNAT_RADIX * (limbs_denote(rest) / d));
            assert(limbs_denote(a) == lo + BIGNAT_RADIX * (r0 + BIGNAT_RADIX * limbs_denote(rtail)));
            assert(limbs_denote(a) / d == (lo + BIGNAT_RADIX * (r0 + BIGNAT_RADIX * limbs_denote(rtail))) / d);
            by crush([limbs_bounded])
        }
    }
}

/// Right bit-shift soundness for arbitrary `shift: BigNat` (including shifts `>= 65536` and `>= 2^64`):
/// `limbs_denote(limbs_shr(a, shift)) == bignat_denote(a) / pow2(bignat_denote(shift))`.
pub law bignat_shr_sound(a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
    ensures limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
            == bignat_denote(a) / pow2(bignat_denote(shift))
        && bignat_wf(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
{
    let k: Nat = bignat_denote(shift);
    let words: Nat = k / 32;
    let bits: Nat = k - 32 * words;
    nat_rem_lt_and_eq(k, 32);
    limbs_drop_words_sound(bignat_limbs(a), words);
    limbs_shr_bits_sound(limbs_drop_words(bignat_limbs(a), words), bits);
    trim_limbs_denote(limbs_shr_bits(limbs_drop_words(bignat_limbs(a), words), bits));
    trim_limbs_wf(limbs_shr_bits(limbs_drop_words(bignat_limbs(a), words), bits));
    pow2_add(32 * words, bits);
    assert(32 * words + bits == k);
    assert(pow2(32 * words + bits) == pow2(k));
    assert(pow2(k) == pow2(32 * words) * pow2(bits));
    assert((bignat_denote(a) / pow2(32 * words)) / pow2(bits)
        == bignat_denote(a) / (pow2(32 * words) * pow2(bits)));
    assert(limbs_denote(limbs_shr(bignat_limbs(a), k))
        == (bignat_denote(a) / pow2(32 * words)) / pow2(bits));
    by crush([limbs_shr, bignat_denote, bignat_wf])
}

/// Explicit large-shift specialization covering `shift >= 65536` (`shift_right_gt_65536`):
/// `limbs_shr` remains exact without clamping and yields zero (`len == 0`) whenever `shift >= 32 * a.limbs.len()`.
pub law bignat_shr_gt_65536_sound(a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
    requires bignat_denote(shift) >= 65536
    ensures limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
            == bignat_denote(a) / pow2(bignat_denote(shift))
        && bignat_wf(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
        && (bignat_denote(shift) >= 32 * bignat_limbs(a).len()
            ==> limbs_shr(bignat_limbs(a), bignat_denote(shift)).len() == 0)
{
    bignat_shr_sound(a, shift);
    limbs_denote_zero_iff(limbs_shr(bignat_limbs(a), bignat_denote(shift)));
    limbs_denote_bound(bignat_limbs(a));
    pow2_eq_nat_pow(32 * bignat_limbs(a).len());
    pow2_eq_nat_pow(bignat_denote(shift));
    if bignat_denote(shift) >= 32 * bignat_limbs(a).len() {
        pow2_le_mono(32 * bignat_limbs(a).len(), bignat_denote(shift));
        assert(bignat_denote(a) < pow2(bignat_denote(shift)));
        assert(bignat_denote(a) / pow2(bignat_denote(shift)) == 0);
        by crush([bignat_denote, bignat_wf])
    } else {
        by crush([bignat_denote, bignat_wf])
    }
}

// ---- Direct Executable-to-Spec Bridge Laws (Chaining Pass-2b `fn__ensures` Contracts) ---------------

/// `limbs_to_nat` commutes with taking a prefix `subrange(0, n)`.
pub law limbs_to_nat_prefix(s: Seq<u32>, n: Nat)
    ensures limbs_to_nat(s.subrange(0, n)) == limbs_to_nat(s).subrange(0, n)
    decreases n
{
    if n == 0 {
        by crush([limbs_to_nat])
    } else if s.len() == 0 {
        by crush([limbs_to_nat])
    } else {
        let tail: Seq<u32> = s.subrange(1, s.len());
        limbs_to_nat_prefix(tail, n - 1);
        by crush([limbs_to_nat])
    }
}

/// If every limb in `s` is `0`, `trim_limbs_spec(s) == Seq::empty()`.
pub law trim_limbs_spec_all_zero(s: Seq<Nat>)
    requires forall k: Nat { k < s.len() ==> s.index_at(k) == 0 }
    ensures trim_limbs_spec(s) == Seq::empty()
    decreases s.len()
{
    if s.len() == 0 {
        by crush([trim_limbs_spec])
    } else {
        let lo: Nat = s.index_at(0);
        let tail: Seq<Nat> = s.subrange(1, s.len());
        assert(lo == 0);
        assert(forall k: Nat { k < tail.len() ==> tail.index_at(k) == 0 }) by {
            // Index shift `k -> k + 1`.
            by crush
        };
        trim_limbs_spec_all_zero(tail);
        assert(trim_limbs_spec(tail) == Seq::empty());
        by crush([trim_limbs_spec])
    }
}

/// Prefix `s.subrange(0, m)` has length `m` whenever `m <= s.len()`.
pub law seq_prefix_len(s: Seq<Nat>, m: Nat)
    requires m <= s.len()
    ensures s.subrange(0, m).len() == m
    decreases m
{
    if m == 0 {
        by crush
    } else if s.len() == 0 {
        by crush
    } else {
        let tail: Seq<Nat> = s.subrange(1, s.len());
        seq_prefix_len(tail, m - 1);
        by crush
    }
}

/// Indexing `Seq::cons(h, tl)` at any `m > 0` equals `tl.index_at(m - 1)`.
pub law seq_cons_index_pos(h: Nat, tl: Seq<Nat>, m: Nat)
    requires m > 0
    ensures Seq::cons(h, tl).index_at(m) == tl.index_at(m - 1)
{
    if m == 0 { by crush } else { by crush }
}

/// Tail non-zero helper for `trim_limbs_spec_eq_of_cut`.
pub law seq_cons_tail_nz(h: Nat, tl: Seq<Nat>, m: Nat)
    requires m > 0 && Seq::cons(h, tl).index_at(m) != 0
    ensures tl.index_at(m - 1) != 0
{
    seq_cons_index_pos(h, tl, m);
    if tl.index_at(m - 1) == 0 {
        assert(Seq::cons(h, tl).index_at(m) == 0);
        by crush
    } else {
        by crush
    }
}

/// Shifting a strict-suffix-zero quantifier from `Seq::cons(h, tl)` at `m + 1` to `tl` at `m`.
pub law tail_zeros_gt_of_cons(h: Nat, tl: Seq<Nat>, m: Nat)
    requires forall k: Nat { m + 1 < k && k < Seq::cons(h, tl).len() ==> Seq::cons(h, tl).index_at(k) == 0 }
    ensures forall k: Nat { m < k && k < tl.len() ==> tl.index_at(k) == 0 }
    by crush;

/// Non-empty cut: if `m < s.len()`, `s[m] != 0`, and all limbs above `m` are `0`, then
/// `s.subrange(0, m + 1) == trim_limbs_spec(s)`.
pub law trim_limbs_spec_eq_of_cut_pos(s: Seq<Nat>, m: Nat)
    requires m < s.len()
    requires s.index_at(m) != 0
    requires forall k: Nat { m < k && k < s.len() ==> s.index_at(k) == 0 }
    ensures s.subrange(0, m + 1) == trim_limbs_spec(s)
    decreases s.len()
{
    if s.len() == 0 {
        by crush
    } else if m == 0 {
        let lo: Nat = s.index_at(0);
        let tail: Seq<Nat> = s.subrange(1, s.len());
        assert(lo != 0);
        assert(forall k: Nat { k < tail.len() ==> tail.index_at(k) == 0 }) by {
            by crush
        };
        trim_limbs_spec_all_zero(tail);
        let r: Seq<Nat> = trim_limbs_spec(tail);
        assert(r == Seq::empty());
        assert(!(r.len() == 0 && lo == 0));
        assert(trim_limbs_spec(s) == Seq::cons(lo, r));
        by crush([trim_limbs_spec])
    } else {
        let lo: Nat = s.index_at(0);
        let tail: Seq<Nat> = s.subrange(1, s.len());
        let p: Nat = m - 1;
        assert(p < tail.len());
        assert(tail.index_at(p) != 0);
        tail_zeros_gt_of_cons(lo, tail, p);
        trim_limbs_spec_eq_of_cut_pos(tail, p);
        let r: Seq<Nat> = trim_limbs_spec(tail);
        assert(r == tail.subrange(0, p + 1));
        seq_prefix_len(tail, p + 1);
        assert(r.len() == p + 1);
        assert(r.len() != 0);
        assert(!(r.len() == 0 && lo == 0));
        assert(trim_limbs_spec(s) == Seq::cons(lo, r));
        by crush([trim_limbs_spec])
    }
}

/// Any cut `n <= s.len()` with all zeros at `k >= n` and `s[n - 1] != 0` when `n > 0` equals `trim_limbs_spec(s)`.
pub law trim_limbs_spec_eq_of_cut(s: Seq<Nat>, n: Nat)
    requires n <= s.len()
    requires forall k: Nat { n <= k && k < s.len() ==> s.index_at(k) == 0 }
    requires n > 0 ==> s.index_at(n - 1) != 0
    ensures s.subrange(0, n) == trim_limbs_spec(s)
{
    if n == 0 {
        assert(forall k: Nat { k < s.len() ==> s.index_at(k) == 0 });
        trim_limbs_spec_all_zero(s);
        by crush([trim_limbs_spec])
    } else {
        let m: Nat = n - 1;
        assert(n > 0);
        assert(m < s.len());
        assert(s.index_at(m) != 0);
        assert(forall k: Nat { m < k && k < s.len() ==> s.index_at(k) == 0 });
        trim_limbs_spec_eq_of_cut_pos(s, m);
        by crush
    }
}

/// Pointwise indexing agreement of `limbs_to_nat(s)` with `s`.
pub law limbs_to_nat_index(s: Seq<u32>, k: Nat)
    requires k < s.len()
    ensures limbs_to_nat(s).index_at(k) == (s.index_at(k) as Nat)
    decreases s.len()
{
    if s.len() == 0 {
        by crush
    } else if k == 0 {
        by crush([limbs_to_nat])
    } else {
        limbs_to_nat_index(s.subrange(1, s.len()), k - 1);
        by crush([limbs_to_nat])
    }
}

/// If every `u32` limb in `s` is `0`, `trim_limbs_spec(limbs_to_nat(s)) == Seq::empty()`.
pub law trim_limbs_spec_u32_all_zero(s: Seq<u32>)
    requires forall k: Nat { k < s.len() ==> (s.index_at(k) as Nat) == 0 }
    ensures trim_limbs_spec(limbs_to_nat(s)) == Seq::empty()
    decreases s.len()
{
    if s.len() == 0 {
        by crush([limbs_to_nat, trim_limbs_spec])
    } else {
        let tail: Seq<u32> = s.subrange(1, s.len());
        assert((s.index_at(0) as Nat) == 0);
        assert(forall k: Nat { k < tail.len() ==> (tail.index_at(k) as Nat) == 0 });
        trim_limbs_spec_u32_all_zero(tail);
        assert(trim_limbs_spec(limbs_to_nat(tail)) == Seq::empty());
        by crush([limbs_to_nat, trim_limbs_spec])
    }
}

/// Shifting a strict-suffix-zero quantifier on `Seq<u32>` from `Seq::cons(h, tl)` at `m + 1` to `tl` at `m`.
pub law tail_zeros_gt_u32_of_cons(h: u32, tl: Seq<u32>, m: Nat)
    requires forall k: Nat { m + 1 < k && k < Seq::cons(h, tl).len() ==> (Seq::cons(h, tl).index_at(k) as Nat) == 0 }
    ensures forall k: Nat { m < k && k < tl.len() ==> (tl.index_at(k) as Nat) == 0 }
    by crush;

/// Non-empty cut on `s: Seq<u32>`: if `m < s.len()`, `s[m] != 0`, and all limbs above `m` are `0`, then
/// `limbs_to_nat(s.subrange(0, m + 1)) == trim_limbs_spec(limbs_to_nat(s))`.
pub law trim_limbs_spec_u32_eq_of_cut_pos(s: Seq<u32>, m: Nat)
    requires m < s.len()
    requires (s.index_at(m) as Nat) != 0
    requires forall k: Nat { m < k && k < s.len() ==> (s.index_at(k) as Nat) == 0 }
    ensures limbs_to_nat(s.subrange(0, m + 1)) == trim_limbs_spec(limbs_to_nat(s))
    decreases s.len()
{
    if s.len() == 0 {
        by crush
    } else if m == 0 {
        let lo: Nat = s.index_at(0) as Nat;
        let tail: Seq<u32> = s.subrange(1, s.len());
        assert(lo != 0);
        assert(forall k: Nat { k < tail.len() ==> (tail.index_at(k) as Nat) == 0 });
        trim_limbs_spec_u32_all_zero(tail);
        let r: Seq<Nat> = trim_limbs_spec(limbs_to_nat(tail));
        assert(r == Seq::empty());
        assert(!(r.len() == 0 && lo == 0));
        assert(trim_limbs_spec(limbs_to_nat(s)) == Seq::cons(lo, r));
        by crush([limbs_to_nat, trim_limbs_spec])
    } else {
        let lo_u: u32 = s.index_at(0);
        let lo: Nat = lo_u as Nat;
        let tail: Seq<u32> = s.subrange(1, s.len());
        let p: Nat = m - 1;
        assert(p < tail.len());
        assert((tail.index_at(p) as Nat) != 0);
        tail_zeros_gt_u32_of_cons(lo_u, tail, p);
        trim_limbs_spec_u32_eq_of_cut_pos(tail, p);
        let r: Seq<Nat> = trim_limbs_spec(limbs_to_nat(tail));
        assert(r == limbs_to_nat(tail.subrange(0, p + 1)));
        limbs_to_nat_prefix(tail, p + 1);
        limbs_to_nat_len(tail);
        seq_prefix_len(limbs_to_nat(tail), p + 1);
        assert(r.len() == p + 1);
        assert(r.len() != 0);
        assert(!(r.len() == 0 && lo == 0));
        assert(trim_limbs_spec(limbs_to_nat(s)) == Seq::cons(lo, r));
        by crush([limbs_to_nat, trim_limbs_spec])
    }
}

/// Any cut `n <= s.len()` with all zeros at `k >= n` and `s[n - 1] != 0` when `n > 0` equals `trim_limbs_spec(limbs_to_nat(s))`.
pub law trim_limbs_spec_u32_eq_of_cut(s: Seq<u32>, n: Nat)
    requires n <= s.len()
    requires forall k: Nat { n <= k && k < s.len() ==> (s.index_at(k) as Nat) == 0 }
    requires n > 0 ==> (s.index_at(n - 1) as Nat) != 0
    ensures limbs_to_nat(s.subrange(0, n)) == trim_limbs_spec(limbs_to_nat(s))
{
    if n == 0 {
        assert(forall k: Nat { k < s.len() ==> (s.index_at(k) as Nat) == 0 });
        trim_limbs_spec_u32_all_zero(s);
        by crush([limbs_to_nat, trim_limbs_spec])
    } else {
        let m: Nat = n - 1;
        assert(n > 0);
        assert(m < s.len());
        assert((s.index_at(m) as Nat) != 0);
        assert(forall k: Nat { m < k && k < s.len() ==> (s.index_at(k) as Nat) == 0 });
        trim_limbs_spec_u32_eq_of_cut_pos(s, m);
        by crush
    }
}

/// Direct executable soundness of `crate::bignat::trim_limbs_len`:
/// truncating `a.limbs` at `trim_limbs_len(a.limbs.as_slice())` computes exact `trim_limbs_spec`
/// and establishes canonical `bignat_wf`.
pub(crate) law exec_trim_limbs_len_sound(a: BigNat)
    requires limbs_bounded(bignat_limbs(a))
    ensures (trim_limbs_len(a.limbs.as_slice()) as Nat) <= a.limbs.view().len()
        && limbs_to_nat(a.limbs.view().subrange(0, trim_limbs_len(a.limbs.as_slice()) as Nat))
            == trim_limbs_spec(bignat_limbs(a))
        && bignat_wf(limbs_to_nat(a.limbs.view().subrange(0, trim_limbs_len(a.limbs.as_slice()) as Nat)))
{
    let n: Nat = trim_limbs_len(a.limbs.as_slice()) as Nat;
    let s: Seq<u32> = a.limbs.view();
    trim_limbs_spec_u32_eq_of_cut(s, n);
    trim_limbs_wf(bignat_limbs(a));
    by crush([bignat_limbs])
}

/// Pointwise-equal `Seq<u32>` limb sequences of equal length denote the same `Nat`.
pub law limbs_u32_denote_eq_of_pointwise(a: Seq<u32>, b: Seq<u32>)
    requires a.len() == b.len()
    requires forall k: Nat { k < a.len() ==> a.index_at(k) == b.index_at(k) }
    ensures limbs_denote(limbs_to_nat(a)) == limbs_denote(limbs_to_nat(b))
    decreases a.len()
{
    if a.len() == 0 {
        if b.len() == 0 {
            limbs_denote_empty();
            by crush([limbs_to_nat, limbs_denote])
        } else {
            by crush
        }
    } else if b.len() == 0 {
        by crush
    } else {
        let ta: Seq<u32> = a.subrange(1, a.len());
        let tb: Seq<u32> = b.subrange(1, b.len());
        assert(a.index_at(0) == b.index_at(0));
        assert(forall k: Nat { k < ta.len() ==> ta.index_at(k) == tb.index_at(k) });
        limbs_u32_denote_eq_of_pointwise(ta, tb);
        limbs_denote_cons(a.index_at(0) as Nat, limbs_to_nat(ta));
        limbs_denote_cons(b.index_at(0) as Nat, limbs_to_nat(tb));
        by crush([limbs_to_nat, limbs_denote])
    }
}

/// Strict length inequality on canonical `BigNat` limbs implies strict `limbs_denote` inequality.
pub law limbs_denote_lt_of_len_lt(a: Seq<Nat>, b: Seq<Nat>)
    requires bignat_wf(a) && bignat_wf(b) && a.len() < b.len()
    ensures limbs_denote(a) < limbs_denote(b)
{
    if b.len() == 0 {
        by crush
    } else {
        limbs_denote_bound(a);
        limbs_denote_lower_bound(b);
        assert(a.len() <= b.len() - 1);
        assert(32 * a.len() <= 32 * (b.len() - 1));
        pow2_le_mono(32 * a.len(), 32 * (b.len() - 1));
        by crush([bignat_wf])
    }
}

/// Shifting a strict-upper-limb equality quantifier on `Seq<u32>` from `Seq::cons` at `q + 1` to tails at `q`.
pub law tail_eq_gt_of_cons_u32(ha: u32, ta: Seq<u32>, hb: u32, tb: Seq<u32>, q: Nat)
    requires forall k: Nat { q + 1 < k && k < Seq::cons(ha, ta).len() ==> Seq::cons(ha, ta).index_at(k) == Seq::cons(hb, tb).index_at(k) }
    ensures forall k: Nat { q < k && k < ta.len() ==> ta.index_at(k) == tb.index_at(k) }
    by crush;

/// MSD divergence witness on `Seq<u32>` (`a[idx] < b[idx]` with identical upper limbs) implies `limbs_denote(a) < limbs_denote(b)`.
pub law limbs_u32_denote_lt_of_msd(a: Seq<u32>, b: Seq<u32>, idx: Nat)
    requires limbs_bounded(limbs_to_nat(a)) && limbs_bounded(limbs_to_nat(b)) && a.len() == b.len()
    requires idx < a.len()
    requires (a.index_at(idx) as Nat) < (b.index_at(idx) as Nat)
    requires forall k: Nat { idx < k && k < a.len() ==> a.index_at(k) == b.index_at(k) }
    ensures limbs_denote(limbs_to_nat(a)) < limbs_denote(limbs_to_nat(b))
    decreases a.len()
{
    if a.len() == 0 {
        by crush
    } else if b.len() == 0 {
        by crush
    } else if idx == 0 {
        let ha: Nat = a.index_at(0) as Nat;
        let hb: Nat = b.index_at(0) as Nat;
        let ta: Seq<u32> = a.subrange(1, a.len());
        let tb: Seq<u32> = b.subrange(1, b.len());
        limbs_denote_cons(ha, limbs_to_nat(ta));
        limbs_denote_cons(hb, limbs_to_nat(tb));
        assert(ha < hb);
        assert(forall k: Nat { k < ta.len() ==> ta.index_at(k) == tb.index_at(k) });
        limbs_u32_denote_eq_of_pointwise(ta, tb);
        assert(ha + BIGNAT_RADIX * limbs_denote(limbs_to_nat(ta))
            < hb + BIGNAT_RADIX * limbs_denote(limbs_to_nat(tb)));
        by crush([limbs_to_nat, limbs_denote])
    } else {
        let ha_u: u32 = a.index_at(0);
        let hb_u: u32 = b.index_at(0);
        let ha: Nat = ha_u as Nat;
        let hb: Nat = hb_u as Nat;
        let ta: Seq<u32> = a.subrange(1, a.len());
        let tb: Seq<u32> = b.subrange(1, b.len());
        let q: Nat = idx - 1;
        limbs_denote_cons(ha, limbs_to_nat(ta));
        limbs_denote_cons(hb, limbs_to_nat(tb));
        assert(q < ta.len());
        assert((ta.index_at(q) as Nat) < (tb.index_at(q) as Nat));
        tail_eq_gt_of_cons_u32(ha_u, ta, hb_u, tb, q);
        limbs_u32_denote_lt_of_msd(ta, tb, q);
        radix_step_lt(ha, limbs_denote(limbs_to_nat(ta)), limbs_denote(limbs_to_nat(tb)));
        assert(BIGNAT_RADIX * limbs_denote(limbs_to_nat(tb))
            <= hb + BIGNAT_RADIX * limbs_denote(limbs_to_nat(tb)));
        by crush([limbs_to_nat, limbs_denote, limbs_bounded])
    }
}

/// Helper: `Nat.succ idx <= k` implies `idx < k` for upper-limb equality on `Seq<u32>`.
pub law eq_ge_succ_to_gt_u32(a: Seq<u32>, b: Seq<u32>, p: Nat)
    requires 1 <= p
    requires forall k: Nat { p <= k && k < a.len() ==> a.index_at(k) == b.index_at(k) }
    ensures forall k: Nat { p - 1 < k && k < a.len() ==> a.index_at(k) == b.index_at(k) }
{
    if p == 0 {
        by crush
    } else {
        by crush
    }
}

/// 1-indexed adapter matching `BigNat::cmp_bn`'s `exists p` witness.
pub law limbs_u32_denote_lt_of_msd1(a: Seq<u32>, b: Seq<u32>, p: Nat)
    requires limbs_bounded(limbs_to_nat(a)) && limbs_bounded(limbs_to_nat(b)) && a.len() == b.len()
    requires 1 <= p && p <= a.len()
    requires (a.index_at(p - 1) as Nat) < (b.index_at(p - 1) as Nat)
    requires forall k: Nat { p <= k && k < a.len() ==> a.index_at(k) == b.index_at(k) }
    ensures limbs_denote(limbs_to_nat(a)) < limbs_denote(limbs_to_nat(b))
{
    assert(p > 0);
    assert(p - 1 < a.len());
    eq_ge_succ_to_gt_u32(a, b, p);
    limbs_u32_denote_lt_of_msd(a, b, p - 1);
    by crush
}

/// Existential wrapper for `limbs_u32_denote_lt_of_msd1` matching `BigNat::cmp_bn`'s `Less`/`Greater` `ensures`.
pub law limbs_u32_denote_lt_of_msd_ex(a: Seq<u32>, b: Seq<u32>)
    requires limbs_bounded(limbs_to_nat(a)) && limbs_bounded(limbs_to_nat(b)) && a.len() == b.len()
    requires exists p: Nat { 1 <= p && p <= a.len()
        && (a.index_at(p - 1) as Nat) < (b.index_at(p - 1) as Nat)
        && forall k: Nat { p <= k && k < a.len() ==> a.index_at(k) == b.index_at(k) } }
    ensures limbs_denote(limbs_to_nat(a)) < limbs_denote(limbs_to_nat(b))
    by crush([limbs_u32_denote_lt_of_msd1]);

/// Direct executable soundness of `BigNat::cmp_bn`:
/// ties the real executable `BigNat::cmp_bn(&a, &b)` directly to `cmp_nat(bignat_denote(a), bignat_denote(b))`.
pub law exec_bignat_cmp_sound(a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
    ensures BigNat::cmp_bn(&a, &b) == cmp_nat(bignat_denote(a), bignat_denote(b))
{
    let sa: Seq<Nat> = bignat_limbs(a);
    let sb: Seq<Nat> = bignat_limbs(b);
    limbs_to_nat_len(a.limbs.view());
    limbs_to_nat_len(b.limbs.view());
    match BigNat::cmp_bn(&a, &b) {
        Ordering::Equal => {
            limbs_u32_denote_eq_of_pointwise(a.limbs.view(), b.limbs.view());
            assert(bignat_denote(a) == bignat_denote(b));
            by crush([cmp_nat, bignat_denote])
        }
        Ordering::Less => {
            if a.limbs.view().len() < b.limbs.view().len() {
                limbs_denote_lt_of_len_lt(sa, sb);
                assert(bignat_denote(a) < bignat_denote(b));
                by crush([cmp_nat, bignat_denote])
            } else {
                limbs_u32_denote_lt_of_msd_ex(a.limbs.view(), b.limbs.view());
                assert(bignat_denote(a) < bignat_denote(b));
                by crush([cmp_nat, bignat_denote])
            }
        }
        Ordering::Greater => {
            if b.limbs.view().len() < a.limbs.view().len() {
                limbs_denote_lt_of_len_lt(sb, sa);
                assert(bignat_denote(b) < bignat_denote(a));
                by crush([cmp_nat, bignat_denote])
            } else {
                limbs_u32_denote_lt_of_msd_ex(b.limbs.view(), a.limbs.view());
                assert(bignat_denote(b) < bignat_denote(a));
                by crush([cmp_nat, bignat_denote])
            }
        }
    }
}

/// Direct executable soundness of `BigNat::eq_bn`.
pub law exec_bignat_eq_sound(a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
    ensures BigNat::eq_bn(&a, &b) <==> (bignat_denote(a) == bignat_denote(b))
{
    let r: bool = BigNat::eq_bn(&a, &b);
    let c: Ordering = BigNat::cmp_bn(&a, &b);
    exec_bignat_cmp_sound(a, b);
    cmp_nat_sound(bignat_denote(a), bignat_denote(b));
    match c {
        Ordering::Equal => {
            assert(r);
            assert(bignat_denote(a) == bignat_denote(b));
            by crush([cmp_nat])
        }
        Ordering::Less => {
            assert(!r);
            assert(bignat_denote(a) < bignat_denote(b));
            by crush([cmp_nat])
        }
        Ordering::Greater => {
            assert(!r);
            assert(bignat_denote(b) < bignat_denote(a));
            by crush([cmp_nat])
        }
    }
}

/// Direct executable soundness of `BigNat::le_bn`.
pub law exec_bignat_le_sound(a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
    ensures BigNat::le_bn(&a, &b) <==> (bignat_denote(a) <= bignat_denote(b))
{
    let r: bool = BigNat::le_bn(&a, &b);
    let c: Ordering = BigNat::cmp_bn(&a, &b);
    exec_bignat_cmp_sound(a, b);
    cmp_nat_sound(bignat_denote(a), bignat_denote(b));
    match c {
        Ordering::Equal => {
            assert(r);
            assert(bignat_denote(a) == bignat_denote(b));
            by crush([cmp_nat])
        }
        Ordering::Less => {
            assert(r);
            assert(bignat_denote(a) < bignat_denote(b));
            by crush([cmp_nat])
        }
        Ordering::Greater => {
            assert(!r);
            assert(bignat_denote(b) < bignat_denote(a));
            by crush([cmp_nat])
        }
    }
}

/// Direct executable soundness of `BigNat::lt_bn`.
pub law exec_bignat_lt_sound(a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
    ensures BigNat::lt_bn(&a, &b) <==> (bignat_denote(a) < bignat_denote(b))
{
    let r: bool = BigNat::lt_bn(&a, &b);
    let c: Ordering = BigNat::cmp_bn(&a, &b);
    exec_bignat_cmp_sound(a, b);
    cmp_nat_sound(bignat_denote(a), bignat_denote(b));
    match c {
        Ordering::Equal => {
            assert(!r);
            assert(bignat_denote(a) == bignat_denote(b));
            by crush([cmp_nat])
        }
        Ordering::Less => {
            assert(r);
            assert(bignat_denote(a) < bignat_denote(b));
            by crush([cmp_nat])
        }
        Ordering::Greater => {
            assert(!r);
            assert(bignat_denote(b) < bignat_denote(a));
            by crush([cmp_nat])
        }
    }
}

/// Exact denotation of a 1-limb `Seq<u32>`.
pub law limbs_u32_denote_len1(s: Seq<u32>)
    requires s.len() == 1
    ensures limbs_denote(limbs_to_nat(s)) == (s.index_at(0) as Nat)
{
    if s.len() == 0 {
        by crush
    } else {
        let t: Seq<u32> = s.subrange(1, s.len());
        if t.len() == 0 {
            limbs_denote_empty();
            limbs_denote_cons(s.index_at(0) as Nat, limbs_to_nat(t));
            assert(BIGNAT_RADIX * 0 == 0);
            by crush([limbs_to_nat, limbs_denote])
        } else {
            assert(s.len() >= 2);
            by crush
        }
    }
}

/// Exact denotation of a 2-limb `Seq<u32>`.
pub law limbs_u32_denote_len2(s: Seq<u32>)
    requires s.len() == 2
    ensures limbs_denote(limbs_to_nat(s)) == (s.index_at(0) as Nat) + BIGNAT_RADIX * (s.index_at(1) as Nat)
{
    if s.len() == 0 {
        by crush
    } else {
        let t: Seq<u32> = s.subrange(1, s.len());
        if t.len() == 0 {
            by crush
        } else {
            let t2: Seq<u32> = t.subrange(1, t.len());
            if t2.len() == 0 {
                limbs_denote_empty();
                limbs_denote_cons(t.index_at(0) as Nat, limbs_to_nat(t2));
                limbs_denote_cons(s.index_at(0) as Nat, limbs_to_nat(t));
                assert(BIGNAT_RADIX * 0 == 0);
                by crush([limbs_to_nat, limbs_denote])
            } else {
                assert(s.len() >= 3);
                by crush
            }
        }
    }
}

/// Value projection for `Option<u64>` (returns `Nat` in `Type 0`).
pub open(pub) ghost fn opt_u64_val(o: Option<u64>) -> Nat {
    match o {
        Option::Some(v) => v as Nat,
        Option::None => 0,
    }
}

/// Tag projection for `Option<u64>` (returns `Nat` in `Type 0`).
pub open(pub) ghost fn opt_u64_tag(o: Option<u64>) -> Nat {
    match o {
        Option::Some(_) => 1,
        Option::None => 0,
    }
}

/// Injectivity of `Option::Some` on `u64`.
pub law option_u64_some_inj(x: u64, y: u64)
    requires Option::Some(x) == Option::Some(y)
    ensures (x as Nat) == (y as Nat)
{
    assert(opt_u64_val(Option::Some(x)) == opt_u64_val(Option::Some(y)));
    by crush([opt_u64_val])
}

/// Distinctness of `Option::Some` and `Option::None` on `u64`.
pub law option_u64_some_ne_none(x: u64)
    requires Option::Some(x) == Option::None
    ensures false
{
    assert(opt_u64_tag(Option::Some(x)) == opt_u64_tag(Option::None));
    assert(1 == 0) by { by crush([opt_u64_tag]) };
    by crush
}

/// Equality of two `Option::Some` witnesses via `opt_u64_val`.
pub law option_u64_eq_some_val(o: Option<u64>, x: u64, v: u64)
    requires o == Option::Some(x) && o == Option::Some(v)
    ensures (x as Nat) == (v as Nat)
{
    assert(Option::Some(x) == Option::Some(v));
    option_u64_some_inj(x, v);
    by crush
}

/// Contradiction between `o == Option::Some(x)` and `o == Option::None`.
pub law option_u64_eq_some_ne_none(o: Option<u64>, x: u64)
    requires o == Option::Some(x) && o == Option::None
    ensures false
{
    assert(Option::Some(x) == Option::None);
    option_u64_some_ne_none(x);
    by crush
}

/// `pow2(64) == BIGNAT_RADIX * BIGNAT_RADIX`.
pub law pow2_64_eq_radix_sq()
    ensures pow2(64) == BIGNAT_RADIX * BIGNAT_RADIX
{
    pow2_add(32, 32);
    pow2_32_eq_radix();
    assert(pow2(32) * pow2(32) == BIGNAT_RADIX * pow2(32));
    assert(BIGNAT_RADIX * pow2(32) == BIGNAT_RADIX * BIGNAT_RADIX);
    by crush
}

/// `x < y` implies `x <= y - 1`.
pub law nat_le_sub1_of_lt(x: Nat, y: Nat)
    requires x < y
    ensures x <= y - 1
{
    if y == 0 {
        by crush
    } else {
        by crush
    }
}

/// Congruence for `<=` on the left operand.
pub law nat_le_of_eq_l(x: Nat, y: Nat, z: Nat)
    requires x == y && x <= z
    ensures y <= z
    by crush;

/// Monotonicity of left multiplication on `Nat`: `a <= b ==> c * a <= c * b`.
pub law nat_mul_le_l(c: Nat, a: Nat, b: Nat)
    requires a <= b
    ensures c * a <= c * b
    by crush;

/// Transitivity of `<=` on `Nat`.
pub law nat_le_trans(x: Nat, y: Nat, z: Nat)
    requires x <= y && y <= z
    ensures x <= z
    by crush;

/// `2 < n` implies `64 <= 32 * (n - 1)`.
pub law nat_mul32_sub1_ge64(n: Nat)
    requires 2 < n
    ensures 64 <= 32 * (n - 1)
{
    nat_le_sub1_of_lt(2, n);
    nat_mul_le_l(32, 2, n - 1);
    assert(32 * 2 == 64);
    nat_le_of_eq_l(32 * 2, 64, 32 * (n - 1));
    by crush
}

/// Any canonical limb sequence of length `> 2` denotes at least `BIGNAT_RADIX * BIGNAT_RADIX`.
pub law limbs_denote_ge_radix_sq_of_len_gt2(sa: Seq<Nat>)
    requires limbs_no_trailing_zero(sa) && 2 < sa.len()
    ensures BIGNAT_RADIX * BIGNAT_RADIX <= limbs_denote(sa)
{
    if sa.len() == 0 {
        by crush
    } else {
        nat_mul32_sub1_ge64(sa.len());
        limbs_denote_lower_bound(sa);
        pow2_le_mono(64, 32 * (sa.len() - 1));
        nat_le_trans(pow2(64), pow2(32 * (sa.len() - 1)), limbs_denote(sa));
        pow2_64_eq_radix_sq();
        nat_le_of_eq_l(pow2(64), BIGNAT_RADIX * BIGNAT_RADIX, limbs_denote(sa));
        by crush
    }
}

/// `k != 0` implies `0 < k`.
pub law nat_ne0_gt0(k: Nat)
    requires k != 0
    ensures 0 < k
{
    if k == 0 {
        assert(false);
        by crush
    } else {
        by crush
    }
}

/// `k != 0 && k != 1` implies `1 < k`.
pub law nat_ne01_gt1(k: Nat)
    requires k != 0 && k != 1
    ensures 1 < k
{
    if k == 0 {
        assert(false);
        by crush
    } else {
        let m: Nat = k - 1;
        if m == 0 {
            assert(k == 1);
            assert(false);
            by crush
        } else {
            nat_ne0_gt0(m);
            by crush
        }
    }
}

/// `k != 0 && k != 1 && k != 2` implies `2 < k`.
pub law nat_ne012_gt2(k: Nat)
    requires k != 0 && k != 1 && k != 2
    ensures 2 < k
{
    if k == 0 {
        assert(false);
        by crush
    } else {
        let m: Nat = k - 1;
        if m == 0 {
            assert(k == 1);
            assert(false);
            by crush
        } else if m == 1 {
            assert(k == 2);
            assert(false);
            by crush
        } else {
            nat_ne01_gt1(m);
            by crush
        }
    }
}

/// Every index of a bounded limb sequence is `< BIGNAT_RADIX`.
pub law limbs_bounded_index_lt(s: Seq<Nat>, i: Nat)
    requires limbs_bounded(s) && i < s.len()
    ensures s.index_at(i) < BIGNAT_RADIX
    decreases s.len()
{
    if s.len() == 0 {
        by crush
    } else if i == 0 {
        by crush([limbs_bounded])
    } else {
        limbs_bounded_index_lt(s.subrange(1, s.len()), i - 1);
        by crush([limbs_bounded])
    }
}

/// Projection: `bignat_wf(bignat_limbs(a))` implies `limbs_bounded(limbs_to_nat(a.limbs.view()))`.
pub law bignat_wf_elim_u32_bounded(a: BigNat)
    requires bignat_wf(bignat_limbs(a))
    ensures limbs_bounded(limbs_to_nat(a.limbs.view()))
    by crush([bignat_wf, bignat_limbs]);

/// Projection: `bignat_wf(s)` implies `limbs_no_trailing_zero(s)`.
pub law bignat_wf_elim_ntz(s: Seq<Nat>)
    requires bignat_wf(s)
    ensures limbs_no_trailing_zero(s)
    by crush([bignat_wf]);

/// Every limb of a bounded `Seq<u32>` is `< BIGNAT_RADIX`.
pub law limbs_u32_bounded_index_lt(s: Seq<u32>, i: Nat)
    requires limbs_bounded(limbs_to_nat(s)) && i < s.len()
    ensures (s.index_at(i) as Nat) < BIGNAT_RADIX
    decreases s.len()
{
    if s.len() == 0 {
        by crush
    } else if i == 0 {
        by crush([limbs_to_nat, limbs_bounded])
    } else {
        limbs_u32_bounded_index_lt(s.subrange(1, s.len()), i - 1);
        by crush([limbs_to_nat, limbs_bounded])
    }
}

/// Every limb of a well-formed `BigNat` is `< BIGNAT_RADIX`.
pub law bignat_wf_limb_lt(a: BigNat, i: Nat)
    requires bignat_wf(bignat_limbs(a)) && i < a.limbs.view().len()
    ensures (a.limbs.view().index_at(i) as Nat) < BIGNAT_RADIX
{
    bignat_wf_elim_u32_bounded(a);
    limbs_u32_bounded_index_lt(a.limbs.view(), i);
    by crush
}

/// Congruence for `<` on the left operand.
pub law nat_lt_of_eq_l(x: Nat, y: Nat, z: Nat)
    requires x == y && x < z
    ensures y < z
    by crush;

/// Direct executable soundness of `BigNat::to_u64_opt` (`Some` case):
/// whenever `a.to_u64_opt() == Option::Some(v)` on a canonical `BigNat`, `bignat_denote(a) == v < 2^64`.
pub law exec_bignat_to_u64_opt_some_sound(a: BigNat, v: u64)
    requires bignat_wf(bignat_limbs(a)) && a.to_u64_opt() == Option::Some(v)
    ensures bignat_denote(a) == (v as Nat) && (v as Nat) < BIGNAT_RADIX * BIGNAT_RADIX
{
    let r: Option<u64> = a.to_u64_opt();
    let n: Nat = a.limbs.view().len();
    let sa: Seq<Nat> = bignat_limbs(a);
    limbs_to_nat_len(a.limbs.view());
    assert(sa.len() == n) by { by crush([bignat_limbs]) };
    assert(0 < BIGNAT_RADIX) by { by crush([BIGNAT_RADIX]) };
    if n == 0 {
        seq_eq_empty_of_len_zero(sa);
        limbs_denote_empty();
        radix_step_lt(0, 0, BIGNAT_RADIX);
        assert(bignat_denote(a) == 0) by { by crush([bignat_denote, bignat_limbs]) };
        assert(0 + BIGNAT_RADIX * 0 == 0);
        assert(0 < BIGNAT_RADIX * BIGNAT_RADIX);
        assert(r == Option::Some(0u64));
        option_u64_eq_some_val(r, 0u64, v);
        by crush
    } else if n == 1 {
        let a0: Nat = a.limbs.view().index_at(0) as Nat;
        limbs_u32_denote_len1(a.limbs.view());
        bignat_wf_limb_lt(a, 0);
        assert(bignat_denote(a) == a0) by { by crush([bignat_denote, bignat_limbs]) };
        radix_step_lt(a0, 0, BIGNAT_RADIX);
        assert(a0 + BIGNAT_RADIX * 0 == a0);
        assert(a0 < BIGNAT_RADIX * BIGNAT_RADIX);
        let w: u64 = a.limbs.view().index_at(0) as u64;
        assert(r == Option::Some(w));
        option_u64_eq_some_val(r, w, v);
        by crush
    } else if n == 2 {
        let a0: Nat = a.limbs.view().index_at(0) as Nat;
        let a1: Nat = a.limbs.view().index_at(1) as Nat;
        limbs_u32_denote_len2(a.limbs.view());
        bignat_wf_limb_lt(a, 0);
        bignat_wf_limb_lt(a, 1);
        assert(bignat_denote(a) == a0 + BIGNAT_RADIX * a1) by { by crush([bignat_denote, bignat_limbs]) };
        radix_step_lt(a0, a1, BIGNAT_RADIX);
        assert(bignat_denote(a) < BIGNAT_RADIX * BIGNAT_RADIX);
        assert(a1 * BIGNAT_RADIX == BIGNAT_RADIX * a1);
        assert(bignat_denote(a) == a0 + a1 * BIGNAT_RADIX);
        assert(opt_u64_tag(r) == 1 && opt_u64_val(r) == a0 + a1 * BIGNAT_RADIX);
        assert(opt_u64_val(r) == opt_u64_val(Option::Some(v)));
        assert(opt_u64_val(Option::Some(v)) == (v as Nat)) by { by crush([opt_u64_val]) };
        assert(opt_u64_val(r) == (v as Nat));
        assert(a0 + a1 * BIGNAT_RADIX == opt_u64_val(r));
        assert(a0 + a1 * BIGNAT_RADIX == (v as Nat));
        assert(bignat_denote(a) == (v as Nat));
        assert(a0 + BIGNAT_RADIX * a1 == a0 + a1 * BIGNAT_RADIX);
        assert(a0 + BIGNAT_RADIX * a1 == (v as Nat));
        nat_lt_of_eq_l(a0 + BIGNAT_RADIX * a1, v as Nat, BIGNAT_RADIX * BIGNAT_RADIX);
        by crush
    } else {
        assert(r == Option::None);
        option_u64_eq_some_ne_none(r, v);
        by crush
    }
}

/// Direct executable soundness of `BigNat::to_u64_opt` (`None` case):
/// whenever `a.to_u64_opt() == Option::None` on a canonical `BigNat`, `bignat_denote(a) >= 2^64`.
pub law exec_bignat_to_u64_opt_none_sound(a: BigNat)
    requires bignat_wf(bignat_limbs(a)) && a.to_u64_opt() == Option::None
    ensures bignat_denote(a) >= BIGNAT_RADIX * BIGNAT_RADIX
{
    let r: Option<u64> = a.to_u64_opt();
    let n: Nat = a.limbs.view().len();
    let sa: Seq<Nat> = bignat_limbs(a);
    limbs_to_nat_len(a.limbs.view());
    assert(sa.len() == n) by { by crush([bignat_limbs]) };
    if n == 0 {
        assert(r == Option::Some(0u64));
        option_u64_eq_some_ne_none(r, 0u64);
        by crush
    } else if n == 1 {
        let w: u64 = a.limbs.view().index_at(0) as u64;
        assert(r == Option::Some(w));
        option_u64_eq_some_ne_none(r, w);
        by crush
    } else if n == 2 {
        assert(opt_u64_tag(r) == 1
            && opt_u64_val(r) == (a.limbs.view().index_at(0) as Nat)
                + (a.limbs.view().index_at(1) as Nat) * BIGNAT_RADIX);
        assert(opt_u64_tag(r) == opt_u64_tag(Option::None));
        assert(opt_u64_tag(Option::None) == 0) by { by crush([opt_u64_tag]) };
        assert(opt_u64_tag(r) == 0);
        assert(1 == opt_u64_tag(r));
        assert(1 == 0);
        by crush
    } else {
        nat_ne012_gt2(n);
        bignat_wf_elim_ntz(sa);
        assert(2 < sa.len());
        limbs_denote_ge_radix_sq_of_len_gt2(sa);
        assert(BIGNAT_RADIX * BIGNAT_RADIX <= bignat_denote(a)) by { by crush([bignat_denote]) };
        by crush
    }
}

/// Polymorphic contradiction eliminating `bignat_denote(a) < bound <= bignat_denote(a)` to `a.to_u64_opt() == Option::None`.
pub law bignat_to_u64_opt_none_of_lt_ge(a: BigNat, bound: Nat)
    requires bignat_denote(a) < bound && bound <= bignat_denote(a)
    ensures a.to_u64_opt() == Option::None
    by crush;

/// Direct executable soundness of `BigNat::to_u64_opt` (overflow completeness):
/// whenever `bignat_denote(a) >= 2^64` on a canonical `BigNat`, `a.to_u64_opt() == Option::None`.
pub law exec_bignat_to_u64_opt_none_of_ge_sound(a: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_denote(a) >= BIGNAT_RADIX * BIGNAT_RADIX
    ensures a.to_u64_opt() == Option::None
{
    let r: Option<u64> = a.to_u64_opt();
    let n: Nat = a.limbs.view().len();
    let sa: Seq<Nat> = bignat_limbs(a);
    limbs_to_nat_len(a.limbs.view());
    assert(sa.len() == n) by { by crush([bignat_limbs]) };
    bignat_wf_elim_u32_bounded(a);
    assert(limbs_bounded(sa)) by { by crush([bignat_limbs]) };
    if n == 0 {
        limbs_denote_bound(sa);
        pow2_le_mono(32 * sa.len(), 64);
        pow2_64_eq_radix_sq();
        assert(bignat_denote(a) < pow2(64)) by { by crush([bignat_denote]) };
        assert(bignat_denote(a) < BIGNAT_RADIX * BIGNAT_RADIX);
        bignat_to_u64_opt_none_of_lt_ge(a, BIGNAT_RADIX * BIGNAT_RADIX);
        by crush
    } else if n == 1 {
        limbs_denote_bound(sa);
        pow2_le_mono(32 * sa.len(), 64);
        pow2_64_eq_radix_sq();
        assert(bignat_denote(a) < pow2(64)) by { by crush([bignat_denote]) };
        assert(bignat_denote(a) < BIGNAT_RADIX * BIGNAT_RADIX);
        bignat_to_u64_opt_none_of_lt_ge(a, BIGNAT_RADIX * BIGNAT_RADIX);
        by crush
    } else if n == 2 {
        limbs_denote_bound(sa);
        pow2_le_mono(32 * sa.len(), 64);
        pow2_64_eq_radix_sq();
        assert(bignat_denote(a) < pow2(64)) by { by crush([bignat_denote]) };
        assert(bignat_denote(a) < BIGNAT_RADIX * BIGNAT_RADIX);
        bignat_to_u64_opt_none_of_lt_ge(a, BIGNAT_RADIX * BIGNAT_RADIX);
        by crush
    } else {
        assert(r == Option::None);
        by crush
    }
}

/// Direct executable soundness of `BigNat::shr` when `a.is_zero()`:
/// returns zero (`bignat_denote == 0 == 0 / pow2(shift)` and `bignat_wf`).
pub law exec_bignat_shr_zero_lhs_sound(a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift)) && a.is_zero()
    ensures bignat_denote(BigNat::shr(&a, &shift)) == bignat_denote(a) / pow2(bignat_denote(shift))
        && bignat_wf(bignat_limbs(BigNat::shr(&a, &shift)))
{
    let r: BigNat = BigNat::shr(&a, &shift);
    bignat_is_zero_sound(a);
    assert(bignat_denote(a) == 0);
    assert(bignat_denote(r) == 0);
    assert(bignat_wf(bignat_limbs(r)));
    assert(0 / pow2(bignat_denote(shift)) == 0);
    by crush
}

/// Direct executable soundness of `BigNat::shr` when `shift.is_zero()`:
/// returns `a` (`bignat_denote == bignat_denote(a) / pow2(0)` and `bignat_wf`).
pub law exec_bignat_shr_zero_shift_sound(a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift)) && shift.is_zero()
    ensures bignat_denote(BigNat::shr(&a, &shift)) == bignat_denote(a) / pow2(bignat_denote(shift))
        && bignat_wf(bignat_limbs(BigNat::shr(&a, &shift)))
{
    let r: BigNat = BigNat::shr(&a, &shift);
    bignat_is_zero_sound(shift);
    assert(bignat_denote(shift) == 0);
    assert(pow2(0) == 1) by { by crush([pow2]) };
    nat_div_one(bignat_denote(a));
    if a.is_zero() {
        exec_bignat_shr_zero_lhs_sound(a, shift);
        by crush
    } else {
        assert(r == a);
        assert(bignat_denote(r) == bignat_denote(a));
        assert(bignat_denote(a) / pow2(0) == bignat_denote(a));
        by crush
    }
}

/// Direct executable soundness of `BigNat::shr`'s `to_u64_opt() == None` (`shift >= 2^64`) fast-zero guard.
pub law exec_bignat_shr_overflow_guard_sound(a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
    requires shift.to_u64_opt() == Option::None
    requires 32 * a.limbs.view().len() <= bignat_denote(shift)
    ensures bignat_denote(BigNat::shr(&a, &shift)) == bignat_denote(a) / pow2(bignat_denote(shift))
        && bignat_wf(bignat_limbs(BigNat::shr(&a, &shift)))
{
    let r: BigNat = BigNat::shr(&a, &shift);
    let sa: Seq<Nat> = bignat_limbs(a);
    limbs_to_nat_len(a.limbs.view());
    assert(a.limbs.view().len() == sa.len()) by { by crush([bignat_limbs]) };
    assert(32 * a.limbs.view().len() == 32 * sa.len());
    nat_le_of_eq_l(32 * a.limbs.view().len(), 32 * sa.len(), bignat_denote(shift));
    bignat_wf_elim_u32_bounded(a);
    assert(limbs_bounded(sa)) by { by crush([bignat_limbs]) };
    limbs_denote_bound(sa);
    pow2_le_mono(32 * sa.len(), bignat_denote(shift));
    assert(limbs_denote(sa) < pow2(bignat_denote(shift)));
    assert(bignat_denote(a) < pow2(bignat_denote(shift))) by { by crush([bignat_denote]) };
    assert(bignat_denote(a) / pow2(bignat_denote(shift)) == 0);
    if shift.is_zero() {
        exec_bignat_shr_zero_shift_sound(a, shift);
        by crush
    } else {
        assert(!shift.is_zero() && shift.to_u64_opt() == Option::None);
        assert(bignat_limbs(r) == Seq::empty() && bignat_denote(r) == 0 && bignat_wf(bignat_limbs(r)));
        by crush
    }
}

/// Congruence for `<=` on the right operand.
pub law nat_le_of_eq_r(x: Nat, y: Nat, z: Nat)
    requires y == z && x <= y
    ensures x <= z
    by crush;

/// Direct executable soundness of `BigNat::shr`'s `ws >= a.limbs.len()` fast-zero guard
/// (covers `shift >= 65536` whenever `a.limbs.len() <= 2048` and all shifts `>= 32 * a.limbs.len()`).
pub law exec_bignat_shr_word_guard_sound(a: BigNat, shift: BigNat, v: u64)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
    requires shift.to_u64_opt() == Option::Some(v)
    requires (v as Nat) / 32 >= a.limbs.view().len()
    ensures bignat_denote(BigNat::shr(&a, &shift)) == bignat_denote(a) / pow2(bignat_denote(shift))
        && bignat_wf(bignat_limbs(BigNat::shr(&a, &shift)))
{
    let r: BigNat = BigNat::shr(&a, &shift);
    exec_bignat_to_u64_opt_some_sound(shift, v);
    let sa: Seq<Nat> = bignat_limbs(a);
    limbs_to_nat_len(a.limbs.view());
    assert(a.limbs.view().len() == sa.len()) by { by crush([bignat_limbs]) };
    nat_le_of_eq_l(a.limbs.view().len(), sa.len(), (v as Nat) / 32);
    bignat_wf_elim_u32_bounded(a);
    assert(limbs_bounded(sa)) by { by crush([bignat_limbs]) };
    limbs_denote_bound(sa);
    nat_mul_le_l(32, sa.len(), (v as Nat) / 32);
    assert(32 * ((v as Nat) / 32) <= (v as Nat));
    nat_le_trans(32 * sa.len(), 32 * ((v as Nat) / 32), v as Nat);
    assert((v as Nat) == bignat_denote(shift));
    nat_le_of_eq_r(32 * sa.len(), v as Nat, bignat_denote(shift));
    pow2_le_mono(32 * sa.len(), bignat_denote(shift));
    assert(limbs_denote(sa) < pow2(bignat_denote(shift)));
    assert(bignat_denote(a) < pow2(bignat_denote(shift))) by { by crush([bignat_denote]) };
    assert(bignat_denote(a) / pow2(bignat_denote(shift)) == 0);
    if shift.is_zero() {
        exec_bignat_shr_zero_shift_sound(a, shift);
        by crush
    } else {
        assert(opt_u64_tag(shift.to_u64_opt()) == opt_u64_tag(Option::Some(v)));
        assert(opt_u64_tag(shift.to_u64_opt()) == 1) by { by crush([opt_u64_tag]) };
        assert(opt_u64_val(shift.to_u64_opt()) == opt_u64_val(Option::Some(v)));
        assert(opt_u64_val(shift.to_u64_opt()) == (v as Nat)) by { by crush([opt_u64_val]) };
        assert(opt_u64_val(shift.to_u64_opt()) / 32 == (v as Nat) / 32);
        nat_le_of_eq_r(a.limbs.view().len(), (v as Nat) / 32, opt_u64_val(shift.to_u64_opt()) / 32);
        assert(!shift.is_zero() && opt_u64_tag(shift.to_u64_opt()) == 1 && opt_u64_val(shift.to_u64_opt()) / 32 >= a.limbs.view().len());
        assert(bignat_limbs(r) == Seq::empty() && bignat_denote(r) == 0 && bignat_wf(bignat_limbs(r)));
        by crush
    }
}
