//! Little-endian natural numbers in `u64` limbs: the slice layer under an owned big-number type.
//! Limb `a[i]` weighs `BASE.pow(i)`, so a slice of any length is a number, trailing zero limbs included.
#![auto(std::spec::seq, std::num)]

// The std contracts this file leans on, from `std::num` (`+ - *` in ghost positions read over `Int`, `Int` is accepted
// where `Nat` is expected under `0 <= e`, `/` and `%` on `Int` truncate toward zero and agree with `div_euclid` /
// `rem_euclid` on non-negative operands, and `bool as Nat` widens `false`/`true` to `0`/`1`):
//   x.carrying_add(y, c) -> (s, c1)    s + c1 as Nat * 2.pow(64) == x + y + c as Nat
//   x.borrowing_sub(y, b) -> (d, b1)   d + y + b as Nat == x + b1 as Nat * 2.pow(64)
//   x.overflowing_add(y) -> (s, c)     s + c as Nat * 2.pow(64) == x + y
//   x.widening_mul(y) -> (lo, hi)      lo + hi * 2.pow(64) == x * y
//   x.wrapping_add(y) -> s             s == (x + y) % 2.pow(64)
// The std law names (`Seq::take_succ`, `Seq::ext`, `Nat::pow_succ`, `Int::add_mul`, ..) are illustrative. A `simp`
// over the ring laws stands in for ring normalization: there is no `ring` tactic.

// ---- The number a limb sequence denotes ------------------------------------------------------------------------

/// The radix of one limb.
pub ghost const BASE: Nat = 2.pow(64);

/// The number the limbs `s` denote, least significant first.
pub open(pub) ghost fn value(s: Seq<u64>) -> Nat
    decreases s.len()
{
    if s.len() == 0 { 0 } else { s[0] + BASE * value(s[1..]) }
}

/// A limb pushed on top weighs `BASE.pow(s.len())`.
pub law value_push(s: Seq<u64>, x: u64)
    ensures value(s.push(x)) == value(s) + x * BASE.pow(s.len())
    decreases s.len()
{
    if s.len() == 0 {
        by simp([value])
    } else {
        calc {
            value(s.push(x));
            == s[0] + BASE * value(s[1..].push(x)) by simp([value]);
            == s[0] + BASE * (value(s[1..]) + x * BASE.pow(s[1..].len())) by value_push(s[1..], x);
            == value(s) + x * BASE.pow(s.len()) by simp([value, Int::mul_add, Int::mul_left_comm, Nat::pow_succ]);
        }
    }
}

/// Splitting the limbs at `k` splits the number.
pub law value_split(s: Seq<u64>, k: Nat)
    requires k <= s.len()
    ensures value(s) == value(s[..k]) + BASE.pow(k) * value(s[k..])
    decreases k
{
    if k == 0 {
        by simp([value])
    } else {
        value_split(s[1..], k - 1);                                     // `k - 1: Int` accepted as `Nat` under `0 <= k - 1`
        by simp([value, Int::mul_add, Int::mul_assoc, Nat::pow_succ])
    }
}

/// A number fits in its limbs.
pub law value_lt(s: Seq<u64>)
    ensures value(s) < BASE.pow(s.len())
    decreases s.len()
{
    if s.len() == 0 {
        by simp([value])
    } else {
        value_lt(s[1..]);
        by crush([value, Nat::pow_succ])                                // linear: `BASE` is a constant
    }
}

/// A number whose top limb is not zero is at least `BASE.pow(s.len() - 1)`.
pub law value_top(s: Seq<u64>)
    requires s.len() != 0 && s[s.len() - 1] != 0
    ensures BASE.pow(s.len() - 1) <= value(s)
    decreases s.len()
{
    if s.len() == 1 {
        by crush([value])
    } else {
        value_top(s[1..]);                                              // the tail keeps the top limb
        by crush([value, Nat::pow_succ])
    }
}

/// Numbers of one length that agree above limb `i`, and differ there, are ordered as those two limbs are.
pub law value_cmp_at(a: Seq<u64>, b: Seq<u64>, i: Nat)
    requires a.len() == b.len() && i < a.len() && a[i] != b[i]
    requires forall j in i + 1..a.len() { a[j] == b[j] }
    ensures value(a) != value(b)
    ensures value(a) < value(b) <==> a[i] < b[i]
    decreases i
{
    if i == 0 {
        by crush([value, Seq::ext])                                     // equal tails: only limb 0 differs
    } else {
        value_cmp_at(a[1..], b[1..], i - 1);                            // the tails differ the same way
        by crush([value])                                               // a limb is below `BASE`: the tails decide
    }
}

/// The high limb of a limb product is below `u64::MAX`, so a carry bit added to it still fits.
law mul_hi_room(x: u64, y: u64)
    ensures x.widening_mul(y).1 < u64::MAX
{
    let (lo, hi) = x.widening_mul(y);
    calc {
        hi * BASE;
        <= lo + hi * BASE;
        == x * y;                                                       // `widening_mul`'s contract
        <= u64::MAX * u64::MAX by Int::mul_le_mul;                      // no tactic: a product of two unknowns
        < u64::MAX * BASE by eval;                                      // two constants
    };
    by Int::lt_of_mul_lt_mul_right(hi, u64::MAX, BASE)
}

// ---- Trimming and comparing ------------------------------------------------------------------------------------

/// The length of `a[..n]` without its trailing zero limbs: the same number in the fewest limbs.
/// One load, one compare and one branch per trailing zero limb.
pub fn bn_trim(a: &[u64], n: usize) -> (m: usize)
    requires n <= a.len()
    ensures m <= n && (m == 0 || a[m - 1] != 0)
    ensures forall i in m..n { a[i] == 0 }
    ensures value(a.view()[..m]) == value(a.view()[..n])
{
    let mut m = n;
    while m != 0 && a[m - 1] == 0
        invariant bounded: m <= n
        invariant zeros: forall i in m..n { a[i] == 0 }
        invariant same: value(a.view()[..m]) == value(a.view()[..n]) by crush([value_push, Seq::take_succ])
        decreases m
    {
        m -= 1;
    }
    m
}

/// Compares the numbers `a` and `b`, whose lengths may differ.
/// Two trims, then two loads, one compare and one branch per equal limb from the top.
pub fn bn_cmp(a: &[u64], b: &[u64]) -> (o: Ordering)
    ensures {
        let (x, y) = (value(a.view()), value(b.view()));
        match o { Less => x < y, Equal => x == y, Greater => x > y }
    }
{
    let na = bn_trim(a, a.len());
    let nb = bn_trim(b, b.len());
    // More significant limbs make a larger number: the longer is at least BASE.pow(its length - 1).
    if na < nb {
        ghost value_lt(a.view()[..na]);
        ghost value_top(b.view()[..nb]);
        ghost Nat::pow_le_pow_right(BASE, na, nb - 1);                  // no tactic: the exponents are unknowns
        return Ordering::Less;
    }
    if nb < na {
        ghost value_lt(b.view()[..nb]);
        ghost value_top(a.view()[..na]);
        ghost Nat::pow_le_pow_right(BASE, nb, na - 1);
        return Ordering::Greater;
    }
    let mut i = na;
    while i != 0
        invariant bounded: i <= na
        invariant agree: forall j in i..na { a[j] == b[j] }
        decreases i
    {
        let k = i - 1;
        if a[k] != b[k] {
            ghost value_cmp_at(a.view()[..na], b.view()[..na], k);    // the top differing limb decides
            return a[k].cmp(&b[k]);
        }
        i = k;
    }
    ghost Seq::ext(a.view()[..na], b.view()[..na]);                     // every significant limb agrees
    Ordering::Equal
}

// ---- Adding and subtracting ------------------------------------------------------------------------------------

/// Adds `b` into `a`, which is at least as long, and returns the carry out of the top limb.
/// One `adcs` per limb of `b`, then one `adds`, one compare and one branch per limb the carry ripples into.
pub fn bn_add_assign(a: &mut [u64], b: &[u64]) -> (c: bool)
    requires b.len() <= a.len()
    ensures a.len() == old(a).len()
    ensures value(a.view()) + c as Nat * BASE.pow(a.len()) == value(old(a).view()) + value(b.view())
{
    let mut c = false;
    for i in 0..b.len()
        invariant len: a.len() == old(a).len()
        invariant rest: forall j in i..a.len() { a[j] == old(a)[j] }
        invariant sum: value(a.view()[..i]) + c as Nat * BASE.pow(i) == value(old(a).view()[..i]) + value(b.view()[..i])
    {
        let (s, c1) = a[i].carrying_add(b[i], c);
        assert limb: s + c1 as Nat * BASE == a[i] + b[i] + c as Nat;      // `carrying_add`'s contract, named
        // The carry step: `sum` one limb on, with `s` as limb i and `c1` at weight BASE.pow(i + 1).
        ghost calc {
            value(a.view()[..i].push(s)) + c1 as Nat * BASE.pow(i + 1);
            == value(a.view()[..i]) + (s + c1 as Nat * BASE) * BASE.pow(i)
                by simp([value_push, Nat::pow_succ, Int::add_mul, Int::mul_assoc]);
            == value(a.view()[..i]) + (a[i] + b[i] + c as Nat) * BASE.pow(i) by limb;
            == value(a.view()[..i]) + c as Nat * BASE.pow(i) + (a[i] + b[i]) * BASE.pow(i) by simp([Int::add_mul]);
            == value(old(a).view()[..i]) + value(b.view()[..i]) + (a[i] + b[i]) * BASE.pow(i) by sum;
            == value(old(a).view()[..i + 1]) + value(b.view()[..i + 1])
                by simp([value_push, Seq::take_succ, Int::add_mul, rest]);
        }
        a[i] = s;
        c = c1;
    }
    // The carry ripples up through the rest of `a` and stops at the first limb that does not wrap.
    let mut i = b.len();
    while c && i < a.len()
        invariant len: a.len() == old(a).len()
        invariant within: b.len() <= i && i <= a.len()
        invariant rest: forall j in i..a.len() { a[j] == old(a)[j] }
        invariant sum: value(a.view()[..i]) + c as Nat * BASE.pow(i) == value(old(a).view()[..i]) + value(b.view())
            by crush([value_push, Seq::take_succ, Nat::pow_succ, Int::add_mul])
        decreases a.len() - i
    {
        let s = a[i].wrapping_add(1);
        assert wrap: s + (s == 0) as Nat * BASE == a[i] + 1;               // it wraps only from `u64::MAX`
        a[i] = s;
        c = s == 0;
        i += 1;
    }
    ghost Seq::ext(a.view()[i..], old(a).view()[i..]);                      // above `i`, `a` is untouched
    ghost value_split(a.view(), i);
    ghost value_split(old(a).view(), i);
    c
}

/// Subtracts `b` from `a` into `r`, all three of one length, and returns the borrow out of the top limb. A borrow
/// means `a < b`, and `r` then holds `a - b + BASE.pow(r.len())`.
/// One `sbcs` per limb.
pub fn bn_sub_n(r: &mut [u64], a: &[u64], b: &[u64]) -> (bw: bool)
    requires a.len() == r.len() && b.len() == r.len()
    ensures r.len() == old(r).len()
    ensures value(r.view()) + value(b.view()) == value(a.view()) + bw as Nat * BASE.pow(r.len())
{
    let mut bw = false;
    for i in 0..r.len()
        invariant len: r.len() == old(r).len()
        invariant diff: value(r.view()[..i]) + value(b.view()[..i]) == value(a.view()[..i]) + bw as Nat * BASE.pow(i)
    {
        let (d, bw1) = a[i].borrowing_sub(b[i], bw);
        assert limb: d + b[i] + bw as Nat == a[i] + bw1 as Nat * BASE;     // `borrowing_sub`'s contract, named
        // The borrow step: `diff` one limb on, with `d` as limb i and `bw1` taken from weight BASE.pow(i + 1).
        ghost calc {
            value(r.view()[..i].push(d)) + value(b.view()[..i + 1]);
            == value(r.view()[..i]) + value(b.view()[..i]) + (d + b[i]) * BASE.pow(i)
                by simp([value_push, Seq::take_succ, Int::add_mul]);
            == value(a.view()[..i]) + bw as Nat * BASE.pow(i) + (d + b[i]) * BASE.pow(i) by diff;
            == value(a.view()[..i]) + (d + b[i] + bw as Nat) * BASE.pow(i) by simp([Int::add_mul]);
            == value(a.view()[..i]) + (a[i] + bw1 as Nat * BASE) * BASE.pow(i) by limb;
            == value(a.view()[..i + 1]) + bw1 as Nat * BASE.pow(i + 1)
                by simp([value_push, Seq::take_succ, Int::add_mul, Int::mul_assoc, Nat::pow_succ]);
        }
        r[i] = d;
        bw = bw1;
    }
    bw
}

/// `r = a - b` for numbers of one length. Traps when `b > a`, as Rust's `-` does on an underflow.
/// Cost of `bn_sub_n`, and one branch.
pub fn bn_sub(r: &mut [u64], a: &[u64], b: &[u64]) with trap
    requires a.len() == r.len() && b.len() == r.len()
    ok_if value(b.view()) <= value(a.view())
    ensures r.len() == old(r).len()
    ensures value(r.view()) + value(b.view()) == value(a.view())
{
    if bn_sub_n(r, a, b) {
        ghost value_lt(r.view());             // `r < BASE.pow(r.len())`: a borrow means `b > a`, which `ok_if` excludes
        trap(TrapKind::Overflow);
    }
}

// ---- Multiplying and dividing by one limb ----------------------------------------------------------------------

/// Multiplies `a` in place by the limb `m` and returns the limb that falls off the top.
/// One `mul`, one `umulh`, one `adds` and one `cinc` per limb.
pub fn bn_mul_1(a: &mut [u64], m: u64) -> (hi: u64)
    ensures a.len() == old(a).len()
    ensures value(a.view()) + hi * BASE.pow(a.len()) == value(old(a).view()) * m
{
    let mut carry = 0;
    for i in 0..a.len()
        invariant len: a.len() == old(a).len()
        invariant rest: forall j in i..a.len() { a[j] == old(a)[j] }
        invariant prod: value(a.view()[..i]) + carry * BASE.pow(i) == value(old(a).view()[..i]) * m
    {
        let (p0, p1) = a[i].widening_mul(m);
        let (lo, c) = p0.overflowing_add(carry);
        assert room: p1 < u64::MAX by mul_hi_room(a[i], m);              // so `p1 + 1` cannot overflow
        assert limb: lo + (p1 + c as Nat) * BASE == a[i] * m + carry;   // the two contracts, added
        // The carry step: `prod` one limb on, with `lo` as limb i and `p1 + c` at weight BASE.pow(i + 1).
        ghost calc {
            value(a.view()[..i].push(lo)) + (p1 + c as Nat) * BASE.pow(i + 1);
            == value(a.view()[..i]) + (lo + (p1 + c as Nat) * BASE) * BASE.pow(i)
                by simp([value_push, Nat::pow_succ, Int::add_mul, Int::mul_assoc]);
            == value(a.view()[..i]) + (a[i] * m + carry) * BASE.pow(i) by limb;
            == value(a.view()[..i]) + carry * BASE.pow(i) + a[i] * m * BASE.pow(i) by simp([Int::add_mul]);
            == value(old(a).view()[..i]) * m + a[i] * m * BASE.pow(i) by prod;
            == value(old(a).view()[..i + 1]) * m
                by simp([value_push, Seq::take_succ, Int::add_mul, Int::mul_comm, rest]);
        }
        a[i] = lo;
        carry = p1 + c as u64;
    }
    carry
}

/// One step of schoolbook division by a half-limb divisor: the two-limb number `(r, x)` over `d`.
/// Two `udiv`, two `msub`, two shifts and two `orr`s (A64 has no 128-by-64 divide).
fn div_limb(r: u64, x: u64, d: u64) -> (q: u64, rem: u64)
    requires 0 < d && d <= u32::MAX && r < d
    ensures r * BASE + x == q * d + rem && rem < d
{
    let hi = u32::narrow(x >> 32);              // literal shift amount defaults to `u32`
    let lo = u32::truncate(x);                  // keeps the low bits: dropping the others is the point
    let t1 = (r << 32) | hi as u64;             // `r < d`, a half-limb, so no bit leaves: this is `r * 2.pow(32) + hi`
    let (q1, r1) = (t1 / d, t1 % d);
    let t0 = (r1 << 32) | lo as u64;
    let (q0, r0) = (t0 / d, t0 % d);
    assert parts: x == hi * 2.pow(32) + lo && t1 == r * 2.pow(32) + hi && t0 == r1 * 2.pow(32) + lo by bv;
    // `t1 < d * 2.pow(32)` because `r < d`, so the quotient digit fits a half-limb; likewise `t0`, because `r1 < d`.
    // No tactic finds the division laws: they are named.
    assert digits: q1 < 2.pow(32) && q0 < 2.pow(32) by crush([parts, Nat::mod_lt, Nat::div_lt_of_lt_mul]);
    let q = (q1 << 32) | q0;
    assert joined: q == q1 * 2.pow(32) + q0 by bv;                      // by `digits`, no bit is lost or overlaps
    ghost calc {
        r * BASE + x;
        == (r * 2.pow(32) + hi) * 2.pow(32) + lo by simp([parts, Int::add_mul, Int::mul_assoc]);
        == (q1 * d + r1) * 2.pow(32) + lo by simp([parts, Nat::div_add_mod]);
        == q1 * 2.pow(32) * d + (r1 * 2.pow(32) + lo) by simp([Int::add_mul, Int::mul_right_comm]);
        == q1 * 2.pow(32) * d + q0 * d + r0 by simp([parts, Nat::div_add_mod]);
        == q * d + r0 by simp([joined, Int::add_mul]);
    }
    (q, r0)
}

/// Divides `a` in place by `d` and returns the remainder; decimal printing calls it with `d = 10.pow(9)`.
/// Cost of `div_limb` per limb, from the top.
pub fn bn_divrem_1(a: &mut [u64], d: u32) -> (rem: u32)
    requires d != 0
    ensures a.len() == old(a).len()
    ensures value(a.view()) * d + rem == value(old(a).view()) && rem < d
{
    let d64 = d as u64;
    let mut r = 0;
    let mut i = a.len();
    while i != 0
        invariant len: a.len() == old(a).len()
        invariant bounded: i <= a.len()
        invariant below: forall j in 0..i { a[j] == old(a)[j] }
        invariant quot: value(a.view()[i..]) * d + r == value(old(a).view()[i..])
        invariant small: r < d
        decreases i
    {
        let k = i - 1;
        let (q, r1) = div_limb(r, a[k], d64);
        assert digit: r * BASE + a[k] == q * d + r1;                        // `div_limb`'s contract, named
        // The digit step: `quot` one limb down, with `q` as limb k and `r1` as the remainder so far.
        ghost calc {
            value(a.view().set(k, q)[k..]) * d + r1;
            == (q + BASE * value(a.view()[i..])) * d + r1 by simp([value]);     // the limbs above k stay
            == q * d + r1 + BASE * (value(a.view()[i..]) * d) by simp([Int::add_mul, Int::mul_assoc]);
            == r * BASE + a[k] + BASE * (value(a.view()[i..]) * d) by digit;
            == a[k] + BASE * (value(a.view()[i..]) * d + r) by simp([Int::mul_add, Int::mul_comm]);
            == a[k] + BASE * value(old(a).view()[i..]) by quot;
            == value(old(a).view()[k..]) by simp([value, below]);               // `a[k]` is still `old(a)[k]`
        }
        a[k] = q;
        r = r1;
        i = k;
    }
    u32::narrow(r)                                                          // `r < d`, so it fits
}
