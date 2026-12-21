//! Exact arbitrary-precision natural numbers (`kernel/bignat.tl`).
//!
//! Canonical little-endian base-`2^32` representation (`0` has `limbs.len() == 0`, no trailing
//! zero limbs) matching Lean 4 `Nat` semantics (saturating `sub`, `div`/`rem` by `0` -> `(0, a)`),
//! with O(1)-limb `2^k` shifts/powers, 9-digit decimal chunking, and Knuth Algorithm D division.
//!
//! Every operation returns the exact value. `mul`, `div_rem`, `div`, `rem`, `gcd`, `shl` and `pow`
//! return `None` when the value would not fit in `MAX_NAT_LIMBS`; nothing is ever truncated.

use lang::bool::bool;
use lang::cmp::Eq;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;

/// Largest numeral in 32-bit limbs: Lean 4.35's default `LEAN_NAT_MAX_SIZE` of 128 MiB.
pub(crate) const MAX_NAT_LIMBS: usize = 33_554_432usize;
/// Bit width of `MAX_NAT_LIMBS` limbs.
pub(crate) const MAX_SHIFT_BITS: u64 = 1_073_741_824u64;
const DEC_CHUNK_BASE: u32 = 1_000_000_000u32;

/// Canonical arbitrary-precision natural number in base `2^32` (little-endian, no trailing zeros).
#[derive(Clone, Eq)]
pub struct BigNat {
    pub limbs: Vec<u32>,
}

impl Drop for BigNat {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let BigNat { limbs } = self;
        let _ = limbs;
    }
}

pub(crate) fn trim_limbs_len(limbs: &[u32]) -> (n: usize)
    ensures (n as Nat) <= limbs.view().len()
    ensures forall k: Nat { (n as Nat) <= k && k < limbs.view().len() ==> (limbs.view().index_at(k) as Nat) == 0 }
    ensures (n as Nat) > 0 ==> (limbs.view().index_at((n as Nat) - 1) as Nat) != 0
{
    let mut n = limbs.len();
    while n > 0usize && limbs[n - 1usize] == 0u32
        invariant (n as Nat) <= limbs.view().len()
        invariant forall k: Nat { (n as Nat) <= k && k < limbs.view().len() ==> (limbs.view().index_at(k) as Nat) == 0 }
        decreases n
    {
        n -= 1usize;
    }
    n
}

fn trim_limbs_vec(mut limbs: Vec<u32>) -> (r: Vec<u32>)
    ensures r.view().len() <= limbs.view().len()
    ensures forall k: Nat { k < r.view().len() ==> r.view().index_at(k) == limbs.view().index_at(k) }
    ensures forall k: Nat { r.view().len() <= k && k < limbs.view().len() ==> (limbs.view().index_at(k) as Nat) == 0 }
    ensures r.view().len() > 0 ==> (r.view().index_at(r.view().len() - 1) as Nat) != 0
{
    let tn = trim_limbs_len(limbs.as_slice());
    limbs.truncate(tn);
    limbs
}

pub(crate) fn trim_limbs(limbs: &mut Vec<u32>) {
    let n = trim_limbs_len(limbs.as_slice());
    limbs.truncate(n);
}

fn clz32(x: u32) -> u32 {
    if x == 0u32 { return 32u32; }
    let mut v = x;
    let mut n: u32 = 0u32;
    if (v & 0xffff_0000u32) == 0u32 { n += 16u32; v <<= 16u32; }
    if (v & 0xff00_0000u32) == 0u32 { n += 8u32; v <<= 8u32; }
    if (v & 0xf000_0000u32) == 0u32 { n += 4u32; v <<= 4u32; }
    if (v & 0xc000_0000u32) == 0u32 { n += 2u32; v <<= 2u32; }
    if (v & 0x8000_0000u32) == 0u32 { n += 1u32; }
    n
}

fn mul_add_u32_in_place(limbs: &mut Vec<u32>, mul_v: u32, add_v: u32) with Alloc {
    let mut carry: u64 = add_v as u64;
    let m: u64 = mul_v as u64;
    for i in 0usize..limbs.len()
        invariant carry <= 0xffff_ffffu64
    {
        let prod = (limbs[i] as u64) * m + carry;
        let lo = u32::truncate(prod);
        limbs[i] = lo;
        carry = prod >> 32u32;
    }
    if carry != 0u64 { limbs.push(u32::truncate(carry)); }
}

fn div_rem_u32_in_place(limbs: &mut Vec<u32>, d: u32) -> u32 {
    if d == 0u32 { return 0u32; }
    let mut rem: u64 = 0u64;
    let d64 = d as u64;
    let mut i = limbs.len();
    while i > 0usize
        invariant i <= limbs.len()
        decreases i
    {
        i -= 1usize;
        let cur = (rem << 32u32) | (limbs[i] as u64);
        let q = u32::truncate(cur / d64);
        rem = cur % d64;
        limbs[i] = q;
    }
    trim_limbs(limbs);
    u32::truncate(rem)
}

fn push_u32_dec(out: &mut Vec<u8>, val: u32, pad9: bool) with Alloc {
    let mut buf: [u8; 9usize] = [48u8; 9usize];
    let mut v = val;
    let mut n: usize = 0usize;
    if pad9 {
        for idx in 0usize..9usize {
            buf[idx] = 48u8 + u8::truncate(v % 10u32);
            v /= 10u32;
        }
        n = 9usize;
    } else if v == 0u32 {
        out.push(48u8);
        return;
    } else {
        while v > 0u32 && n < 9usize
            invariant n <= 9usize
            decreases v
        {
            buf[n] = 48u8 + u8::truncate(v % 10u32);
            v /= 10u32;
            n += 1usize;
        }
    }
    if n > 9usize { return; }
    while n > 0usize
        invariant n <= 9usize
        decreases n
    {
        n -= 1usize;
        out.push(buf[n]);
    }
}

pub(crate) fn shl_limbs(src: &[u32], word_shift: usize, bit_shift: u32, extra_top: bool) -> Vec<u32> with Alloc
    requires word_shift <= 33_554_432usize && src.len() <= 33_554_432usize && bit_shift < 32u32
{
    let len = src.len();
    let mut out: Vec<u32> = Vec::with_capacity(word_shift + len + 1usize);
    for _ in 0usize..word_shift { out.push(0u32); }
    if bit_shift == 0u32 {
        for i in 0usize..len { out.push(src[i]); }
        if extra_top { out.push(0u32); }
        return out;
    }
    let rs = 32u32 - bit_shift;
    let mut carry: u32 = 0u32;
    for i in 0usize..len {
        let cur = src[i];
        out.push((cur << bit_shift) | carry);
        carry = cur >> rs;
    }
    if extra_top || carry != 0u32 { out.push(carry); }
    out
}

pub(crate) fn shr_limbs(src: &[u32], start: usize, len: usize, bit_shift: u32) -> (out: Vec<u32>) with Alloc
    requires start <= src.len() && len <= src.len() - start && bit_shift < 32u32
    ensures out.view().len() <= (len as Nat)
    ensures out.view().len() > 0 ==> (out.view().index_at(out.view().len() - 1) as Nat) != 0
    ensures (bit_shift as Nat) == 0 ==> forall k: Nat { k < out.view().len() ==> out.view().index_at(k) == src.view().index_at((start as Nat) + k) }
{
    let mut out: Vec<u32> = Vec::with_capacity(len);
    if bit_shift == 0u32 {
        for i in 0usize..len
            invariant (i as Nat) <= (len as Nat)
            invariant out.view().len() == (i as Nat)
            invariant forall k: Nat { k < (i as Nat) ==> out.view().index_at(k) == src.view().index_at((start as Nat) + k) }
        { out.push(src[start + i]); }
    } else {
        let ls = 32u32 - bit_shift;
        for i in 0usize..len
            invariant (i as Nat) <= (len as Nat)
            invariant out.view().len() == (i as Nat)
        {
            let lo = src[start + i] >> bit_shift;
            let hi = if i + 1usize < len { u32::truncate((src[start + (i + 1usize)] as u64) << ls) } else { 0u32 };
            out.push(lo | hi);
        }
    }
    let tn = trim_limbs_len(out.as_slice());
    out.truncate(tn);
    out
}

impl BigNat {
    pub fn zero() -> (r: BigNat)
        ensures crate::proofs::bignat_sound::bignat_limbs(r) == Seq::empty()
            && crate::proofs::bignat_sound::bignat_denote(r) == 0
            && crate::proofs::bignat_sound::bignat_wf(crate::proofs::bignat_sound::bignat_limbs(r))
    { BigNat { limbs: Vec::new() } }

    pub fn one() -> (r: BigNat) with Alloc
        ensures crate::proofs::bignat_sound::bignat_limbs(r) == Seq::singleton(1)
            && crate::proofs::bignat_sound::bignat_denote(r) == 1
            && crate::proofs::bignat_sound::bignat_wf(crate::proofs::bignat_sound::bignat_limbs(r))
    {
        let mut limbs: Vec<u32> = Vec::with_capacity(1usize);
        limbs.push(1u32);
        BigNat { limbs: limbs }
    }

    pub fn from_u64(v: u64) -> (r: BigNat) with Alloc
        ensures v == 0u64 ==> (crate::proofs::bignat_sound::bignat_limbs(r) == Seq::empty()
            && crate::proofs::bignat_sound::bignat_denote(r) == 0
            && crate::proofs::bignat_sound::bignat_wf(crate::proofs::bignat_sound::bignat_limbs(r)))
        ensures r.limbs.view().len() <= 2
        ensures crate::proofs::bignat_sound::limbs_bounded(crate::proofs::bignat_sound::bignat_limbs(r))
        ensures r.limbs.view().len() > 0 ==> (r.limbs.view().index_at(0) as Nat) == (v as Nat) % crate::proofs::bignat_sound::BIGNAT_RADIX
    {
        if v == 0u64 { return BigNat::zero(); }
        let lo = u32::truncate(v);
        let hi = u32::truncate(v >> 32u32);
        let mut limbs: Vec<u32> = Vec::with_capacity(if hi != 0u32 { 2usize } else { 1usize });
        limbs.push(lo);
        if hi != 0u32 { limbs.push(hi); }
        BigNat { limbs: limbs }
    }

    pub fn is_zero(&self) -> (r: bool)
        ensures r <==> (crate::proofs::bignat_sound::bignat_limbs(*self).len() == 0)
    {
        let ghost _l = crate::proofs::bignat_sound::limbs_to_nat(self.limbs.view());
        let res = self.limbs.len() == 0usize;
        assert(crate::proofs::bignat_sound::bignat_limbs(*self).len() == self.limbs.view().len());
        assert(res <==> (crate::proofs::bignat_sound::bignat_limbs(*self).len() == 0));
        res
    }

    pub fn to_u64_opt(&self) -> (r: Option<u64>)
        ensures self.limbs.view().len() == 0 ==> r == Option::Some(0u64)
        ensures self.limbs.view().len() == 1 ==> r == Option::Some(self.limbs.view().index_at(0) as u64)
        ensures self.limbs.view().len() == 2 ==> (crate::proofs::bignat_sound::opt_u64_tag(r) == 1
            && crate::proofs::bignat_sound::opt_u64_val(r) == (self.limbs.view().index_at(0) as Nat)
                + (self.limbs.view().index_at(1) as Nat) * crate::proofs::bignat_sound::BIGNAT_RADIX)
        ensures (self.limbs.view().len() != 0 && self.limbs.view().len() != 1 && self.limbs.view().len() != 2) ==> r == Option::None
    {
        let n = self.limbs.len();
        if n == 0usize { Option::Some(0u64) }
        else if n == 1usize { Option::Some(self.limbs[0usize] as u64) }
        else if n == 2usize { Option::Some((self.limbs[0usize] as u64) + ((self.limbs[1usize] as u64) << 32u32)) }
        else { Option::None }
    }

    pub fn to_usize_opt(&self) -> Option<usize> {
        match self.to_u64_opt() { Option::Some(v) => Option::Some(v as usize), Option::None => Option::None }
    }

    fn bit_len(&self) -> u64 {
        let n = self.limbs.len();
        if n == 0usize { return 0u64; }
        let lz = clz32(self.limbs[n - 1usize]);
        let top = if lz <= 32u32 { 32u32 - lz } else { 0u32 };
        ((n - 1usize) as u64).saturating_mul(32u64).saturating_add(top as u64)
    }

    pub fn cmp_bn(a: &BigNat, b: &BigNat) -> (r: Ordering)
        ensures (r == Ordering::Equal) ==> (a.limbs.view().len() == b.limbs.view().len()
            && forall k: Nat { k < a.limbs.view().len() ==> a.limbs.view().index_at(k) == b.limbs.view().index_at(k) })
        ensures (r == Ordering::Less) ==> (a.limbs.view().len() < b.limbs.view().len()
            || (a.limbs.view().len() == b.limbs.view().len()
                && exists p: Nat { 1 <= p && p <= a.limbs.view().len()
                    && (a.limbs.view().index_at(p - 1) as Nat) < (b.limbs.view().index_at(p - 1) as Nat)
                    && forall k: Nat { p <= k && k < a.limbs.view().len() ==> a.limbs.view().index_at(k) == b.limbs.view().index_at(k) } }))
        ensures (r == Ordering::Greater) ==> (b.limbs.view().len() < a.limbs.view().len()
            || (b.limbs.view().len() == a.limbs.view().len()
                && exists p: Nat { 1 <= p && p <= b.limbs.view().len()
                    && (b.limbs.view().index_at(p - 1) as Nat) < (a.limbs.view().index_at(p - 1) as Nat)
                    && forall k: Nat { p <= k && k < b.limbs.view().len() ==> b.limbs.view().index_at(k) == a.limbs.view().index_at(k) } }))
    {
        let la = a.limbs.len();
        let lb = b.limbs.len();
        if la < lb { return Ordering::Less; }
        if la > lb { return Ordering::Greater; }
        let mut i = la;
        while i > 0usize
            invariant (i as Nat) <= (la as Nat)
            invariant forall k: Nat { (i as Nat) <= k && k < (la as Nat) ==> a.limbs.view().index_at(k) == b.limbs.view().index_at(k) }
            invariant forall k: Nat { (i as Nat) <= k && k < (lb as Nat) ==> b.limbs.view().index_at(k) == a.limbs.view().index_at(k) }
            decreases i
        {
            i -= 1usize;
            if a.limbs[i] < b.limbs[i] { return Ordering::Less; }
            if a.limbs[i] > b.limbs[i] { return Ordering::Greater; }
        }
        Ordering::Equal
    }

    pub fn eq_bn(a: &BigNat, b: &BigNat) -> (r: bool)
        ensures r <==> (BigNat::cmp_bn(a, b) == Ordering::Equal)
    { match BigNat::cmp_bn(a, b) { Ordering::Equal => true, _ => false } }
    pub fn le_bn(a: &BigNat, b: &BigNat) -> (r: bool)
        ensures r <==> (BigNat::cmp_bn(a, b) != Ordering::Greater)
    { match BigNat::cmp_bn(a, b) { Ordering::Greater => false, _ => true } }
    pub fn lt_bn(a: &BigNat, b: &BigNat) -> (r: bool)
        ensures r <==> (BigNat::cmp_bn(a, b) == Ordering::Less)
    { match BigNat::cmp_bn(a, b) { Ordering::Less => true, _ => false } }

    pub fn from_dec_bytes(bs: &[u8]) -> Option<BigNat> with Alloc {
        let n = bs.len();
        if n == 0usize { return Option::None; }
        let mut limbs: Vec<u32> = Vec::with_capacity((n / 9usize) + 1usize);
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            decreases n - i
        {
            let mut chunk: u32 = 0u32;
            let mut mult: u32 = 1u32;
            let mut k: usize = 0usize;
            // Test-at-end: at least one digit is read, so `i` advances and the outer loop ends.
            let ghost start = i;
            loop
                invariant start <= i && i < n && k < 9usize
                decreases 9usize - k
            {
                let b = bs[i];
                if b < 48u8 || b > 57u8 { return Option::None; }
                chunk = chunk.wrapping_mul(10u32).wrapping_add((b - 48u8) as u32);
                mult = mult.wrapping_mul(10u32);
                i += 1usize;
                k += 1usize;
                if k >= 9usize || i >= n { break; }
            }
            mul_add_u32_in_place(&mut limbs, mult, chunk);
        }
        trim_limbs(&mut limbs);
        Option::Some(BigNat { limbs })
    }

    pub fn to_dec_string(&self) -> String with Alloc {
        if self.is_zero() { return String::from_str("0"); }
        let mut cur = self.limbs.clone();
        let mut chunks: Vec<u32> = Vec::with_capacity(cur.len().saturating_add(1usize));
        let mut fuel: usize = cur.len().saturating_mul(2usize).saturating_add(4usize);
        while cur.len() > 0usize && fuel > 0usize decreases fuel {
            fuel -= 1usize;
            chunks.push(div_rem_u32_in_place(&mut cur, DEC_CHUNK_BASE));
        }
        let mut out: Vec<u8> = Vec::with_capacity(chunks.len().saturating_mul(9usize));
        let mut idx = chunks.len();
        let mut first = true;
        while idx > 0usize
            invariant idx <= chunks.len()
            decreases idx
        {
            idx -= 1usize;
            push_u32_dec(&mut out, chunks[idx], !first);
            first = false;
        }
        match String::from_utf8(out) { Result::Ok(s) => s, Result::Err(_) => String::from_str("0") }
    }

    pub fn succ(&self) -> BigNat with Alloc {
        let n = self.limbs.len();
        let mut out: Vec<u32> = Vec::with_capacity(n.saturating_add(1usize));
        let mut carry: u64 = 1u64;
        for i in 0usize..n
            invariant carry <= 1u64
        {
            let s = (self.limbs[i] as u64) + carry;
            out.push(u32::truncate(s));
            carry = s >> 32u32;
        }
        if carry != 0u64 { out.push(u32::truncate(carry)); }
        BigNat { limbs: out }
    }

    pub fn pred(&self) -> BigNat with Alloc {
        if self.is_zero() { return BigNat::zero(); }
        let n = self.limbs.len();
        let mut out: Vec<u32> = Vec::with_capacity(n);
        let mut borrow: u64 = 1u64;
        for i in 0usize..n
            invariant borrow <= 1u64
        {
            let av = self.limbs[i] as u64;
            if av >= borrow { out.push(u32::truncate(av - borrow)); borrow = 0u64; }
            else { out.push(0xffff_ffffu32); borrow = 1u64; }
        }
        trim_limbs(&mut out);
        BigNat { limbs: out }
    }

    pub fn add(a: &BigNat, b: &BigNat) -> (r: BigNat) with Alloc
        ensures r.limbs.view().len() <= (if a.limbs.view().len() > b.limbs.view().len() { a.limbs.view().len() } else { b.limbs.view().len() }) + 1
    {
        let la = a.limbs.len();
        let lb = b.limbs.len();
        let n = if la > lb { la } else { lb };
        let mut out: Vec<u32> = Vec::with_capacity(n.saturating_add(1usize));
        let mut carry: u64 = 0u64;
        for i in 0usize..n
            invariant (i as Nat) <= (n as Nat)
            invariant out.view().len() == (i as Nat)
            invariant carry <= 1u64
        {
            let a32: u32 = if i < la { a.limbs[i] } else { 0u32 };
            let b32: u32 = if i < lb { b.limbs[i] } else { 0u32 };
            let av = a32 as u64;
            let bv = b32 as u64;
            let s = av + bv + carry;
            out.push(u32::truncate(s));
            carry = if s >= 4294967296u64 { 1u64 } else { 0u64 };
        }
        if carry != 0u64 {
            out.push(u32::truncate(carry));
            let res = BigNat { limbs: out };
            assert(res.limbs.view().len() == (n as Nat) + 1);
            return res;
        }
        let res = BigNat { limbs: out };
        assert(res.limbs.view().len() == (n as Nat));
        res
    }

    pub fn sub(a: &BigNat, b: &BigNat) -> (r: BigNat) with Alloc
        ensures BigNat::le_bn(a, b) ==> (crate::proofs::bignat_sound::bignat_limbs(r) == Seq::empty()
            && crate::proofs::bignat_sound::bignat_denote(r) == 0
            && crate::proofs::bignat_sound::bignat_wf(crate::proofs::bignat_sound::bignat_limbs(r)))
        ensures r.limbs.view().len() <= a.limbs.view().len()
        ensures r.limbs.view().len() > 0 ==> (r.limbs.view().index_at(r.limbs.view().len() - 1) as Nat) != 0
    {
        if BigNat::le_bn(a, b) { return BigNat::zero(); }
        let la = a.limbs.len();
        let lb = b.limbs.len();
        let base: u64 = 1u64 << 32u32;
        let mut out: Vec<u32> = Vec::with_capacity(la);
        let mut borrow: u64 = 0u64;
        for i in 0usize..la
            invariant (i as Nat) <= (la as Nat)
            invariant out.view().len() == (i as Nat)
            invariant borrow <= 1u64
        {
            let a32: u32 = a.limbs[i];
            let b32: u32 = if i < lb { b.limbs[i] } else { 0u32 };
            let av = a32 as u64;
            let bv = b32 as u64;
            let sv = bv + borrow;
            if av >= sv { out.push(u32::truncate(av - sv)); borrow = 0u64; }
            else { out.push(u32::truncate(base + av - sv)); borrow = 1u64; }
        }
        let out = trim_limbs_vec(out);
        BigNat { limbs: out }
    }

    /// `a * b`, or `None` when the product exceeds `MAX_NAT_LIMBS`.
    pub fn mul(a: &BigNat, b: &BigNat) -> Option<BigNat> with Alloc {
        if a.is_zero() || b.is_zero() { return Option::Some(BigNat::zero()); }
        let la = a.limbs.len();
        let lb = b.limbs.len();
        // A product of `la`- and `lb`-limb numbers has at least `la + lb - 1` limbs.
        if la > MAX_NAT_LIMBS || lb > MAX_NAT_LIMBS || la + lb > MAX_NAT_LIMBS + 1usize { return Option::None; }
        let mut out: Vec<u32> = Vec::filled(la + lb, 0u32);
        for i in 0usize..la {
            let ai = a.limbs[i] as u64;
            if ai == 0u64 { continue; }
            let mut carry: u64 = 0u64;
            for j in 0usize..lb
                invariant carry <= 0xffff_ffffu64
            {
                let prod = ai * (b.limbs[j] as u64) + (out[i + j] as u64) + carry;
                let lo = u32::truncate(prod);
                out[i + j] = lo;
                carry = prod >> 32u32;
            }
            let c32 = u32::truncate(carry);
            out[i + lb] = c32;
        }
        trim_limbs(&mut out);
        if out.len() > MAX_NAT_LIMBS { return Option::None; }
        Option::Some(BigNat { limbs: out })
    }

    /// `(a / b, a % b)` (`b == 0` gives `(0, a)`), or `None` when `a` exceeds `MAX_NAT_LIMBS`.
    pub fn div_rem(a: &BigNat, b: &BigNat) -> Option<(BigNat, BigNat)> with Alloc {
        if b.is_zero() { return Option::Some((BigNat::zero(), a.clone())); }
        match BigNat::cmp_bn(a, b) {
            Ordering::Less => return Option::Some((BigNat::zero(), a.clone())),
            Ordering::Equal => return Option::Some((BigNat::one(), BigNat::zero())),
            Ordering::Greater => {}
        }
        let n = b.limbs.len();
        if n == 1usize {
            let mut q = a.limbs.clone();
            let r = div_rem_u32_in_place(&mut q, b.limbs[0usize]);
            let r_bn = if r == 0u32 { BigNat::zero() } else { BigNat::from_u64(r as u64) };
            return Option::Some((BigNat { limbs: q }, r_bn));
        }
        // Knuth Algorithm D (normalized base 2^32 long division). Past the size guard, the `None`
        // exits are unreachable for canonical operands with `b < a`.
        let alen = a.limbs.len();
        if n < 2usize || alen > MAX_NAT_LIMBS || alen < n { return Option::None; }
        let m = alen - n;
        let s = clz32(b.limbs[n - 1usize]);
        if s >= 32u32 { return Option::None; }
        let vn = shl_limbs(b.limbs.as_slice(), 0usize, s, false);
        let mut un = shl_limbs(a.limbs.as_slice(), 0usize, s, true);
        if vn.len() < n || un.len() <= m + n { return Option::None; }
        let mut q: Vec<u32> = Vec::filled(m + 1usize, 0u32);
        let vn1 = vn[n - 1usize] as u64;
        if vn1 == 0u64 { return Option::None; }
        let vn2 = vn[n - 2usize] as u64;
        let base: u64 = 1u64 << 32u32;

        let mut jj = m + 1usize;
        while jj > 0usize
            invariant jj <= m + 1usize
            decreases jj
        {
            jj -= 1usize;
            let j = jj;
            let top2 = ((un[j + n] as u64) << 32u32) | (un[j + (n - 1usize)] as u64);
            let mut qhat = top2 / vn1;
            let mut rhat = top2 % vn1;
            let mut tries: u32 = 3u32;
            while tries > 0u32
                && (qhat >= base || qhat.wrapping_mul(vn2) > (rhat << 32u32).wrapping_add(un[j + (n - 2usize)] as u64))
                decreases tries
            {
                tries -= 1u32;
                qhat = qhat.wrapping_sub(1u64);
                rhat = rhat.wrapping_add(vn1);
                if rhat >= base { break; }
            }
            let mut carry: u64 = 0u64;
            let mut borrow: u64 = 0u64;
            for i in 0usize..n
                invariant carry <= 0xffff_ffffu64 && borrow <= 1u64
            {
                let p = qhat.wrapping_mul(vn[i] as u64).wrapping_add(carry);
                carry = p >> 32u32;
                let uv32: u32 = un[j + i];
                let uv = uv32 as u64;
                let sv = (p & 0xffff_ffffu64) + borrow;
                if uv >= sv {
                    let d = u32::truncate(uv - sv);
                    un[j + i] = d;
                    borrow = 0u64;
                } else {
                    let d = u32::truncate(base + uv - sv);
                    un[j + i] = d;
                    borrow = 1u64;
                }
            }
            let u_top32: u32 = un[j + n];
            let u_top = u_top32 as u64;
            let top_sub = carry + borrow;
            if u_top < top_sub {
                qhat = qhat.wrapping_sub(1u64);
                let dt = u32::truncate(base.wrapping_add(u_top).wrapping_sub(top_sub));
                un[j + n] = dt;
                let mut ac: u64 = 0u64;
                for i in 0usize..n
                    invariant ac <= 1u64
                {
                    let sum = (un[j + i] as u64) + (vn[i] as u64) + ac;
                    let lo = u32::truncate(sum);
                    un[j + i] = lo;
                    ac = sum >> 32u32;
                }
                let ft = u32::truncate((un[j + n] as u64) + ac);
                un[j + n] = ft;
            } else {
                let dt = u32::truncate(u_top - top_sub);
                un[j + n] = dt;
            }
            let qj = u32::truncate(qhat);
            q[j] = qj;
        }
        trim_limbs(&mut q);
        let rem = shr_limbs(un.as_slice(), 0usize, n, s);
        Option::Some((BigNat { limbs: q }, BigNat { limbs: rem }))
    }

    pub fn div(a: &BigNat, b: &BigNat) -> Option<BigNat> with Alloc {
        match BigNat::div_rem(a, b) { Option::Some((q, _)) => Option::Some(q), Option::None => Option::None }
    }
    pub fn rem(a: &BigNat, b: &BigNat) -> Option<BigNat> with Alloc {
        match BigNat::div_rem(a, b) { Option::Some((_, r)) => Option::Some(r), Option::None => Option::None }
    }

    /// `a << shift`, or `None` when the result exceeds `MAX_NAT_LIMBS`.
    pub fn shl(a: &BigNat, shift: &BigNat) -> Option<BigNat> with Alloc {
        if a.is_zero() { return Option::Some(BigNat::zero()); }
        if shift.is_zero() { return Option::Some(a.clone()); }
        if a.limbs.len() > MAX_NAT_LIMBS { return Option::None; }
        let s_bits: u64 = match shift.to_u64_opt() {
            Option::Some(v) => v,
            Option::None => return Option::None,
        };
        if s_bits > MAX_SHIFT_BITS { return Option::None; }
        let words = (s_bits >> 5u32) as usize;
        if words > MAX_NAT_LIMBS || words + a.limbs.len() > MAX_NAT_LIMBS { return Option::None; }
        let mut out = shl_limbs(a.limbs.as_slice(), words, u32::truncate(s_bits) & 31u32, false);
        trim_limbs(&mut out);
        if out.len() > MAX_NAT_LIMBS { return Option::None; }
        Option::Some(BigNat { limbs: out })
    }

    pub fn shr(a: &BigNat, shift: &BigNat) -> (r: BigNat) with Alloc
        ensures a.is_zero() ==> (crate::proofs::bignat_sound::bignat_limbs(r) == Seq::empty()
            && crate::proofs::bignat_sound::bignat_denote(r) == 0
            && crate::proofs::bignat_sound::bignat_wf(crate::proofs::bignat_sound::bignat_limbs(r)))
        ensures (!a.is_zero() && shift.is_zero()) ==> r == *a
        ensures (!shift.is_zero() && shift.to_u64_opt() == Option::None) ==> (crate::proofs::bignat_sound::bignat_limbs(r) == Seq::empty()
            && crate::proofs::bignat_sound::bignat_denote(r) == 0
            && crate::proofs::bignat_sound::bignat_wf(crate::proofs::bignat_sound::bignat_limbs(r)))
        ensures (!shift.is_zero() && crate::proofs::bignat_sound::opt_u64_tag(shift.to_u64_opt()) == 1
            && crate::proofs::bignat_sound::opt_u64_val(shift.to_u64_opt()) / 32 >= a.limbs.view().len())
                ==> (crate::proofs::bignat_sound::bignat_limbs(r) == Seq::empty()
                    && crate::proofs::bignat_sound::bignat_denote(r) == 0
                    && crate::proofs::bignat_sound::bignat_wf(crate::proofs::bignat_sound::bignat_limbs(r)))
        ensures r.limbs.view().len() <= a.limbs.view().len()
        ensures (!shift.is_zero() && r.limbs.view().len() > 0)
            ==> (r.limbs.view().index_at(r.limbs.view().len() - 1) as Nat) != 0
    {
        if a.is_zero() { return BigNat::zero(); }
        if shift.is_zero() { return a.clone(); }
        match shift.to_u64_opt() {
            Option::None => BigNat::zero(),
            Option::Some(s_bits) => {
                let ws = s_bits >> 5u32;
                if ws >= (a.limbs.len() as u64) { return BigNat::zero(); }
                let start = ws as usize;
                let out = shr_limbs(a.limbs.as_slice(), start, a.limbs.len() - start, u32::truncate(s_bits) & 31u32);
                BigNat { limbs: out }
            }
        }
    }

    /// `base ^ exp`, or `None` when the result exceeds `MAX_NAT_LIMBS`.
    pub fn pow(base: &BigNat, exp: &BigNat) -> Option<BigNat> with Alloc {
        if exp.is_zero() { return Option::Some(BigNat::one()); }
        if base.is_zero() { return Option::Some(BigNat::zero()); }
        if base.limbs.len() == 1usize && base.limbs[0usize] == 1u32 { return Option::Some(BigNat::one()); }
        if base.limbs.len() == 1usize && base.limbs[0usize] == 2u32 {
            let one = BigNat::one();
            return BigNat::shl(&one, exp);
        }
        // The result has more than `(base.bit_len() - 1) * exp` bits.
        let e: u64 = match exp.to_u64_opt() { Option::Some(v) => v, Option::None => return Option::None };
        let base_bits = base.bit_len();
        if base_bits < 2u64 || e > MAX_SHIFT_BITS / (base_bits - 1u64) { return Option::None; }
        // Square-and-multiply: `acc` and `cur` never exceed the result, so a failed
        // multiplication means the result itself is over the limit.
        let total_bits = exp.bit_len();
        let mut acc = BigNat::one();
        let mut cur = base.clone();
        let mut bit_idx: u64 = 0u64;
        while bit_idx < total_bits
            invariant bit_idx <= total_bits
            decreases total_bits - bit_idx
        {
            let wi = (bit_idx >> 5u32) as usize;
            if wi >= exp.limbs.len() { return Option::None; }
            if ((exp.limbs[wi] >> u32::truncate(bit_idx & 31u64)) & 1u32) != 0u32 {
                acc = match BigNat::mul(&acc, &cur) { Option::Some(v) => v, Option::None => return Option::None };
            }
            bit_idx += 1u64;
            if bit_idx < total_bits {
                cur = match BigNat::mul(&cur, &cur) { Option::Some(v) => v, Option::None => return Option::None };
            }
        }
        Option::Some(acc)
    }

    pub fn land(a: &BigNat, b: &BigNat) -> BigNat with Alloc {
        let n = if a.limbs.len() < b.limbs.len() { a.limbs.len() } else { b.limbs.len() };
        let mut out: Vec<u32> = Vec::with_capacity(n);
        for i in 0usize..n { out.push(a.limbs[i] & b.limbs[i]); }
        trim_limbs(&mut out);
        BigNat { limbs: out }
    }

    pub fn lor(a: &BigNat, b: &BigNat) -> BigNat with Alloc {
        let la = a.limbs.len();
        let lb = b.limbs.len();
        let n = if la > lb { la } else { lb };
        let mut out: Vec<u32> = Vec::with_capacity(n);
        for i in 0usize..n {
            let av = if i < la { a.limbs[i] } else { 0u32 };
            let bv = if i < lb { b.limbs[i] } else { 0u32 };
            out.push(av | bv);
        }
        BigNat { limbs: out }
    }

    pub fn lxor(a: &BigNat, b: &BigNat) -> BigNat with Alloc {
        let la = a.limbs.len();
        let lb = b.limbs.len();
        let n = if la > lb { la } else { lb };
        let mut out: Vec<u32> = Vec::with_capacity(n);
        for i in 0usize..n {
            let av = if i < la { a.limbs[i] } else { 0u32 };
            let bv = if i < lb { b.limbs[i] } else { 0u32 };
            out.push(av ^ bv);
        }
        trim_limbs(&mut out);
        BigNat { limbs: out }
    }

    /// `gcd a b`, or `None` when an operand exceeds `MAX_NAT_LIMBS`.
    pub fn gcd(a: &BigNat, b: &BigNat) -> Option<BigNat> with Alloc + div {
        let mut x = a.clone();
        let mut y = b.clone();
        while !y.is_zero() {
            let r = match BigNat::rem(&x, &y) { Option::Some(v) => v, Option::None => return Option::None };
            x = y;
            y = r;
        }
        Option::Some(x)
    }
}
