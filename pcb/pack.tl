//! Packed `Nat` bitsets and fixed-width slot maps (`pcb/pack.tl`).
//!
//! Ghost-only/packed state primitives bound 1-to-1 to `pcb/lean/Radix.lean`
//! (`Pcb.bits*`, `Pcb.pack*`). Every operation executes via GMP-accelerated `Nat.shiftLeft`,
//! `Nat.shiftRight`, `Nat.land`, `Nat.lor`, `Nat.xor`, and `Nat.beq`, keeping linearity masks,
//! per-block site coverage, region kill masks, and liveness sets compact in kernel reduction.

use lang::ghost_num::Nat;
use lang::option::Option;

/// Empty packed `Nat` bitset (`0`, matching `Pcb.bitsEmpty`).
pub ghost const BITS_EMPTY: Nat = 0;

/// Single-bit mask `2^i` via GMP-accelerated `Nat.shiftLeft` (`Pcb.bitsBit`).
#[kernel("Pcb.bitsBit")]
pub ghost fn bits_bit(i: Nat) -> (mask: Nat)
    ensures mask == 2.pow(i);

/// Low `width`-bit mask `2^width - 1` (`Pcb.bitsMask`).
#[kernel("Pcb.bitsMask")]
pub ghost fn bits_mask(width: Nat) -> (mask: Nat)
    ensures mask + 1 == 2.pow(width);

/// O(1) bit test `(bs >> i) & 1 == 1` on packed `Nat` bitset `bs` (`Pcb.bitsTest`).
#[kernel("Pcb.bitsTest")]
pub ghost fn bits_test(bs: Nat, i: Nat) -> bool;

/// Sets bit `i` in packed `Nat` bitset `bs` (`Pcb.bitsSet`).
#[kernel("Pcb.bitsSet")]
pub ghost fn bits_set(bs: Nat, i: Nat) -> (out: Nat)
    ensures bits_test(out, i) == true;

/// Clears bit `i` in packed `Nat` bitset `bs` using pure GMP `xor`/`land` (`Pcb.bitsClear`).
#[kernel("Pcb.bitsClear")]
pub ghost fn bits_clear(bs: Nat, i: Nat) -> (out: Nat)
    ensures bits_test(out, i) == false;

/// Bitwise union `a | b` of two packed `Nat` bitsets (`Pcb.bitsUnion`).
#[kernel("Pcb.bitsUnion")]
pub ghost fn bits_union(a: Nat, b: Nat) -> Nat;

/// Bitwise intersection `a & b` of two packed `Nat` bitsets (`Pcb.bitsInter`).
#[kernel("Pcb.bitsInter")]
pub ghost fn bits_inter(a: Nat, b: Nat) -> Nat;

/// Bitwise difference `a \ kill` (`a ^ (a & kill)`) on packed `Nat` bitsets (`Pcb.bitsDiff`).
#[kernel("Pcb.bitsDiff")]
pub ghost fn bits_diff(a: Nat, kill: Nat) -> Nat;

/// Disjointness check `(a & b) == 0` on packed `Nat` bitsets (`Pcb.bitsDisjoint`).
#[kernel("Pcb.bitsDisjoint")]
pub ghost fn bits_disjoint(a: Nat, b: Nat) -> (disj: bool)
    ensures disj <==> (bits_inter(a, b) == 0);

/// Subset check `(a & b) == a` on packed `Nat` bitsets (`Pcb.bitsSubset`).
#[kernel("Pcb.bitsSubset")]
pub ghost fn bits_subset(a: Nat, b: Nat) -> (sub: bool)
    ensures sub <==> (bits_inter(a, b) == a);

/// Reads fixed-width `bits`-bit unsigned slot `idx` from packed `Nat` map `m` (`Pcb.packGetRaw`).
#[kernel("Pcb.packGetRaw")]
pub ghost fn pack_get_raw(bits: Nat, m: Nat, idx: Nat) -> (slot: Nat)
    ensures bits > 0 ==> slot < 2.pow(bits);

/// Writes fixed-width `bits`-bit unsigned slot `idx` in packed `Nat` map `m` (`Pcb.packSetRaw`).
#[kernel("Pcb.packSetRaw")]
pub ghost fn pack_set_raw(bits: Nat, m: Nat, idx: Nat, val: Nat) -> Nat;

/// Reads by-value `Option<Nat>` from a `bits`-bit packed slot map (`0` = `None`, `v + 1` = `Some(v)`, `Pcb.packGetOpt`).
#[kernel("Pcb.packGetOpt")]
pub ghost fn pack_get_opt(bits: Nat, m: Nat, idx: Nat) -> Option<Nat>;

/// Writes `Option<Nat>` into a `bits`-bit packed slot map (`0` = `None`, `v + 1` = `Some(v)`, `Pcb.packSetOpt`).
#[kernel("Pcb.packSetOpt")]
pub ghost fn pack_set_opt(bits: Nat, m: Nat, idx: Nat, val: Option<Nat>) -> Nat;

/// Typed ghost wrapper around a packed `Nat` bitset.
pub ghost struct BitSet(pub Nat);

impl BitSet {
    /// Empty packed bitset with all bits `false`.
    pub open(pub) fn empty() -> (s: BitSet)
        ensures s.0 == BITS_EMPTY
    {
        BitSet(BITS_EMPTY)
    }

    /// Tests whether bit `i` is set in `self`.
    pub open(pub) fn contains(self, i: Nat) -> (b: bool)
        ensures b == bits_test(self.0, i)
    {
        bits_test(self.0, i)
    }

    /// Returns `self` with bit `i` set.
    pub open(pub) fn insert(self, i: Nat) -> (s: BitSet)
        ensures s.0 == bits_set(self.0, i)
    {
        BitSet(bits_set(self.0, i))
    }

    /// Returns `self` with bit `i` cleared.
    pub open(pub) fn remove(self, i: Nat) -> (s: BitSet)
        ensures s.0 == bits_clear(self.0, i)
    {
        BitSet(bits_clear(self.0, i))
    }

    /// Union of `self` and `other`.
    pub open(pub) fn union(self, other: BitSet) -> (s: BitSet)
        ensures s.0 == bits_union(self.0, other.0)
    {
        BitSet(bits_union(self.0, other.0))
    }

    /// Difference `self \ kill`.
    pub open(pub) fn diff(self, kill: BitSet) -> (s: BitSet)
        ensures s.0 == bits_diff(self.0, kill.0)
    {
        BitSet(bits_diff(self.0, kill.0))
    }

    /// Whether `self` and `other` share no set bits.
    pub open(pub) fn is_disjoint(self, other: BitSet) -> (d: bool)
        ensures d == bits_disjoint(self.0, other.0)
    {
        bits_disjoint(self.0, other.0)
    }
}

/// Fixed-width packed `Nat` slot map with by-value `get(self, k: Nat) -> Option<Nat>` lookup.
pub ghost struct PackMap {
    /// Bit width of each fixed slot (`0` encodes `Option::None`, `v + 1` encodes `Option::Some(v)`).
    pub bits: Nat,
    /// Packed `Nat` payload storing slot `idx` at bit offset `idx * bits`.
    pub raw: Nat,
}

impl PackMap {
    /// Empty `bits`-bit slot map with every index mapped to `Option::None`.
    pub open(pub) fn empty(bits: Nat) -> (m: PackMap)
        ensures m.bits == bits && m.raw == 0
    {
        PackMap { bits, raw: 0 }
    }

    /// By-value lookup of slot `k` returning `Option<Nat>`.
    pub open(pub) fn get(self, k: Nat) -> (v: Option<Nat>)
        ensures v == pack_get_opt(self.bits, self.raw, k)
    {
        pack_get_opt(self.bits, self.raw, k)
    }

    /// Raw `bits`-bit unsigned slot value at `k`.
    pub open(pub) fn get_raw(self, k: Nat) -> (v: Nat)
        ensures v == pack_get_raw(self.bits, self.raw, k)
    {
        pack_get_raw(self.bits, self.raw, k)
    }

    /// Returns a copy of `self` with slot `k` updated to `val`.
    pub open(pub) fn set(self, k: Nat, val: Option<Nat>) -> (m: PackMap)
        ensures m.bits == self.bits && m.raw == pack_set_opt(self.bits, self.raw, k, val)
    {
        PackMap { bits: self.bits, raw: pack_set_opt(self.bits, self.raw, k, val) }
    }

    /// Returns a copy of `self` with raw `bits`-bit slot `k` updated to `val`.
    pub open(pub) fn set_raw(self, k: Nat, val: Nat) -> (m: PackMap)
        ensures m.bits == self.bits && m.raw == pack_set_raw(self.bits, self.raw, k, val)
    {
        PackMap { bits: self.bits, raw: pack_set_raw(self.bits, self.raw, k, val) }
    }
}

/// Every bit in `BITS_EMPTY` tests `false` (`Pcb.bitsTest_empty`).
#[kernel("Pcb.bitsTest_empty")]
pub law bits_test_empty(i: Nat)
    ensures bits_test(BITS_EMPTY, i) == false;

/// Testing bit `i` right after `bits_set(bs, i)` yields `true` (`Pcb.bitsTest_set_self`).
#[kernel("Pcb.bitsTest_set_self")]
pub law bits_test_set_self(bs: Nat, i: Nat)
    ensures bits_test(bits_set(bs, i), i) == true;

/// Setting bit `i` leaves every other bit `j != i` unchanged (`Pcb.bitsTest_set_ne`).
#[kernel("Pcb.bitsTest_set_ne")]
pub law bits_test_set_ne(bs: Nat, i: Nat, j: Nat)
    requires j != i
    ensures bits_test(bits_set(bs, i), j) == bits_test(bs, j);

/// Testing bit `i` right after `bits_clear(bs, i)` yields `false` (`Pcb.bitsTest_clear_self`).
#[kernel("Pcb.bitsTest_clear_self")]
pub law bits_test_clear_self(bs: Nat, i: Nat)
    ensures bits_test(bits_clear(bs, i), i) == false;

/// Clearing bit `i` leaves every other bit `j != i` unchanged (`Pcb.bitsTest_clear_ne`).
#[kernel("Pcb.bitsTest_clear_ne")]
pub law bits_test_clear_ne(bs: Nat, i: Nat, j: Nat)
    requires j != i
    ensures bits_test(bits_clear(bs, i), j) == bits_test(bs, j);

/// Reading raw slot `idx` after `pack_set_raw(bits, m, idx, val)` yields `val & bits_mask(bits)` (`Pcb.packGetRaw_set_self`).
#[kernel("Pcb.packGetRaw_set_self")]
pub law pack_get_raw_set_self(bits: Nat, m: Nat, idx: Nat, val: Nat)
    ensures pack_get_raw(bits, pack_set_raw(bits, m, idx, val), idx) == bits_inter(val, bits_mask(bits));

/// Writing raw slot `idx` leaves every distinct slot `j != idx` unchanged (`Pcb.packGetRaw_set_ne`).
#[kernel("Pcb.packGetRaw_set_ne")]
pub law pack_get_raw_set_ne(bits: Nat, m: Nat, idx: Nat, j: Nat, val: Nat)
    requires j != idx
    ensures pack_get_raw(bits, pack_set_raw(bits, m, idx, val), j) == pack_get_raw(bits, m, j);

/// Updating slot `k` of `PackMap` preserves lookups at every distinct key `j != k`.
pub law pack_map_get_raw_set_ne(m: PackMap, k: Nat, j: Nat, val: Nat)
    requires j != k
    ensures m.set_raw(k, val).get_raw(j) == m.get_raw(j)
    by crush([PackMap::set_raw, PackMap::get_raw, pack_get_raw_set_ne]);
