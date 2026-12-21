//! Pure by-value hashing traits `Hasher` and `Hash`, `FxHasher`, and primitive impls (`std/hash.tl`).
//!
//! Deliberate departure from Rust's `&mut H` hasher: `Hash::hash`
//! and `Hasher::write*` take the hasher state by value and return the updated state `H`, so hashing
//! is a pure function callable directly in specifications, struct invariants (`HashMap`), and laws.
//! All impls inside `std` are written by hand without `#[derive]`.

use crate::default::Default;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::marker::Sized;
use lang::option::{NoneError, Option};
use lang::ordering::Ordering;
use lang::result::Result;
use lang::str::str;
use lang::trap::TrapKind;
use tactics_api::attrs::simp;

/// Deterministic value-oriented hash state transition.
///
/// Every transition takes `self` by value and returns the updated state so hash computations are
/// pure and callable inside specifications and laws.
pub trait Hasher: Sized {
    /// Finalizes the accumulated state into a 64-bit hash digest.
    fn finish(&self) -> u64;

    /// Feeds a byte slice into the hash state and returns the updated state, which keeps no
    /// reference into the slice.
    fn write(self, bytes: &[u8]) -> (r: Self) from self;

    /// Feeds a single `u8` into the hash state.
    fn write_u8(self, i: u8) -> Self {
        self.write(&[i])
    }

    /// Feeds a `u16` in little-endian byte order into the hash state.
    fn write_u16(self, i: u16) -> Self {
        let b0 = u8::truncate(i);
        let b1 = u8::truncate(i >> 8u32);
        self.write(&[b0, b1])
    }

    /// Feeds a `u32` in little-endian byte order into the hash state.
    fn write_u32(self, i: u32) -> Self {
        let b0 = u8::truncate(i);
        let b1 = u8::truncate(i >> 8u32);
        let b2 = u8::truncate(i >> 16u32);
        let b3 = u8::truncate(i >> 24u32);
        self.write(&[b0, b1, b2, b3])
    }

    /// Feeds a `u64` in little-endian byte order into the hash state.
    fn write_u64(self, i: u64) -> Self {
        let b0 = u8::truncate(i);
        let b1 = u8::truncate(i >> 8u32);
        let b2 = u8::truncate(i >> 16u32);
        let b3 = u8::truncate(i >> 24u32);
        let b4 = u8::truncate(i >> 32u32);
        let b5 = u8::truncate(i >> 40u32);
        let b6 = u8::truncate(i >> 48u32);
        let b7 = u8::truncate(i >> 56u32);
        self.write(&[b0, b1, b2, b3, b4, b5, b6, b7])
    }

    /// Feeds a `usize` into the hash state.
    fn write_usize(self, i: usize) -> Self {
        self.write_u64(i as u64)
    }

    /// Feeds an `i8` via its two's-complement bit representation.
    fn write_i8(self, i: i8) -> Self {
        self.write_u8(i.cast_unsigned())
    }

    /// Feeds an `i16` via its two's-complement bit representation.
    fn write_i16(self, i: i16) -> Self {
        self.write_u16(i.cast_unsigned())
    }

    /// Feeds an `i32` via its two's-complement bit representation.
    fn write_i32(self, i: i32) -> Self {
        self.write_u32(i.cast_unsigned())
    }

    /// Feeds an `i64` via its two's-complement bit representation.
    fn write_i64(self, i: i64) -> Self {
        self.write_u64(i.cast_unsigned())
    }

    /// Feeds an `isize` via its two's-complement bit representation.
    fn write_isize(self, i: isize) -> Self {
        self.write_usize(i.cast_unsigned())
    }
}

/// Pure, deterministic hashable values.
///
/// `Self` carries no implicit `Sized` bound, allowing unsized `[T]` and `str` to implement `Hash`.
pub trait Hash {
    /// Feeds `*self` into `state` and returns the updated hasher state.
    fn hash<H: Hasher>(&self, state: H) -> H;

    /// Feeds every element of `data` in order into `state`.
    fn hash_slice<H: Hasher>(data: &[Self], state: H) -> H
        where Self: Sized
    {
        let mut h = state;
        for i in 0usize..data.len() {
            h = data[i].hash(h);
        }
        h
    }

    /// Congruence law: equal values always produce equal hash states.
    law hash_congr<H: Hasher>(a: Self, b: Self, state: H)
        requires a == b
        ensures a.hash(state) == b.hash(state)
        by crush;
}

// ---- FxHasher (deterministic fixed-seed bucket hasher) ----------------------------------------------

/// Multiplicative mixing constant for `FxHasher` (64-bit golden-ratio odd multiplier).
pub const FX_SEED: u64 = 0x517cc1b727220a95u64;

/// Fast deterministic non-cryptographic hasher for `HashMap` bucket indexing.
///
/// Uses a fixed seed so hash-table layouts are a pure function of their keys.
pub struct FxHasher {
    /// Current 64-bit mixing accumulator state.
    pub state: u64,
}

impl Copy for FxHasher {
    open(pub) fn copy(&self) -> (r: FxHasher)
        ensures r == *self
    {
        FxHasher { state: self.state }
    }
}

impl Eq for FxHasher {
    open(pub) fn eq(&self, other: &FxHasher) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.state == other.state
    }
    law eq_spec(a, b) by crush([FxHasher::eq]);
}

impl Default for FxHasher {
    open(pub) fn default() -> (h: FxHasher)
        ensures h.state() == 0u64
    {
        FxHasher::new()
    }
}

impl FxHasher {
    /// Creates an `FxHasher` initialized to state `0`.
    pub open(pub) fn new() -> (h: FxHasher)
        ensures h.state() == 0u64
    {
        FxHasher { state: 0u64 }
    }

    /// Creates an `FxHasher` initialized to an explicit `seed`.
    pub open(pub) fn with_seed(seed: u64) -> (h: FxHasher)
        ensures h.state() == seed
    {
        FxHasher { state: seed }
    }

    /// Returns the internal 64-bit accumulator state.
    pub open(pub) fn state(&self) -> (s: u64)
        ensures s == self.state
    {
        self.state
    }

    /// One FxHash word-mixing step: rotate left by 5, XOR `word`, and wrapping-multiply by `FX_SEED`.
    pub open(pub) fn mix_word(acc: u64, word: u64) -> (out: u64)
        ensures out == ((acc.wrapping_shl(5u32) | acc.wrapping_shr(59u32)) ^ word).wrapping_mul(FX_SEED)
    {
        ((acc.wrapping_shl(5u32) | acc.wrapping_shr(59u32)) ^ word).wrapping_mul(FX_SEED)
    }
}

impl Hasher for FxHasher {
    open(pub) fn finish(&self) -> (out: u64)
        ensures out == self.state()
    {
        self.state
    }

    open(pub) fn write(self, bytes: &[u8]) -> FxHasher {
        let mut h = self.state;
        for i in 0usize..bytes.len() {
            h = FxHasher::mix_word(h, bytes[i] as u64);
        }
        FxHasher { state: h }
    }

    open(pub) fn write_u8(self, i: u8) -> FxHasher {
        FxHasher { state: FxHasher::mix_word(self.state, i as u64) }
    }

    open(pub) fn write_u16(self, i: u16) -> FxHasher {
        FxHasher { state: FxHasher::mix_word(self.state, i as u64) }
    }

    open(pub) fn write_u32(self, i: u32) -> FxHasher {
        FxHasher { state: FxHasher::mix_word(self.state, i as u64) }
    }

    open(pub) fn write_u64(self, i: u64) -> FxHasher {
        FxHasher { state: FxHasher::mix_word(self.state, i) }
    }

    open(pub) fn write_usize(self, i: usize) -> FxHasher {
        FxHasher { state: FxHasher::mix_word(self.state, i as u64) }
    }
}

/// Computes the deterministic 64-bit `FxHasher` digest of `*x`.
pub open(pub) fn hash_one<T: ?Sized + Hash>(x: &T) -> (digest: u64)
    ensures digest == x.hash(FxHasher::new()).finish()
{
    x.hash(FxHasher::new()).finish()
}

// ---- Primitive `Hash` implementations (hand-written; no `#[derive]` inside `std`) -------------------

impl Hash for bool {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u8(if *self { 1u8 } else { 0u8 })
    }
}

impl Hash for u8 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u8(*self) }
    open(pub) fn hash_slice<H: Hasher>(data: &[u8], state: H) -> H { state.write(data) }
}

impl Hash for u16 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u16(*self) }
}

impl Hash for u32 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(*self) }
}

impl Hash for u64 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u64(*self) }
}

impl Hash for usize {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_usize(*self) }
}

impl Hash for i8 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_i8(*self) }
}

impl Hash for i16 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_i16(*self) }
}

impl Hash for i32 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_i32(*self) }
}

impl Hash for i64 {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_i64(*self) }
}

impl Hash for isize {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_isize(*self) }
}

impl Hash for char {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(*self as u32) }
}

impl Hash for () {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state }
}

impl Hash for Ordering {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        let tag = match self {
            Ordering::Less => 0u8,
            Ordering::Equal => 1u8,
            Ordering::Greater => 2u8,
        };
        state.write_u8(tag)
    }
}

impl Hash for NoneError {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state }
}

impl Hash for TrapKind {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        match self {
            TrapKind::Overflow => state.write_u8(0u8),
            TrapKind::Bounds => state.write_u8(1u8),
            TrapKind::DivZero => state.write_u8(2u8),
            TrapKind::Narrow => state.write_u8(3u8),
            TrapKind::Unreachable => state.write_u8(4u8),
            TrapKind::Requires => state.write_u8(5u8),
            TrapKind::Abort(code) => state.write_u8(6u8).write_u16(*code),
        }
    }
}

impl<T: Hash> Hash for [T] {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        let h = state.write_usize(self.len());
        T::hash_slice(self, h)
    }
}

impl Hash for str {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_usize(self.len()).write(self.as_bytes()).write_u8(0xffu8)
    }
}

impl<T: Hash, const N: usize> Hash for [T; N] {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        T::hash_slice(self.as_slice(), state)
    }
}

impl<T: ?Sized + Hash> Hash for &T {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        (*self).hash(state)
    }
}

impl<T: ?Sized> Hash for *const T {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_usize((*self).addr())
    }
}

impl<T: ?Sized> Hash for *mut T {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_usize((*self).addr())
    }
}

impl<T: Hash> Hash for Option<T> {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        match self {
            Option::None => state.write_u8(0u8),
            Option::Some(v) => v.hash(state.write_u8(1u8)),
        }
    }
}

impl<T: Hash, E: Hash> Hash for Result<T, E> {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        match self {
            Result::Ok(v) => v.hash(state.write_u8(0u8)),
            Result::Err(e) => e.hash(state.write_u8(1u8)),
        }
    }
}

impl<A: Hash, B: Hash> Hash for (A, B) {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        self.1.hash(self.0.hash(state))
    }
}

impl<A: Hash, B: Hash, C: Hash> Hash for (A, B, C) {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        self.2.hash(self.1.hash(self.0.hash(state)))
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Equal values under `Eq` hash to identical states for every `Hasher`.
pub law hash_eq<T: ?Sized + Eq + Hash, H: Hasher>(a: &T, b: &T, h: H)
    requires a.eq(b)
    ensures a.hash(h) == b.hash(h)
    by crush([T::eq_spec(*a, *b)]);

/// `hash_one` is a pure function of equality: equal keys yield identical 64-bit digests.
pub law hash_one_eq<T: ?Sized + Eq + Hash>(a: &T, b: &T)
    requires a.eq(b)
    ensures hash_one(a) == hash_one(b)
    by crush([hash_one, T::eq_spec(*a, *b)]);

/// Fresh `FxHasher::new()` finishes to `0`.
#[simp]
pub law fx_new_finish()
    ensures FxHasher::new().finish() == 0u64
    by simp([FxHasher::new, FxHasher::finish]);

/// `FxHasher::with_seed(seed)` finishes to `seed`.
#[simp]
pub law fx_with_seed_finish(seed: u64)
    ensures FxHasher::with_seed(seed).finish() == seed
    by simp([FxHasher::with_seed, FxHasher::finish]);

/// Feeding an empty byte slice to `FxHasher` leaves its state unchanged.
#[simp]
pub law fx_write_empty(h: FxHasher)
    ensures h.write(&[]) == h
    by crush([FxHasher::write]);

/// Hashing an empty slice of any `T: Hash` returns the input hasher state unchanged.
#[simp]
pub law hash_slice_empty<T: Hash, H: Hasher>(h: H)
    ensures T::hash_slice(&[], h) == h
    by crush([T::hash_slice]);
