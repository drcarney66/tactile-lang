//! Default value construction trait and primitive implementations (`std/default.tl`).
//!
//! Provides `Default` with hand-written implementations for all `lang` primitives, references,
//! raw pointers, ranges, options, arrays, and tuples. No `#[derive]`
//! is used inside `std`.

use lang::array::splat;
use lang::bool::bool;
use lang::char::char;
use lang::copy::Copy;
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::option::{NoneError, Option};
use lang::ordering::Ordering;
use lang::ptr::{null, null_mut};
use lang::range::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
use lang::str::str;
use tactics_api::attrs::simp;

/// Types with a canonical pure default value.
///
/// `Default::default` has an empty effect row so values such as `0`, `false`, `Option::None`,
/// empty slices, and empty containers construct without allocation or traps.
pub trait Default {
    /// Returns the canonical default value of `Self`.
    fn default() -> Self;
}

/// Convenience constructor returning `T::default()`.
pub open(pub) fn default<T: Default>() -> (v: T)
    ensures v == T::default()
{
    T::default()
}

// ---- Primitive implementations (hand-written; no `#[derive]` inside `std`) --------------------------

impl Default for bool {
    open(pub) fn default() -> (v: bool)
        ensures !v
    {
        false
    }
}

impl Default for u8 {
    open(pub) fn default() -> (v: u8)
        ensures v == 0u8
    {
        0u8
    }
}

impl Default for u16 {
    open(pub) fn default() -> (v: u16)
        ensures v == 0u16
    {
        0u16
    }
}

impl Default for u32 {
    open(pub) fn default() -> (v: u32)
        ensures v == 0u32
    {
        0u32
    }
}

impl Default for u64 {
    open(pub) fn default() -> (v: u64)
        ensures v == 0u64
    {
        0u64
    }
}

impl Default for usize {
    open(pub) fn default() -> (v: usize)
        ensures v == 0usize
    {
        0usize
    }
}

impl Default for i8 {
    open(pub) fn default() -> (v: i8)
        ensures v == 0i8
    {
        0i8
    }
}

impl Default for i16 {
    open(pub) fn default() -> (v: i16)
        ensures v == 0i16
    {
        0i16
    }
}

impl Default for i32 {
    open(pub) fn default() -> (v: i32)
        ensures v == 0i32
    {
        0i32
    }
}

impl Default for i64 {
    open(pub) fn default() -> (v: i64)
        ensures v == 0i64
    {
        0i64
    }
}

impl Default for isize {
    open(pub) fn default() -> (v: isize)
        ensures v == 0isize
    {
        0isize
    }
}

impl Default for char {
    open(pub) fn default() -> (v: char)
        ensures v == '\0'
    {
        '\0'
    }
}

impl Default for () {
    open(pub) fn default() -> (v: ())
        ensures v == ()
    {
        ()
    }
}

impl Default for Ordering {
    open(pub) fn default() -> (v: Ordering)
        ensures v == Ordering::Equal
    {
        Ordering::Equal
    }
}

impl Default for NoneError {
    open(pub) fn default() -> (v: NoneError)
        ensures v == NoneError
    {
        NoneError
    }
}

impl<T> Default for &[T] {
    open(pub) fn default() -> (s: &[T])
        ensures s.len() == 0usize
    {
        &[]
    }
}

impl Default for &str {
    open(pub) fn default() -> (s: &str)
        ensures s.len() == 0usize
    {
        ""
    }
}

impl<T> Default for *const T {
    open(pub) fn default() -> (p: *const T)
        ensures p.addr() == 0usize
    {
        null::<T>()
    }
}

impl<T> Default for *mut T {
    open(pub) fn default() -> (p: *mut T)
        ensures p.addr() == 0usize
    {
        null_mut::<T>()
    }
}

impl<T> Default for Option<T> {
    open(pub) fn default() -> (v: Option<T>)
        ensures v == Option::None
    {
        Option::None
    }
}

impl<T: Copy + Default, const N: usize> Default for [T; N] {
    fn default() -> (xs: [T; N])
        ensures forall i in 0usize..N { xs[i] == T::default() }
    {
        splat::<T, N>(T::default())
    }
}

impl<Idx: Default> Default for Range<Idx> {
    open(pub) fn default() -> (r: Range<Idx>)
        ensures r.start == Idx::default() && r.end == Idx::default()
    {
        Range { start: Idx::default(), end: Idx::default() }
    }
}

impl<Idx: Default> Default for RangeFrom<Idx> {
    open(pub) fn default() -> (r: RangeFrom<Idx>)
        ensures r.start == Idx::default()
    {
        RangeFrom { start: Idx::default() }
    }
}

impl<Idx: Default> Default for RangeTo<Idx> {
    open(pub) fn default() -> (r: RangeTo<Idx>)
        ensures r.end == Idx::default()
    {
        RangeTo { end: Idx::default() }
    }
}

impl<Idx: Default> Default for RangeToInclusive<Idx> {
    open(pub) fn default() -> (r: RangeToInclusive<Idx>)
        ensures r.end == Idx::default()
    {
        RangeToInclusive { end: Idx::default() }
    }
}

impl Default for RangeFull {
    open(pub) fn default() -> (r: RangeFull)
        ensures r == RangeFull
    {
        RangeFull
    }
}

impl<Idx: Default> Default for RangeInclusive<Idx> {
    fn default() -> (r: RangeInclusive<Idx>)
        ensures *r.start() == Idx::default() && *r.end() == Idx::default() && !r.is_exhausted()
    {
        RangeInclusive::new(Idx::default(), Idx::default())
    }
}

impl<A: Default, B: Default> Default for (A, B) {
    open(pub) fn default() -> (t: (A, B))
        ensures t.0 == A::default() && t.1 == B::default()
    {
        (A::default(), B::default())
    }
}

impl<A: Default, B: Default, C: Default> Default for (A, B, C) {
    open(pub) fn default() -> (t: (A, B, C))
        ensures t.0 == A::default() && t.1 == B::default() && t.2 == C::default()
    {
        (A::default(), B::default(), C::default())
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `bool::default()` is `false`.
#[simp]
pub law default_bool()
    ensures bool::default() == false
    by simp([bool::default]);

/// `u8::default()` is `0u8`.
#[simp]
pub law default_u8()
    ensures u8::default() == 0u8
    by simp([u8::default]);

/// `u16::default()` is `0u16`.
#[simp]
pub law default_u16()
    ensures u16::default() == 0u16
    by simp([u16::default]);

/// `u32::default()` is `0u32`.
#[simp]
pub law default_u32()
    ensures u32::default() == 0u32
    by simp([u32::default]);

/// `u64::default()` is `0u64`.
#[simp]
pub law default_u64()
    ensures u64::default() == 0u64
    by simp([u64::default]);

/// `usize::default()` is `0usize`.
#[simp]
pub law default_usize()
    ensures usize::default() == 0usize
    by simp([usize::default]);

/// `i8::default()` is `0i8`.
#[simp]
pub law default_i8()
    ensures i8::default() == 0i8
    by simp([i8::default]);

/// `i16::default()` is `0i16`.
#[simp]
pub law default_i16()
    ensures i16::default() == 0i16
    by simp([i16::default]);

/// `i32::default()` is `0i32`.
#[simp]
pub law default_i32()
    ensures i32::default() == 0i32
    by simp([i32::default]);

/// `i64::default()` is `0i64`.
#[simp]
pub law default_i64()
    ensures i64::default() == 0i64
    by simp([i64::default]);

/// `isize::default()` is `0isize`.
#[simp]
pub law default_isize()
    ensures isize::default() == 0isize
    by simp([isize::default]);

/// `char::default()` is the NUL scalar `'\0'`.
#[simp]
pub law default_char()
    ensures char::default() == '\0'
    by simp([char::default]);

/// `Option::<T>::default()` is `Option::None`.
#[simp]
pub law default_option<T>()
    ensures Option::<T>::default() == Option::None
    by simp([<Option<T> as Default>::default]);

/// Default empty shared slice has length `0`.
#[simp]
pub law default_slice_len<T>()
    ensures <&[T] as Default>::default().len() == 0usize
    by simp([<&[T] as Default>::default]);

/// Default empty string slice has length `0`.
#[simp]
pub law default_str_len()
    ensures <&str as Default>::default().len() == 0usize
    by simp([<&str as Default>::default]);

/// Default `*const T` is null (`addr() == 0`).
#[simp]
pub law default_const_ptr_null<T>()
    ensures <*const T as Default>::default().is_null()
    by crush([<*const T as Default>::default, <*const T>::is_null]);

/// Default `*mut T` is null (`addr() == 0`).
#[simp]
pub law default_mut_ptr_null<T>()
    ensures <*mut T as Default>::default().is_null()
    by crush([<*mut T as Default>::default, <*mut T>::is_null]);

/// Every element of `<[T; N] as Default>::default()` equals `T::default()`.
pub law default_array_elem<T: Copy + Default, const N: usize>(i: usize)
    requires i < N
    ensures <[T; N] as Default>::default()[i] == T::default()
    by crush([<[T; N] as Default>::default]);
