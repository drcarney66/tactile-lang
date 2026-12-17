//! Allocation-free formatting traits, `FmtBuf<const CAP>`, and f-string arguments (`std/fmt.tl`).
//!
//! Re-exports `lang::reflect`'s `#[lang("format")]` `FormatArgs` (aliased as `Arguments`, exposing
//! `pub open(pub) ghost fn text(&self) -> Seq<u8>` without duplicating the `#[lang("format")]` key),
//! `Format`, `FormatSpec`, `FmtAlign`, `FmtKind`, and `FmtSign`.
//!
//! Provides:
//! - `FmtError`, `Write` (effect-polymorphic sink with `effect E;`), `Display`, and `Debug`;
//! - constructive pure ghost formatting specs (`dec`, `dec_int`, `hex_lower`, `hex_upper`,
//!   `pad_left`, `pad_right`, `pad_left_with`, `pad_right_with`);
//! - stack-allocated UTF-8 `FmtBuf<const CAP: usize>` with `View` as `Seq<u8>` and zero heap
//!   allocation;
//! - hand-written `Display` and `Debug` impls for primitive types (no `#[derive]` inside `std`).

use crate::char::utf8_bytes_spec;
use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::str::{Utf8Error, is_valid_utf8};
use lang::array::splat;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::deref::Deref;
use lang::ghost_num::{Int, Nat};
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::marker::Sized;
use lang::ops::IndexMut;
use lang::option::Option;
use lang::ordering::Ordering;
use lang::range::Range;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use tactics_api::attrs::simp;

pub use lang::reflect::{FmtAlign, FmtKind, FmtSign, Format, FormatArgs, FormatSpec};

/// Canonical alias for `lang::reflect::FormatArgs` (`#[lang("format")]`), exposing
/// `pub open(pub) ghost fn text(&self) -> Seq<u8>` for `f".."` format strings.
pub type Arguments = FormatArgs;

// ---- Formatting error and sink/formatter traits -----------------------------------------------------

/// Error returned when formatting fails (for example, exceeding a fixed `FmtBuf<CAP>` capacity).
pub struct FmtError;

impl Copy for FmtError {
    open(pub) fn copy(&self) -> (r: FmtError) ensures r == *self { FmtError }
}

impl Clone for FmtError {
    open(pub) fn clone(&self) -> (c: FmtError) ensures c == *self { FmtError }
}

impl Eq for FmtError {
    open(pub) fn eq(&self, _other: &FmtError) -> (b: bool) ensures b { true }
    law eq_spec(a, b) by crush([FmtError::eq]);
}

impl Ord for FmtError {
    open(pub) fn cmp(&self, _other: &FmtError) -> (ord: Ordering)
        ensures ord == Ordering::Equal
    {
        Ordering::Equal
    }
    law cmp_eq(a, b) by crush([FmtError::cmp]);
    law cmp_antisym(a, b) by crush([FmtError::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([FmtError::cmp]);
}

impl Default for FmtError {
    open(pub) fn default() -> (e: FmtError) ensures e == FmtError { FmtError }
}

/// UTF-8 formatting sink (`FmtBuf<CAP>` has `E = ()`; heap `String` has `E = Alloc`).
pub trait Write {
    /// Effect row performed by writes into `self` (omitted when empty `()`).
    effect E;

    /// Ghost sequence of UTF-8 bytes accumulated in `self` so far.
    ghost fn written(&self) -> Seq<u8>;

    /// Appends UTF-8 slice `s` to `self`, leaving `self` unchanged on error.
    fn write_str(&mut self, s: &str) -> (r: Result<(), FmtError>) with Self::E
        ensures match r {
            Result::Ok(()) => self.written() == old(self).written() ++ s.view(),
            Result::Err(_) => self.written() == old(self).written(),
        };

    /// Appends a single Unicode scalar `c` to `self`, leaving `self` unchanged on error.
    fn write_char(&mut self, c: char) -> (r: Result<(), FmtError>) with Self::E
        ensures match r {
            Result::Ok(()) => self.written() == old(self).written() ++ utf8_bytes_spec(c),
            Result::Err(_) => self.written() == old(self).written(),
        };

    /// Appends elaborated `f".."` `args` to `self`, leaving `self` unchanged on error.
    fn write_fmt(&mut self, args: Arguments) -> (r: Result<(), FmtError>) with Self::E
        ensures match r {
            Result::Ok(()) => self.written() == old(self).written() ++ args.text(),
            Result::Err(_) => self.written() == old(self).written(),
        };
}

/// Human-readable formatting (`{x}` in `f".."`). `Self` carries no implicit `Sized` bound.
pub trait Display {
    /// Exact UTF-8 byte sequence produced by formatting `self` with `Display`.
    ghost fn display_text(&self) -> Seq<u8>;

    /// Formats `self` into `f`, appending `self.display_text()` on success.
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E
        ensures match r {
            Result::Ok(()) => f.written() == old(f).written() ++ self.display_text(),
            Result::Err(_) => old(f).written().len() <= f.written().len()
                && f.written().subrange(0, old(f).written().len()) == old(f).written(),
        };
}

/// Programmer-facing diagnostic formatting (`{x:?}` in `f".."`). `Self` carries no implicit `Sized` bound.
pub trait Debug {
    /// Exact UTF-8 byte sequence produced by formatting `self` with `Debug`.
    ghost fn debug_text(&self) -> Seq<u8>;

    /// Formats `self` into `f`, appending `self.debug_text()` on success.
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E
        ensures match r {
            Result::Ok(()) => f.written() == old(f).written() ++ self.debug_text(),
            Result::Err(_) => old(f).written().len() <= f.written().len()
                && f.written().subrange(0, old(f).written().len()) == old(f).written(),
        };
}

// ---- Pure ghost formatting specification helpers ----------------------------------------------------

/// ASCII decimal digit byte for `d < 10`.
pub open(pub) ghost fn digit_ascii(d: Nat) -> u8
    requires d < 10
{
    if d == 0 { b'0' }
    else if d == 1 { b'1' }
    else if d == 2 { b'2' }
    else if d == 3 { b'3' }
    else if d == 4 { b'4' }
    else if d == 5 { b'5' }
    else if d == 6 { b'6' }
    else if d == 7 { b'7' }
    else if d == 8 { b'8' }
    else { b'9' }
}

/// Lowercase ASCII hexadecimal digit byte for `d < 16`.
pub open(pub) ghost fn hex_digit_lower(d: Nat) -> u8
    requires d < 16
{
    if d < 10 { digit_ascii(d) }
    else if d == 10 { b'a' }
    else if d == 11 { b'b' }
    else if d == 12 { b'c' }
    else if d == 13 { b'd' }
    else if d == 14 { b'e' }
    else { b'f' }
}

/// Uppercase ASCII hexadecimal digit byte for `d < 16`.
pub open(pub) ghost fn hex_digit_upper(d: Nat) -> u8
    requires d < 16
{
    if d < 10 { digit_ascii(d) }
    else if d == 10 { b'A' }
    else if d == 11 { b'B' }
    else if d == 12 { b'C' }
    else if d == 13 { b'D' }
    else if d == 14 { b'E' }
    else { b'F' }
}

/// Canonical unsigned base-10 ASCII representation of `n: Nat` (no leading zeros except `"0"`).
pub open(pub) ghost fn dec(n: Nat) -> Seq<u8>
    decreases n
{
    if n < 10 {
        Seq::singleton(digit_ascii(n))
    } else {
        dec(n / 10).push(digit_ascii(n % 10))
    }
}

/// Canonical signed base-10 ASCII representation of `n: Int`.
pub open(pub) ghost fn dec_int(n: Int) -> Seq<u8> {
    if n < 0 {
        Seq::singleton(b'-') ++ dec((-n) as Nat)
    } else {
        dec(n as Nat)
    }
}

/// Canonical unsigned lowercase base-16 ASCII representation of `n: Nat`.
pub open(pub) ghost fn hex_lower(n: Nat) -> Seq<u8>
    decreases n
{
    if n < 16 {
        Seq::singleton(hex_digit_lower(n))
    } else {
        hex_lower(n / 16).push(hex_digit_lower(n % 16))
    }
}

/// Canonical unsigned uppercase base-16 ASCII representation of `n: Nat`.
pub open(pub) ghost fn hex_upper(n: Nat) -> Seq<u8>
    decreases n
{
    if n < 16 {
        Seq::singleton(hex_digit_upper(n))
    } else {
        hex_upper(n / 16).push(hex_digit_upper(n % 16))
    }
}

/// Canonical unsigned base-8 ASCII representation of `n: Nat`.
pub open(pub) ghost fn oct(n: Nat) -> Seq<u8>
    decreases n
{
    if n < 8 {
        Seq::singleton(digit_ascii(n))
    } else {
        oct(n / 8).push(digit_ascii(n % 8))
    }
}

/// Canonical unsigned base-2 ASCII representation of `n: Nat`.
pub open(pub) ghost fn bin(n: Nat) -> Seq<u8>
    decreases n
{
    if n < 2 {
        Seq::singleton(digit_ascii(n))
    } else {
        bin(n / 2).push(digit_ascii(n % 2))
    }
}

/// Pads `s` on the left with `fill` bytes to reach at least `width` bytes.
pub open(pub) ghost fn pad_left_with(s: Seq<u8>, width: Nat, fill: u8) -> Seq<u8> {
    if s.len() >= width {
        s
    } else {
        Seq::filled(width - s.len(), fill) ++ s
    }
}

/// Right-aligns `s` in `width` columns by left-padding with ASCII spaces (`b' '`).
pub open(pub) ghost fn pad_left(s: Seq<u8>, width: Nat) -> Seq<u8> {
    pad_left_with(s, width, b' ')
}

/// Pads `s` on the right with `fill` bytes to reach at least `width` bytes.
pub open(pub) ghost fn pad_right_with(s: Seq<u8>, width: Nat, fill: u8) -> Seq<u8> {
    if s.len() >= width {
        s
    } else {
        s ++ Seq::filled(width - s.len(), fill)
    }
}

/// Left-aligns `s` in `width` columns by right-padding with ASCII spaces (`b' '`).
pub open(pub) ghost fn pad_right(s: Seq<u8>, width: Nat) -> Seq<u8> {
    pad_right_with(s, width, b' ')
}

// ---- Stack-allocated UTF-8 formatting buffer `FmtBuf<const CAP: usize>` -----------------------------

/// Fixed-capacity stack-allocated UTF-8 formatting buffer.
///
/// Performs zero heap allocation (`Alloc` is not in any method's row) and preserves valid UTF-8
/// across every write via its struct invariant.
pub struct FmtBuf<const CAP: usize> {
    buf: [u8; CAP],
    len: usize,
} invariant {
    self.len <= CAP
        && is_valid_utf8(Seq::from_prefix::<CAP>(&self.buf, self.len))
        && forall j in self.len..CAP { self.buf[j] == 0u8 }
}

impl<const CAP: usize> View for FmtBuf<CAP> {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        Seq::from_prefix::<CAP>(&self.buf, self.len)
    }
}

impl<const CAP: usize> Copy for FmtBuf<CAP> {
    fn copy(&self) -> (r: FmtBuf<CAP>)
        ensures r == *self
    {
        FmtBuf { buf: self.buf.copy(), len: self.len }
    }
}

impl<const CAP: usize> Clone for FmtBuf<CAP> {
    fn clone(&self) -> (c: FmtBuf<CAP>)
        ensures c == *self
    {
        self.copy()
    }
}

impl<const CAP: usize> Eq for FmtBuf<CAP> {
    open fn eq(&self, other: &FmtBuf<CAP>) -> (eq: bool)
        ensures eq <==> (self.view() == other.view())
    {
        self.as_bytes() == other.as_bytes()
    }
    law eq_spec(a, b) by crush([FmtBuf::eq]);
}

impl<const CAP: usize> Default for FmtBuf<CAP> {
    fn default() -> (b: FmtBuf<CAP>)
        ensures b.len() == 0usize && b.view() == Seq::empty()
    {
        FmtBuf::<CAP>::new()
    }
}

impl<const CAP: usize> FmtBuf<CAP> {
    /// Creates an empty stack-allocated `FmtBuf<CAP>` of length `0`.
    pub fn new() -> (b: FmtBuf<CAP>)
        ensures b.len() == 0usize && b.view() == Seq::empty()
    {
        FmtBuf { buf: splat::<u8, CAP>(0u8), len: 0usize }
    }

    /// Formats `args` into a fresh `FmtBuf<CAP>`, returning `Result::Err(FmtError)` if
    /// `args.text().len() > CAP` (the syntax rules: `FmtBuf::<N>::from_fmt(f"..")`).
    pub fn from_fmt(args: Arguments) -> (r: Result<FmtBuf<CAP>, FmtError>)
        ensures match r {
            Result::Ok(b) => b.view() == args.text(),
            Result::Err(_) => args.text().len() > (CAP as Nat),
        }
    {
        let mut b = FmtBuf::<CAP>::new();
        b.write_fmt(args)?;
        Result::Ok(b)
    }

    /// Fixed byte capacity `CAP` of this buffer.
    pub open(pub) fn capacity(&self) -> (cap: usize)
        ensures cap == CAP
    {
        CAP
    }

    /// Number of valid UTF-8 bytes currently written into `self`.
    pub fn len(&self) -> (n: usize)
        ensures n <= CAP && (n as Nat) == self.view().len()
    {
        self.len
    }

    /// Whether `self` currently holds zero bytes.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Remaining writable byte capacity `CAP - self.len()`.
    pub fn remaining(&self) -> (rem: usize)
        ensures rem == (CAP - self.len())
    {
        CAP - self.len
    }

    /// Resets the buffer length to `0` and zeroes the written prefix to keep canonical representation.
    pub fn clear(&mut self)
        ensures self.len() == 0usize && self.view() == Seq::empty()
    {
        for i in 0usize..self.len
            invariant self.len <= CAP
            invariant forall j in 0usize..i { self.buf[j] == 0u8 }
            invariant forall j in self.len..CAP { self.buf[j] == 0u8 }
        {
            self.buf[i] = 0u8;
        }
        self.len = 0usize;
    }

    /// Borrows the written prefix as a shared byte slice `&[u8]`.
    pub fn as_bytes(&self) -> (s: &[u8])
        ensures s.len() == self.len()
        ensures forall i in 0usize..self.len() { s[i] == self.view()[i] }
    {
        self.buf.as_slice().sub_slice(0usize, self.len)
    }

    /// Borrows the written prefix as a validated UTF-8 string slice `&str`.
    pub fn as_str(&self) -> (s: &str)
        ensures s.len() == self.len() && s.view() == self.view()
    {
        crate::str::from_utf8_proved(self.as_bytes())
    }

    /// Appends UTF-8 slice `s` into `self`, returning `Result::Err(FmtError)` if space is insufficient.
    pub fn push_str(&mut self, s: &str) -> (r: Result<(), FmtError>)
        ensures match r {
            Result::Ok(()) => (old(self).len() as Nat) + s.view().len() <= (CAP as Nat)
                && self.view() == old(self).view() ++ s.view(),
            Result::Err(_) => (old(self).len() as Nat) + s.view().len() > (CAP as Nat)
                && self.view() == old(self).view(),
        }
    {
        if s.len() > (CAP - self.len) {
            return Result::Err(FmtError);
        }
        let bs = s.as_bytes();
        let start = self.len;
        for i in 0usize..bs.len()
            invariant start + bs.len() <= CAP
            invariant self.len == start
            invariant forall j in 0usize..start { self.buf[j] == old(self).buf[j] }
            invariant forall j in 0usize..i { self.buf[start + j] == bs[j] }
            invariant forall j in (start + i)..CAP { self.buf[j] == 0u8 }
        {
            self.buf[start + i] = bs[i];
        }
        self.len = start + bs.len();
        Result::Ok(())
    }

    /// Appends a single Unicode scalar `c` into `self`, returning `Result::Err(FmtError)` on overflow.
    pub fn push_char(&mut self, c: char) -> (r: Result<(), FmtError>)
        ensures match r {
            Result::Ok(()) => (old(self).len() as Nat) + utf8_bytes_spec(c).len() <= (CAP as Nat)
                && self.view() == old(self).view() ++ utf8_bytes_spec(c),
            Result::Err(_) => (old(self).len() as Nat) + utf8_bytes_spec(c).len() > (CAP as Nat)
                && self.view() == old(self).view(),
        }
    {
        let (encoded, n) = c.encode_utf8_array();
        if n > (CAP - self.len) {
            return Result::Err(FmtError);
        }
        let start = self.len;
        for i in 0usize..n
            invariant start + n <= CAP && n <= 4usize
            invariant self.len == start
            invariant forall j in 0usize..start { self.buf[j] == old(self).buf[j] }
            invariant forall j in 0usize..i { self.buf[start + j] == encoded[j] }
            invariant forall j in (start + i)..CAP { self.buf[j] == 0u8 }
        {
            self.buf[start + i] = encoded[i];
        }
        self.len = start + n;
        Result::Ok(())
    }

    /// Renders elaborated `f".."` `args` directly into `self` with zero heap allocation.
    pub fn write_fmt(&mut self, args: Arguments) -> (r: Result<(), FmtError>)
        ensures match r {
            Result::Ok(()) => (old(self).len() as Nat) + args.text().len() <= (CAP as Nat)
                && self.view() == old(self).view() ++ args.text(),
            Result::Err(_) => (old(self).len() as Nat) + args.text().len() > (CAP as Nat)
                && self.view() == old(self).view(),
        }
    {
        let start = self.len;
        let written: Option<usize> = IndexMut::update(
            &mut self.buf,
            Range { start, end: CAP },
            |tail| args.write_into(tail),
        );
        match written {
            Option::Some(n) => {
                let new_len = start + n;
                let ghost written_view = Seq::from_prefix::<CAP>(&self.buf, new_len);
                for i in new_len..CAP
                    invariant new_len <= CAP && self.len == start
                    invariant forall j in 0usize..new_len { self.buf[j] == written_view.index_at(j as Nat) }
                    invariant forall j in new_len..i { self.buf[j] == 0u8 }
                {
                    self.buf[i] = 0u8;
                }
                self.len = new_len;
                Result::Ok(())
            }
            Option::None => {
                for i in start..CAP
                    invariant start <= CAP && self.len == start
                    invariant forall j in 0usize..start { self.buf[j] == old(self).buf[j] }
                    invariant forall j in start..i { self.buf[j] == 0u8 }
                {
                    self.buf[i] = 0u8;
                }
                Result::Err(FmtError)
            }
        }
    }
}

impl<const CAP: usize> Deref for FmtBuf<CAP> {
    type Target = str;

    fn deref(&self) -> (s: &str)
        ensures s.len() == self.len() && s.view() == self.view()
    {
        self.as_str()
    }
}

impl<const CAP: usize> Write for FmtBuf<CAP> {
    ghost fn written(&self) -> Seq<u8> {
        self.view()
    }

    fn write_str(&mut self, s: &str) -> (r: Result<(), FmtError>) {
        self.push_str(s)
    }

    fn write_char(&mut self, c: char) -> (r: Result<(), FmtError>) {
        self.push_char(c)
    }

    fn write_fmt(&mut self, args: Arguments) -> (r: Result<(), FmtError>) {
        FmtBuf::write_fmt(self, args)
    }
}

impl<const CAP: usize> Display for FmtBuf<CAP> {
    ghost fn display_text(&self) -> Seq<u8> {
        self.view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str(self.as_str())
    }
}

impl<const CAP: usize> Debug for FmtBuf<CAP> {
    ghost fn debug_text(&self) -> Seq<u8> {
        Seq::singleton(b'"') ++ self.view() ++ Seq::singleton(b'"')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('"')?;
        f.write_str(self.as_str())?;
        f.write_char('"')
    }
}

// ---- Hand-written `Display` and `Debug` impls for primitive types -----------------------------------

impl Display for bool {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        if *self { "true".view() } else { "false".view() }
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        if *self { f.write_str("true") } else { f.write_str("false") }
    }
}

impl Debug for bool {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        self.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(self, f)
    }
}

impl Display for char {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        utf8_bytes_spec(*self)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char(*self)
    }
}

impl Debug for char {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        Seq::singleton(b'\'') ++ utf8_bytes_spec(*self) ++ Seq::singleton(b'\'')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('\'')?;
        f.write_char(*self)?;
        f.write_char('\'')
    }
}

impl Display for str {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str(self)
    }
}

impl Debug for str {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        Seq::singleton(b'"') ++ self.view() ++ Seq::singleton(b'"')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('"')?;
        f.write_str(self)?;
        f.write_char('"')
    }
}

impl<T: ?Sized + Display> Display for &T {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        (*self).display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        (*self).fmt(f)
    }
}

impl<T: ?Sized + Debug> Debug for &T {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        (*self).debug_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        (*self).fmt(f)
    }
}

// ---- Allocation-free stack integer formatting helpers -----------------------------------------------

/// Formats unsigned `n: u64` in base 10 directly into `f` using a 20-byte stack buffer.
pub fn fmt_u64_dec<W: Write>(n: u64, f: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => f.written() == old(f).written() ++ dec(n as Nat),
        Result::Err(_) => old(f).written().len() <= f.written().len()
            && f.written().subrange(0, old(f).written().len()) == old(f).written(),
    }
{
    let mut buf: [u8; 20usize] = splat::<u8, 20usize>(b'0');
    let mut pos: usize = 20usize;
    let mut rem: u64 = n;
    if rem == 0u64 {
        pos -= 1usize;
        buf[pos] = b'0';
    } else {
        while rem > 0u64
            invariant pos <= 20usize
            invariant (rem as Nat) < (10 as Nat).pow(pos as Nat)
            invariant dec(n as Nat) == (if rem == 0u64 { Seq::empty() } else { dec(rem as Nat) })
                ++ Seq::from_prefix::<20usize>(&buf, 20usize).subrange(pos as Nat, 20)
            invariant forall j in pos..20usize { b'0' <= buf[j] && buf[j] <= b'9' }
            decreases rem
        {
            pos -= 1usize;
            let d: u8 = u8::narrow(rem % 10u64);
            buf[pos] = b'0' + d;
            rem /= 10u64;
        }
    }
    let s = crate::str::from_utf8_proved(buf.as_slice().sub_slice(pos, 20usize));
    f.write_str(s)
}

/// Formats signed `n: i64` in base 10 directly into `f` using a 20-byte stack buffer,
/// handling `i64::MIN` without overflow.
pub fn fmt_i64_dec<W: Write>(n: i64, f: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => f.written() == old(f).written() ++ dec_int(n as Int),
        Result::Err(_) => old(f).written().len() <= f.written().len()
            && f.written().subrange(0, old(f).written().len()) == old(f).written(),
    }
{
    if n >= 0i64 {
        return fmt_u64_dec(n.cast_unsigned(), f);
    }
    let mag: u64 = n.wrapping_neg().cast_unsigned();
    let mut buf: [u8; 20usize] = splat::<u8, 20usize>(b'0');
    let mut pos: usize = 20usize;
    let mut rem: u64 = mag;
    while rem > 0u64
        invariant 1usize <= pos && pos <= 20usize
        invariant (rem as Nat) < (10 as Nat).pow((pos - 1usize) as Nat)
        invariant dec(mag as Nat) == (if rem == 0u64 { Seq::empty() } else { dec(rem as Nat) })
            ++ Seq::from_prefix::<20usize>(&buf, 20usize).subrange(pos as Nat, 20)
        invariant forall j in pos..20usize { b'0' <= buf[j] && buf[j] <= b'9' }
        decreases rem
    {
        pos -= 1usize;
        let d: u8 = u8::narrow(rem % 10u64);
        buf[pos] = b'0' + d;
        rem /= 10u64;
    }
    pos -= 1usize;
    buf[pos] = b'-';
    let s = crate::str::from_utf8_proved(buf.as_slice().sub_slice(pos, 20usize));
    f.write_str(s)
}

/// Formats unsigned `n: u64` in lowercase base 16 (`0-9a-f`) directly into `f`.
pub fn fmt_u64_hex_lower<W: Write>(n: u64, f: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => f.written() == old(f).written() ++ hex_lower(n as Nat),
        Result::Err(_) => old(f).written().len() <= f.written().len()
            && f.written().subrange(0, old(f).written().len()) == old(f).written(),
    }
{
    let mut buf: [u8; 16usize] = splat::<u8, 16usize>(b'0');
    let mut pos: usize = 16usize;
    let mut rem: u64 = n;
    if rem == 0u64 {
        pos -= 1usize;
        buf[pos] = b'0';
    } else {
        while rem > 0u64
            invariant pos <= 16usize
            invariant (rem as Nat) < (16 as Nat).pow(pos as Nat)
            invariant hex_lower(n as Nat) == (if rem == 0u64 { Seq::empty() } else { hex_lower(rem as Nat) })
                ++ Seq::from_prefix::<16usize>(&buf, 16usize).subrange(pos as Nat, 16)
            invariant forall j in pos..16usize { buf[j] <= 0x7fu8 }
            decreases rem
        {
            pos -= 1usize;
            let d: u8 = u8::narrow(rem & 0xfu64);
            buf[pos] = if d < 10u8 { b'0' + d } else { b'a' + (d - 10u8) };
            rem >>= 4u32;
        }
    }
    let s = crate::str::from_utf8_proved(buf.as_slice().sub_slice(pos, 16usize));
    f.write_str(s)
}

/// Formats unsigned `n: u64` in uppercase base 16 (`0-9A-F`) directly into `f`.
pub fn fmt_u64_hex_upper<W: Write>(n: u64, f: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => f.written() == old(f).written() ++ hex_upper(n as Nat),
        Result::Err(_) => old(f).written().len() <= f.written().len()
            && f.written().subrange(0, old(f).written().len()) == old(f).written(),
    }
{
    let mut buf: [u8; 16usize] = splat::<u8, 16usize>(b'0');
    let mut pos: usize = 16usize;
    let mut rem: u64 = n;
    if rem == 0u64 {
        pos -= 1usize;
        buf[pos] = b'0';
    } else {
        while rem > 0u64
            invariant pos <= 16usize
            invariant (rem as Nat) < (16 as Nat).pow(pos as Nat)
            invariant hex_upper(n as Nat) == (if rem == 0u64 { Seq::empty() } else { hex_upper(rem as Nat) })
                ++ Seq::from_prefix::<16usize>(&buf, 16usize).subrange(pos as Nat, 16)
            invariant forall j in pos..16usize { buf[j] <= 0x7fu8 }
            decreases rem
        {
            pos -= 1usize;
            let d: u8 = u8::narrow(rem & 0xfu64);
            buf[pos] = if d < 10u8 { b'0' + d } else { b'A' + (d - 10u8) };
            rem >>= 4u32;
        }
    }
    let s = crate::str::from_utf8_proved(buf.as_slice().sub_slice(pos, 16usize));
    f.write_str(s)
}

/// Formats unsigned `n: u64` in base 8 (`0-7`) directly into `f`.
pub fn fmt_u64_octal<W: Write>(n: u64, f: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => f.written() == old(f).written() ++ oct(n as Nat),
        Result::Err(_) => old(f).written().len() <= f.written().len()
            && f.written().subrange(0, old(f).written().len()) == old(f).written(),
    }
{
    let mut buf: [u8; 22usize] = splat::<u8, 22usize>(b'0');
    let mut pos: usize = 22usize;
    let mut rem: u64 = n;
    if rem == 0u64 {
        pos -= 1usize;
        buf[pos] = b'0';
    } else {
        while rem > 0u64
            invariant pos <= 22usize
            invariant (rem as Nat) < (8 as Nat).pow(pos as Nat)
            invariant oct(n as Nat) == (if rem == 0u64 { Seq::empty() } else { oct(rem as Nat) })
                ++ Seq::from_prefix::<22usize>(&buf, 22usize).subrange(pos as Nat, 22)
            invariant forall j in pos..22usize { b'0' <= buf[j] && buf[j] <= b'7' }
            decreases rem
        {
            pos -= 1usize;
            let d: u8 = u8::narrow(rem & 7u64);
            buf[pos] = b'0' + d;
            rem >>= 3u32;
        }
    }
    let s = crate::str::from_utf8_proved(buf.as_slice().sub_slice(pos, 22usize));
    f.write_str(s)
}

/// Formats unsigned `n: u64` in base 2 (`0-1`) directly into `f`.
pub fn fmt_u64_binary<W: Write>(n: u64, f: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => f.written() == old(f).written() ++ bin(n as Nat),
        Result::Err(_) => old(f).written().len() <= f.written().len()
            && f.written().subrange(0, old(f).written().len()) == old(f).written(),
    }
{
    let mut buf: [u8; 64usize] = splat::<u8, 64usize>(b'0');
    let mut pos: usize = 64usize;
    let mut rem: u64 = n;
    if rem == 0u64 {
        pos -= 1usize;
        buf[pos] = b'0';
    } else {
        while rem > 0u64
            invariant pos <= 64usize
            invariant (rem as Nat) < (2 as Nat).pow(pos as Nat)
            invariant bin(n as Nat) == (if rem == 0u64 { Seq::empty() } else { bin(rem as Nat) })
                ++ Seq::from_prefix::<64usize>(&buf, 64usize).subrange(pos as Nat, 64)
            invariant forall j in pos..64usize { buf[j] == b'0' || buf[j] == b'1' }
            decreases rem
        {
            pos -= 1usize;
            let d: u8 = u8::narrow(rem & 1u64);
            buf[pos] = b'0' + d;
            rem >>= 1u32;
        }
    }
    let s = crate::str::from_utf8_proved(buf.as_slice().sub_slice(pos, 64usize));
    f.write_str(s)
}

impl Display for u8 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_u64_dec(*self as u64, f) }
}

impl Debug for u8 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for u16 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_u64_dec(*self as u64, f) }
}

impl Debug for u16 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for u32 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_u64_dec(*self as u64, f) }
}

impl Debug for u32 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for u64 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_u64_dec(*self, f) }
}

impl Debug for u64 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for usize {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_u64_dec(*self as u64, f) }
}

impl Debug for usize {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec(*self as Nat) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for i8 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_i64_dec(*self as i64, f) }
}

impl Debug for i8 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for i16 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_i64_dec(*self as i64, f) }
}

impl Debug for i16 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for i32 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_i64_dec(*self as i64, f) }
}

impl Debug for i32 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for i64 {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_i64_dec(*self, f) }
}

impl Debug for i64 {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for isize {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { fmt_i64_dec(*self as i64, f) }
}

impl Debug for isize {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { dec_int(*self as Int) }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E { Display::fmt(self, f) }
}

impl Display for FmtError {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { "formatting error".view() }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("formatting error")
    }
}

impl Debug for FmtError {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { "FmtError".view() }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("FmtError")
    }
}

impl Display for Utf8Error {
    open(pub) ghost fn display_text(&self) -> Seq<u8> { "invalid utf-8 sequence".view() }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("invalid utf-8 sequence")
    }
}

impl Debug for Utf8Error {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> { "Utf8Error".view() }
    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("Utf8Error")
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Decimal formatting of `0` is `"0"`.
#[simp]
pub law dec_zero()
    ensures dec(0) == Seq::singleton(b'0')
    by simp([dec, digit_ascii]);

/// Decimal formatting of every `n: Nat` produces at least one digit.
pub law dec_nonempty(n: Nat)
    ensures dec(n).len() >= 1
    decreases n
{
    if n < 10 {
        by simp([dec, Seq::singleton])
    } else {
        dec_nonempty(n / 10);
        by crush([dec, Seq::len_push])
    }
}

/// Every byte produced by `dec(n)` is an ASCII decimal digit `'0'..='9'`.
pub law dec_ascii_digits(n: Nat, i: Nat)
    requires i < dec(n).len()
    ensures b'0' <= dec(n).index_at(i) && dec(n).index_at(i) <= b'9'
    decreases n
{
    if n < 10 {
        by crush([dec, digit_ascii, Seq::singleton])
    } else {
        let prev = dec(n / 10);
        if i < prev.len() {
            dec_ascii_digits(n / 10, i);
            by crush([dec, Seq::push])
        } else {
            by crush([dec, digit_ascii, Seq::push])
        }
    }
}

/// Length of `pad_left(s, width)` is `max(s.len(), width)`.
#[simp]
pub law pad_left_len(s: Seq<u8>, width: Nat)
    ensures pad_left(s, width).len() == s.len().max(width)
    by crush([pad_left, pad_left_with, Seq::len_append, Seq::filled, Nat::max]);

/// Length of `pad_right(s, width)` is `max(s.len(), width)`.
#[simp]
pub law pad_right_len(s: Seq<u8>, width: Nat)
    ensures pad_right(s, width).len() == s.len().max(width)
    by crush([pad_right, pad_right_with, Seq::len_append, Seq::filled, Nat::max]);

/// `pad_left` is the identity when `s` already meets or exceeds `width`.
#[simp]
pub law pad_left_noop(s: Seq<u8>, width: Nat)
    requires s.len() >= width
    ensures pad_left(s, width) == s
    by simp([pad_left, pad_left_with]);

/// `pad_right` is the identity when `s` already meets or exceeds `width`.
#[simp]
pub law pad_right_noop(s: Seq<u8>, width: Nat)
    requires s.len() >= width
    ensures pad_right(s, width) == s
    by simp([pad_right, pad_right_with]);

/// A freshly constructed `FmtBuf<CAP>::new()` has empty view and length `0`.
#[simp]
pub law fmtbuf_new_empty<const CAP: usize>()
    ensures FmtBuf::<CAP>::new().view() == Seq::empty()
    by crush([FmtBuf::<CAP>::new::ensures()]);
