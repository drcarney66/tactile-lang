//! Owned heap-allocated UTF-8 string `String` wrapping `Vec<u8>` (`std/alloc/string.tl`).
//!
//! Preserves RFC 3629 UTF-8 validity in its struct invariant (`is_valid_utf8(self.bytes.view())`),
//! views as `Seq<u8>`, dereferences to `&str`, implements `fmt::Write` (`effect E = Alloc`), and
//! supports elaborated f-strings via `String::from_fmt(f"..")`.
//! Structural drop of `bytes: Vec<u8>` gives `String::Drop == Alloc`.
//!
//! All trait implementations are written by hand (no `#[derive]` inside `std`).

use crate::alloc::alloc::{Alloc, alloc_overflow};
use crate::alloc::vec::Vec;
use crate::char::utf8_bytes_spec;
use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::fmt::{Arguments, Debug, Display, FmtError, Write};
use crate::hash::{Hash, Hasher};
use crate::str::{Utf8Error, from_utf8_proved, is_valid_utf8, validate_utf8};
use lang::bool::bool;
use lang::char::char;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::deref::Deref;
use lang::ghost_num::{Int, Nat};
use lang::int::{isize, u32, u8, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::trap::unreachable;
use tactics_api::attrs::simp;

// ---- Internal bounded formatting buffer helper ------------------------------------------------------

/// Renders `args` into a freshly allocated `Vec<u8>` capped at `max_bytes`, returning `Option::None`
/// when `args.text().len() > max_bytes`.
fn render_args_bounded(args: Arguments, max_bytes: usize) -> (r: Option<Vec<u8>>) with Alloc
    ensures match r {
        Option::Some(buf) => buf.len() <= max_bytes && buf.view() == args.text(),
        Option::None => args.text().len() > (max_bytes as Nat),
    }
{
    let mut cap: usize = if max_bytes < 64usize { max_bytes } else { 64usize };
    loop
        invariant cap <= max_bytes
        decreases max_bytes - cap
    {
        let mut buf = Vec::<u8>::filled(cap, 0u8);
        let written = buf.update_slice(|dst| args.write_into(dst));
        match written {
            Option::Some(n) => {
                buf.truncate(n);
                return Option::Some(buf);
            }
            Option::None => {
                if cap == max_bytes {
                    return Option::None;
                }
                cap = if cap == 0usize {
                    if max_bytes < 64usize { max_bytes } else { 64usize }
                } else if cap <= (max_bytes / 2usize) {
                    cap * 2usize
                } else {
                    max_bytes
                };
            }
        }
    }
}

// ---- `FromUtf8Error` --------------------------------------------------------------------------------

/// Error returned by `String::from_utf8` when the input `Vec<u8>` is not valid UTF-8.
///
/// Retains ownership of the original `Vec<u8>` so callers can recover it via `into_bytes` without
/// reallocating. Structural drop of `bytes: Vec<u8>` gives `FromUtf8Error::Drop == Alloc`.
pub struct FromUtf8Error {
    bytes: Vec<u8>,
    error: Utf8Error,
}

impl View for FromUtf8Error {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.bytes.view()
    }
}

impl FromUtf8Error {
    /// Borrows the rejected byte slice.
    pub fn as_bytes(&self) -> (b: &[u8])
        ensures b.view() == self.view()
    {
        self.bytes.as_slice()
    }

    /// Recovers the original `Vec<u8>` by move without copying or allocating.
    pub fn into_bytes(self) -> (v: Vec<u8>)
        ensures v.view() == self.view()
    {
        self.bytes
    }

    /// Returns the `Utf8Error` pinpointing the first invalid byte sequence.
    pub open fn utf8_error(&self) -> (e: Utf8Error) {
        self.error
    }
}

impl Clone for FromUtf8Error {
    effect E = Alloc;

    fn clone(&self) -> (c: FromUtf8Error) with Alloc
        ensures c.as_bytes().view() == self.as_bytes().view() && c.utf8_error() == self.utf8_error()
    {
        FromUtf8Error { bytes: self.bytes.clone(), error: self.error.copy() }
    }
}

impl Eq for FromUtf8Error {
    open fn eq(&self, other: &FromUtf8Error) -> (eq: bool)
        ensures eq <==> (self.as_bytes().view() == other.as_bytes().view() && self.utf8_error() == other.utf8_error())
    {
        self.bytes.eq(&other.bytes) && self.error.eq(&other.error)
    }
    law eq_spec(a, b) by crush([FromUtf8Error::eq, Vec::eq_spec, Utf8Error::eq_spec]);
}

// ---- `String` definition and `View` -----------------------------------------------------------------

/// Owned, growable, heap-allocated UTF-8 encoded string wrapping `Vec<u8>`.
pub struct String {
    bytes: Vec<u8>,
} invariant {
    is_valid_utf8(self.bytes.view())
}

impl View for String {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.bytes.view()
    }
}

// ---- Inherent methods on `String` -------------------------------------------------------------------

impl String {
    /// Creates an empty `String` without allocating (empty effect row).
    pub fn new() -> (s: String)
        ensures s.len() == 0usize && s.capacity() == 0usize && s.view() == Seq::empty()
    {
        String { bytes: Vec::new() }
    }

    /// Creates an empty `String` with pre-allocated byte capacity for at least `cap` bytes.
    pub fn with_capacity(cap: usize) -> (s: String) with Alloc
        ensures s.len() == 0usize && s.capacity() >= cap && s.view() == Seq::empty()
    {
        String { bytes: Vec::with_capacity(cap) }
    }

    /// Allocates a new `String` copying the UTF-8 bytes of `s`.
    pub fn from_str(s: &str) -> (out: String) with Alloc
        ensures out.len() == s.len() && out.view() == s.view()
    {
        let mut out = String::with_capacity(s.len());
        out.push_str(s);
        out
    }

    /// Validates `bytes` as RFC 3629 UTF-8 and wraps it as a `String` with zero copy or allocation,
    /// returning `FromUtf8Error` (holding the original `Vec<u8>`) on malformed input.
    pub fn from_utf8(bytes: Vec<u8>) -> (r: Result<String, FromUtf8Error>)
        ensures match r {
            Result::Ok(s) => is_valid_utf8(bytes.view()) && s.view() == bytes.view(),
            Result::Err(e) => !is_valid_utf8(bytes.view()) && e.as_bytes().view() == bytes.view(),
        }
    {
        match validate_utf8(bytes.as_slice()) {
            Result::Ok(()) => Result::Ok(String { bytes }),
            Result::Err(error) => Result::Err(FromUtf8Error { bytes, error }),
        }
    }

    /// Zero-cost conversion of `Vec<u8>` into `String` when the caller proves `is_valid_utf8`.
    pub fn from_utf8_proved(bytes: Vec<u8>) -> (s: String)
        requires is_valid_utf8(bytes.view())
        ensures s.view() == bytes.view()
    {
        String { bytes }
    }

    /// Formats elaborated `f".."` arguments into a freshly allocated `String`
    /// (`String::from_fmt(f"..")`).
    pub fn from_fmt(args: Arguments) -> (s: String) with Alloc
        requires is_valid_utf8(args.text())
        ensures s.view() == args.text()
    {
        let mut out = String::new();
        out.push_fmt(args);
        out
    }

    /// Byte length of `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len() && (n as Int) <= (isize::MAX as Int)
    {
        self.bytes.len()
    }

    /// Whether `self` holds zero bytes.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Allocated byte capacity of `self`.
    pub fn capacity(&self) -> (c: usize)
        ensures self.len() <= c
    {
        self.bytes.capacity()
    }

    /// Borrows the underlying UTF-8 bytes as `&[u8]`.
    pub fn as_bytes(&self) -> (b: &[u8])
        ensures b.len() == self.len() && b.view() == self.view()
    {
        self.bytes.as_slice()
    }

    /// Borrows `self` as a validated UTF-8 slice `&str`.
    pub fn as_str(&self) -> (s: &str)
        ensures s.len() == self.len() && s.view() == self.view()
    {
        from_utf8_proved(self.bytes.as_slice())
    }

    /// Consumes `self` and returns its backing `Vec<u8>` with zero allocation.
    pub fn into_bytes(self) -> (v: Vec<u8>)
        ensures v.view() == self.view()
    {
        self.bytes
    }

    /// Ensures capacity for at least `additional` more UTF-8 bytes.
    pub fn reserve(&mut self, additional: usize) with Alloc
        ensures self.view() == old(self).view()
        ensures (self.capacity() as Int) >= (self.len() as Int) + (additional as Int)
    {
        self.bytes.reserve(additional);
    }

    /// Shrinks the allocated byte capacity to `self.len()`.
    pub fn shrink_to_fit(&mut self) with Alloc
        ensures self.view() == old(self).view() && self.capacity() == self.len()
    {
        self.bytes.shrink_to_fit();
    }

    /// Appends UTF-8 slice `s` onto the back of `self`.
    pub fn push_str(&mut self, s: &str) with Alloc
        ensures self.view() == old(self).view() ++ s.view()
    {
        self.bytes.extend_from_slice(s.as_bytes());
    }

    /// Appends a single Unicode scalar `c` encoded as 1..=4 UTF-8 bytes onto `self`.
    pub fn push(&mut self, c: char) with Alloc
        ensures self.view() == old(self).view() ++ utf8_bytes_spec(c)
    {
        let (encoded, n) = c.encode_utf8_array();
        self.bytes.extend_from_slice(encoded.as_slice().sub_slice(0usize, n));
    }

    /// Removes and returns the final Unicode scalar of `self`, or `Option::None` if empty.
    pub fn pop(&mut self) -> (r: Option<char>)
        ensures match r {
            Option::Some(c) => old(self).len() > 0usize
                && self.view() ++ utf8_bytes_spec(c) == old(self).view(),
            Option::None => old(self).len() == 0usize && self.view() == Seq::empty(),
        }
    {
        let len = self.bytes.len();
        if len == 0usize {
            return Option::None;
        }
        let mut start = len - 1usize;
        while start > 0usize && ((self.bytes[start] & 0xc0u8) == 0x80u8)
            invariant start < len && len == self.bytes.len()
            invariant forall j in (start + 1usize)..len { (self.bytes[j] & 0xc0u8) == 0x80u8 }
            decreases start
        {
            start -= 1usize;
        }
        let w = len - start;
        let b0 = self.bytes[start];
        let cp: u32 = if w == 1usize {
            b0 as u32
        } else if w == 2usize {
            let b1 = self.bytes[start + 1usize];
            (((b0 & 0x1fu8) as u32) << 6u32) | ((b1 & 0x3fu8) as u32)
        } else if w == 3usize {
            let b1 = self.bytes[start + 1usize];
            let b2 = self.bytes[start + 2usize];
            ((((b0 & 0x0fu8) as u32) << 12u32) | (((b1 & 0x3fu8) as u32) << 6u32))
                | ((b2 & 0x3fu8) as u32)
        } else if w == 4usize {
            let b1 = self.bytes[start + 1usize];
            let b2 = self.bytes[start + 2usize];
            let b3 = self.bytes[start + 3usize];
            ((((b0 & 0x07u8) as u32) << 18u32) | (((b1 & 0x3fu8) as u32) << 12u32))
                | ((((b2 & 0x3fu8) as u32) << 6u32) | ((b3 & 0x3fu8) as u32))
        } else {
            unreachable()
        };
        let c = match char::from_u32(cp) {
            Option::Some(ch) => ch,
            Option::None => unreachable(),
        };
        self.bytes.truncate(start);
        Option::Some(c)
    }

    /// Shortens `self` to byte length `new_len` on a valid UTF-8 character boundary.
    pub fn truncate(&mut self, new_len: usize)
        requires new_len <= self.len() && self.as_str().is_char_boundary(new_len)
        ensures self.len() == new_len && self.view() == old(self).view().subrange(0, new_len as Nat)
    {
        self.bytes.truncate(new_len);
    }

    /// Clears all bytes of `self` while preserving allocated capacity (pure, empty row).
    pub fn clear(&mut self)
        ensures self.len() == 0usize && self.view() == Seq::empty()
        ensures self.capacity() == old(self).capacity()
    {
        self.bytes.clear();
    }

    /// Appends elaborated `f".."` `args` directly into `self`.
    ///
    /// Stops the program through the allocator's out-of-memory exit when the result would exceed
    /// `isize::MAX` bytes or the allocator refuses.
    pub fn push_fmt(&mut self, args: Arguments) with Alloc
        requires is_valid_utf8(args.text())
        ensures self.view() == old(self).view() ++ args.text()
    {
        let max_len: usize = isize::MAX.cast_unsigned();
        let max_add = max_len - self.bytes.len();
        match render_args_bounded(args, max_add) {
            Option::Some(rendered) => {
                self.bytes.extend_from_slice(rendered.as_slice());
            }
            Option::None => alloc_overflow(),
        }
    }
}

// ---- Standard trait implementations (hand-written; no `#[derive]` inside `std`) ---------------------

impl Default for String {
    fn default() -> (s: String)
        ensures s.len() == 0usize && s.view() == Seq::empty()
    {
        String::new()
    }
}

impl Clone for String {
    effect E = Alloc;

    fn clone(&self) -> (c: String) with Alloc
        ensures c.view() == self.view()
    {
        String { bytes: self.bytes.clone() }
    }
}

impl Eq for String {
    open fn eq(&self, other: &String) -> (eq: bool)
        ensures eq <==> (self.view() == other.view())
    {
        self.bytes.eq(&other.bytes)
    }
    law eq_spec(a, b) by crush([String::eq, Vec::eq_spec]);
}

impl Ord for String {
    open fn cmp(&self, other: &String) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
    law cmp_eq(a, b) by crush([String::cmp, <str as Ord>::cmp_eq]);
    law cmp_antisym(a, b) by crush([String::cmp, <str as Ord>::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([String::cmp, <str as Ord>::cmp_trans]);
}

impl Hash for String {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.as_str().hash(state)
    }
}

impl Deref for String {
    type Target = str;

    fn deref(&self) -> (s: &str)
        ensures s.len() == self.len() && s.view() == self.view()
    {
        self.as_str()
    }
}

impl Write for String {
    effect E = Alloc;

    ghost fn written(&self) -> Seq<u8> {
        self.view()
    }

    fn write_str(&mut self, s: &str) -> (r: Result<(), FmtError>) with Alloc {
        let max_len: usize = isize::MAX.cast_unsigned();
        if s.len() > (max_len - self.len()) {
            Result::Err(FmtError)
        } else {
            self.push_str(s);
            Result::Ok(())
        }
    }

    fn write_char(&mut self, c: char) -> (r: Result<(), FmtError>) with Alloc {
        let (encoded, n) = c.encode_utf8_array();
        let max_len: usize = isize::MAX.cast_unsigned();
        if n > (max_len - self.len()) {
            Result::Err(FmtError)
        } else {
            self.bytes.extend_from_slice(encoded.as_slice().sub_slice(0usize, n));
            Result::Ok(())
        }
    }

    fn write_fmt(&mut self, args: Arguments) -> (r: Result<(), FmtError>) with Alloc {
        let max_len: usize = isize::MAX.cast_unsigned();
        let max_add = max_len - self.bytes.len();
        match render_args_bounded(args, max_add) {
            Option::Some(rendered) => match validate_utf8(rendered.as_slice()) {
                Result::Ok(()) => {
                    self.bytes.extend_from_slice(rendered.as_slice());
                    Result::Ok(())
                }
                Result::Err(_) => Result::Err(FmtError),
            },
            Option::None => Result::Err(FmtError),
        }
    }
}

impl Display for String {
    ghost fn display_text(&self) -> Seq<u8> {
        self.view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str(self.as_str())
    }
}

impl Debug for String {
    ghost fn debug_text(&self) -> Seq<u8> {
        Seq::singleton(b'"') ++ self.view() ++ Seq::singleton(b'"')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('"')?;
        f.write_str(self.as_str())?;
        f.write_char('"')
    }
}

// ---- `String` specification laws --------------------------------------------------------------------

/// `String::new()` has empty view and length `0`.
#[simp]
pub law string_new_empty()
    ensures String::new().view() == Seq::empty() && String::new().len() == 0usize
    by crush([String::new::body]);

/// Every `String`'s view is valid RFC 3629 UTF-8.
#[simp]
pub law string_view_valid_utf8(s: &String)
    ensures is_valid_utf8(s.view())
    by crush([String::view]);

/// `s.as_str().view()` equals `s.view()`.
#[simp]
pub law string_as_str_view(s: &String)
    ensures s.as_str().view() == s.view()
    by crush([String::as_str::body]);

/// `String::from_str(s)` preserves `s.view()` under every `Alloc` handler.
#[simp]
pub law string_from_str_view(s: &str) with Alloc
    ensures String::from_str(s).view() == s.view()
    by crush([String::from_str::body]);

/// `String::from_fmt(args)` matches `args.text()` under every `Alloc` handler.
#[simp]
pub law string_from_fmt_text(args: Arguments) with Alloc
    requires is_valid_utf8(args.text())
    ensures String::from_fmt(args).view() == args.text()
    by crush([String::from_fmt::body]);

/// Converting a `String` into its `Vec<u8>` and back via `from_utf8_proved` preserves its view.
#[simp]
pub law string_into_bytes_roundtrip(s: String)
    ensures String::from_utf8_proved(s.into_bytes()).view() == s.view()
    by crush([String::into_bytes::body, String::from_utf8_proved::body, string_view_valid_utf8]);
