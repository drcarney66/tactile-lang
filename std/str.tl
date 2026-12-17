//! UTF-8 string slice `str` view, validation, iterators, and slicing helpers (`std/str.tl`).
//!
//! Builds on unsized `lang::str::str` (`!Sized`, `#[lang("str")]`).
//! Provides:
//! - `impl View for str` viewing `&str` as its validated UTF-8 `Seq<u8>`;
//! - complete constructive RFC 3629 ghost UTF-8 validation (`is_valid_utf8`, `utf8_char_width_at`,
//!   `decode_utf8_scalar_at`, `chars_spec`);
//! - `Utf8Error`, `from_utf8`, `from_utf8_proved`, and `validate_utf8`;
//! - zero-allocation `Bytes`, `Chars`, and `CharIndices` iterators with `seen()`/`remaining()`;
//! - checked sub-slicing, splitting, prefix/suffix tests, ASCII trimming, and UTF-8 laws.

use crate::char::utf8_bytes_spec;
use crate::clone::Clone;
use crate::cmp::View;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, usize};
use lang::iter::Iterator;
use lang::option::Option;
use lang::ptr::dangling;
use lang::result::Result;
use lang::seq::Seq;
use tactics_api::attrs::{elim, simp};

pub use lang::str::str;

// ---- Ghost UTF-8 byte-sequence specification --------------------------------------------------------

/// Converts the first `n <= bs.len()` bytes of slice `bs` into a pure `Seq<u8>`.
pub open(pub) ghost fn bytes_to_seq(bs: &[u8], n: usize) -> (s: Seq<u8>)
    requires n <= bs.len()
    ensures s.len() == (n as Nat) && forall i in 0usize..n { s.index_at(i as Nat) == bs[i] }
    decreases n
{
    if n == 0usize {
        Seq::empty()
    } else {
        bytes_to_seq(bs, n - 1usize).push(bs[n - 1usize])
    }
}

/// Views unsized `str` (and `&str` via auto-deref) as its underlying validated UTF-8 `Seq<u8>`
/// (: `View::Self` carries no implicit `Sized` bound).
impl View for str {
    ghost type V = Seq<u8>;

    open(pub) ghost fn view(&self) -> Seq<u8> {
        bytes_to_seq(self.as_bytes(), self.len())
    }
}

/// Whether byte `b` is a UTF-8 continuation byte (`0x80..=0xbf`, top two bits `10`).
pub open(pub) ghost fn is_utf8_cont(b: u8) -> bool {
    (b & 0xc0u8) == 0x80u8
}

/// Returns the valid RFC 3629 UTF-8 byte width (`1..=4`) of the scalar starting at `s[i]`,
/// rejecting overlong encodings, UTF-16 surrogates (`U+D800..=U+DFFF`), and code points above `U+10FFFF`.
pub open(pub) ghost fn utf8_char_width_at(s: Seq<u8>, i: Nat) -> Option<Nat> {
    if i >= s.len() {
        return Option::None;
    }
    let b0 = s.index_at(i);
    if b0 <= 0x7fu8 {
        Option::Some(1)
    } else if 0xc2u8 <= b0 && b0 <= 0xdfu8 {
        if i + 2 <= s.len() && is_utf8_cont(s.index_at(i + 1)) {
            Option::Some(2)
        } else {
            Option::None
        }
    } else if b0 == 0xe0u8 {
        if i + 3 <= s.len()
            && 0xa0u8 <= s.index_at(i + 1) && s.index_at(i + 1) <= 0xbfu8
            && is_utf8_cont(s.index_at(i + 2))
        {
            Option::Some(3)
        } else {
            Option::None
        }
    } else if (0xe1u8 <= b0 && b0 <= 0xecu8) || (0xeeu8 <= b0 && b0 <= 0xefu8) {
        if i + 3 <= s.len() && is_utf8_cont(s.index_at(i + 1)) && is_utf8_cont(s.index_at(i + 2)) {
            Option::Some(3)
        } else {
            Option::None
        }
    } else if b0 == 0xedu8 {
        if i + 3 <= s.len()
            && 0x80u8 <= s.index_at(i + 1) && s.index_at(i + 1) <= 0x9fu8
            && is_utf8_cont(s.index_at(i + 2))
        {
            Option::Some(3)
        } else {
            Option::None
        }
    } else if b0 == 0xf0u8 {
        if i + 4 <= s.len()
            && 0x90u8 <= s.index_at(i + 1) && s.index_at(i + 1) <= 0xbfu8
            && is_utf8_cont(s.index_at(i + 2))
            && is_utf8_cont(s.index_at(i + 3))
        {
            Option::Some(4)
        } else {
            Option::None
        }
    } else if 0xf1u8 <= b0 && b0 <= 0xf3u8 {
        if i + 4 <= s.len()
            && is_utf8_cont(s.index_at(i + 1))
            && is_utf8_cont(s.index_at(i + 2))
            && is_utf8_cont(s.index_at(i + 3))
        {
            Option::Some(4)
        } else {
            Option::None
        }
    } else if b0 == 0xf4u8 {
        if i + 4 <= s.len()
            && 0x80u8 <= s.index_at(i + 1) && s.index_at(i + 1) <= 0x8fu8
            && is_utf8_cont(s.index_at(i + 2))
            && is_utf8_cont(s.index_at(i + 3))
        {
            Option::Some(4)
        } else {
            Option::None
        }
    } else {
        Option::None
    }
}

/// Whether suffix `s[i..]` is valid RFC 3629 UTF-8.
pub open(pub) ghost fn is_valid_utf8_from(s: Seq<u8>, i: Nat) -> bool
    requires i <= s.len()
    decreases s.len() - i
{
    if i == s.len() {
        true
    } else {
        match utf8_char_width_at(s, i) {
            Option::Some(w) => if i + w <= s.len() && w >= 1 { is_valid_utf8_from(s, i + w) } else { false },
            Option::None => false,
        }
    }
}

/// Complete RFC 3629 UTF-8 validity predicate over a byte sequence `s: Seq<u8>`.
pub open(pub) ghost fn is_valid_utf8(s: Seq<u8>) -> bool {
    is_valid_utf8_from(s, 0)
}

/// Decodes one UTF-8 scalar and its byte width (`1..=4`) at offset `i` of `s`.
pub open(pub) ghost fn decode_utf8_scalar_at(s: Seq<u8>, i: Nat) -> Option<(char, Nat)> {
    match utf8_char_width_at(s, i) {
        Option::None => Option::None,
        Option::Some(w) => {
            if w == 1 {
                Option::Some((char::narrow(s.index_at(i) as u32), 1))
            } else if w == 2 {
                let cp: u32 = (((s.index_at(i) & 0x1fu8) as u32) << 6u32)
                    | ((s.index_at(i + 1) & 0x3fu8) as u32);
                match char::from_u32(cp) {
                    Option::Some(c) => Option::Some((c, 2)),
                    Option::None => Option::None,
                }
            } else if w == 3 {
                let cp: u32 = (((s.index_at(i) & 0x0fu8) as u32) << 12u32)
                    | (((s.index_at(i + 1) & 0x3fu8) as u32) << 6u32)
                    | ((s.index_at(i + 2) & 0x3fu8) as u32);
                match char::from_u32(cp) {
                    Option::Some(c) => Option::Some((c, 3)),
                    Option::None => Option::None,
                }
            } else {
                let cp: u32 = (((s.index_at(i) & 0x07u8) as u32) << 18u32)
                    | (((s.index_at(i + 1) & 0x3fu8) as u32) << 12u32)
                    | (((s.index_at(i + 2) & 0x3fu8) as u32) << 6u32)
                    | ((s.index_at(i + 3) & 0x3fu8) as u32);
                match char::from_u32(cp) {
                    Option::Some(c) => Option::Some((c, 4)),
                    Option::None => Option::None,
                }
            }
        }
    }
}

/// Sequence of Unicode scalar values decoded from valid UTF-8 suffix `s[i..]`.
pub open(pub) ghost fn chars_spec_from(s: Seq<u8>, i: Nat) -> Seq<char>
    requires i <= s.len()
    decreases s.len() - i
{
    if i == s.len() {
        Seq::empty()
    } else {
        match decode_utf8_scalar_at(s, i) {
            Option::Some((c, w)) => {
                if w >= 1 && i + w <= s.len() {
                    Seq::cons(c, chars_spec_from(s, i + w))
                } else {
                    Seq::empty()
                }
            }
            Option::None => Seq::empty(),
        }
    }
}

/// Sequence of Unicode scalar values decoded from valid UTF-8 byte sequence `s`.
pub open(pub) ghost fn chars_spec(s: Seq<u8>) -> Seq<char> {
    chars_spec_from(s, 0)
}

/// Sequence of `(byte_offset, char)` pairs decoded from valid UTF-8 suffix `s[i..]`.
pub open(pub) ghost fn char_indices_spec_from(s: Seq<u8>, i: usize) -> Seq<(usize, char)>
    requires (i as Nat) <= s.len() && s.len() <= (usize::MAX as Nat)
    decreases s.len() - (i as Nat)
{
    if (i as Nat) == s.len() {
        Seq::empty()
    } else {
        match decode_utf8_scalar_at(s, i as Nat) {
            Option::Some((c, w)) => {
                if 1 <= w && w <= 4 && (i as Nat) + w <= s.len() {
                    let step: usize = if w == 1 { 1usize } else if w == 2 { 2usize } else if w == 3 { 3usize } else { 4usize };
                    Seq::cons((i, c), char_indices_spec_from(s, i.wrapping_add(step)))
                } else {
                    Seq::empty()
                }
            }
            Option::None => Seq::empty(),
        }
    }
}

/// Ghost character-boundary predicate over a byte sequence `s`.
pub open(pub) ghost fn is_char_boundary_spec(s: Seq<u8>, idx: Nat) -> bool {
    idx == s.len() || (idx < s.len() && !is_utf8_cont(s.index_at(idx)))
}

// ---- UTF-8 validation errors and constructors -------------------------------------------------------

/// Location and length of the first invalid UTF-8 byte sequence encountered during validation.
pub struct Utf8Error {
    /// Byte index of the first invalid byte; prefix `v[..valid_up_to]` is valid UTF-8.
    pub valid_up_to: usize,
    /// Length (`1..=3`) of the malformed byte sequence, or `Option::None` on unexpected end of input.
    pub error_len: Option<usize>,
}

impl Copy for Utf8Error {
    open(pub) fn copy(&self) -> (r: Utf8Error)
        ensures r == *self
    {
        Utf8Error { valid_up_to: self.valid_up_to, error_len: self.error_len.copy() }
    }
}

impl Clone for Utf8Error {
    open(pub) fn clone(&self) -> (c: Utf8Error)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Utf8Error {
    open(pub) fn eq(&self, other: &Utf8Error) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.valid_up_to == other.valid_up_to && self.error_len == other.error_len
    }
    law eq_spec(a, b) by crush([Utf8Error::eq]);
}

impl Utf8Error {
    /// Byte index of the first invalid byte; prefix `v[..self.valid_up_to()]` is valid UTF-8.
    pub open(pub) fn valid_up_to(&self) -> (n: usize)
        ensures n == self.valid_up_to
    {
        self.valid_up_to
    }

    /// Length (`1..=3`) of the malformed byte sequence, or `Option::None` on unexpected end of input.
    pub open(pub) fn error_len(&self) -> (n: Option<usize>)
        ensures n == self.error_len
    {
        self.error_len
    }
}

/// Executable check for a UTF-8 continuation byte (`0x80..=0xbf`, top two bits `10`).
open fn is_cont_byte(b: u8) -> (ok: bool)
    ensures ok <==> is_utf8_cont(b)
{
    (b & 0xc0u8) == 0x80u8
}

/// Validates that byte slice `v` is well-formed UTF-8 without constructing a `&str`.
pub fn validate_utf8(v: &[u8]) -> (r: Result<(), Utf8Error>)
    ensures match r {
        Result::Ok(()) => is_valid_utf8(bytes_to_seq(v, v.len())),
        Result::Err(e) => !is_valid_utf8(bytes_to_seq(v, v.len()))
            && e.valid_up_to() <= v.len()
            && is_valid_utf8(bytes_to_seq(v, e.valid_up_to())),
    }
{
    let n = v.len();
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        invariant is_valid_utf8(bytes_to_seq(v, i))
        invariant is_valid_utf8(bytes_to_seq(v, n)) <==> is_valid_utf8_from(bytes_to_seq(v, n), i as Nat)
        decreases n - i
    {
        let b0 = v[i];
        if b0 <= 0x7fu8 {
            i += 1usize;
        } else if 0xc2u8 <= b0 && b0 <= 0xdfu8 {
            if i + 1usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 1usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
            }
            i += 2usize;
        } else if b0 == 0xe0u8 {
            if i + 1usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            let b1 = v[i + 1usize];
            if !(0xa0u8 <= b1 && b1 <= 0xbfu8) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
            }
            if i + 2usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 2usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(2usize) });
            }
            i += 3usize;
        } else if (0xe1u8 <= b0 && b0 <= 0xecu8) || (0xeeu8 <= b0 && b0 <= 0xefu8) {
            if i + 1usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 1usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
            }
            if i + 2usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 2usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(2usize) });
            }
            i += 3usize;
        } else if b0 == 0xedu8 {
            if i + 1usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            let b1 = v[i + 1usize];
            if !(0x80u8 <= b1 && b1 <= 0x9fu8) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
            }
            if i + 2usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 2usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(2usize) });
            }
            i += 3usize;
        } else if b0 == 0xf0u8 {
            if i + 1usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            let b1 = v[i + 1usize];
            if !(0x90u8 <= b1 && b1 <= 0xbfu8) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
            }
            if i + 2usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 2usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(2usize) });
            }
            if i + 3usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 3usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(3usize) });
            }
            i += 4usize;
        } else if 0xf1u8 <= b0 && b0 <= 0xf3u8 {
            if i + 1usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 1usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
            }
            if i + 2usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 2usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(2usize) });
            }
            if i + 3usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 3usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(3usize) });
            }
            i += 4usize;
        } else if b0 == 0xf4u8 {
            if i + 1usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            let b1 = v[i + 1usize];
            if !(0x80u8 <= b1 && b1 <= 0x8fu8) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
            }
            if i + 2usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 2usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(2usize) });
            }
            if i + 3usize == n {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::None });
            }
            if !is_cont_byte(v[i + 3usize]) {
                return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(3usize) });
            }
            i += 4usize;
        } else {
            return Result::Err(Utf8Error { valid_up_to: i, error_len: Option::Some(1usize) });
        }
    }
    Result::Ok(())
}

/// Validates byte slice `v` as UTF-8 and borrows it as `&str`, or returns `Utf8Error` at the first
/// malformed sequence.
pub fn from_utf8(v: &[u8]) -> (r: Result<&str, Utf8Error>)
    ensures match r {
        Result::Ok(s) => is_valid_utf8(bytes_to_seq(v, v.len()))
            && s.as_bytes() == v
            && s.view() == bytes_to_seq(v, v.len()),
        Result::Err(e) => !is_valid_utf8(bytes_to_seq(v, v.len()))
            && e.valid_up_to() <= v.len()
            && is_valid_utf8(bytes_to_seq(v, e.valid_up_to())),
    }
{
    match validate_utf8(v) {
        Result::Ok(()) => Result::Ok(from_utf8_proved(v)),
        Result::Err(e) => Result::Err(e),
    }
}

/// Kernel UTF-8 string constructor over a validated byte sequence (`String.fromUTF8!`).
#[kernel("String.fromUTF8!")]
pub ghost fn kernel_str_from_utf8(s: Seq<u8>) -> &str
    requires is_valid_utf8(s);

/// Cross-crate transparent specification for zero-copy `&[u8] -> &str` conversion.
pub open(pub) ghost fn from_utf8_proved_def(v: &[u8]) -> &str
    requires is_valid_utf8(bytes_to_seq(v, v.len()))
{
    kernel_str_from_utf8(bytes_to_seq(v, v.len()))
}

/// Zero-cost conversion of `&[u8]` to `&str` when the caller proves `is_valid_utf8(bytes_to_seq(v, v.len()))`.
#[ext_op(from_utf8_proved_def)]
pub fn from_utf8_proved(v: &[u8]) -> (s: &str)
    requires is_valid_utf8(bytes_to_seq(v, v.len()))
    ensures s == from_utf8_proved_def(v)
    ensures s.as_bytes() == v && s.view() == bytes_to_seq(v, v.len());

/// Decodes one valid UTF-8 scalar and its byte width (`1..=4`) starting at `bs[pos]`.
fn decode_utf8_at(bs: &[u8], pos: usize) -> (c: char, step: usize)
    requires pos < bs.len() && is_valid_utf8_from(bytes_to_seq(bs, bs.len()), pos as Nat)
    ensures 1usize <= step && step <= 4usize && pos + step <= bs.len()
    ensures decode_utf8_scalar_at(bytes_to_seq(bs, bs.len()), pos as Nat) == Option::Some((c, step as Nat))
{
    let b0 = bs[pos];
    if b0 <= 0x7fu8 {
        (char::narrow(b0 as u32), 1usize)
    } else if b0 <= 0xdfu8 {
        let b1 = bs[pos + 1usize];
        let cp: u32 = (((b0 & 0x1fu8) as u32) << 6u32) | ((b1 & 0x3fu8) as u32);
        (char::narrow(cp), 2usize)
    } else if b0 <= 0xefu8 {
        let b1 = bs[pos + 1usize];
        let b2 = bs[pos + 2usize];
        let cp: u32 = (((b0 & 0x0fu8) as u32) << 12u32)
            | (((b1 & 0x3fu8) as u32) << 6u32)
            | ((b2 & 0x3fu8) as u32);
        (char::narrow(cp), 3usize)
    } else {
        let b1 = bs[pos + 1usize];
        let b2 = bs[pos + 2usize];
        let b3 = bs[pos + 3usize];
        let cp: u32 = (((b0 & 0x07u8) as u32) << 18u32)
            | (((b1 & 0x3fu8) as u32) << 12u32)
            | (((b2 & 0x3fu8) as u32) << 6u32)
            | ((b3 & 0x3fu8) as u32);
        (char::narrow(cp), 4usize)
    }
}

/// Kernel specification for extracting the base byte pointer of a slice.
#[kernel("Ptr.ofSlice")]
pub ghost fn kernel_slice_as_ptr(bs: &[u8]) -> *const u8;

/// Cross-crate transparent specification for `str::as_ptr`.
pub open(pub) ghost fn str_as_ptr_def(s: &str) -> *const u8 {
    kernel_slice_as_ptr(s.as_bytes())
}

#[ext_op(str_as_ptr_def)]
fn prim_str_as_ptr(s: &str) -> (p: *const u8)
    ensures p == str_as_ptr_def(s) && p.addr() <= usize::MAX;

// ---- String slice iterators (`Bytes`, `Chars`, `CharIndices`) ---------------------------------------

/// Iterator over the raw UTF-8 bytes of a `&str`.
pub struct Bytes {
    bytes: &[u8],
    pos: usize,
} invariant {
    self.pos <= self.bytes.len()
}

impl Iterator for Bytes {
    type Item = u8;

    ghost fn seen(&self) -> Seq<u8> {
        bytes_to_seq(self.bytes, self.pos)
    }

    ghost fn remaining(&self) -> Seq<u8> {
        bytes_to_seq(self.bytes, self.bytes.len()).subrange(self.pos as Nat, self.bytes.len() as Nat)
    }

    fn next(&mut self) -> (r: Option<u8>)
        ensures match r {
            Option::Some(b) => old(self).remaining().len() > 0 && b == old(self).remaining()[0]
                && self.seen() == old(self).seen().push(b)
                && self.remaining() == old(self).remaining()[1..],
            Option::None => old(self).remaining().len() == 0
                && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1usize;
            Option::Some(b)
        } else {
            Option::None
        }
    }
}

/// Iterator over the decoded Unicode scalar values (`char`) of a `&str`.
pub struct Chars {
    src: &str,
    pos: usize,
} invariant {
    self.pos <= self.src.len() && self.src.is_char_boundary(self.pos)
}

impl View for Chars {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.src.view().subrange(self.pos as Nat, self.src.len() as Nat)
    }
}

impl Chars {
    /// Returns the unread suffix of the underlying `&str`.
    pub fn as_str(&self) -> (s: &str) from *self
        ensures s.view() == self.view()
    {
        self.src.sub_slice(self.pos, self.src.len())
    }
}

impl Iterator for Chars {
    type Item = char;

    ghost fn seen(&self) -> Seq<char> {
        chars_spec(self.src.view().subrange(0, self.pos as Nat))
    }

    ghost fn remaining(&self) -> Seq<char> {
        chars_spec_from(self.src.view(), self.pos as Nat)
    }

    fn next(&mut self) -> (r: Option<char>)
        ensures match r {
            Option::Some(c) => old(self).remaining().len() > 0 && c == old(self).remaining()[0]
                && self.seen() == old(self).seen().push(c)
                && self.remaining() == old(self).remaining()[1..],
            Option::None => old(self).remaining().len() == 0
                && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.pos == self.src.len() {
            Option::None
        } else {
            let (c, step) = decode_utf8_at(self.src.as_bytes(), self.pos);
            self.pos += step;
            Option::Some(c)
        }
    }
}

/// Iterator over `(byte_offset, char)` pairs of a `&str`.
pub struct CharIndices {
    src: &str,
    pos: usize,
} invariant {
    self.pos <= self.src.len() && self.src.is_char_boundary(self.pos)
}

impl View for CharIndices {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.src.view().subrange(self.pos as Nat, self.src.len() as Nat)
    }
}

impl CharIndices {
    /// Returns the unread suffix of the underlying `&str`.
    pub fn as_str(&self) -> (s: &str) from *self
        ensures s.view() == self.view()
    {
        self.src.sub_slice(self.pos, self.src.len())
    }
}

impl Iterator for CharIndices {
    type Item = (usize, char);

    ghost fn seen(&self) -> Seq<(usize, char)> {
        char_indices_spec_from(self.src.view().subrange(0, self.pos as Nat), 0usize)
    }

    ghost fn remaining(&self) -> Seq<(usize, char)> {
        char_indices_spec_from(self.src.view(), self.pos)
    }

    fn next(&mut self) -> (r: Option<(usize, char)>)
        ensures match r {
            Option::Some(p) => old(self).remaining().len() > 0 && p == old(self).remaining()[0]
                && self.seen() == old(self).seen().push(p)
                && self.remaining() == old(self).remaining()[1..],
            Option::None => old(self).remaining().len() == 0
                && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.pos == self.src.len() {
            Option::None
        } else {
            let idx = self.pos;
            let (c, step) = decode_utf8_at(self.src.as_bytes(), idx);
            self.pos += step;
            Option::Some((idx, c))
        }
    }
}

// ---- Inherent methods on `str` ----------------------------------------------------------------------

impl str {
    /// Raw pointer to the first UTF-8 byte of `self`.
    pub fn as_ptr(&self) -> (p: *const u8)
        ensures p.addr() <= usize::MAX
    {
        if self.is_empty() {
            dangling::<u8>()
        } else {
            prim_str_as_ptr(self)
        }
    }

    /// Checked sub-slice `&self[lo..hi]`, returning `Option::None` if out of bounds or not on
    /// UTF-8 character boundaries.
    pub fn get(&self, lo: usize, hi: usize) -> (r: Option<&str>)
        ensures match r {
            Option::Some(s) => lo <= hi && hi <= self.len()
                && self.is_char_boundary(lo) && self.is_char_boundary(hi)
                && s.view() == self.view().subrange(lo as Nat, hi as Nat),
            Option::None => !(lo <= hi && hi <= self.len()
                && self.is_char_boundary(lo) && self.is_char_boundary(hi)),
        }
    {
        if lo <= hi && hi <= self.len() && self.is_char_boundary(lo) && self.is_char_boundary(hi) {
            Option::Some(self.sub_slice(lo, hi))
        } else {
            Option::None
        }
    }

    /// Splits `self` at valid UTF-8 character boundary `mid <= self.len()` into `(&self[..mid], &self[mid..])`.
    pub fn split_at(&self, mid: usize) -> (lo: &str, hi: &str)
        requires mid <= self.len() && self.is_char_boundary(mid)
        ensures lo.len() == mid && hi.len() == (self.len() - mid)
        ensures lo.view() == self.view().subrange(0, mid as Nat)
        ensures hi.view() == self.view().subrange(mid as Nat, self.len() as Nat)
        ensures lo.view() ++ hi.view() == self.view()
    {
        (self.sub_slice(0usize, mid), self.sub_slice(mid, self.len()))
    }

    /// Returns a zero-allocation iterator over the UTF-8 bytes of `self`.
    pub fn bytes(&self) -> (it: Bytes)
        ensures it.seen() == Seq::empty() && it.remaining() == self.view()
    {
        Bytes { bytes: self.as_bytes(), pos: 0usize }
    }

    /// Returns a zero-allocation iterator over the decoded Unicode scalar values of `self`.
    pub fn chars(&self) -> (it: Chars)
        ensures it.seen() == Seq::empty() && it.remaining() == chars_spec(self.view())
        ensures it.view() == self.view()
    {
        Chars { src: self, pos: 0usize }
    }

    /// Returns a zero-allocation iterator over `(byte_offset, char)` pairs of `self`.
    pub fn char_indices(&self) -> (it: CharIndices)
        ensures it.seen() == Seq::empty() && it.remaining() == char_indices_spec_from(self.view(), 0usize)
        ensures it.view() == self.view()
    {
        CharIndices { src: self, pos: 0usize }
    }

    /// Whether every byte of `self` is 7-bit ASCII (`<= 0x7f`).
    pub fn is_ascii(&self) -> (ok: bool)
        ensures ok <==> forall i in 0usize..self.len() { self.as_bytes()[i] <= 0x7fu8 }
    {
        let bs = self.as_bytes();
        for i in 0usize..bs.len()
            invariant forall j in 0usize..i { bs[j] <= 0x7fu8 }
        {
            if bs[i] > 0x7fu8 {
                return false;
            }
        }
        true
    }

    /// Whether `self` begins with byte-exact prefix `pat`.
    pub fn starts_with(&self, pat: &str) -> (ok: bool)
        ensures ok <==> (pat.len() <= self.len()
            && self.view().subrange(0, pat.len() as Nat) == pat.view())
    {
        if pat.len() > self.len() {
            return false;
        }
        let a = self.as_bytes();
        let b = pat.as_bytes();
        for i in 0usize..b.len()
            invariant b.len() <= a.len() && forall j in 0usize..i { a[j] == b[j] }
        {
            if a[i] != b[i] {
                return false;
            }
        }
        true
    }

    /// Whether `self` ends with byte-exact suffix `pat`.
    pub fn ends_with(&self, pat: &str) -> (ok: bool)
        ensures ok <==> (pat.len() <= self.len()
            && self.view().subrange((self.len() - pat.len()) as Nat, self.len() as Nat) == pat.view())
    {
        if pat.len() > self.len() {
            return false;
        }
        let off = self.len() - pat.len();
        let a = self.as_bytes();
        let b = pat.as_bytes();
        for i in 0usize..b.len()
            invariant off + b.len() == a.len() && forall j in 0usize..i { a[off + j] == b[j] }
        {
            if a[off + i] != b[i] {
                return false;
            }
        }
        true
    }

    /// Removes prefix `pat` from `self` when present, returning the remaining suffix.
    pub fn strip_prefix(&self, pat: &str) -> (r: Option<&str>)
        ensures match r {
            Option::Some(rest) => pat.view() ++ rest.view() == self.view(),
            Option::None => !self.starts_with(pat),
        }
    {
        if self.starts_with(pat) {
            Option::Some(self.sub_slice(pat.len(), self.len()))
        } else {
            Option::None
        }
    }

    /// Removes suffix `pat` from `self` when present, returning the remaining prefix.
    pub fn strip_suffix(&self, pat: &str) -> (r: Option<&str>)
        ensures match r {
            Option::Some(rest) => rest.view() ++ pat.view() == self.view(),
            Option::None => !self.ends_with(pat),
        }
    {
        if self.ends_with(pat) {
            Option::Some(self.sub_slice(0usize, self.len() - pat.len()))
        } else {
            Option::None
        }
    }

    /// Strips leading ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\x0c'`, `'\r'`).
    pub fn trim_ascii_start(&self) -> (s: &str)
        ensures s.len() <= self.len()
        ensures s.view() == self.view().subrange((self.len() - s.len()) as Nat, self.len() as Nat)
    {
        let bs = self.as_bytes();
        let mut i: usize = 0usize;
        while i < bs.len()
            && (bs[i] == b' ' || bs[i] == b'\t' || bs[i] == b'\n' || bs[i] == 0x0cu8 || bs[i] == b'\r')
            invariant i <= bs.len() && self.is_char_boundary(i)
            decreases bs.len() - i
        {
            i += 1usize;
        }
        self.sub_slice(i, self.len())
    }

    /// Strips trailing ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\x0c'`, `'\r'`).
    pub fn trim_ascii_end(&self) -> (s: &str)
        ensures s.len() <= self.len()
        ensures s.view() == self.view().subrange(0, s.len() as Nat)
    {
        let bs = self.as_bytes();
        let mut end: usize = bs.len();
        while end > 0usize
            && (bs[end - 1usize] == b' '
                || bs[end - 1usize] == b'\t'
                || bs[end - 1usize] == b'\n'
                || bs[end - 1usize] == 0x0cu8
                || bs[end - 1usize] == b'\r')
            invariant end <= bs.len() && self.is_char_boundary(end)
            decreases end
        {
            end -= 1usize;
        }
        self.sub_slice(0usize, end)
    }

    /// Strips both leading and trailing ASCII whitespace.
    pub fn trim_ascii(&self) -> (s: &str)
        ensures s.len() <= self.len()
    {
        self.trim_ascii_start().trim_ascii_end()
    }

    /// Returns the byte offset of the first occurrence of `needle` in `self`, or `Option::None`.
    pub fn find_byte(&self, needle: u8) -> (r: Option<usize>)
        ensures match r {
            Option::Some(i) => i < self.len()
                && self.as_bytes()[i] == needle
                && forall j in 0usize..i { self.as_bytes()[j] != needle },
            Option::None => forall j in 0usize..self.len() { self.as_bytes()[j] != needle },
        }
    {
        let bs = self.as_bytes();
        for i in 0usize..bs.len()
            invariant forall j in 0usize..i { bs[j] != needle }
        {
            if bs[i] == needle {
                return Option::Some(i);
            }
        }
        Option::None
    }

    /// Whether `pat` appears as a contiguous substring of `self`.
    pub fn contains_str(&self, pat: &str) -> (ok: bool)
        ensures ok <==> exists i: Nat {
            i + (pat.len() as Nat) <= self.view().len()
                && self.view().subrange(i, i + (pat.len() as Nat)) == pat.view()
        }
    {
        let n = self.len();
        let m = pat.len();
        if m == 0usize {
            return true;
        }
        if m > n {
            return false;
        }
        let a = self.as_bytes();
        let b = pat.as_bytes();
        let end = (n - m) + 1usize;
        for i in 0usize..end
            invariant m >= 1usize && end <= n && (end as Nat) + (m as Nat) == (n as Nat) + 1
            invariant forall p in 0usize..i {
                self.view().subrange(p as Nat, (p as Nat) + (m as Nat)) != pat.view()
            }
        {
            let mut matched = true;
            for j in 0usize..m
                invariant matched <==> forall k in 0usize..j { a[i + k] == b[k] }
            {
                if a[i + j] != b[j] {
                    matched = false;
                    break;
                }
            }
            if matched {
                return true;
            }
        }
        false
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every `&str`'s `view()` is valid RFC 3629 UTF-8.
#[simp]
pub law str_view_valid_utf8(s: &str)
    ensures is_valid_utf8(s.view())
    by crush([str::view]);

/// Every `&str`'s `view()` has length `s.len()`.
#[simp]
pub law str_view_len(s: &str)
    ensures s.view().len() == (s.len() as Nat)
    by crush([str::view, bytes_to_seq]);

/// The empty byte sequence is valid UTF-8.
#[simp]
pub law utf8_empty_valid()
    ensures is_valid_utf8(Seq::empty())
    by simp([is_valid_utf8, is_valid_utf8_from, Seq::empty]);

/// Every pure 7-bit ASCII byte sequence is valid UTF-8.
pub law utf8_ascii_valid(s: Seq<u8>)
    requires forall i in 0..s.len() { s.index_at(i) <= 0x7fu8 }
    ensures is_valid_utf8(s)
    by crush([is_valid_utf8, is_valid_utf8_from, utf8_char_width_at]);

/// Concatenating two valid UTF-8 byte sequences yields a valid UTF-8 byte sequence.
#[elim]
pub law utf8_concat_valid(a: Seq<u8>, b: Seq<u8>)
    requires is_valid_utf8(a) && is_valid_utf8(b)
    ensures is_valid_utf8(a ++ b)
    by crush([is_valid_utf8, is_valid_utf8_from, utf8_char_width_at]);

/// Every Unicode scalar's canonical UTF-8 encoding `utf8_bytes_spec(c)` is valid UTF-8.
#[simp]
pub law utf8_char_valid(c: char)
    ensures is_valid_utf8(utf8_bytes_spec(c))
    by bv([is_valid_utf8, is_valid_utf8_from, utf8_char_width_at, utf8_bytes_spec]);

/// Both endpoints `0` and `s.len()` are always UTF-8 character boundaries.
#[simp]
pub law str_boundary_ends(s: &str)
    ensures s.is_char_boundary(0usize) && s.is_char_boundary(s.len())
    by simp([str::is_char_boundary]);

/// Splitting a `&str` at any character boundary and concatenating the views recovers `s.view()`.
pub law str_split_at_concat(s: &str, mid: usize)
    requires mid <= s.len() && s.is_char_boundary(mid)
    ensures {
        let (lo, hi) = s.split_at(mid);
        lo.view() ++ hi.view() == s.view()
    }
    by crush([str::split_at::ensures(s, mid), Seq::ext]);

/// Validating `s.as_bytes()` via `from_utf8` always succeeds and recovers `s`.
#[simp]
pub law str_from_utf8_roundtrip(s: &str)
    ensures match from_utf8(s.as_bytes()) {
        Result::Ok(t) => t == s,
        Result::Err(_) => false,
    }
    by crush([from_utf8::ensures(s.as_bytes()), str_view_valid_utf8]);
