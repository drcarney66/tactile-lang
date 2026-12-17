//! Unicode scalar value `char` helpers, ASCII classification, and UTF-8/UTF-16 encoding (`std/char.tl`).
//!
//! Builds on `lang::char::char`. Provides pure ghost
//! specification helpers (`utf8_bytes_spec`, `is_valid_scalar`) with complete constructive
//! definitions, ASCII classification and case conversion, radix digit helpers, stack/slice UTF-8
//! and UTF-16 encoders, and scalar/UTF-8 laws.

use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u8, u16, u32, usize};
use lang::option::Option;
use lang::seq::Seq;
use tactics_api::attrs::simp;

pub use lang::char::char;

/// Maximum number of bytes in the UTF-8 encoding of any Unicode scalar value (`4`).
pub const MAX_UTF8_LEN: usize = 4usize;

/// First UTF-16 surrogate code point (`U+D800`), excluded from `char`.
pub const SURROGATE_START: u32 = 0xd800u32;

/// Last UTF-16 surrogate code point (`U+DFFF`), excluded from `char`.
pub const SURROGATE_END: u32 = 0xdfffu32;

/// Highest Unicode scalar value (`U+10FFFF`) as a `u32`.
pub const MAX_SCALAR: u32 = 0x10ffffu32;

// ---- Ghost specification helpers --------------------------------------------------------------------

/// Whether `x` is a valid Unicode scalar value (`0..=0xd7ff` or `0xe000..=0x10ffff`).
pub open(pub) ghost fn is_valid_scalar(x: u32) -> bool {
    char::is_valid_u32(x)
}

/// Exact canonical RFC 3629 UTF-8 byte encoding of Unicode scalar `c` (1 to 4 bytes).
pub open(pub) ghost fn utf8_bytes_spec(c: char) -> Seq<u8> {
    let code: u32 = c as u32;
    if code < 0x80u32 {
        Seq::from([u8::truncate(code)])
    } else if code < 0x800u32 {
        let b0: u8 = 0xc0u8 | u8::truncate(code >> 6u32);
        let b1: u8 = 0x80u8 | (u8::truncate(code) & 0x3fu8);
        Seq::from([b0, b1])
    } else if code < 0x10000u32 {
        let b0: u8 = 0xe0u8 | u8::truncate(code >> 12u32);
        let b1: u8 = 0x80u8 | (u8::truncate(code >> 6u32) & 0x3fu8);
        let b2: u8 = 0x80u8 | (u8::truncate(code) & 0x3fu8);
        Seq::from([b0, b1, b2])
    } else {
        let b0: u8 = 0xf0u8 | u8::truncate(code >> 18u32);
        let b1: u8 = 0x80u8 | (u8::truncate(code >> 12u32) & 0x3fu8);
        let b2: u8 = 0x80u8 | (u8::truncate(code >> 6u32) & 0x3fu8);
        let b3: u8 = 0x80u8 | (u8::truncate(code) & 0x3fu8);
        Seq::from([b0, b1, b2, b3])
    }
}

// ---- Free constructors ------------------------------------------------------------------------------

/// Converts `i` to `Option::Some(c)` when `i` is a valid Unicode scalar value, or `Option::None`.
pub open(pub) fn from_u32(i: u32) -> (r: Option<char>)
    ensures match r {
        Option::Some(c) => char::is_valid_u32(i) && (c as u32) == i,
        Option::None => !char::is_valid_u32(i),
    }
{
    char::from_u32(i)
}

/// Converts `i` to a `char`, substituting `char::REPLACEMENT_CHARACTER` (`U+FFFD`) when invalid.
pub open(pub) fn from_u32_or_replacement(i: u32) -> (c: char)
    ensures (char::is_valid_u32(i) ==> ((c as u32) == i))
        && (!char::is_valid_u32(i) ==> (c == char::REPLACEMENT_CHARACTER))
{
    match char::from_u32(i) {
        Option::Some(c) => c,
        Option::None => char::REPLACEMENT_CHARACTER,
    }
}

/// Converts a numeric digit `num` in base `radix` (`2 <= radix <= 36`) into its lowercase ASCII
/// character (`'0'..='9'`, `'a'..='z'`), returning `Option::None` if `num >= radix`.
pub open(pub) fn from_digit(num: u32, radix: u32) -> (r: Option<char>)
    requires 2u32 <= radix && radix <= 36u32
    ensures match r {
        Option::Some(c) => num < radix && c.is_ascii_alphanumeric(),
        Option::None => num >= radix,
    }
{
    if num >= radix {
        Option::None
    } else if num < 10u32 {
        Option::Some(char::narrow(0x30u32 + num))
    } else {
        Option::Some(char::narrow(0x61u32 + (num - 10u32)))
    }
}

// ---- Inherent methods on `char` ---------------------------------------------------------------------

impl char {
    /// Returns the Unicode scalar code point of `self` as a `u32`.
    pub open(pub) fn as_u32(self) -> (code: u32)
        ensures code == (self as u32) && char::is_valid_u32(code)
    {
        self as u32
    }

    /// Whether `self` is an ASCII uppercase letter `'A'..='Z'`.
    pub open(pub) fn is_ascii_uppercase(self) -> (ok: bool)
        ensures ok <==> ('A' <= self && self <= 'Z')
    {
        'A' <= self && self <= 'Z'
    }

    /// Whether `self` is an ASCII lowercase letter `'a'..='z'`.
    pub open(pub) fn is_ascii_lowercase(self) -> (ok: bool)
        ensures ok <==> ('a' <= self && self <= 'z')
    {
        'a' <= self && self <= 'z'
    }

    /// Whether `self` is an ASCII letter (`'A'..='Z'` or `'a'..='z'`).
    pub open(pub) fn is_ascii_alphabetic(self) -> (ok: bool)
        ensures ok <==> (self.is_ascii_uppercase() || self.is_ascii_lowercase())
    {
        self.is_ascii_uppercase() || self.is_ascii_lowercase()
    }

    /// Whether `self` is an ASCII decimal digit `'0'..='9'`.
    pub open(pub) fn is_ascii_digit(self) -> (ok: bool)
        ensures ok <==> ('0' <= self && self <= '9')
    {
        '0' <= self && self <= '9'
    }

    /// Whether `self` is an ASCII hexadecimal digit (`'0'..='9'`, `'a'..='f'`, or `'A'..='F'`).
    pub open(pub) fn is_ascii_hexdigit(self) -> (ok: bool)
        ensures ok <==> (self.is_ascii_digit() || ('a' <= self && self <= 'f') || ('A' <= self && self <= 'F'))
    {
        self.is_ascii_digit() || ('a' <= self && self <= 'f') || ('A' <= self && self <= 'F')
    }

    /// Whether `self` is an ASCII letter or decimal digit.
    pub open(pub) fn is_ascii_alphanumeric(self) -> (ok: bool)
        ensures ok <==> (self.is_ascii_alphabetic() || self.is_ascii_digit())
    {
        self.is_ascii_alphabetic() || self.is_ascii_digit()
    }

    /// Whether `self` is ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\x0c'`, `'\r'`).
    pub open(pub) fn is_ascii_whitespace(self) -> (ok: bool)
        ensures ok <==> (self == ' ' || self == '\t' || self == '\n' || self == '\x0c' || self == '\r')
    {
        self == ' ' || self == '\t' || self == '\n' || self == '\x0c' || self == '\r'
    }

    /// Whether `self` is an ASCII control character (`0x00..=0x1f` or `0x7f`).
    pub open(pub) fn is_ascii_control(self) -> (ok: bool)
        ensures ok <==> ((self as u32) <= 0x1fu32 || (self as u32) == 0x7fu32)
    {
        let c = self as u32;
        c <= 0x1fu32 || c == 0x7fu32
    }

    /// Whether `self` is a visible ASCII graphic character (`0x21..=0x7e`).
    pub open(pub) fn is_ascii_graphic(self) -> (ok: bool)
        ensures ok <==> (0x21u32 <= (self as u32) && (self as u32) <= 0x7eu32)
    {
        let c = self as u32;
        0x21u32 <= c && c <= 0x7eu32
    }

    /// Whether `self` is an ASCII graphic punctuation character.
    pub open(pub) fn is_ascii_punctuation(self) -> (ok: bool)
        ensures ok <==> (self.is_ascii_graphic() && !self.is_ascii_alphanumeric())
    {
        self.is_ascii_graphic() && !self.is_ascii_alphanumeric()
    }

    /// Maps ASCII `'a'..='z'` to `'A'..='Z'`, leaving all other scalars unchanged.
    pub open(pub) fn to_ascii_uppercase(self) -> (c: char)
        ensures (self.is_ascii_lowercase() ==> ((c as u32) == (self as u32) - 32u32))
            && (!self.is_ascii_lowercase() ==> (c == self))
    {
        if self.is_ascii_lowercase() {
            char::narrow((self as u32) - 32u32)
        } else {
            self
        }
    }

    /// Maps ASCII `'A'..='Z'` to `'a'..='z'`, leaving all other scalars unchanged.
    pub open(pub) fn to_ascii_lowercase(self) -> (c: char)
        ensures (self.is_ascii_uppercase() ==> ((c as u32) == (self as u32) + 32u32))
            && (!self.is_ascii_uppercase() ==> (c == self))
    {
        if self.is_ascii_uppercase() {
            char::narrow((self as u32) + 32u32)
        } else {
            self
        }
    }

    /// Compares two characters ignoring ASCII letter case.
    pub open(pub) fn eq_ignore_ascii_case(self, other: char) -> (eq: bool)
        ensures eq <==> (self.to_ascii_lowercase() == other.to_ascii_lowercase())
    {
        self.to_ascii_lowercase() == other.to_ascii_lowercase()
    }

    /// Whether `self` has the Unicode `White_Space` property.
    pub fn is_whitespace(self) -> (ok: bool)
        ensures self.is_ascii_whitespace() ==> ok
    {
        let c: u32 = self as u32;
        if c == 0x20u32 || (0x09u32 <= c && c <= 0x0du32) {
            true
        } else if c < 0x85u32 {
            false
        } else {
            c == 0x85u32
                || c == 0xa0u32
                || c == 0x1680u32
                || (0x2000u32 <= c && c <= 0x200au32)
                || c == 0x2028u32
                || c == 0x2029u32
                || c == 0x202fu32
                || c == 0x205fu32
                || c == 0x3000u32
        }
    }

    /// Parses `self` as a digit in base `radix` (`2 <= radix <= 36`), returning `Option::None` otherwise.
    pub open(pub) fn to_digit(self, radix: u32) -> (r: Option<u32>)
        requires 2u32 <= radix && radix <= 36u32
        ensures match r {
            Option::Some(d) => d < radix,
            Option::None => true,
        }
    {
        let code = self as u32;
        let val: Option<u32> = if '0' <= self && self <= '9' {
            Option::Some(code - 0x30u32)
        } else if 'a' <= self && self <= 'z' {
            Option::Some(code - 0x61u32 + 10u32)
        } else if 'A' <= self && self <= 'Z' {
            Option::Some(code - 0x41u32 + 10u32)
        } else {
            Option::None
        };
        match val {
            Option::Some(d) => if d < radix { Option::Some(d) } else { Option::None },
            Option::None => Option::None,
        }
    }

    /// Whether `self` is a valid digit in base `radix` (`2 <= radix <= 36`).
    pub open(pub) fn is_digit(self, radix: u32) -> (ok: bool)
        requires 2u32 <= radix && radix <= 36u32
        ensures ok <==> self.to_digit(radix).is_some()
    {
        self.to_digit(radix).is_some()
    }

    /// Number of 16-bit code units required to encode `self` in UTF-16 (`1` or `2`).
    pub open(pub) fn len_utf16(self) -> (n: usize)
        ensures (n == 1usize && (self as u32) < 0x10000u32)
            || (n == 2usize && (self as u32) >= 0x10000u32)
    {
        if (self as u32) < 0x10000u32 { 1usize } else { 2usize }
    }

    /// Encodes `self` into the leading bytes of `dst`, returning the encoded byte length `1..=4`.
    pub fn encode_utf8(self, dst: &mut [u8]) -> (n: usize)
        requires dst.len() >= self.len_utf8()
        ensures dst.len() == old(dst).len() && n == self.len_utf8()
        ensures forall i in 0usize..n { dst[i] == utf8_bytes_spec(self)[i] }
        ensures forall j in n..dst.len() { dst[j] == old(dst)[j] }
    {
        let code = self as u32;
        if code < 0x80u32 {
            dst[0usize] = u8::truncate(code);
            1usize
        } else if code < 0x800u32 {
            dst[0usize] = 0xc0u8 | u8::truncate(code >> 6u32);
            dst[1usize] = 0x80u8 | (u8::truncate(code) & 0x3fu8);
            2usize
        } else if code < 0x10000u32 {
            dst[0usize] = 0xe0u8 | u8::truncate(code >> 12u32);
            dst[1usize] = 0x80u8 | (u8::truncate(code >> 6u32) & 0x3fu8);
            dst[2usize] = 0x80u8 | (u8::truncate(code) & 0x3fu8);
            3usize
        } else {
            dst[0usize] = 0xf0u8 | u8::truncate(code >> 18u32);
            dst[1usize] = 0x80u8 | (u8::truncate(code >> 12u32) & 0x3fu8);
            dst[2usize] = 0x80u8 | (u8::truncate(code >> 6u32) & 0x3fu8);
            dst[3usize] = 0x80u8 | (u8::truncate(code) & 0x3fu8);
            4usize
        }
    }

    /// Encodes `self` into a stack `[u8; 4]` buffer alongside its valid prefix length `1..=4`.
    pub fn encode_utf8_array(self) -> (buf: [u8; 4], len: usize)
        ensures len == self.len_utf8() && 1usize <= len && len <= 4usize
        ensures forall i in 0usize..len { buf[i] == utf8_bytes_spec(self)[i] }
    {
        let mut buf: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
        let code = self as u32;
        let len = if code < 0x80u32 {
            buf[0usize] = u8::truncate(code);
            1usize
        } else if code < 0x800u32 {
            buf[0usize] = 0xc0u8 | u8::truncate(code >> 6u32);
            buf[1usize] = 0x80u8 | (u8::truncate(code) & 0x3fu8);
            2usize
        } else if code < 0x10000u32 {
            buf[0usize] = 0xe0u8 | u8::truncate(code >> 12u32);
            buf[1usize] = 0x80u8 | (u8::truncate(code >> 6u32) & 0x3fu8);
            buf[2usize] = 0x80u8 | (u8::truncate(code) & 0x3fu8);
            3usize
        } else {
            buf[0usize] = 0xf0u8 | u8::truncate(code >> 18u32);
            buf[1usize] = 0x80u8 | (u8::truncate(code >> 12u32) & 0x3fu8);
            buf[2usize] = 0x80u8 | (u8::truncate(code >> 6u32) & 0x3fu8);
            buf[3usize] = 0x80u8 | (u8::truncate(code) & 0x3fu8);
            4usize
        };
        (buf, len)
    }

    /// Encodes `self` into the leading code units of `dst`, returning `1` or `2`.
    pub fn encode_utf16(self, dst: &mut [u16]) -> (n: usize)
        requires dst.len() >= self.len_utf16()
        ensures dst.len() == old(dst).len() && n == self.len_utf16()
        ensures forall j in n..dst.len() { dst[j] == old(dst)[j] }
    {
        let code = self as u32;
        if code < 0x10000u32 {
            dst[0usize] = u16::truncate(code);
            1usize
        } else {
            let adj = code - 0x10000u32;
            dst[0usize] = 0xd800u16 | u16::truncate(adj >> 10u32);
            dst[1usize] = 0xdc00u16 | (u16::truncate(adj) & 0x3ffu16);
            2usize
        }
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every `char` has a valid Unicode scalar code point.
#[simp]
pub law char_scalar_valid(c: char)
    ensures char::is_valid_u32(c as u32)
    by crush([char::is_valid_u32]);

/// `utf8_bytes_spec(c)` has length equal to `c.len_utf8()`.
#[simp]
pub law utf8_bytes_len(c: char)
    ensures utf8_bytes_spec(c).len() == (c.len_utf8() as Nat)
    by crush([utf8_bytes_spec, char::len_utf8]);

/// Every `char` encodes into `1..=4` UTF-8 bytes.
pub law len_utf8_bounds(c: char)
    ensures 1usize <= c.len_utf8() && c.len_utf8() <= MAX_UTF8_LEN
    by crush([char::len_utf8]);

/// Every ASCII `char` encodes into exactly `1` UTF-8 byte equal to `u8::truncate(c as u32)`.
pub law ascii_utf8_single_byte(c: char)
    requires c.is_ascii()
    ensures c.len_utf8() == 1usize
    ensures utf8_bytes_spec(c) == Seq::singleton(u8::truncate(c as u32))
{
    by crush([char::is_ascii, char::len_utf8, utf8_bytes_spec])
}

/// The leading byte of any UTF-8 encoding is never a continuation byte (`0b10xxxxxx`).
pub law utf8_lead_not_cont(c: char)
    ensures (utf8_bytes_spec(c)[0] & 0xc0u8) != 0x80u8
    by bv([utf8_bytes_spec]);

/// Every trailing byte of a multi-byte UTF-8 encoding is a continuation byte (`0b10xxxxxx`).
pub law utf8_tail_is_cont(c: char, i: Nat)
    requires 1 <= i && i < utf8_bytes_spec(c).len()
    ensures (utf8_bytes_spec(c)[i] & 0xc0u8) == 0x80u8
    by bv([utf8_bytes_spec]);

/// `from_u32(c as u32)` always recovers `Option::Some(c)`.
#[simp]
pub law from_u32_roundtrip(c: char)
    ensures from_u32(c as u32) == Option::Some(c)
    by crush([from_u32, char::from_u32::ensures(c as u32), char_scalar_valid]);

/// `to_ascii_uppercase` is idempotent.
#[simp]
pub law ascii_upper_idempotent(c: char)
    ensures c.to_ascii_uppercase().to_ascii_uppercase() == c.to_ascii_uppercase()
    by bv([char::to_ascii_uppercase]);

/// `to_ascii_lowercase` is idempotent.
#[simp]
pub law ascii_lower_idempotent(c: char)
    ensures c.to_ascii_lowercase().to_ascii_lowercase() == c.to_ascii_lowercase()
    by bv([char::to_ascii_lowercase]);

/// `from_digit` followed by `to_digit` recovers the original digit `d < radix`.
pub law to_digit_from_digit(d: u32, radix: u32)
    requires 2u32 <= radix && radix <= 36u32 && d < radix
    ensures match from_digit(d, radix) {
        Option::Some(c) => c.to_digit(radix) == Option::Some(d),
        Option::None => false,
    }
    by bv([from_digit, char::to_digit]);
