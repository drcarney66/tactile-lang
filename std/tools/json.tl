//! Zero-extern userland JSON and NDJSON parser/writer (`std/tools/json.tl`).
//!
//! Provides RFC 8259 JSON parsing and formatting plus line-delimited NDJSON streaming
//! in pure Tactile over `std::alloc` and `std::str` with zero `#[ffi]` or `#[syscall]`
//! bindings. All trait impls inside `std` are written by hand without `#[derive]`.

use crate::alloc::alloc::Alloc;
use crate::alloc::string::String;
use crate::alloc::vec::Vec;
use crate::clone::Clone;
use crate::cmp::View;
use crate::fmt::{Debug, Display, FmtError, Write};
use crate::mem::Drop;
use lang::array::splat;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat};
use lang::int::{i64, isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use tactics_api::attrs::simp;

// ---- Parser limits & error types --------------------------------------------------------------------

/// Default maximum container nesting limit enforced by `JsonParser` (`128` levels).
pub const MAX_JSON_NESTING: usize = 128usize;

/// Classification of a JSON or NDJSON parse error.
pub enum JsonErrorKind {
    /// Input ended before the current token or container closed.
    UnexpectedEof,
    /// Encountered a byte invalid in the current grammatical position.
    UnexpectedByte,
    /// Malformed string escape sequence (invalid `\uXXXX`, surrogate pair, or escape code).
    InvalidEscape,
    /// Input contained invalid UTF-8 bytes inside a string or document.
    InvalidUtf8,
    /// Integer literal overflowed 64-bit signed/unsigned range or had malformed syntax.
    InvalidNumber,
    /// Non-whitespace bytes remained after a complete top-level JSON value.
    TrailingBytes,
    /// Container nesting exceeded `max_nesting`.
    NestingExceeded,
}

impl Copy for JsonErrorKind {
    open(pub) fn copy(&self) -> (r: JsonErrorKind)
        ensures r == *self
    {
        match self {
            JsonErrorKind::UnexpectedEof => JsonErrorKind::UnexpectedEof,
            JsonErrorKind::UnexpectedByte => JsonErrorKind::UnexpectedByte,
            JsonErrorKind::InvalidEscape => JsonErrorKind::InvalidEscape,
            JsonErrorKind::InvalidUtf8 => JsonErrorKind::InvalidUtf8,
            JsonErrorKind::InvalidNumber => JsonErrorKind::InvalidNumber,
            JsonErrorKind::TrailingBytes => JsonErrorKind::TrailingBytes,
            JsonErrorKind::NestingExceeded => JsonErrorKind::NestingExceeded,
        }
    }
}

impl Clone for JsonErrorKind {
    open(pub) fn clone(&self) -> (c: JsonErrorKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for JsonErrorKind {
    open(pub) fn eq(&self, other: &JsonErrorKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (JsonErrorKind::UnexpectedEof, JsonErrorKind::UnexpectedEof)
            | (JsonErrorKind::UnexpectedByte, JsonErrorKind::UnexpectedByte)
            | (JsonErrorKind::InvalidEscape, JsonErrorKind::InvalidEscape)
            | (JsonErrorKind::InvalidUtf8, JsonErrorKind::InvalidUtf8)
            | (JsonErrorKind::InvalidNumber, JsonErrorKind::InvalidNumber)
            | (JsonErrorKind::TrailingBytes, JsonErrorKind::TrailingBytes)
            | (JsonErrorKind::NestingExceeded, JsonErrorKind::NestingExceeded) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([JsonErrorKind::eq]);
}

/// Structured JSON parse diagnostic with byte offset and 1-based line/column coordinates.
pub struct JsonError {
    /// Classification of the parse failure.
    pub kind: JsonErrorKind,
    /// Zero-based byte offset into the input slice.
    pub offset: usize,
    /// One-based line number where parsing stopped.
    pub line: usize,
    /// One-based column byte offset on `line`.
    pub col: usize,
}

impl Copy for JsonError {
    open(pub) fn copy(&self) -> (r: JsonError)
        ensures r == *self
    {
        JsonError {
            kind: self.kind.copy(),
            offset: self.offset,
            line: self.line,
            col: self.col,
        }
    }
}

impl Clone for JsonError {
    open(pub) fn clone(&self) -> (c: JsonError)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for JsonError {
    open(pub) fn eq(&self, other: &JsonError) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.kind == other.kind
            && self.offset == other.offset
            && self.line == other.line
            && self.col == other.col
    }
    law eq_spec(a, b) by crush([JsonError::eq]);
}

impl Display for JsonError {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        "json error at ".view()
            ++ self.line.display_text()
            ++ ":".view()
            ++ self.col.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("json error at ")?;
        Display::fmt(&self.line, f)?;
        f.write_char(':')?;
        Display::fmt(&self.col, f)
    }
}

impl Debug for JsonError {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "JsonError(".view() ++ self.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("JsonError(")?;
        Display::fmt(self, f)?;
        f.write_char(')')
    }
}

// ---- `JsonValue` AST (integer-only JSON; no floats) --------------------------------------------

/// Owned dynamically typed JSON value tree (no floating-point numbers today).
pub enum JsonValue {
    /// JSON `null`.
    Null,
    /// JSON `true` or `false`.
    Bool(bool),
    /// Signed 64-bit integer number.
    Int(i64),
    /// Unsigned 64-bit integer number (for values above `i64::MAX` or explicit `u64` fields).
    Uint(u64),
    /// Owned UTF-8 string value.
    Str(String),
    /// Ordered JSON array.
    Array(Vec<JsonValue>),
    /// Ordered JSON object entries preserving field insertion order.
    Object(Vec<(String, JsonValue)>),
}

impl Drop for JsonValue {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            JsonValue::Null | JsonValue::Bool(_) | JsonValue::Int(_) | JsonValue::Uint(_) => {}
            JsonValue::Str(s) => {
                let _ = s;
            }
            JsonValue::Array(xs) => {
                let _ = xs;
            }
            JsonValue::Object(kvs) => {
                let _ = kvs;
            }
        }
    }
}

/// Structural node count of a `JsonValue` tree (used as a well-founded `decreases` measure for
/// recursive `Eq::eq` and `Clone::clone`).
pub open(pub) ghost fn json_value_size(v: &JsonValue) -> Nat
    decreases v
{
    match v {
        JsonValue::Null | JsonValue::Bool(_) | JsonValue::Int(_) | JsonValue::Uint(_) | JsonValue::Str(_) => 1,
        JsonValue::Array(xs) => 1 + json_array_size(xs.view()),
        JsonValue::Object(kvs) => 1 + json_object_size(kvs.view()),
    }
}

/// Structural node count over a sequence of array element values.
pub open(pub) ghost fn json_array_size(xs: Seq<JsonValue>) -> Nat
    decreases xs.len()
{
    if xs.len() == 0 {
        0
    } else {
        json_value_size(&xs.index_at(0)) + json_array_size(xs.subrange(1, xs.len()))
    }
}

/// Structural node count over a sequence of object `(key, value)` entries.
pub open(pub) ghost fn json_object_size(kvs: Seq<(String, JsonValue)>) -> Nat
    decreases kvs.len()
{
    if kvs.len() == 0 {
        0
    } else {
        json_value_size(&kvs.index_at(0).1) + json_object_size(kvs.subrange(1, kvs.len()))
    }
}

impl Eq for JsonValue {
    fn eq(&self, other: &JsonValue) -> (b: bool)
        ensures b <==> (*self == *other)
        decreases json_value_size(self)
    {
        match (self, other) {
            (JsonValue::Null, JsonValue::Null) => true,
            (JsonValue::Bool(a), JsonValue::Bool(b)) => *a == *b,
            (JsonValue::Int(a), JsonValue::Int(b)) => *a == *b,
            (JsonValue::Uint(a), JsonValue::Uint(b)) => *a == *b,
            (JsonValue::Str(a), JsonValue::Str(b)) => a.eq(b),
            (JsonValue::Array(a), JsonValue::Array(b)) => {
                if a.len() != b.len() {
                    return false;
                }
                for i in 0usize..a.len()
                    invariant a.len() == b.len()
                    invariant forall j in 0usize..i { a[j] == b[j] }
                {
                    if !a[i].eq(&b[i]) {
                        return false;
                    }
                }
                true
            }
            (JsonValue::Object(a), JsonValue::Object(b)) => {
                if a.len() != b.len() {
                    return false;
                }
                for i in 0usize..a.len()
                    invariant a.len() == b.len()
                    invariant forall j in 0usize..i { a[j].0 == b[j].0 && a[j].1 == b[j].1 }
                {
                    if !a[i].0.eq(&b[i].0) || !a[i].1.eq(&b[i].1) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([JsonValue::eq::ensures(&a, &b)]);
}

impl Clone for JsonValue {
    effect E = Alloc;

    fn clone(&self) -> (c: JsonValue) with Alloc
        ensures c == *self
        decreases json_value_size(self)
    {
        match self {
            JsonValue::Null => JsonValue::Null,
            JsonValue::Bool(b) => JsonValue::Bool(*b),
            JsonValue::Int(n) => JsonValue::Int(*n),
            JsonValue::Uint(n) => JsonValue::Uint(*n),
            JsonValue::Str(s) => JsonValue::Str(s.clone()),
            JsonValue::Array(xs) => {
                let mut out = Vec::<JsonValue>::with_capacity(xs.len());
                for i in 0usize..xs.len()
                    invariant out.len() == i
                    invariant forall j in 0usize..i { out[j] == xs[j] }
                {
                    out.push(xs[i].clone());
                }
                JsonValue::Array(out)
            }
            JsonValue::Object(kvs) => {
                let mut out = Vec::<(String, JsonValue)>::with_capacity(kvs.len());
                for i in 0usize..kvs.len()
                    invariant out.len() == i
                    invariant forall j in 0usize..i { out[j].0 == kvs[j].0 && out[j].1 == kvs[j].1 }
                {
                    out.push((kvs[i].0.clone(), kvs[i].1.clone()));
                }
                JsonValue::Object(out)
            }
        }
    }
}

impl JsonValue {
    /// Whether `self` is `JsonValue::Null`.
    pub open(pub) fn is_null(&self) -> (ok: bool)
        ensures ok <==> (*self == JsonValue::Null)
    {
        match self {
            JsonValue::Null => true,
            _ => false,
        }
    }

    /// Extracts a `bool` when `self` is `JsonValue::Bool(b)`.
    pub open(pub) fn as_bool(&self) -> (r: Option<bool>)
        ensures match self {
            JsonValue::Bool(b) => r == Option::Some(*b),
            _ => r == Option::None,
        }
    {
        match self {
            JsonValue::Bool(b) => Option::Some(*b),
            _ => Option::None,
        }
    }

    /// Extracts a signed `i64` when `self` is `JsonValue::Int(n)`.
    pub open(pub) fn as_i64(&self) -> (r: Option<i64>)
        ensures match self {
            JsonValue::Int(n) => r == Option::Some(*n),
            _ => r == Option::None,
        }
    {
        match self {
            JsonValue::Int(n) => Option::Some(*n),
            _ => Option::None,
        }
    }

    /// Extracts an unsigned `u64` when `self` is `JsonValue::Uint(n)`.
    pub open(pub) fn as_u64(&self) -> (r: Option<u64>)
        ensures match self {
            JsonValue::Uint(n) => r == Option::Some(*n),
            _ => r == Option::None,
        }
    {
        match self {
            JsonValue::Uint(n) => Option::Some(*n),
            _ => Option::None,
        }
    }

    /// Borrows the underlying `&str` when `self` is `JsonValue::Str`.
    pub fn as_str(&self) -> (r: Option<&str>)
        ensures match self {
            JsonValue::Str(s) => match r {
                Option::Some(t) => t.view() == s.view(),
                Option::None => false,
            },
            _ => r == Option::None,
        }
    {
        match self {
            JsonValue::Str(s) => Option::Some(s.as_str()),
            _ => Option::None,
        }
    }

    /// Looks up object field `key` when `self` is `JsonValue::Object`, returning the first match.
    pub fn get_field(&self, key: &str) -> (r: Option<&JsonValue>)
        ensures match self {
            JsonValue::Object(_) => true,
            _ => r == Option::None,
        }
    {
        match self {
            JsonValue::Object(kvs) => {
                for i in 0usize..kvs.len() {
                    if kvs[i].0.as_str() == key {
                        return Option::Some(&kvs[i].1);
                    }
                }
                Option::None
            }
            _ => Option::None,
        }
    }
}

// ---- Pure RFC 8259 whitespace helper ----------------------------------------------------------------

/// Whether byte `b` is RFC 8259 JSON whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`).
pub open(pub) fn is_json_ws(b: u8) -> (ws: bool)
    ensures ws <==> (b == b' ' || b == b'\t' || b == b'\n' || b == b'\r')
{
    b == b' ' || b == b'\t' || b == b'\n' || b == b'\r'
}

/// Parses one ASCII hex digit byte into `0..16`.
fn hex_nibble_val(b: u8) -> (r: Option<u32>)
    ensures match r {
        Option::Some(v) => v < 16u32,
        Option::None => true,
    }
{
    if b'0' <= b && b <= b'9' {
        Option::Some((b - b'0') as u32)
    } else if b'a' <= b && b <= b'f' {
        Option::Some(((b - b'a') as u32) + 10u32)
    } else if b'A' <= b && b <= b'F' {
        Option::Some(((b - b'A') as u32) + 10u32)
    } else {
        Option::None
    }
}

/// Converts a 4-bit nibble (`0..16`) into its lowercase ASCII hex byte.
fn hex_nibble_byte(n: u8) -> (b: u8)
    requires n < 16u8
    ensures b <= 0x7fu8
{
    if n < 10u8 { b'0' + n } else { b'a' + (n - 10u8) }
}

// ---- Streaming JSON parser (`JsonParser`) -----------------------------------------------------------

/// Cursor-based RFC 8259 JSON parser over a borrowed byte slice `&[u8]`.
pub struct JsonParser {
    src: &[u8],
    pos: usize,
    line: usize,
    col: usize,
    max_nesting: usize,
} invariant {
    self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
}

impl JsonParser {
    /// Creates a `JsonParser` positioned at byte `0` with default nesting cap `MAX_JSON_NESTING`.
    pub fn new(src: &[u8]) -> (p: JsonParser)
        ensures p.pos() == 0usize && p.src_len() == src.len() && p.remaining().len() == src.len()
    {
        JsonParser {
            src,
            pos: 0usize,
            line: 1usize,
            col: 1usize,
            max_nesting: MAX_JSON_NESTING,
        }
    }

    /// Creates a `JsonParser` with an explicit container nesting limit `max_nesting`.
    pub fn with_max_nesting(src: &[u8], max_nesting: usize) -> (p: JsonParser)
        ensures p.pos() == 0usize && p.src_len() == src.len() && p.remaining().len() == src.len()
    {
        JsonParser { src, pos: 0usize, line: 1usize, col: 1usize, max_nesting }
    }

    /// Total byte length of the underlying input slice.
    pub open fn src_len(&self) -> (n: usize) {
        self.src.len()
    }

    /// Current zero-based byte cursor position inside the input slice.
    pub open fn pos(&self) -> (off: usize)
        ensures off <= self.src_len()
    {
        self.pos
    }

    /// Unparsed suffix of the input slice starting at `self.pos()`.
    pub fn remaining(&self) -> (rem: &[u8]) from *self
        ensures rem.len() == (self.src_len() - self.pos())
    {
        self.src.sub_slice(self.pos, self.src.len())
    }

    /// Advances `self.pos` past any RFC 8259 whitespace bytes, updating `line` and `col`.
    pub fn skip_ws(&mut self)
        ensures self.src_len() == old(self).src_len()
        ensures old(self).pos() <= self.pos() && self.pos() <= self.src_len()
    {
        while self.pos < self.src.len() && is_json_ws(self.src[self.pos])
            invariant old(self).pos <= self.pos && self.pos <= self.src.len()
            invariant self.line >= 1usize && self.col >= 1usize
            decreases self.src.len() - self.pos
        {
            if self.src[self.pos] == b'\n' {
                self.line = self.line.saturating_add(1usize);
                self.col = 1usize;
            } else {
                self.col = self.col.saturating_add(1usize);
            }
            self.pos += 1usize;
        }
    }

    /// Builds a `JsonError` at the parser's current `(pos, line, col)` location.
    fn make_err(&self, kind: JsonErrorKind) -> JsonError
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
    {
        JsonError {
            kind,
            offset: self.pos,
            line: self.line,
            col: self.col,
        }
    }

    /// Peeks the byte at `self.pos`, or `Option::None` at EOF.
    fn peek_byte(&self) -> Option<u8>
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
    {
        if self.pos < self.src.len() {
            Option::Some(self.src[self.pos])
        } else {
            Option::None
        }
    }

    /// Consumes and returns one byte, advancing `(pos, line, col)` monotonically.
    fn bump_byte(&mut self) -> (r: Option<u8>)
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
        ensures self.src.len() == old(self).src.len()
        ensures old(self).pos <= self.pos && self.pos <= self.src.len()
        ensures self.line >= 1usize && self.col >= 1usize
    {
        if self.pos >= self.src.len() {
            return Option::None;
        }
        let b = self.src[self.pos];
        if b == b'\n' {
            self.line = self.line.saturating_add(1usize);
            self.col = 1usize;
        } else {
            self.col = self.col.saturating_add(1usize);
        }
        self.pos += 1usize;
        Option::Some(b)
    }

    /// Matches an exact ASCII keyword literal (`null`, `true`, `false`).
    fn expect_literal(&mut self, lit: &[u8]) -> (r: Result<(), JsonError>)
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
        ensures self.src.len() == old(self).src.len()
        ensures old(self).pos <= self.pos && self.pos <= self.src.len()
        ensures self.line >= 1usize && self.col >= 1usize
    {
        for i in 0usize..lit.len()
            invariant self.src.len() == old(self).src.len()
            invariant old(self).pos <= self.pos && self.pos <= self.src.len()
            invariant self.line >= 1usize && self.col >= 1usize
        {
            let Option::Some(b) = self.peek_byte() else {
                return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
            };
            if b != lit[i] {
                return Result::Err(self.make_err(JsonErrorKind::UnexpectedByte));
            }
            let _ = self.bump_byte();
        }
        Result::Ok(())
    }

    /// Parses four hexadecimal digits after `\u`.
    fn parse_hex4(&mut self) -> (r: Result<u32, JsonError>)
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
        ensures self.src.len() == old(self).src.len()
        ensures old(self).pos <= self.pos && self.pos <= self.src.len()
        ensures self.line >= 1usize && self.col >= 1usize
        ensures match r {
            Result::Ok(v) => v <= 0xffffu32,
            Result::Err(_) => true,
        }
    {
        let mut acc: u32 = 0u32;
        for i in 0usize..4usize
            invariant self.src.len() == old(self).src.len()
            invariant old(self).pos <= self.pos && self.pos <= self.src.len()
            invariant self.line >= 1usize && self.col >= 1usize
            invariant (i == 0usize ==> acc == 0u32)
                && (i == 1usize ==> acc <= 0x0fu32)
                && (i == 2usize ==> acc <= 0xffu32)
                && (i == 3usize ==> acc <= 0x0fffu32)
                && acc <= 0xffffu32
        {
            let Option::Some(b) = self.peek_byte() else {
                return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
            };
            let Option::Some(d) = hex_nibble_val(b) else {
                return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
            };
            let _ = self.bump_byte();
            acc = (acc << 4u32) | d;
        }
        Result::Ok(acc)
    }

    /// Parses an RFC 8259 quoted JSON string (with full escape and surrogate-pair decoding).
    fn parse_string_raw(&mut self) -> (r: Result<String, JsonError>) with Alloc + div
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
        ensures self.src.len() == old(self).src.len()
        ensures old(self).pos <= self.pos && self.pos <= self.src.len()
        ensures self.line >= 1usize && self.col >= 1usize
    {
        let Option::Some(open_q) = self.peek_byte() else {
            return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
        };
        if open_q != b'"' {
            return Result::Err(self.make_err(JsonErrorKind::UnexpectedByte));
        }
        let _ = self.bump_byte();

        let mut out = Vec::<u8>::new();
        let max_len: usize = isize::MAX.cast_unsigned();
        loop
            invariant self.src.len() == old(self).src.len()
            invariant old(self).pos <= self.pos && self.pos <= self.src.len()
            invariant self.line >= 1usize && self.col >= 1usize
        {
            let Option::Some(b) = self.peek_byte() else {
                return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
            };
            if b == b'"' {
                let _ = self.bump_byte();
                return match String::from_utf8(out) {
                    Result::Ok(s) => Result::Ok(s),
                    Result::Err(_) => Result::Err(self.make_err(JsonErrorKind::InvalidUtf8)),
                };
            }
            if b < 0x20u8 {
                return Result::Err(self.make_err(JsonErrorKind::UnexpectedByte));
            }
            if b == b'\\' {
                let _ = self.bump_byte();
                let Option::Some(esc) = self.peek_byte() else {
                    return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
                };
                let _ = self.bump_byte();
                if esc == b'"' || esc == b'\\' || esc == b'/' {
                    if out.len() >= max_len {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    }
                    out.push(esc);
                } else if esc == b'b' {
                    if out.len() >= max_len {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    }
                    out.push(0x08u8);
                } else if esc == b'f' {
                    if out.len() >= max_len {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    }
                    out.push(0x0cu8);
                } else if esc == b'n' {
                    if out.len() >= max_len {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    }
                    out.push(b'\n');
                } else if esc == b'r' {
                    if out.len() >= max_len {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    }
                    out.push(b'\r');
                } else if esc == b't' {
                    if out.len() >= max_len {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    }
                    out.push(b'\t');
                } else if esc == b'u' {
                    let code1 = self.parse_hex4()?;
                    let scalar_u32: u32 = if 0xd800u32 <= code1 && code1 <= 0xdbffu32 {
                        let Option::Some(bs) = self.peek_byte() else {
                            return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                        };
                        if bs != b'\\' {
                            return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                        }
                        let _ = self.bump_byte();
                        let Option::Some(u_ch) = self.peek_byte() else {
                            return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                        };
                        if u_ch != b'u' {
                            return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                        }
                        let _ = self.bump_byte();
                        let code2 = self.parse_hex4()?;
                        if code2 < 0xdc00u32 || code2 > 0xdfffu32 {
                            return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                        }
                        let hi10: u32 = (code1 - 0xd800u32) << 10u32;
                        let lo10: u32 = code2 - 0xdc00u32;
                        0x10000u32 + (hi10 | lo10)
                    } else if 0xdc00u32 <= code1 && code1 <= 0xdfffu32 {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    } else {
                        code1
                    };
                    let Option::Some(ch) = char::from_u32(scalar_u32) else {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    };
                    let (encoded, elen) = ch.encode_utf8_array();
                    if elen > (max_len - out.len()) {
                        return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                    }
                    out.extend_from_slice(encoded.as_slice().sub_slice(0usize, elen));
                } else {
                    return Result::Err(self.make_err(JsonErrorKind::InvalidEscape));
                }
            } else {
                let _ = self.bump_byte();
                if out.len() >= max_len {
                    return Result::Err(self.make_err(JsonErrorKind::InvalidUtf8));
                }
                out.push(b);
            }
        }
    }

    /// Parses an RFC 8259 integer number into `JsonValue::Int` (`i64`) or `JsonValue::Uint` (`u64`).
    fn parse_number(&mut self) -> (r: Result<JsonValue, JsonError>) with div
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
        ensures self.src.len() == old(self).src.len()
        ensures old(self).pos <= self.pos && self.pos <= self.src.len()
        ensures self.line >= 1usize && self.col >= 1usize
    {
        let mut neg = false;
        if let Option::Some(b'-') = self.peek_byte() {
            neg = true;
            let _ = self.bump_byte();
        }
        let Option::Some(first) = self.peek_byte() else {
            return Result::Err(self.make_err(JsonErrorKind::InvalidNumber));
        };
        if first < b'0' || first > b'9' {
            return Result::Err(self.make_err(JsonErrorKind::InvalidNumber));
        }
        let mut acc: u64 = (first - b'0') as u64;
        let _ = self.bump_byte();

        if first == b'0' {
            if let Option::Some(next_b) = self.peek_byte() {
                if b'0' <= next_b && next_b <= b'9' {
                    return Result::Err(self.make_err(JsonErrorKind::InvalidNumber));
                }
            }
        } else {
            while let Option::Some(d_b) = self.peek_byte()
                invariant self.src.len() == old(self).src.len()
                invariant old(self).pos <= self.pos && self.pos <= self.src.len()
                invariant self.line >= 1usize && self.col >= 1usize
            {
                if d_b < b'0' || d_b > b'9' {
                    break;
                }
                let _ = self.bump_byte();
                let Option::Some(m) = acc.checked_mul(10u64) else {
                    return Result::Err(self.make_err(JsonErrorKind::InvalidNumber));
                };
                let Option::Some(s) = m.checked_add((d_b - b'0') as u64) else {
                    return Result::Err(self.make_err(JsonErrorKind::InvalidNumber));
                };
                acc = s;
            }
        }

        if let Option::Some(trail) = self.peek_byte() {
            if trail == b'.' || trail == b'e' || trail == b'E' {
                return Result::Err(self.make_err(JsonErrorKind::InvalidNumber));
            }
        }

        if neg {
            let min_mag: u64 = 0x8000_0000_0000_0000u64;
            if acc > min_mag {
                return Result::Err(self.make_err(JsonErrorKind::InvalidNumber));
            }
            if acc == min_mag {
                Result::Ok(JsonValue::Int(i64::MIN))
            } else {
                Result::Ok(JsonValue::Int(-i64::narrow(acc)))
            }
        } else if acc <= 0x7fff_ffff_ffff_ffffu64 {
            Result::Ok(JsonValue::Int(i64::narrow(acc)))
        } else {
            Result::Ok(JsonValue::Uint(acc))
        }
    }

    /// Recursive JSON value parser tracking container nesting `depth <= self.max_nesting`.
    fn parse_value_depth(&mut self, depth: usize) -> (r: Result<JsonValue, JsonError>) with Alloc + div
        requires self.pos <= self.src.len() && self.line >= 1usize && self.col >= 1usize
        ensures self.src.len() == old(self).src.len()
        ensures old(self).pos <= self.pos && self.pos <= self.src.len()
        ensures self.line >= 1usize && self.col >= 1usize
    {
        self.skip_ws();
        let Option::Some(b) = self.peek_byte() else {
            return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
        };
        if b == b'n' {
            self.expect_literal(b"null")?;
            Result::Ok(JsonValue::Null)
        } else if b == b't' {
            self.expect_literal(b"true")?;
            Result::Ok(JsonValue::Bool(true))
        } else if b == b'f' {
            self.expect_literal(b"false")?;
            Result::Ok(JsonValue::Bool(false))
        } else if b == b'"' {
            let s = self.parse_string_raw()?;
            Result::Ok(JsonValue::Str(s))
        } else if b == b'-' || (b'0' <= b && b <= b'9') {
            self.parse_number()
        } else if b == b'[' {
            if depth >= self.max_nesting {
                return Result::Err(self.make_err(JsonErrorKind::NestingExceeded));
            }
            let _ = self.bump_byte();
            self.skip_ws();
            let mut items = Vec::<JsonValue>::new();
            if let Option::Some(b']') = self.peek_byte() {
                let _ = self.bump_byte();
                return Result::Ok(JsonValue::Array(items));
            }
            loop
                invariant self.src.len() == old(self).src.len()
                invariant old(self).pos <= self.pos && self.pos <= self.src.len()
                invariant self.line >= 1usize && self.col >= 1usize
            {
                let elem = self.parse_value_depth(depth + 1usize)?;
                items.push(elem);
                self.skip_ws();
                let Option::Some(sep) = self.peek_byte() else {
                    return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
                };
                if sep == b',' {
                    let _ = self.bump_byte();
                } else if sep == b']' {
                    let _ = self.bump_byte();
                    return Result::Ok(JsonValue::Array(items));
                } else {
                    return Result::Err(self.make_err(JsonErrorKind::UnexpectedByte));
                }
            }
        } else if b == b'{' {
            if depth >= self.max_nesting {
                return Result::Err(self.make_err(JsonErrorKind::NestingExceeded));
            }
            let _ = self.bump_byte();
            self.skip_ws();
            let mut entries = Vec::<(String, JsonValue)>::new();
            if let Option::Some(b'}') = self.peek_byte() {
                let _ = self.bump_byte();
                return Result::Ok(JsonValue::Object(entries));
            }
            loop
                invariant self.src.len() == old(self).src.len()
                invariant old(self).pos <= self.pos && self.pos <= self.src.len()
                invariant self.line >= 1usize && self.col >= 1usize
            {
                self.skip_ws();
                let key = self.parse_string_raw()?;
                self.skip_ws();
                let Option::Some(colon) = self.peek_byte() else {
                    return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
                };
                if colon != b':' {
                    return Result::Err(self.make_err(JsonErrorKind::UnexpectedByte));
                }
                let _ = self.bump_byte();
                let val = self.parse_value_depth(depth + 1usize)?;
                entries.push((key, val));
                self.skip_ws();
                let Option::Some(sep) = self.peek_byte() else {
                    return Result::Err(self.make_err(JsonErrorKind::UnexpectedEof));
                };
                if sep == b',' {
                    let _ = self.bump_byte();
                } else if sep == b'}' {
                    let _ = self.bump_byte();
                    return Result::Ok(JsonValue::Object(entries));
                } else {
                    return Result::Err(self.make_err(JsonErrorKind::UnexpectedByte));
                }
            }
        } else {
            Result::Err(self.make_err(JsonErrorKind::UnexpectedByte))
        }
    }

    /// Parses one JSON value starting at the current cursor (after skipping leading whitespace).
    pub fn parse_value(&mut self) -> (r: Result<JsonValue, JsonError>) with Alloc + div
        ensures self.src_len() == old(self).src_len()
        ensures old(self).pos() <= self.pos()
    {
        self.parse_value_depth(0usize)
    }

    /// Parses a complete JSON document, failing with `JsonErrorKind::TrailingBytes` if non-whitespace
    /// remains after the top-level value.
    pub fn parse_document(&mut self) -> (r: Result<JsonValue, JsonError>) with Alloc + div
        ensures self.src_len() == old(self).src_len()
        ensures match r {
            Result::Ok(_) => self.pos() == self.src_len(),
            Result::Err(_) => old(self).pos() <= self.pos(),
        }
    {
        let val = self.parse_value()?;
        self.skip_ws();
        if self.pos < self.src.len() {
            return Result::Err(JsonError {
                kind: JsonErrorKind::TrailingBytes,
                offset: self.pos,
                line: self.line,
                col: self.col,
            });
        }
        Result::Ok(val)
    }
}

// ---- Deterministic JSON writer (`JsonWriter`) -------------------------------------------------------

/// Deterministic zero-extern RFC 8259 JSON encoder writing UTF-8 bytes into an owned `Vec<u8>`.
pub struct JsonWriter {
    buf: Vec<u8>,
}

impl View for JsonWriter {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.buf.view()
    }
}

impl Drop for JsonWriter {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let JsonWriter { buf } = self;
        let _ = buf;
    }
}

impl JsonWriter {
    /// Creates an empty `JsonWriter` allocating nothing up front.
    pub fn new() -> (w: JsonWriter)
        ensures w.view() == Seq::empty()
    {
        JsonWriter { buf: Vec::<u8>::new() }
    }

    /// Creates an empty `JsonWriter` pre-allocated for at least `cap` output bytes.
    pub fn with_capacity(cap: usize) -> (w: JsonWriter) with Alloc
        ensures w.view() == Seq::empty()
    {
        JsonWriter { buf: Vec::<u8>::with_capacity(cap) }
    }

    /// Borrows the UTF-8 JSON bytes accumulated so far.
    pub fn as_bytes(&self) -> (bs: &[u8])
        ensures bs.view() == self.view()
    {
        self.buf.as_slice()
    }

    /// Consumes `self` and returns the accumulated byte buffer.
    pub fn into_bytes(self) -> (bs: Vec<u8>)
        ensures bs.view() == self.view()
    {
        let JsonWriter { buf } = self;
        buf
    }

    /// Clears the accumulated bytes while retaining allocated capacity.
    pub fn clear(&mut self)
        ensures self.view() == Seq::empty()
    {
        self.buf.clear();
    }

    /// Appends literal `null`.
    pub fn write_null(&mut self) with Alloc
        ensures self.view() == old(self).view() ++ "null".view()
    {
        self.buf.extend_from_slice(b"null");
    }

    /// Appends literal `true` or `false`.
    pub fn write_bool(&mut self, v: bool) with Alloc
        ensures self.view() == old(self).view() ++ (if v { "true".view() } else { "false".view() })
    {
        if v {
            self.buf.extend_from_slice(b"true");
        } else {
            self.buf.extend_from_slice(b"false");
        }
    }

    /// Appends decimal signed integer `n`.
    pub fn write_i64(&mut self, n: i64) with Alloc
        ensures self.view() == old(self).view() ++ n.display_text()
    {
        if n < 0i64 {
            self.buf.push(b'-');
            let mag: u64 = if n == i64::MIN {
                0x8000_0000_0000_0000u64
            } else {
                (-n).cast_unsigned()
            };
            self.write_u64(mag);
        } else {
            self.write_u64(n.cast_unsigned());
        }
    }

    /// Appends decimal unsigned integer `n`.
    pub fn write_u64(&mut self, n: u64) with Alloc
        ensures self.view() == old(self).view() ++ n.display_text()
    {
        let mut digits: [u8; 20] = splat::<u8, 20>(0u8);
        let mut len: usize = 0usize;
        let mut rem: u64 = n;
        if rem == 0u64 {
            digits[0usize] = b'0';
            len = 1usize;
        } else {
            while rem > 0u64 && len < 20usize
                invariant len <= 20usize
                decreases rem
            {
                let d = u8::narrow(rem % 10u64);
                digits[len] = b'0' + d;
                len += 1usize;
                rem = rem / 10u64;
            }
        }
        let mut rev: [u8; 20] = splat::<u8, 20>(0u8);
        for i in 0usize..len
            invariant len <= 20usize
        {
            rev[i] = digits[(len - 1usize) - i];
        }
        self.buf.extend_from_slice(rev.as_slice().sub_slice(0usize, len));
    }

    /// Appends `s` as an RFC 8259 quoted and escaped JSON string.
    pub fn write_str(&mut self, s: &str) with Alloc
        ensures self.view().len() >= old(self).view().len() + 2
            && self.view().len() <= old(self).view().len() + 6 * (s.len() as Nat) + 2
    {
        self.buf.push(b'"');
        let bs = s.as_bytes();
        for i in 0usize..bs.len()
            invariant self.buf.len() >= old(self).buf.len() + 1usize
            invariant (self.buf.len() as Nat) <= (old(self).buf.len() as Nat) + 1 + 6 * (i as Nat)
        {
            let b = bs[i];
            if b == b'"' {
                self.buf.extend_from_slice(b"\\\"");
            } else if b == b'\\' {
                self.buf.extend_from_slice(b"\\\\");
            } else if b == 0x08u8 {
                self.buf.extend_from_slice(b"\\b");
            } else if b == 0x0cu8 {
                self.buf.extend_from_slice(b"\\f");
            } else if b == b'\n' {
                self.buf.extend_from_slice(b"\\n");
            } else if b == b'\r' {
                self.buf.extend_from_slice(b"\\r");
            } else if b == b'\t' {
                self.buf.extend_from_slice(b"\\t");
            } else if b < 0x20u8 {
                let esc: [u8; 6] = [
                    b'\\',
                    b'u',
                    b'0',
                    b'0',
                    hex_nibble_byte((b >> 4u32) & 0x0fu8),
                    hex_nibble_byte(b & 0x0fu8),
                ];
                self.buf.extend_from_slice(esc.as_slice());
            } else {
                self.buf.push(b);
            }
        }
        self.buf.push(b'"');
    }

    /// Appends `[`.
    pub fn begin_array(&mut self) with Alloc
        ensures self.view() == old(self).view().push(b'[')
    {
        self.buf.push(b'[');
    }

    /// Appends `]`.
    pub fn end_array(&mut self) with Alloc
        ensures self.view() == old(self).view().push(b']')
    {
        self.buf.push(b']');
    }

    /// Appends `{`.
    pub fn begin_object(&mut self) with Alloc
        ensures self.view() == old(self).view().push(b'{')
    {
        self.buf.push(b'{');
    }

    /// Appends `}`.
    pub fn end_object(&mut self) with Alloc
        ensures self.view() == old(self).view().push(b'}')
    {
        self.buf.push(b'}');
    }

    /// Appends `,`.
    pub fn write_comma(&mut self) with Alloc
        ensures self.view() == old(self).view().push(b',')
    {
        self.buf.push(b',');
    }

    /// Appends `"key":`.
    pub fn write_key(&mut self, key: &str) with Alloc
        ensures self.view().len() >= old(self).view().len() + 3
    {
        self.write_str(key);
        self.buf.push(b':');
    }

    /// Appends `\n` to terminate one NDJSON record.
    pub fn write_newline(&mut self) with Alloc
        ensures self.view() == old(self).view().push(b'\n')
    {
        self.buf.push(b'\n');
    }

    /// Serializes `val` deterministically into `self`.
    pub fn write_value(&mut self, val: &JsonValue) with Alloc + div
        ensures self.view().len() >= old(self).view().len() + 1
    {
        match val {
            JsonValue::Null => self.write_null(),
            JsonValue::Bool(b) => self.write_bool(*b),
            JsonValue::Int(n) => self.write_i64(*n),
            JsonValue::Uint(n) => self.write_u64(*n),
            JsonValue::Str(s) => self.write_str(s.as_str()),
            JsonValue::Array(xs) => {
                self.begin_array();
                for i in 0usize..xs.len()
                    invariant self.buf.len() >= old(self).buf.len() + 1usize
                {
                    if i > 0usize {
                        self.write_comma();
                    }
                    self.write_value(&xs[i]);
                }
                self.end_array();
            }
            JsonValue::Object(kvs) => {
                self.begin_object();
                for i in 0usize..kvs.len()
                    invariant self.buf.len() >= old(self).buf.len() + 1usize
                {
                    if i > 0usize {
                        self.write_comma();
                    }
                    self.write_key(kvs[i].0.as_str());
                    self.write_value(&kvs[i].1);
                }
                self.end_object();
            }
        }
    }
}

// ---- NDJSON streaming reader & writer ---------------------------------------------------------------

/// Streaming Newline-Delimited JSON (NDJSON) reader yielding one record per non-empty line.
pub struct NdjsonReader {
    src: &[u8],
    pos: usize,
    line_no: usize,
    max_nesting: usize,
} invariant {
    self.pos <= self.src.len()
}

impl NdjsonReader {
    /// Creates an `NdjsonReader` scanning `src` from byte `0`.
    pub fn new(src: &[u8]) -> (r: NdjsonReader)
        ensures r.pos() == 0usize && r.line_no() == 0usize && r.src_len() == src.len()
    {
        NdjsonReader {
            src,
            pos: 0usize,
            line_no: 0usize,
            max_nesting: MAX_JSON_NESTING,
        }
    }

    /// Total byte length of the underlying input stream.
    pub open fn src_len(&self) -> (n: usize) {
        self.src.len()
    }

    /// Current zero-based byte offset in the input stream.
    pub open fn pos(&self) -> (off: usize)
        ensures off <= self.src_len()
    {
        self.pos
    }

    /// Number of physical lines consumed so far.
    pub open fn line_no(&self) -> (n: usize) {
        self.line_no
    }

    /// Returns the next non-empty raw line slice (stripping trailing `\n` / `\r\n`), or `Option::None`
    /// at end-of-stream.
    pub fn next_line_raw(&mut self) -> (r: Option<&[u8]>) from *self
        ensures self.src_len() == old(self).src_len()
        ensures old(self).pos() <= self.pos() && self.pos() <= self.src_len()
    {
        while self.pos < self.src.len()
            invariant old(self).pos <= self.pos && self.pos <= self.src.len()
            decreases self.src.len() - self.pos
        {
            let start = self.pos;
            while self.pos < self.src.len() && self.src[self.pos] != b'\n'
                invariant start <= self.pos && self.pos <= self.src.len()
                decreases self.src.len() - self.pos
            {
                self.pos += 1usize;
            }
            let mut end = self.pos;
            if self.pos < self.src.len() && self.src[self.pos] == b'\n' {
                self.pos += 1usize;
                self.line_no = self.line_no.saturating_add(1usize);
            } else if end > start {
                self.line_no = self.line_no.saturating_add(1usize);
            }
            if end > start && self.src[end - 1usize] == b'\r' {
                end -= 1usize;
            }
            let mut has_content = false;
            for i in start..end {
                if !is_json_ws(self.src[i]) {
                    has_content = true;
                    break;
                }
            }
            if has_content {
                return Option::Some(self.src.sub_slice(start, end));
            }
        }
        Option::None
    }

    /// Parses the next non-empty NDJSON record, returning `Option::None` at end-of-stream.
    pub fn next_value(&mut self) -> (r: Option<Result<JsonValue, JsonError>>) with Alloc + div
        ensures self.src_len() == old(self).src_len()
        ensures old(self).pos() <= self.pos() && self.pos() <= self.src_len()
    {
        let Option::Some(line) = self.next_line_raw() else {
            return Option::None;
        };
        let mut p = JsonParser::with_max_nesting(line, self.max_nesting);
        Option::Some(p.parse_document())
    }
}

/// Streaming NDJSON writer appending one compact JSON value plus `'\n'` per record.
pub struct NdjsonWriter {
    writer: JsonWriter,
    records: usize,
}

impl View for NdjsonWriter {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.writer.view()
    }
}

impl Drop for NdjsonWriter {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let NdjsonWriter { writer, records: _ } = self;
        let _ = writer;
    }
}

impl NdjsonWriter {
    /// Creates an empty `NdjsonWriter`.
    pub fn new() -> (w: NdjsonWriter)
        ensures w.records_written() == 0usize && w.view() == Seq::empty()
    {
        NdjsonWriter { writer: JsonWriter::new(), records: 0usize }
    }

    /// Number of NDJSON records written into `self` so far.
    pub open fn records_written(&self) -> (n: usize) {
        self.records
    }

    /// Serializes `val` as one single-line NDJSON record terminated by `'\n'`.
    pub fn write_record(&mut self, val: &JsonValue) with Alloc + div
        requires self.records_written() < usize::MAX
        ensures self.records_written() == old(self).records_written() + 1usize
        ensures self.view().len() > old(self).view().len()
    {
        self.writer.write_value(val);
        self.writer.write_newline();
        self.records += 1usize;
    }

    /// Borrows all encoded NDJSON bytes written so far.
    pub fn as_bytes(&self) -> (bs: &[u8])
        ensures bs.view() == self.view()
    {
        self.writer.as_bytes()
    }

    /// Consumes `self` and returns the encoded NDJSON byte buffer.
    pub fn into_bytes(self) -> (bs: Vec<u8>)
        ensures bs.view() == self.view()
    {
        let NdjsonWriter { writer, records: _ } = self;
        writer.into_bytes()
    }
}

// ---- Top-level convenience functions ----------------------------------------------------------------

/// Parses a complete UTF-8 JSON document from byte slice `input`.
pub fn parse(input: &[u8]) -> (r: Result<JsonValue, JsonError>) with Alloc + div
    ensures match r {
        Result::Ok(_) | Result::Err(_) => true,
    }
{
    let mut p = JsonParser::new(input);
    p.parse_document()
}

/// Parses a complete JSON document from `&str`.
pub fn parse_str(input: &str) -> (r: Result<JsonValue, JsonError>) with Alloc + div
    ensures match r {
        Result::Ok(_) | Result::Err(_) => true,
    }
{
    parse(input.as_bytes())
}

/// Serializes `val` to compact UTF-8 JSON bytes.
pub fn to_bytes(val: &JsonValue) -> (bs: Vec<u8>) with Alloc + div
    ensures bs.view().len() >= 1
{
    let mut w = JsonWriter::new();
    w.write_value(val);
    w.into_bytes()
}

/// Serializes `val` to a compact UTF-8 JSON `String`.
pub fn to_string(val: &JsonValue) -> (s: String) with Alloc + div
    ensures s.view().len() >= 1
{
    let bytes = to_bytes(val);
    match String::from_utf8(bytes) {
        Result::Ok(s) => s,
        Result::Err(_) => String::from_str("null"),
    }
}

// ---- Ghost specifications & laws --------------------------------------------------------------------

/// Counts newline bytes (`0x0a`) in byte sequence `s`, upper-bounding the number of NDJSON lines.
pub open(pub) ghost fn count_newlines(s: Seq<u8>) -> Nat
    decreases s.len()
{
    if s.len() == 0 {
        0
    } else {
        let init = s.subrange(0, s.len() - 1);
        count_newlines(init) + (if s.index_at(s.len() - 1) == b'\n' { 1 } else { 0 })
    }
}

/// Every RFC 8259 JSON whitespace byte is 7-bit ASCII (`<= 0x7f`).
#[simp]
pub law json_ws_is_ascii(b: u8)
    requires is_json_ws(b)
    ensures b <= 0x7fu8
    by bv([is_json_ws]);

/// An empty byte sequence contains zero newlines.
#[simp]
pub law count_newlines_empty()
    ensures count_newlines(Seq::empty()) == 0
    by simp([count_newlines, Seq::empty]);

/// Appending `b'\n'` increments `count_newlines` by `1`.
pub law count_newlines_push_nl(s: Seq<u8>)
    ensures count_newlines(s.push(b'\n')) == count_newlines(s) + 1
    by crush([count_newlines, Seq::push]);
