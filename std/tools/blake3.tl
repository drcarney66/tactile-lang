//! Zero-extern pure-Tactile BLAKE3 cryptographic hash function (`std/tools/blake3.tl`).
//!
//! Computes canonical 32-byte `Digest` values for the content-addressed store, declaration keys,
//! certificate keys, and object/image hashes with zero `#[ffi]` or
//! `#[syscall]` dependencies. All trait impls are written by hand without `#[derive]`.

use crate::alloc::alloc::Alloc;
use crate::alloc::string::String;
use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::fmt::{Debug, Display, FmtBuf, FmtError, Write, hex_digit_lower};
use crate::hash::{Hash, Hasher as StdHasher};
use lang::array::splat;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use tactics_api::attrs::simp;

// ---- Official BLAKE3 specification constants --------------------------------------------------------

/// Standard BLAKE3 output digest length in bytes (`32`).
pub const OUT_LEN: usize = 32usize;

/// BLAKE3 keyed-hash key length in bytes (`32`).
pub const KEY_LEN: usize = 32usize;

/// BLAKE3 compression block size in bytes (`64`).
pub const BLOCK_LEN: usize = 64usize;

/// BLAKE3 leaf chunk size in bytes (`1024`).
pub const CHUNK_LEN: usize = 1024usize;

/// Maximum Merkle chaining-value stack entries (`54`, supporting inputs up to `2^64 - 1` bytes).
pub const MAX_CV_STACK: usize = 54usize;

/// Standard BLAKE3 initialization vector (`IV[0..8]`).
pub const IV: [u32; 8] = [
    0x6a09_e667u32,
    0xbb67_ae85u32,
    0x3c6e_f372u32,
    0xa54f_f53au32,
    0x510e_527fu32,
    0x9b05_688cu32,
    0x1f83_d9abu32,
    0x5be0_cd19u32,
];

/// BLAKE3 per-round message-word permutation (`MSG_PERMUTATION[0..16]`).
pub const MSG_PERMUTATION: [usize; 16] = [
    2usize, 6usize, 3usize, 10usize, 7usize, 0usize, 4usize, 13usize,
    1usize, 11usize, 12usize, 5usize, 9usize, 14usize, 15usize, 8usize,
];

/// Domain-separation flag marking the first block of a chunk (`1`).
pub const FLAG_CHUNK_START: u32 = 1u32;
/// Domain-separation flag marking the final block of a chunk (`2`).
pub const FLAG_CHUNK_END: u32 = 2u32;
/// Domain-separation flag marking an internal Merkle parent node (`4`).
pub const FLAG_PARENT: u32 = 4u32;
/// Domain-separation flag marking the root compression output (`8`).
pub const FLAG_ROOT: u32 = 8u32;
/// Domain-separation flag for `keyed_hash` mode (`16`).
pub const FLAG_KEYED_HASH: u32 = 16u32;
/// Domain-separation flag for `derive_key` context hashing (`32`).
pub const FLAG_DERIVE_KEY_CONTEXT: u32 = 32u32;
/// Domain-separation flag for `derive_key` key-material hashing (`64`).
pub const FLAG_DERIVE_KEY_MATERIAL: u32 = 64u32;

// ---- `Digest` and `DigestParseError` ----------------------------------------------------------------

/// Error returned by `Digest::from_hex` when input is not 64 valid hexadecimal ASCII characters.
pub struct DigestParseError;

impl Copy for DigestParseError {
    open(pub) fn copy(&self) -> (r: DigestParseError)
        ensures r == *self
    {
        DigestParseError
    }
}

impl Clone for DigestParseError {
    open(pub) fn clone(&self) -> (c: DigestParseError)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DigestParseError {
    open(pub) fn eq(&self, _other: &DigestParseError) -> (b: bool)
        ensures b
    {
        true
    }
    law eq_spec(a, b) by crush([DigestParseError::eq]);
}

impl Display for DigestParseError {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        "invalid blake3 hex digest".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("invalid blake3 hex digest")
    }
}

/// Canonical 32-byte (256-bit) BLAKE3 digest.
pub struct Digest {
    /// Raw 32 digest bytes in canonical order.
    pub bytes: [u8; 32],
}

impl View for Digest {
    ghost type V = Seq<u8>;

    open(pub) ghost fn view(&self) -> Seq<u8> {
        Seq::from_prefix::<32>(&self.bytes, 32usize)
    }
}

impl Copy for Digest {
    fn copy(&self) -> (r: Digest)
        ensures r == *self
    {
        Digest { bytes: self.bytes.copy() }
    }
}

impl Clone for Digest {
    fn clone(&self) -> (c: Digest)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Digest {
    open fn eq(&self, other: &Digest) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        for i in 0usize..OUT_LEN
            invariant forall j in 0usize..i { self.bytes[j] == other.bytes[j] }
        {
            if self.bytes[i] != other.bytes[i] {
                return false;
            }
        }
        true
    }
    law eq_spec(a, b) by crush([Digest::eq]);
}

impl Ord for Digest {
    open fn cmp(&self, other: &Digest) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        for i in 0usize..OUT_LEN
            invariant forall j in 0usize..i { self.bytes[j] == other.bytes[j] }
        {
            if self.bytes[i] < other.bytes[i] {
                return Ordering::Less;
            } else if self.bytes[i] > other.bytes[i] {
                return Ordering::Greater;
            }
        }
        Ordering::Equal
    }
    law cmp_eq(a, b) by crush([Digest::cmp]);
    law cmp_antisym(a, b) by crush([Digest::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Digest::cmp]);
}

impl Hash for Digest {
    fn hash<H: StdHasher>(&self, state: H) -> H {
        state.write(self.bytes.as_slice())
    }
}

impl Default for Digest {
    fn default() -> (d: Digest)
        ensures d == Digest::ZERO
    {
        Digest::ZERO
    }
}

/// Ghost specification of the 64-byte lowercase hexadecimal encoding of a 32-byte `Digest`.
pub open(pub) ghost fn digest_hex_prefix(bytes: [u8; 32], n: usize) -> (s: Seq<u8>)
    requires n <= 32usize
    ensures s.len() == ((n as Nat) * 2)
    decreases n
{
    if n == 0usize {
        Seq::empty()
    } else {
        let prev = n.wrapping_sub(1usize);
        let b = bytes[prev];
        let hi = hex_digit_lower(((b >> 4u32) & 0x0fu8) as Nat);
        let lo = hex_digit_lower((b & 0x0fu8) as Nat);
        digest_hex_prefix(bytes, prev).push(hi).push(lo)
    }
}

impl Display for Digest {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        digest_hex_prefix(self.bytes, 32usize)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        let buf = self.to_hex_buf();
        f.write_str(buf.as_str())
    }
}

impl Debug for Digest {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "Digest(".view() ++ digest_hex_prefix(self.bytes, 32usize) ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("Digest(")?;
        Display::fmt(self, f)?;
        f.write_char(')')
    }
}

impl Digest {
    /// All-zero 32-byte sentinel digest.
    pub const ZERO: Digest = Digest { bytes: [0u8; 32] };

    /// Constructs a `Digest` from raw 32 bytes.
    pub open(pub) fn from_bytes(bytes: [u8; 32]) -> (d: Digest)
        ensures d.bytes == bytes
    {
        Digest { bytes }
    }

    /// Borrows the raw 32-byte digest array.
    pub open(pub) fn as_bytes(&self) -> (bs: &[u8; 32])
        ensures *bs == self.bytes
    {
        &self.bytes
    }

    /// Whether every byte of `self` is `0`.
    pub fn is_zero(&self) -> (z: bool)
        ensures z <==> (*self == Digest::ZERO)
    {
        *self == Digest::ZERO
    }

    /// Encodes `self` into a stack-allocated 64-byte lowercase hexadecimal `FmtBuf<64>` with zero
    /// heap allocation.
    pub fn to_hex_buf(&self) -> (buf: FmtBuf<64>)
        ensures buf.len() == 64usize && buf.view() == digest_hex_prefix(self.bytes, 32usize)
    {
        let mut buf = FmtBuf::<64>::new();
        for i in 0usize..OUT_LEN
            invariant buf.len() == (i * 2usize)
            invariant buf.view() == digest_hex_prefix(self.bytes, i)
        {
            let b = self.bytes[i];
            let hi = hex_nibble_char((b >> 4u32) & 0x0fu8);
            let lo = hex_nibble_char(b & 0x0fu8);
            let _ = buf.push_char(hi);
            let _ = buf.push_char(lo);
        }
        buf
    }

    /// `to_hex_buf` on the heap: the C back end has no layout for const-generic structs.
    pub fn to_hex_string(&self) -> String with Alloc {
        let mut s = String::with_capacity(64usize);
        for i in 0usize..OUT_LEN {
            let b = self.bytes[i];
            s.push(hex_nibble_char((b >> 4u32) & 0x0fu8));
            s.push(hex_nibble_char(b & 0x0fu8));
        }
        s
    }

    /// Parses a 64-character ASCII hexadecimal digest string (lowercase or uppercase).
    pub fn from_hex(hex: &str) -> (r: Result<Digest, DigestParseError>)
        ensures match r {
            Result::Ok(_) => hex.len() == 64usize,
            Result::Err(_) => true,
        }
    {
        let bs = hex.as_bytes();
        if bs.len() != 64usize {
            return Result::Err(DigestParseError);
        }
        let mut bytes: [u8; 32] = splat::<u8, 32>(0u8);
        for i in 0usize..OUT_LEN {
            let Option::Some(hi) = parse_hex_nibble(bs[i * 2usize]) else {
                return Result::Err(DigestParseError);
            };
            let Option::Some(lo) = parse_hex_nibble(bs[(i * 2usize) + 1usize]) else {
                return Result::Err(DigestParseError);
            };
            bytes[i] = (hi << 4u32) | lo;
        }
        Result::Ok(Digest { bytes })
    }
}

/// Converts a 4-bit nibble (`0..16`) into its lowercase ASCII hex `char`.
fn hex_nibble_char(n: u8) -> (c: char)
    requires n < 16u8
    ensures (c as u32) == (hex_digit_lower(n as Nat) as u32)
{
    let byte: u8 = if n < 10u8 { b'0' + n } else { b'a' + (n - 10u8) };
    byte as char
}

/// Parses one ASCII hexadecimal character byte (`'0'..'9'`, `'a'..'f'`, `'A'..'F'`) into `0..16`.
fn parse_hex_nibble(b: u8) -> (r: Option<u8>)
    ensures match r {
        Option::Some(v) => v < 16u8,
        Option::None => true,
    }
{
    if b'0' <= b && b <= b'9' {
        Option::Some(b - b'0')
    } else if b'a' <= b && b <= b'f' {
        Option::Some((b - b'a') + 10u8)
    } else if b'A' <= b && b <= b'F' {
        Option::Some((b - b'A') + 10u8)
    } else {
        Option::None
    }
}

// ---- Core BLAKE3 quarter-round & compression primitives ---------------------------------------------

/// Rotates 32-bit word `x` right by `k` bits (`0 < k < 32`).
pub open(pub) fn rotr32(x: u32, k: u32) -> (r: u32)
    requires 0u32 < k && k < 32u32
    ensures r == ((x >> k) | (x << (32u32 - k)))
{
    (x >> k) | (x << (32u32 - k))
}

/// Pure BLAKE3 quarter-round mixing function `G` operating on four state words `(a, b, c, d)` and
/// two message words `(mx, my)` (normative RFC/BLAKE3).
pub open(pub) fn quarter_round(
    a0: u32,
    b0: u32,
    c0: u32,
    d0: u32,
    mx: u32,
    my: u32,
) -> (out: (u32, u32, u32, u32))
    ensures {
        let a1 = a0.wrapping_add(b0).wrapping_add(mx);
        let d1 = rotr32(d0 ^ a1, 16u32);
        let c1 = c0.wrapping_add(d1);
        let b1 = rotr32(b0 ^ c1, 12u32);
        let a2 = a1.wrapping_add(b1).wrapping_add(my);
        let d2 = rotr32(d1 ^ a2, 8u32);
        let c2 = c1.wrapping_add(d2);
        let b2 = rotr32(b1 ^ c2, 7u32);
        out == (a2, b2, c2, d2)
    }
{
    let a1 = a0.wrapping_add(b0).wrapping_add(mx);
    let d1 = rotr32(d0 ^ a1, 16u32);
    let c1 = c0.wrapping_add(d1);
    let b1 = rotr32(b0 ^ c1, 12u32);
    let a2 = a1.wrapping_add(b1).wrapping_add(my);
    let d2 = rotr32(d1 ^ a2, 8u32);
    let c2 = c1.wrapping_add(d2);
    let b2 = rotr32(b1 ^ c2, 7u32);
    (a2, b2, c2, d2)
}

/// Applies one BLAKE3 compression round (four column quarter-rounds followed by four diagonal
/// quarter-rounds) to the 16-word internal state `st` using message words `m`.
pub fn round(st: &mut [u32; 16], m: &[u32; 16])
    ensures *st == round_spec(*old(st), *m)
{
    let (s0, s4, s8, s12) = quarter_round(st[0usize], st[4usize], st[8usize], st[12usize], m[0usize], m[1usize]);
    let (s1, s5, s9, s13) = quarter_round(st[1usize], st[5usize], st[9usize], st[13usize], m[2usize], m[3usize]);
    let (s2, s6, s10, s14) = quarter_round(st[2usize], st[6usize], st[10usize], st[14usize], m[4usize], m[5usize]);
    let (s3, s7, s11, s15) = quarter_round(st[3usize], st[7usize], st[11usize], st[15usize], m[6usize], m[7usize]);
    let (r0, r5, r10, r15) = quarter_round(s0, s5, s10, s15, m[8usize], m[9usize]);
    let (r1, r6, r11, r12) = quarter_round(s1, s6, s11, s12, m[10usize], m[11usize]);
    let (r2, r7, r8, r13) = quarter_round(s2, s7, s8, s13, m[12usize], m[13usize]);
    let (r3, r4, r9, r14) = quarter_round(s3, s4, s9, s14, m[14usize], m[15usize]);
    *st = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15];
}

/// Applies the BLAKE3 per-round message schedule permutation (`MSG_PERMUTATION`) to `m`.
fn permute_msg(m: &[u32; 16]) -> (out: [u32; 16])
    ensures out == permute_msg_spec(*m)
{
    [
        m[MSG_PERMUTATION[0usize]],
        m[MSG_PERMUTATION[1usize]],
        m[MSG_PERMUTATION[2usize]],
        m[MSG_PERMUTATION[3usize]],
        m[MSG_PERMUTATION[4usize]],
        m[MSG_PERMUTATION[5usize]],
        m[MSG_PERMUTATION[6usize]],
        m[MSG_PERMUTATION[7usize]],
        m[MSG_PERMUTATION[8usize]],
        m[MSG_PERMUTATION[9usize]],
        m[MSG_PERMUTATION[10usize]],
        m[MSG_PERMUTATION[11usize]],
        m[MSG_PERMUTATION[12usize]],
        m[MSG_PERMUTATION[13usize]],
        m[MSG_PERMUTATION[14usize]],
        m[MSG_PERMUTATION[15usize]],
    ]
}

/// Executes the 7-round BLAKE3 compression function over chaining value `cv`, 16-word message block
/// `block_words`, 64-bit chunk `counter`, `block_len`, and domain `flags`, producing 16 output words.
pub fn compress(
    cv: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> (out: [u32; 16])
    requires block_len <= 64u32
    ensures out == compress_spec(*cv, *block_words, counter, block_len, flags)
{
    let mut st: [u32; 16] = [
        cv[0usize], cv[1usize], cv[2usize], cv[3usize],
        cv[4usize], cv[5usize], cv[6usize], cv[7usize],
        IV[0usize], IV[1usize], IV[2usize], IV[3usize],
        u32::truncate(counter),
        u32::truncate(counter >> 32u32),
        block_len,
        flags,
    ];
    let mut m: [u32; 16] = block_words.copy();
    round(&mut st, &m);
    m = permute_msg(&m);
    round(&mut st, &m);
    m = permute_msg(&m);
    round(&mut st, &m);
    m = permute_msg(&m);
    round(&mut st, &m);
    m = permute_msg(&m);
    round(&mut st, &m);
    m = permute_msg(&m);
    round(&mut st, &m);
    m = permute_msg(&m);
    round(&mut st, &m);
    [
        st[0usize] ^ st[8usize],
        st[1usize] ^ st[9usize],
        st[2usize] ^ st[10usize],
        st[3usize] ^ st[11usize],
        st[4usize] ^ st[12usize],
        st[5usize] ^ st[13usize],
        st[6usize] ^ st[14usize],
        st[7usize] ^ st[15usize],
        st[8usize] ^ cv[0usize],
        st[9usize] ^ cv[1usize],
        st[10usize] ^ cv[2usize],
        st[11usize] ^ cv[3usize],
        st[12usize] ^ cv[4usize],
        st[13usize] ^ cv[5usize],
        st[14usize] ^ cv[6usize],
        st[15usize] ^ cv[7usize],
    ]
}

/// Decodes one little-endian `u32` from four bytes `(b0, b1, b2, b3)`.
fn le_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    let w0: u32 = b0 as u32;
    let w1: u32 = (b1 as u32) << 8u32;
    let w2: u32 = (b2 as u32) << 16u32;
    let w3: u32 = (b3 as u32) << 24u32;
    ((w0 | w1) | w2) | w3
}

/// Decodes 32 key bytes into 8 little-endian `u32` key words.
fn words_from_le_bytes_32(bytes: &[u8; 32]) -> [u32; 8] {
    [
        le_u32(bytes[0usize], bytes[1usize], bytes[2usize], bytes[3usize]),
        le_u32(bytes[4usize], bytes[5usize], bytes[6usize], bytes[7usize]),
        le_u32(bytes[8usize], bytes[9usize], bytes[10usize], bytes[11usize]),
        le_u32(bytes[12usize], bytes[13usize], bytes[14usize], bytes[15usize]),
        le_u32(bytes[16usize], bytes[17usize], bytes[18usize], bytes[19usize]),
        le_u32(bytes[20usize], bytes[21usize], bytes[22usize], bytes[23usize]),
        le_u32(bytes[24usize], bytes[25usize], bytes[26usize], bytes[27usize]),
        le_u32(bytes[28usize], bytes[29usize], bytes[30usize], bytes[31usize]),
    ]
}

/// Decodes a 64-byte compression block into 16 little-endian `u32` message words.
fn words_from_le_block(blk: &[u8; 64]) -> [u32; 16] {
    [
        le_u32(blk[0usize], blk[1usize], blk[2usize], blk[3usize]),
        le_u32(blk[4usize], blk[5usize], blk[6usize], blk[7usize]),
        le_u32(blk[8usize], blk[9usize], blk[10usize], blk[11usize]),
        le_u32(blk[12usize], blk[13usize], blk[14usize], blk[15usize]),
        le_u32(blk[16usize], blk[17usize], blk[18usize], blk[19usize]),
        le_u32(blk[20usize], blk[21usize], blk[22usize], blk[23usize]),
        le_u32(blk[24usize], blk[25usize], blk[26usize], blk[27usize]),
        le_u32(blk[28usize], blk[29usize], blk[30usize], blk[31usize]),
        le_u32(blk[32usize], blk[33usize], blk[34usize], blk[35usize]),
        le_u32(blk[36usize], blk[37usize], blk[38usize], blk[39usize]),
        le_u32(blk[40usize], blk[41usize], blk[42usize], blk[43usize]),
        le_u32(blk[44usize], blk[45usize], blk[46usize], blk[47usize]),
        le_u32(blk[48usize], blk[49usize], blk[50usize], blk[51usize]),
        le_u32(blk[52usize], blk[53usize], blk[54usize], blk[55usize]),
        le_u32(blk[56usize], blk[57usize], blk[58usize], blk[59usize]),
        le_u32(blk[60usize], blk[61usize], blk[62usize], blk[63usize]),
    ]
}

/// Extracts the first 8 words (chaining value) from a 16-word compression output.
fn first8(w: &[u32; 16]) -> [u32; 8] {
    [
        w[0usize], w[1usize], w[2usize], w[3usize],
        w[4usize], w[5usize], w[6usize], w[7usize],
    ]
}

/// Encodes 8 little-endian `u32` words into 32 digest bytes.
fn words8_to_bytes(w: &[u32; 8]) -> [u8; 32] {
    [
        u8::truncate(w[0usize]), u8::truncate(w[0usize] >> 8u32), u8::truncate(w[0usize] >> 16u32), u8::truncate(w[0usize] >> 24u32),
        u8::truncate(w[1usize]), u8::truncate(w[1usize] >> 8u32), u8::truncate(w[1usize] >> 16u32), u8::truncate(w[1usize] >> 24u32),
        u8::truncate(w[2usize]), u8::truncate(w[2usize] >> 8u32), u8::truncate(w[2usize] >> 16u32), u8::truncate(w[2usize] >> 24u32),
        u8::truncate(w[3usize]), u8::truncate(w[3usize] >> 8u32), u8::truncate(w[3usize] >> 16u32), u8::truncate(w[3usize] >> 24u32),
        u8::truncate(w[4usize]), u8::truncate(w[4usize] >> 8u32), u8::truncate(w[4usize] >> 16u32), u8::truncate(w[4usize] >> 24u32),
        u8::truncate(w[5usize]), u8::truncate(w[5usize] >> 8u32), u8::truncate(w[5usize] >> 16u32), u8::truncate(w[5usize] >> 24u32),
        u8::truncate(w[6usize]), u8::truncate(w[6usize] >> 8u32), u8::truncate(w[6usize] >> 16u32), u8::truncate(w[6usize] >> 24u32),
        u8::truncate(w[7usize]), u8::truncate(w[7usize] >> 8u32), u8::truncate(w[7usize] >> 16u32), u8::truncate(w[7usize] >> 24u32),
    ]
}

/// Encodes 16 little-endian `u32` words into a 64-byte XOF output block.
fn words16_to_bytes(w: &[u32; 16]) -> [u8; 64] {
    let mut out: [u8; 64] = splat::<u8, 64>(0u8);
    for i in 0usize..16usize {
        let v = w[i];
        let base = i * 4usize;
        out[base] = u8::truncate(v);
        out[base + 1usize] = u8::truncate(v >> 8u32);
        out[base + 2usize] = u8::truncate(v >> 16u32);
        out[base + 3usize] = u8::truncate(v >> 24u32);
    }
    out
}

/// Internal Merkle node output representation used to produce either chaining values or root XOF blocks.
struct OutputState {
    input_cv: [u32; 8],
    block_words: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
}

/// Computes the 8-word chaining value for an internal (non-root) `OutputState`.
fn output_chaining_value(o: &OutputState) -> [u32; 8]
    requires o.block_len <= 64u32
{
    let words = compress(&o.input_cv, &o.block_words, o.counter, o.block_len, o.flags);
    first8(&words)
}

/// Builds a Merkle parent `OutputState` combining `left_cv` and `right_cv`.
fn parent_output(
    left_cv: &[u32; 8],
    right_cv: &[u32; 8],
    key_words: &[u32; 8],
    flags: u32,
) -> (o: OutputState)
    ensures o.block_len == 64u32
{
    let block_words: [u32; 16] = [
        left_cv[0usize], left_cv[1usize], left_cv[2usize], left_cv[3usize],
        left_cv[4usize], left_cv[5usize], left_cv[6usize], left_cv[7usize],
        right_cv[0usize], right_cv[1usize], right_cv[2usize], right_cv[3usize],
        right_cv[4usize], right_cv[5usize], right_cv[6usize], right_cv[7usize],
    ];
    OutputState {
        input_cv: key_words.copy(),
        block_words,
        counter: 0u64,
        block_len: 64u32,
        flags: flags | FLAG_PARENT,
    }
}

/// Computes the 8-word chaining value of an internal Merkle parent node.
fn parent_cv(
    left_cv: &[u32; 8],
    right_cv: &[u32; 8],
    key_words: &[u32; 8],
    flags: u32,
) -> [u32; 8] {
    let o = parent_output(left_cv, right_cv, key_words, flags);
    output_chaining_value(&o)
}

// ---- Constructive ghost BLAKE3 specification --------------------------------------------------------

/// Pure ghost little-endian `u32` decode at offset `off` within a zero-padded 64-byte block.
pub open(pub) ghost fn block_word_le(block: Seq<u8>, word_ix: Nat) -> u32
    requires word_ix < 16
{
    let base = word_ix * 4;
    let b0: u32 = if base < block.len() { block.index_at(base) as u32 } else { 0u32 };
    let b1: u32 = if base + 1 < block.len() { block.index_at(base + 1) as u32 } else { 0u32 };
    let b2: u32 = if base + 2 < block.len() { block.index_at(base + 2) as u32 } else { 0u32 };
    let b3: u32 = if base + 3 < block.len() { block.index_at(base + 3) as u32 } else { 0u32 };
    ((b0 | (b1 << 8u32)) | (b2 << 16u32)) | (b3 << 24u32)
}

/// Pure ghost BLAKE3 message-word permutation step.
pub open(pub) ghost fn permute_msg_spec(m: [u32; 16]) -> [u32; 16] {
    [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
        m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8],
    ]
}

/// Pure ghost single BLAKE3 round over a 16-word state and 16-word message schedule.
pub open(pub) ghost fn round_spec(s: [u32; 16], m: [u32; 16]) -> [u32; 16] {
    let (s0, s4, s8, s12) = quarter_round(s[0], s[4], s[8], s[12], m[0], m[1]);
    let (s1, s5, s9, s13) = quarter_round(s[1], s[5], s[9], s[13], m[2], m[3]);
    let (s2, s6, s10, s14) = quarter_round(s[2], s[6], s[10], s[14], m[4], m[5]);
    let (s3, s7, s11, s15) = quarter_round(s[3], s[7], s[11], s[15], m[6], m[7]);
    let (r0, r5, r10, r15) = quarter_round(s0, s5, s10, s15, m[8], m[9]);
    let (r1, r6, r11, r12) = quarter_round(s1, s6, s11, s12, m[10], m[11]);
    let (r2, r7, r8, r13) = quarter_round(s2, s7, s8, s13, m[12], m[13]);
    let (r3, r4, r9, r14) = quarter_round(s3, s4, s9, s14, m[14], m[15]);
    [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
}

/// Pure ghost 7-round BLAKE3 compression function returning the 16 output words.
pub open(pub) ghost fn compress_spec(
    cv: [u32; 8],
    m0: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let init: [u32; 16] = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV[0], IV[1], IV[2], IV[3],
        u32::truncate(counter),
        u32::truncate(counter >> 32u32),
        block_len,
        flags,
    ];
    let m1 = permute_msg_spec(m0);
    let m2 = permute_msg_spec(m1);
    let m3 = permute_msg_spec(m2);
    let m4 = permute_msg_spec(m3);
    let m5 = permute_msg_spec(m4);
    let m6 = permute_msg_spec(m5);
    let st = round_spec(
        round_spec(
            round_spec(
                round_spec(
                    round_spec(
                        round_spec(round_spec(init, m0), m1),
                        m2,
                    ),
                    m3,
                ),
                m4,
            ),
            m5,
        ),
        m6,
    );
    [
        st[0] ^ st[8], st[1] ^ st[9], st[2] ^ st[10], st[3] ^ st[11],
        st[4] ^ st[12], st[5] ^ st[13], st[6] ^ st[14], st[7] ^ st[15],
        st[8] ^ cv[0], st[9] ^ cv[1], st[10] ^ cv[2], st[11] ^ cv[3],
        st[12] ^ cv[4], st[13] ^ cv[5], st[14] ^ cv[6], st[15] ^ cv[7],
    ]
}

/// Encodes the low 8 output words of a root compression into a canonical 32-byte `Digest`.
pub open(pub) ghost fn words8_to_digest(w: [u32; 8]) -> Digest {
    Digest {
        bytes: [
            u8::truncate(w[0]), u8::truncate(w[0] >> 8u32), u8::truncate(w[0] >> 16u32), u8::truncate(w[0] >> 24u32),
            u8::truncate(w[1]), u8::truncate(w[1] >> 8u32), u8::truncate(w[1] >> 16u32), u8::truncate(w[1] >> 24u32),
            u8::truncate(w[2]), u8::truncate(w[2] >> 8u32), u8::truncate(w[2] >> 16u32), u8::truncate(w[2] >> 24u32),
            u8::truncate(w[3]), u8::truncate(w[3] >> 8u32), u8::truncate(w[3] >> 16u32), u8::truncate(w[3] >> 24u32),
            u8::truncate(w[4]), u8::truncate(w[4] >> 8u32), u8::truncate(w[4] >> 16u32), u8::truncate(w[4] >> 24u32),
            u8::truncate(w[5]), u8::truncate(w[5] >> 8u32), u8::truncate(w[5] >> 16u32), u8::truncate(w[5] >> 24u32),
            u8::truncate(w[6]), u8::truncate(w[6] >> 8u32), u8::truncate(w[6] >> 16u32), u8::truncate(w[6] >> 24u32),
            u8::truncate(w[7]), u8::truncate(w[7] >> 8u32), u8::truncate(w[7] >> 16u32), u8::truncate(w[7] >> 24u32),
        ],
    }
}

/// Pure ghost block-word vector extracted from byte slice `blk` (zero-padded to 64 bytes).
pub open(pub) ghost fn seq_to_block_words(blk: Seq<u8>) -> [u32; 16] {
    [
        block_word_le(blk, 0), block_word_le(blk, 1), block_word_le(blk, 2), block_word_le(blk, 3),
        block_word_le(blk, 4), block_word_le(blk, 5), block_word_le(blk, 6), block_word_le(blk, 7),
        block_word_le(blk, 8), block_word_le(blk, 9), block_word_le(blk, 10), block_word_le(blk, 11),
        block_word_le(blk, 12), block_word_le(blk, 13), block_word_le(blk, 14), block_word_le(blk, 15),
    ]
}

/// Pure ghost conversion of a natural number `n` into `u32` modulo `2^32`.
pub open(pub) ghost fn nat_to_u32_trunc(n: Nat, bit: u32) -> u32
    requires bit <= 32u32
    decreases 32u32 - bit
{
    if bit == 32u32 || n == 0 {
        0u32
    } else {
        let lo: u32 = if (n % 2) == 1 { 1u32 << bit } else { 0u32 };
        lo | nat_to_u32_trunc(n / 2, bit + 1u32)
    }
}

/// Pure ghost conversion of a natural number `n` into `u64` modulo `2^64`.
pub open(pub) ghost fn nat_to_u64_trunc(n: Nat, bit: u32) -> u64
    requires bit <= 64u32
    decreases 64u32 - bit
{
    if bit == 64u32 || n == 0 {
        0u64
    } else {
        let lo: u64 = if (n % 2) == 1 { 1u64 << bit } else { 0u64 };
        lo | nat_to_u64_trunc(n / 2, bit + 1u32)
    }
}

/// Pure ghost compression of one leaf chunk `chunk` (`len <= 1024`) into its 8-word chaining value.
pub open(pub) ghost fn chunk_blocks_cv(
    cv: [u32; 8],
    chunk: Seq<u8>,
    off: Nat,
    counter: u64,
    base_flags: u32,
    is_root: bool,
) -> [u32; 8]
    requires off <= chunk.len()
    decreases chunk.len() - off
{
    let rem = chunk.len() - off;
    let take_n: Nat = if rem <= 64 { rem } else { 64 };
    let blk = chunk.subrange(off, off + take_n);
    let f_start: u32 = if off == 0 { FLAG_CHUNK_START } else { 0u32 };
    let is_last: bool = (off + take_n) == chunk.len();
    let f_end: u32 = if is_last { FLAG_CHUNK_END } else { 0u32 };
    let f_root: u32 = if is_last && is_root { FLAG_ROOT } else { 0u32 };
    let flags: u32 = ((base_flags | f_start) | f_end) | f_root;
    let out = compress_spec(cv, seq_to_block_words(blk), counter, nat_to_u32_trunc(take_n, 0u32), flags);
    let next_cv: [u32; 8] = [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]];
    if is_last {
        next_cv
    } else {
        chunk_blocks_cv(next_cv, chunk, off + 64, counter, base_flags, is_root)
    }
}

/// Largest power of two strictly smaller than `n` (for `n >= 2`), determining the BLAKE3 Merkle split.
pub open(pub) ghost fn largest_pow2_below(n: Nat, cur: Nat) -> Nat
    requires cur >= 1 && cur < n
    decreases n - cur
{
    if cur * 2 < n {
        largest_pow2_below(n, cur * 2)
    } else {
        cur
    }
}

/// Pure ghost recursive BLAKE3 Merkle tree compression over `msg` starting at chunk `base_chunk`.
pub open(pub) ghost fn blake3_tree_cv(
    key_words: [u32; 8],
    msg: Seq<u8>,
    base_chunk: u64,
    base_flags: u32,
    is_root: bool,
) -> [u32; 8]
    decreases msg.len()
{
    if msg.len() <= 1024 {
        chunk_blocks_cv(key_words, msg, 0, base_chunk, base_flags, is_root)
    } else {
        let total_chunks: Nat = (msg.len() + 1023) / 1024;
        let left_chunks: Nat = largest_pow2_below(total_chunks, 1);
        let split_bytes: Nat = left_chunks * 1024;
        let left_cv = blake3_tree_cv(
            key_words,
            msg.subrange(0, split_bytes),
            base_chunk,
            base_flags,
            false,
        );
        let right_cv = blake3_tree_cv(
            key_words,
            msg.subrange(split_bytes, msg.len()),
            base_chunk.wrapping_add(nat_to_u64_trunc(left_chunks, 0u32)),
            base_flags,
            false,
        );
        let parent_m: [u32; 16] = [
            left_cv[0], left_cv[1], left_cv[2], left_cv[3],
            left_cv[4], left_cv[5], left_cv[6], left_cv[7],
            right_cv[0], right_cv[1], right_cv[2], right_cv[3],
            right_cv[4], right_cv[5], right_cv[6], right_cv[7],
        ];
        let p_flags: u32 = (base_flags | FLAG_PARENT) | (if is_root { FLAG_ROOT } else { 0u32 });
        let out = compress_spec(key_words, parent_m, 0u64, 64u32, p_flags);
        [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]]
    }
}

/// Complete constructive pure ghost specification of standard unkeyed BLAKE3 over any byte sequence.
pub open(pub) ghost fn blake3_spec(msg: Seq<u8>) -> Digest {
    words8_to_digest(blake3_tree_cv(IV, msg, 0u64, 0u32, true))
}

// ---- Streaming `Hasher` & one-shot convenience functions --------------------------------------------

/// Streaming zero-allocation BLAKE3 hasher supporting incremental `update` and `finalize`.
pub struct Hasher {
    chunk_cv: [u32; 8],
    chunk_counter: u64,
    buf: [u8; 64],
    buf_len: u8,
    blocks_compressed: u8,
    flags: u32,
    key_words: [u32; 8],
    cv_stack: [[u32; 8]; 54],
    cv_stack_len: u8,
    ghost absorbed: Seq<u8>,
} invariant {
    self.buf_len <= 64u8
        && self.blocks_compressed <= 16u8
        && self.cv_stack_len <= 54u8
}

impl View for Hasher {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.absorbed
    }
}

impl Hasher {
    /// Creates a fresh standard unkeyed BLAKE3 streaming hasher.
    pub fn new() -> (h: Hasher)
        ensures h.absorbed_view() == Seq::empty() && h.is_unkeyed()
    {
        Hasher {
            chunk_cv: IV,
            chunk_counter: 0u64,
            buf: splat::<u8, 64>(0u8),
            buf_len: 0u8,
            blocks_compressed: 0u8,
            flags: 0u32,
            key_words: IV,
            cv_stack: splat::<[u32; 8], 54>(splat::<u32, 8>(0u32)),
            cv_stack_len: 0u8,
            ghost absorbed: Seq::empty(),
        }
    }

    /// Creates a BLAKE3 keyed-hash streaming hasher (`FLAG_KEYED_HASH`) initialized with `key`.
    pub fn new_keyed(key: &[u8; 32]) -> (h: Hasher)
        ensures h.absorbed_view() == Seq::empty() && !h.is_unkeyed()
    {
        let kw = words_from_le_bytes_32(key);
        Hasher {
            chunk_cv: kw.copy(),
            chunk_counter: 0u64,
            buf: splat::<u8, 64>(0u8),
            buf_len: 0u8,
            blocks_compressed: 0u8,
            flags: FLAG_KEYED_HASH,
            key_words: kw,
            cv_stack: splat::<[u32; 8], 54>(splat::<u32, 8>(0u32)),
            cv_stack_len: 0u8,
            ghost absorbed: Seq::empty(),
        }
    }

    /// Creates a BLAKE3 key-derivation streaming hasher (`FLAG_DERIVE_KEY_MATERIAL`) for `context`.
    pub fn new_derive_key(context: &str) -> (h: Hasher)
        ensures h.absorbed_view() == Seq::empty() && !h.is_unkeyed()
    {
        let mut ctx_hasher = Hasher {
            chunk_cv: IV,
            chunk_counter: 0u64,
            buf: splat::<u8, 64>(0u8),
            buf_len: 0u8,
            blocks_compressed: 0u8,
            flags: FLAG_DERIVE_KEY_CONTEXT,
            key_words: IV,
            cv_stack: splat::<[u32; 8], 54>(splat::<u32, 8>(0u32)),
            cv_stack_len: 0u8,
            ghost absorbed: Seq::empty(),
        };
        ctx_hasher.update(context.as_bytes());
        let ctx_key = ctx_hasher.finalize();
        let kw = words_from_le_bytes_32(&ctx_key.bytes);
        Hasher {
            chunk_cv: kw.copy(),
            chunk_counter: 0u64,
            buf: splat::<u8, 64>(0u8),
            buf_len: 0u8,
            blocks_compressed: 0u8,
            flags: FLAG_DERIVE_KEY_MATERIAL,
            key_words: kw,
            cv_stack: splat::<[u32; 8], 54>(splat::<u32, 8>(0u32)),
            cv_stack_len: 0u8,
            ghost absorbed: Seq::empty(),
        }
    }

    /// Internal `FLAG_CHUNK_START` helper for the current chunk's first block.
    fn chunk_start_flag(&self) -> u32 {
        if self.blocks_compressed == 0u8 { FLAG_CHUNK_START } else { 0u32 }
    }

    /// Builds the finalizing `OutputState` for the currently open leaf chunk.
    fn chunk_output(&self) -> (o: OutputState)
        requires self.buf_len <= 64u8
        ensures o.block_len <= 64u32
    {
        let mut padded: [u8; 64] = splat::<u8, 64>(0u8);
        let blen: usize = self.buf_len as usize;
        for i in 0usize..blen
            invariant blen <= 64usize
        {
            padded[i] = self.buf[i];
        }
        OutputState {
            input_cv: self.chunk_cv.copy(),
            block_words: words_from_le_block(&padded),
            counter: self.chunk_counter,
            block_len: self.buf_len as u32,
            flags: (self.flags | self.chunk_start_flag()) | FLAG_CHUNK_END,
        }
    }

    /// Pushes completed chunk chaining value `new_cv` onto `cv_stack`, merging completed subtrees.
    fn add_chunk_chaining_value(&mut self, mut new_cv: [u32; 8], mut total_chunks: u64)
        requires self.buf_len <= 64u8 && self.blocks_compressed <= 16u8 && self.cv_stack_len <= 54u8
        ensures self.buf_len <= 64u8 && self.blocks_compressed <= 16u8 && self.cv_stack_len <= 54u8
        ensures self.flags == old(self).flags
    {
        while ((total_chunks & 1u64) == 0u64) && self.cv_stack_len > 0u8
            invariant self.cv_stack_len <= 54u8
            decreases self.cv_stack_len
        {
            self.cv_stack_len -= 1u8;
            let left_cv = self.cv_stack[self.cv_stack_len as usize];
            new_cv = parent_cv(&left_cv, &new_cv, &self.key_words, self.flags);
            total_chunks = total_chunks >> 1u32;
        }
        if self.cv_stack_len < 54u8 {
            self.cv_stack[self.cv_stack_len as usize] = new_cv;
            self.cv_stack_len += 1u8;
        }
    }

    /// Collapses the current chunk and all pending `cv_stack` subtrees into the root `OutputState`.
    fn root_output(&self) -> (o: OutputState)
        requires self.buf_len <= 64u8 && self.blocks_compressed <= 16u8 && self.cv_stack_len <= 54u8
        ensures o.block_len <= 64u32
    {
        let mut output = self.chunk_output();
        let mut remaining: usize = self.cv_stack_len as usize;
        while remaining > 0usize
            invariant remaining <= 54usize && output.block_len <= 64u32
            decreases remaining
        {
            remaining -= 1usize;
            let left_cv = self.cv_stack[remaining];
            let right_cv = output_chaining_value(&output);
            output = parent_output(&left_cv, &right_cv, &self.key_words, self.flags);
        }
        output
    }

    /// Whether `self` is in standard unkeyed BLAKE3 mode (`flags == 0`).
    pub open fn is_unkeyed(&self) -> (ok: bool) {
        self.flags == 0u32
    }

    /// Ghost sequence of all bytes absorbed into `self` since construction or last `reset`.
    pub open(pub) ghost fn absorbed_view(&self) -> Seq<u8> {
        self.view()
    }

    /// Feeds `input` bytes incrementally into `self`.
    pub fn update(&mut self, input: &[u8])
        ensures self.absorbed_view() == old(self).absorbed_view() ++ input.view()
        ensures self.is_unkeyed() == old(self).is_unkeyed()
    {
        let mut pos: usize = 0usize;
        while pos < input.len()
            invariant pos <= input.len()
            invariant self.buf_len <= 64u8 && self.blocks_compressed <= 16u8 && self.cv_stack_len <= 54u8
            invariant self.flags == old(self).flags
            decreases input.len() - pos
        {
            let cur_chunk_len: usize = ((self.blocks_compressed as usize) * BLOCK_LEN) + (self.buf_len as usize);
            if cur_chunk_len >= CHUNK_LEN {
                let out = self.chunk_output();
                let chunk_cv = output_chaining_value(&out);
                let total_chunks = self.chunk_counter.wrapping_add(1u64);
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_cv = self.key_words.copy();
                self.chunk_counter = total_chunks;
                self.buf = splat::<u8, 64>(0u8);
                self.buf_len = 0u8;
                self.blocks_compressed = 0u8;
            }
            if self.buf_len == 64u8 {
                let block_words = words_from_le_block(&self.buf);
                let blk_flags = self.flags | self.chunk_start_flag();
                let out = compress(&self.chunk_cv, &block_words, self.chunk_counter, 64u32, blk_flags);
                self.chunk_cv = first8(&out);
                self.blocks_compressed += 1u8;
                self.buf = splat::<u8, 64>(0u8);
                self.buf_len = 0u8;
            }
            let want: usize = BLOCK_LEN - (self.buf_len as usize);
            let rem: usize = input.len() - pos;
            let take: usize = if rem < want { rem } else { want };
            let dst_start: usize = self.buf_len as usize;
            for i in 0usize..take
                invariant dst_start + take <= BLOCK_LEN && pos + take <= input.len()
            {
                self.buf[dst_start + i] = input[pos + i];
            }
            self.buf_len += u8::narrow(take);
            pos += take;
        }
        ghost self.absorbed = self.absorbed ++ input.view();
    }

    /// Feeds a 32-bit unsigned integer in little-endian byte order into `self`.
    pub fn update_u32_le(&mut self, v: u32)
        ensures self.absorbed_view().len() == old(self).absorbed_view().len() + 4
        ensures self.is_unkeyed() == old(self).is_unkeyed()
    {
        let bs: [u8; 4] = [
            u8::truncate(v),
            u8::truncate(v >> 8u32),
            u8::truncate(v >> 16u32),
            u8::truncate(v >> 24u32),
        ];
        self.update(bs.as_slice());
    }

    /// Feeds a 64-bit unsigned integer in little-endian byte order into `self`.
    pub fn update_u64_le(&mut self, v: u64)
        ensures self.absorbed_view().len() == old(self).absorbed_view().len() + 8
        ensures self.is_unkeyed() == old(self).is_unkeyed()
    {
        let bs: [u8; 8] = [
            u8::truncate(v),
            u8::truncate(v >> 8u32),
            u8::truncate(v >> 16u32),
            u8::truncate(v >> 24u32),
            u8::truncate(v >> 32u32),
            u8::truncate(v >> 40u32),
            u8::truncate(v >> 48u32),
            u8::truncate(v >> 56u32),
        ];
        self.update(bs.as_slice());
    }

    /// Computes the 32-byte `Digest` of all bytes absorbed so far without mutating `self`.
    pub fn finalize(&self) -> (d: Digest)
        ensures self.is_unkeyed() ==> (d == blake3_spec(self.absorbed_view()))
    {
        let root = self.root_output();
        let words = compress(
            &root.input_cv,
            &root.block_words,
            root.counter,
            root.block_len,
            root.flags | FLAG_ROOT,
        );
        let low8 = first8(&words);
        Digest { bytes: words8_to_bytes(&low8) }
    }

    /// Fills `out` with arbitrary-length XOF output bytes from the current state without mutating `self`.
    pub fn finalize_xof(&self, out: &mut [u8])
        ensures true
    {
        let root = self.root_output();
        let mut off: usize = 0usize;
        let mut output_block_counter: u64 = 0u64;
        while off < out.len()
            invariant off <= out.len()
            decreases out.len() - off
        {
            let words = compress(
                &root.input_cv,
                &root.block_words,
                output_block_counter,
                root.block_len,
                root.flags | FLAG_ROOT,
            );
            let block_bytes = words16_to_bytes(&words);
            let rem = out.len() - off;
            let take = if rem < BLOCK_LEN { rem } else { BLOCK_LEN };
            for i in 0usize..take
                invariant off + take <= out.len() && take <= BLOCK_LEN
            {
                out[off + i] = block_bytes[i];
            }
            off += take;
            output_block_counter = output_block_counter.wrapping_add(1u64);
        }
    }

    /// Resets `self` back to its initial empty state while preserving mode and key words.
    pub fn reset(&mut self)
        ensures self.absorbed_view() == Seq::empty()
        ensures self.is_unkeyed() == old(self).is_unkeyed()
    {
        self.chunk_cv = self.key_words.copy();
        self.chunk_counter = 0u64;
        self.buf = splat::<u8, 64>(0u8);
        self.buf_len = 0u8;
        self.blocks_compressed = 0u8;
        self.cv_stack_len = 0u8;
        ghost self.absorbed = Seq::empty();
    }
}

/// Computes the canonical 32-byte BLAKE3 digest of `input` in one shot.
pub fn hash(input: &[u8]) -> (d: Digest)
    ensures d == blake3_spec(input.view())
{
    let mut h = Hasher::new();
    h.update(input);
    h.finalize()
}

/// Computes the canonical 32-byte BLAKE3 digest of `a` followed by `b` via incremental streaming.
pub fn hash_two(a: &[u8], b: &[u8]) -> (d: Digest)
    ensures d == blake3_spec(a.view() ++ b.view())
{
    let mut h = Hasher::new();
    h.update(a);
    h.update(b);
    h.finalize()
}

/// Computes a 32-byte keyed BLAKE3 MAC of `input` under 32-byte `key`.
pub fn keyed_hash(key: &[u8; 32], input: &[u8]) -> (d: Digest)
    ensures true
{
    let mut h = Hasher::new_keyed(key);
    h.update(input);
    h.finalize()
}

// ---- Laws -------------------------------------------------------------------------------------------

/// BLAKE3 is purely deterministic: slices with equal byte views produce identical digests.
pub law blake3_deterministic(a: &[u8], b: &[u8])
    requires a.view() == b.view()
    ensures hash(a) == hash(b)
    by crush([hash::ensures(a), hash::ensures(b)]);

/// Feeding `a` then `b` into a streaming `Hasher` produces the same digest as one-shot `hash(ab)`
/// whenever `ab.view() == a.view() ++ b.view()`.
pub law blake3_streaming_concat(a: &[u8], b: &[u8], ab: &[u8])
    requires ab.view() == a.view() ++ b.view()
    ensures hash_two(a, b) == hash(ab)
    by crush([hash_two::ensures(a, b), hash::ensures(ab)]);

/// Encoding any `Digest` as 64 lowercase hex characters always yields length `64`.
#[simp]
pub law digest_hex_len(d: Digest)
    ensures digest_hex_prefix(d.bytes, 32usize).len() == 64
    by crush([digest_hex_prefix]);

/// `Digest::ZERO.is_zero()` is `true`.
#[simp]
pub law digest_zero_is_zero()
    ensures Digest::ZERO.is_zero()
    by crush([Digest::is_zero::ensures(&Digest::ZERO)]);
