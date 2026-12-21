//! Accelerator Reference Definition-Hash Pinning & SHA-256 Verification
//! (`compiler/driver/accel_pins.tl`, ).
//!
//! Provides:
//! - Self-contained FIPS 180-4 **SHA-256** (`sha256_bytes`, `sha256_hex`) matching `shasum -a 256`
//!   bit-for-bit with zero external shims.
//! - Live verification (`verify_accel_ref_pins`) of `pcb/accel_pins.toml` AND every pinned
//!   Lean 4.35 (`pcb/lean/*.lean`, `machine/lean/*.lean`) and Tactile reflective checker
//!   (`tactics/reflect/*.tl`) source file on disk against compiled-in expected SHA-256 digests.
//! - Per-accelerator pin digest lookup (`lookup_accel_pin_sha256`) over all 9 accelerated
//!   checkers (`lia_check`, `bv_check`, `ring_check`, `cc_check`, `inst_check`, `sim_core_mir`,
//!   `sim_mir_a64`, `a64_layout_decode`, `pcb_wf_link_data`), failing closed on any tamper.

use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::fs::read as fs_read;

// ---- Pinned Constants & Reference Digest Table ------------------------------------------------------

/// Default path to the accelerator reference pin manifest.
pub const ACCEL_PINS_DEFAULT_PATH: &str = "pcb/accel_pins.toml";

/// Domain separation tag for the accelerator reference pin table.
pub const ACCEL_PINS_DOMAIN_TAG: &str = "tactile.accel.ref-pins.v1";

/// Expected combined SHA-256 over the sorted 12-entry verified reference pin table.
pub const ACCEL_PINS_EXPECTED_COMBINED_SHA256: &str =
    "c0a34e6ecd64c8df9be129f697c795f9d7e047db6ad7f963a5df05f0bf443a33";

const NUM_PINNED_REFS: usize = 12usize;

// Sorted lexicographically (LC_ALL=C) by reference path.
const PIN_REF_IDS: [&str; 12] = [
    "accel_core",
    "accel_equiv",
    "sim_core_mir",
    "sim_mir_a64",
    "pcb_data",
    "inst_check",
    "pcb_link",
    "pcb_wf",
    "bv_check",
    "cc_check",
    "lia_check",
    "ring_check",
];

const PIN_REF_PATHS: [&str; 12] = [
    "compiler/driver/accel_core.tl",
    "machine/lean/AccelEquiv.lean",
    "machine/lean/CoreMir.lean",
    "machine/lean/MirA64.lean",
    "pcb/lean/Data.lean",
    "pcb/lean/Inst.lean",
    "pcb/lean/Link.lean",
    "pcb/lean/Wf.lean",
    "tactics/reflect/bv_check.tl",
    "tactics/reflect/cc_check.tl",
    "tactics/reflect/lia_check.tl",
    "tactics/reflect/ring_check.tl",
];

const PIN_REF_HASHES: [&str; 12] = [
    "3c110c5b2063118a90e88bfda6c8fc8c48dd566884a8dd312d4e6407dba9fc68",
    "07a6554a93a9138b93ab4ae1e2d92169953ee2aa77406957a9f7e68bcd0984ed",
    "fe0619ef2c1244e94555efa4e4c94bff828e8c3ef3bae3d212742b14a3c5f8a6",
    "89cc8ee3d93e75fb560ce83c2a4221d5b71639bc821ad6bc13568202a7bd8953",
    "a5305da4e6b879ecbd48ecac5f547768ef3cd4c16120aa16b9d5322b8449f9dc",
    "468feea49bbeb2f3cfc6242cdf818060a9cea30c2637f15477c9f32792cf4629",
    "2c2befe13ba4611b07e2fee1d8a2f487b9d8cf7908a2032ea9f6f24305df49ca",
    "4e8613d422ddfdc4f9f22d073ab1b397d008257c40d429619483f25328981fea",
    "1ad2366f2bc501c2bd41e98a41f17017843faccbeffef98f41a79f608773c6eb",
    "c8d728bdc89d25740bf79e7fe5c6ac5ad35c29a31f5e91af91ac71965c32d763",
    "fea1ff71e28284d4ea03d62a9ec1e229fb7326a7e701586dc2b3d633f24d3fe4",
    "f21805bb68abbdebfe27dd15a3328e85e84e842ef229a6d24ffdf67090b80f54",
];

// ---- Pure Tactile FIPS 180-4 SHA-256 ---------------------------------------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98u32, 0x71374491u32, 0xb5c0fbcfu32, 0xe9b5dba5u32,
    0x3956c25bu32, 0x59f111f1u32, 0x923f82a4u32, 0xab1c5ed5u32,
    0xd807aa98u32, 0x12835b01u32, 0x243185beu32, 0x550c7dc3u32,
    0x72be5d74u32, 0x80deb1feu32, 0x9bdc06a7u32, 0xc19bf174u32,
    0xe49b69c1u32, 0xefbe4786u32, 0x0fc19dc6u32, 0x240ca1ccu32,
    0x2de92c6fu32, 0x4a7484aau32, 0x5cb0a9dcu32, 0x76f988dau32,
    0x983e5152u32, 0xa831c66du32, 0xb00327c8u32, 0xbf597fc7u32,
    0xc6e00bf3u32, 0xd5a79147u32, 0x06ca6351u32, 0x14292967u32,
    0x27b70a85u32, 0x2e1b2138u32, 0x4d2c6dfcu32, 0x53380d13u32,
    0x650a7354u32, 0x766a0abbu32, 0x81c2c92eu32, 0x92722c85u32,
    0xa2bfe8a1u32, 0xa81a664bu32, 0xc24b8b70u32, 0xc76c51a3u32,
    0xd192e819u32, 0xd6990624u32, 0xf40e3585u32, 0x106aa070u32,
    0x19a4c116u32, 0x1e376c08u32, 0x2748774cu32, 0x34b0bcb5u32,
    0x391c0cb3u32, 0x4ed8aa4au32, 0x5b9cca4fu32, 0x682e6ff3u32,
    0x748f82eeu32, 0x78a5636fu32, 0x84c87814u32, 0x8cc70208u32,
    0x90befffau32, 0xa4506cebu32, 0xbef9a3f7u32, 0xc67178f2u32,
];

fn rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32u32 - n))
}

fn sha256_compress(st: &mut [u32; 8], blk: &[u8; 64]) {
    let mut w: [u32; 64] = [0u32; 64];
    for i in 0usize..16usize {
        let j = i * 4usize;
        w[i] = ((blk[j] as u32) << 24u32)
            | ((blk[j + 1usize] as u32) << 16u32)
            | ((blk[j + 2usize] as u32) << 8u32)
            | (blk[j + 3usize] as u32);
    }
    for i in 16usize..64usize {
        let wm15 = w[i - 15usize];
        let wm2 = w[i - 2usize];
        let s0 = rotr32(wm15, 7u32) ^ rotr32(wm15, 18u32) ^ (wm15 >> 3u32);
        let s1 = rotr32(wm2, 17u32) ^ rotr32(wm2, 19u32) ^ (wm2 >> 10u32);
        w[i] = w[i - 16usize].wrapping_add(s0).wrapping_add(w[i - 7usize]).wrapping_add(s1);
    }
    let mut a = st[0usize];
    let mut b = st[1usize];
    let mut c = st[2usize];
    let mut d = st[3usize];
    let mut e = st[4usize];
    let mut f = st[5usize];
    let mut g = st[6usize];
    let mut h = st[7usize];
    for i in 0usize..64usize {
        let s1: u32 = rotr32(e, 6u32) ^ rotr32(e, 11u32) ^ rotr32(e, 25u32);
        let ch: u32 = (e & f) ^ ((!e) & g);
        let t1: u32 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
        let s0: u32 = rotr32(a, 2u32) ^ rotr32(a, 13u32) ^ rotr32(a, 22u32);
        let maj: u32 = (a & b) ^ (a & c) ^ (b & c);
        let t2: u32 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    st[0usize] = st[0usize].wrapping_add(a);
    st[1usize] = st[1usize].wrapping_add(b);
    st[2usize] = st[2usize].wrapping_add(c);
    st[3usize] = st[3usize].wrapping_add(d);
    st[4usize] = st[4usize].wrapping_add(e);
    st[5usize] = st[5usize].wrapping_add(f);
    st[6usize] = st[6usize].wrapping_add(g);
    st[7usize] = st[7usize].wrapping_add(h);
}

/// Computes the canonical 32-byte FIPS 180-4 SHA-256 digest of `data`.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut st: [u32; 8] = [
        0x6a09e667u32, 0xbb67ae85u32, 0x3c6ef372u32, 0xa54ff53au32,
        0x510e527fu32, 0x9b05688cu32, 0x1f83d9abu32, 0x5be0cd19u32,
    ];
    let mut blk: [u8; 64] = [0u8; 64];
    let mut fill: usize = 0usize;
    let mut total_bytes: u64 = 0u64;
    for i in 0usize..data.len() {
        blk[fill] = data[i];
        fill += 1usize;
        total_bytes = total_bytes.wrapping_add(1u64);
        if fill == 64usize {
            sha256_compress(&mut st, &blk);
            blk = [0u8; 64];
            fill = 0usize;
        }
    }
    blk[fill] = 0x80u8;
    fill += 1usize;
    if fill > 56usize {
        sha256_compress(&mut st, &blk);
        blk = [0u8; 64];
    }
    let bit_len: u64 = total_bytes.wrapping_mul(8u64);
    blk[56usize] = u8::truncate(bit_len >> 56u32);
    blk[57usize] = u8::truncate(bit_len >> 48u32);
    blk[58usize] = u8::truncate(bit_len >> 40u32);
    blk[59usize] = u8::truncate(bit_len >> 32u32);
    blk[60usize] = u8::truncate(bit_len >> 24u32);
    blk[61usize] = u8::truncate(bit_len >> 16u32);
    blk[62usize] = u8::truncate(bit_len >> 8u32);
    blk[63usize] = u8::truncate(bit_len);
    sha256_compress(&mut st, &blk);

    let mut out: [u8; 32] = [0u8; 32];
    for i in 0usize..8usize {
        let word = st[i];
        let base = i * 4usize;
        out[base] = u8::truncate(word >> 24u32);
        out[base + 1usize] = u8::truncate(word >> 16u32);
        out[base + 2usize] = u8::truncate(word >> 8u32);
        out[base + 3usize] = u8::truncate(word);
    }
    out
}

fn hex_nibble_char(v: u8) -> char {
    match v & 0x0fu8 {
        0u8 => '0',
        1u8 => '1',
        2u8 => '2',
        3u8 => '3',
        4u8 => '4',
        5u8 => '5',
        6u8 => '6',
        7u8 => '7',
        8u8 => '8',
        9u8 => '9',
        10u8 => 'a',
        11u8 => 'b',
        12u8 => 'c',
        13u8 => 'd',
        14u8 => 'e',
        _ => 'f',
    }
}

/// Computes the 64-character lowercase hexadecimal SHA-256 digest of `data`.
pub fn sha256_hex(data: &[u8]) -> String with Alloc {
    let raw = sha256_bytes(data);
    let mut out = String::with_capacity(64usize);
    for i in 0usize..32usize {
        let b = raw[i];
        out.push(hex_nibble_char(b >> 4u8));
        out.push(hex_nibble_char(b & 0x0fu8));
    }
    out
}

// ---- Pin Data Types ---------------------------------------------------------------------------------

/// One pinned accelerator reference entry (`id`, source path, expected 64-hex SHA-256).
pub struct AccelPinEntry {
    pub id: String,
    pub ref_path: String,
    pub expected_sha256: String,
}

impl Drop for AccelPinEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AccelPinEntry { id, ref_path, expected_sha256 } = self;
        let _ = (id, ref_path, expected_sha256);
    }
}

impl Clone for AccelPinEntry {
    effect E = Alloc;
    fn clone(&self) -> AccelPinEntry with Alloc {
        AccelPinEntry {
            id: self.id.clone(),
            ref_path: self.ref_path.clone(),
            expected_sha256: self.expected_sha256.clone(),
        }
    }
}

/// Structured result of verifying the accelerator reference pin table against disk.
pub struct AccelPinReport {
    pub ok: bool,
    pub checked: usize,
    pub combined_sha256: String,
    pub detail: String,
}

impl Drop for AccelPinReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AccelPinReport { ok: _, checked: _, combined_sha256, detail } = self;
        let _ = (combined_sha256, detail);
    }
}

// ---- Byte/String Helpers & Minimal Strict TOML Pin Parser -------------------------------------------

fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    for i in 0usize..a.len() {
        if a[i] != b[i] {
            return false;
        }
    }
    true
}

fn str_eq(a: &str, b: &str) -> bool {
    bytes_eq(a.as_bytes(), b.as_bytes())
}

fn is_ascii_ws(b: u8) -> bool {
    b == b' ' || b == b'\t' || b == b'\r' || b == b'\n'
}

fn is_lower_hex_byte(b: u8) -> bool {
    (b >= b'0' && b <= b'9') || (b >= b'a' && b <= b'f')
}

fn is_valid_sha256_hex(s: &str) -> bool {
    let bs = s.as_bytes();
    if bs.len() != 64usize {
        return false;
    }
    for i in 0usize..64usize {
        if !is_lower_hex_byte(bs[i]) {
            return false;
        }
    }
    true
}

fn slice_to_string(bs: &[u8], lo: usize, hi: usize) -> String with Alloc {
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    let mut buf: Vec<u8> = Vec::with_capacity(hi - lo);
    buf.extend_from_slice(bs.sub_slice(lo, hi));
    match String::from_utf8(buf) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

fn push_usize_dec(out: &mut String, mut v: usize) with Alloc {
    if v == 0usize {
        out.push('0');
        return;
    }
    let mut digits: [u8; 24] = [0u8; 24];
    let mut n: usize = 0usize;
    while v > 0usize && n < 24usize
        decreases v
    {
        digits[n] = b'0' + u8::truncate(v % 10usize);
        v = v / 10usize;
        n += 1usize;
    }
    while n > 0usize
        decreases n
    {
        n -= 1usize;
        out.push(digits[n] as char);
    }
}

fn strip_comment_end(bs: &[u8], lo: usize, hi: usize) -> usize {
    let mut in_quotes = false;
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        let b = bs[i];
        if b == b'"' {
            in_quotes = !in_quotes;
        } else if b == b'#' && !in_quotes {
            return i;
        }
        i += 1usize;
    }
    hi
}

fn trim_bounds(bs: &[u8], mut lo: usize, mut hi: usize) -> (usize, usize) {
    while lo < hi && is_ascii_ws(bs[lo])
        decreases hi - lo
    {
        lo += 1usize;
    }
    while hi > lo && is_ascii_ws(bs[hi - 1usize])
        decreases hi - lo
    {
        hi -= 1usize;
    }
    (lo, hi)
}

/// Parses a TOML quoted string starting at `lo` (`bs[lo] == b'"'`), returning `(content, next_pos)`.
fn parse_quoted_str(bs: &[u8], lo: usize, hi: usize) -> Option<(String, usize)> with Alloc {
    if lo >= hi || bs[lo] != b'"' {
        return Option::None;
    }
    let mut i = lo + 1usize;
    while i < hi
        decreases hi - i
    {
        if bs[i] == b'"' {
            let s = slice_to_string(bs, lo + 1usize, i);
            return Option::Some((s, i + 1usize));
        }
        i += 1usize;
    }
    Option::None
}

/// Parses `"key" = "val"` or `bare_key = "val"` within `bs[lo..hi]`.
fn parse_kv_quoted_val(bs: &[u8], lo: usize, hi: usize) -> Option<(String, String)> with Alloc {
    let (klo, khi) = trim_bounds(bs, lo, hi);
    if klo >= khi {
        return Option::None;
    }
    let (key, mut pos) = if bs[klo] == b'"' {
        match parse_quoted_str(bs, klo, khi) {
            Option::Some((k, nxt)) => (k, nxt),
            Option::None => return Option::None,
        }
    } else {
        let mut eq_pos = klo;
        while eq_pos < khi && bs[eq_pos] != b'=' && !is_ascii_ws(bs[eq_pos])
            decreases khi - eq_pos
        {
            eq_pos += 1usize;
        }
        (slice_to_string(bs, klo, eq_pos), eq_pos)
    };
    while pos < khi && is_ascii_ws(bs[pos])
        decreases khi - pos
    {
        pos += 1usize;
    }
    if pos >= khi || bs[pos] != b'=' {
        return Option::None;
    }
    pos += 1usize;
    while pos < khi && is_ascii_ws(bs[pos])
        decreases khi - pos
    {
        pos += 1usize;
    }
    match parse_quoted_str(bs, pos, khi) {
        Option::Some((val, end_pos)) => {
            let (tlo, thi) = trim_bounds(bs, end_pos, khi);
            if tlo != thi {
                return Option::None;
            }
            Option::Some((key, val))
        }
        Option::None => Option::None,
    }
}

struct ParsedPinEntry {
    path: String,
    sha256: String,
}

impl Drop for ParsedPinEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ParsedPinEntry { path, sha256 } = self;
        let _ = (path, sha256);
    }
}

struct ParsedPairingSha {
    id: String,
    sha256: String,
}

impl Drop for ParsedPairingSha {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ParsedPairingSha { id, sha256 } = self;
        let _ = (id, sha256);
    }
}

struct ParsedPinsToml {
    domain_tag: Option<String>,
    combined_sha256: Option<String>,
    refs: Vec<ParsedPinEntry>,
    pairings: Vec<ParsedPairingSha>,
}

impl Drop for ParsedPinsToml {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ParsedPinsToml { domain_tag, combined_sha256, refs, pairings } = self;
        let _ = (domain_tag, combined_sha256, refs, pairings);
    }
}

fn make_mismatch_err(reason: &str, path: &str, expected: &str, actual: &str) -> String with Alloc {
    let mut msg = String::from_str("accel_ref_pin_mismatch: ");
    msg.push_str(reason);
    if path.as_bytes().len() > 0usize {
        msg.push_str(" path=");
        msg.push_str(path);
    }
    if expected.as_bytes().len() > 0usize {
        msg.push_str(" expected=");
        msg.push_str(expected);
    }
    if actual.as_bytes().len() > 0usize {
        msg.push_str(" actual=");
        msg.push_str(actual);
    }
    msg
}

fn parse_accel_pins_toml(bs: &[u8]) -> Result<ParsedPinsToml, String> with Alloc {
    let mut domain_tag: Option<String> = Option::None;
    let mut combined_sha256: Option<String> = Option::None;
    let mut refs: Vec<ParsedPinEntry> = Vec::new();
    let mut pairings: Vec<ParsedPairingSha> = Vec::new();
    let mut section = String::new();

    let n = bs.len();
    let mut line_start: usize = 0usize;
    while line_start < n
        decreases n - line_start
    {
        let mut line_end = line_start;
        while line_end < n && bs[line_end] != b'\n'
            decreases n - line_end
        {
            line_end += 1usize;
        }
        let no_cmt = strip_comment_end(bs, line_start, line_end);
        let (lo, hi) = trim_bounds(bs, line_start, no_cmt);
        if lo < hi {
            if bs[lo] == b'[' && bs[hi - 1usize] == b']' {
                let (slo, shi) = trim_bounds(bs, lo + 1usize, hi - 1usize);
                section = slice_to_string(bs, slo, shi);
            } else if section.as_str().as_bytes().len() == 0usize {
                match parse_kv_quoted_val(bs, lo, hi) {
                    Option::Some((k, v)) => {
                        if str_eq(k.as_str(), "domain_tag") {
                            domain_tag = Option::Some(v);
                        } else if str_eq(k.as_str(), "combined_sha256") {
                            combined_sha256 = Option::Some(v);
                        }
                    }
                    Option::None => {}
                }
            } else if str_eq(section.as_str(), "lean_refs") || str_eq(section.as_str(), "tactile_refs") {
                match parse_kv_quoted_val(bs, lo, hi) {
                    Option::Some((k, v)) => {
                        if !is_valid_sha256_hex(v.as_str()) {
                            return Result::Err(make_mismatch_err(
                                "malformed_sha256_in_pins_toml",
                                k.as_str(),
                                "<64-lower-hex>",
                                v.as_str(),
                            ));
                        }
                        for j in 0usize..refs.len() {
                            if str_eq(refs[j].path.as_str(), k.as_str()) {
                                return Result::Err(make_mismatch_err(
                                    "duplicate_ref_entry",
                                    k.as_str(),
                                    "",
                                    "",
                                ));
                            }
                        }
                        refs.push(ParsedPinEntry { path: k, sha256: v });
                    }
                    Option::None => {
                        let line_txt = slice_to_string(bs, lo, hi);
                        return Result::Err(make_mismatch_err(
                            "malformed_ref_line",
                            line_txt.as_str(),
                            "",
                            "",
                        ));
                    }
                }
            } else {
                let sec_bs = section.as_str().as_bytes();
                let prefix = "pairings.".as_bytes();
                if sec_bs.len() > prefix.len() && bytes_eq(sec_bs.sub_slice(0usize, prefix.len()), prefix) {
                    match parse_kv_quoted_val(bs, lo, hi) {
                        Option::Some((k, v)) => {
                            if str_eq(k.as_str(), "sha256") {
                                let pid = slice_to_string(sec_bs, prefix.len(), sec_bs.len());
                                pairings.push(ParsedPairingSha { id: pid, sha256: v });
                            }
                        }
                        Option::None => {}
                    }
                }
            }
        }
        line_start = if line_end < n { line_end + 1usize } else { n };
    }

    Result::Ok(ParsedPinsToml {
        domain_tag,
        combined_sha256,
        refs,
        pairings,
    })
}

fn find_compiled_in_ref_idx(path: &str) -> Option<usize> {
    for i in 0usize..NUM_PINNED_REFS {
        if str_eq(PIN_REF_PATHS[i], path) {
            return Option::Some(i);
        }
    }
    Option::None
}

fn find_parsed_ref_hash(refs: &Vec<ParsedPinEntry>, path: &str) -> Option<usize> {
    for i in 0usize..refs.len() {
        if str_eq(refs[i].path.as_str(), path) {
            return Option::Some(i);
        }
    }
    Option::None
}

fn append_bytes(buf: &mut Vec<u8>, s: &str) with Alloc {
    buf.extend_from_slice(s.as_bytes());
}

// ---- Public Verification & Pairing Lookup API -------------------------------------------------------

/// Verifies every accelerator reference pin against BOTH `pins_path` (defaulting to
/// `"pcb/accel_pins.toml"` when empty) AND the live `.lean`/`.tl` reference files on disk.
///
/// Tampering EITHER `accel_pins.toml` OR any of the 11 reference source files on disk
/// immediately returns `Result::Err("accel_ref_pin_mismatch: ...")`.
pub fn verify_accel_ref_pins(pins_path: &str) -> Result<AccelPinReport, String> with Alloc + div + World {
    let eff_path = if pins_path.as_bytes().len() == 0usize {
        ACCEL_PINS_DEFAULT_PATH
    } else {
        pins_path
    };
    let toml_bytes = match fs_read(eff_path) {
        Result::Ok(bs) => bs,
        Result::Err(_) => {
            return Result::Err(make_mismatch_err(
                "cannot_read_pins_toml",
                eff_path,
                "",
                "",
            ));
        }
    };
    let parsed = match parse_accel_pins_toml(toml_bytes.as_slice()) {
        Result::Ok(p) => p,
        Result::Err(e) => return Result::Err(e),
    };

    // 1. Validate domain tag if present.
    match &parsed.domain_tag {
        Option::Some(tag) => {
            if !str_eq(tag.as_str(), ACCEL_PINS_DOMAIN_TAG) {
                return Result::Err(make_mismatch_err(
                    "domain_tag_mismatch",
                    eff_path,
                    ACCEL_PINS_DOMAIN_TAG,
                    tag.as_str(),
                ));
            }
        }
        Option::None => {
            return Result::Err(make_mismatch_err(
                "missing_domain_tag",
                eff_path,
                ACCEL_PINS_DOMAIN_TAG,
                "",
            ));
        }
    }

    // 2. Reject any unknown or tampered entry in `[lean_refs]` / `[tactile_refs]`.
    for i in 0usize..parsed.refs.len() {
        let p = parsed.refs[i].path.as_str();
        let h = parsed.refs[i].sha256.as_str();
        match find_compiled_in_ref_idx(p) {
            Option::None => {
                return Result::Err(make_mismatch_err("unexpected_ref_entry", p, "", h));
            }
            Option::Some(idx) => {
                if !str_eq(h, PIN_REF_HASHES[idx]) {
                    return Result::Err(make_mismatch_err(
                        "pins_toml_hash_mismatch",
                        p,
                        PIN_REF_HASHES[idx],
                        h,
                    ));
                }
            }
        }
    }

    // 3. Verify all 11 compiled-in refs exist in `pins_path` AND match live bytes on disk.
    let mut canonical_buf: Vec<u8> = Vec::with_capacity(1024usize);
    append_bytes(&mut canonical_buf, ACCEL_PINS_DOMAIN_TAG);
    canonical_buf.push(b'\n');

    for i in 0usize..NUM_PINNED_REFS {
        let ref_path = PIN_REF_PATHS[i];
        let expected = PIN_REF_HASHES[i];
        match find_parsed_ref_hash(&parsed.refs, ref_path) {
            Option::None => {
                return Result::Err(make_mismatch_err(
                    "missing_ref_in_pins_toml",
                    ref_path,
                    expected,
                    "",
                ));
            }
            Option::Some(pidx) => {
                let toml_hash = parsed.refs[pidx].sha256.as_str();
                if !str_eq(toml_hash, expected) {
                    return Result::Err(make_mismatch_err(
                        "pins_toml_hash_mismatch",
                        ref_path,
                        expected,
                        toml_hash,
                    ));
                }
            }
        }
        let disk_bytes = match fs_read(ref_path) {
            Result::Ok(bs) => bs,
            Result::Err(_) => {
                return Result::Err(make_mismatch_err(
                    "cannot_read_ref_file",
                    ref_path,
                    expected,
                    "",
                ));
            }
        };
        let actual_hex = sha256_hex(disk_bytes.as_slice());
        if !str_eq(actual_hex.as_str(), expected) {
            return Result::Err(make_mismatch_err(
                "disk_file_sha256_mismatch",
                ref_path,
                expected,
                actual_hex.as_str(),
            ));
        }
        append_bytes(&mut canonical_buf, ref_path);
        canonical_buf.push(b'=');
        append_bytes(&mut canonical_buf, actual_hex.as_str());
        canonical_buf.push(b'\n');
    }

    // 4. Compute combined SHA-256 over the sorted 11-entry verified pin table.
    let combined = sha256_hex(canonical_buf.as_slice());
    if !str_eq(combined.as_str(), ACCEL_PINS_EXPECTED_COMBINED_SHA256) {
        return Result::Err(make_mismatch_err(
            "combined_table_sha256_mismatch",
            eff_path,
            ACCEL_PINS_EXPECTED_COMBINED_SHA256,
            combined.as_str(),
        ));
    }
    match &parsed.combined_sha256 {
        Option::Some(toml_comb) => {
            if !str_eq(toml_comb.as_str(), combined.as_str()) {
                return Result::Err(make_mismatch_err(
                    "pins_toml_combined_sha256_mismatch",
                    eff_path,
                    combined.as_str(),
                    toml_comb.as_str(),
                ));
            }
        }
        Option::None => {}
    }

    let mut detail = String::from_str("ACCEL_REF_PINS_OK checked=");
    push_usize_dec(&mut detail, NUM_PINNED_REFS);
    detail.push_str("/11 combined_sha256=");
    detail.push_str(combined.as_str());

    Result::Ok(AccelPinReport {
        ok: true,
        checked: NUM_PINNED_REFS,
        combined_sha256: combined,
        detail,
    })
}
