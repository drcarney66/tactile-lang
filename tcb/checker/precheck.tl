//! TCB stream pre-check (`tcb/checker/precheck.tl`), executed before any kernel checker sees an
//! NDJSON stream.
//! Verifies: `lean4export 3.1.0` `meta` header; dense monotonic forward-free `in`/`il`/`ie` IDs
//! (either JSON key order), `bvar`/`proj` `<= 2^32 - 2`, zero trailing table records; `Nat` `<=`
//! 4096 bits; pinned `Init` base SHA-256 (`decl_records_count` / `ndjson_records_count`) and zero redeclared
//! base names; all `53` well-known constants by canonical `encodeConstantInfo` SHA-256; and
//! structured `{propext, Quot.sound}` axiom policy with zero unit axioms or `unsafe`/`partial`.
//! Pure L0 implementation: uses monomorphic handle-based `PrecheckHeap` scratch arenas (zero `std` `Vec`/`Alloc`).

use crate::spec::prims::{Digest256, KernelName, NameSeg, WELL_KNOWN_COUNT, WellKnown, bytes_eq, d256, digest256_eq, digest256_is_nonzero, is_allowed_axiom_name, kernel_name_eq, kname1, kname2, name_seg_eq, well_known_at, well_known_entry};

/// Maximum bit width of a decimal `natVal` literal in NDJSON (: larger values use `Radix`).
pub const MAX_NAT_LITERAL_BITS: usize = 4096;
/// Maximum decimal digits of `2^4096 - 1` (`floor(4096 * log10(2)) + 1 == 1234`).
pub const MAX_NAT_DECIMAL_DIGITS: usize = 1234;
/// Maximum `bvar` / `proj` / table index (`2^32 - 2`, blocking `2^32 - 1` `+ 1` wrap).
pub const MAX_BVAR_INDEX: u64 = 4_294_967_294;
const SEG_ANON: u8 = 0; const SEG_STR: u8 = 1; const SEG_NUM: u8 = 2; const LVL_ZERO: u8 = 0; const LVL_SUCC: u8 = 1; const LVL_MAX: u8 = 2; const LVL_IMAX: u8 = 3; const LVL_PARAM: u8 = 4;
const EX_BVAR: u8 = 1; const EX_SORT: u8 = 4; const EX_CONST: u8 = 5; const EX_APP: u8 = 6; const EX_LAM: u8 = 7; const EX_FORALL: u8 = 8; const EX_LET: u8 = 9; const EX_NAT: u8 = 10; const EX_STR: u8 = 11; const EX_PROJ: u8 = 12;
const DK_AXIOM: u8 = 0; const DK_DEF: u8 = 1; const DK_THM: u8 = 2; const DK_OPAQUE: u8 = 3; const DK_QUOT: u8 = 4; const DK_INDUCT: u8 = 5; const DK_CTOR: u8 = 6; const DK_REC: u8 = 7;
const F_NAME: u32 = 1; const F_LPS: u32 = 2; const F_TY: u32 = 4; const F_VAL: u32 = 8; const F_ALL: u32 = 16; const F_SAFE: u32 = 32; const F_HINTS: u32 = 64; const F_KIND: u32 = 128; const F_CTORS: u32 = 256; const F_NP: u32 = 512;
const F_NI: u32 = 1024; const F_NN: u32 = 2048; const F_REC: u32 = 4096; const F_REFL: u32 = 8192; const F_IND: u32 = 16384; const F_CIDX: u32 = 32768; const F_NF: u32 = 65536; const F_NMOT: u32 = 131072; const F_NMIN: u32 = 262144; const F_RULES: u32 = 524288; const F_K: u32 = 1048576;

/// L0 host scratch-arena capability for `precheck_closed_stream` (pure L0, zero `std::alloc`,
/// strictly monomorphic handle-indexed buffer operations).
pub effect PrecheckHeap {
    fn u8_new() -> u32;
    fn u8_filled(n: usize, val: u8) -> u32;
    fn u8_len(h: u32) -> usize;
    fn u8_push(h: u32, v: u8);
    fn u8_get(h: u32, i: usize) -> u8;
    fn u8_set(h: u32, i: usize, v: u8);
    fn u8_clear(h: u32);
    fn u32_new() -> u32;
    fn u32_filled(n: usize, val: u32) -> u32;
    fn u32_len(h: u32) -> usize;
    fn u32_push(h: u32, v: u32);
    fn u32_get(h: u32, i: usize) -> u32;
    fn u32_set(h: u32, i: usize, v: u32);
    fn u32_clear(h: u32);
    fn u64_new() -> u32;
    fn u64_len(h: u32) -> usize;
    fn u64_push(h: u32, v: u64);
    fn u64_get(h: u32, i: usize) -> u64;
}

/// Pinned `Init` base closure parameters from `tcb/checker/base/manifest.toml`.
/// `decl_records_count` counts NDJSON declaration records (1 per `axiom`/`def`/`thm`/`opaque`/`quot`/`inductive`),
/// matching `Replay.lean`'s `declRecords` and `supervisor.tl`'s `verified_declarations`.
pub struct PinnedBaseSpec { pub decl_records_count: u64, pub ndjson_records_count: u64, pub ndjson_sha256: Digest256 }
/// Verified pre-check summary passed to `tcb/checker/supervisor.tl`.
pub struct PrecheckSummary { pub total_records: u64, pub base_declarations: u64, pub unit_declarations: u64, pub total_declarations: u64 }
/// Specific, auditable pre-check refusal reason.
pub enum PrecheckErr {
    EmptyStream, MissingMetaHeader, UnsupportedFormatVersion { line: u64 }, SecondMetaHeader { line: u64 }, MalformedJson { line: u64 },
    UnsupportedMdata { line: u64 }, TruncatedAfterTableRecords { line: u64 }, NonMonotonicId { line: u64, expected: u64, found: u64 },
    DanglingId { line: u64, referenced: u64 }, DuplicateNameRecord { line: u64, id: u32 }, BVarIndexOverflow { line: u64, idx: u64 },
    NatLiteralInvalid { line: u64 }, NatLiteralExceeds4KBit { line: u64, digits: usize }, OmittedOrShortBase { found_records: u64, required_records: u64 },
    BaseHashMismatch { actual: Digest256 }, BaseDeclCountMismatch { expected: u64, found: u64 }, BaseNameRedeclared { line: u64, name_id: u32 },
    DuplicateDeclaration { line: u64, name_id: u32 }, UnsafeOrPartialDecl { line: u64, in_base: bool },
    UnpermittedBaseAxiom { line: u64, name_id: u32 }, UnitDeclaredAxiom { line: u64, name_id: u32 }, MissingWellKnown { wk: WellKnown }, WellKnownHashMismatch { wk: WellKnown },
}
struct ArenaName { parent: u32, kind: u8, lo: usize, hi: usize, num_val: u64, hash64: u64 }
struct ArenaLvl { kind: u8, a: u32, b: u32 }
struct ArenaExpr { kind: u8, a: u32, b: u32, c: u32, lo: usize, hi: usize, num: u64 }
struct RecRule { ctor: u32, nfields: u32, rhs: u32 }
struct DeclFields { dk: u8, name: u32, lps: u32, ty: u32, val: u32, induct: u32, all: u32, ctors: u32, rules: u32, nums: [u32; 4], b0: bool, b1: bool }
struct ScratchHandles { hash_out: u32, pair: u32, lps: u32, all: u32, ctors: u32, rules: u32 }
struct LineCur { hi: usize, pos: usize, ok: bool }

fn names_len(h: u32) -> usize with PrecheckHeap { PrecheckHeap::u64_len(h) / 5usize }
fn names_push(h: u32, n: ArenaName) with PrecheckHeap {
    PrecheckHeap::u64_push(h, ((n.parent as u64) << 8) | (n.kind as u64));
    PrecheckHeap::u64_push(h, n.lo as u64);
    PrecheckHeap::u64_push(h, n.hi as u64);
    PrecheckHeap::u64_push(h, n.num_val);
    PrecheckHeap::u64_push(h, n.hash64);
}
fn names_get(h: u32, idx: usize) -> ArenaName with PrecheckHeap {
    let base: usize = idx * 5usize;
    let w0: u64 = PrecheckHeap::u64_get(h, base);
    let lo: usize = PrecheckHeap::u64_get(h, base + 1usize) as usize;
    let hi: usize = PrecheckHeap::u64_get(h, base + 2usize) as usize;
    let num_val: u64 = PrecheckHeap::u64_get(h, base + 3usize);
    let hash64: u64 = PrecheckHeap::u64_get(h, base + 4usize);
    ArenaName { parent: u32::truncate(w0 >> 8), kind: u8::truncate(w0), lo, hi, num_val, hash64 }
}
fn lvls_len(h: u32) -> usize with PrecheckHeap { PrecheckHeap::u32_len(h) / 3usize }
fn lvls_push(h: u32, lv: ArenaLvl) with PrecheckHeap {
    PrecheckHeap::u32_push(h, lv.kind as u32);
    PrecheckHeap::u32_push(h, lv.a);
    PrecheckHeap::u32_push(h, lv.b);
}
fn lvls_get(h: u32, idx: usize) -> ArenaLvl with PrecheckHeap {
    let base: usize = idx * 3usize;
    ArenaLvl { kind: u8::truncate(PrecheckHeap::u32_get(h, base)), a: PrecheckHeap::u32_get(h, base + 1usize), b: PrecheckHeap::u32_get(h, base + 2usize) }
}
fn exprs_len(h: u32) -> usize with PrecheckHeap { PrecheckHeap::u64_len(h) / 5usize }
fn exprs_push(h: u32, e: ArenaExpr) with PrecheckHeap {
    PrecheckHeap::u64_push(h, ((e.kind as u64) << 32) | (e.a as u64));
    PrecheckHeap::u64_push(h, ((e.b as u64) << 32) | (e.c as u64));
    PrecheckHeap::u64_push(h, e.lo as u64);
    PrecheckHeap::u64_push(h, e.hi as u64);
    PrecheckHeap::u64_push(h, e.num);
}
fn exprs_get(h: u32, idx: usize) -> ArenaExpr with PrecheckHeap {
    let base: usize = idx * 5usize;
    let w0: u64 = PrecheckHeap::u64_get(h, base);
    let w1: u64 = PrecheckHeap::u64_get(h, base + 1usize);
    let lo: usize = PrecheckHeap::u64_get(h, base + 2usize) as usize;
    let hi: usize = PrecheckHeap::u64_get(h, base + 3usize) as usize;
    let num: u64 = PrecheckHeap::u64_get(h, base + 4usize);
    ArenaExpr { kind: u8::truncate(w0 >> 32), a: u32::truncate(w0), b: u32::truncate(w1 >> 32), c: u32::truncate(w1), lo, hi, num }
}
fn rules_len(h: u32) -> usize with PrecheckHeap { PrecheckHeap::u32_len(h) / 3usize }
fn rules_push(h: u32, r: RecRule) with PrecheckHeap {
    PrecheckHeap::u32_push(h, r.ctor);
    PrecheckHeap::u32_push(h, r.nfields);
    PrecheckHeap::u32_push(h, r.rhs);
}
fn rules_get(h: u32, idx: usize) -> RecRule with PrecheckHeap {
    let base: usize = idx * 3usize;
    RecRule { ctor: PrecheckHeap::u32_get(h, base), nfields: PrecheckHeap::u32_get(h, base + 1usize), rhs: PrecheckHeap::u32_get(h, base + 2usize) }
}
fn u8_buf_eq_slice(h: u32, lo: usize, hi: usize, want: &[u8]) -> bool with PrecheckHeap {
    let n: usize = PrecheckHeap::u8_len(h);
    if lo > hi || hi > n || (hi - lo) != want.len() { return false; }
    for i in 0usize..want.len() {
        if PrecheckHeap::u8_get(h, lo + i) != want[i] { return false; }
    }
    true
}
fn u8_buf_eq_range(h: u32, lo1: usize, hi1: usize, lo2: usize, hi2: usize) -> bool with PrecheckHeap {
    let n: usize = PrecheckHeap::u8_len(h);
    if lo1 > hi1 || hi1 > n || lo2 > hi2 || hi2 > n || (hi1 - lo1) != (hi2 - lo2) { return false; }
    let len: usize = hi1 - lo1;
    for i in 0usize..len {
        if PrecheckHeap::u8_get(h, lo1 + i) != PrecheckHeap::u8_get(h, lo2 + i) { return false; }
    }
    true
}

const SHA256_K: [u32; 64] = [
    0x428a2f98u32, 0x71374491u32, 0xb5c0fbcfu32, 0xe9b5dba5u32, 0x3956c25bu32, 0x59f111f1u32, 0x923f82a4u32, 0xab1c5ed5u32, 0xd807aa98u32, 0x12835b01u32, 0x243185beu32, 0x550c7dc3u32, 0x72be5d74u32, 0x80deb1feu32, 0x9bdc06a7u32, 0xc19bf174u32,
    0xe49b69c1u32, 0xefbe4786u32, 0x0fc19dc6u32, 0x240ca1ccu32, 0x2de92c6fu32, 0x4a7484aau32, 0x5cb0a9dcu32, 0x76f988dau32, 0x983e5152u32, 0xa831c66du32, 0xb00327c8u32, 0xbf597fc7u32, 0xc6e00bf3u32, 0xd5a79147u32, 0x06ca6351u32, 0x14292967u32,
    0x27b70a85u32, 0x2e1b2138u32, 0x4d2c6dfcu32, 0x53380d13u32, 0x650a7354u32, 0x766a0abbu32, 0x81c2c92eu32, 0x92722c85u32, 0xa2bfe8a1u32, 0xa81a664bu32, 0xc24b8b70u32, 0xc76c51a3u32, 0xd192e819u32, 0xd6990624u32, 0xf40e3585u32, 0x106aa070u32,
    0x19a4c116u32, 0x1e376c08u32, 0x2748774cu32, 0x34b0bcb5u32, 0x391c0cb3u32, 0x4ed8aa4au32, 0x5b9cca4fu32, 0x682e6ff3u32, 0x748f82eeu32, 0x78a5636fu32, 0x84c87814u32, 0x8cc70208u32, 0x90befffau32, 0xa4506cebu32, 0xbef9a3f7u32, 0xc67178f2u32,
];
open fn rotr32(x: u32, n: u32) -> u32 requires 0u32 < n && n < 32u32 { (x >> n) | (x << (32u32 - n)) }
fn sha256_block(st: &mut [u32; 8], blk: &[u8; 64]) {
    let mut w: [u32; 64] = [0u32; 64];
    for i in 0usize..16usize { let j: usize = i * 4usize; w[i] = ((blk[j] as u32) << 24) | ((blk[j + 1usize] as u32) << 16) | ((blk[j + 2usize] as u32) << 8) | (blk[j + 3usize] as u32); }
    for i in 16usize..64usize {
        let (s0, s1) = (rotr32(w[i - 15usize], 7u32) ^ rotr32(w[i - 15usize], 18u32) ^ (w[i - 15usize] >> 3), rotr32(w[i - 2usize], 17u32) ^ rotr32(w[i - 2usize], 19u32) ^ (w[i - 2usize] >> 10));
        w[i] = w[i - 16usize].wrapping_add(s0).wrapping_add(w[i - 7usize]).wrapping_add(s1);
    }
    let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h) = (st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7]);
    for i in 0usize..64usize {
        let t1: u32 = h.wrapping_add(rotr32(e, 6u32) ^ rotr32(e, 11u32) ^ rotr32(e, 25u32)).wrapping_add((e & f) ^ ((!e) & g)).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
        let t2: u32 = (rotr32(a, 2u32) ^ rotr32(a, 13u32) ^ rotr32(a, 22u32)).wrapping_add((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d.wrapping_add(t1); d = c; c = b; b = a; a = t1.wrapping_add(t2);
    }
    let delta: [u32; 8] = [a, b, c, d, e, f, g, h]; for k in 0usize..8usize { st[k] = st[k].wrapping_add(delta[k]); }
}
/// Self-contained FIPS 180-4 SHA-256 over `data`.
pub fn sha256_bytes(data: &[u8]) -> (dig: Digest256) ensures dig.w0 == dig.w0 {
    let mut st: [u32; 8] = [0x6a09e667u32, 0xbb67ae85u32, 0x3c6ef372u32, 0xa54ff53au32, 0x510e527fu32, 0x9b05688cu32, 0x1f83d9abu32, 0x5be0cd19u32];
    let (mut blk, mut fill, mut total_bytes) = ([0u8; 64], 0usize, 0u64);
    for i in 0usize..data.len() invariant fill < 64 { blk[fill] = data[i]; fill += 1usize; total_bytes = total_bytes.wrapping_add(1u64); if fill == 64usize { sha256_block(&mut st, &blk); blk = [0u8; 64]; fill = 0usize; } }
    blk[fill] = 0x80u8; fill += 1usize; if fill > 56usize { sha256_block(&mut st, &blk); blk = [0u8; 64]; }
    let bit_len: u64 = total_bytes.wrapping_mul(8u64);
    for k in 0usize..8usize { blk[56usize + k] = u8::truncate(bit_len >> u32::narrow((7usize - k) * 8usize)); }
    sha256_block(&mut st, &blk);
    d256(((st[0] as u64) << 32) | (st[1] as u64), ((st[2] as u64) << 32) | (st[3] as u64), ((st[4] as u64) << 32) | (st[5] as u64), ((st[6] as u64) << 32) | (st[7] as u64))
}
/// Self-contained FIPS 180-4 SHA-256 over an L0 `PrecheckHeap` byte buffer `h`.
fn sha256_u8_buf(h: u32) -> Digest256 with PrecheckHeap {
    let mut st: [u32; 8] = [0x6a09e667u32, 0xbb67ae85u32, 0x3c6ef372u32, 0xa54ff53au32, 0x510e527fu32, 0x9b05688cu32, 0x1f83d9abu32, 0x5be0cd19u32];
    let (mut blk, mut fill, mut total_bytes) = ([0u8; 64], 0usize, 0u64);
    let n: usize = PrecheckHeap::u8_len(h);
    for i in 0usize..n invariant fill < 64 {
        blk[fill] = PrecheckHeap::u8_get(h, i);
        fill += 1usize;
        total_bytes = total_bytes.wrapping_add(1u64);
        if fill == 64usize { sha256_block(&mut st, &blk); blk = [0u8; 64]; fill = 0usize; }
    }
    blk[fill] = 0x80u8; fill += 1usize; if fill > 56usize { sha256_block(&mut st, &blk); blk = [0u8; 64]; }
    let bit_len: u64 = total_bytes.wrapping_mul(8u64);
    for k in 0usize..8usize { blk[56usize + k] = u8::truncate(bit_len >> u32::narrow((7usize - k) * 8usize)); }
    sha256_block(&mut st, &blk);
    d256(((st[0] as u64) << 32) | (st[1] as u64), ((st[2] as u64) << 32) | (st[3] as u64), ((st[4] as u64) << 32) | (st[5] as u64), ((st[6] as u64) << 32) | (st[7] as u64))
}
/// Verifies canonical decimal syntax (`"0"` or `[1-9][0-9]*`) and exact `<= 2^4096 - 1` bound.
pub open(pub) fn check_nat_decimal_4kbit(digits: &[u8]) -> (res: Result<(), bool>)
    ensures (digits.len() == 0 ==> res == Err(false)) && (digits.len() > MAX_NAT_DECIMAL_DIGITS ==> (res == Err(true) || res == Err(false)))
{
    if digits.len() == 0usize || (digits.len() > 1usize && digits[0] == b'0') { return Err(false); }
    for i in 0usize..digits.len() { if digits[i] < b'0' || digits[i] > b'9' { return Err(false); } }
    if digits.len() > MAX_NAT_DECIMAL_DIGITS { return Err(true); }
    if digits.len() <= 1232usize { return Ok(()); }
    let mut limbs: [u32; 128] = [0u32; 128];
    for i in 0usize..digits.len() {
        let mut carry: u64 = (digits[i] - b'0') as u64;
        for j in 0usize..128usize { let prod: u64 = ((limbs[j] as u64) * 10u64) + carry; limbs[j] = u32::truncate(prod); carry = prod >> 32; }
        if carry != 0u64 { return Err(true); }
    }
    Ok(())
}

/// Non-canonical leading-zero `natVal` strings (`"00"`) are rejected by `check_nat_decimal_4kbit`.
pub law leading_zero_nat_literal_rejected() ensures check_nat_decimal_4kbit(b"00") == Err(false) by crush([check_nat_decimal_4kbit]);
/// Single-component escaped names (`«Quot.sound»` and `«evil.ax»`) are rejected by structured-name policy.
pub law flattened_escaped_axioms_rejected() ensures !is_allowed_axiom_name(&kname1(b"Quot.sound")) && !is_allowed_axiom_name(&kname1(b"evil.ax")) by crush([is_allowed_axiom_name, kernel_name_eq, name_seg_eq, bytes_eq, kname1, kname2]);

fn arena_name_matches(str_arena: u32, names: u32, id: u32, target: &KernelName) -> bool with PrecheckHeap {
    let nlen: usize = names_len(names);
    let (mut cur, mut rem) = (id, target.len as usize);
    if rem == 0usize || rem > 4usize || (cur as usize) >= nlen { return false; }
    while rem > 0usize invariant rem <= 4 decreases rem {
        if cur == 0u32 || (cur as usize) >= nlen { return false; }
        rem -= 1usize; let n: ArenaName = names_get(names, cur as usize);
        let ok: bool = match &target.segs[rem] { NameSeg::Str(want) => n.kind == SEG_STR && u8_buf_eq_slice(str_arena, n.lo, n.hi, *want), NameSeg::Num(want) => n.kind == SEG_NUM && n.num_val == *want };
        if !ok { return false; } cur = n.parent;
    }
    cur == 0u32
}
fn is_allowed_structured_axiom(str_arena: u32, names: u32, id: u32) -> bool with PrecheckHeap {
    arena_name_matches(str_arena, names, id, &well_known_entry(&WellKnown::Propext).kernel_name) || arena_name_matches(str_arena, names, id, &well_known_entry(&WellKnown::QuotSound).kernel_name)
}
fn arena_seg_eq(str_arena: u32, a: &ArenaName, b: &ArenaName) -> bool with PrecheckHeap {
    if a.parent != b.parent || a.kind != b.kind || a.hash64 != b.hash64 { return false; }
    if a.kind == SEG_STR { u8_buf_eq_range(str_arena, a.lo, a.hi, b.lo, b.hi) } else { a.num_val == b.num_val }
}
fn make_name_node(str_arena: u32, parent: u32, kind: u8, lo: usize, hi: usize, num_val: u64) -> ArenaName with PrecheckHeap {
    let mut h: u64 = (parent as u64).wrapping_mul(0x9e3779b97f4a7c15u64) ^ (kind as u64).wrapping_add(0xcbf29ce484222325u64);
    let slen: usize = PrecheckHeap::u8_len(str_arena);
    if kind == SEG_STR { for i in lo..hi { if i < slen { h = (h ^ (PrecheckHeap::u8_get(str_arena, i) as u64)).wrapping_mul(0x100000001b3u64); } } } else { h = (h ^ num_val).wrapping_mul(0x100000001b3u64); }
    ArenaName { parent, kind, lo, hi, num_val, hash64: h }
}
fn intern_unique_name(str_arena: u32, names: u32, tab: &mut u32, node: ArenaName, line: u64) -> Result<u32, PrecheckErr> with PrecheckHeap {
    let cur_nlen: usize = names_len(names);
    let cur_tlen: usize = PrecheckHeap::u32_len(*tab);
    if cur_nlen * 2usize >= cur_tlen {
        let (new_cap, grown) = (cur_tlen * 2usize, PrecheckHeap::u32_filled(cur_tlen * 2usize, 0u32));
        for id in 1usize..cur_nlen {
            let nd: ArenaName = names_get(names, id);
            let (mut s, mut probes, mask) = ((u32::truncate(nd.hash64) as usize) & (new_cap - 1usize), 0usize, new_cap - 1usize);
            while probes < new_cap invariant probes <= new_cap decreases new_cap - probes {
                if PrecheckHeap::u32_get(grown, s) == 0u32 { PrecheckHeap::u32_set(grown, s, u32::narrow(id)); break; }
                s = (s + 1usize) & mask; probes += 1usize;
            }
        }
        *tab = grown;
    }
    let tlen: usize = PrecheckHeap::u32_len(*tab);
    let (mask, mut slot, mut probes) = (tlen - 1usize, (u32::truncate(node.hash64) as usize) & (tlen - 1usize), 0usize);
    while probes < tlen invariant probes <= tlen decreases tlen - probes {
        let ex: u32 = PrecheckHeap::u32_get(*tab, slot);
        if ex == 0u32 { let nid: u32 = u32::narrow(cur_nlen); names_push(names, node); PrecheckHeap::u32_set(*tab, slot, nid); return Ok(nid); }
        if (ex as usize) < cur_nlen {
            let ex_node: ArenaName = names_get(names, ex as usize);
            if arena_seg_eq(str_arena, &ex_node, &node) { return Err(PrecheckErr::DuplicateNameRecord { line, id: ex }); }
        }
        slot = (slot + 1usize) & mask; probes += 1usize;
    }
    Err(PrecheckErr::MalformedJson { line })
}

fn push_u32_le(out: u32, v: u32) with PrecheckHeap { for k in 0u32..4u32 { PrecheckHeap::u8_push(out, u8::truncate(v >> (k * 8u32))); } }
fn push_u64_le(out: u32, v: u64) with PrecheckHeap { for k in 0u32..8u32 { PrecheckHeap::u8_push(out, u8::truncate(v >> (k * 8u32))); } }
fn push_bytes(out: u32, bs: &[u8]) with PrecheckHeap { push_u32_le(out, u32::narrow(bs.len())); for i in 0usize..bs.len() { PrecheckHeap::u8_push(out, bs[i]); } }
fn push_buf_range(out: u32, str_arena: u32, lo: usize, hi: usize) with PrecheckHeap {
    let len: usize = if lo <= hi { hi - lo } else { 0usize };
    push_u32_le(out, u32::narrow(len));
    for i in lo..hi { PrecheckHeap::u8_push(out, PrecheckHeap::u8_get(str_arena, i)); }
}
fn push_bool(out: u32, v: bool) with PrecheckHeap { PrecheckHeap::u8_push(out, if v { 1u8 } else { 0u8 }); }
fn enc_name(str_arena: u32, names: u32, id: u32, out: u32) with PrecheckHeap decreases id {
    let nlen: usize = names_len(names);
    if id == 0u32 || (id as usize) >= nlen { PrecheckHeap::u8_push(out, 0x00u8); return; }
    let n: ArenaName = names_get(names, id as usize);
    if n.parent >= id { PrecheckHeap::u8_push(out, 0x00u8); return; }
    PrecheckHeap::u8_push(out, if n.kind == SEG_STR { 0x01u8 } else { 0x02u8 });
    enc_name(str_arena, names, n.parent, out);
    if n.kind == SEG_STR { push_buf_range(out, str_arena, n.lo, n.hi); } else { push_u64_le(out, n.num_val); }
}
fn enc_name_vec(str_arena: u32, names: u32, ns: u32, out: u32) with PrecheckHeap {
    let len: usize = PrecheckHeap::u32_len(ns);
    push_u32_le(out, u32::narrow(len));
    for i in 0usize..len { enc_name(str_arena, names, PrecheckHeap::u32_get(ns, i), out); }
}
fn enc_level(str_arena: u32, names: u32, lvls: u32, ps: u32, id: u32, out: u32) with PrecheckHeap decreases id {
    let llen: usize = lvls_len(lvls);
    if id == 0u32 || (id as usize) >= llen { PrecheckHeap::u8_push(out, 0x00u8); return; }
    let lv: ArenaLvl = lvls_get(lvls, id as usize);
    if lv.kind == LVL_SUCC && lv.a < id { PrecheckHeap::u8_push(out, 0x01u8); enc_level(str_arena, names, lvls, ps, lv.a, out); }
    else if (lv.kind == LVL_MAX || lv.kind == LVL_IMAX) && lv.a < id && lv.b < id { PrecheckHeap::u8_push(out, if lv.kind == LVL_MAX { 0x02u8 } else { 0x03u8 }); enc_level(str_arena, names, lvls, ps, lv.a, out); enc_level(str_arena, names, lvls, ps, lv.b, out); }
    else if lv.kind == LVL_PARAM {
        let plen: usize = PrecheckHeap::u32_len(ps);
        for i in 0usize..plen { if PrecheckHeap::u32_get(ps, i) == lv.a { PrecheckHeap::u8_push(out, 0x04u8); push_u32_le(out, u32::narrow(i)); return; } }
        PrecheckHeap::u8_push(out, 0x05u8); enc_name(str_arena, names, lv.a, out);
    }
}
fn enc_expr(src: &[u8], str_arena: u32, names: u32, lvls: u32, exprs: u32, id_pool: u32, ps: u32, id: u32, out: u32) with PrecheckHeap decreases id {
    if (id as usize) >= exprs_len(exprs) { return; }
    let e: ArenaExpr = exprs_get(exprs, id as usize);
    if e.kind == EX_BVAR { PrecheckHeap::u8_push(out, 0x01u8); push_u64_le(out, e.num); }
    else if e.kind == EX_SORT { PrecheckHeap::u8_push(out, 0x04u8); enc_level(str_arena, names, lvls, ps, e.a, out); }
    else if e.kind == EX_CONST {
        PrecheckHeap::u8_push(out, 0x05u8); enc_name(str_arena, names, e.a, out); push_u32_le(out, u32::narrow(e.hi - e.lo));
        for k in e.lo..e.hi { enc_level(str_arena, names, lvls, ps, PrecheckHeap::u32_get(id_pool, k), out); }
    }
    else if (e.kind == EX_APP || e.kind == EX_LAM || e.kind == EX_FORALL) && e.a < id && e.b < id { PrecheckHeap::u8_push(out, e.kind); enc_expr(src, str_arena, names, lvls, exprs, id_pool, ps, e.a, out); enc_expr(src, str_arena, names, lvls, exprs, id_pool, ps, e.b, out); }
    else if e.kind == EX_LET && e.a < id && e.b < id && e.c < id { PrecheckHeap::u8_push(out, 0x09u8); enc_expr(src, str_arena, names, lvls, exprs, id_pool, ps, e.a, out); enc_expr(src, str_arena, names, lvls, exprs, id_pool, ps, e.b, out); enc_expr(src, str_arena, names, lvls, exprs, id_pool, ps, e.c, out); }
    else if e.kind == EX_NAT { PrecheckHeap::u8_push(out, 0x0au8); push_bytes(out, &src[e.lo..e.hi]); }
    else if e.kind == EX_STR { PrecheckHeap::u8_push(out, 0x0bu8); push_buf_range(out, str_arena, e.lo, e.hi); }
    else if e.kind == EX_PROJ && e.b < id { PrecheckHeap::u8_push(out, 0x0cu8); enc_name(str_arena, names, e.a, out); push_u64_le(out, e.num); enc_expr(src, str_arena, names, lvls, exprs, id_pool, ps, e.b, out); }
}
fn hash_decl_info(src: &[u8], str_arena: u32, names: u32, lvls: u32, exprs: u32, id_pool: u32, hash_out: u32, d: &DeclFields) -> Digest256 with PrecheckHeap {
    PrecheckHeap::u8_clear(hash_out);
    enc_name(str_arena, names, d.name, hash_out);
    push_u32_le(hash_out, u32::narrow(PrecheckHeap::u32_len(d.lps)));
    enc_expr(src, str_arena, names, lvls, exprs, id_pool, d.lps, d.ty, hash_out);
    if d.dk == DK_AXIOM { PrecheckHeap::u8_push(hash_out, 0x10u8); push_bool(hash_out, false); }
    else if d.dk == DK_DEF { PrecheckHeap::u8_push(hash_out, 0x11u8); enc_expr(src, str_arena, names, lvls, exprs, id_pool, d.lps, d.val, hash_out); PrecheckHeap::u8_push(hash_out, u8::truncate(d.nums[0])); if d.nums[0] == 2u32 { push_u32_le(hash_out, d.nums[1]); } PrecheckHeap::u8_push(hash_out, 0x01u8); }
    else if d.dk == DK_THM { PrecheckHeap::u8_push(hash_out, 0x12u8); enc_expr(src, str_arena, names, lvls, exprs, id_pool, d.lps, d.val, hash_out); }
    else if d.dk == DK_OPAQUE { PrecheckHeap::u8_push(hash_out, 0x13u8); enc_expr(src, str_arena, names, lvls, exprs, id_pool, d.lps, d.val, hash_out); push_bool(hash_out, false); }
    else if d.dk == DK_QUOT { PrecheckHeap::u8_push(hash_out, 0x14u8); PrecheckHeap::u8_push(hash_out, u8::truncate(d.nums[0])); }
    else if d.dk == DK_INDUCT { PrecheckHeap::u8_push(hash_out, 0x15u8); push_u32_le(hash_out, d.nums[0]); push_u32_le(hash_out, d.nums[1]); enc_name_vec(str_arena, names, d.all, hash_out); enc_name_vec(str_arena, names, d.ctors, hash_out); push_u32_le(hash_out, d.nums[2]); push_bool(hash_out, d.b0); push_bool(hash_out, false); push_bool(hash_out, d.b1); }
    else if d.dk == DK_CTOR { PrecheckHeap::u8_push(hash_out, 0x16u8); enc_name(str_arena, names, d.induct, hash_out); for k in 0usize..3usize { push_u32_le(hash_out, d.nums[k]); } push_bool(hash_out, false); }
    else {
        let rlen: usize = rules_len(d.rules);
        PrecheckHeap::u8_push(hash_out, 0x17u8); enc_name_vec(str_arena, names, d.all, hash_out); for k in 0usize..4usize { push_u32_le(hash_out, d.nums[k]); } push_u32_le(hash_out, u32::narrow(rlen));
        for i in 0usize..rlen { let r: RecRule = rules_get(d.rules, i); enc_name(str_arena, names, r.ctor, hash_out); push_u32_le(hash_out, r.nfields); enc_expr(src, str_arena, names, lvls, exprs, id_pool, d.lps, r.rhs, hash_out); }
        push_bool(hash_out, d.b0); push_bool(hash_out, false);
    }
    sha256_u8_buf(hash_out)
}

fn ws(src: &[u8], c: &mut LineCur) { while c.pos < c.hi && (src[c.pos] == b' ' || src[c.pos] == b'\t' || src[c.pos] == b'\r') invariant c.pos <= c.hi decreases c.hi - c.pos { c.pos += 1usize; } }
fn peek_b(src: &[u8], c: &mut LineCur) -> u8 { ws(src, c); if c.pos < c.hi && c.pos < src.len() { src[c.pos] } else { 0u8 } }
fn expect_b(src: &[u8], c: &mut LineCur, want: u8) { ws(src, c); if c.pos < c.hi && c.pos < src.len() && src[c.pos] == want { c.pos += 1usize; } else { c.ok = false; } }
fn mark_bit(seen: &mut u32, bit: u32) -> bool { if (*seen & bit) != 0u32 { false } else { *seen |= bit; true } }
fn hex4(src: &[u8], p: usize, hi: usize) -> Option<u32> {
    if hi < p || hi - p < 4usize || hi > src.len() { return None; }
    let mut acc: u32 = 0u32;
    for k in 0usize..4usize { let b: u8 = src[p + k]; let v: u32 = if b'0' <= b && b <= b'9' { (b - b'0') as u32 } else if b'a' <= b && b <= b'f' { ((b - b'a') + 10u8) as u32 } else if b'A' <= b && b <= b'F' { ((b - b'A') + 10u8) as u32 } else { return None; }; acc = (acc << 4) | v; }
    Some(acc)
}
fn push_utf8(out: u32, cp: u32) with PrecheckHeap {
    if cp <= 0x7fu32 { PrecheckHeap::u8_push(out, u8::truncate(cp)); } else if cp <= 0x7ffu32 { PrecheckHeap::u8_push(out, u8::truncate(0xc0u32 | (cp >> 6))); PrecheckHeap::u8_push(out, u8::truncate(0x80u32 | (cp & 0x3fu32))); }
    else if cp <= 0xffffu32 { PrecheckHeap::u8_push(out, u8::truncate(0xe0u32 | (cp >> 12))); PrecheckHeap::u8_push(out, u8::truncate(0x80u32 | ((cp >> 6) & 0x3fu32))); PrecheckHeap::u8_push(out, u8::truncate(0x80u32 | (cp & 0x3fu32))); }
    else { PrecheckHeap::u8_push(out, u8::truncate(0xf0u32 | (cp >> 18))); PrecheckHeap::u8_push(out, u8::truncate(0x80u32 | ((cp >> 12) & 0x3fu32))); PrecheckHeap::u8_push(out, u8::truncate(0x80u32 | ((cp >> 6) & 0x3fu32))); PrecheckHeap::u8_push(out, u8::truncate(0x80u32 | (cp & 0x3fu32))); }
}
fn read_str_span(src: &[u8], c: &mut LineCur) -> (usize, usize) {
    expect_b(src, c, b'"'); if !c.ok { return (0usize, 0usize); }
    let start: usize = c.pos;
    while c.pos < c.hi && c.pos < src.len() && src[c.pos] != b'"' invariant start <= c.pos && c.pos <= c.hi decreases c.hi - c.pos {
        if src[c.pos] == b'\\' { c.pos += 1usize; if c.pos >= c.hi { c.ok = false; return (0usize, 0usize); } }
        if src[c.pos] < 0x20u8 { c.ok = false; return (0usize, 0usize); } c.pos += 1usize;
    }
    let end: usize = c.pos; expect_b(src, c, b'"'); (start, end)
}
fn decode_json_str(src: &[u8], c: &mut LineCur, str_arena: u32) -> (usize, usize) with PrecheckHeap {
    let (lo, hi) = read_str_span(src, c); if !c.ok || lo > hi || hi > src.len() { c.ok = false; return (0usize, 0usize); }
    let (out_lo, mut i) = (PrecheckHeap::u8_len(str_arena), lo);
    while i < hi invariant lo <= i && i <= hi decreases hi - i {
        let b: u8 = src[i]; i += 1usize;
        if b != b'\\' { PrecheckHeap::u8_push(str_arena, b); } else if i >= hi { c.ok = false; return (0usize, 0usize); }
        else {
            let esc: u8 = src[i]; i += 1usize;
            if esc == b'"' || esc == b'\\' || esc == b'/' { PrecheckHeap::u8_push(str_arena, esc); }
            else if esc == b'b' { PrecheckHeap::u8_push(str_arena, 0x08u8); } else if esc == b'f' { PrecheckHeap::u8_push(str_arena, 0x0cu8); } else if esc == b'n' { PrecheckHeap::u8_push(str_arena, 0x0au8); } else if esc == b'r' { PrecheckHeap::u8_push(str_arena, 0x0du8); } else if esc == b't' { PrecheckHeap::u8_push(str_arena, 0x09u8); }
            else if esc == b'u' {
                let Some(u0) = hex4(src, i, hi) else { c.ok = false; return (0usize, 0usize); }; i += 4usize; let mut cp: u32 = u0;
                if 0xd800u32 <= u0 && u0 <= 0xdbffu32 {
                    if hi - i < 6usize || src[i] != b'\\' || src[i + 1usize] != b'u' { c.ok = false; return (0usize, 0usize); }
                    let Some(u1) = hex4(src, i + 2usize, hi) else { c.ok = false; return (0usize, 0usize); };
                    if u1 < 0xdc00u32 || u1 > 0xdfffu32 { c.ok = false; return (0usize, 0usize); }
                    i += 6usize; cp = 0x10000u32 + ((u0 - 0xd800u32) << 10) + (u1 - 0xdc00u32);
                } else if 0xdc00u32 <= u0 && u0 <= 0xdfffu32 { c.ok = false; return (0usize, 0usize); }
                push_utf8(str_arena, cp);
            } else { c.ok = false; return (0usize, 0usize); }
        }
    }
    (out_lo, PrecheckHeap::u8_len(str_arena))
}
fn read_u64_json(src: &[u8], c: &mut LineCur) -> u64 {
    ws(src, c); if c.pos >= c.hi || c.pos >= src.len() || src[c.pos] < b'0' || src[c.pos] > b'9' { c.ok = false; return 0u64; }
    let (first, mut acc) = (c.pos, 0u64);
    while c.pos < c.hi && c.pos < src.len() && b'0' <= src[c.pos] && src[c.pos] <= b'9' invariant first <= c.pos && c.pos <= c.hi decreases c.hi - c.pos {
        let d: u64 = (src[c.pos] - b'0') as u64; if acc > (0xffff_ffff_ffff_ffffu64 - d) / 10u64 { c.ok = false; return 0u64; } acc = (acc * 10u64) + d; c.pos += 1usize;
    }
    if c.pos - first > 1usize && src[first] == b'0' { c.ok = false; } acc
}
fn read_u32_json(src: &[u8], c: &mut LineCur) -> u32 { let v: u64 = read_u64_json(src, c); if v > 0xffff_ffffu64 { c.ok = false; 0u32 } else { u32::narrow(v) } }
fn read_bool_json(src: &[u8], c: &mut LineCur) -> bool {
    ws(src, c); if c.pos <= c.hi && c.hi <= src.len() && c.hi - c.pos >= 4usize && bytes_eq(&src[c.pos..c.pos + 4usize], b"true") { c.pos += 4usize; true }
    else if c.pos <= c.hi && c.hi <= src.len() && c.hi - c.pos >= 5usize && bytes_eq(&src[c.pos..c.pos + 5usize], b"false") { c.pos += 5usize; false } else { c.ok = false; false }
}
fn skip_json_val(src: &[u8], c: &mut LineCur, rem_nest: usize) decreases rem_nest {
    if rem_nest == 0usize { c.ok = false; return; } let b: u8 = peek_b(src, c);
    if b == b'"' { let _ = read_str_span(src, c); }
    else if b == b'{' || b == b'[' {
        let (close, mut first) = (if b == b'{' { b'}' } else { b']' }, true); expect_b(src, c, b);
        while c.ok && c.pos < c.hi && peek_b(src, c) != close invariant c.pos <= c.hi decreases c.hi - c.pos {
            let before: usize = c.pos; if !first { expect_b(src, c, b','); } first = false; if b == b'{' { let _ = read_str_span(src, c); expect_b(src, c, b':'); }
            skip_json_val(src, c, rem_nest - 1usize); if c.pos <= before { c.ok = false; break; }
        }
        expect_b(src, c, close);
    } else if b == b't' || b == b'f' { let _ = read_bool_json(src, c); }
    else if b == b'n' && c.pos <= c.hi && c.hi <= src.len() && c.hi - c.pos >= 4usize && bytes_eq(&src[c.pos..c.pos + 4usize], b"null") { c.pos += 4usize; } else { let _ = read_u64_json(src, c); }
}
fn next_obj_key(src: &[u8], c: &mut LineCur, first: &mut bool, line: u64) -> Result<(usize, usize), PrecheckErr> {
    if !*first { expect_b(src, c, b','); } *first = false; let (lo, hi) = read_str_span(src, c); expect_b(src, c, b':');
    if !c.ok || lo > hi || hi > src.len() { Err(PrecheckErr::MalformedJson { line }) } else { Ok((lo, hi)) }
}
fn read_ref_id(src: &[u8], c: &mut LineCur, bound: usize, non_zero: bool, line: u64) -> Result<u32, PrecheckErr> {
    let id: u64 = read_u64_json(src, c); if !c.ok { Err(PrecheckErr::MalformedJson { line }) } else if id >= (bound as u64) || (non_zero && id == 0u64) { Err(PrecheckErr::DanglingId { line, referenced: id }) } else { Ok(u32::narrow(id)) }
}
fn read_id_vec(src: &[u8], c: &mut LineCur, bound: usize, non_zero: bool, nodup: bool, out: u32, line: u64) -> Result<(), PrecheckErr> with PrecheckHeap {
    expect_b(src, c, b'['); let (base_len, mut first) = (PrecheckHeap::u32_len(out), true);
    while c.ok && c.pos < c.hi && peek_b(src, c) != b']' invariant c.pos <= c.hi decreases c.hi - c.pos {
        let before: usize = c.pos; if !first { expect_b(src, c, b','); } first = false; let id: u32 = read_ref_id(src, c, bound, non_zero, line)?;
        if nodup {
            let cur_len: usize = PrecheckHeap::u32_len(out);
            for k in base_len..cur_len { if PrecheckHeap::u32_get(out, k) == id { return Err(PrecheckErr::MalformedJson { line }); } }
        }
        PrecheckHeap::u32_push(out, id); if c.pos <= before { return Err(PrecheckErr::MalformedJson { line }); }
    }
    expect_b(src, c, b']'); if !c.ok { Err(PrecheckErr::MalformedJson { line }) } else { Ok(()) }
}
fn parse_meta_obj(src: &[u8], c: &mut LineCur) -> Result<(), PrecheckErr> {
    expect_b(src, c, b'{'); let (mut seen, mut first) = (0u32, true);
    while c.ok && c.pos < c.hi && peek_b(src, c) != b'}' invariant c.pos <= c.hi decreases c.hi - c.pos {
        let before: usize = c.pos; let (k_lo, k_hi) = next_obj_key(src, c, &mut first, 1u64)?; let k: &[u8] = &src[k_lo..k_hi];
        if bytes_eq(k, b"format") && mark_bit(&mut seen, 1u32) {
            expect_b(src, c, b'{'); let mut ff: bool = true; let (fk_lo, fk_hi) = next_obj_key(src, c, &mut ff, 1u64)?; let (v_lo, v_hi) = read_str_span(src, c); expect_b(src, c, b'}');
            if !c.ok || !bytes_eq(&src[fk_lo..fk_hi], b"version") { return Err(PrecheckErr::MalformedJson { line: 1u64 }); }
            if !bytes_eq(&src[v_lo..v_hi], b"3.1.0") { return Err(PrecheckErr::UnsupportedFormatVersion { line: 1u64 }); }
        } else if (bytes_eq(k, b"exporter") && mark_bit(&mut seen, 2u32)) || (bytes_eq(k, b"lean") && mark_bit(&mut seen, 4u32)) {
            if peek_b(src, c) != b'{' { return Err(PrecheckErr::MalformedJson { line: 1u64 }); } skip_json_val(src, c, 4usize);
        } else { return Err(PrecheckErr::MalformedJson { line: 1u64 }); }
        if c.pos <= before { return Err(PrecheckErr::MalformedJson { line: 1u64 }); }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 7u32 { Err(PrecheckErr::MalformedJson { line: 1u64 }) } else { Ok(()) }
}
fn parse_in_variant(src: &[u8], c: &mut LineCur, vtag: &[u8], str_arena: u32, names: u32, name_tab: &mut u32, line: u64) -> Result<(), PrecheckErr> with PrecheckHeap {
    let (is_str, is_num) = (bytes_eq(vtag, b"str"), bytes_eq(vtag, b"num")); if !is_str && !is_num { return Err(PrecheckErr::MalformedJson { line }); }
    let nbound: usize = names_len(names);
    expect_b(src, c, b'{'); let (mut pre, mut s_lo, mut s_hi, mut num_v, mut seen, mut first) = (0u32, 0usize, 0usize, 0u64, 0u32, true);
    while c.ok && c.pos < c.hi && peek_b(src, c) != b'}' invariant c.pos <= c.hi decreases c.hi - c.pos {
        let before: usize = c.pos; let (fk_lo, fk_hi) = next_obj_key(src, c, &mut first, line)?; let fk: &[u8] = &src[fk_lo..fk_hi];
        if bytes_eq(fk, b"pre") && mark_bit(&mut seen, 1u32) { pre = read_ref_id(src, c, nbound, false, line)?; }
        else if is_str && bytes_eq(fk, b"str") && mark_bit(&mut seen, 2u32) { let sp = decode_json_str(src, c, str_arena); s_lo = sp.0; s_hi = sp.1; }
        else if is_num && bytes_eq(fk, b"i") && mark_bit(&mut seen, 2u32) { num_v = read_u64_json(src, c); } else { c.ok = false; break; }
        if c.pos <= before { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 3u32 { return Err(PrecheckErr::MalformedJson { line }); }
    let node: ArenaName = make_name_node(str_arena, pre, if is_str { SEG_STR } else { SEG_NUM }, s_lo, s_hi, num_v);
    let _ = intern_unique_name(str_arena, names, name_tab, node, line)?; Ok(())
}
fn parse_il_variant(src: &[u8], c: &mut LineCur, vtag: &[u8], name_bound: usize, lvls: u32, pair_buf: u32, line: u64) -> Result<(), PrecheckErr> with PrecheckHeap {
    let lbound: usize = lvls_len(lvls);
    let lv: ArenaLvl = if bytes_eq(vtag, b"succ") { ArenaLvl { kind: LVL_SUCC, a: read_ref_id(src, c, lbound, false, line)?, b: 0u32 } }
    else if bytes_eq(vtag, b"param") { ArenaLvl { kind: LVL_PARAM, a: read_ref_id(src, c, name_bound, true, line)?, b: 0u32 } }
    else if bytes_eq(vtag, b"max") || bytes_eq(vtag, b"imax") {
        PrecheckHeap::u32_clear(pair_buf);
        read_id_vec(src, c, lbound, false, false, pair_buf, line)?;
        if PrecheckHeap::u32_len(pair_buf) != 2usize { return Err(PrecheckErr::MalformedJson { line }); }
        ArenaLvl { kind: if bytes_eq(vtag, b"max") { LVL_MAX } else { LVL_IMAX }, a: PrecheckHeap::u32_get(pair_buf, 0usize), b: PrecheckHeap::u32_get(pair_buf, 1usize) }
    } else { return Err(PrecheckErr::MalformedJson { line }); };
    lvls_push(lvls, lv); Ok(())
}
fn parse_ie_variant(src: &[u8], c: &mut LineCur, vtag: &[u8], str_arena: u32, name_bound: usize, lvl_bound: usize, exprs: u32, id_pool: u32, line: u64) -> Result<(), PrecheckErr> with PrecheckHeap {
    if bytes_eq(vtag, b"mdata") { return Err(PrecheckErr::UnsupportedMdata { line }); }
    if bytes_eq(vtag, b"bvar") {
        let bv: u64 = read_u64_json(src, c); if !c.ok { return Err(PrecheckErr::MalformedJson { line }); } if bv > MAX_BVAR_INDEX { return Err(PrecheckErr::BVarIndexOverflow { line, idx: bv }); }
        exprs_push(exprs, ArenaExpr { kind: EX_BVAR, a: 0u32, b: 0u32, c: 0u32, lo: 0usize, hi: 0usize, num: bv }); return Ok(());
    }
    if bytes_eq(vtag, b"sort") { exprs_push(exprs, ArenaExpr { kind: EX_SORT, a: read_ref_id(src, c, lvl_bound, false, line)?, b: 0u32, c: 0u32, lo: 0usize, hi: 0usize, num: 0u64 }); return Ok(()); }
    if bytes_eq(vtag, b"natVal") {
        let (d_lo, d_hi) = read_str_span(src, c); if !c.ok || d_lo > d_hi || d_hi > src.len() { return Err(PrecheckErr::MalformedJson { line }); }
        match check_nat_decimal_4kbit(&src[d_lo..d_hi]) { Ok(()) => {} Err(false) => return Err(PrecheckErr::NatLiteralInvalid { line }), Err(true) => return Err(PrecheckErr::NatLiteralExceeds4KBit { line, digits: d_hi - d_lo }) }
        exprs_push(exprs, ArenaExpr { kind: EX_NAT, a: 0u32, b: 0u32, c: 0u32, lo: d_lo, hi: d_hi, num: 0u64 }); return Ok(());
    }
    if bytes_eq(vtag, b"strVal") { let (s_lo, s_hi) = decode_json_str(src, c, str_arena); if !c.ok { return Err(PrecheckErr::MalformedJson { line }); } exprs_push(exprs, ArenaExpr { kind: EX_STR, a: 0u32, b: 0u32, c: 0u32, lo: s_lo, hi: s_hi, num: 0u64 }); return Ok(()); }
    let (ek, want): (u8, u32) = if bytes_eq(vtag, b"const") { (EX_CONST, 3u32) } else if bytes_eq(vtag, b"app") { (EX_APP, 3u32) } else if bytes_eq(vtag, b"lam") { (EX_LAM, 15u32) } else if bytes_eq(vtag, b"forallE") { (EX_FORALL, 15u32) } else if bytes_eq(vtag, b"letE") { (EX_LET, 31u32) } else if bytes_eq(vtag, b"proj") { (EX_PROJ, 7u32) } else { return Err(PrecheckErr::MalformedJson { line }); };
    let ebound: usize = exprs_len(exprs);
    expect_b(src, c, b'{'); let (mut a, mut b, mut cv, mut p_lo, mut p_hi, mut num, mut seen, mut first) = (0u32, 0u32, 0u32, 0usize, 0usize, 0u64, 0u32, true);
    while c.ok && c.pos < c.hi && peek_b(src, c) != b'}' invariant c.pos <= c.hi decreases c.hi - c.pos {
        let before: usize = c.pos; let (fk_lo, fk_hi) = next_obj_key(src, c, &mut first, line)?; let fk: &[u8] = &src[fk_lo..fk_hi];
        if (ek == EX_CONST && bytes_eq(fk, b"name")) || (ek == EX_PROJ && bytes_eq(fk, b"typeName")) { if !mark_bit(&mut seen, 1u32) { c.ok = false; break; } a = read_ref_id(src, c, name_bound, true, line)?; }
        else if ek == EX_CONST && bytes_eq(fk, b"us") && mark_bit(&mut seen, 2u32) { p_lo = PrecheckHeap::u32_len(id_pool); read_id_vec(src, c, lvl_bound, false, false, id_pool, line)?; p_hi = PrecheckHeap::u32_len(id_pool); }
        else if ek == EX_APP && bytes_eq(fk, b"fn") && mark_bit(&mut seen, 1u32) { a = read_ref_id(src, c, ebound, false, line)?; }
        else if ek == EX_APP && bytes_eq(fk, b"arg") && mark_bit(&mut seen, 2u32) { b = read_ref_id(src, c, ebound, false, line)?; }
        else if (ek == EX_LAM || ek == EX_FORALL || ek == EX_LET) && bytes_eq(fk, b"name") && mark_bit(&mut seen, 1u32) { let _ = read_ref_id(src, c, name_bound, false, line)?; }
        else if (ek == EX_LAM || ek == EX_FORALL || ek == EX_LET) && bytes_eq(fk, b"type") && mark_bit(&mut seen, 2u32) { a = read_ref_id(src, c, ebound, false, line)?; }
        else if ((ek == EX_LAM || ek == EX_FORALL) && bytes_eq(fk, b"body")) || (ek == EX_LET && bytes_eq(fk, b"value")) || (ek == EX_PROJ && bytes_eq(fk, b"struct")) { if !mark_bit(&mut seen, 4u32) { c.ok = false; break; } b = read_ref_id(src, c, ebound, false, line)?; }
        else if (ek == EX_LAM || ek == EX_FORALL) && bytes_eq(fk, b"binderInfo") && mark_bit(&mut seen, 8u32) { let (bi_lo, bi_hi) = read_str_span(src, c); let bi: &[u8] = &src[bi_lo..bi_hi]; if !bytes_eq(bi, b"default") && !bytes_eq(bi, b"implicit") && !bytes_eq(bi, b"strictImplicit") && !bytes_eq(bi, b"instImplicit") { c.ok = false; break; } }
        else if ek == EX_LET && bytes_eq(fk, b"body") && mark_bit(&mut seen, 8u32) { cv = read_ref_id(src, c, ebound, false, line)?; }
        else if ek == EX_LET && bytes_eq(fk, b"nondep") && mark_bit(&mut seen, 16u32) { let _ = read_bool_json(src, c); }
        else if ek == EX_PROJ && bytes_eq(fk, b"idx") && mark_bit(&mut seen, 2u32) { num = read_u64_json(src, c); if c.ok && num > MAX_BVAR_INDEX { return Err(PrecheckErr::BVarIndexOverflow { line, idx: num }); } } else { c.ok = false; break; }
        if c.pos <= before { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != want { return Err(PrecheckErr::MalformedJson { line }); }
    exprs_push(exprs, ArenaExpr { kind: ek, a, b, c: cv, lo: p_lo, hi: p_hi, num }); Ok(())
}
fn parse_rules(src: &[u8], c: &mut LineCur, name_bound: usize, expr_bound: usize, rules: u32, line: u64) -> Result<(), PrecheckErr> with PrecheckHeap {
    expect_b(src, c, b'['); let mut first: bool = true;
    while c.ok && c.pos < c.hi && peek_b(src, c) != b']' invariant c.pos <= c.hi decreases c.hi - c.pos {
        let before: usize = c.pos; if !first { expect_b(src, c, b','); } first = false; expect_b(src, c, b'{'); let (mut ctor, mut nf, mut rhs, mut seen, mut rf) = (0u32, 0u32, 0u32, 0u32, true);
        while c.ok && c.pos < c.hi && peek_b(src, c) != b'}' invariant c.pos <= c.hi decreases c.hi - c.pos {
            let rb: usize = c.pos; let (fk_lo, fk_hi) = next_obj_key(src, c, &mut rf, line)?; let fk: &[u8] = &src[fk_lo..fk_hi];
            if bytes_eq(fk, b"ctor") && mark_bit(&mut seen, 1u32) { ctor = read_ref_id(src, c, name_bound, true, line)?; } else if bytes_eq(fk, b"nfields") && mark_bit(&mut seen, 2u32) { nf = read_u32_json(src, c); } else if bytes_eq(fk, b"rhs") && mark_bit(&mut seen, 4u32) { rhs = read_ref_id(src, c, expr_bound, false, line)?; } else { c.ok = false; break; }
            if c.pos <= rb { c.ok = false; break; }
        }
        expect_b(src, c, b'}'); if !c.ok || seen != 7u32 || c.pos <= before { return Err(PrecheckErr::MalformedJson { line }); } rules_push(rules, RecRule { ctor, nfields: nf, rhs });
    }
    expect_b(src, c, b']'); if !c.ok { Err(PrecheckErr::MalformedJson { line }) } else { Ok(()) }
}
fn decl_u32_slot(dk: u8, fk: &[u8]) -> (u32, usize) {
    if dk == DK_CTOR && bytes_eq(fk, b"cidx") { (F_CIDX, 0usize) } else if bytes_eq(fk, b"numParams") && (dk == DK_INDUCT || dk == DK_REC) { (F_NP, 0usize) }
    else if bytes_eq(fk, b"numParams") && dk == DK_CTOR { (F_NP, 1usize) } else if bytes_eq(fk, b"numIndices") && (dk == DK_INDUCT || dk == DK_REC) { (F_NI, 1usize) }
    else if (bytes_eq(fk, b"numFields") && dk == DK_CTOR) || (bytes_eq(fk, b"numNested") && dk == DK_INDUCT) || (bytes_eq(fk, b"numMotives") && dk == DK_REC) { (if dk == DK_CTOR { F_NF } else if dk == DK_INDUCT { F_NN } else { F_NMOT }, 2usize) }
    else if bytes_eq(fk, b"numMinors") && dk == DK_REC { (F_NMIN, 3usize) } else { (0u32, 0usize) }
}
fn parse_decl_obj(src: &[u8], c: &mut LineCur, dk: u8, name_bound: usize, expr_bound: usize, scratch: &ScratchHandles, in_base: bool, line: u64) -> Result<DeclFields, PrecheckErr> with PrecheckHeap {
    let want: u32 = if dk == DK_AXIOM { F_SAFE | F_LPS | F_NAME | F_TY } else if dk == DK_DEF { F_ALL | F_HINTS | F_LPS | F_NAME | F_SAFE | F_TY | F_VAL } else if dk == DK_THM { F_ALL | F_LPS | F_NAME | F_TY | F_VAL } else if dk == DK_OPAQUE { F_ALL | F_SAFE | F_LPS | F_NAME | F_TY | F_VAL } else if dk == DK_QUOT { F_KIND | F_LPS | F_NAME | F_TY } else if dk == DK_INDUCT { F_ALL | F_CTORS | F_REC | F_REFL | F_SAFE | F_LPS | F_NAME | F_NI | F_NN | F_NP | F_TY } else if dk == DK_CTOR { F_CIDX | F_IND | F_SAFE | F_LPS | F_NAME | F_NF | F_NP | F_TY } else { F_ALL | F_SAFE | F_K | F_LPS | F_NAME | F_NI | F_NMIN | F_NMOT | F_NP | F_RULES | F_TY };
    PrecheckHeap::u32_clear(scratch.lps);
    PrecheckHeap::u32_clear(scratch.all);
    PrecheckHeap::u32_clear(scratch.ctors);
    PrecheckHeap::u32_clear(scratch.rules);
    let mut d: DeclFields = DeclFields { dk, name: 0u32, lps: scratch.lps, ty: 0u32, val: 0u32, induct: 0u32, all: scratch.all, ctors: scratch.ctors, rules: scratch.rules, nums: [0u32; 4], b0: false, b1: false };
    expect_b(src, c, b'{'); let (mut seen, mut first) = (0u32, true);
    while c.ok && c.pos < c.hi && peek_b(src, c) != b'}' invariant c.pos <= c.hi decreases c.hi - c.pos {
        let before: usize = c.pos; let (fk_lo, fk_hi) = next_obj_key(src, c, &mut first, line)?; let fk: &[u8] = &src[fk_lo..fk_hi]; let (ub, ui) = decl_u32_slot(dk, fk);
        if ub != 0u32 && mark_bit(&mut seen, ub) { d.nums[ui] = read_u32_json(src, c); }
        else if bytes_eq(fk, b"name") && mark_bit(&mut seen, F_NAME) { d.name = read_ref_id(src, c, name_bound, true, line)?; }
        else if bytes_eq(fk, b"levelParams") && mark_bit(&mut seen, F_LPS) { read_id_vec(src, c, name_bound, true, true, d.lps, line)?; }
        else if bytes_eq(fk, b"type") && mark_bit(&mut seen, F_TY) { d.ty = read_ref_id(src, c, expr_bound, false, line)?; }
        else if bytes_eq(fk, b"value") && (want & F_VAL) != 0u32 && mark_bit(&mut seen, F_VAL) { d.val = read_ref_id(src, c, expr_bound, false, line)?; }
        else if bytes_eq(fk, b"all") && (want & F_ALL) != 0u32 && mark_bit(&mut seen, F_ALL) { read_id_vec(src, c, name_bound, true, false, d.all, line)?; }
        else if bytes_eq(fk, b"ctors") && dk == DK_INDUCT && mark_bit(&mut seen, F_CTORS) { read_id_vec(src, c, name_bound, true, false, d.ctors, line)?; }
        else if bytes_eq(fk, b"induct") && dk == DK_CTOR && mark_bit(&mut seen, F_IND) { d.induct = read_ref_id(src, c, name_bound, true, line)?; }
        else if bytes_eq(fk, b"isUnsafe") && dk != DK_DEF && (want & F_SAFE) != 0u32 && mark_bit(&mut seen, F_SAFE) { if read_bool_json(src, c) && c.ok { return Err(PrecheckErr::UnsafeOrPartialDecl { line, in_base }); } }
        else if bytes_eq(fk, b"safety") && dk == DK_DEF && mark_bit(&mut seen, F_SAFE) {
            let (s_lo, s_hi) = read_str_span(src, c); if !c.ok { return Err(PrecheckErr::MalformedJson { line }); }
            if bytes_eq(&src[s_lo..s_hi], b"unsafe") || bytes_eq(&src[s_lo..s_hi], b"partial") { return Err(PrecheckErr::UnsafeOrPartialDecl { line, in_base }); }
            if !bytes_eq(&src[s_lo..s_hi], b"safe") { return Err(PrecheckErr::MalformedJson { line }); }
        } else if bytes_eq(fk, b"hints") && dk == DK_DEF && mark_bit(&mut seen, F_HINTS) {
            if peek_b(src, c) == b'"' { let (h_lo, h_hi) = read_str_span(src, c); if bytes_eq(&src[h_lo..h_hi], b"opaque") { d.nums[0] = 0u32; } else if bytes_eq(&src[h_lo..h_hi], b"abbrev") { d.nums[0] = 1u32; } else { c.ok = false; break; } }
            else { expect_b(src, c, b'{'); let mut hf: bool = true; let (hk_lo, hk_hi) = next_obj_key(src, c, &mut hf, line)?; if !bytes_eq(&src[hk_lo..hk_hi], b"regular") { c.ok = false; break; } d.nums[0] = 2u32; d.nums[1] = read_u32_json(src, c); expect_b(src, c, b'}'); }
        } else if bytes_eq(fk, b"kind") && dk == DK_QUOT && mark_bit(&mut seen, F_KIND) {
            let (qk_lo, qk_hi) = read_str_span(src, c); let qk: &[u8] = &src[qk_lo..qk_hi];
            if bytes_eq(qk, b"type") { d.nums[0] = 0u32; } else if bytes_eq(qk, b"ctor") { d.nums[0] = 1u32; } else if bytes_eq(qk, b"lift") { d.nums[0] = 2u32; } else if bytes_eq(qk, b"ind") { d.nums[0] = 3u32; } else { c.ok = false; break; }
        } else if (dk == DK_INDUCT && bytes_eq(fk, b"isRec") && mark_bit(&mut seen, F_REC)) || (dk == DK_REC && bytes_eq(fk, b"k") && mark_bit(&mut seen, F_K)) { d.b0 = read_bool_json(src, c); }
        else if dk == DK_INDUCT && bytes_eq(fk, b"isReflexive") && mark_bit(&mut seen, F_REFL) { d.b1 = read_bool_json(src, c); }
        else if dk == DK_REC && bytes_eq(fk, b"rules") && mark_bit(&mut seen, F_RULES) { parse_rules(src, c, name_bound, expr_bound, d.rules, line)?; } else { c.ok = false; break; }
        if c.pos <= before { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != want { Err(PrecheckErr::MalformedJson { line }) } else { Ok(d) }
}
fn record_and_verify_decl(src: &[u8], str_arena: u32, names: u32, lvls: u32, exprs: u32, id_pool: u32, hash_out: u32, base_decls: u32, unit_decls: u32, wk_seen: u32, d: &DeclFields, in_base: bool, line: u64) -> Result<(), PrecheckErr> with PrecheckHeap {
    let nid: usize = d.name as usize; if d.name == 0u32 || nid >= names_len(names) { return Err(PrecheckErr::DanglingId { line, referenced: d.name as u64 }); }
    let target: usize = nid + 1usize;
    while PrecheckHeap::u8_len(base_decls) < target decreases target - PrecheckHeap::u8_len(base_decls) { PrecheckHeap::u8_push(base_decls, 0u8); }
    while PrecheckHeap::u8_len(unit_decls) < target decreases target - PrecheckHeap::u8_len(unit_decls) { PrecheckHeap::u8_push(unit_decls, 0u8); }
    if PrecheckHeap::u8_get(base_decls, nid) != 0u8 { return if in_base { Err(PrecheckErr::DuplicateDeclaration { line, name_id: d.name }) } else { Err(PrecheckErr::BaseNameRedeclared { line, name_id: d.name }) }; }
    if PrecheckHeap::u8_get(unit_decls, nid) != 0u8 { return Err(PrecheckErr::DuplicateDeclaration { line, name_id: d.name }); }
    if in_base { PrecheckHeap::u8_set(base_decls, nid, 1u8); } else { PrecheckHeap::u8_set(unit_decls, nid, 1u8); }
    for idx in 0usize..WELL_KNOWN_COUNT {
        let wk: WellKnown = well_known_at(idx); let entry = well_known_entry(&wk);
        if arena_name_matches(str_arena, names, d.name, &entry.kernel_name) {
            let actual: Digest256 = hash_decl_info(src, str_arena, names, lvls, exprs, id_pool, hash_out, d);
            if !digest256_eq(&actual, &entry.def_hash) { return Err(PrecheckErr::WellKnownHashMismatch { wk }); }
            if in_base && idx < PrecheckHeap::u8_len(wk_seen) { PrecheckHeap::u8_set(wk_seen, idx, 1u8); }
        }
    }
    Ok(())
}

/// Validates an entire closed `lean4export 3.1.0` NDJSON stream (pinned `Init` base + unit closure)
/// before handing it to `lean-gen`, `tl-replay`, or `nanoda_bin`.
pub fn precheck_closed_stream(src: &[u8], base: &PinnedBaseSpec) -> (res: Result<PrecheckSummary, PrecheckErr>) with PrecheckHeap
    requires base.ndjson_records_count >= 2u64 && base.decl_records_count > 0u64 && digest256_is_nonzero(&base.ndjson_sha256)
    ensures match res { Ok(s) => s.total_records >= base.ndjson_records_count && s.base_declarations == base.decl_records_count && s.total_declarations == s.base_declarations + s.unit_declarations, Err(_) => true }
{
    if src.len() == 0usize { return Err(PrecheckErr::EmptyStream); }
    let str_arena: u32 = PrecheckHeap::u8_new();
    let names: u32 = PrecheckHeap::u64_new();
    let mut name_tab: u32 = PrecheckHeap::u32_filled(1024usize, 0u32);
    let lvls: u32 = PrecheckHeap::u32_new();
    let exprs: u32 = PrecheckHeap::u64_new();
    let id_pool: u32 = PrecheckHeap::u32_new();
    let scratch: ScratchHandles = ScratchHandles {
        hash_out: PrecheckHeap::u8_new(),
        pair: PrecheckHeap::u32_new(),
        lps: PrecheckHeap::u32_new(),
        all: PrecheckHeap::u32_new(),
        ctors: PrecheckHeap::u32_new(),
        rules: PrecheckHeap::u32_new(),
    };
    names_push(names, ArenaName { parent: 0u32, kind: SEG_ANON, lo: 0usize, hi: 0usize, num_val: 0u64, hash64: 0u64 });
    lvls_push(lvls, ArenaLvl { kind: LVL_ZERO, a: 0u32, b: 0u32 });
    let base_decls: u32 = PrecheckHeap::u8_new();
    let unit_decls: u32 = PrecheckHeap::u8_new();
    let wk_seen: u32 = PrecheckHeap::u8_filled(WELL_KNOWN_COUNT, 0u8);
    let (mut record_count, mut base_decl_count, mut unit_decl_count, mut base_byte_end, mut pos, mut last_was_decl) = (0u64, 0u64, 0u64, 0usize, 0usize, false);
    while pos < src.len() invariant pos <= src.len() && base_byte_end <= src.len() decreases src.len() - pos {
        let line_lo: usize = pos;
        while pos < src.len() && src[pos] != b'\n' invariant line_lo <= pos && pos <= src.len() decreases src.len() - pos { pos += 1usize; }
        if pos >= src.len() || pos == line_lo { return Err(PrecheckErr::MalformedJson { line: record_count + 1u64 }); }
        let line_hi: usize = pos; pos += 1usize; record_count += 1u64;
        let in_base: bool = record_count <= base.ndjson_records_count; if record_count == base.ndjson_records_count { base_byte_end = pos; }
        let (mut c, mut top_first) = (LineCur { hi: line_hi, pos: line_lo, ok: true }, true); expect_b(src, &mut c, b'{');
        let (k0_lo, k0_hi) = next_obj_key(src, &mut c, &mut top_first, record_count)?; let k0: &[u8] = &src[k0_lo..k0_hi];
        if record_count == 1u64 { if !bytes_eq(k0, b"meta") { return Err(PrecheckErr::MissingMetaHeader); } parse_meta_obj(src, &mut c)?; }
        else if bytes_eq(k0, b"meta") { return Err(PrecheckErr::SecondMetaHeader { line: record_count }); }
        else if bytes_eq(k0, b"axiom") || bytes_eq(k0, b"def") || bytes_eq(k0, b"thm") || bytes_eq(k0, b"opaque") || bytes_eq(k0, b"quot") {
            let dk: u8 = if bytes_eq(k0, b"axiom") { DK_AXIOM } else if bytes_eq(k0, b"def") { DK_DEF } else if bytes_eq(k0, b"thm") { DK_THM } else if bytes_eq(k0, b"opaque") { DK_OPAQUE } else { DK_QUOT };
            let d: DeclFields = parse_decl_obj(src, &mut c, dk, names_len(names), exprs_len(exprs), &scratch, in_base, record_count)?;
            if dk == DK_AXIOM { if !in_base { return Err(PrecheckErr::UnitDeclaredAxiom { line: record_count, name_id: d.name }); } if !is_allowed_structured_axiom(str_arena, names, d.name) { return Err(PrecheckErr::UnpermittedBaseAxiom { line: record_count, name_id: d.name }); } }
            record_and_verify_decl(src, str_arena, names, lvls, exprs, id_pool, scratch.hash_out, base_decls, unit_decls, wk_seen, &d, in_base, record_count)?;
            if in_base { base_decl_count += 1u64; } else { unit_decl_count += 1u64; } last_was_decl = true;
        } else if bytes_eq(k0, b"inductive") {
            expect_b(src, &mut c, b'{'); let (mut seen_ind, mut n_tys, mut first) = (0u32, 0usize, true);
            while c.ok && c.pos < c.hi && peek_b(src, &mut c) != b'}' invariant c.pos <= c.hi decreases c.hi - c.pos {
                let before: usize = c.pos; let (fk_lo, fk_hi) = next_obj_key(src, &mut c, &mut first, record_count)?; let fk: &[u8] = &src[fk_lo..fk_hi];
                let (dk, bit): (u8, u32) = if bytes_eq(fk, b"types") { (DK_INDUCT, 1u32) } else if bytes_eq(fk, b"ctors") { (DK_CTOR, 2u32) } else if bytes_eq(fk, b"recs") { (DK_REC, 4u32) } else { return Err(PrecheckErr::MalformedJson { line: record_count }); };
                if !mark_bit(&mut seen_ind, bit) { return Err(PrecheckErr::MalformedJson { line: record_count }); } expect_b(src, &mut c, b'['); let mut f_item: bool = true;
                while c.ok && c.pos < c.hi && peek_b(src, &mut c) != b']' invariant c.pos <= c.hi decreases c.hi - c.pos {
                    let ib: usize = c.pos; if !f_item { expect_b(src, &mut c, b','); } f_item = false;
                    let d: DeclFields = parse_decl_obj(src, &mut c, dk, names_len(names), exprs_len(exprs), &scratch, in_base, record_count)?; if c.pos <= ib { return Err(PrecheckErr::MalformedJson { line: record_count }); }
                    record_and_verify_decl(src, str_arena, names, lvls, exprs, id_pool, scratch.hash_out, base_decls, unit_decls, wk_seen, &d, in_base, record_count)?;
                    if dk == DK_INDUCT { n_tys += 1usize; }
                }
                expect_b(src, &mut c, b']'); if c.pos <= before { c.ok = false; break; }
            }
            expect_b(src, &mut c, b'}'); if !c.ok || seen_ind != 7u32 || n_tys == 0usize { return Err(PrecheckErr::MalformedJson { line: record_count }); }
            if in_base { base_decl_count += 1u64; } else { unit_decl_count += 1u64; } last_was_decl = true;
        } else {
            if bytes_eq(k0, b"mdata") { return Err(PrecheckErr::UnsupportedMdata { line: record_count }); }
            let tag_first: bool = bytes_eq(k0, b"in") || bytes_eq(k0, b"il") || bytes_eq(k0, b"ie");
            let (tk_lo, tk_hi, vk_lo, vk_hi, got_id, val_lo, val_hi): (usize, usize, usize, usize, u64, usize, usize) = if tag_first {
                let id_v: u64 = read_u64_json(src, &mut c); if !c.ok { return Err(PrecheckErr::MalformedJson { line: record_count }); }
                let (v_lo, v_hi) = next_obj_key(src, &mut c, &mut top_first, record_count)?; if bytes_eq(k0, b"ie") && bytes_eq(&src[v_lo..v_hi], b"mdata") { return Err(PrecheckErr::UnsupportedMdata { line: record_count }); }
                let p_lo: usize = c.pos; skip_json_val(src, &mut c, 16usize); (k0_lo, k0_hi, v_lo, v_hi, id_v, p_lo, c.pos)
            } else {
                let p_lo: usize = c.pos; skip_json_val(src, &mut c, 16usize); let p_hi: usize = c.pos; if !c.ok { return Err(PrecheckErr::MalformedJson { line: record_count }); }
                let (t_lo, t_hi) = next_obj_key(src, &mut c, &mut top_first, record_count)?; (t_lo, t_hi, k0_lo, k0_hi, read_u64_json(src, &mut c), p_lo, p_hi)
            };
            let (tk, vtag) = (&src[tk_lo..tk_hi], &src[vk_lo..vk_hi]);
            let exp_id: u64 = if bytes_eq(tk, b"in") { names_len(names) as u64 } else if bytes_eq(tk, b"il") { lvls_len(lvls) as u64 } else if bytes_eq(tk, b"ie") { exprs_len(exprs) as u64 } else { return Err(PrecheckErr::MalformedJson { line: record_count }); };
            if !c.ok { return Err(PrecheckErr::MalformedJson { line: record_count }); }
            if got_id != exp_id { return Err(PrecheckErr::NonMonotonicId { line: record_count, expected: exp_id, found: got_id }); }
            if exp_id > MAX_BVAR_INDEX { return Err(PrecheckErr::BVarIndexOverflow { line: record_count, idx: exp_id }); }
            let mut vc: LineCur = LineCur { hi: val_hi, pos: val_lo, ok: true };
            if bytes_eq(tk, b"in") { parse_in_variant(src, &mut vc, vtag, str_arena, names, &mut name_tab, record_count)?; }
            else if bytes_eq(tk, b"il") { parse_il_variant(src, &mut vc, vtag, names_len(names), lvls, scratch.pair, record_count)?; }
            else { parse_ie_variant(src, &mut vc, vtag, str_arena, names_len(names), lvls_len(lvls), exprs, id_pool, record_count)?; }
            ws(src, &mut vc); if !vc.ok || vc.pos != vc.hi { return Err(PrecheckErr::MalformedJson { line: record_count }); } last_was_decl = false;
        }
        expect_b(src, &mut c, b'}'); ws(src, &mut c); if !c.ok || c.pos != c.hi { return Err(PrecheckErr::MalformedJson { line: record_count }); }
    }
    if !last_was_decl && record_count > 1u64 { return Err(PrecheckErr::TruncatedAfterTableRecords { line: record_count }); }
    if record_count < base.ndjson_records_count { return Err(PrecheckErr::OmittedOrShortBase { found_records: record_count, required_records: base.ndjson_records_count }); }
    let actual_base_sha: Digest256 = sha256_bytes(&src[..base_byte_end]);
    if !digest256_eq(&actual_base_sha, &base.ndjson_sha256) { return Err(PrecheckErr::BaseHashMismatch { actual: actual_base_sha }); }
    if base_decl_count != base.decl_records_count { return Err(PrecheckErr::BaseDeclCountMismatch { expected: base.decl_records_count, found: base_decl_count }); }
    for idx in 0usize..WELL_KNOWN_COUNT { if PrecheckHeap::u8_get(wk_seen, idx) == 0u8 { return Err(PrecheckErr::MissingWellKnown { wk: well_known_at(idx) }); } }
    Ok(PrecheckSummary { total_records: record_count, base_declarations: base_decl_count, unit_declarations: unit_decl_count, total_declarations: base_decl_count + unit_decl_count })
}
