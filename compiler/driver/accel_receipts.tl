//! Accelerator Receipt Tracking & Unaccelerated Tier-3 External Lean Fallback
//! (`compiler/driver/accel_receipts.tl`).
//!
//! Persists tamper-evident BLAKE3-authenticated receipts (`TLACC1`) whenever an accelerated
//! verifier (Tier-2 native 4-stage Binary PCC, reflective decision procedures, or PCB checks)
//! discharges a certificate, together with its content-addressed `.ndjson` and optional
//! `.pcc.lean` payloads under `<store_dir>/{accel_receipts,accel_payloads}`.
//!
//! At release/audit gates, `audit_owed_accel_receipts` replays EVERY unconfirmed (`lean_confirmed=0`)
//! receipt through the unaccelerated Tier-3 external checkers (`tl_replay`, optional `nanoda_bin`
//! on a deduplicated closed `base + unit` NDJSON stream, and external `lean` with `LEAN_PATH` on
//! `.pcc.lean` certificates), immediately evicting any tampered, ref-pin-mismatched, or
//! kernel-rejected receipt and atomically promoting confirmed receipts to `lean_confirmed=1`.

use crate::plugin_exec::run_exec_args;
use crate::prove_cli::load_base_ndjson;
use crate::prove_synth::push_u64_dec;
use crate::store_driver::{
    digest_to_hex, push_u32_dec_bytes, remap_id, rewrite_json_segment_remapped,
};
use export::prelude::{
    ExportMeta, ProcessPrelude, hash_anon_name_digest, hash_level_imax_digest,
    hash_level_max_digest, hash_level_param_digest, hash_level_succ_digest,
    hash_level_zero_digest, hash_name_num_child, hash_name_str_child, hash_wire_app,
    hash_wire_binder, hash_wire_bvar, hash_wire_const, hash_wire_let, hash_wire_nat_val,
    hash_wire_proj, hash_wire_sort, hash_wire_str_val,
};
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::env;
use std::os::fs::{
    create_dir_all, r#exists as fs_exists, read as fs_read, read_dir_entries, remove_file,
    write as fs_write, write_atomic,
};
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, hash as blake3_hash};

// ---- Constants & Public Data Structures -------------------------------------------------------------

/// Magic header identifying canonical Tactile accelerator receipt files (`.acc1`).
pub const ACCEL_RECEIPT_MAGIC: &str = "TLACC1";

/// Default pinned Lean 4.35.0 `Init` base NDJSON path when `--base` is omitted.
pub const DEFAULT_BASE_NDJSON_PATH: &str = "tcb/checker/base/init_closure.ndjson";

/// Default `LEAN_PATH` directory containing compiled `.olean` reference checkers for PCC fallback.
pub const DEFAULT_LEAN_PATH_DIR: &str = "build/lean_out";

/// Parsed and BLAKE3-verified accelerator discharge receipt (`.acc1`).
pub struct AccelReceipt {
    pub unit_path: String,
    pub unit_digest: String,
    pub accel_id: String,
    pub ref_pin_sha256: String,
    pub unit_ndjson_hash: String,
    pub pcc_lean_hash: String,
    pub lean_confirmed: u8,
    pub receipt_blake3: String,
}

impl Drop for AccelReceipt {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AccelReceipt {
            unit_path,
            unit_digest,
            accel_id,
            ref_pin_sha256,
            unit_ndjson_hash,
            pcc_lean_hash,
            lean_confirmed: _,
            receipt_blake3,
        } = self;
        let _ = (
            unit_path,
            unit_digest,
            accel_id,
            ref_pin_sha256,
            unit_ndjson_hash,
            pcc_lean_hash,
            receipt_blake3,
        );
    }
}

/// Summary report returned by `audit_owed_accel_receipts`.
pub struct OwedAuditReport {
    pub total: usize,
    pub owed_replayed: usize,
    pub already_confirmed: usize,
    pub lean_pcc_replayed: usize,
    pub evicted: usize,
    pub verdict: String,
    pub detail: String,
}

impl Drop for OwedAuditReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let OwedAuditReport {
            total: _,
            owed_replayed: _,
            already_confirmed: _,
            lean_pcc_replayed: _,
            evicted: _,
            verdict,
            detail,
        } = self;
        let _ = (verdict, detail);
    }
}

// ---- Low-Level Byte, Hex, Path & Validation Helpers -------------------------------------------------

fn is_lower_hex_byte(b: u8) -> bool {
    (48u8 <= b && b <= 57u8) || (97u8 <= b && b <= 102u8)
}

fn is_valid_hex64(bs: &[u8]) -> bool {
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

fn has_forbidden_field_byte(s: &str) -> bool {
    let bs = s.as_bytes();
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b == 0u8 || b == 10u8 || b == 13u8 {
            return true;
        }
    }
    false
}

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

fn bytes_starts_with(bs: &[u8], pfx: &[u8]) -> bool {
    if bs.len() < pfx.len() {
        return false;
    }
    for i in 0usize..pfx.len() {
        if bs[i] != pfx[i] {
            return false;
        }
    }
    true
}

fn str_ends_with(s: &str, sfx: &str) -> bool {
    let sb = s.as_bytes();
    let xb = sfx.as_bytes();
    if sb.len() < xb.len() {
        return false;
    }
    let off = sb.len() - xb.len();
    for i in 0usize..xb.len() {
        if sb[off + i] != xb[i] {
            return false;
        }
    }
    true
}

fn bytes_to_utf8_string(bs: &[u8]) -> Result<String, String> with Alloc {
    let mut v: Vec<u8> = Vec::with_capacity(bs.len());
    v.extend_from_slice(bs);
    match String::from_utf8(v) {
        Result::Ok(s) => Result::Ok(s),
        Result::Err(_) => Result::Err(String::from_str("tampered_accel_receipt: invalid utf-8")),
    }
}

fn join_2(dir: &str, child: &str) -> String with Alloc {
    let mut out = String::with_capacity(dir.len() + child.len() + 1usize);
    out.push_str(dir);
    if !dir.is_empty() && dir.as_bytes()[dir.len() - 1usize] != b'/' {
        out.push('/');
    }
    out.push_str(child);
    out
}

fn join_3(dir: &str, sub: &str, leaf: &str) -> String with Alloc {
    let mid = join_2(dir, sub);
    join_2(mid.as_str(), leaf)
}

fn join_payload_file(store_dir: &str, hex: &str, ext: &str) -> String with Alloc {
    let mut leaf = String::with_capacity(hex.len() + ext.len());
    leaf.push_str(hex);
    leaf.push_str(ext);
    join_3(store_dir, "accel_payloads", leaf.as_str())
}

fn join_receipt_file(store_dir: &str, key_hex: &str) -> String with Alloc {
    let mut leaf = String::with_capacity(key_hex.len() + 5usize);
    leaf.push_str(key_hex);
    leaf.push_str(".acc1");
    join_3(store_dir, "accel_receipts", leaf.as_str())
}

fn err_concat(prefix: &str, detail: &str) -> String with Alloc {
    let mut s = String::with_capacity(prefix.len() + detail.len());
    s.push_str(prefix);
    s.push_str(detail);
    s
}

// ---- Tamper-Evident Receipt Key, Serialization & Verification ---------------------------------------

/// Computes deterministic receipt key:
/// `blake3(accel_id || 0 || unit_path || 0 || unit_ndjson_hash || 0 || pcc_lean_hash)`.
pub fn compute_accel_receipt_key(
    accel_id: &str,
    unit_path: &str,
    unit_ndjson_hash: &str,
    pcc_lean_hash: &str,
) -> String with Alloc {
    let nul: [u8; 1] = [0u8];
    let mut h = Blake3Hasher::new();
    h.update(accel_id.as_bytes());
    h.update(nul.as_slice());
    h.update(unit_path.as_bytes());
    h.update(nul.as_slice());
    h.update(unit_ndjson_hash.as_bytes());
    h.update(nul.as_slice());
    h.update(pcc_lean_hash.as_bytes());
    let dig = h.finalize();
    digest_to_hex(&dig)
}

/// Serializes a canonical `TLACC1` receipt with trailing `receipt_blake3=<64-hex>\n`
/// computed over every preceding byte.
pub fn serialize_accel_receipt(
    unit_path: &str,
    unit_digest: &str,
    accel_id: &str,
    ref_pin_sha256: &str,
    unit_ndjson_hash: &str,
    pcc_lean_hash: &str,
    lean_confirmed: u8,
) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::with_capacity(512usize);
    out.extend_from_slice(b"magic=TLACC1\n");
    out.extend_from_slice(b"unit_path=");
    out.extend_from_slice(unit_path.as_bytes());
    out.push(b'\n');
    out.extend_from_slice(b"unit_digest=");
    out.extend_from_slice(unit_digest.as_bytes());
    out.push(b'\n');
    out.extend_from_slice(b"accel_id=");
    out.extend_from_slice(accel_id.as_bytes());
    out.push(b'\n');
    out.extend_from_slice(b"ref_pin_sha256=");
    out.extend_from_slice(ref_pin_sha256.as_bytes());
    out.push(b'\n');
    out.extend_from_slice(b"unit_ndjson_hash=");
    out.extend_from_slice(unit_ndjson_hash.as_bytes());
    out.push(b'\n');
    out.extend_from_slice(b"pcc_lean_hash=");
    out.extend_from_slice(pcc_lean_hash.as_bytes());
    out.push(b'\n');
    out.extend_from_slice(b"lean_confirmed=");
    out.push(if lean_confirmed != 0u8 { b'1' } else { b'0' });
    out.push(b'\n');

    let dig = blake3_hash(out.as_slice());
    let hex = digest_to_hex(&dig);
    out.extend_from_slice(b"receipt_blake3=");
    out.extend_from_slice(hex.as_bytes());
    out.push(b'\n');
    out
}

fn next_line_span(bs: &[u8], pos: &mut usize, end: usize) -> Option<(usize, usize)> {
    if *pos >= end {
        return Option::None;
    }
    let lo = *pos;
    let mut i = lo;
    while i < end && bs[i] != b'\n'
        decreases end - i
    {
        i += 1usize;
    }
    if i >= end {
        return Option::None;
    }
    *pos = i + 1usize;
    Option::Some((lo, i))
}

fn parse_kv_line(bs: &[u8], lo: usize, hi: usize, key_prefix: &[u8]) -> Result<String, String> with Alloc {
    let line = bs.sub_slice(lo, hi);
    if !bytes_starts_with(line, key_prefix) {
        return Result::Err(String::from_str("tampered_accel_receipt: malformed key-value field"));
    }
    let val = line.sub_slice(key_prefix.len(), line.len());
    for i in 0usize..val.len() {
        let b = val[i];
        if b == 0u8 || b == 13u8 || b == 10u8 {
            return Result::Err(String::from_str("tampered_accel_receipt: illegal control byte in field"));
        }
    }
    bytes_to_utf8_string(val)
}

/// Strictly parses and verifies a raw `TLACC1` receipt byte slice.
///
/// Recomputes `blake3_hash` over every byte preceding `receipt_blake3=...` and rejects ANY
/// 1-bit modification anywhere in the file (body, hash, trailing newline, or extra bytes).
pub fn parse_and_verify_accel_receipt(raw: &[u8]) -> Result<AccelReceipt, String> with Alloc {
    // Trailing line must be `receipt_blake3=<64-hex>\n` (80 bytes exact) preceded by `\n`.
    if raw.len() < 96usize {
        return Result::Err(String::from_str("tampered_accel_receipt: truncated receipt"));
    }
    if raw[raw.len() - 1usize] != b'\n' {
        return Result::Err(String::from_str("tampered_accel_receipt: blake3 mismatch"));
    }
    // Locate the start of the final line (immediately after the previous `\n`).
    let mut last_line_start: usize = raw.len() - 1usize;
    while last_line_start > 0usize && raw[last_line_start - 1usize] != b'\n'
        decreases last_line_start
    {
        last_line_start -= 1usize;
    }
    if last_line_start == 0usize {
        return Result::Err(String::from_str("tampered_accel_receipt: blake3 mismatch"));
    }
    let hash_line = raw.sub_slice(last_line_start, raw.len() - 1usize);
    let pfx = b"receipt_blake3=";
    if hash_line.len() != pfx.len() + 64usize || !bytes_starts_with(hash_line, pfx) {
        return Result::Err(String::from_str("tampered_accel_receipt: blake3 mismatch"));
    }
    let claimed_bytes = hash_line.sub_slice(pfx.len(), hash_line.len());
    if !is_valid_hex64(claimed_bytes) {
        return Result::Err(String::from_str("tampered_accel_receipt: blake3 mismatch"));
    }

    // Recompute BLAKE3 over EVERY byte preceding `receipt_blake3=...`.
    let body_prefix = raw.sub_slice(0usize, last_line_start);
    let actual_dig = blake3_hash(body_prefix);
    let actual_hex = digest_to_hex(&actual_dig);
    if !bytes_eq(claimed_bytes, actual_hex.as_bytes()) {
        return Result::Err(String::from_str("tampered_accel_receipt: blake3 mismatch"));
    }

    // Parse all 8 canonical body lines strictly in order.
    let mut pos: usize = 0usize;
    let Option::Some((m_lo, m_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing magic line"));
    };
    if !bytes_eq(raw.sub_slice(m_lo, m_hi), b"magic=TLACC1") {
        return Result::Err(String::from_str("tampered_accel_receipt: bad magic header"));
    }

    let Option::Some((up_lo, up_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing unit_path"));
    };
    let unit_path = parse_kv_line(raw, up_lo, up_hi, b"unit_path=")?;
    if unit_path.is_empty() {
        return Result::Err(String::from_str("tampered_accel_receipt: empty unit_path"));
    }

    let Option::Some((ud_lo, ud_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing unit_digest"));
    };
    let unit_digest = parse_kv_line(raw, ud_lo, ud_hi, b"unit_digest=")?;
    if !is_valid_hex64(unit_digest.as_bytes()) {
        return Result::Err(String::from_str("tampered_accel_receipt: invalid unit_digest hex"));
    }

    let Option::Some((ai_lo, ai_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing accel_id"));
    };
    let accel_id = parse_kv_line(raw, ai_lo, ai_hi, b"accel_id=")?;
    if accel_id.is_empty() {
        return Result::Err(String::from_str("tampered_accel_receipt: empty accel_id"));
    }

    let Option::Some((rp_lo, rp_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing ref_pin_sha256"));
    };
    let ref_pin_sha256 = parse_kv_line(raw, rp_lo, rp_hi, b"ref_pin_sha256=")?;

    let Option::Some((un_lo, un_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing unit_ndjson_hash"));
    };
    let unit_ndjson_hash = parse_kv_line(raw, un_lo, un_hi, b"unit_ndjson_hash=")?;
    let unit_deferred = unit_ndjson_hash.as_str() == "deferred";
    if !unit_deferred && !is_valid_hex64(unit_ndjson_hash.as_bytes()) {
        return Result::Err(String::from_str("tampered_accel_receipt: invalid unit_ndjson_hash hex"));
    }

    let Option::Some((pc_lo, pc_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing pcc_lean_hash"));
    };
    let pcc_lean_hash = parse_kv_line(raw, pc_lo, pc_hi, b"pcc_lean_hash=")?;
    let pcc_deferred = pcc_lean_hash.as_str() == "deferred";
    if pcc_lean_hash.as_str() != "none" && !pcc_deferred && !is_valid_hex64(pcc_lean_hash.as_bytes()) {
        return Result::Err(String::from_str("tampered_accel_receipt: invalid pcc_lean_hash"));
    }

    let any_deferred = unit_deferred || pcc_deferred;
    if !any_deferred && unit_digest.as_str() != unit_ndjson_hash.as_str() {
        return Result::Err(String::from_str("tampered_accel_receipt: unit_digest mismatch"));
    }

    let Option::Some((lc_lo, lc_hi)) = next_line_span(raw, &mut pos, last_line_start) else {
        return Result::Err(String::from_str("tampered_accel_receipt: missing lean_confirmed"));
    };
    let lc_str = parse_kv_line(raw, lc_lo, lc_hi, b"lean_confirmed=")?;
    let lean_confirmed: u8 = if lc_str.as_str() == "0" {
        0u8
    } else if lc_str.as_str() == "1" {
        1u8
    } else {
        return Result::Err(String::from_str("tampered_accel_receipt: invalid lean_confirmed flag"));
    };
    if lean_confirmed == 1u8 && any_deferred {
        return Result::Err(String::from_str("tampered_accel_receipt: confirmed receipt cannot have deferred payload"));
    }

    if pos != last_line_start {
        return Result::Err(String::from_str("tampered_accel_receipt: unexpected trailing body lines"));
    }

    Result::Ok(AccelReceipt {
        unit_path,
        unit_digest,
        accel_id,
        ref_pin_sha256,
        unit_ndjson_hash,
        pcc_lean_hash,
        lean_confirmed,
        receipt_blake3: actual_hex,
    })
}

// ---- Recording Accelerated Discharges ---------------------------------------------------------------

/// Persists content-addressed payloads (`<unit_ndjson_hash>.ndjson` when materialized and optional
/// `<pcc_lean_hash>.pcc.lean` when materialized) under `<store_dir>/accel_payloads/` and writes a
/// tamper-evident `TLACC1` receipt under `<store_dir>/accel_receipts/<key_hex>.acc1` via
/// `write_atomic`.
///
/// Supports deferred NDJSON (`unit_ndjson_opt = Option::None` -> `unit_ndjson_hash="deferred"`)
/// and deferred 4-stage Binary PCC (`pcc_lean_opt = Option::None && defer_pcc` ->
/// `pcc_lean_hash="deferred"`). Whenever either payload is deferred, `unit_digest` is bound to
/// `blake3(read(unit_path))` and `lean_confirmed` is forced to `0` so `--replay-owed` verifies
/// source integrity, materializes the missing artifacts, and replays them through Tier-3 Lean.
pub fn record_accel_receipt_ex(
    store_dir: &str,
    unit_path: &str,
    accel_id: &str,
    ref_pin_sha256: &str,
    unit_ndjson_opt: Option<&[u8]>,
    pcc_lean_opt: Option<&[u8]>,
    defer_pcc: bool,
    lean_confirmed: bool,
) -> Result<String, String> with Alloc + div + World {
    if store_dir.is_empty() {
        return Result::Err(String::from_str("record_accel_receipt: empty store_dir"));
    }
    if unit_path.is_empty() || has_forbidden_field_byte(unit_path) {
        return Result::Err(String::from_str("record_accel_receipt: invalid unit_path"));
    }
    if accel_id.is_empty() || has_forbidden_field_byte(accel_id) {
        return Result::Err(String::from_str("record_accel_receipt: invalid accel_id"));
    }
    if has_forbidden_field_byte(ref_pin_sha256) {
        return Result::Err(String::from_str("record_accel_receipt: invalid ref_pin_sha256"));
    }

    let receipts_dir = join_2(store_dir, "accel_receipts");
    let payloads_dir = join_2(store_dir, "accel_payloads");
    if let Result::Err(_) = create_dir_all(receipts_dir.as_str()) {
        return Result::Err(String::from_str("record_accel_receipt: failed to create accel_receipts dir"));
    }
    if let Result::Err(_) = create_dir_all(payloads_dir.as_str()) {
        return Result::Err(String::from_str("record_accel_receipt: failed to create accel_payloads dir"));
    }

    let unit_hex = match unit_ndjson_opt {
        Option::Some(unit_ndjson) => {
            let unit_dig = blake3_hash(unit_ndjson.sub_slice(0usize, unit_ndjson.len()));
            let hex = digest_to_hex(&unit_dig);
            let unit_payload_path = join_payload_file(store_dir, hex.as_str(), ".ndjson");
            if let Result::Err(_) = write_atomic(unit_payload_path.as_str(), unit_ndjson) {
                return Result::Err(String::from_str("record_accel_receipt: failed to write unit ndjson payload"));
            }
            hex
        }
        Option::None => String::from_str("deferred"),
    };

    let pcc_hex = match pcc_lean_opt {
        Option::Some(pcc_bytes) => {
            let pcc_dig = blake3_hash(pcc_bytes.sub_slice(0usize, pcc_bytes.len()));
            let hex = digest_to_hex(&pcc_dig);
            let pcc_payload_path = join_payload_file(store_dir, hex.as_str(), ".pcc.lean");
            if let Result::Err(_) = write_atomic(pcc_payload_path.as_str(), pcc_bytes) {
                return Result::Err(String::from_str("record_accel_receipt: failed to write pcc lean payload"));
            }
            hex
        }
        Option::None => {
            if defer_pcc {
                String::from_str("deferred")
            } else {
                String::from_str("none")
            }
        }
    };

    let any_deferred = unit_hex.as_str() == "deferred" || pcc_hex.as_str() == "deferred";
    let unit_digest = if any_deferred {
        let src_bytes = match fs_read(unit_path) {
            Result::Ok(b) => b,
            Result::Err(_) => {
                return Result::Err(String::from_str("record_accel_receipt: failed to read source unit for deferred digest"));
            }
        };
        let src_dig = blake3_hash(src_bytes.as_slice());
        digest_to_hex(&src_dig)
    } else {
        unit_hex.clone()
    };

    let key_hex = compute_accel_receipt_key(
        accel_id,
        unit_path,
        unit_hex.as_str(),
        pcc_hex.as_str(),
    );
    let lc_u8: u8 = if lean_confirmed && !any_deferred { 1u8 } else { 0u8 };
    let rec_bytes = serialize_accel_receipt(
        unit_path,
        unit_digest.as_str(),
        accel_id,
        ref_pin_sha256,
        unit_hex.as_str(),
        pcc_hex.as_str(),
        lc_u8,
    );
    let rec_path = join_receipt_file(store_dir, key_hex.as_str());
    if let Result::Err(_) = write_atomic(rec_path.as_str(), rec_bytes.as_slice()) {
        return Result::Err(String::from_str("record_accel_receipt: failed to write .acc1 receipt"));
    }
    Result::Ok(key_hex)
}

/// Persists content-addressed payloads (`<unit_ndjson_hash>.ndjson` and optional
/// `<pcc_lean_hash>.pcc.lean`) under `<store_dir>/accel_payloads/` and writes a tamper-evident
/// `TLACC1` receipt under `<store_dir>/accel_receipts/<key_hex>.acc1` via `write_atomic`.
pub fn record_accel_receipt(
    store_dir: &str,
    unit_path: &str,
    accel_id: &str,
    ref_pin_sha256: &str,
    unit_ndjson: &[u8],
    pcc_lean_opt: Option<&[u8]>,
    lean_confirmed: bool,
) -> Result<String, String> with Alloc + div + World {
    record_accel_receipt_ex(
        store_dir,
        unit_path,
        accel_id,
        ref_pin_sha256,
        Option::Some(unit_ndjson),
        pcc_lean_opt,
        false,
        lean_confirmed,
    )
}

// ---- Closed Base + Unit NDJSON Merger for External `nanoda_bin` Fallback ----------------------------

struct JsonCur {
    pos: usize,
    hi: usize,
    ok: bool,
}

fn j_skip_ws(bs: &[u8], c: &mut JsonCur) {
    while c.pos < c.hi
        decreases c.hi - c.pos
    {
        let b = bs[c.pos];
        if b == 32u8 || b == 9u8 || b == 10u8 || b == 13u8 {
            c.pos += 1usize;
        } else {
            break;
        }
    }
}

fn j_peek(bs: &[u8], c: &mut JsonCur) -> u8 {
    j_skip_ws(bs, c);
    if c.pos < c.hi { bs[c.pos] } else { 0u8 }
}

fn j_expect(bs: &[u8], c: &mut JsonCur, ch: u8) {
    j_skip_ws(bs, c);
    if c.pos < c.hi && bs[c.pos] == ch {
        c.pos += 1usize;
    } else {
        c.ok = false;
    }
}

fn j_read_u64(bs: &[u8], c: &mut JsonCur) -> u64 {
    j_skip_ws(bs, c);
    let start = c.pos;
    let mut v: u64 = 0u64;
    while c.pos < c.hi && 48u8 <= bs[c.pos] && bs[c.pos] <= 57u8
        decreases c.hi - c.pos
    {
        v = v.wrapping_mul(10u64).wrapping_add((bs[c.pos] - 48u8) as u64);
        c.pos += 1usize;
    }
    if c.pos == start {
        c.ok = false;
    }
    v
}

fn j_read_str_span(bs: &[u8], c: &mut JsonCur) -> (usize, usize) {
    j_expect(bs, c, b'"');
    let lo = c.pos;
    while c.pos < c.hi
        decreases c.hi - c.pos
    {
        let ch = bs[c.pos];
        if ch == b'\\' {
            c.pos += 1usize;
            if c.pos < c.hi {
                c.pos += 1usize;
            }
        } else if ch == b'"' {
            let hi = c.pos;
            c.pos += 1usize;
            return (lo, hi);
        } else {
            c.pos += 1usize;
        }
    }
    c.ok = false;
    (lo, lo)
}

fn hex_val_u32(b: u8) -> u32 {
    if 48u8 <= b && b <= 57u8 {
        (b - 48u8) as u32
    } else if 97u8 <= b && b <= 102u8 {
        (b - 87u8) as u32
    } else if 65u8 <= b && b <= 70u8 {
        (b - 55u8) as u32
    } else {
        0u32
    }
}

fn push_utf8_codepoint(out: &mut Vec<u8>, cp: u32) with Alloc {
    if cp < 0x80u32 {
        out.push(u8::truncate(cp));
    } else if cp < 0x800u32 {
        out.push(u8::truncate(0xc0u32 | (cp >> 6u32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    } else if cp < 0x10000u32 {
        out.push(u8::truncate(0xe0u32 | (cp >> 12u32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    } else {
        out.push(u8::truncate(0xf0u32 | (cp >> 18u32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 12u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    }
}

fn j_decode_str(bs: &[u8], c: &mut JsonCur) -> Vec<u8> with Alloc {
    let (lo, hi) = j_read_str_span(bs, c);
    let mut out: Vec<u8> = Vec::with_capacity(hi - lo);
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        let ch = bs[i];
        if ch == b'\\' && (i + 1usize) < hi {
            let esc = bs[i + 1usize];
            if esc == b'"' || esc == b'\\' || esc == b'/' {
                out.push(esc);
                i += 2usize;
            } else if esc == b'n' {
                out.push(10u8);
                i += 2usize;
            } else if esc == b'r' {
                out.push(13u8);
                i += 2usize;
            } else if esc == b't' {
                out.push(9u8);
                i += 2usize;
            } else if esc == b'b' {
                out.push(8u8);
                i += 2usize;
            } else if esc == b'f' {
                out.push(12u8);
                i += 2usize;
            } else if esc == b'u' && (i + 6usize) <= hi {
                let cp = (hex_val_u32(bs[i + 2usize]) << 12u32)
                    | (hex_val_u32(bs[i + 3usize]) << 8u32)
                    | (hex_val_u32(bs[i + 4usize]) << 4u32)
                    | hex_val_u32(bs[i + 5usize]);
                push_utf8_codepoint(&mut out, cp);
                i += 6usize;
            } else {
                out.push(esc);
                i += 2usize;
            }
        } else {
            out.push(ch);
            i += 1usize;
        }
    }
    out
}

fn j_skip_val(bs: &[u8], c: &mut JsonCur, depth: usize)
    decreases depth
{
    if !c.ok || depth == 0usize {
        c.ok = false;
        return;
    }
    let b = j_peek(bs, c);
    if b == b'"' {
        let _ = j_read_str_span(bs, c);
    } else if b == b'{' || b == b'[' {
        let close: u8 = if b == b'{' { b'}' } else { b']' };
        j_expect(bs, c, b);
        let mut first = true;
        while c.ok && c.pos < c.hi && j_peek(bs, c) != close
            decreases c.hi - c.pos
        {
            let before = c.pos;
            if !first {
                j_expect(bs, c, b',');
            }
            first = false;
            if b == b'{' {
                let _ = j_read_str_span(bs, c);
                j_expect(bs, c, b':');
            }
            j_skip_val(bs, c, depth - 1usize);
            if c.pos <= before {
                c.ok = false;
                break;
            }
        }
        j_expect(bs, c, close);
    } else if b == b't' && (c.hi - c.pos) >= 4usize {
        c.pos += 4usize;
    } else if b == b'f' && (c.hi - c.pos) >= 5usize {
        c.pos += 5usize;
    } else if b == b'n' && (c.hi - c.pos) >= 4usize {
        c.pos += 4usize;
    } else {
        let _ = j_read_u64(bs, c);
    }
}

fn j_next_key(bs: &[u8], c: &mut JsonCur, first: &mut bool) -> (usize, usize) {
    if !*first {
        j_expect(bs, c, b',');
    }
    *first = false;
    let sp = j_read_str_span(bs, c);
    j_expect(bs, c, b':');
    sp
}

fn ensure_digest_vec_slot(v: &mut Vec<Digest>, idx: usize, fill: Digest) with Alloc {
    let target = idx + 1usize;
    while v.len() < target
        decreases target - v.len()
    {
        v.push(fill.copy());
    }
}

/// Builds a closed, `nanoda_bin`-compatible `base + unit` NDJSON stream by deduplicating every
/// `Name` (`in`), `Level` (`il`), and `Expr` (`ie`) record from `unit_bytes` against `seeded_base`
/// and remapping all ID references in declarations.
fn merge_base_and_unit_ndjson(
    base_bytes: &[u8],
    seeded_base: &ProcessPrelude,
    unit_bytes: &[u8],
) -> Result<Vec<u8>, String> with Alloc {
    let mut prelude = seeded_base.clone_seeded();
    let mut cur_ie: u32 = prelude.anchor().next_expr_id;

    let mut out: Vec<u8> = Vec::with_capacity(base_bytes.len() + unit_bytes.len() + 64usize);
    out.extend_from_slice(base_bytes);
    if !out.is_empty() && out[out.len() - 1usize] != b'\n' {
        out.push(b'\n');
    }

    let mut local_in_digs: Vec<Digest> = Vec::with_capacity(256usize);
    local_in_digs.push(hash_anon_name_digest());
    let mut local_il_digs: Vec<Digest> = Vec::with_capacity(64usize);
    local_il_digs.push(hash_level_zero_digest());

    let mut in_map = HashMap::<u32, u32>::new();
    let mut il_map = HashMap::<u32, u32>::new();
    let mut ie_map = HashMap::<u32, u32>::new();
    let mut tmp_val: Vec<u8> = Vec::with_capacity(256usize);

    let n = unit_bytes.len();
    let mut pos: usize = 0usize;
    while pos < n
        decreases n - pos
    {
        let line_start = pos;
        while pos < n && unit_bytes[pos] != b'\n'
            decreases n - pos
        {
            pos += 1usize;
        }
        let line_end = pos;
        if pos < n && unit_bytes[pos] == b'\n' {
            pos += 1usize;
        }
        if line_end <= line_start {
            continue;
        }

        let mut c = JsonCur { pos: line_start, hi: line_end, ok: true };
        if j_peek(unit_bytes, &mut c) != b'{' {
            continue;
        }
        j_expect(unit_bytes, &mut c, b'{');

        let mut rec_kind: u8 = 0u8; // 0=decl, 1=in, 2=il, 3=ie, 4=meta
        let mut got_id: u32 = 0u32;
        let mut tag_lo: usize = 0usize;
        let mut tag_hi: usize = 0usize;
        let mut val_lo: usize = 0usize;
        let mut val_hi: usize = 0usize;

        let mut first = true;
        while c.ok && c.pos < c.hi && j_peek(unit_bytes, &mut c) != b'}'
            decreases c.hi - c.pos
        {
            let before = c.pos;
            let (klo, khi) = j_next_key(unit_bytes, &mut c, &mut first);
            if !c.ok || klo > khi || khi > n {
                c.ok = false;
                break;
            }
            let k = unit_bytes.sub_slice(klo, khi);
            if bytes_eq(k, b"meta") {
                rec_kind = 4u8;
                j_skip_val(unit_bytes, &mut c, 12usize);
            } else if bytes_eq(k, b"in") {
                rec_kind = 1u8;
                got_id = u32::truncate(j_read_u64(unit_bytes, &mut c));
            } else if bytes_eq(k, b"il") {
                rec_kind = 2u8;
                got_id = u32::truncate(j_read_u64(unit_bytes, &mut c));
            } else if bytes_eq(k, b"ie") {
                rec_kind = 3u8;
                got_id = u32::truncate(j_read_u64(unit_bytes, &mut c));
            } else {
                tag_lo = klo;
                tag_hi = khi;
                j_skip_ws(unit_bytes, &mut c);
                val_lo = c.pos;
                j_skip_val(unit_bytes, &mut c, 16usize);
                val_hi = c.pos;
            }
            if c.pos <= before {
                c.ok = false;
                break;
            }
        }
        if !c.ok || rec_kind == 4u8 {
            continue;
        }

        if rec_kind == 1u8 {
            let vtag = unit_bytes.sub_slice(tag_lo, tag_hi);
            let mut vc = JsonCur { pos: val_lo, hi: val_hi, ok: true };
            let mut pre_id: u32 = 0u32;
            let mut seg_bytes: Vec<u8> = Vec::new();
            let mut num_i: u64 = 0u64;
            let is_str = bytes_eq(vtag, b"str");
            if is_str || bytes_eq(vtag, b"num") {
                j_expect(unit_bytes, &mut vc, b'{');
                let mut ff = true;
                while vc.ok && vc.pos < vc.hi && j_peek(unit_bytes, &mut vc) != b'}'
                    decreases vc.hi - vc.pos
                {
                    let fb = vc.pos;
                    let (fk_lo, fk_hi) = j_next_key(unit_bytes, &mut vc, &mut ff);
                    if !vc.ok || fk_lo > fk_hi || fk_hi > n {
                        break;
                    }
                    let fk = unit_bytes.sub_slice(fk_lo, fk_hi);
                    if bytes_eq(fk, b"pre") {
                        pre_id = u32::truncate(j_read_u64(unit_bytes, &mut vc));
                    } else if bytes_eq(fk, b"str") {
                        seg_bytes = j_decode_str(unit_bytes, &mut vc);
                    } else if bytes_eq(fk, b"i") {
                        num_i = j_read_u64(unit_bytes, &mut vc);
                    } else {
                        j_skip_val(unit_bytes, &mut vc, 8usize);
                    }
                    if vc.pos <= fb {
                        break;
                    }
                }
            }
            let pre_dig = if (pre_id as usize) < local_in_digs.len() {
                local_in_digs[pre_id as usize].copy()
            } else {
                hash_anon_name_digest()
            };
            let cur_dig = if is_str {
                hash_name_str_child(pre_dig, seg_bytes.as_slice())
            } else {
                hash_name_num_child(pre_dig, num_i)
            };
            let slot = got_id as usize;
            ensure_digest_vec_slot(&mut local_in_digs, slot, hash_anon_name_digest());
            local_in_digs.update(slot, |d| { *d = cur_dig.copy(); });

            if let Option::Some(existing) = prelude.lookup_name(&cur_dig) {
                let _ = in_map.insert(got_id, existing);
            } else {
                let nid = match prelude.alloc_name_id(cur_dig) {
                    Result::Ok(v) => v,
                    Result::Err(_) => return Result::Err(String::from_str("merge_ndjson: name table overflow")),
                };
                let _ = in_map.insert(got_id, nid);
                out.extend_from_slice(b"{\"in\":");
                push_u32_dec_bytes(&mut out, nid);
                out.push(b',');
                out.push(b'"');
                out.extend_from_slice(vtag);
                out.extend_from_slice(b"\":");
                tmp_val.clear();
                rewrite_json_segment_remapped(
                    &mut tmp_val,
                    unit_bytes.sub_slice(val_lo, val_hi),
                    0u32,
                    0u32,
                    0u32,
                    &in_map,
                    &il_map,
                    &ie_map,
                );
                out.extend_from_slice(tmp_val.as_slice());
                out.extend_from_slice(b"}\n");
            }
        } else if rec_kind == 2u8 {
            let vtag = unit_bytes.sub_slice(tag_lo, tag_hi);
            let mut vc = JsonCur { pos: val_lo, hi: val_hi, ok: true };
            let cur_dig = if bytes_eq(vtag, b"succ") {
                let u = u32::truncate(j_read_u64(unit_bytes, &mut vc)) as usize;
                let ud = if u < local_il_digs.len() {
                    local_il_digs[u].copy()
                } else {
                    hash_level_zero_digest()
                };
                hash_level_succ_digest(ud)
            } else if bytes_eq(vtag, b"param") {
                let nm = u32::truncate(j_read_u64(unit_bytes, &mut vc)) as usize;
                let nd = if nm < local_in_digs.len() {
                    local_in_digs[nm].copy()
                } else {
                    hash_anon_name_digest()
                };
                hash_level_param_digest(nd)
            } else if bytes_eq(vtag, b"max") || bytes_eq(vtag, b"imax") {
                j_expect(unit_bytes, &mut vc, b'[');
                let u = u32::truncate(j_read_u64(unit_bytes, &mut vc)) as usize;
                j_expect(unit_bytes, &mut vc, b',');
                let v = u32::truncate(j_read_u64(unit_bytes, &mut vc)) as usize;
                let ud = if u < local_il_digs.len() {
                    local_il_digs[u].copy()
                } else {
                    hash_level_zero_digest()
                };
                let vd = if v < local_il_digs.len() {
                    local_il_digs[v].copy()
                } else {
                    hash_level_zero_digest()
                };
                if bytes_eq(vtag, b"max") {
                    hash_level_max_digest(ud, vd)
                } else {
                    hash_level_imax_digest(ud, vd)
                }
            } else {
                hash_level_zero_digest()
            };
            let slot = got_id as usize;
            ensure_digest_vec_slot(&mut local_il_digs, slot, hash_level_zero_digest());
            local_il_digs.update(slot, |d| { *d = cur_dig.copy(); });

            if let Option::Some(existing) = prelude.lookup_level(&cur_dig) {
                let _ = il_map.insert(got_id, existing);
            } else {
                let lid = match prelude.alloc_level_id(cur_dig) {
                    Result::Ok(v) => v,
                    Result::Err(_) => return Result::Err(String::from_str("merge_ndjson: level table overflow")),
                };
                let _ = il_map.insert(got_id, lid);
                out.extend_from_slice(b"{\"il\":");
                push_u32_dec_bytes(&mut out, lid);
                out.push(b',');
                out.push(b'"');
                out.extend_from_slice(vtag);
                out.extend_from_slice(b"\":");
                if bytes_eq(vtag, b"succ") {
                    let u_local = {
                        let mut c2 = JsonCur { pos: val_lo, hi: val_hi, ok: true };
                        u32::truncate(j_read_u64(unit_bytes, &mut c2))
                    };
                    push_u32_dec_bytes(&mut out, remap_id(u_local, 2u8, 0u32, 0u32, 0u32, &in_map, &il_map, &ie_map));
                } else if bytes_eq(vtag, b"param") {
                    let n_local = {
                        let mut c2 = JsonCur { pos: val_lo, hi: val_hi, ok: true };
                        u32::truncate(j_read_u64(unit_bytes, &mut c2))
                    };
                    push_u32_dec_bytes(&mut out, remap_id(n_local, 1u8, 0u32, 0u32, 0u32, &in_map, &il_map, &ie_map));
                } else if bytes_eq(vtag, b"max") || bytes_eq(vtag, b"imax") {
                    let mut c2 = JsonCur { pos: val_lo, hi: val_hi, ok: true };
                    j_expect(unit_bytes, &mut c2, b'[');
                    let u_local = u32::truncate(j_read_u64(unit_bytes, &mut c2));
                    j_expect(unit_bytes, &mut c2, b',');
                    let v_local = u32::truncate(j_read_u64(unit_bytes, &mut c2));
                    out.push(b'[');
                    push_u32_dec_bytes(&mut out, remap_id(u_local, 2u8, 0u32, 0u32, 0u32, &in_map, &il_map, &ie_map));
                    out.push(b',');
                    push_u32_dec_bytes(&mut out, remap_id(v_local, 2u8, 0u32, 0u32, 0u32, &in_map, &il_map, &ie_map));
                    out.push(b']');
                } else {
                    out.extend_from_slice(unit_bytes.sub_slice(val_lo, val_hi));
                }
                out.extend_from_slice(b"}\n");
            }
        } else if rec_kind == 3u8 {
            let vtag = unit_bytes.sub_slice(tag_lo, tag_hi);
            // Remap the value payload onto global merged IDs first, then compute canonical wire digest.
            tmp_val.clear();
            if bytes_eq(vtag, b"sort") {
                let mut c2 = JsonCur { pos: val_lo, hi: val_hi, ok: true };
                let lv = u32::truncate(j_read_u64(unit_bytes, &mut c2));
                push_u32_dec_bytes(&mut tmp_val, remap_id(lv, 2u8, 0u32, 0u32, 0u32, &in_map, &il_map, &ie_map));
            } else {
                rewrite_json_segment_remapped(
                    &mut tmp_val,
                    unit_bytes.sub_slice(val_lo, val_hi),
                    0u32,
                    0u32,
                    0u32,
                    &in_map,
                    &il_map,
                    &ie_map,
                );
            }
            let rbs = tmp_val.as_slice();
            let mut vc = JsonCur { pos: 0usize, hi: rbs.len(), ok: true };
            let mut edig_opt: Option<Digest> = Option::None;
            if bytes_eq(vtag, b"bvar") {
                edig_opt = Option::Some(hash_wire_bvar(j_read_u64(rbs, &mut vc)));
            } else if bytes_eq(vtag, b"sort") {
                edig_opt = Option::Some(hash_wire_sort(u32::truncate(j_read_u64(rbs, &mut vc))));
            } else if bytes_eq(vtag, b"natVal") {
                let dec = j_decode_str(rbs, &mut vc);
                edig_opt = Option::Some(hash_wire_nat_val(dec.as_slice()));
            } else if bytes_eq(vtag, b"strVal") {
                let sv = j_decode_str(rbs, &mut vc);
                edig_opt = Option::Some(hash_wire_str_val(sv.as_slice()));
            } else if bytes_eq(vtag, b"const") {
                j_expect(rbs, &mut vc, b'{');
                let mut nm_id: u32 = 0u32;
                let mut us: Vec<u32> = Vec::new();
                let mut ff = true;
                while vc.ok && vc.pos < vc.hi && j_peek(rbs, &mut vc) != b'}'
                    decreases vc.hi - vc.pos
                {
                    let fb = vc.pos;
                    let (fk_lo, fk_hi) = j_next_key(rbs, &mut vc, &mut ff);
                    if !vc.ok || fk_lo > fk_hi || fk_hi > rbs.len() { break; }
                    let fk = rbs.sub_slice(fk_lo, fk_hi);
                    if bytes_eq(fk, b"name") {
                        nm_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"us") {
                        j_expect(rbs, &mut vc, b'[');
                        let mut uf = true;
                        while vc.ok && vc.pos < vc.hi && j_peek(rbs, &mut vc) != b']'
                            decreases vc.hi - vc.pos
                        {
                            let ub = vc.pos;
                            if !uf { j_expect(rbs, &mut vc, b','); }
                            uf = false;
                            us.push(u32::truncate(j_read_u64(rbs, &mut vc)));
                            if vc.pos <= ub { break; }
                        }
                        j_expect(rbs, &mut vc, b']');
                    } else {
                        j_skip_val(rbs, &mut vc, 8usize);
                    }
                    if vc.pos <= fb { break; }
                }
                edig_opt = Option::Some(hash_wire_const(nm_id, us.as_slice()));
            } else if bytes_eq(vtag, b"app") {
                j_expect(rbs, &mut vc, b'{');
                let mut fn_id: u32 = 0u32;
                let mut arg_id: u32 = 0u32;
                let mut ff = true;
                while vc.ok && vc.pos < vc.hi && j_peek(rbs, &mut vc) != b'}'
                    decreases vc.hi - vc.pos
                {
                    let fb = vc.pos;
                    let (fk_lo, fk_hi) = j_next_key(rbs, &mut vc, &mut ff);
                    if !vc.ok || fk_lo > fk_hi || fk_hi > rbs.len() { break; }
                    let fk = rbs.sub_slice(fk_lo, fk_hi);
                    if bytes_eq(fk, b"fn") {
                        fn_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"arg") {
                        arg_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else {
                        j_skip_val(rbs, &mut vc, 8usize);
                    }
                    if vc.pos <= fb { break; }
                }
                edig_opt = Option::Some(hash_wire_app(fn_id, arg_id));
            } else if bytes_eq(vtag, b"lam") || bytes_eq(vtag, b"forallE") {
                let is_fa = bytes_eq(vtag, b"forallE");
                j_expect(rbs, &mut vc, b'{');
                let mut ty_id: u32 = 0u32;
                let mut body_id: u32 = 0u32;
                let mut bi_tag: u8 = 0u8;
                let mut ff = true;
                while vc.ok && vc.pos < vc.hi && j_peek(rbs, &mut vc) != b'}'
                    decreases vc.hi - vc.pos
                {
                    let fb = vc.pos;
                    let (fk_lo, fk_hi) = j_next_key(rbs, &mut vc, &mut ff);
                    if !vc.ok || fk_lo > fk_hi || fk_hi > rbs.len() { break; }
                    let fk = rbs.sub_slice(fk_lo, fk_hi);
                    if bytes_eq(fk, b"type") {
                        ty_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"body") {
                        body_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"binderInfo") {
                        let bi = j_decode_str(rbs, &mut vc);
                        bi_tag = if bytes_eq(bi.as_slice(), b"implicit") { 1u8 }
                            else if bytes_eq(bi.as_slice(), b"strictImplicit") { 2u8 }
                            else if bytes_eq(bi.as_slice(), b"instImplicit") { 3u8 }
                            else { 0u8 };
                    } else {
                        j_skip_val(rbs, &mut vc, 8usize);
                    }
                    if vc.pos <= fb { break; }
                }
                edig_opt = Option::Some(hash_wire_binder(is_fa, bi_tag, ty_id, body_id));
            } else if bytes_eq(vtag, b"letE") {
                j_expect(rbs, &mut vc, b'{');
                let mut ty_id: u32 = 0u32;
                let mut val_id: u32 = 0u32;
                let mut body_id: u32 = 0u32;
                let mut nondep = false;
                let mut ff = true;
                while vc.ok && vc.pos < vc.hi && j_peek(rbs, &mut vc) != b'}'
                    decreases vc.hi - vc.pos
                {
                    let fb = vc.pos;
                    let (fk_lo, fk_hi) = j_next_key(rbs, &mut vc, &mut ff);
                    if !vc.ok || fk_lo > fk_hi || fk_hi > rbs.len() { break; }
                    let fk = rbs.sub_slice(fk_lo, fk_hi);
                    if bytes_eq(fk, b"type") {
                        ty_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"value") {
                        val_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"body") {
                        body_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"nondep") {
                        nondep = j_peek(rbs, &mut vc) == b't';
                        j_skip_val(rbs, &mut vc, 4usize);
                    } else {
                        j_skip_val(rbs, &mut vc, 8usize);
                    }
                    if vc.pos <= fb { break; }
                }
                edig_opt = Option::Some(hash_wire_let(nondep, ty_id, val_id, body_id));
            } else if bytes_eq(vtag, b"proj") {
                j_expect(rbs, &mut vc, b'{');
                let mut tn_id: u32 = 0u32;
                let mut pidx: u64 = 0u64;
                let mut se_id: u32 = 0u32;
                let mut ff = true;
                while vc.ok && vc.pos < vc.hi && j_peek(rbs, &mut vc) != b'}'
                    decreases vc.hi - vc.pos
                {
                    let fb = vc.pos;
                    let (fk_lo, fk_hi) = j_next_key(rbs, &mut vc, &mut ff);
                    if !vc.ok || fk_lo > fk_hi || fk_hi > rbs.len() { break; }
                    let fk = rbs.sub_slice(fk_lo, fk_hi);
                    if bytes_eq(fk, b"typeName") {
                        tn_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else if bytes_eq(fk, b"idx") {
                        pidx = j_read_u64(rbs, &mut vc);
                    } else if bytes_eq(fk, b"struct") {
                        se_id = u32::truncate(j_read_u64(rbs, &mut vc));
                    } else {
                        j_skip_val(rbs, &mut vc, 8usize);
                    }
                    if vc.pos <= fb { break; }
                }
                edig_opt = Option::Some(hash_wire_proj(tn_id, pidx, se_id));
            }

            let mut reused = false;
            if let Option::Some(edig) = &edig_opt {
                if let Option::Some(existing) = prelude.lookup_expr(edig) {
                    let _ = ie_map.insert(got_id, existing);
                    reused = true;
                }
            }
            if !reused {
                let eid = cur_ie;
                cur_ie += 1u32;
                if let Option::Some(edig) = edig_opt {
                    prelude.record_expr(edig, eid);
                }
                let _ = ie_map.insert(got_id, eid);
                out.extend_from_slice(b"{\"ie\":");
                push_u32_dec_bytes(&mut out, eid);
                out.push(b',');
                out.push(b'"');
                out.extend_from_slice(vtag);
                out.extend_from_slice(b"\":");
                out.extend_from_slice(tmp_val.as_slice());
                out.extend_from_slice(b"}\n");
            }
        } else {
            // Declaration line (`thm`, `def`, `inductive`, `opaque`, `quot`, `axiom`).
            rewrite_json_segment_remapped(
                &mut out,
                unit_bytes.sub_slice(line_start, line_end),
                0u32,
                0u32,
                0u32,
                &in_map,
                &il_map,
                &ie_map,
            );
            out.push(b'\n');
        }
    }

    Result::Ok(out)
}

// ---- External Tier-3 Checker Invocations (Zero Shell) -----------------------------------------------

fn run_external_tl_replay(base_path: &str, unit_payload_path: &str) -> Result<(), String> with Alloc + World {
    let replay_bin = match env::var("TL_REPLAY_BIN") {
        Result::Ok(p) => if !p.is_empty() { p } else { String::from_str("build/bin/tl_replay") },
        Result::Err(_) => String::from_str("build/bin/tl_replay"),
    };
    let mut args: Vec<String> = Vec::with_capacity(4usize);
    args.push(replay_bin);
    args.push(String::from_str("--base"));
    args.push(String::from_str(base_path));
    args.push(String::from_str(unit_payload_path));
    match run_exec_args(args.as_slice()) {
        Result::Ok(rc) => {
            if rc != 0i32 {
                return Result::Err(String::from_str("external tl_replay rejected unit NDJSON"));
            }
            Result::Ok(())
        }
        Result::Err(e) => Result::Err(e),
    }
}

pub fn run_external_nanoda(merged_path: &str) -> Result<(), String> with Alloc + div + World {
    let mut cfg_path = String::from_str(merged_path);
    cfg_path.push_str(".nanoda.json");
    let mut cfg_txt = String::from_str("{\"export_file_path\":\"");
    cfg_txt.push_str(merged_path);
    cfg_txt.push_str("\",\"permitted_axioms\":[\"propext\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"unfold_dist\":0,\"nat_extension\":true,\"string_extension\":true,\"num_threads\":1}\n");
    if let Result::Err(_) = fs_write(cfg_path.as_str(), cfg_txt.as_bytes()) {
        return Result::Err(String::from_str("failed to write nanoda audit config json"));
    }
    let nanoda_bin = match env::var("TL_NANODA") {
        Result::Ok(p) => if !p.is_empty() {
            p
        } else if fs_exists("build/bin/nanoda_bin") {
            String::from_str("build/bin/nanoda_bin")
        } else {
            String::from_str("nanoda_bin")
        },
        Result::Err(_) => if fs_exists("build/bin/nanoda_bin") {
            String::from_str("build/bin/nanoda_bin")
        } else {
            String::from_str("nanoda_bin")
        },
    };
    let mut args: Vec<String> = Vec::with_capacity(2usize);
    args.push(nanoda_bin);
    args.push(cfg_path.clone());
    let exec_res = run_exec_args(args.as_slice());
    let _ = remove_file(cfg_path.as_str());
    match exec_res {
        Result::Ok(rc) => {
            if rc != 0i32 {
                return Result::Err(String::from_str("external nanoda_bin rejected merged NDJSON"));
            }
            Result::Ok(())
        }
        Result::Err(e) => Result::Err(e),
    }
}

fn run_external_lean_pcc(lean_path_dir: &str, pcc_file: &str) -> Result<(), String> with Alloc + World {
    let eff_lean_path = if !lean_path_dir.is_empty() {
        lean_path_dir
    } else {
        DEFAULT_LEAN_PATH_DIR
    };
    let lean_bin = match env::var("TL_LEAN") {
        Result::Ok(p) => if !p.is_empty() { p } else { String::from_str("lean") },
        Result::Err(_) => String::from_str("lean"),
    };
    let mut env_kv = String::with_capacity(10usize + eff_lean_path.len());
    env_kv.push_str("LEAN_PATH=");
    env_kv.push_str(eff_lean_path);

    let mut args: Vec<String> = Vec::with_capacity(4usize);
    args.push(String::from_str("/usr/bin/env"));
    args.push(env_kv);
    args.push(lean_bin);
    args.push(String::from_str(pcc_file));
    match run_exec_args(args.as_slice()) {
        Result::Ok(rc) => {
            if rc != 0i32 {
                return Result::Err(String::from_str("external lean rejected unaccelerated PCC certificate"));
            }
            Result::Ok(())
        }
        Result::Err(e) => Result::Err(e),
    }
}

fn run_deferred_materialize(
    self_exe: &str,
    unit_path: &str,
    eff_base: &str,
    pins_path: &str,
    tmp_u: &str,
    tmp_m: &str,
    tmp_pcc: &str,
) -> Result<(), String> with Alloc + World {
    let exe = if !self_exe.is_empty() {
        self_exe
    } else {
        "build/stage3/tlc"
    };
    let mut args: Vec<String> = Vec::with_capacity(14usize);
    args.push(String::from_str(exe));
    args.push(String::from_str(unit_path));
    args.push(String::from_str("--kernel"));
    args.push(String::from_str("none"));
    args.push(String::from_str("--base"));
    args.push(String::from_str(eff_base));
    args.push(String::from_str("--ndjson-out"));
    args.push(String::from_str(tmp_u));
    args.push(String::from_str("--merged-out"));
    args.push(String::from_str(tmp_m));
    args.push(String::from_str("--emit-pcc"));
    args.push(String::from_str(tmp_pcc));
    if !pins_path.is_empty() {
        args.push(String::from_str("--accel-pins"));
        args.push(String::from_str(pins_path));
    }
    match run_exec_args(args.as_slice()) {
        Result::Ok(rc) => {
            if rc != 0i32 {
                return Result::Err(String::from_str("self_exe returned non-zero status"));
            }
            Result::Ok(())
        }
        Result::Err(e) => Result::Err(e),
    }
}

// ---- Unaccelerated Tier-3 External Lean Fallback Auditor --------------------------------------------

/// Formats the canonical structured summary line:
/// `ACCEL_OWED_AUDIT store=<dir> total=N owed_replayed=K already_confirmed=M lean_pcc=P evicted=E verdict=<pass|reject> detail=<...>`.
pub fn format_owed_audit_report(store_dir: &str, rep: &OwedAuditReport) -> String with Alloc {
    let mut out = String::from_str("ACCEL_OWED_AUDIT store=");
    out.push_str(store_dir);
    out.push_str(" total=");
    push_u64_dec(&mut out, rep.total as u64);
    out.push_str(" owed_replayed=");
    push_u64_dec(&mut out, rep.owed_replayed as u64);
    out.push_str(" already_confirmed=");
    push_u64_dec(&mut out, rep.already_confirmed as u64);
    out.push_str(" lean_pcc=");
    push_u64_dec(&mut out, rep.lean_pcc_replayed as u64);
    out.push_str(" evicted=");
    push_u64_dec(&mut out, rep.evicted as u64);
    out.push_str(" verdict=");
    out.push_str(rep.verdict.as_str());
    out.push_str(" detail=");
    if rep.detail.is_empty() {
        out.push_str("ok");
    } else {
        out.push_str(rep.detail.as_str());
    }
    out
}

/// Audits every `.acc1` receipt in `<store_dir>/accel_receipts`:
/// - Verifies strict BLAKE3 integrity of each receipt and its referenced payload(s),
///   immediately evicting and failing (`rc = 4`) on any 1-bit tamper or ref-pin mismatch.
/// - For owed (`lean_confirmed=0`) receipts with deferred NDJSON (`--no-ndjson`) or deferred
///   Binary PCC (omitted `--emit-pcc`), verifies `blake3(read(unit_path)) == unit_digest`,
///   materializes the missing payloads via `self_exe` into `<store_dir>/accel_payloads/`, and
///   persists them content-addressed by BLAKE3.
/// - Replays every owed (`lean_confirmed=0`) receipt through external `tl_replay`, optional
///   `nanoda_bin` (on a deduplicated `base + unit` closed stream), and external `lean` (when
///   a `.pcc.lean` payload exists or was materialized), immediately evicting any receipt rejected
///   by Tier-3 checkers.
/// - Atomically promotes verified owed receipts to `lean_confirmed=1` with materialized hashes.
pub fn audit_owed_accel_receipts(
    store_dir: &str,
    base_path: &str,
    expected_ref_pin_sha256: &str,
    run_nanoda: bool,
    lean_path_dir: &str,
    self_exe: &str,
    pins_path: &str,
) -> (OwedAuditReport, u8) with Alloc + div + World {
    let mut rep = OwedAuditReport {
        total: 0usize,
        owed_replayed: 0usize,
        already_confirmed: 0usize,
        lean_pcc_replayed: 0usize,
        evicted: 0usize,
        verdict: String::from_str("pass"),
        detail: String::from_str("ok"),
    };

    if store_dir.is_empty() {
        rep.verdict = String::from_str("reject");
        rep.detail = String::from_str("audit_owed_accel_receipts: empty store_dir");
        return (rep, 4u8);
    }

    let eff_base = if !base_path.is_empty() {
        base_path
    } else {
        DEFAULT_BASE_NDJSON_PATH
    };

    let receipts_dir = join_2(store_dir, "accel_receipts");
    if !fs_exists(receipts_dir.as_str()) {
        return (rep, 0u8);
    }

    let entries = match read_dir_entries(receipts_dir.as_str()) {
        Result::Ok(es) => es,
        Result::Err(_) => {
            rep.verdict = String::from_str("reject");
            rep.detail = String::from_str("audit_owed_accel_receipts: failed to list accel_receipts");
            return (rep, 4u8);
        }
    };

    // Lazily load and seed the pinned base once if `run_nanoda` needs to build merged streams.
    let mut nanoda_base_loaded = false;
    let mut nanoda_base_bytes: Vec<u8> = Vec::new();
    let mut nanoda_seeded: ProcessPrelude = ProcessPrelude::new(ExportMeta::default_meta());

    for i in 0usize..entries.len() {
        let fname = entries[i].0.as_str();
        let is_dir = entries[i].1;
        if is_dir || !str_ends_with(fname, ".acc1") {
            continue;
        }
        rep.total += 1usize;
        let rpath = join_2(receipts_dir.as_str(), fname);

        // (a) Read & verify tamper-evident BLAKE3 integrity of the `.acc1` receipt.
        let raw_rec = match fs_read(rpath.as_str()) {
            Result::Ok(b) => b,
            Result::Err(_) => {
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = err_concat("tampered_accel_receipt: failed to read ", fname);
                return (rep, 4u8);
            }
        };
        let receipt = match parse_and_verify_accel_receipt(raw_rec.as_slice()) {
            Result::Ok(r) => r,
            Result::Err(err_msg) => {
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = err_msg;
                return (rep, 4u8);
            }
        };

        // (b) Enforce pinned reference SHA-256 when caller specifies one.
        if !expected_ref_pin_sha256.is_empty()
            && receipt.ref_pin_sha256.as_str() != expected_ref_pin_sha256
        {
            let _ = remove_file(rpath.as_str());
            rep.evicted += 1usize;
            rep.verdict = String::from_str("reject");
            let mut msg = String::from_str("accel_ref_pin_mismatch: ");
            msg.push_str(fname);
            msg.push_str(" pin=");
            msg.push_str(receipt.ref_pin_sha256.as_str());
            rep.detail = msg;
            return (rep, 4u8);
        }

        let unit_deferred = receipt.unit_ndjson_hash.as_str() == "deferred";
        let pcc_deferred = receipt.pcc_lean_hash.as_str() == "deferred";
        let mut eff_unit_hash = receipt.unit_ndjson_hash.clone();
        let mut eff_unit_path = String::new();
        let mut eff_unit_bytes: Vec<u8> = Vec::new();
        let mut eff_pcc_hash = receipt.pcc_lean_hash.clone();
        let mut eff_pcc_path = String::new();
        let mut has_pcc = !pcc_deferred && receipt.pcc_lean_hash.as_str() != "none";

        // (c) Verify referenced materialized unit NDJSON payload exists and matches `unit_ndjson_hash`.
        if !unit_deferred {
            let up = join_payload_file(store_dir, receipt.unit_ndjson_hash.as_str(), ".ndjson");
            let ubs = match fs_read(up.as_str()) {
                Result::Ok(b) => b,
                Result::Err(_) => {
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = err_concat("tampered_accel_payload: missing unit ndjson for ", fname);
                    return (rep, 4u8);
                }
            };
            let actual_unit_hex = digest_to_hex(&blake3_hash(ubs.as_slice()));
            if actual_unit_hex.as_str() != receipt.unit_ndjson_hash.as_str() {
                let _ = remove_file(up.as_str());
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = err_concat("tampered_accel_payload: unit ndjson blake3 mismatch for ", fname);
                return (rep, 4u8);
            }
            eff_unit_path = up;
            eff_unit_bytes = ubs;
        }

        // Also verify referenced materialized `.pcc.lean` payload integrity whenever present.
        if has_pcc {
            let pp = join_payload_file(store_dir, receipt.pcc_lean_hash.as_str(), ".pcc.lean");
            let pcc_bytes = match fs_read(pp.as_str()) {
                Result::Ok(b) => b,
                Result::Err(_) => {
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = err_concat("tampered_accel_payload: missing pcc lean for ", fname);
                    return (rep, 4u8);
                }
            };
            let actual_pcc_hex = digest_to_hex(&blake3_hash(pcc_bytes.as_slice()));
            if actual_pcc_hex.as_str() != receipt.pcc_lean_hash.as_str() {
                let _ = remove_file(pp.as_str());
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = err_concat("tampered_accel_payload: pcc lean blake3 mismatch for ", fname);
                return (rep, 4u8);
            }
            eff_pcc_path = pp;
        }

        // (d) Already confirmed by external Tier-3 Lean fallback -> payloads verified intact.
        if receipt.lean_confirmed == 1u8 {
            rep.already_confirmed += 1usize;
            continue;
        }

        // (e0) Materialize any deferred payloads (`--no-ndjson` or omitted `--emit-pcc`) after
        //      verifying `blake3(read(unit_path)) == receipt.unit_digest`.
        if unit_deferred || pcc_deferred {
            let src_bytes = match fs_read(receipt.unit_path.as_str()) {
                Result::Ok(b) => b,
                Result::Err(_) => {
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = String::from_str("tampered_accel_source: source blake3 mismatch");
                    return (rep, 4u8);
                }
            };
            let actual_src_hex = digest_to_hex(&blake3_hash(src_bytes.as_slice()));
            if actual_src_hex.as_str() != receipt.unit_digest.as_str() {
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = String::from_str("tampered_accel_source: source blake3 mismatch");
                return (rep, 4u8);
            }

            let payloads_dir = join_2(store_dir, "accel_payloads");
            if let Result::Err(_) = create_dir_all(payloads_dir.as_str()) {
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = String::from_str("deferred_materialize_failed: failed to create accel_payloads dir");
                return (rep, 4u8);
            }

            let tmp_u = join_3(store_dir, "accel_payloads", "_mat_unit.ndjson");
            let tmp_m = join_3(store_dir, "accel_payloads", "_mat_merged.ndjson");
            let tmp_pcc = join_3(store_dir, "accel_payloads", "_mat_cert.pcc.lean");
            let _ = remove_file(tmp_u.as_str());
            let _ = remove_file(tmp_m.as_str());
            let _ = remove_file(tmp_pcc.as_str());

            if let Result::Err(me) = run_deferred_materialize(
                self_exe,
                receipt.unit_path.as_str(),
                eff_base,
                pins_path,
                tmp_u.as_str(),
                tmp_m.as_str(),
                tmp_pcc.as_str(),
            ) {
                let _ = remove_file(tmp_u.as_str());
                let _ = remove_file(tmp_m.as_str());
                let _ = remove_file(tmp_pcc.as_str());
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = err_concat("deferred_materialize_failed: ", me.as_str());
                return (rep, 4u8);
            }

            if unit_deferred {
                let u_bs = match fs_read(tmp_u.as_str()) {
                    Result::Ok(b) => b,
                    Result::Err(_) => {
                        let _ = remove_file(tmp_u.as_str());
                        let _ = remove_file(tmp_m.as_str());
                        let _ = remove_file(tmp_pcc.as_str());
                        let _ = remove_file(rpath.as_str());
                        rep.evicted += 1usize;
                        rep.verdict = String::from_str("reject");
                        rep.detail = String::from_str("deferred_materialize_failed: missing materialized unit ndjson");
                        return (rep, 4u8);
                    }
                };
                if u_bs.is_empty() {
                    let _ = remove_file(tmp_u.as_str());
                    let _ = remove_file(tmp_m.as_str());
                    let _ = remove_file(tmp_pcc.as_str());
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = String::from_str("deferred_materialize_failed: empty materialized unit ndjson");
                    return (rep, 4u8);
                }
                let uh = digest_to_hex(&blake3_hash(u_bs.as_slice()));
                let up = join_payload_file(store_dir, uh.as_str(), ".ndjson");
                if let Result::Err(_) = write_atomic(up.as_str(), u_bs.as_slice()) {
                    let _ = remove_file(tmp_u.as_str());
                    let _ = remove_file(tmp_m.as_str());
                    let _ = remove_file(tmp_pcc.as_str());
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = String::from_str("deferred_materialize_failed: failed to persist materialized unit ndjson");
                    return (rep, 4u8);
                }
                eff_unit_hash = uh;
                eff_unit_path = up;
                eff_unit_bytes = u_bs;
            }

            if pcc_deferred {
                let p_bs = match fs_read(tmp_pcc.as_str()) {
                    Result::Ok(b) => b,
                    Result::Err(_) => {
                        let _ = remove_file(tmp_u.as_str());
                        let _ = remove_file(tmp_m.as_str());
                        let _ = remove_file(tmp_pcc.as_str());
                        let _ = remove_file(rpath.as_str());
                        rep.evicted += 1usize;
                        rep.verdict = String::from_str("reject");
                        rep.detail = String::from_str("deferred_materialize_failed: missing materialized pcc lean");
                        return (rep, 4u8);
                    }
                };
                if p_bs.is_empty() {
                    let _ = remove_file(tmp_u.as_str());
                    let _ = remove_file(tmp_m.as_str());
                    let _ = remove_file(tmp_pcc.as_str());
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = String::from_str("deferred_materialize_failed: empty materialized pcc lean");
                    return (rep, 4u8);
                }
                let ph = digest_to_hex(&blake3_hash(p_bs.as_slice()));
                let pp = join_payload_file(store_dir, ph.as_str(), ".pcc.lean");
                if let Result::Err(_) = write_atomic(pp.as_str(), p_bs.as_slice()) {
                    let _ = remove_file(tmp_u.as_str());
                    let _ = remove_file(tmp_m.as_str());
                    let _ = remove_file(tmp_pcc.as_str());
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = String::from_str("deferred_materialize_failed: failed to persist materialized pcc lean");
                    return (rep, 4u8);
                }
                eff_pcc_hash = ph;
                eff_pcc_path = pp;
                has_pcc = true;
            }

            let _ = remove_file(tmp_u.as_str());
            let _ = remove_file(tmp_m.as_str());
            let _ = remove_file(tmp_pcc.as_str());
        }

        // (e) Owed (`lean_confirmed == 0`) -> replay via unaccelerated Tier-3 external checkers!
        if let Result::Err(e) = run_external_tl_replay(eff_base, eff_unit_path.as_str()) {
            let _ = remove_file(rpath.as_str());
            rep.evicted += 1usize;
            rep.verdict = String::from_str("reject");
            rep.detail = err_concat("lean_fallback_rejected: ", e.as_str());
            return (rep, 4u8);
        }

        if run_nanoda {
            if !nanoda_base_loaded {
                let (bb, sp) = match load_base_ndjson(eff_base) {
                    Result::Ok(pair) => pair,
                    Result::Err(e) => {
                        let _ = remove_file(rpath.as_str());
                        rep.evicted += 1usize;
                        rep.verdict = String::from_str("reject");
                        rep.detail = err_concat("nanoda_fallback_rejected: ", e.as_str());
                        return (rep, 4u8);
                    }
                };
                let mut seeded = ProcessPrelude::new(ExportMeta::default_meta());
                if let Result::Err(_) = seeded.seed_pinned_base(bb.as_slice(), &sp) {
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = String::from_str("nanoda_fallback_rejected: failed to seed base NDJSON for nanoda");
                    return (rep, 4u8);
                }
                nanoda_base_bytes = bb;
                nanoda_seeded = seeded;
                nanoda_base_loaded = true;
            }

            let merged_bytes = match merge_base_and_unit_ndjson(
                nanoda_base_bytes.as_slice(),
                &nanoda_seeded,
                eff_unit_bytes.as_slice(),
            ) {
                Result::Ok(m) => m,
                Result::Err(e) => {
                    let _ = remove_file(rpath.as_str());
                    rep.evicted += 1usize;
                    rep.verdict = String::from_str("reject");
                    rep.detail = err_concat("nanoda_fallback_rejected: ", e.as_str());
                    return (rep, 4u8);
                }
            };
            let merged_tmp = join_3(store_dir, "accel_payloads", "_audit_merged.ndjson");
            if let Result::Err(_) = write_atomic(merged_tmp.as_str(), merged_bytes.as_slice()) {
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = String::from_str("nanoda_fallback_rejected: failed to write _audit_merged.ndjson");
                return (rep, 4u8);
            }
            let nanoda_res = run_external_nanoda(merged_tmp.as_str());
            let _ = remove_file(merged_tmp.as_str());
            if let Result::Err(e) = nanoda_res {
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = err_concat("nanoda_fallback_rejected: ", e.as_str());
                return (rep, 4u8);
            }
        }

        if has_pcc {
            if let Result::Err(e) = run_external_lean_pcc(lean_path_dir, eff_pcc_path.as_str()) {
                let _ = remove_file(rpath.as_str());
                rep.evicted += 1usize;
                rep.verdict = String::from_str("reject");
                rep.detail = err_concat("lean_fallback_rejected: ", e.as_str());
                return (rep, 4u8);
            }
        }

        // All Tier-3 external checkers accepted -> atomically promote receipt to `lean_confirmed=1`
        // with materialized 64-hex payload hashes and a freshly computed `receipt_blake3`.
        let confirmed_bytes = serialize_accel_receipt(
            receipt.unit_path.as_str(),
            eff_unit_hash.as_str(),
            receipt.accel_id.as_str(),
            receipt.ref_pin_sha256.as_str(),
            eff_unit_hash.as_str(),
            eff_pcc_hash.as_str(),
            1u8,
        );
        if let Result::Err(_) = write_atomic(rpath.as_str(), confirmed_bytes.as_slice()) {
            rep.verdict = String::from_str("reject");
            rep.detail = err_concat("audit_owed_accel_receipts: failed to persist confirmed receipt ", fname);
            return (rep, 4u8);
        }
        rep.owed_replayed += 1usize;
        if has_pcc {
            rep.lean_pcc_replayed += 1usize;
        }
    }

    (rep, 0u8)
}
