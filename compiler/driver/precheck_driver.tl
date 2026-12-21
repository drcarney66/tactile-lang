//! Executable host driver for L0 `tcb::checker::precheck::precheck_closed_stream`
//! (`compiler/driver/precheck_driver.tl`).
//!
//! Installs an `Alloc`-backed `PrecheckHeap` handler over the pure-L0 `precheck_closed_stream`
//! validator with the pinned Lean 4.35.0 `Init` base closure parameters from
//! `tcb/checker/base/manifest.toml`.

use lang::bool::bool;
use lang::int::{u8, u32, u64, usize};
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::os::fs::read as fs_read;
use tcb::checker::precheck::{
    PinnedBaseSpec, PrecheckErr, PrecheckHeap, PrecheckSummary, precheck_closed_stream,
};
use tcb::spec::prims::{d256, well_known_entry};

/// Returns the pinned Lean 4.35.0 `Init` base closure specification
/// (`tcb/checker/base/manifest.toml`: 18,533 records, 481 decl records, SHA-256
/// `4f17326c8ee0ad238da406390f4b9c10f1f1b04ee07a4c3d51d265342694748f`).
pub fn pinned_init_base_spec() -> PinnedBaseSpec {
    PinnedBaseSpec {
        decl_records_count: 481u64,
        ndjson_records_count: 18533u64,
        ndjson_sha256: d256(
            0x4f17326c8ee0ad23u64,
            0x8da406390f4b9c10u64,
            0xf1f1b04ee07a4c3du64,
            0x51d265342694748fu64,
        ),
    }
}

/// Appends decimal representation of `v` onto `out`.
fn append_u64_dec(out: &mut String, v: u64) with Alloc {
    if v == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: Vec<u8> = Vec::new();
    let mut cur = v;
    while cur > 0u64
        decreases cur
    {
        let rem = u8::truncate(cur % 10u64);
        digits.push(b'0' + rem);
        cur /= 10u64;
    }
    let mut i = digits.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        let b = digits[i];
        let c = match b {
            b'0' => '0',
            b'1' => '1',
            b'2' => '2',
            b'3' => '3',
            b'4' => '4',
            b'5' => '5',
            b'6' => '6',
            b'7' => '7',
            b'8' => '8',
            _ => '9',
        };
        out.push(c);
    }
}

/// Formats a `PrecheckErr` into a human-readable diagnostic detail string.
pub fn format_precheck_err(err: &PrecheckErr) -> String with Alloc {
    let mut out = String::new();
    match err {
        PrecheckErr::EmptyStream => out.push_str("empty-stream"),
        PrecheckErr::MissingMetaHeader => out.push_str("missing-meta-header"),
        PrecheckErr::UnsupportedFormatVersion { line } => {
            out.push_str("unsupported-format-version line=");
            append_u64_dec(&mut out, *line);
        }
        PrecheckErr::SecondMetaHeader { line } => {
            out.push_str("second-meta-header line=");
            append_u64_dec(&mut out, *line);
        }
        PrecheckErr::MalformedJson { line } => {
            out.push_str("malformed-json line=");
            append_u64_dec(&mut out, *line);
        }
        PrecheckErr::UnsupportedMdata { line } => {
            out.push_str("unsupported-mdata line=");
            append_u64_dec(&mut out, *line);
        }
        PrecheckErr::TruncatedAfterTableRecords { line } => {
            out.push_str("truncated-after-table-records line=");
            append_u64_dec(&mut out, *line);
        }
        PrecheckErr::NonMonotonicId { line, expected, found } => {
            out.push_str("non-monotonic-id line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" expected=");
            append_u64_dec(&mut out, *expected);
            out.push_str(" found=");
            append_u64_dec(&mut out, *found);
        }
        PrecheckErr::DanglingId { line, referenced } => {
            out.push_str("dangling-id line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" ref=");
            append_u64_dec(&mut out, *referenced);
        }
        PrecheckErr::DuplicateNameRecord { line, id } => {
            out.push_str("duplicate-name-record line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" id=");
            append_u64_dec(&mut out, *id as u64);
        }
        PrecheckErr::BVarIndexOverflow { line, idx } => {
            out.push_str("bvar-index-overflow line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" idx=");
            append_u64_dec(&mut out, *idx);
        }
        PrecheckErr::NatLiteralInvalid { line } => {
            out.push_str("nat-literal-invalid line=");
            append_u64_dec(&mut out, *line);
        }
        PrecheckErr::NatLiteralExceeds4KBit { line, digits } => {
            out.push_str("nat-literal-exceeds-4kbit line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" digits=");
            append_u64_dec(&mut out, *digits as u64);
        }
        PrecheckErr::OmittedOrShortBase { found_records, required_records } => {
            out.push_str("omitted-or-short-base found=");
            append_u64_dec(&mut out, *found_records);
            out.push_str(" required=");
            append_u64_dec(&mut out, *required_records);
        }
        PrecheckErr::BaseHashMismatch { actual: _ } => {
            out.push_str("base-hash-mismatch");
        }
        PrecheckErr::BaseDeclCountMismatch { expected, found } => {
            out.push_str("base-decl-count-mismatch expected=");
            append_u64_dec(&mut out, *expected);
            out.push_str(" found=");
            append_u64_dec(&mut out, *found);
        }
        PrecheckErr::BaseNameRedeclared { line, name_id } => {
            out.push_str("base-name-redeclared line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" name_id=");
            append_u64_dec(&mut out, *name_id as u64);
        }
        PrecheckErr::DuplicateDeclaration { line, name_id } => {
            out.push_str("duplicate-declaration line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" name_id=");
            append_u64_dec(&mut out, *name_id as u64);
        }
        PrecheckErr::UnsafeOrPartialDecl { line, in_base } => {
            out.push_str("unsafe-or-partial-decl line=");
            append_u64_dec(&mut out, *line);
            if *in_base {
                out.push_str(" in_base=true");
            } else {
                out.push_str(" in_base=false");
            }
        }
        PrecheckErr::UnpermittedBaseAxiom { line, name_id } => {
            out.push_str("unpermitted-base-axiom line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" name_id=");
            append_u64_dec(&mut out, *name_id as u64);
        }
        PrecheckErr::UnitDeclaredAxiom { line, name_id } => {
            out.push_str("unit-declared-axiom line=");
            append_u64_dec(&mut out, *line);
            out.push_str(" name_id=");
            append_u64_dec(&mut out, *name_id as u64);
        }
        PrecheckErr::MissingWellKnown { wk } => {
            out.push_str("missing-well-known key_len=");
            let entry = well_known_entry(wk);
            append_u64_dec(&mut out, entry.key.len() as u64);
        }
        PrecheckErr::WellKnownHashMismatch { wk } => {
            out.push_str("well-known-hash-mismatch key_len=");
            let entry = well_known_entry(wk);
            append_u64_dec(&mut out, entry.key.len() as u64);
        }
    }
    out
}

/// Runs `tcb::checker::precheck::precheck_closed_stream` over `src` with an explicit `base`
/// specification under an `Alloc`-backed `PrecheckHeap` handler, returning
/// `(ok, detail, total_records, base_decls, unit_decls)`.
pub fn run_precheck_ndjson_with_spec(
    src: &[u8],
    base: &PinnedBaseSpec,
) -> (bool, String, u64, u64, u64) with Alloc {
    let mut u8_bufs: Vec<Vec<u8>> = Vec::new();
    let mut u32_bufs: Vec<Vec<u32>> = Vec::new();
    let mut u64_bufs: Vec<Vec<u64>> = Vec::new();

    let res: Result<PrecheckSummary, PrecheckErr> = handle {
        precheck_closed_stream(src, base)
    } with {
        PrecheckHeap::u8_new() => {
            let h = u32::truncate(u8_bufs.len());
            u8_bufs.push(Vec::new());
            resume h
        }
        PrecheckHeap::u8_filled(n, val) => {
            let h = u32::truncate(u8_bufs.len());
            u8_bufs.push(Vec::filled(n, val));
            resume h
        }
        PrecheckHeap::u8_len(h) => {
            let n = u8_bufs[h as usize].len();
            resume n
        }
        PrecheckHeap::u8_push(h, v) => {
            u8_bufs.update(h as usize, |buf| {
                buf.push(v);
            });
            resume
        }
        PrecheckHeap::u8_get(h, i) => {
            let v = u8_bufs[h as usize][i];
            resume v
        }
        PrecheckHeap::u8_set(h, i, v) => {
            u8_bufs.update(h as usize, |buf| {
                buf.update(i, |slot| {
                    *slot = v;
                });
            });
            resume
        }
        PrecheckHeap::u8_clear(h) => {
            u8_bufs.update(h as usize, |buf| {
                buf.clear();
            });
            resume
        }
        PrecheckHeap::u32_new() => {
            let h = u32::truncate(u32_bufs.len());
            u32_bufs.push(Vec::new());
            resume h
        }
        PrecheckHeap::u32_filled(n, val) => {
            let h = u32::truncate(u32_bufs.len());
            u32_bufs.push(Vec::filled(n, val));
            resume h
        }
        PrecheckHeap::u32_len(h) => {
            let n = u32_bufs[h as usize].len();
            resume n
        }
        PrecheckHeap::u32_push(h, v) => {
            u32_bufs.update(h as usize, |buf| {
                buf.push(v);
            });
            resume
        }
        PrecheckHeap::u32_get(h, i) => {
            let v = u32_bufs[h as usize][i];
            resume v
        }
        PrecheckHeap::u32_set(h, i, v) => {
            u32_bufs.update(h as usize, |buf| {
                buf.update(i, |slot| {
                    *slot = v;
                });
            });
            resume
        }
        PrecheckHeap::u32_clear(h) => {
            u32_bufs.update(h as usize, |buf| {
                buf.clear();
            });
            resume
        }
        PrecheckHeap::u64_new() => {
            let h = u32::truncate(u64_bufs.len());
            u64_bufs.push(Vec::new());
            resume h
        }
        PrecheckHeap::u64_len(h) => {
            let n = u64_bufs[h as usize].len();
            resume n
        }
        PrecheckHeap::u64_push(h, v) => {
            u64_bufs.update(h as usize, |buf| {
                buf.push(v);
            });
            resume
        }
        PrecheckHeap::u64_get(h, i) => {
            let v = u64_bufs[h as usize][i];
            resume v
        }
    };

    match &res {
        Result::Ok(s) => (
            true,
            String::from_str("ok"),
            s.total_records,
            s.base_declarations,
            s.unit_declarations,
        ),
        Result::Err(e) => (false, format_precheck_err(e), 0u64, 0u64, 0u64),
    }
}

/// Runs `tcb::checker::precheck::precheck_closed_stream` over `src` with the pinned
/// `init_closure.ndjson` `PinnedBaseSpec`, returning
/// `(ok, detail, total_records, base_decls, unit_decls)`.
pub fn run_precheck_ndjson_bytes(src: &[u8]) -> (bool, String, u64, u64, u64) with Alloc {
    let spec = pinned_init_base_spec();
    run_precheck_ndjson_with_spec(src, &spec)
}

/// Reads an NDJSON file at `path` and runs `precheck_closed_stream` on it with the pinned
/// `Init` base closure spec, returning `(ok, detail)`.
pub fn precheck_file(path: &str) -> (bool, String) with World + Alloc + div {
    let bytes = match fs_read(path) {
        Result::Ok(b) => b,
        Result::Err(_) => return (false, String::from_str("io-read-error")),
    };
    let (ok, detail, total_rec, base_decls, unit_decls) =
        run_precheck_ndjson_bytes(bytes.as_slice());
    if ok {
        let mut msg = String::from_str("ok records=");
        append_u64_dec(&mut msg, total_rec);
        msg.push_str(" base_decls=");
        append_u64_dec(&mut msg, base_decls);
        msg.push_str(" unit_decls=");
        append_u64_dec(&mut msg, unit_decls);
        (true, msg)
    } else {
        (false, detail)
    }
}
