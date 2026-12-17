//! Certified zero-cost effect benchmark pair: tail-resumptive `Diag` effect loop within 1–2% of C
//! in instructions retired (`tests/zero_cost/effect_diag_loop.tl`).
//!
//! Backs `tools/benches/runner.tl` and `tools/benches/cost_sync.tl`:
//! - Declares a tail-resumptive diagnostic effect `Diag` (`#[derive(Recorder)]`) performed inside
//!   a tight byte-scanning loop (`scan_with_diag`), handled statically without heap allocation in
//!   `diag_loop_handled`.
//! - Compares `diag_loop_handled` against its hand-written effect-free twin `diag_loop_direct`
//!   (equivalent to a tight C loop), asserting functional equivalence for all byte slices and
//!   retired instructions within 1–2% (`ZERO_COST_MAX_RATIO_MILLI = 1020`).

#![oracle(pass)]
#![run(0)]

use derive::recorder::Recorder;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::cmp::View;
use tools::benches::runner::{ZERO_COST_MAX_RATIO_MILLI, ZeroCostTwinSpec};

// ---- Tail-Resumptive `Diag` Effect ------------------------------------------------------------------

/// Compact `Copy` diagnostic event reported on flagged input bytes (`b >= 0x80u8`).
pub struct DiagEvent {
    /// Byte value that triggered the diagnostic (`0x80..=0xff`).
    pub code: u32,
    /// Byte offset inside the scanned buffer.
    pub offset: u32,
}

impl Copy for DiagEvent {
    open(pub) fn copy(&self) -> (r: DiagEvent)
        ensures r == *self
    {
        DiagEvent { code: self.code, offset: self.offset }
    }
}

impl Eq for DiagEvent {
    open(pub) fn eq(&self, other: &DiagEvent) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.code == other.code && self.offset == other.offset
    }
    law eq_spec(a, b) by crush([DiagEvent::eq]);
}

/// Tail-resumptive diagnostic effect; compiles to a direct call or inline arm under static `handle`.
#[derive(Recorder)]
pub effect Diag {
    /// Reports one diagnostic event and always resumes.
    fn report(ev: DiagEvent);
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Counts ASCII bytes (`b < 0x80u8`) in `bs: Seq<u8>`.
pub open(pub) ghost fn spec_valid_count(bs: Seq<u8>) -> u64
    decreases bs.len()
{
    if bs.len() == 0 {
        0u64
    } else {
        let last = bs.index_at(bs.len() - 1);
        let prev = spec_valid_count(bs.subrange(0, bs.len() - 1));
        if last < 0x80u8 { prev.wrapping_add(1u64) } else { prev }
    }
}

/// Wrapping sum of diagnostic byte codes (`b >= 0x80u8`) in `bs: Seq<u8>`.
pub open(pub) ghost fn spec_diag_code_sum(bs: Seq<u8>) -> u64
    decreases bs.len()
{
    if bs.len() == 0 {
        0u64
    } else {
        let last = bs.index_at(bs.len() - 1);
        let prev = spec_diag_code_sum(bs.subrange(0, bs.len() - 1));
        if last >= 0x80u8 { prev.wrapping_add(last as u64) } else { prev }
    }
}

/// Wrapping sum of `ev.code` across a recorded `Diag` event log.
pub open(pub) ghost fn spec_diag_log_sum(log: Seq<DiagEvent>) -> u64
    decreases log.len()
{
    if log.len() == 0 {
        0u64
    } else {
        let last = log.index_at(log.len() - 1);
        spec_diag_log_sum(log.subrange(0, log.len() - 1)).wrapping_add(last.code as u64)
    }
}

// ---- Certified Zero-Cost Pair: Tail-Resumptive `Diag` Loop vs Direct Loop Twin ----------------------

/// Effectful scanner performing `Diag::report` on every non-ASCII byte (`b >= 0x80u8`).
pub open(pub) fn scan_with_diag(bytes: &[u8]) -> (valid_count: u64) with Diag
    ensures valid_count == spec_valid_count(bytes.view())
{
    let mut valid_count: u64 = 0u64;
    for i in 0usize..bytes.len()
        invariant valid_count == spec_valid_count(bytes.view().subrange(0, i as Nat))
    {
        let b = bytes[i];
        if b < 0x80u8 {
            valid_count = valid_count.wrapping_add(1u64);
        } else {
            Diag::report(DiagEvent { code: b as u32, offset: u32::truncate(i) });
        }
    }
    valid_count
}

/// Abstract twin: runs `scan_with_diag(bytes)` under a static zero-allocation tail-resumptive
/// `handle` accumulating `diag_sum`, returning `(valid_count, diag_sum)`.
///
/// Certified zero-cost target paired with `diag_loop_direct` (`[bench::effect_diag_loop]`).
pub fn diag_loop_handled(bytes: &[u8]) -> (res: (u64, u64))
    ensures res.0 == spec_valid_count(bytes.view())
    ensures res.1 == spec_diag_code_sum(bytes.view())
{
    let mut diag_sum: u64 = 0u64;
    let valid_count = handle scan_with_diag(bytes) with {
        Diag::report(ev) => {
            diag_sum = diag_sum.wrapping_add(ev.code as u64);
            resume
        }
    };
    (valid_count, diag_sum)
}

/// Hand-written direct twin (equivalent to C): scans `bytes` in a single loop with no effect.
pub fn diag_loop_direct(bytes: &[u8]) -> (res: (u64, u64))
    ensures res.0 == spec_valid_count(bytes.view())
    ensures res.1 == spec_diag_code_sum(bytes.view())
{
    let mut valid_count: u64 = 0u64;
    let mut diag_sum: u64 = 0u64;
    for i in 0usize..bytes.len()
        invariant valid_count == spec_valid_count(bytes.view().subrange(0, i as Nat))
        invariant diag_sum == spec_diag_code_sum(bytes.view().subrange(0, i as Nat))
    {
        let b = bytes[i];
        if b < 0x80u8 {
            valid_count = valid_count.wrapping_add(1u64);
        } else {
            diag_sum = diag_sum.wrapping_add(b as u64);
        }
    }
    (valid_count, diag_sum)
}

/// Canonical `ZeroCostTwinSpec` registered with `tools::benches::runner` for
/// `[bench::effect_diag_loop]` (strictly within 2% = `1020` milli-ratio vs C).
pub fn zero_cost_twin_spec() -> (spec: ZeroCostTwinSpec) with Alloc
    ensures !spec.require_code_equiv && spec.max_ratio_milli == ZERO_COST_MAX_RATIO_MILLI
{
    ZeroCostTwinSpec {
        abstract_symbol: String::from_str("diag_loop_handled"),
        handwritten_symbol: String::from_str("diag_loop_direct"),
        require_code_equiv: false,
        max_ratio_milli: ZERO_COST_MAX_RATIO_MILLI,
    }
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Runs both `diag_loop_handled` and `diag_loop_direct` on a 16-byte buffer containing 12 ASCII
/// bytes and 4 flagged bytes (`0x80 + 0x90 + 0xa0 + 0xff = 687`), checking exact agreement.
pub fn main() -> u8 {
    let sample: [u8; 16] = [
        b't', b'a', b'c', b't', 0x80u8, b'l', b'v', b'2',
        0x90u8, b'z', b'e', 0xa0u8, b'r', b'o', b'!', 0xffu8,
    ];
    let r_handled = diag_loop_handled(sample.as_slice());
    let r_direct = diag_loop_direct(sample.as_slice());
    if r_handled.0 != r_direct.0
        || r_handled.1 != r_direct.1
        || r_handled.0 != 12u64
        || r_handled.1 != 687u64
    {
        return 1u8;
    }
    0u8
}

// ---- Functional Equivalence Laws --------------------------------------------------------------------

/// `diag_loop_handled` and `diag_loop_direct` compute identical `(valid_count, diag_sum)` pairs
/// for every input byte slice `bytes`.
pub law diag_handled_equals_direct(bytes: &[u8])
    ensures diag_loop_handled(bytes) == diag_loop_direct(bytes)
    by crush([diag_loop_handled::ensures(bytes), diag_loop_direct::ensures(bytes)]);

/// Recording `scan_with_diag` via derived `Diag::recorder()` observes the exact same valid count
/// and diagnostic code sum as `diag_loop_direct`.
pub law diag_recorder_matches_direct(bytes: &[u8])
    ensures {
        let obs = Diag::recorder().observe(|| scan_with_diag(bytes));
        obs.value == spec_valid_count(bytes.view())
            && spec_diag_log_sum(obs.log) == spec_diag_code_sum(bytes.view())
    }
    by crush([scan_with_diag, spec_valid_count, spec_diag_code_sum, spec_diag_log_sum]);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body, diag_loop_handled::body, diag_loop_direct::body]);
