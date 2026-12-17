//! `KernelView` 64 MiB stack-floor boundary fixture: strictly over the depth limit
//! (`tests/checker_corpus/depth_over_limit.tl`).
//!
//! Companion to `tests/checker_corpus/depth_under_limit.tl`:
//! - Models a term whose recursion depth exceeds the 64 MiB (`LL_DEFAULT_STACK_BUDGET_BYTES`)
//!   recursion floor while remaining far inside the 128 MiB worker thread stack
//!   (`LL_DEFAULT_WORKER_STACK_BYTES`), so `ll-ffi` hits its dynamic stack floor cleanly and
//!   returns `LL_LIMIT` (`FfiStatus::Limit`) rather than crashing with `SIGSEGV` / `SIGABRT`.
//! - Verifies that `decode_status(LL_LIMIT) == FfiStatus::Limit`, that `FfiStatus::Limit` maps
//!   to the deterministic `STEP_BUDGET_TRAP_CODE` (`0x5354u16`), that `classify_supervised_exit`
//!   refuses both `too deep` resource limits and `SIGABRT` (`0x0006` / `0x0086`, exit byte `0`),
//!   and that `DEPTH_UNDER_LIMIT < DEPTH_OVER_LIMIT`.

#![oracle(pass)]
#![run(0)]

use kernel::ffi::{
    FfiStatus, LL_DEFAULT_STACK_BUDGET_BYTES, LL_DEFAULT_WORKER_STACK_BYTES, LL_LIMIT,
    LlStackFloor, decode_status, stack_floor_sufficient,
};
use kernel::receipts::{SupervisedExitClass, classify_supervised_exit, exit_class_is_accepted};
use lang::bool::bool;
use lang::int::{u8, u32, u64, usize};
use std::effect::STEP_BUDGET_TRAP_CODE;
use tcb::checker::supervisor::{CheckerKind, SIG_ABRT};

// ---- Over-Limit Stack-Floor Boundary Parameters (`kc`) ----------------------------------------------

/// Conservative per-recursion-frame stack usage in `learn-lean`'s `Cx::whnf` (`512` bytes/frame).
pub const BYTES_PER_REC_FRAME: u64 = 512u64;

/// Maximum recursion frames fitting strictly inside the 64 MiB budget (`131_072` frames).
pub const MAX_SAFE_REC_FRAMES: u64 = LL_DEFAULT_STACK_BUDGET_BYTES / BYTES_PER_REC_FRAME;

/// Under-limit reference depth (`130_048` frames, matching `depth_under_limit.tl`).
pub const DEPTH_UNDER_LIMIT: u64 = MAX_SAFE_REC_FRAMES - 1_024u64;

/// Over-limit boundary depth (`131_072 + 1_024 = 132_096` frames: 512 KiB past the 64 MiB floor,
/// still well inside the 128 MiB worker thread stack so the guard stops cleanly without faulting).
pub const DEPTH_OVER_LIMIT: u64 = MAX_SAFE_REC_FRAMES + 1_024u64;

/// Estimates total recursion stack bytes required by a term of `frames` recursion frames.
pub open(pub) fn estimated_stack_bytes(frames: u64) -> (bytes: u64)
    requires frames <= (u64::MAX / BYTES_PER_REC_FRAME)
    ensures bytes == frames * BYTES_PER_REC_FRAME
{
    frames * BYTES_PER_REC_FRAME
}

/// Constructs a dynamic `LlStackFloor` for a 128 MiB worker thread with a 64 MiB recursion budget.
pub open(pub) fn sample_worker_stack_floor() -> (f: LlStackFloor)
    ensures stack_floor_sufficient(f)
    ensures ((f.entry_sp as Nat) - (f.effective_floor as Nat)) == (LL_DEFAULT_STACK_BUDGET_BYTES as Nat)
    ensures ((f.entry_sp as Nat) - (f.thread_stack_lo as Nat)) == ((LL_DEFAULT_WORKER_STACK_BYTES - 4096u64) as Nat)
{
    let thread_lo: usize = 0x0001_0000_0000usize;
    let worker_top: usize = thread_lo + (LL_DEFAULT_WORKER_STACK_BYTES as usize);
    let entry_sp: usize = worker_top - 4096usize;
    let effective_floor: usize = entry_sp - (LL_DEFAULT_STACK_BUDGET_BYTES as usize);
    LlStackFloor {
        thread_stack_lo: thread_lo,
        entry_sp,
        effective_floor,
        budget_bytes: LL_DEFAULT_STACK_BUDGET_BYTES,
    }
}

/// Evaluates the Stage 2 `KernelView` stack-floor guard for a query requiring `frames` frames:
/// returns `FfiStatus::Ok` iff the recursion fits above `floor.effective_floor`, and
/// `FfiStatus::Limit` once `effective_floor` is crossed (never overflowing `thread_stack_lo`).
pub open(pub) fn check_query_depth_guard(frames: u64, floor: LlStackFloor) -> (st: FfiStatus)
    requires frames <= (u64::MAX / BYTES_PER_REC_FRAME)
    requires floor.entry_sp >= floor.effective_floor
    ensures (st == FfiStatus::Ok)
        <==> ((estimated_stack_bytes(frames) as Nat) <= ((floor.entry_sp as Nat) - (floor.effective_floor as Nat)))
    ensures (st == FfiStatus::Limit)
        <==> ((estimated_stack_bytes(frames) as Nat) > ((floor.entry_sp as Nat) - (floor.effective_floor as Nat)))
{
    if estimated_stack_bytes(frames) <= ((floor.entry_sp - floor.effective_floor) as u64) {
        FfiStatus::Ok
    } else {
        FfiStatus::Limit
    }
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Verifies the over-limit `KernelView` boundary:
/// 1. `DEPTH_OVER_LIMIT` crosses the 64 MiB `effective_floor` while staying strictly above
///    `thread_stack_lo` (128 MiB thread stack), so the guard stops cleanly with `FfiStatus::Limit`;
/// 2. `decode_status(LL_LIMIT) == FfiStatus::Limit` and `STEP_BUDGET_TRAP_CODE == 0x5354u16`;
/// 3. External `lean-gen` exit `1` with `"too deep"` stderr classifies as `SupervisedExitClass::Limit`
///    (never `Accepted`), and raw `SIGABRT` (`0x0006`, exit byte `0`) classifies as `KilledBySignal`.
pub fn main() -> u8 {
    let floor = sample_worker_stack_floor();
    let needed = estimated_stack_bytes(DEPTH_OVER_LIMIT);

    // Must exceed the 64 MiB floor yet stay well inside the 128 MiB worker thread stack.
    if needed <= LL_DEFAULT_STACK_BUDGET_BYTES
        || needed >= ((floor.entry_sp - floor.thread_stack_lo) as u64)
    {
        return 1u8;
    }

    if check_query_depth_guard(DEPTH_OVER_LIMIT, floor) != FfiStatus::Limit {
        return 2u8;
    }

    if decode_status(LL_LIMIT) != FfiStatus::Limit || STEP_BUDGET_TRAP_CODE != 0x5354u16 {
        return 3u8;
    }

    // External `lean-gen` exiting with code 1 (`raw_wait_status = 1 << 8 = 0x0100`) and
    // `"too deep: the check was stopped"` (`tcb::checker::supervisor::classify_exit_code`).
    let too_deep_cls = classify_supervised_exit(
        &CheckerKind::LeanGen,
        0x0100u32,
        false,
        b"error: too deep: the check was stopped",
    );
    if exit_class_is_accepted(&too_deep_cls) {
        return 4u8;
    }
    match too_deep_cls {
        SupervisedExitClass::Limit { exit_code } => {
            if exit_code != 1u8 {
                return 5u8;
            }
        }
        _ => return 6u8,
    }

    // Uncaught `SIGABRT` (`0x0006`, exit byte `0`) MUST NEVER pass as accepted (`WIFEXITED`-first).
    let sigabrt_cls = classify_supervised_exit(&CheckerKind::LeanGen, 0x0006u32, false, b"");
    if exit_class_is_accepted(&sigabrt_cls) {
        return 7u8;
    }
    match sigabrt_cls {
        SupervisedExitClass::KilledBySignal { sig, core_dumped } => {
            if sig != SIG_ABRT || core_dumped {
                return 8u8;
            }
        }
        _ => return 9u8,
    }

    0u8
}

// ---- Over-Limit Safety & Boundary Laws --------------------------------------------------------------

/// `DEPTH_UNDER_LIMIT` and `DEPTH_OVER_LIMIT` bracket the 64 MiB recursion stack floor cleanly
/// without ever reaching the 128 MiB worker thread stack bottom.
pub law depth_bracket_around_64mib_floor()
    ensures DEPTH_UNDER_LIMIT < DEPTH_OVER_LIMIT
    ensures estimated_stack_bytes(DEPTH_UNDER_LIMIT) < LL_DEFAULT_STACK_BUDGET_BYTES
    ensures estimated_stack_bytes(DEPTH_OVER_LIMIT) > LL_DEFAULT_STACK_BUDGET_BYTES
    ensures estimated_stack_bytes(DEPTH_OVER_LIMIT) < LL_DEFAULT_WORKER_STACK_BYTES
{
    by crush([
        estimated_stack_bytes,
        DEPTH_UNDER_LIMIT,
        DEPTH_OVER_LIMIT,
        MAX_SAFE_REC_FRAMES,
        BYTES_PER_REC_FRAME,
        LL_DEFAULT_STACK_BUDGET_BYTES,
        LL_DEFAULT_WORKER_STACK_BYTES,
    ])
}

/// Crossing the 64 MiB recursion floor always produces `FfiStatus::Limit`, never `FfiStatus::Ok`.
pub law over_limit_returns_ffi_limit()
    ensures check_query_depth_guard(DEPTH_OVER_LIMIT, sample_worker_stack_floor()) == FfiStatus::Limit
    ensures decode_status(LL_LIMIT) == FfiStatus::Limit
{
    by crush([
        check_query_depth_guard,
        sample_worker_stack_floor,
        estimated_stack_bytes,
        decode_status,
        DEPTH_OVER_LIMIT,
        MAX_SAFE_REC_FRAMES,
        BYTES_PER_REC_FRAME,
        LL_DEFAULT_STACK_BUDGET_BYTES,
    ])
}

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body]);
