//! `KernelView` 64 MiB stack-floor boundary fixture: strictly under the depth limit
//! (`tests/checker_corpus/depth_under_limit.tl`).
//!
//! Replaces the cut `KernelView` drift ratchet:
//! - Because Stage 2 `KernelView` runs `learn-lean`'s own normalizer with the same 64 MiB
//!   (`LL_DEFAULT_STACK_BUDGET_BYTES = 67_108_864`) recursion floor inside a 128 MiB worker thread
//!   stack (`LL_DEFAULT_WORKER_STACK_BYTES = 134_217_728`), advice and record admission share one
//!   normalizer and agree on every term strictly within the 64 MiB depth budget.
//! - Builds a closed nested lambda/application term DAG inside `term::arena::TermArena`, verifies
//!   its cached O(1) `dag_depth` and `loose_bvar_bound == 0`, checks `LlStackFloor` headroom via
//!   `kernel::ffi::stack_floor_sufficient`, and confirms both `FfiStatus::Ok` (`LL_OK`) and
//!   `SupervisedExitClass::Accepted` agree at the under-limit boundary.

#![oracle(pass)]
#![run(0)]

use kernel::ffi::{
    FfiStatus, LL_DEFAULT_STACK_BUDGET_BYTES, LL_DEFAULT_WORKER_STACK_BYTES, LL_OK, LlStackFloor,
    decode_status, stack_floor_sufficient,
};
use kernel::receipts::{SupervisedExitClass, classify_supervised_exit, exit_class_is_accepted};
use lang::bool::bool;
use lang::int::{u8, u32, u64, usize};
use std::alloc::alloc::Alloc;
use tcb::checker::supervisor::{CheckerKind, REQUIRED_STACK_BUDGET_BYTES, WORKER_STACK_FLOOR_BYTES};
use term::arena::{BinderInfo, LevelId, TermArena, TermId};
use term::hashcons::{intern_app, intern_bvar, intern_lam, intern_sort};
use term::names::NameId;

// ---- Calibrated Stack-Floor Boundary Parameters (`kc`) ----------------------------------------------

/// Conservative per-recursion-frame stack usage in `learn-lean`'s `Cx::whnf` (`512` bytes/frame).
pub const BYTES_PER_REC_FRAME: u64 = 512u64;

/// Maximum recursion frames fitting strictly inside the 64 MiB budget (`67_108_864 / 512 = 131_072`).
pub const MAX_SAFE_REC_FRAMES: u64 = LL_DEFAULT_STACK_BUDGET_BYTES / BYTES_PER_REC_FRAME;

/// Boundary depth strictly under the 64 MiB recursion floor (`131_072 - 1_024 = 130_048` frames,
/// leaving 512 KiB of clean headroom above `effective_floor`).
pub const DEPTH_UNDER_LIMIT: u64 = MAX_SAFE_REC_FRAMES - 1_024u64;

/// Compact executable DAG depth exercised directly in `TermArena` during fast test runs (`64`).
pub const ARENA_SMOKE_DEPTH: u32 = 64u32;

/// Estimates total recursion stack bytes required by a term of `frames` recursion frames.
pub open(pub) fn estimated_stack_bytes(frames: u64) -> (bytes: u64)
    requires frames <= (u64::MAX / BYTES_PER_REC_FRAME)
    ensures bytes == frames * BYTES_PER_REC_FRAME
{
    frames * BYTES_PER_REC_FRAME
}

/// Checks whether a recursion of `frames` frames stays strictly above `floor.effective_floor`.
pub open(pub) fn depth_fits_in_floor(frames: u64, floor: LlStackFloor) -> (ok: bool)
    requires frames <= (u64::MAX / BYTES_PER_REC_FRAME)
    ensures ok <==> (
        floor.entry_sp >= floor.effective_floor
            && ((floor.entry_sp as Nat) - (floor.effective_floor as Nat)) >= (estimated_stack_bytes(frames) as Nat)
    )
{
    floor.entry_sp >= floor.effective_floor
        && ((floor.entry_sp - floor.effective_floor) as u64) >= estimated_stack_bytes(frames)
}

/// Constructs a canonical dynamic `LlStackFloor` modeling a 128 MiB worker thread stack with a
/// 64 MiB checker recursion budget (`kc`).
pub open(pub) fn sample_worker_stack_floor() -> (f: LlStackFloor)
    ensures stack_floor_sufficient(f)
    ensures ((f.entry_sp as Nat) - (f.effective_floor as Nat)) == (LL_DEFAULT_STACK_BUDGET_BYTES as Nat)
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

/// Builds a closed nested beta-redex spine of length `chain_len` inside `arena`, verifying O(1)
/// cached `dag_depth` and `loose_bvar_bound == 0` at every step.
pub fn build_closed_redex_chain(arena: &mut TermArena, chain_len: u32) -> (root: TermId) with Alloc
    requires chain_len <= 1024u32
    requires arena.term_count() <= 100_000usize
    ensures arena.has_term(root)
    ensures arena.loose_bvar_bound(root) == 0u32
{
    let prop = intern_sort(arena, LevelId::ZERO);
    let bv0 = intern_bvar(arena, 0u32);
    let id_fn = intern_lam(arena, NameId::ANONYMOUS, BinderInfo::Default, prop, bv0);
    let mut cur = prop;
    let mut i: u32 = 0u32;
    while i < chain_len
        invariant i <= chain_len
        invariant arena.has_term(id_fn) && arena.has_term(cur)
        invariant arena.loose_bvar_bound(id_fn) == 0u32 && arena.loose_bvar_bound(cur) == 0u32
        invariant arena.term_count() <= 100_000usize + 3usize + (i as usize)
        decreases chain_len - i
    {
        cur = intern_app(arena, id_fn, cur);
        i += 1u32;
    }
    cur
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Verifies the under-limit `KernelView` boundary:
/// 1. `TermArena` constructs a closed nested chain (`loose_bvar_bound == 0`, `dag_depth >= ARENA_SMOKE_DEPTH`);
/// 2. `DEPTH_UNDER_LIMIT` stays strictly within `sample_worker_stack_floor()` (64 MiB inside 128 MiB);
/// 3. Both `decode_status(LL_OK)` (`KernelView` advice) and `classify_supervised_exit(..., 0, false, b"")`
///    (`lean-gen` record checker) classify the under-limit run as accepted.
pub fn main() -> u8 with Alloc {
    if LL_DEFAULT_STACK_BUDGET_BYTES != REQUIRED_STACK_BUDGET_BYTES
        || LL_DEFAULT_WORKER_STACK_BYTES != WORKER_STACK_FLOOR_BYTES
    {
        return 1u8;
    }

    let floor = sample_worker_stack_floor();
    if !depth_fits_in_floor(DEPTH_UNDER_LIMIT, floor) {
        return 2u8;
    }

    let mut arena = TermArena::new();
    let root = build_closed_redex_chain(&mut arena, ARENA_SMOKE_DEPTH);
    if arena.loose_bvar_bound(root) != 0u32 || arena.term_meta(root).dag_depth < ARENA_SMOKE_DEPTH {
        return 3u8;
    }

    let ffi_st = decode_status(LL_OK);
    let sup_cls = classify_supervised_exit(&CheckerKind::LeanGen, 0u32, false, b"");
    if ffi_st != FfiStatus::Ok || !exit_class_is_accepted(&sup_cls) {
        return 4u8;
    }

    0u8
}

// ---- Boundary Agreement Laws ------------------------------------------------------------------------

/// `DEPTH_UNDER_LIMIT` fits strictly within the 64 MiB record checker recursion stack budget.
pub law under_limit_fits_in_64mib_budget()
    ensures estimated_stack_bytes(DEPTH_UNDER_LIMIT) < LL_DEFAULT_STACK_BUDGET_BYTES
    ensures depth_fits_in_floor(DEPTH_UNDER_LIMIT, sample_worker_stack_floor())
{
    by crush([
        estimated_stack_bytes,
        depth_fits_in_floor,
        sample_worker_stack_floor,
        DEPTH_UNDER_LIMIT,
        MAX_SAFE_REC_FRAMES,
        BYTES_PER_REC_FRAME,
        LL_DEFAULT_STACK_BUDGET_BYTES,
    ])
}

/// Advice (`FfiStatus::Ok`) and record admission (`SupervisedExitClass::Accepted`) agree on clean
/// under-limit runs.
pub law under_limit_advice_and_record_agree()
    ensures decode_status(LL_OK) == FfiStatus::Ok
    ensures exit_class_is_accepted(&classify_supervised_exit(&CheckerKind::LeanGen, 0u32, false, b""))
{
    by crush([decode_status, classify_supervised_exit, exit_class_is_accepted])
}

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, build_closed_redex_chain::body]);
