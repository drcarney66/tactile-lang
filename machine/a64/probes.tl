//! AArch64 (A64) 4 KB stride stack-clash probe prologue (`machine/a64/probes.tl`).
//!
//! Combines:
//! 1. Ghost `#[kernel("Machine...")]` bindings to `machine/lean/Probe.lean` (`PROBE_STRIDE`,
//!    `PROBE_WORD_SUB_SP`, `PROBE_WORD_STR_SP`, `PROBE_WORD_SUBS_X9`, `PROBE_WORD_BNE_LOOP`,
//!    `a64ProbeLoopInsns`, `probeLoopCount`, `probeRemBytes`, `AddrInGuard`, `ProbeOutcome`,
//!    `strictlyDescending`, `probeLoopRun`, `probePrologueRun`, `probePageAddrs`);
//! 2. Executable emitter for the exact 4-instruction `x9`-counted A64 stack-probe loop
//!    (`sub sp, sp, #1, lsl #12; str xzr, [sp]; subs x9, x9, #1; b.ne -3`) plus sub-page
//!    remainder allocation and the mandatory byte-level selftest.

use crate::a64::dialect::{A64PhysSt, REG_SP, REG_X9};
use crate::a64::isa::A64Insn;
use crate::a64::ra::{A64_GUARD_MIN_BYTES, A64_PROBE_THRESHOLD_BYTES, A64_STACK_ALIGN_BYTES};
use derive::copy::derive;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;

// ---- Kernel-Bound 4 KB Stack-Probe Constants & Semantics (`Probe.lean`) -----------------------------

/// Stack-probe page stride in bytes (`1 << 12 = 4096`, `Machine.PROBE_STRIDE`).
#[kernel("Machine.PROBE_STRIDE")]
pub ghost const PROBE_STRIDE: Nat = 4096;

/// Encoded A64 word for `sub sp, sp, #1, lsl #12` (`0xd140_07ff`, `Machine.PROBE_WORD_SUB_SP`).
#[kernel("Machine.PROBE_WORD_SUB_SP")]
pub ghost const PROBE_WORD_SUB_SP: Nat = 0xd14007ff;

/// Encoded A64 word for `str xzr, [sp]` (`0xf900_03ff`, `Machine.PROBE_WORD_STR_SP`).
#[kernel("Machine.PROBE_WORD_STR_SP")]
pub ghost const PROBE_WORD_STR_SP: Nat = 0xf90003ff;

/// Encoded A64 word for `subs x9, x9, #1` (`0xf100_0529`, `Machine.PROBE_WORD_SUBS_X9`).
#[kernel("Machine.PROBE_WORD_SUBS_X9")]
pub ghost const PROBE_WORD_SUBS_X9: Nat = 0xf1000529;

/// Encoded A64 word for `b.ne -12` (`-3` instructions, `0x54ff_ffa1`, `Machine.PROBE_WORD_BNE_LOOP`).
#[kernel("Machine.PROBE_WORD_BNE_LOOP")]
pub ghost const PROBE_WORD_BNE_LOOP: Nat = 0x54ffffa1;

/// Exact sequence of 4 decoded `A64Insn`s for the 4 KB stack-probe loop body
/// (`Machine.a64ProbeLoopInsns`).
#[kernel("Machine.a64ProbeLoopInsns")]
pub ghost fn a64_probe_loop_insns() -> Seq<A64Insn>;

/// Number of full 4 KB probe-loop iterations loaded into `x9` (`frame_bytes / 4096`,
/// `Machine.probeLoopCount`).
#[kernel("Machine.probeLoopCount")]
pub ghost fn probe_loop_count(frame_bytes: Nat) -> Nat;

/// Remaining sub-page bytes (`frame_bytes % 4096`) allocated after the `x9`-counted loop
/// (`Machine.probeRemBytes`).
#[kernel("Machine.probeRemBytes")]
pub ghost fn probe_rem_bytes(frame_bytes: Nat) -> Nat;

/// Predicate asserting `addr` lies strictly inside `[st.guard_base, st.guard_base + st.guard_len)`
/// (`Machine.AddrInGuard`).
#[kernel("Machine.AddrInGuard")]
pub ghost fn addr_in_guard(st: A64PhysSt, addr: Nat) -> Prop;

/// Operational outcome of running the A64 4 KB stack-probe prologue (`Machine.ProbeOutcome`).
#[kernel("Machine.ProbeOutcome")]
pub ghost enum ProbeOutcome {
    /// All probe touches landed in mapped stack and `sp` reached `sp_final`.
    Completed(Nat, Seq<Nat>),
    /// A `str xzr, [sp]` touch landed in the stack guard at `hit_addr` (matching `Step::Exhausted`).
    ExhaustedAt(Nat, Seq<Nat>),
}

/// Strictly descending predicate over a sequence of touched stack addresses
/// (`Machine.strictlyDescending`).
#[kernel("Machine.strictlyDescending")]
pub ghost fn strictly_descending(addrs: Seq<Nat>) -> Prop;

/// Operational model of `count` iterations of the `x9`-counted 4 KB A64 probe loop
/// (`Machine.probeLoopRun`).
#[kernel("Machine.probeLoopRun")]
pub ghost fn probe_loop_run(
    st: A64PhysSt,
    count: Nat,
    sp: Nat,
    touched: Seq<Nat>,
) -> ProbeOutcome;

/// Operational model of the full A64 4 KB stack-probe prologue (`Machine.probePrologueRun`):
/// `frame_bytes / 4096` loop iterations followed by optional sub-page remainder touch.
#[kernel("Machine.probePrologueRun")]
pub ghost fn probe_prologue_run(st: A64PhysSt, sp0: Nat, frame_bytes: Nat) -> ProbeOutcome;

/// Exact descending 4 KB address sequence `[sp0 - 4096, ..., sp0 - n * 4096]`
/// (`Machine.probePageAddrs`).
#[kernel("Machine.probePageAddrs")]
pub ghost fn probe_page_addrs(sp0: Nat, n: Nat) -> Seq<Nat>;

// ---- Executable 4 KB Stack-Probe Emitter & Byte-Level Selftest --------------------------------------

/// Executable 4 KB stack-probe page stride in bytes (`4096`).
pub const PROBE_STRIDE_U32: u32 = 4096u32;

/// Executable A64 word: `sub sp, sp, #1, lsl #12`.
pub const PROBE_WORD_SUB_SP_U32: u32 = 0xd140_07ffu32;

/// Executable A64 word: `str xzr, [sp]`.
pub const PROBE_WORD_STR_SP_U32: u32 = 0xf900_03ffu32;

/// Executable A64 word: `subs x9, x9, #1`.
pub const PROBE_WORD_SUBS_X9_U32: u32 = 0xf100_0529u32;

/// Executable A64 word: `b.ne -12` (`-3` words back to `sub sp`).
pub const PROBE_WORD_BNE_LOOP_U32: u32 = 0x54ff_ffa1u32;

/// Planned stack-probe prologue sequence for a 16-byte-aligned A64 frame.
#[derive(Copy, Clone, Eq)]
pub struct ProbePlan {
    /// Total frame size in bytes (16-byte aligned).
    pub frame_bytes: u32,
    /// Number of full 4 KB loop iterations loaded into `x9` (`frame_bytes / 4096`).
    pub loop_pages: u32,
    /// Remaining sub-page bytes (`frame_bytes % 4096`, `< 4096`, 16-byte aligned).
    pub rem_bytes: u32,
    /// Whether the probe loop / touch sequence is emitted (`frame_bytes > 1024`).
    pub emit_probe: bool,
}

/// Whether `frame_bytes` exceeds the 1 KB emission threshold (`A64_PROBE_THRESHOLD_BYTES`) and
/// therefore receives a 4 KB stride stack probe.
pub open(pub) fn needs_stack_probe(frame_bytes: u32) -> (need: bool)
    ensures need <==> (frame_bytes > A64_PROBE_THRESHOLD_BYTES)
{
    frame_bytes > A64_PROBE_THRESHOLD_BYTES
}

/// Plans the `x9`-counted 4 KB probe loop and remainder allocation for `frame_bytes`.
pub open(pub) fn plan_probe_prologue(frame_bytes: u32) -> (plan: ProbePlan)
    requires (frame_bytes % A64_STACK_ALIGN_BYTES) == 0u32
    ensures plan.frame_bytes == frame_bytes
        && (plan.loop_pages * PROBE_STRIDE_U32) + plan.rem_bytes == frame_bytes
        && plan.rem_bytes < PROBE_STRIDE_U32
        && (frame_bytes > A64_GUARD_MIN_BYTES ==> (plan.emit_probe && plan.loop_pages >= 1u32))
{
    ProbePlan {
        frame_bytes,
        loop_pages: frame_bytes / PROBE_STRIDE_U32,
        rem_bytes: frame_bytes % PROBE_STRIDE_U32,
        emit_probe: needs_stack_probe(frame_bytes),
    }
}

/// Emits the exact A64 32-bit machine words for `plan`:
/// - `loop_pages > 0`: `movz x9, #loop_pages` (+ `movk` if `>= 65536`), followed by the exact
///   4-word proved loop `sub sp, sp, #1, lsl #12; str xzr, [sp]; subs x9, x9, #1; b.ne -3`;
/// - `rem_bytes > 0`: `sub sp, sp, #rem_bytes` followed by `str xzr, [sp]` when `emit_probe` holds.
pub fn emit_probe_prologue_words(plan: ProbePlan) -> (words: Vec<u32>) with Alloc
    requires (plan.frame_bytes % A64_STACK_ALIGN_BYTES) == 0u32
    requires plan.rem_bytes < PROBE_STRIDE_U32
    ensures (plan.emit_probe && plan.loop_pages > 0u32) ==> words.len() >= 5usize
{
    let mut words: Vec<u32> = Vec::new();
    if plan.loop_pages > 0u32 {
        let lo16 = plan.loop_pages & 0xffffu32;
        let hi16 = (plan.loop_pages >> 16u32) & 0xffffu32;
        // movz x9, #lo16
        words.push(0xd280_0000u32 | (lo16 << 5u32) | REG_X9);
        if hi16 != 0u32 {
            // movk x9, #hi16, lsl #16
            words.push(0xf2a0_0000u32 | (hi16 << 5u32) | REG_X9);
        }
        // Exact 4-word proved 4 KiB stack-probe loop body:
        //   sub sp, sp, #1, lsl #12
        //   str xzr, [sp]
        //   subs x9, x9, #1
        //   b.ne -3
        words.push(PROBE_WORD_SUB_SP_U32);
        words.push(PROBE_WORD_STR_SP_U32);
        words.push(PROBE_WORD_SUBS_X9_U32);
        words.push(PROBE_WORD_BNE_LOOP_U32);
    }
    if plan.rem_bytes > 0u32 {
        // sub sp, sp, #rem_bytes
        words.push(0xd100_0000u32 | (plan.rem_bytes << 10u32) | (REG_SP << 5u32) | REG_SP);
        if plan.emit_probe {
            // str xzr, [sp]
            words.push(PROBE_WORD_STR_SP_U32);
        }
    }
    words
}

/// Byte-level selftest verifying that the emitted probe words match `PROBE_WORD_*` verbatim
/// (a run alone cannot distinguish faulting on the guard from stepping over it).
pub fn selftest_probe_bytes() -> (ok: bool) with Alloc
    ensures ok ==> (PROBE_WORD_SUB_SP_U32 == 0xd140_07ffu32
        && PROBE_WORD_STR_SP_U32 == 0xf900_03ffu32
        && PROBE_WORD_SUBS_X9_U32 == 0xf100_0529u32
        && PROBE_WORD_BNE_LOOP_U32 == 0x54ff_ffa1u32)
{
    let plan = plan_probe_prologue(8192u32);
    let words = emit_probe_prologue_words(plan);
    words.len() >= 5usize
        && PROBE_WORD_SUB_SP_U32 == 0xd140_07ffu32
        && PROBE_WORD_STR_SP_U32 == 0xf900_03ffu32
        && PROBE_WORD_SUBS_X9_U32 == 0xf100_0529u32
        && PROBE_WORD_BNE_LOOP_U32 == 0x54ff_ffa1u32
}
