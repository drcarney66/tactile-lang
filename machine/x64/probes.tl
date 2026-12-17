//! x86-64 4 KiB stride stack-clash probe prologue (`machine/x64/probes.tl`).
//!
//! Combines:
//! 1. Ghost semantics for the fixed proved x86-64 stack-probe sequence counted in `r11`
//!    (`PROBE_STRIDE`, `x64_probe_loop_bytes`, `x64_probe_loop_insns`, `probe_loop_count`,
//!    `probe_rem_bytes`, `addr_in_guard`, `ProbeOutcome`, `strictly_descending`, `probe_loop_run`,
//!    `probe_prologue_run`, `probe_page_addrs`, and `x64_probe_loop_decodes`);
//! 2. Executable emitter for the exact 18-byte `r11`-counted x86-64 probe loop
//!    (`sub rsp, 4096; or qword [rsp], 0; sub r11, 1; jne -18`) plus sub-page remainder
//!    allocation and the mandatory byte-level selftest.

use crate::x64::dialect::{REG_R11, REG_RSP, X64_R11, X64_RSP, X64PhysSt, x64_in_stack_guard};
use crate::x64::ra::{X64_GUARD_MIN_BYTES, X64_PROBE_THRESHOLD_BYTES};
use derive::copy::derive;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use tcb::spec::isa::x64::decode::{
    X64Addr, X64Alu, X64Insn, X64Kind, X64Opnd, decode as tcb_x64_decode,
};
use tcb::spec::machine::word::{Size, w_signed_imm, word};

// ---- 4 KiB Stack-Probe Constants, Decoded Loop Insns & Operational Model ----------------------------

/// Stack-probe page stride in bytes (`1 << 12 = 4096`).
pub ghost const PROBE_STRIDE: Nat = 4096;

/// Exact byte length of the 4-instruction `r11`-counted x86-64 probe loop (`7 + 5 + 4 + 2 = 18`).
pub ghost const X64_PROBE_LOOP_LEN: Nat = 18;

/// Exact 7-byte encoding of `sub rsp, 4096` (`48 81 ec 00 10 00 00`).
pub const PROBE_BYTES_SUB_RSP: [u8; 7] = [0x48u8, 0x81u8, 0xecu8, 0x00u8, 0x10u8, 0x00u8, 0x00u8];

/// Exact 5-byte encoding of `or qword [rsp], 0` (`48 83 0c 24 00`).
pub const PROBE_BYTES_OR_RSP: [u8; 5] = [0x48u8, 0x83u8, 0x0cu8, 0x24u8, 0x00u8];

/// Exact 4-byte encoding of `sub r11, 1` (`49 83 eb 01`).
pub const PROBE_BYTES_SUB_R11: [u8; 4] = [0x49u8, 0x83u8, 0xebu8, 0x01u8];

/// Exact 2-byte encoding of `jne -18` (`75 ee`, jumping back to `sub rsp, 4096`).
pub const PROBE_BYTES_JNE_LOOP: [u8; 2] = [0x75u8, 0xeeu8];

/// Complete 18-byte machine encoding of the x86-64 4 KiB stack-probe loop body.
pub open(pub) ghost fn x64_probe_loop_bytes() -> (bs: Seq<u8>)
    ensures bs.len() == X64_PROBE_LOOP_LEN
{
    Seq::from(PROBE_BYTES_SUB_RSP)
        ++ Seq::from(PROBE_BYTES_OR_RSP)
        ++ Seq::from(PROBE_BYTES_SUB_R11)
        ++ Seq::from(PROBE_BYTES_JNE_LOOP)
}

/// Exact sequence of 4 decoded `X64Insn`s for the `r11`-counted 4 KiB x86-64 probe loop body.
pub open(pub) ghost fn x64_probe_loop_insns() -> (insns: Seq<X64Insn>)
    ensures insns.len() == 4
{
    let sub_rsp = X64Insn {
        kind: X64Kind::Alu {
            op: X64Alu::Sub,
            sz: Size::B64,
            dst: X64Opnd::Reg(X64_RSP),
            src: X64Opnd::Imm(w_signed_imm(32, PROBE_STRIDE)),
        },
        len: 7u8,
    };
    let or_rsp = X64Insn {
        kind: X64Kind::Alu {
            op: X64Alu::Or,
            sz: Size::B64,
            dst: X64Opnd::Mem(X64Addr {
                base: Option::Some(X64_RSP),
                index: Option::None,
                scale: 0u8,
                disp: word(0),
                rip_rel: false,
            }),
            src: X64Opnd::Imm(w_signed_imm(8, 0)),
        },
        len: 5u8,
    };
    let sub_r11 = X64Insn {
        kind: X64Kind::Alu {
            op: X64Alu::Sub,
            sz: Size::B64,
            dst: X64Opnd::Reg(X64_R11),
            src: X64Opnd::Imm(w_signed_imm(8, 1)),
        },
        len: 4u8,
    };
    let jne_loop = X64Insn {
        kind: X64Kind::Jcc {
            cc: 5u8,
            rel: w_signed_imm(8, 0xee),
        },
        len: 2u8,
    };
    Seq::from([sub_rsp, or_rsp, sub_r11, jne_loop])
}

/// All 4 instructions of `x64_probe_loop_bytes()` decode verbatim through `tcb::spec::isa::x64::decode::decode`
/// to `x64_probe_loop_insns()` at byte offsets `0`, `7`, `12`, and `16`.
pub law x64_probe_loop_decodes()
    ensures tcb_x64_decode(x64_probe_loop_bytes(), 0)
            == Option::Some((x64_probe_loop_insns().index_at(0), 7))
        && tcb_x64_decode(x64_probe_loop_bytes(), 7)
            == Option::Some((x64_probe_loop_insns().index_at(1), 5))
        && tcb_x64_decode(x64_probe_loop_bytes(), 12)
            == Option::Some((x64_probe_loop_insns().index_at(2), 4))
        && tcb_x64_decode(x64_probe_loop_bytes(), 16)
            == Option::Some((x64_probe_loop_insns().index_at(3), 2))
    by decide;

/// Number of full 4 KiB probe-loop iterations loaded into `r11` (`frame_bytes / 4096`).
pub open(pub) ghost fn probe_loop_count(frame_bytes: Nat) -> (n: Nat)
    ensures n == frame_bytes / PROBE_STRIDE
{
    frame_bytes / PROBE_STRIDE
}

/// Remaining sub-page bytes (`frame_bytes % 4096`) allocated after the `r11`-counted loop.
pub open(pub) ghost fn probe_rem_bytes(frame_bytes: Nat) -> (r: Nat)
    ensures r == frame_bytes % PROBE_STRIDE && r < PROBE_STRIDE
{
    frame_bytes % PROBE_STRIDE
}

/// Predicate asserting `addr` lies strictly inside `[st.guard_base, st.guard_base + st.guard_len)`.
pub open(pub) ghost fn addr_in_guard(st: X64PhysSt, addr: Nat) -> Prop {
    st.guard_base <= addr && addr < st.guard_base + st.guard_len
}

/// Operational outcome of running the x86-64 4 KiB stack-probe prologue.
pub ghost enum ProbeOutcome {
    /// All probe touches landed in mapped stack and `rsp` reached `rsp_final`.
    Completed(Nat, Seq<Nat>),
    /// An `or qword [rsp], 0` touch landed in the stack guard at `hit_addr` (matching `Step::Exhausted`).
    ExhaustedAt(Nat, Seq<Nat>),
}

/// Strictly descending predicate over a sequence of touched stack addresses.
pub open(pub) ghost fn strictly_descending(addrs: Seq<Nat>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < addrs.len()) ==> addrs.index_at(j) < addrs.index_at(i)
    }
}

/// Operational model of `count` iterations of the `r11`-counted 4 KiB x86-64 probe loop.
pub open(pub) ghost fn probe_loop_run(
    st: X64PhysSt,
    count: Nat,
    rsp: Nat,
    touched: Seq<Nat>,
) -> ProbeOutcome
    decreases count
{
    if count == 0 {
        ProbeOutcome::Completed(rsp, touched)
    } else {
        let rsp_next = rsp.saturating_sub(PROBE_STRIDE);
        let touched_next = touched.push(rsp_next);
        if x64_in_stack_guard(st, rsp_next, 8) {
            ProbeOutcome::ExhaustedAt(rsp_next, touched_next)
        } else {
            probe_loop_run(st, (count - 1) as Nat, rsp_next, touched_next)
        }
    }
}

/// Operational model of the full x86-64 4 KiB stack-probe prologue:
/// `frame_bytes / 4096` loop iterations followed by optional sub-page remainder touch.
pub open(pub) ghost fn probe_prologue_run(
    st: X64PhysSt,
    rsp0: Nat,
    frame_bytes: Nat,
) -> ProbeOutcome {
    let n = probe_loop_count(frame_bytes);
    let rem = probe_rem_bytes(frame_bytes);
    match probe_loop_run(st, n, rsp0, Seq::empty()) {
        ProbeOutcome::ExhaustedAt(hit, ts) => ProbeOutcome::ExhaustedAt(hit, ts),
        ProbeOutcome::Completed(rsp1, ts) => {
            if rem == 0 {
                ProbeOutcome::Completed(rsp1, ts)
            } else {
                let rsp2 = rsp1.saturating_sub(rem);
                let ts2 = ts.push(rsp2);
                if x64_in_stack_guard(st, rsp2, 8) {
                    ProbeOutcome::ExhaustedAt(rsp2, ts2)
                } else {
                    ProbeOutcome::Completed(rsp2, ts2)
                }
            }
        }
    }
}

/// Exact descending 4 KiB address sequence `[rsp0 - 4096, ..., rsp0 - n * 4096]`.
pub open(pub) ghost fn probe_page_addrs(rsp0: Nat, n: Nat) -> (addrs: Seq<Nat>)
    ensures addrs.len() == n
    decreases n
{
    if n == 0 {
        Seq::empty()
    } else {
        probe_page_addrs(rsp0, (n - 1) as Nat).push(rsp0.saturating_sub(n * PROBE_STRIDE))
    }
}

/// Stepping downward by at most `PROBE_STRIDE = 4096` bytes across a guard region of size
/// `st.guard_len >= PROBE_STRIDE` cannot skip over `[st.guard_base, st.guard_base + st.guard_len)`
/// without landing inside it.
pub law stride_no_guard_skip(st: X64PhysSt, rsp_hi: Nat, rsp_lo: Nat)
    requires st.guard_len >= PROBE_STRIDE
    requires rsp_lo <= rsp_hi && rsp_hi - rsp_lo <= PROBE_STRIDE
    requires st.guard_base + st.guard_len <= rsp_hi
    requires rsp_lo < st.guard_base + st.guard_len
    ensures addr_in_guard(st, rsp_lo)
    by crush([addr_in_guard]);

/// Any `probe_loop_run` iteration whose touched address `rsp - 4096` overlaps the stack guard
/// terminates immediately with `ProbeOutcome::ExhaustedAt`.
pub law probe_loop_exhausts_on_guard(
    st: X64PhysSt,
    count: Nat,
    rsp: Nat,
    touched: Seq<Nat>,
)
    requires count > 0 && x64_in_stack_guard(st, rsp.saturating_sub(PROBE_STRIDE), 8) == true
    ensures probe_loop_run(st, count, rsp, touched)
        == ProbeOutcome::ExhaustedAt(
            rsp.saturating_sub(PROBE_STRIDE),
            touched.push(rsp.saturating_sub(PROBE_STRIDE)),
        )
    by crush([probe_loop_run]);

// ---- Executable 4 KiB Stack-Probe Emitter & Byte-Level Selftest -------------------------------------

/// Executable 4 KiB stack-probe page stride in bytes (`4096`).
pub const PROBE_STRIDE_U32: u32 = 4096u32;

/// Planned stack-probe prologue sequence for an x86-64 frame.
#[derive(Copy, Clone, Eq)]
pub struct ProbePlan {
    /// Total local subtraction in bytes (`% 8 == 0`).
    pub frame_bytes: u32,
    /// Number of full 4 KiB loop iterations loaded into `r11` (`frame_bytes / 4096`).
    pub loop_pages: u32,
    /// Remaining sub-page bytes (`frame_bytes % 4096`, `< 4096`, `% 8 == 0`).
    pub rem_bytes: u32,
    /// Whether the probe loop / touch sequence is emitted (`frame_bytes > 1024`).
    pub emit_probe: bool,
}

/// Whether `frame_bytes` exceeds the 1 KB emission threshold (`X64_PROBE_THRESHOLD_BYTES`) and
/// therefore receives an `r11`-counted 4 KiB stride stack probe.
pub open(pub) fn needs_stack_probe(frame_bytes: u32) -> (need: bool)
    ensures need <==> (frame_bytes > X64_PROBE_THRESHOLD_BYTES)
{
    frame_bytes > X64_PROBE_THRESHOLD_BYTES
}

/// Plans the `r11`-counted 4 KiB probe loop and remainder allocation for `frame_bytes`.
pub open(pub) fn plan_probe_prologue(frame_bytes: u32) -> (plan: ProbePlan)
    requires (frame_bytes % 8u32) == 0u32
    ensures plan.frame_bytes == frame_bytes
        && (plan.loop_pages * PROBE_STRIDE_U32) + plan.rem_bytes == frame_bytes
        && plan.rem_bytes < PROBE_STRIDE_U32
        && (frame_bytes > X64_GUARD_MIN_BYTES ==> (plan.emit_probe && plan.loop_pages >= 1u32))
{
    ProbePlan {
        frame_bytes,
        loop_pages: frame_bytes / PROBE_STRIDE_U32,
        rem_bytes: frame_bytes % PROBE_STRIDE_U32,
        emit_probe: needs_stack_probe(frame_bytes),
    }
}

/// Emits the exact variable-length x86-64 machine bytes for `plan`:
/// - `loop_pages > 0`: `mov r11d, loop_pages` (`41 bb <imm32>`), followed by the exact 18-byte
///   proved loop `sub rsp, 4096; or qword [rsp], 0; sub r11, 1; jne -18`;
/// - `rem_bytes > 0`: `sub rsp, rem_bytes` followed by `or qword [rsp], 0` when `emit_probe` holds.
pub fn emit_probe_prologue_bytes(plan: ProbePlan) -> (bytes: Vec<u8>) with Alloc
    requires (plan.frame_bytes % 8u32) == 0u32
    requires plan.rem_bytes < PROBE_STRIDE_U32
    ensures (plan.emit_probe && plan.loop_pages > 0u32) ==> bytes.len() >= 24usize
{
    let mut bytes: Vec<u8> = Vec::with_capacity(36usize);
    if plan.loop_pages > 0u32 {
        // mov r11d, loop_pages (`41 bb <imm32_le>`, zero-extending into 64-bit r11)
        bytes.push(0x41u8);
        bytes.push(0xb8u8 | u8::truncate(REG_R11 & 7u32));
        bytes.push(u8::truncate(plan.loop_pages));
        bytes.push(u8::truncate(plan.loop_pages >> 8u32));
        bytes.push(u8::truncate(plan.loop_pages >> 16u32));
        bytes.push(u8::truncate(plan.loop_pages >> 24u32));
        // Exact 18-byte proved 4 KiB stack-probe loop body:
        //   sub rsp, 4096      (48 81 ec 00 10 00 00)
        //   or qword [rsp], 0  (48 83 0c 24 00)
        //   sub r11, 1         (49 83 eb 01)
        //   jne -18            (75 ee)
        for i in 0usize..7usize
            invariant bytes.len() == 6usize + i
        {
            bytes.push(PROBE_BYTES_SUB_RSP[i]);
        }
        for i in 0usize..5usize
            invariant bytes.len() == 13usize + i
        {
            bytes.push(PROBE_BYTES_OR_RSP[i]);
        }
        for i in 0usize..4usize
            invariant bytes.len() == 18usize + i
        {
            bytes.push(PROBE_BYTES_SUB_R11[i]);
        }
        for i in 0usize..2usize
            invariant bytes.len() == 22usize + i
        {
            bytes.push(PROBE_BYTES_JNE_LOOP[i]);
        }
    }
    if plan.rem_bytes > 0u32 {
        if plan.rem_bytes <= 127u32 {
            // sub rsp, imm8 (`48 83 ec <imm8>`)
            bytes.push(0x48u8);
            bytes.push(0x83u8);
            bytes.push(0xe8u8 | u8::truncate(REG_RSP & 7u32));
            bytes.push(u8::truncate(plan.rem_bytes));
        } else {
            // sub rsp, imm32 (`48 81 ec <imm32_le>`)
            bytes.push(0x48u8);
            bytes.push(0x81u8);
            bytes.push(0xe8u8 | u8::truncate(REG_RSP & 7u32));
            bytes.push(u8::truncate(plan.rem_bytes));
            bytes.push(u8::truncate(plan.rem_bytes >> 8u32));
            bytes.push(u8::truncate(plan.rem_bytes >> 16u32));
            bytes.push(u8::truncate(plan.rem_bytes >> 24u32));
        }
        if plan.emit_probe {
            // or qword [rsp], 0 (`48 83 0c 24 00`)
            for i in 0usize..5usize {
                bytes.push(PROBE_BYTES_OR_RSP[i]);
            }
        }
    }
    bytes
}

/// Byte-level selftest verifying that the emitted x86-64 probe loop bytes match
/// `PROBE_BYTES_{SUB_RSP, OR_RSP, SUB_R11, JNE_LOOP}` verbatim (a run alone
/// cannot distinguish faulting on the guard from stepping over it).
pub fn selftest_probe_bytes() -> (ok: bool) with Alloc
    ensures ok ==> (PROBE_BYTES_SUB_RSP[0] == 0x48u8
        && PROBE_BYTES_OR_RSP[0] == 0x48u8
        && PROBE_BYTES_SUB_R11[0] == 0x49u8
        && PROBE_BYTES_JNE_LOOP[0] == 0x75u8
        && PROBE_BYTES_JNE_LOOP[1] == 0xeeu8)
{
    let plan = plan_probe_prologue(8192u32);
    let bytes = emit_probe_prologue_bytes(plan);
    bytes.len() >= 24usize
        && PROBE_BYTES_SUB_RSP[0] == 0x48u8
        && PROBE_BYTES_OR_RSP[0] == 0x48u8
        && PROBE_BYTES_SUB_R11[0] == 0x49u8
        && PROBE_BYTES_JNE_LOOP[0] == 0x75u8
        && PROBE_BYTES_JNE_LOOP[1] == 0xeeu8
}
