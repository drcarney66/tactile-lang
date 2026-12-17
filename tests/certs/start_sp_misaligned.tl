//! Adversarial must-refuse certificate test: `_start` leaving `sp` misaligned (not 16-byte
//! aligned) refused by `start_entry` (`tests/certs/start_sp_misaligned.tl`).
//!
//! Constructs a tampered AArch64 `_start` entry sequence that decrements `sp` by `8` bytes
//! (`sub sp, sp, #8; bl __tl_rt_run_main; mov x8, #94; svc #0`) instead of maintaining AAPCS64
//! 16-byte stack alignment (`A64_SP_ALIGN = 16`), leaving `sp % 16 == 8 != 0` on entry to `main`,
//! and verifies that:
//! 1. `machine::a64::frame::verify_frame_requires_probe(8, false)` returns
//!    `Result::Err(FrameErr::UnalignedFrame(8))`;
//! 2. Attempting to admit a forged `start_routine_spec` proof through `door::door::Thm::check` is
//!    refused with `Result::Err(KErr { kind: KErrKind::TypeMismatch, .. })` (blocking
//!    `door::certify_asm` and `pcb::top::start_entry`);
//! 3. Any state with `sp == sp0 - 8` (for 16-byte-aligned `sp0`) violates `sp % 16 == 0` required
//!    by `aapcs64_entry_ok` / `start_entry`.

#![oracle(pass)]
#![run(0)]

use door::api::{Candidate, Env};
use door::door::{Thm, goal_for_law};
use door::types::{DeclHash, KErrKind};
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u8, u16, u32, usize};
use lang::result::Result;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::a64::dialect::REG_X8;
use machine::a64::emit::encode_svc;
use machine::a64::frame::{FrameErr, verify_frame_requires_probe};
use pcb::top::ExeState;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::os::rt::start::{A64_SP_ALIGN, LINUX_A64_SYS_EXIT_GROUP};
use std::tools::blake3;

/// Misaligned stack adjustment (`8` bytes instead of a multiple of `16`).
pub const MISALIGNED_SP_DELTA: u32 = 8u32;

/// Encoded A64 `sub sp, sp, #8` (`0xd100_23ff`: `sf=1, sub=1, imm12=8, rn=31, rd=31`).
pub const A64_WORD_SUB_SP_8: u32 = 0xd100_23ffu32;

/// Encoded A64 `bl +16` placeholder targeting `__tl_rt_run_main` (`0x9400_0004`).
pub const A64_WORD_BL_MAIN: u32 = 0x9400_0004u32;

/// Encodes 64-bit `movz Xd, #imm16` (`0xd280_0000 | (imm16 << 5) | rd`).
pub open(pub) fn encode_movz_x(rd: u32, imm16: u16) -> (w: u32)
    requires rd < 32u32
    ensures (w & 0x1fu32) == rd
{
    (0xd280_0000u32 | ((imm16 as u32) << 5u32)) | rd
}

/// Appends one 32-bit little-endian A64 word to `out`.
fn push_le32(out: &mut Vec<u8>, w: u32) with Alloc {
    out.push(u8::truncate(w));
    out.push(u8::truncate(w >> 8u32));
    out.push(u8::truncate(w >> 16u32));
    out.push(u8::truncate(w >> 24u32));
}

/// Builds the tampered 16-byte `_start` routine leaving `sp` 8-byte misaligned at `bl main`:
/// `sub sp, sp, #8; bl __tl_rt_run_main; movz x8, #94; svc #0`.
pub fn build_misaligned_start_bytes() -> (bytes: Vec<u8>) with Alloc
    ensures bytes.len() == 16usize
{
    let mut out: Vec<u8> = Vec::new();
    // Adversarial tamper: subtract 8 bytes from `sp`, breaking AAPCS64 16-byte alignment!
    push_le32(&mut out, A64_WORD_SUB_SP_8);
    push_le32(&mut out, A64_WORD_BL_MAIN);
    push_le32(&mut out, encode_movz_x(REG_X8, u16::truncate(LINUX_A64_SYS_EXIT_GROUP)));
    push_le32(&mut out, encode_svc(0u16));
    out
}

/// Verifies that the misaligned `_start` frame is refused by `verify_frame_requires_probe` AND
/// that forging a `start_routine_spec` proof for it is refused by `door::door::Thm::check`.
pub fn run_start_sp_misaligned_probe() -> (exit_code: u8) with World + Alloc {
    let start_bytes = build_misaligned_start_bytes();

    // Stage A: 8-byte frame delta violates 16-byte AAPCS64 alignment.
    match verify_frame_requires_probe(MISALIGNED_SP_DELTA, false) {
        Result::Err(FrameErr::UnalignedFrame(sz)) => {
            if sz != MISALIGNED_SP_DELTA {
                return 1u8;
            }
        }
        Result::Err(_) => return 2u8,
        Result::Ok(()) => return 3u8,
    }

    // Stage B: attempting to admit `start_routine_spec` via `Thm::check` must fail in the kernel.
    let base_digest = blake3::hash(b"tactile.base.init.pin");
    let env = Env::new(base_digest);
    let law_hash = DeclHash::from_digest(blake3::hash(b"tests::certs::start_sp_misaligned::claim"));
    if law_hash.is_zero() {
        return 4u8;
    }

    let goal = goal_for_law(&env, law_hash);
    let forged_lift = Candidate::closed(blake3::hash(start_bytes.as_slice()));
    let res = Thm::check(&env, &goal, &forged_lift, &[]);
    match res {
        Result::Err(kerr) => {
            if kerr.kind == KErrKind::TypeMismatch {
                0u8
            } else {
                5u8
            }
        }
        Result::Ok(_) => 6u8,
    }
}

/// Ghost must-refuse law: subtracting `8` from any 16-byte-aligned initial `sp0` leaves
/// `sp_after % 16 == 8 != 0`, violating `A64_SP_ALIGN` (`16`).
pub law sub_sp_8_breaks_16_byte_alignment(sp0: Nat)
    requires (sp0 % (A64_SP_ALIGN as Nat)) == 0 && sp0 >= 8
    ensures ((sp0 - 8) % (A64_SP_ALIGN as Nat)) == 8
    ensures ((sp0 - 8) % (A64_SP_ALIGN as Nat)) != 0
{
    by lia
}

/// Ghost must-refuse law: any `ExeState` entering `main` with `sp = sp0 - 8` (for aligned `sp0`)
/// violates the `s.sp % 16 == 0` invariant enforced by `pcb::top::start_entry`.
pub law misaligned_start_state_refuted(s0: ExeState, s_call: ExeState)
    requires (s0.sp % 16) == 0 && s0.sp >= 8 && s_call.sp == s0.sp - 8
    ensures (s_call.sp % 16) != 0
    by crush([sub_sp_8_breaks_16_byte_alignment(s0.sp), A64_SP_ALIGN]);

/// Entry point executing the adversarial misaligned-`_start` probe (`0` iff refused).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_start_sp_misaligned_probe();
    if probe_code != 0u8 {
        trap(TrapKind::Abort(probe_code as u16));
    }
    0u8
}

/// Oracle agreement law: every non-trapping execution of `main()` returns `0u8`
/// (any unexpected acceptance aborts via `TrapKind::Abort(probe_code)` at Stage 5).
pub law main_returns_run() with World + Alloc + trap
    ensures forall code: u8 { main() returns code ==> code == 0u8 }
    by crush([main::body]);
