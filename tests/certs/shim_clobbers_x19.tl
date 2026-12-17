//! Adversarial must-refuse certificate test: Linux syscall shim clobbering callee-saved `x19`
//! refused by `shim_sound` / `check_shim_rtl` (`tests/certs/shim_clobbers_x19.tl`).
//!
//! Constructs a tampered Linux AArch64 `write` (`sysno = 64`) syscall shim whose instruction
//! sequence clobbers AAPCS64 callee-saved register `x19` (`movz x19, #0xdead; movz x8, #64;
//! svc #0; ret`) without saving or restoring `x19`, and verifies that:
//! 1. Attempting to admit a lift/shim theorem claiming `check_shim_rtl == true` through
//!    `door::door::Thm::check` is refused with `Result::Err(KErr { kind: KErrKind::TypeMismatch, .. })`
//!    (preventing `door::certify_asm` from ever certifying the tampered shim);
//! 2. `pcb::top::is_protected_shim_reg(a64_conv(), A64_X19) == true` and
//!    `pcb::top::check_shim_rtl(a64_conv(), 2, 64, ghost_bad_shim_rtl()) == false` in the kernel.

#![oracle(pass)]
#![run(0)]

use door::api::{Candidate, Env};
use door::door::{Thm, goal_for_law};
use door::types::{DeclHash, KErrKind};
use lang::bool::bool;
use lang::int::{u8, u16, u32, usize};
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::a64::dialect::{A64_X8, A64_X19, REG_X8, REG_X19, a64_conv};
use machine::a64::emit::{encode_ret, encode_svc};
use pcb::corelang::val::W as GhostW;
use pcb::layout::isa::{Rtl, RtlOp};
use pcb::top::{check_shim_rtl, is_protected_shim_reg};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;

/// Linux AArch64 `SYS_write` syscall number (`64`).
pub const LINUX_A64_SYS_WRITE: u16 = 64u16;

/// Base A64 encoding for 64-bit `movz Xd, #imm16, lsl #0` (`0xd280_0000`).
pub const A64_MOVZ_X_BASE: u32 = 0xd280_0000u32;

/// Encodes 64-bit `movz Xd, #imm16` (`0xd280_0000 | (imm16 << 5) | rd`).
pub open(pub) fn encode_movz_x(rd: u32, imm16: u16) -> (w: u32)
    requires rd < 32u32
    ensures (w & 0x1fu32) == rd
{
    (A64_MOVZ_X_BASE | ((imm16 as u32) << 5u32)) | rd
}

/// Appends one 32-bit little-endian A64 word to `out`.
fn push_le32(out: &mut Vec<u8>, w: u32) with Alloc {
    out.push(u8::truncate(w));
    out.push(u8::truncate(w >> 8u32));
    out.push(u8::truncate(w >> 16u32));
    out.push(u8::truncate(w >> 24u32));
}

/// Builds the tampered 16-byte Linux A64 `write` shim object clobbering callee-saved `x19`:
/// `movz x19, #0xdead; movz x8, #64; svc #0; ret`.
pub fn build_x19_clobbering_shim_bytes() -> (bytes: Vec<u8>) with Alloc
    ensures bytes.len() == 16usize
{
    let mut out: Vec<u8> = Vec::new();
    // Adversarial tamper: clobber AAPCS64 callee-saved register `x19`!
    push_le32(&mut out, encode_movz_x(REG_X19, 0xdeadu16));
    push_le32(&mut out, encode_movz_x(REG_X8, LINUX_A64_SYS_WRITE));
    push_le32(&mut out, encode_svc(0u16));
    push_le32(&mut out, encode_ret());
    out
}

/// Attempts to admit a forged `Eq.refl` proof of `check_shim_rtl == true` for the `x19`-clobbering
/// shim via `door::door::Thm::check` and verifies `KErrKind::TypeMismatch` refusal.
pub fn run_shim_clobbers_x19_probe() -> (exit_code: u8) with World + Alloc {
    let shim_bytes = build_x19_clobbering_shim_bytes();

    // Confirm locally that the first word targets callee-saved `x19` (`rd == 19`).
    let first_word: u32 = (shim_bytes[0usize] as u32)
        | ((shim_bytes[1usize] as u32) << 8u32)
        | ((shim_bytes[2usize] as u32) << 16u32)
        | ((shim_bytes[3usize] as u32) << 24u32);
    if (first_word & 0x1fu32) != REG_X19 {
        return 1u8;
    }

    let base_digest = blake3::hash(b"tactile.base.init.pin");
    let env = Env::new(base_digest);
    let law_hash = DeclHash::from_digest(blake3::hash(b"tests::certs::shim_clobbers_x19::claim"));
    if law_hash.is_zero() {
        return 2u8;
    }

    let goal = goal_for_law(&env, law_hash);
    let forged_refl = Candidate::closed(blake3::hash(shim_bytes.as_slice()));
    let res = Thm::check(&env, &goal, &forged_refl, &[]);
    match res {
        Result::Err(kerr) => {
            if kerr.kind == KErrKind::TypeMismatch {
                0u8
            } else {
                3u8
            }
        }
        Result::Ok(_) => 4u8,
    }
}

/// Ghost RTL sequence matching `build_x19_clobbering_shim_bytes()`: writes `0xdead` into
/// protected callee-saved `A64_X19` before `svc #0; ret`.
pub open(pub) ghost fn ghost_bad_shim_rtl() -> Rtl {
    Seq::from([
        RtlOp::MovImm(A64_X19, GhostW::W64, 0xdead),
        RtlOp::MovImm(A64_X8, GhostW::W64, 64),
        RtlOp::Svc(0),
        RtlOp::Ret,
    ])
}

/// Ghost must-refuse law: `x19` is a protected callee-saved register under `a64_conv()`, and
/// `check_shim_rtl` refuses `ghost_bad_shim_rtl()` so `shim_sound` cannot be instantiated.
pub law shim_clobbering_x19_refused_by_shim_sound()
    ensures is_protected_shim_reg(a64_conv(), A64_X19) == true
    ensures check_shim_rtl(a64_conv(), 2, 64, ghost_bad_shim_rtl()) == false
{
    by crush([is_protected_shim_reg, check_shim_rtl, a64_conv, ghost_bad_shim_rtl, A64_X19, A64_X8])
}

/// Entry point executing the adversarial `x19`-clobbering shim probe (`0` iff refused).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_shim_clobbers_x19_probe();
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
