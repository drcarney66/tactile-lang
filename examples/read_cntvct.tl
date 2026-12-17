//! Certified AArch64 system-register `asm fn` (`examples/read_cntvct.tl`).
//!
//! Demonstrates:
//! - Declaring system code that has no pure value operation in Core as a `#[target(a64)] pub asm fn`
//!   (`read_cntvct`, reading the architectural virtual counter register `CNTVCT_EL0`);
//! - Stating a deterministic contract `ensures t == a64_conv::cntvct_el0(s)` against the
//!   architectural state read (`tcb::spec::isa::a64::conv::cntvct_el0`);
//! - Verifying the encoded machine words (`mrs x0, cntvct_el0; ret`) directly through the decoder
//!   and RTL lifter (`machine::a64::asm::{decode_a64_asm_words, lift_a64_asm_words}`), ready for
//!   admission via `door::door::certify_asm::<A64Isa<..>>` (with zero simulation checker).

use door::door::certify_asm;
use door::types::{Cert, CertErr, ObjHash, SymId, Thm};
use ir::dialect::DefaultOracle;
use lang::int::{u32, u64};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::world::World;
use machine::a64::asm::{decode_a64_asm_words, lift_a64_asm_words};
use machine::a64::isa::A64Isa;
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use tcb::spec::isa::a64::conv::{self as a64_conv, A64_CNTVCT_EL0, A64_X0, State};
use tcb::spec::isa::a64::decode::{A64Insn, decode_word};
use tcb::spec::isa::a64::lift::lift;

/// Little-endian encoding of AArch64 `mrs x0, cntvct_el0` (`0xd53b_e040 | 0`).
pub const ENCODING_MRS_X0_CNTVCT: u32 = 0xd53b_e040u32;

/// Little-endian encoding of AArch64 `ret` (`br x30`, `0xd65f_03c0`).
pub const ENCODING_RET: u32 = 0xd65f_03c0u32;

/// Reads the AArch64 architectural virtual counter register `CNTVCT_EL0` into return register `x0`.
///
/// The ghost machine-state parameter `s` is erased at runtime (zero ABI arguments) and binds the
/// result `t` to the `cntvct_el0(s)` specification for `door::certify_asm`.
#[target(a64)]
pub asm fn read_cntvct(ghost s: &State) -> (t: u64)
    ensures t == a64_conv::cntvct_el0(s)
{
    "mrs {t:x}, cntvct_el0"
}

/// Computes wrapping elapsed counter ticks since `start` using `read_cntvct`.
#[target(a64)]
pub fn elapsed_ticks(start: u64, ghost s: &State) -> (dt: u64)
    ensures dt == a64_conv::cntvct_el0(s).wrapping_sub(start)
{
    let now = read_cntvct(ghost s);
    now.wrapping_sub(start)
}

/// Decoder verification: `mrs x0, cntvct_el0` decodes to `A64Insn::MrsCntvct(A64_X0)`.
pub law read_cntvct_insn_decodes()
    ensures decode_word(ENCODING_MRS_X0_CNTVCT) == Option::Some(A64Insn::MrsCntvct(A64_X0))
    by decide;

/// Decoder verification: the two-word body `[mrs x0, cntvct_el0, ret]` lies completely inside
/// the verified AArch64 subset.
pub law read_cntvct_body_decodes()
    ensures decode_a64_asm_words(Seq::from([ENCODING_MRS_X0_CNTVCT, ENCODING_RET])).is_some()
    by crush([decode_a64_asm_words, decode_word, ENCODING_MRS_X0_CNTVCT, ENCODING_RET]);

/// Lifter verification: lifting `[mrs x0, cntvct_el0, ret]` yields two RTL steps whose first
/// step copies `A64_CNTVCT_EL0` into `A64_X0`.
pub law read_cntvct_body_lifts()
    ensures lift_a64_asm_words(Seq::from([ENCODING_MRS_X0_CNTVCT, ENCODING_RET]))
        == Option::Some(Seq::from([
            lift(A64Insn::MrsCntvct(A64_X0)),
            lift(A64Insn::BranchReg { op: 2, rn: 30 }),
        ]))
    by crush([
        lift_a64_asm_words,
        decode_word,
        lift,
        A64_X0,
        A64_CNTVCT_EL0,
        ENCODING_MRS_X0_CNTVCT,
        ENCODING_RET,
    ]);

/// Admits the lift-refinement proof `lift_thm` for `read_cntvct` through `door::certify_asm`.
pub fn certify_read_cntvct(
    obj: ObjHash,
    sym: SymId,
    lift_thm: &Thm,
) -> (r: Result<Cert, CertErr>) with World + Alloc
    requires !obj.is_zero()
    ensures match r {
        Result::Ok(cert) => !cert.receipt_digest().is_zero(),
        Result::Err(_) => true,
    }
{
    certify_asm::<A64Isa<DefaultOracle, EmptyExts>>(obj, sym, lift_thm)
}
