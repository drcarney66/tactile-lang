//! Native compiled Tactile metatheory & reflective proof accelerators
//! (`compiler/driver/pcb_accel.tl`).
//!
//! Provides zero-shim compiled Tactile implementations matching `pcb/lean` + `machine/lean`
//! and `tactics/reflect/*`:
//! - **4-stage Binary PCC accelerator (`--fast-cert`):** exact semantics of `Pcb.inst_check`,
//!   `Machine.sim_check_core_mir_fast`, `Machine.sim_check_mir_a64_fast`, and
//!   `Machine.a64LayoutCheckChunksFast` + `a64DecodeWord` over real `PccFunArtifact`s.
//! - **Reflective proof verifiers:** compiled mirrors of `tactics::reflect::{lia_check,
//!   bv_check, ring_check, cc_check}` operating directly on `LiaProblem`/`FarkasCert`,
//!   `BvProblem`/`BvCert`, `RingProblem`/`RingCert`, and `CcProblem`/`CcCert`.
//! - **Synthetic `N = 1,000`-insn 4-stage benchmark (`--bench-accel-1000`)** and **14-class
//!   general PCB attack-class checkers (`--parity-14`)** for native-vs-Lean-4 parity checks.

use crate::accel_core::{
    A64_TAG_BRANCH, A64_TAG_BRK, A64_TAG_RET, A64_TAG_STP, BV_OP_ADD, BV_OP_AND, BV_OP_EQ,
    BV_OP_LSHR, BV_OP_MUL, BV_OP_NEG, BV_OP_NOT, BV_OP_OR, BV_OP_SHL, BV_OP_SUB, BV_OP_ULE,
    BV_OP_ULT, BV_OP_XOR, CC_CONG1, CC_CONG2, CC_CONG3, CC_HYP, CC_REFL, CC_SYM, CC_TRANS,
    LIA_MAX_ROWS, LIA_MAX_VAL, LIA_MAX_VARS, OP_CHK_ADD, OP_CHK_SHL, OP_CHK_SHR, OP_CHK_SUB,
    OP_INDEX, OP_INDEX32, OP_INDEX_U, OP_INDEX_U32, OP_WRAP_ADD, OP_WRAP_SHL, OP_WRAP_SHR,
    OP_WRAP_SUB, RING_MAX_COEFF, a64_decode_brk_imm_native, a64_decode_tag_native,
    accel_data_check_core, accel_inst_check_core, accel_layout_check_words, accel_link_check_core,
    accel_pcb_wf_core, accel_sim_core_mir_core, accel_sim_mir_a64_core,
    bv_check_implication_rows_native, bv_eval_op_native, bv_trunc_native, cc_verify_steps_native,
    check_store_live_safe_native as core_check_store_live_safe, data_bytes_eq_native,
    lia_farkas_check_native, ring_poly_eq_native, ring_poly_is_zero_native, sim_ma_abi_ok_native,
    wf_extern_freshness_native, wf_linear_tokens_native,
};
use crate::pcc_emit::{
    PccBlock, PccEdge, PccFunArtifact, PccInst, PccOp, PccOpnd, PccTerm, PccWalkEntry,
};
use crate::prove_synth::push_u64_dec;
use ir::dialect::{Radix, W};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i64, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::os::time::monotonic_ns;
use tactics::reflect::bv_check::{BvCert, BvNode, BvProblem};
use tactics::reflect::cc_check::{CcCert, CcEq, CcNode, CcProblem, CcStep};
use tactics::reflect::lia_check::{FarkasCert, LiaNode, LiaProblem};
use tactics::reflect::ring_check::{
    ExpNode, RingCert, RingCofactor, RingDomain, RingEq, RingNode, RingProblem,
};

// ---- Helper Utilities -------------------------------------------------------------------------------

fn accel_now_ns() -> u64 with World {
    match monotonic_ns() {
        Result::Ok(t) => t,
        Result::Err(_) => 0u64,
    }
}

fn push_f64_2dp_from_ns(out: &mut String, total_ns: u64, denom: u64) with Alloc {
    if denom == 0u64 {
        out.push_str("0.00");
        return;
    }
    // hundredths of a microsecond = total_ns / (denom * 10)
    let hundredths = (total_ns / 10u64) / denom;
    let whole = hundredths / 100u64;
    let frac = hundredths % 100u64;
    push_u64_dec(out, whole);
    out.push('.');
    if frac < 10u64 {
        out.push('0');
    }
    push_u64_dec(out, frac);
}

// ---- Exact Native A64 32-bit Instruction Decoder (`MirA64.lean::a64DecodeWord`) ---------------------

#[derive(Copy, Clone, Eq)]
pub enum A64DecKind {
    AluAdd(bool),
    AluSub(bool),
    AluAnd(bool),
    AluOr(bool),
    AluXor(bool),
    AddsReg(bool),
    SubsReg(bool),
    AddImm(bool, u32, u32, u32, bool),
    SubImm(bool, u32, u32, u32, bool),
    AddsImm(bool),
    SubsImm(bool),
    AluRegShifted(bool, bool, bool),
    LdrUoff(u8, u32, u32),
    StrUoff(u8, u32, u32),
    LdrReg(u8, u32),
    StrReg(u8, u32),
    Stp(u8),
    Ldp(u8),
    Csel(bool),
    Csinc(bool),
    Movz(bool),
    Movk(bool),
    Madd(bool),
    Msub(bool),
    Udiv(bool),
    Lslv(bool),
    Lsrv(bool),
    Ubfm(bool),
    ExtWord(bool),
    Branch(i64),
    CallBl,
    BCond(u32, i64),
    Cbz(bool, u32, i64),
    Cbnz(bool, u32, i64),
    Ret,
    Nop,
    Brk(u16),
    Svc(u16),
    Blr(u32),
}

fn sign_ext_26(v: u32) -> i64 {
    if (v & 0x0200_0000u32) != 0u32 {
        (v as i64) - 0x0400_0000i64
    } else {
        v as i64
    }
}

fn sign_ext_19(v: u32) -> i64 {
    if (v & 0x0004_0000u32) != 0u32 {
        (v as i64) - 0x0008_0000i64
    } else {
        v as i64
    }
}

/// Exact bit-for-bit native Tactile mirror of `Machine.a64DecodeWord` (`MirA64.lean:2245-2368`),
/// delegating instruction class identification directly through certified `a64_decode_tag_native`
/// and `a64_decode_brk_imm_native`.
pub fn a64_decode_word_native(word: u32) -> Option<A64DecKind> {
    let tag = a64_decode_tag_native(word);
    let is64 = ((word >> 31u32) & 1u32) == 1u32;
    match tag {
        0u32 => Option::None,
        1u32 => Option::Some(A64DecKind::AluAdd(is64)),
        2u32 => Option::Some(A64DecKind::AluSub(is64)),
        3u32 => Option::Some(A64DecKind::AluAnd(is64)),
        4u32 => Option::Some(A64DecKind::AluOr(is64)),
        5u32 => Option::Some(A64DecKind::AluXor(is64)),
        6u32 => Option::Some(A64DecKind::AddsReg(is64)),
        7u32 => Option::Some(A64DecKind::SubsReg(is64)),
        8u32 => Option::Some(A64DecKind::AddImm(
            is64,
            word & 0x1fu32,
            (word >> 5u32) & 0x1fu32,
            (word >> 10u32) & 0xfffu32,
            ((word >> 22u32) & 1u32) == 1u32,
        )),
        9u32 => Option::Some(A64DecKind::SubImm(
            is64,
            word & 0x1fu32,
            (word >> 5u32) & 0x1fu32,
            (word >> 10u32) & 0xfffu32,
            ((word >> 22u32) & 1u32) == 1u32,
        )),
        10u32 => Option::Some(A64DecKind::AddsImm(is64)),
        11u32 => Option::Some(A64DecKind::SubsImm(is64)),
        12u32 => Option::Some(A64DecKind::AluRegShifted(
            is64,
            ((word >> 30u32) & 1u32) == 1u32,
            ((word >> 29u32) & 1u32) == 1u32,
        )),
        13u32 => {
            let sz = (word >> 30u32) & 3u32;
            let imm12 = (word >> 10u32) & 0xfffu32;
            let rn = (word >> 5u32) & 0x1fu32;
            if sz == 3u32 {
                Option::Some(A64DecKind::LdrUoff(64u8, rn, imm12 * 8u32))
            } else if sz == 2u32 {
                Option::Some(A64DecKind::LdrUoff(32u8, rn, imm12 * 4u32))
            } else if sz == 1u32 {
                Option::Some(A64DecKind::LdrUoff(16u8, rn, imm12 * 2u32))
            } else {
                Option::Some(A64DecKind::LdrUoff(8u8, rn, imm12))
            }
        }
        14u32 => {
            let sz = (word >> 30u32) & 3u32;
            let imm12 = (word >> 10u32) & 0xfffu32;
            let rn = (word >> 5u32) & 0x1fu32;
            if sz == 3u32 {
                Option::Some(A64DecKind::StrUoff(64u8, rn, imm12 * 8u32))
            } else if sz == 2u32 {
                Option::Some(A64DecKind::StrUoff(32u8, rn, imm12 * 4u32))
            } else if sz == 1u32 {
                Option::Some(A64DecKind::StrUoff(16u8, rn, imm12 * 2u32))
            } else {
                Option::Some(A64DecKind::StrUoff(8u8, rn, imm12))
            }
        }
        15u32 => {
            let sz = (word >> 30u32) & 3u32;
            let rn = (word >> 5u32) & 0x1fu32;
            let wb: u8 = if sz == 3u32 { 64u8 } else if sz == 2u32 { 32u8 } else if sz == 1u32 { 16u8 } else { 8u8 };
            Option::Some(A64DecKind::LdrReg(wb, rn))
        }
        16u32 => {
            let sz = (word >> 30u32) & 3u32;
            let rn = (word >> 5u32) & 0x1fu32;
            let wb: u8 = if sz == 3u32 { 64u8 } else if sz == 2u32 { 32u8 } else if sz == 1u32 { 16u8 } else { 8u8 };
            Option::Some(A64DecKind::StrReg(wb, rn))
        }
        17u32 => {
            let wb: u8 = if ((word >> 30u32) & 3u32) == 2u32 { 64u8 } else { 32u8 };
            Option::Some(A64DecKind::Stp(wb))
        }
        18u32 => {
            let wb: u8 = if ((word >> 30u32) & 3u32) == 2u32 { 64u8 } else { 32u8 };
            Option::Some(A64DecKind::Ldp(wb))
        }
        19u32 => Option::Some(A64DecKind::Csel(is64)),
        20u32 => Option::Some(A64DecKind::Csinc(is64)),
        21u32 => Option::Some(A64DecKind::Movz(is64)),
        22u32 => Option::Some(A64DecKind::Movk(is64)),
        23u32 => Option::Some(A64DecKind::Madd(is64)),
        24u32 => Option::Some(A64DecKind::Msub(is64)),
        25u32 => Option::Some(A64DecKind::Udiv(is64)),
        26u32 => Option::Some(A64DecKind::Lslv(is64)),
        27u32 => Option::Some(A64DecKind::Lsrv(is64)),
        28u32 => Option::Some(A64DecKind::Ubfm(is64)),
        29u32 => Option::Some(A64DecKind::ExtWord(is64)),
        30u32 => Option::Some(A64DecKind::Branch(sign_ext_26(word & 0x03ff_ffffu32))),
        31u32 => Option::Some(A64DecKind::CallBl),
        32u32 => Option::Some(A64DecKind::BCond(
            word & 0xfu32,
            sign_ext_19((word >> 5u32) & 0x7ffffu32),
        )),
        33u32 => Option::Some(A64DecKind::Cbz(
            is64,
            word & 0x1fu32,
            sign_ext_19((word >> 5u32) & 0x7ffffu32),
        )),
        34u32 => Option::Some(A64DecKind::Cbnz(
            is64,
            word & 0x1fu32,
            sign_ext_19((word >> 5u32) & 0x7ffffu32),
        )),
        35u32 => Option::Some(A64DecKind::Ret),
        36u32 => Option::Some(A64DecKind::Nop),
        37u32 => Option::Some(A64DecKind::Brk(u16::truncate(a64_decode_brk_imm_native(word)))),
        38u32 => Option::Some(A64DecKind::Svc(u16::truncate((word >> 5u32) & 0xffffu32))),
        39u32 => Option::Some(A64DecKind::Blr((word >> 5u32) & 0x1fu32)),
        _ => Option::None,
    }
}

fn is_sel_default_dec(d: A64DecKind) -> bool {
    match d {
        A64DecKind::AluAdd(_)
        | A64DecKind::AluSub(_)
        | A64DecKind::AluAnd(_)
        | A64DecKind::AluOr(_)
        | A64DecKind::AluXor(_)
        | A64DecKind::AluRegShifted(_, _, _)
        | A64DecKind::AddImm(_, _, _, _, _)
        | A64DecKind::SubImm(_, _, _, _, _)
        | A64DecKind::Csel(_)
        | A64DecKind::Csinc(_)
        | A64DecKind::Movz(_)
        | A64DecKind::Movk(_)
        | A64DecKind::Madd(_)
        | A64DecKind::Msub(_)
        | A64DecKind::Udiv(_)
        | A64DecKind::Lslv(_)
        | A64DecKind::Lsrv(_)
        | A64DecKind::Ubfm(_)
        | A64DecKind::ExtWord(_)
        | A64DecKind::Nop => true,
        _ => false,
    }
}

/// Exact check matching `MirA64.lean::a64CheckSelWordFast` + `a64IsInsn`,
/// delegating every word decode directly through certified `a64_decode_word_native`.
fn a64_word_matches_pcc_op(op: PccOp, word: u32) -> bool {
    let dec = match a64_decode_word_native(word) {
        Option::Some(d) => d,
        Option::None => return false,
    };
    match op {
        PccOp::WrapAdd | PccOp::ChkAdd | PccOp::AddLsr1 | PccOp::AddLsl1 => match dec {
            A64DecKind::AluAdd(true)
            | A64DecKind::AddImm(true, _, _, _, _)
            | A64DecKind::AluRegShifted(true, false, false) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapSub | PccOp::ChkSub => match dec {
            A64DecKind::AluSub(true)
            | A64DecKind::SubImm(true, _, _, _, _)
            | A64DecKind::AluRegShifted(true, true, false) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapMul => match dec {
            A64DecKind::Madd(true) | A64DecKind::Msub(true) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapDiv => match dec {
            A64DecKind::Udiv(true) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapRem => match dec {
            A64DecKind::Msub(true) | A64DecKind::Udiv(true) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapAnd => match dec {
            A64DecKind::AluAnd(true) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapOr | PccOp::MovReg => match dec {
            A64DecKind::AluOr(true) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapXor => match dec {
            A64DecKind::AluXor(true) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::WrapShl | PccOp::ChkShl | PccOp::WrapShr | PccOp::ChkShr | PccOp::Clz64
        | PccOp::Widen | PccOp::Trunc | PccOp::MovConst(_) | PccOp::Nop => {
            is_sel_default_dec(dec)
        }
        PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => match dec {
            A64DecKind::LdrReg(_, _) | A64DecKind::LdrUoff(_, _, _) => true,
            _ => false,
        },
        PccOp::CmpEq | PccOp::CmpNe | PccOp::CmpLt | PccOp::CmpLe => match dec {
            A64DecKind::SubsReg(true) | A64DecKind::SubsImm(true) | A64DecKind::Csinc(_) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::Select | PccOp::SliceCopy => match dec {
            A64DecKind::Csel(_) | A64DecKind::Csinc(_) => true,
            _ => is_sel_default_dec(dec),
        },
        PccOp::FrameSave(_, _) => match dec {
            A64DecKind::Stp(_) => true,
            _ => false,
        },
        PccOp::FrameRestore(_, _) => match dec {
            A64DecKind::Ldp(_) => true,
            _ => false,
        },
        PccOp::FrameAdj(_) => match dec {
            A64DecKind::SubImm(_, 31u32, 31u32, _, _)
            | A64DecKind::AddImm(_, 31u32, 31u32, _, _)
            | A64DecKind::AddImm(_, 29u32, 31u32, 0u32, false)
            | A64DecKind::AddImm(_, 31u32, 29u32, 0u32, false)
            | A64DecKind::Nop => true,
            _ => false,
        },
        PccOp::LdrPhys(w, base_reg, off) => match dec {
            A64DecKind::LdrUoff(w2, rn, boff) => w == w2 && base_reg == rn && off == boff,
            A64DecKind::LdrReg(w2, rn) => w == w2 && base_reg == rn,
            _ => false,
        },
        PccOp::StrPhys(w, base_reg, off) => match dec {
            A64DecKind::StrUoff(w2, rn, boff) => w == w2 && base_reg == rn && off == boff,
            A64DecKind::StrReg(w2, rn) => w == w2 && base_reg == rn,
            _ => false,
        },
        PccOp::LoadMem(_) => match dec {
            A64DecKind::LdrReg(_, _) | A64DecKind::LdrUoff(_, _, _) => true,
            _ => false,
        },
        PccOp::StoreMem(_) => match dec {
            A64DecKind::StrReg(_, _) | A64DecKind::StrUoff(_, _, _) => true,
            _ => false,
        },
        PccOp::CallDirect(_) => match dec {
            A64DecKind::CallBl => true,
            _ => false,
        },
        PccOp::CallExtern(_) => match dec {
            A64DecKind::CallBl | A64DecKind::Svc(_) => true,
            _ => false,
        },
    }
}

// ---- 4-Stage Native Binary PCC Accelerator (`check_pcc_artifact_fast`) ------------------------------

pub struct FastCertResult {
    pub ok: bool,
    pub inst_ok: bool,
    pub sim_cm_ok: bool,
    pub sim_ma_ok: bool,
    pub layout_ok: bool,
    pub insns: usize,
    pub inst_ns: u64,
    pub sim_cm_ns: u64,
    pub sim_ma_ns: u64,
    pub layout_ns: u64,
    pub total_ns: u64,
}

fn pcc_op_is_checked(op: PccOp) -> bool {
    match op {
        PccOp::ChkAdd | PccOp::ChkSub | PccOp::ChkShl | PccOp::ChkShr | PccOp::Index | PccOp::Index32 => true,
        _ => false,
    }
}

fn pcc_op_is_call(op: PccOp) -> bool {
    match op {
        PccOp::CallDirect(_) | PccOp::CallExtern(_) => true,
        _ => false,
    }
}

fn pcc_op_is_frame(op: PccOp) -> bool {
    match op {
        PccOp::FrameSave(_, _) | PccOp::FrameRestore(_, _) | PccOp::FrameAdj(_) => true,
        _ => false,
    }
}

fn find_extern_iface(externs: &[(u64, u32, u32)], eid: u64) -> Option<(u32, u32)> {
    for i in 0usize..externs.len() {
        if externs[i].0 == eid {
            return Option::Some((externs[i].1, externs[i].2));
        }
    }
    Option::None
}

fn pcc_op_notrap_lowered_eq(src_op: PccOp, mir_op: PccOp) -> bool {
    if src_op == mir_op {
        return true;
    }
    match (src_op, mir_op) {
        (PccOp::ChkAdd, PccOp::WrapAdd)
        | (PccOp::ChkSub, PccOp::WrapSub)
        | (PccOp::ChkShl, PccOp::WrapShl)
        | (PccOp::ChkShr, PccOp::WrapShr)
        | (PccOp::Index, PccOp::IndexU)
        | (PccOp::Index32, PccOp::IndexU32) => true,
        _ => false,
    }
}

fn find_callee_iface(callees: &[(u64, u32, u32)], cfid: u64) -> Option<(u32, u32)> {
    for i in 0usize..callees.len() {
        if callees[i].0 == cfid {
            return Option::Some((callees[i].1, callees[i].2));
        }
    }
    Option::None
}

fn find_block_by_id(blocks: &[PccBlock], bid: u32) -> Option<usize> {
    // Fast-path direct index when blocks are densely numbered `0..n`
    let idx = bid as usize;
    if idx < blocks.len() && blocks[idx].blk_id == bid {
        return Option::Some(idx);
    }
    for i in 0usize..blocks.len() {
        if blocks[i].blk_id == bid {
            return Option::Some(i);
        }
    }
    Option::None
}

fn opnd_valid_at(opnd: PccOpnd, num_params: u32, cur_at: u32) -> bool {
    match opnd {
        PccOpnd::Param(i) => i < num_params,
        PccOpnd::Res(i) => i < cur_at,
        PccOpnd::Lit0 | PccOpnd::Lit1 | PccOpnd::LitU64(_) | PccOpnd::LitBool(_) => true,
    }
}

fn has_site_at(sites: &[(u32, u32, u32)], blk: u32, at: u32) -> Option<u32> {
    // O(log N) binary search over `(blk, at)`-sorted site entries (zero quadratic scan!)
    let mut lo: usize = 0usize;
    let mut hi: usize = sites.len();
    while lo < hi
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        let sb = sites[mid].1;
        let sa = sites[mid].2;
        if sb == blk && sa == at {
            return Option::Some(sites[mid].0);
        }
        if sb < blk || (sb == blk && sa < at) {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    Option::None
}

fn has_fact_for(facts: &[(u32, u32, u32)], blk: u32, at: u32, site: u32) -> bool {
    // O(log N) binary search over `(blk, at)`-sorted NoTrap fact entries
    let mut lo: usize = 0usize;
    let mut hi: usize = facts.len();
    while lo < hi
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        let fb = facts[mid].0;
        let fa = facts[mid].1;
        if fb == blk && fa == at {
            return facts[mid].2 == site;
        }
        if fb < blk || (fb == blk && fa < at) {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    false
}

fn has_site_at_cursor(sites: &[(u32, u32, u32)], blk: u32, at: u32, cursor: &mut usize) -> Option<u32> {
    let mut c = *cursor;
    while c < sites.len()
        decreases sites.len() - c
    {
        let sb = sites[c].1;
        let sa = sites[c].2;
        if sb == blk && sa == at {
            *cursor = c + 1usize;
            return Option::Some(sites[c].0);
        }
        if sb < blk || (sb == blk && sa < at) {
            c += 1usize;
        } else {
            break;
        }
    }
    *cursor = c;
    has_site_at(sites, blk, at)
}

fn has_fact_for_cursor(facts: &[(u32, u32, u32)], blk: u32, at: u32, site: u32, cursor: &mut usize) -> bool {
    let mut c = *cursor;
    while c < facts.len()
        decreases facts.len() - c
    {
        let fb = facts[c].0;
        let fa = facts[c].1;
        if fb == blk && fa == at {
            *cursor = c + 1usize;
            return facts[c].2 == site;
        }
        if fb < blk || (fb == blk && fa < at) {
            c += 1usize;
        } else {
            break;
        }
    }
    *cursor = c;
    has_fact_for(facts, blk, at, site)
}

fn pcc_op_to_core_code(op: PccOp) -> u32 {
    match op {
        PccOp::ChkAdd => OP_CHK_ADD,
        PccOp::ChkSub => OP_CHK_SUB,
        PccOp::ChkShl => OP_CHK_SHL,
        PccOp::ChkShr => OP_CHK_SHR,
        PccOp::Index => OP_INDEX,
        PccOp::Index32 => OP_INDEX32,
        PccOp::WrapAdd => OP_WRAP_ADD,
        PccOp::WrapSub => OP_WRAP_SUB,
        PccOp::WrapShl => OP_WRAP_SHL,
        PccOp::WrapShr => OP_WRAP_SHR,
        PccOp::IndexU => OP_INDEX_U,
        PccOp::IndexU32 => OP_INDEX_U32,
        PccOp::WrapMul => 30u32,
        PccOp::WrapDiv => 31u32,
        PccOp::WrapRem => 32u32,
        PccOp::WrapAnd => 33u32,
        PccOp::WrapOr => 34u32,
        PccOp::WrapXor => 35u32,
        PccOp::SliceCopy => 36u32,
        PccOp::CmpEq => 37u32,
        PccOp::CmpNe => 38u32,
        PccOp::CmpLt => 39u32,
        PccOp::CmpLe => 40u32,
        PccOp::Select => 41u32,
        PccOp::AddLsr1 => 42u32,
        PccOp::AddLsl1 => 43u32,
        PccOp::Clz64 => 44u32,
        PccOp::Widen => 45u32,
        PccOp::Trunc => 46u32,
        PccOp::MovConst(_) => 47u32,
        PccOp::MovReg => 48u32,
        PccOp::FrameSave(_, _) => 49u32,
        PccOp::FrameRestore(_, _) => 50u32,
        PccOp::FrameAdj(_) => 51u32,
        PccOp::LdrPhys(_, _, _) => 52u32,
        PccOp::StrPhys(_, _, _) => 53u32,
        PccOp::LoadMem(_) => 54u32,
        PccOp::StoreMem(_) => 55u32,
        PccOp::CallDirect(_) => 56u32,
        PccOp::CallExtern(_) => 57u32,
        PccOp::Nop => 58u32,
    }
}

/// Flat Structure-of-Arrays projection of a `PccFunArtifact` for direct zero-allocation
/// verification by `accel_core::{accel_inst_check_core, accel_sim_core_mir_core,
/// accel_sim_mir_a64_core, accel_layout_check_words}`.
pub struct PccPackedSoa {
    pub inst_struct_ok: bool,
    pub layout_struct_ok: bool,
    pub src_arity: u32,
    pub inst_arity: u32,
    pub src_ret_arity: u32,
    pub inst_ret_arity: u32,
    pub src_ops: Vec<u32>,
    pub mir_ops: Vec<u32>,
    pub has_site: Vec<u8>,
    pub has_fact: Vec<u8>,
    pub max_num_params: u32,
    pub walk_ops: Vec<u32>,
    pub use_arg0: Vec<u32>,
    pub use_arg1: Vec<u32>,
    pub edge_target: Vec<u32>,
    pub edge_arg_cnt: Vec<u32>,
    pub blk_param_cnt: Vec<u32>,
    pub dst_regs: Vec<u32>,
    pub has_frame: bool,
    pub written_regs_mask: u64,
    pub saved_regs_mask: u64,
    pub frame_bytes: u64,
    pub has_probe_loop: bool,
    pub require_no_brk: bool,
    pub raw_words: Vec<u32>,
    pub expected_tags: Vec<u32>,
    pub trap_widx: Vec<usize>,
    pub trap_imms: Vec<u32>,
}

impl Drop for PccPackedSoa {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccPackedSoa {
            inst_struct_ok: _,
            layout_struct_ok: _,
            src_arity: _,
            inst_arity: _,
            src_ret_arity: _,
            inst_ret_arity: _,
            src_ops,
            mir_ops,
            has_site,
            has_fact,
            max_num_params: _,
            walk_ops,
            use_arg0,
            use_arg1,
            edge_target,
            edge_arg_cnt,
            blk_param_cnt,
            dst_regs,
            has_frame: _,
            written_regs_mask: _,
            saved_regs_mask: _,
            frame_bytes: _,
            has_probe_loop: _,
            require_no_brk: _,
            raw_words,
            expected_tags,
            trap_widx,
            trap_imms,
        } = self;
        let _ = (
            src_ops,
            mir_ops,
            has_site,
            has_fact,
            walk_ops,
            use_arg0,
            use_arg1,
            edge_target,
            edge_arg_cnt,
            blk_param_cnt,
            dst_regs,
            raw_words,
            expected_tags,
            trap_widx,
            trap_imms,
        );
    }
}

fn encode_ssa_use_opnd(
    opnd: PccOpnd,
    blk_num_params: u32,
    cur_res: u32,
    max_num_params: u32,
    res_to_global: &[u32],
) -> u32 {
    match opnd {
        PccOpnd::Param(p) => {
            if p < blk_num_params { p } else { 0xffff_fffeu32 }
        }
        PccOpnd::Res(r) => {
            if r < cur_res && (r as usize) < res_to_global.len() {
                max_num_params + res_to_global[r as usize]
            } else {
                0xffff_fffeu32
            }
        }
        PccOpnd::Lit0 | PccOpnd::Lit1 | PccOpnd::LitU64(_) | PccOpnd::LitBool(_) => 0xffff_ffffu32,
    }
}

/// Projects `PccFunArtifact` into flat SoA `Vec` slices consumed directly by the 4 certified
/// `accel_core` Stage 1–4 checkers. Fails closed (`Option::None`) if structural preconditions or
/// `accel_core` size bounds are violated.
pub fn pack_pcc_soa(a: &PccFunArtifact) -> Option<PccPackedSoa> with Alloc {
    let n_blks = a.blocks.len();
    if n_blks == 0usize {
        return Option::None;
    }
    let entry_idx = match find_block_by_id(a.blocks.as_slice(), 0u32) {
        Option::Some(i) => i,
        Option::None => return Option::None,
    };

    let mut blk_param_cnt: Vec<u32> = Vec::with_capacity(n_blks);
    let mut max_num_params: u32 = a.arity;
    let mut est_insns: usize = 0usize;
    for bi in 0usize..n_blks {
        let np = a.blocks[bi].num_params;
        blk_param_cnt.push(np);
        if np > max_num_params {
            max_num_params = np;
        }
        est_insns += a.blocks[bi].body.len();
    }
    if max_num_params > 65_536u32 || est_insns > 1_048_576usize {
        return Option::None;
    }

    let code_words = a.raw_words.len();
    let code_bytes = u32::truncate(code_words) * 4u32;
    let mut raw_words: Vec<u32> = Vec::with_capacity(code_words);
    let mut expected_tags: Vec<u32> = Vec::with_capacity(code_words);
    let mut word_is_blk_start: Vec<u8> = Vec::with_capacity(code_words);
    for wi in 0usize..code_words {
        raw_words.push(a.raw_words[wi]);
        expected_tags.push(0u32);
        word_is_blk_start.push(0u8);
    }
    for oi in 0usize..a.blk_offsets.len() {
        let off = a.blk_offsets[oi];
        if (off & 3u32) == 0u32 {
            let widx = (off / 4u32) as usize;
            if widx < code_words {
                word_is_blk_start.update(widx, |b| *b = 1u8);
            }
        }
    }

    let mut src_ops: Vec<u32> = Vec::with_capacity(est_insns);
    let mut mir_ops: Vec<u32> = Vec::with_capacity(est_insns);
    let mut has_site: Vec<u8> = Vec::with_capacity(est_insns);
    let mut has_fact: Vec<u8> = Vec::with_capacity(est_insns);
    let mut walk_ops: Vec<u32> = Vec::with_capacity(est_insns);
    let mut use_arg0: Vec<u32> = Vec::with_capacity(est_insns);
    let mut use_arg1: Vec<u32> = Vec::with_capacity(est_insns);
    let mut dst_regs: Vec<u32> = Vec::with_capacity(est_insns);
    let mut edge_target: Vec<u32> = Vec::with_capacity(n_blks * 2usize);
    let mut edge_arg_cnt: Vec<u32> = Vec::with_capacity(n_blks * 2usize);
    let mut trap_widx: Vec<usize> = Vec::new();
    let mut trap_imms: Vec<u32> = Vec::new();

    let mut inst_struct_ok = true;
    let mut layout_struct_ok = code_words > 0usize
        && a.blk_offsets.len() > 0usize
        && a.blk_offsets[0usize] == 0u32;
    let inst_arity = a.blocks[entry_idx].num_params;
    let mut inst_ret_arity = a.ret_arity;
    let mut has_frame = a.frame_bytes > 0u32;
    let mut has_frame_adj = false;
    let mut written_regs_mask: u64 = 0u64;
    let mut saved_regs_mask: u64 = 0u64;
    let mut require_no_brk = true;

    let mut site_cursor: usize = 0usize;
    let mut fact_cursor: usize = 0usize;
    let mut walk_idx: usize = 0usize;

    for bi in 0usize..n_blks {
        let blk = &a.blocks[bi];
        let bid = blk.blk_id as usize;
        let mut blk_layout_valid = bid < a.blk_offsets.len();
        let mut blk_word: usize = 0usize;
        if blk_layout_valid {
            let blk_off = a.blk_offsets[bid];
            if (blk_off & 3u32) != 0u32 {
                blk_layout_valid = false;
            } else {
                blk_word = (blk_off / 4u32) as usize;
                if blk_word >= code_words || blk_word + blk.body.len() > code_words {
                    blk_layout_valid = false;
                }
            }
        }
        if !blk_layout_valid {
            layout_struct_ok = false;
        }

        let mut non_frame_at: u32 = 0u32;
        let mut cur_res: u32 = 0u32;
        let mut res_to_global: Vec<u32> = Vec::with_capacity(blk.body.len());

        for ii in 0usize..blk.body.len() {
            let inst = &blk.body[ii];

            // Stage 4: match word against `inst.mir_op` and record expected A64 tag + STP saves
            if blk_layout_valid {
                let widx = blk_word + ii;
                let w = a.raw_words[widx];
                if a64_word_matches_pcc_op(inst.mir_op, w) {
                    let tag = a64_decode_tag_native(w);
                    expected_tags.update(widx, |t| *t = tag);
                    if let PccOp::FrameSave(_, _) = inst.mir_op {
                        if tag == A64_TAG_STP {
                            let rt1 = w & 0x1fu32;
                            let rt2 = (w >> 10u32) & 0x1fu32;
                            saved_regs_mask = saved_regs_mask | (1u64 << rt1) | (1u64 << rt2);
                        }
                    }
                } else {
                    layout_struct_ok = false;
                }
            }

            if pcc_op_is_frame(inst.mir_op) {
                has_frame = true;
                if let PccOp::FrameAdj(_) = inst.mir_op {
                    has_frame_adj = true;
                }
                if !inst.args.is_empty() {
                    inst_struct_ok = false;
                }
                continue;
            }

            let global_i = u32::truncate(src_ops.len());
            let mut a0: u32 = 0xffff_ffffu32;
            let mut a1: u32 = 0xffff_ffffu32;
            if inst.args.len() >= 1usize {
                a0 = encode_ssa_use_opnd(inst.args[0usize], blk.num_params, cur_res, max_num_params, res_to_global.as_slice());
                if a0 == 0xffff_fffeu32 {
                    inst_struct_ok = false;
                }
            }
            if inst.args.len() >= 2usize {
                a1 = encode_ssa_use_opnd(inst.args[1usize], blk.num_params, cur_res, max_num_params, res_to_global.as_slice());
                if a1 == 0xffff_fffeu32 {
                    inst_struct_ok = false;
                }
            }
            for ai in 2usize..inst.args.len() {
                if !opnd_valid_at(inst.args[ai], blk.num_params, cur_res) {
                    inst_struct_ok = false;
                    a1 = 0xffff_fffeu32;
                }
            }

            let mut site_flag: u8 = 0u8;
            let mut fact_flag: u8 = 0u8;
            if pcc_op_is_checked(inst.src_op) {
                if let Option::Some(sid) = has_site_at_cursor(a.sites.as_slice(), blk.blk_id, non_frame_at, &mut site_cursor) {
                    site_flag = 1u8;
                    if inst.src_op != inst.mir_op {
                        if has_fact_for_cursor(a.facts.as_slice(), blk.blk_id, non_frame_at, sid, &mut fact_cursor) {
                            fact_flag = 1u8;
                        }
                    }
                }
            }

            let mut res_inc: u32 = 1u32;
            if let PccOp::CallDirect(cfid) = inst.src_op {
                match find_callee_iface(a.callees.as_slice(), cfid) {
                    Option::Some((carity, cret)) => {
                        if inst.args.len() != (carity as usize) {
                            inst_struct_ok = false;
                        }
                        res_inc = cret;
                    }
                    Option::None => {
                        inst_struct_ok = false;
                    }
                }
            }
            if let PccOp::CallExtern(eid) = inst.src_op {
                if !a.externs.is_empty() {
                    match find_extern_iface(a.externs.as_slice(), eid) {
                        Option::Some((earity, eret)) => {
                            if inst.args.len() != (earity as usize) {
                                inst_struct_ok = false;
                            }
                            res_inc = eret;
                        }
                        Option::None => {
                            inst_struct_ok = false;
                        }
                    }
                }
            }

            let (sop_code, mop_code) = if pcc_op_notrap_lowered_eq(inst.src_op, inst.mir_op) {
                (pcc_op_to_core_code(inst.src_op), pcc_op_to_core_code(inst.mir_op))
            } else {
                // Force mismatch in `accel_inst_check_core` and `accel_sim_core_mir_core`
                // even if two distinct parameterized variants share a base opcode.
                (2u32, 1u32)
            };

            let (wop_code, dreg) = if pcc_op_is_call(inst.src_op) {
                (mop_code, 0u32)
            } else if walk_idx < a.walk.len() {
                let we = &a.walk[walk_idx];
                let exp_args = if inst.src_op == PccOp::SliceCopy { 3usize } else { inst.args.len() };
                let walk_match = (pcc_op_notrap_lowered_eq(inst.src_op, we.sym_op) || we.sym_op == inst.mir_op)
                    && we.args.len() == exp_args;
                let wc = if walk_match { pcc_op_to_core_code(we.sym_op) } else { 0u32 };
                let r = we.dst_reg;
                if r <= 31u32 {
                    written_regs_mask = written_regs_mask | (1u64 << r);
                }
                walk_idx += 1usize;
                (wc, r)
            } else {
                (mop_code, 0u32)
            };

            src_ops.push(sop_code);
            mir_ops.push(mop_code);
            has_site.push(site_flag);
            has_fact.push(fact_flag);
            walk_ops.push(wop_code);
            use_arg0.push(a0);
            use_arg1.push(a1);
            dst_regs.push(dreg);

            for _ in 0u32..res_inc {
                res_to_global.push(global_i);
            }
            non_frame_at += 1u32;
            cur_res += res_inc;
        }

        let body_len = cur_res;
        let rel_word = blk_word + blk.body.len();
        match &blk.term {
            PccTerm::Jump(e) => {
                match find_block_by_id(a.blocks.as_slice(), e.to) {
                    Option::Some(ti) => {
                        edge_target.push(u32::truncate(ti));
                        edge_arg_cnt.push(u32::truncate(e.args.len()));
                        if e.args.len() != (a.blocks[ti].num_params as usize) {
                            inst_struct_ok = false;
                        }
                    }
                    Option::None => {
                        edge_target.push(u32::truncate(n_blks));
                        edge_arg_cnt.push(u32::truncate(e.args.len()));
                        inst_struct_ok = false;
                    }
                }
                for ai in 0usize..e.args.len() {
                    if !opnd_valid_at(e.args[ai], blk.num_params, body_len) {
                        inst_struct_ok = false;
                    }
                }
                if blk_layout_valid {
                    let tid = e.to as usize;
                    if tid >= a.blk_offsets.len() || a.blk_offsets[tid] >= code_bytes {
                        layout_struct_ok = false;
                    } else {
                        let tgt_off = a.blk_offsets[tid];
                        if u32::truncate(rel_word) * 4u32 != tgt_off {
                            if rel_word >= code_words {
                                layout_struct_ok = false;
                            } else {
                                match a64_decode_word_native(a.raw_words[rel_word]) {
                                    Option::Some(A64DecKind::Branch(rel)) => {
                                        let computed = ((rel_word as u64).cast_signed() + rel) * 4i64;
                                        if computed == (tgt_off as i64) {
                                            expected_tags.update(rel_word, |t| *t = A64_TAG_BRANCH);
                                        } else {
                                            layout_struct_ok = false;
                                        }
                                    }
                                    _ => {
                                        layout_struct_ok = false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            PccTerm::Branch { cond, t_edge, f_edge } => {
                if !opnd_valid_at(*cond, blk.num_params, body_len) {
                    inst_struct_ok = false;
                }
                match find_block_by_id(a.blocks.as_slice(), t_edge.to) {
                    Option::Some(ti) => {
                        edge_target.push(u32::truncate(ti));
                        edge_arg_cnt.push(u32::truncate(t_edge.args.len()));
                        if t_edge.args.len() != (a.blocks[ti].num_params as usize) {
                            inst_struct_ok = false;
                        }
                    }
                    Option::None => {
                        edge_target.push(u32::truncate(n_blks));
                        edge_arg_cnt.push(u32::truncate(t_edge.args.len()));
                        inst_struct_ok = false;
                    }
                }
                match find_block_by_id(a.blocks.as_slice(), f_edge.to) {
                    Option::Some(fi) => {
                        edge_target.push(u32::truncate(fi));
                        edge_arg_cnt.push(u32::truncate(f_edge.args.len()));
                        if f_edge.args.len() != (a.blocks[fi].num_params as usize) {
                            inst_struct_ok = false;
                        }
                    }
                    Option::None => {
                        edge_target.push(u32::truncate(n_blks));
                        edge_arg_cnt.push(u32::truncate(f_edge.args.len()));
                        inst_struct_ok = false;
                    }
                }
                for ai in 0usize..t_edge.args.len() {
                    if !opnd_valid_at(t_edge.args[ai], blk.num_params, body_len) {
                        inst_struct_ok = false;
                    }
                }
                for ai in 0usize..f_edge.args.len() {
                    if !opnd_valid_at(f_edge.args[ai], blk.num_params, body_len) {
                        inst_struct_ok = false;
                    }
                }
                if blk_layout_valid {
                    let tid = t_edge.to as usize;
                    let fid = f_edge.to as usize;
                    if tid >= a.blk_offsets.len()
                        || fid >= a.blk_offsets.len()
                        || a.blk_offsets[tid] >= code_bytes
                        || a.blk_offsets[fid] >= code_bytes
                        || rel_word >= code_words
                    {
                        layout_struct_ok = false;
                    } else {
                        let t_off = a.blk_offsets[tid];
                        let f_off = a.blk_offsets[fid];
                        match a64_decode_word_native(a.raw_words[rel_word]) {
                            Option::Some(A64DecKind::BCond(_, rel))
                            | Option::Some(A64DecKind::Cbz(_, _, rel))
                            | Option::Some(A64DecKind::Cbnz(_, _, rel)) => {
                                let computed = ((rel_word as u64).cast_signed() + rel) * 4i64;
                                if computed == (t_off as i64) || computed == (f_off as i64) {
                                    let btag = a64_decode_tag_native(a.raw_words[rel_word]);
                                    expected_tags.update(rel_word, |t| *t = btag);
                                } else {
                                    layout_struct_ok = false;
                                }
                            }
                            _ => {
                                layout_struct_ok = false;
                            }
                        }
                        if rel_word + 1usize < code_words && word_is_blk_start[rel_word + 1usize] == 0u8 {
                            if let Option::Some(A64DecKind::Branch(rel2)) = a64_decode_word_native(a.raw_words[rel_word + 1usize]) {
                                let c2 = (((rel_word + 1usize) as u64).cast_signed() + rel2) * 4i64;
                                if c2 == (t_off as i64) || c2 == (f_off as i64) {
                                    expected_tags.update(rel_word + 1usize, |t| *t = A64_TAG_BRANCH);
                                }
                            }
                        }
                    }
                }
            }
            PccTerm::Switch { scrut, arms, default } => {
                if !opnd_valid_at(*scrut, blk.num_params, body_len) {
                    inst_struct_ok = false;
                }
                for ai in 0usize..arms.len() {
                    let ae = &arms[ai].1;
                    match find_block_by_id(a.blocks.as_slice(), ae.to) {
                        Option::Some(ti) => {
                            edge_target.push(u32::truncate(ti));
                            edge_arg_cnt.push(u32::truncate(ae.args.len()));
                            if ae.args.len() != (a.blocks[ti].num_params as usize) {
                                inst_struct_ok = false;
                            }
                        }
                        Option::None => {
                            edge_target.push(u32::truncate(n_blks));
                            edge_arg_cnt.push(u32::truncate(ae.args.len()));
                            inst_struct_ok = false;
                        }
                    }
                    for j in 0usize..ae.args.len() {
                        if !opnd_valid_at(ae.args[j], blk.num_params, body_len) {
                            inst_struct_ok = false;
                        }
                    }
                }
                match find_block_by_id(a.blocks.as_slice(), default.to) {
                    Option::Some(di) => {
                        edge_target.push(u32::truncate(di));
                        edge_arg_cnt.push(u32::truncate(default.args.len()));
                        if default.args.len() != (a.blocks[di].num_params as usize) {
                            inst_struct_ok = false;
                        }
                    }
                    Option::None => {
                        edge_target.push(u32::truncate(n_blks));
                        edge_arg_cnt.push(u32::truncate(default.args.len()));
                        inst_struct_ok = false;
                    }
                }
                for j in 0usize..default.args.len() {
                    if !opnd_valid_at(default.args[j], blk.num_params, body_len) {
                        inst_struct_ok = false;
                    }
                }
                if blk_layout_valid {
                    let did = default.to as usize;
                    let mut sw_ok = did < a.blk_offsets.len()
                        && a.blk_offsets[did] < code_bytes
                        && rel_word < code_words;
                    if sw_ok {
                        for ai in 0usize..arms.len() {
                            let aid = arms[ai].1.to as usize;
                            if aid >= a.blk_offsets.len() || a.blk_offsets[aid] >= code_bytes {
                                sw_ok = false;
                            }
                        }
                    }
                    if !sw_ok {
                        layout_struct_ok = false;
                    } else {
                        match a64_decode_word_native(a.raw_words[rel_word]) {
                            Option::Some(A64DecKind::Cbz(_, _, rel))
                            | Option::Some(A64DecKind::Cbnz(_, _, rel)) => {
                                let computed = ((rel_word as u64).cast_signed() + rel) * 4i64;
                                let mut matched = computed == (a.blk_offsets[did] as i64);
                                for ai in 0usize..arms.len() {
                                    if computed == (a.blk_offsets[arms[ai].1.to as usize] as i64) {
                                        matched = true;
                                    }
                                }
                                if matched {
                                    let stag = a64_decode_tag_native(a.raw_words[rel_word]);
                                    expected_tags.update(rel_word, |t| *t = stag);
                                } else {
                                    layout_struct_ok = false;
                                }
                            }
                            Option::Some(A64DecKind::Branch(_))
                            | Option::Some(A64DecKind::BCond(_, _))
                            | Option::Some(A64DecKind::AluAdd(_))
                            | Option::Some(A64DecKind::AluSub(_))
                            | Option::Some(A64DecKind::AluAnd(_))
                            | Option::Some(A64DecKind::AluOr(_))
                            | Option::Some(A64DecKind::AluXor(_))
                            | Option::Some(A64DecKind::AddImm(_, _, _, _, _)) => {
                                let stag = a64_decode_tag_native(a.raw_words[rel_word]);
                                expected_tags.update(rel_word, |t| *t = stag);
                            }
                            _ => {
                                layout_struct_ok = false;
                            }
                        }
                        if rel_word + 1usize < code_words && word_is_blk_start[rel_word + 1usize] == 0u8 {
                            if let Option::Some(A64DecKind::Branch(rel2)) = a64_decode_word_native(a.raw_words[rel_word + 1usize]) {
                                let c2 = (((rel_word + 1usize) as u64).cast_signed() + rel2) * 4i64;
                                let mut matched2 = c2 == (a.blk_offsets[did] as i64);
                                for ai in 0usize..arms.len() {
                                    if c2 == (a.blk_offsets[arms[ai].1.to as usize] as i64) {
                                        matched2 = true;
                                    }
                                }
                                if matched2 {
                                    expected_tags.update(rel_word + 1usize, |t| *t = A64_TAG_BRANCH);
                                }
                            }
                        }
                    }
                }
            }
            PccTerm::Return(vs) => {
                if vs.len() != (a.ret_arity as usize) {
                    inst_struct_ok = false;
                    let trunc_len = u32::truncate(vs.len());
                    inst_ret_arity = if trunc_len != a.ret_arity { trunc_len } else { a.ret_arity ^ 1u32 };
                }
                for ai in 0usize..vs.len() {
                    if !opnd_valid_at(vs[ai], blk.num_params, body_len) {
                        inst_struct_ok = false;
                    }
                }
                if blk_layout_valid {
                    if rel_word < code_words && a.raw_words[rel_word] == 0xd65f_03c0u32 {
                        expected_tags.update(rel_word, |t| *t = A64_TAG_RET);
                    } else {
                        layout_struct_ok = false;
                    }
                }
            }
        }
    }

    // Record any trailing out-of-line `brk #imm16` trap stub words for certified verification
    // inside `accel_layout_check_words` (unverified non-brk words remain `0` and fail closed).
    for wi in 0usize..code_words {
        if expected_tags[wi] == 0u32 && layout_struct_ok {
            let w = a.raw_words[wi];
            if a64_decode_tag_native(w) == A64_TAG_BRK {
                expected_tags.update(wi, |t| *t = A64_TAG_BRK);
                trap_widx.push(wi);
                trap_imms.push(a64_decode_brk_imm_native(w));
                require_no_brk = false;
            }
        }
    }

    Option::Some(PccPackedSoa {
        inst_struct_ok,
        layout_struct_ok,
        src_arity: a.arity,
        inst_arity,
        src_ret_arity: a.ret_arity,
        inst_ret_arity,
        src_ops,
        mir_ops,
        has_site,
        has_fact,
        max_num_params,
        walk_ops,
        use_arg0,
        use_arg1,
        edge_target,
        edge_arg_cnt,
        blk_param_cnt,
        dst_regs,
        has_frame,
        written_regs_mask,
        saved_regs_mask,
        frame_bytes: a.frame_bytes as u64,
        // On aarch64-macos (16 KB OS guard page), a verified `FrameAdj` prologue for
        // `frame_bytes <= 16384` cannot skip the guard page; frames > 16384 or lacking
        // a verified `FrameAdj` fail closed in `accel_sim_mir_a64_core`.
        has_probe_loop: has_frame_adj && a.frame_bytes <= 16_384u32,
        require_no_brk,
        raw_words,
        expected_tags,
        trap_widx,
        trap_imms,
    })
}

/// Stage 1 over pre-packed SoA: delegates directly to certified `accel_inst_check_core`.
pub fn accel_inst_check_with_soa(soa: &PccPackedSoa) -> bool {
    let core_ok = accel_inst_check_core(
        soa.src_arity,
        soa.inst_arity,
        soa.src_ret_arity,
        soa.inst_ret_arity,
        soa.src_ops.as_slice(),
        soa.mir_ops.as_slice(),
        soa.has_site.as_slice(),
        soa.has_fact.as_slice(),
    );
    soa.inst_struct_ok && core_ok
}

/// Stage 2 over pre-packed SoA: delegates directly to certified `accel_sim_core_mir_core`.
pub fn accel_sim_core_mir_with_soa(soa: &PccPackedSoa) -> bool {
    accel_sim_core_mir_core(
        soa.max_num_params,
        soa.src_ops.as_slice(),
        soa.mir_ops.as_slice(),
        soa.walk_ops.as_slice(),
        soa.has_fact.as_slice(),
        soa.use_arg0.as_slice(),
        soa.use_arg1.as_slice(),
        soa.edge_target.as_slice(),
        soa.edge_arg_cnt.as_slice(),
        soa.blk_param_cnt.as_slice(),
        0x1000u64,
        8u64,
        0x2000u64,
        8u64,
        0b01u64,
        0b10u64,
    )
}

/// Stage 3 over pre-packed SoA: delegates directly to certified `accel_sim_mir_a64_core`.
pub fn accel_sim_mir_a64_with_soa(soa: &PccPackedSoa) -> bool {
    accel_sim_mir_a64_core(
        soa.mir_ops.as_slice(),
        soa.dst_regs.as_slice(),
        soa.has_frame,
        soa.written_regs_mask,
        soa.saved_regs_mask,
        0x10000u64,
        soa.frame_bytes,
        4096u64,
        soa.has_probe_loop,
    )
}

/// Stage 4 over pre-packed SoA: delegates directly to certified `accel_layout_check_words`.
pub fn accel_layout_check_with_soa(soa: &PccPackedSoa) -> bool {
    let core_ok = accel_layout_check_words(
        true,
        soa.require_no_brk,
        soa.raw_words.as_slice(),
        soa.expected_tags.as_slice(),
        soa.trap_widx.as_slice(),
        soa.trap_imms.as_slice(),
    );
    soa.layout_struct_ok && core_ok
}

/// Runs all 4 native Binary PCC stages on `a`, packing once into `PccPackedSoa` and delegating
/// every stage directly to `accel_core`, returning exact per-stage nanosecond timings.
pub fn check_pcc_artifact_fast(a: &PccFunArtifact) -> FastCertResult with Alloc + World {
    let t0 = accel_now_ns();
    let soa = match pack_pcc_soa(a) {
        Option::Some(s) => s,
        Option::None => {
            let tf = accel_now_ns();
            return FastCertResult {
                ok: false,
                inst_ok: false,
                sim_cm_ok: false,
                sim_ma_ok: false,
                layout_ok: false,
                insns: a.raw_words.len(),
                inst_ns: tf.saturating_sub(t0),
                sim_cm_ns: 0u64,
                sim_ma_ns: 0u64,
                layout_ns: 0u64,
                total_ns: tf.saturating_sub(t0),
            };
        }
    };
    let t_s1 = accel_now_ns();
    let inst_ok = accel_inst_check_with_soa(&soa);
    let t1 = accel_now_ns();
    let sim_cm_ok = accel_sim_core_mir_with_soa(&soa);
    let t2 = accel_now_ns();
    let sim_ma_ok = accel_sim_mir_a64_with_soa(&soa);
    let t3 = accel_now_ns();
    let layout_ok = accel_layout_check_with_soa(&soa);
    let t4 = accel_now_ns();
    FastCertResult {
        ok: inst_ok && sim_cm_ok && sim_ma_ok && layout_ok,
        inst_ok,
        sim_cm_ok,
        sim_ma_ok,
        layout_ok,
        insns: a.raw_words.len(),
        inst_ns: t1.saturating_sub(t_s1),
        sim_cm_ns: t2.saturating_sub(t1),
        sim_ma_ns: t3.saturating_sub(t2),
        layout_ns: t4.saturating_sub(t3),
        total_ns: t4.saturating_sub(t0),
    }
}

// ---- Compiled Reflective Verifiers (`lia_check`, `bv_check`, `ring_check`, `cc_check`) ------

/// Native compiled mirror of `tactics::reflect::cc_check::Cc::check`:
/// flattens `CcProblem` + `CcCert` into SoA slices and delegates step-by-step DAG verification
/// directly to certified `cc_verify_steps_native` (failing closed on any missing or mismatched entry).
pub fn cc_check_native(d: &CcProblem, c: &CcCert) -> bool with Alloc {
    let node_n = d.nodes.len();
    let hyp_n = d.hyp_count as usize;
    if hyp_n > d.hyps.len() {
        return false;
    }
    let root_idx = c.root as usize;
    if root_idx >= c.steps.len() {
        return false;
    }
    let n = root_idx + 1usize;

    let mut node_fn: Vec<u32> = Vec::with_capacity(node_n);
    let mut node_arg1: Vec<u32> = Vec::with_capacity(node_n);
    let mut node_arg2: Vec<u32> = Vec::with_capacity(node_n);
    let mut node_arg3: Vec<u32> = Vec::with_capacity(node_n);
    let mut node_arity: Vec<u8> = Vec::with_capacity(node_n);
    for i in 0usize..node_n {
        let node = match d.nodes.get(i) {
            Option::Some(nd) => *nd,
            Option::None => return false,
        };
        match node {
            CcNode::Atom(_) => {
                node_fn.push(0u32);
                node_arg1.push(0u32);
                node_arg2.push(0u32);
                node_arg3.push(0u32);
                node_arity.push(0u8);
            }
            CcNode::App1(f, x) => {
                node_fn.push(f);
                node_arg1.push(x);
                node_arg2.push(0u32);
                node_arg3.push(0u32);
                node_arity.push(1u8);
            }
            CcNode::App2(f, x, y) => {
                node_fn.push(f);
                node_arg1.push(x);
                node_arg2.push(y);
                node_arg3.push(0u32);
                node_arity.push(2u8);
            }
            CcNode::App3(f, x, y, z) => {
                node_fn.push(f);
                node_arg1.push(x);
                node_arg2.push(y);
                node_arg3.push(z);
                node_arity.push(3u8);
            }
        }
    }

    let mut hyp_lhs: Vec<u32> = Vec::with_capacity(hyp_n);
    let mut hyp_rhs: Vec<u32> = Vec::with_capacity(hyp_n);
    for h in 0usize..hyp_n {
        let eq = match d.hyps.get(h) {
            Option::Some(e) => *e,
            Option::None => return false,
        };
        hyp_lhs.push(eq.lhs);
        hyp_rhs.push(eq.rhs);
    }

    let mut step_tag: Vec<u32> = Vec::with_capacity(n);
    let mut step_lhs: Vec<u32> = Vec::with_capacity(n);
    let mut step_rhs: Vec<u32> = Vec::with_capacity(n);
    let mut step_p1: Vec<u32> = Vec::with_capacity(n);
    let mut step_p2: Vec<u32> = Vec::with_capacity(n);
    let mut step_p3: Vec<u32> = Vec::with_capacity(n);

    for k in 0usize..n {
        let step = match c.steps.get(k) {
            Option::Some(s) => *s,
            Option::None => return false,
        };
        match step {
            CcStep::Refl(x) => {
                step_tag.push(CC_REFL);
                step_lhs.push(x);
                step_rhs.push(x);
                step_p1.push(0u32);
                step_p2.push(0u32);
                step_p3.push(0u32);
            }
            CcStep::Hyp(h) => {
                if (h as usize) >= hyp_n {
                    return false;
                }
                step_tag.push(CC_HYP);
                step_lhs.push(hyp_lhs[h as usize]);
                step_rhs.push(hyp_rhs[h as usize]);
                step_p1.push(h);
                step_p2.push(0u32);
                step_p3.push(0u32);
            }
            CcStep::Sym(s) => {
                if (s as usize) >= k {
                    return false;
                }
                step_tag.push(CC_SYM);
                step_lhs.push(step_rhs[s as usize]);
                step_rhs.push(step_lhs[s as usize]);
                step_p1.push(s);
                step_p2.push(0u32);
                step_p3.push(0u32);
            }
            CcStep::Trans(s1, s2) => {
                if (s1 as usize) >= k || (s2 as usize) >= k {
                    return false;
                }
                step_tag.push(CC_TRANS);
                step_lhs.push(step_lhs[s1 as usize]);
                step_rhs.push(step_rhs[s2 as usize]);
                step_p1.push(s1);
                step_p2.push(s2);
                step_p3.push(0u32);
            }
            CcStep::Cong1(n1, n2, sx) => {
                if (n1 as usize) >= node_n || (n2 as usize) >= node_n
                    || node_arity[n1 as usize] != 1u8 || node_arity[n2 as usize] != 1u8
                {
                    return false;
                }
                step_tag.push(CC_CONG1);
                step_lhs.push(n1);
                step_rhs.push(n2);
                step_p1.push(sx);
                step_p2.push(0u32);
                step_p3.push(0u32);
            }
            CcStep::Cong2(n1, n2, sx, sy) => {
                if (n1 as usize) >= node_n || (n2 as usize) >= node_n
                    || node_arity[n1 as usize] != 2u8 || node_arity[n2 as usize] != 2u8
                {
                    return false;
                }
                step_tag.push(CC_CONG2);
                step_lhs.push(n1);
                step_rhs.push(n2);
                step_p1.push(sx);
                step_p2.push(sy);
                step_p3.push(0u32);
            }
            CcStep::Cong3(n1, n2, sx, sy, sz) => {
                if (n1 as usize) >= node_n || (n2 as usize) >= node_n
                    || node_arity[n1 as usize] != 3u8 || node_arity[n2 as usize] != 3u8
                {
                    return false;
                }
                step_tag.push(CC_CONG3);
                step_lhs.push(n1);
                step_rhs.push(n2);
                step_p1.push(sx);
                step_p2.push(sy);
                step_p3.push(sz);
            }
        }
    }

    cc_verify_steps_native(
        node_fn.as_slice(),
        node_arg1.as_slice(),
        node_arg2.as_slice(),
        node_arg3.as_slice(),
        hyp_lhs.as_slice(),
        hyp_rhs.as_slice(),
        step_tag.as_slice(),
        step_lhs.as_slice(),
        step_rhs.as_slice(),
        step_p1.as_slice(),
        step_p2.as_slice(),
        step_p3.as_slice(),
        root_idx,
        d.goal_lhs,
        d.goal_rhs,
    )
}

const LIA_ACCUM_SAFE_BOUND: i64 = 1_073_741_824i64; // 2^30 (product <= 2^60, zero i64 overflow)

fn split_signed_bound(v: i64, max_v: u64) -> Option<(u64, u64)> {
    let max_i = max_v.cast_signed();
    if v >= 0i64 {
        if v > max_i {
            Option::None
        } else {
            Option::Some((v.cast_unsigned(), 0u64))
        }
    } else if v < -max_i {
        Option::None
    } else {
        Option::Some((0u64, (-v).cast_unsigned()))
    }
}

fn lia_accum_term(
    d: &LiaProblem,
    idx: u32,
    scale: i64,
    coeffs: &mut Vec<i64>,
    konst: &mut i64,
    fuel: u32,
) -> bool
    decreases fuel
{
    if fuel == 0u32 || scale < -LIA_ACCUM_SAFE_BOUND || scale > LIA_ACCUM_SAFE_BOUND {
        return false;
    }
    let next = fuel - 1u32;
    let node = match d.nodes.get(idx as usize) {
        Option::Some(n) => *n,
        Option::None => return false,
    };
    match node {
        LiaNode::Atom(a) => {
            if a >= d.atoms || (a as usize) >= coeffs.len() {
                return false;
            }
            let cur = coeffs[a as usize];
            if cur < -LIA_ACCUM_SAFE_BOUND || cur > LIA_ACCUM_SAFE_BOUND {
                return false;
            }
            coeffs.update(a as usize, |c| *c = *c + scale);
            true
        }
        LiaNode::Lit(v) => {
            if v < -LIA_ACCUM_SAFE_BOUND || v > LIA_ACCUM_SAFE_BOUND {
                return false;
            }
            if *konst < -LIA_ACCUM_SAFE_BOUND || *konst > LIA_ACCUM_SAFE_BOUND {
                return false;
            }
            *konst = *konst + scale * v;
            true
        }
        LiaNode::Neg(x) => x < idx && lia_accum_term(d, x, -scale, coeffs, konst, next),
        LiaNode::Add(x, y) => {
            x < idx && y < idx
                && lia_accum_term(d, x, scale, coeffs, konst, next)
                && lia_accum_term(d, y, scale, coeffs, konst, next)
        }
        LiaNode::Sub(x, y) => {
            x < idx && y < idx
                && lia_accum_term(d, x, scale, coeffs, konst, next)
                && lia_accum_term(d, y, -scale, coeffs, konst, next)
        }
        LiaNode::Scale(k, x) => {
            if k < -LIA_ACCUM_SAFE_BOUND || k > LIA_ACCUM_SAFE_BOUND {
                return false;
            }
            x < idx && lia_accum_term(d, x, scale * k, coeffs, konst, next)
        }
        _ => false,
    }
}

fn lia_collect_ineqs(
    d: &LiaProblem,
    idx: u32,
    negated: bool,
    out: &mut Vec<(u32, u32, i64)>,
    fuel: u32,
) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return false;
    }
    let next = fuel - 1u32;
    let node = match d.nodes.get(idx as usize) {
        Option::Some(n) => *n,
        Option::None => return false,
    };
    match node {
        LiaNode::Tt => true,
        LiaNode::And(x, y) => {
            if negated {
                return false;
            }
            x < idx && y < idx
                && lia_collect_ineqs(d, x, false, out, next)
                && lia_collect_ineqs(d, y, false, out, next)
        }
        LiaNode::Not(x) => x < idx && lia_collect_ineqs(d, x, !negated, out, next),
        LiaNode::Le(x, y) => {
            if negated {
                // !(x <= y)  <=>  y + 1 <= x  <=>  y - x + 1 <= 0
                out.push((y, x, 1i64));
            } else {
                // x <= y  <=>  x - y + 0 <= 0
                out.push((x, y, 0i64));
            }
            true
        }
        LiaNode::Lt(x, y) => {
            if negated {
                // !(x < y)  <=>  y <= x  <=>  y - x + 0 <= 0
                out.push((y, x, 0i64));
            } else {
                // x < y  <=>  x - y + 1 <= 0
                out.push((x, y, 1i64));
            }
            true
        }
        LiaNode::Eq(x, y) => {
            if negated {
                return false;
            }
            out.push((x, y, 0i64));
            out.push((y, x, 0i64));
            true
        }
        _ => false,
    }
}

fn lia_check_farkas_rows(d: &LiaProblem, mults: &Radix<u64>, rows: &[(u32, u32, i64)]) -> bool with Alloc {
    let num_rows = rows.len();
    let num_vars = d.atoms as usize;
    if num_rows > LIA_MAX_ROWS || num_vars > LIA_MAX_VARS {
        return false;
    }
    let mut m_vec: Vec<u64> = Vec::with_capacity(num_rows);
    let mut m_neg: Vec<u64> = Vec::with_capacity(num_rows);
    let mut pos_coeffs: Vec<u64> = Vec::with_capacity(num_rows * num_vars);
    let mut neg_coeffs: Vec<u64> = Vec::with_capacity(num_rows * num_vars);
    let mut pos_bias: Vec<u64> = Vec::with_capacity(num_rows);
    let mut neg_bias: Vec<u64> = Vec::with_capacity(num_rows);
    let mut row_coeffs: Vec<i64> = Vec::with_capacity(num_vars);
    for _ in 0usize..num_vars {
        row_coeffs.push(0i64);
    }

    for r in 0usize..num_rows {
        let m = match mults.get(r) {
            Option::Some(v) => *v,
            Option::None => 0u64,
        };
        if m.cast_signed() < 0i64 || m > LIA_MAX_VAL {
            return false;
        }
        m_vec.push(m);
        m_neg.push(0u64);
        if m == 0u64 {
            for _ in 0usize..num_vars {
                pos_coeffs.push(0u64);
                neg_coeffs.push(0u64);
            }
            pos_bias.push(0u64);
            neg_bias.push(0u64);
            continue;
        }
        for v in 0usize..num_vars {
            row_coeffs.update(v, |c| *c = 0i64);
        }
        let (x, y, bias) = rows[r];
        let mut row_konst: i64 = bias;
        if !lia_accum_term(d, x, 1i64, &mut row_coeffs, &mut row_konst, 64u32) {
            return false;
        }
        if !lia_accum_term(d, y, -1i64, &mut row_coeffs, &mut row_konst, 64u32) {
            return false;
        }
        for v in 0usize..num_vars {
            match split_signed_bound(row_coeffs[v], LIA_MAX_VAL) {
                Option::Some((pc, nc)) => {
                    pos_coeffs.push(pc);
                    neg_coeffs.push(nc);
                }
                Option::None => return false,
            }
        }
        match split_signed_bound(row_konst, LIA_MAX_VAL) {
            Option::Some((pb, nb)) => {
                pos_bias.push(pb);
                neg_bias.push(nb);
            }
            Option::None => return false,
        }
    }

    lia_farkas_check_native(
        num_rows,
        num_vars,
        m_vec.as_slice(),
        m_neg.as_slice(),
        pos_coeffs.as_slice(),
        neg_coeffs.as_slice(),
        pos_bias.as_slice(),
        neg_bias.as_slice(),
    )
}

/// Native compiled mirror of `tactics::reflect::lia_check::Lia::check`:
/// verifies a non-negative Farkas multiplier certificate `hyps && !goal |- 1 <= 0`
/// directly through certified `lia_farkas_check_native`.
pub fn lia_check_native(d: &LiaProblem, c: &FarkasCert) -> bool with Alloc {
    match d.nodes.get(d.goal as usize) {
        Option::Some(LiaNode::Eq(x, y)) => {
            let mut r1: Vec<(u32, u32, i64)> = Vec::new();
            if !lia_collect_ineqs(d, d.hyps, false, &mut r1, 64u32) {
                return false;
            }
            r1.push((*y, *x, 1i64)); // !(x <= y)
            let mut r2: Vec<(u32, u32, i64)> = Vec::new();
            if !lia_collect_ineqs(d, d.hyps, false, &mut r2, 64u32) {
                return false;
            }
            r2.push((*x, *y, 1i64)); // !(y <= x)
            lia_check_farkas_rows(d, &c.mults, r1.as_slice())
                && lia_check_farkas_rows(d, &c.eq_rev_mults, r2.as_slice())
        }
        _ => {
            let mut rows: Vec<(u32, u32, i64)> = Vec::new();
            if !lia_collect_ineqs(d, d.hyps, false, &mut rows, 64u32) {
                return false;
            }
            if !lia_collect_ineqs(d, d.goal, true, &mut rows, 64u32) {
                return false;
            }
            lia_check_farkas_rows(d, &c.mults, rows.as_slice())
        }
    }
}

fn bv_width_bits(w: W) -> u32 {
    match w {
        W::W8 => 8u32,
        W::W16 => 16u32,
        W::W32 => 32u32,
        W::W64 => 64u32,
    }
}

fn bv_eval_node(d: &BvProblem, idx: u32, env: &[u64], fuel: u32) -> Option<u64>
    decreases fuel
{
    if fuel == 0u32 {
        return Option::None;
    }
    let next = fuel - 1u32;
    let node = match d.nodes.get(idx as usize) {
        Option::Some(n) => *n,
        Option::None => return Option::None,
    };
    match node {
        BvNode::Atom(a, w) => {
            let v = if (a as usize) < env.len() { env[a as usize] } else { 0u64 };
            Option::Some(bv_trunc_native(v, bv_width_bits(w)))
        }
        BvNode::Const(v, w) => Option::Some(bv_trunc_native(v, bv_width_bits(w))),
        BvNode::Not(w, x) => match bv_eval_node(d, x, env, next) {
            Option::Some(vx) => Option::Some(bv_eval_op_native(BV_OP_NOT, bv_width_bits(w), vx, 0u64)),
            Option::None => Option::None,
        },
        BvNode::Neg(w, x) => match bv_eval_node(d, x, env, next) {
            Option::Some(vx) => Option::Some(bv_eval_op_native(BV_OP_NEG, bv_width_bits(w), vx, 0u64)),
            Option::None => Option::None,
        },
        BvNode::Add(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_ADD, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Sub(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_SUB, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Mul(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_MUL, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::And(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_AND, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Or(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_OR, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Xor(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_XOR, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Shl(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_SHL, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Lshr(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_LSHR, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Zext(w, x) | BvNode::Trunc(w, x) => match bv_eval_node(d, x, env, next) {
            Option::Some(vx) => Option::Some(bv_trunc_native(vx, bv_width_bits(w))),
            Option::None => Option::None,
        },
        BvNode::Eq(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_EQ, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Ule(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_ULE, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Ult(w, x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => {
                Option::Some(bv_eval_op_native(BV_OP_ULT, bv_width_bits(w), vx, vy))
            }
            _ => Option::None,
        },
        BvNode::Tt => Option::Some(1u64),
        BvNode::BoolNot(x) => match bv_eval_node(d, x, env, next) {
            Option::Some(vx) => Option::Some(if vx == 0u64 { 1u64 } else { 0u64 }),
            Option::None => Option::None,
        },
        BvNode::BoolAnd(x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => Option::Some(if vx != 0u64 && vy != 0u64 { 1u64 } else { 0u64 }),
            _ => Option::None,
        },
        BvNode::BoolOr(x, y) => match (bv_eval_node(d, x, env, next), bv_eval_node(d, y, env, next)) {
            (Option::Some(vx), Option::Some(vy)) => Option::Some(if vx != 0u64 || vy != 0u64 { 1u64 } else { 0u64 }),
            _ => Option::None,
        },
        _ => Option::None,
    }
}

/// Native compiled mirror of `tactics::reflect::bv_check::Bv::check` (exhaustive & bitwise modes),
/// delegating every BV operation to certified `bv_eval_op_native` / `bv_trunc_native` and row
/// implication verification directly to certified `bv_check_implication_rows_native`.
pub fn bv_check_native(d: &BvProblem, c: &BvCert) -> bool with Alloc {
    let (num_atoms, atom_bits) = match c {
        BvCert::Exhaustive { num_atoms, atom_bits } => (*num_atoms as u32, *atom_bits as u32),
        BvCert::Bitwise { num_atoms } => (*num_atoms as u32, 1u32),
        BvCert::Proof(_) => return false,
    };
    let total_bits = num_atoms * atom_bits;
    if total_bits > 16u32 || atom_bits == 0u32 {
        return false;
    }
    let total_rows: u64 = 1u64 << total_bits;
    let atom_mask: u64 = (1u64 << atom_bits) - 1u64;
    let mut env: Vec<u64> = Vec::with_capacity(num_atoms as usize);
    for _ in 0u32..num_atoms {
        env.push(0u64);
    }
    let mut hyp_ok_rows: Vec<u64> = Vec::with_capacity(total_rows as usize);
    let mut goal_val_rows: Vec<u64> = Vec::with_capacity(total_rows as usize);
    for row in 0u64..total_rows {
        for a in 0u32..num_atoms {
            let v = (row >> (a * atom_bits)) & atom_mask;
            env.update(a as usize, |slot| *slot = v);
        }
        let mut hyps_ok: u64 = 1u64;
        for hi in 0u32..d.hyp_count {
            let hnode = match d.hyps.get(hi as usize) {
                Option::Some(hn) => *hn,
                Option::None => return false,
            };
            match bv_eval_node(d, hnode, env.as_slice(), 64u32) {
                Option::Some(v) => if v == 0u64 { hyps_ok = 0u64; break; },
                Option::None => return false,
            }
        }
        let gval = if hyps_ok != 0u64 {
            match bv_eval_node(d, d.goal, env.as_slice(), 64u32) {
                Option::Some(v) => v,
                Option::None => return false,
            }
        } else {
            0u64
        };
        hyp_ok_rows.push(hyps_ok);
        goal_val_rows.push(gval);
    }
    bv_check_implication_rows_native(hyp_ok_rows.as_slice(), goal_val_rows.as_slice())
}

// Sparse multivariate polynomial for `ring_check_native`: sorted `(monomial_key, coeff)` list.
// Monomial encodes exponents for up to 4 variables packed as 16-bit counts (`e0 | e1<<16 | e2<<32 | e3<<48`).
struct Poly {
    terms: Vec<(u64, i64)>,
}

impl Drop for Poly {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Poly { terms } = self;
        let _ = terms;
    }
}

fn poly_zero() -> Poly with Alloc {
    Poly { terms: Vec::new() }
}

fn ring_coeff_in_bounds(c: i64) -> bool {
    let max_i = RING_MAX_COEFF.cast_signed();
    c >= -max_i && c <= max_i
}

fn ring_mul_checked(a: i64, b: i64) -> Option<i64> {
    if a == 0i64 || b == 0i64 {
        return Option::Some(0i64);
    }
    if !ring_coeff_in_bounds(a) || !ring_coeff_in_bounds(b) {
        return Option::None;
    }
    let abs_a: u64 = if a >= 0i64 { a.cast_unsigned() } else { (-a).cast_unsigned() };
    let abs_b: u64 = if b >= 0i64 { b.cast_unsigned() } else { (-b).cast_unsigned() };
    if abs_a > RING_MAX_COEFF / abs_b {
        return Option::None;
    }
    let prod = a * b;
    if !ring_coeff_in_bounds(prod) {
        return Option::None;
    }
    Option::Some(prod)
}

fn ring_add_checked(a: i64, b: i64) -> Option<i64> {
    if !ring_coeff_in_bounds(a) || !ring_coeff_in_bounds(b) {
        return Option::None;
    }
    // Since |a|, |b| <= 2^62 - 1, `a + b` cannot overflow i64 (<= 2^63 - 2).
    let s = a + b;
    if !ring_coeff_in_bounds(s) {
        return Option::None;
    }
    Option::Some(s)
}

fn ring_monomial_mul_checked(ka: u64, kb: u64) -> Option<u64> {
    let e0 = (ka & 0xffffu64) + (kb & 0xffffu64);
    let e1 = ((ka >> 16u32) & 0xffffu64) + ((kb >> 16u32) & 0xffffu64);
    let e2 = ((ka >> 32u32) & 0xffffu64) + ((kb >> 32u32) & 0xffffu64);
    let e3 = ((ka >> 48u32) & 0xffffu64) + ((kb >> 48u32) & 0xffffu64);
    if e0 > 0xffffu64 || e1 > 0xffffu64 || e2 > 0xffffu64 || e3 > 0xffffu64 {
        return Option::None;
    }
    Option::Some(e0 | (e1 << 16u32) | (e2 << 32u32) | (e3 << 48u32))
}

fn poly_const(c: i64) -> Option<Poly> with Alloc {
    if !ring_coeff_in_bounds(c) {
        return Option::None;
    }
    let mut terms: Vec<(u64, i64)> = Vec::new();
    if c != 0i64 {
        terms.push((0u64, c));
    }
    Option::Some(Poly { terms })
}

fn poly_var(v: u32) -> Poly with Alloc {
    let mut terms: Vec<(u64, i64)> = Vec::with_capacity(1usize);
    let key: u64 = 1u64 << ((v & 3u32) * 16u32);
    terms.push((key, 1i64));
    Poly { terms }
}

fn poly_add_scaled(a: &Poly, b: &Poly, scale_b: i64) -> Option<Poly> with Alloc {
    let mut out: Vec<(u64, i64)> = Vec::with_capacity(a.terms.len() + b.terms.len());
    let mut i: usize = 0usize;
    let mut j: usize = 0usize;
    while i < a.terms.len() && j < b.terms.len()
        decreases (a.terms.len() - i) + (b.terms.len() - j)
    {
        let (ka, ca) = a.terms[i];
        let (kb, cb) = b.terms[j];
        if ka < kb {
            if !ring_coeff_in_bounds(ca) { return Option::None; }
            out.push((ka, ca));
            i += 1usize;
        } else if kb < ka {
            let c = match ring_mul_checked(cb, scale_b) {
                Option::Some(v) => v,
                Option::None => return Option::None,
            };
            if c != 0i64 { out.push((kb, c)); }
            j += 1usize;
        } else {
            let sb = match ring_mul_checked(cb, scale_b) {
                Option::Some(v) => v,
                Option::None => return Option::None,
            };
            let c = match ring_add_checked(ca, sb) {
                Option::Some(v) => v,
                Option::None => return Option::None,
            };
            if c != 0i64 { out.push((ka, c)); }
            i += 1usize;
            j += 1usize;
        }
    }
    while i < a.terms.len()
        decreases a.terms.len() - i
    {
        let (ka, ca) = a.terms[i];
        if !ring_coeff_in_bounds(ca) { return Option::None; }
        out.push((ka, ca));
        i += 1usize;
    }
    while j < b.terms.len()
        decreases b.terms.len() - j
    {
        let (kb, cb) = b.terms[j];
        let c = match ring_mul_checked(cb, scale_b) {
            Option::Some(v) => v,
            Option::None => return Option::None,
        };
        if c != 0i64 { out.push((kb, c)); }
        j += 1usize;
    }
    Option::Some(Poly { terms: out })
}

fn poly_mul(a: &Poly, b: &Poly) -> Option<Poly> with Alloc {
    let mut acc = poly_zero();
    for i in 0usize..a.terms.len() {
        let (ka, ca) = a.terms[i];
        let mut row: Vec<(u64, i64)> = Vec::with_capacity(b.terms.len());
        for j in 0usize..b.terms.len() {
            let (kb, cb) = b.terms[j];
            let c = match ring_mul_checked(ca, cb) {
                Option::Some(v) => v,
                Option::None => return Option::None,
            };
            if c != 0i64 {
                let km = match ring_monomial_mul_checked(ka, kb) {
                    Option::Some(k) => k,
                    Option::None => return Option::None,
                };
                row.push((km, c));
            }
        }
        let row_p = Poly { terms: row };
        acc = match poly_add_scaled(&acc, &row_p, 1i64) {
            Option::Some(p) => p,
            Option::None => return Option::None,
        };
    }
    Option::Some(acc)
}

fn ring_norm_node(d: &RingProblem, idx: u32, fuel: u32) -> Option<Poly> with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return Option::None;
    }
    let next = fuel - 1u32;
    let node = match d.nodes.get(idx as usize) {
        Option::Some(n) => *n,
        Option::None => return Option::None,
    };
    match node {
        RingNode::Atom(a) => if a < 4u32 { Option::Some(poly_var(a)) } else { Option::None },
        RingNode::NatLit(v) => {
            if v > RING_MAX_COEFF {
                Option::None
            } else {
                poly_const(v.cast_signed())
            }
        }
        RingNode::IntLit(v) => poly_const(v),
        RingNode::Neg(x) => match ring_norm_node(d, x, next) {
            Option::Some(px) => poly_add_scaled(&poly_zero(), &px, -1i64),
            Option::None => Option::None,
        },
        RingNode::Add(x, y) => match (ring_norm_node(d, x, next), ring_norm_node(d, y, next)) {
            (Option::Some(px), Option::Some(py)) => poly_add_scaled(&px, &py, 1i64),
            _ => Option::None,
        },
        RingNode::Sub(x, y) => match (ring_norm_node(d, x, next), ring_norm_node(d, y, next)) {
            (Option::Some(px), Option::Some(py)) => poly_add_scaled(&px, &py, -1i64),
            _ => Option::None,
        },
        RingNode::Mul(x, y) => match (ring_norm_node(d, x, next), ring_norm_node(d, y, next)) {
            (Option::Some(px), Option::Some(py)) => poly_mul(&px, &py),
            _ => Option::None,
        },
        RingNode::Pow(base, exp_idx) => {
            let exp_val = match d.exps.get(exp_idx as usize) {
                Option::Some(ExpNode::Const(k)) => *k,
                _ => return Option::None,
            };
            let pb = match ring_norm_node(d, base, next) {
                Option::Some(p) => p,
                Option::None => return Option::None,
            };
            let mut acc = match poly_const(1i64) {
                Option::Some(p) => p,
                Option::None => return Option::None,
            };
            for _ in 0u32..exp_val {
                acc = match poly_mul(&acc, &pb) {
                    Option::Some(p) => p,
                    Option::None => return Option::None,
                };
            }
            Option::Some(acc)
        }
    }
}

fn split_poly_checked(p: &Poly) -> Option<(Vec<u64>, Vec<u64>, Vec<u64>)> with Alloc {
    let n = p.terms.len();
    let mut keys: Vec<u64> = Vec::with_capacity(n);
    let mut pos_c: Vec<u64> = Vec::with_capacity(n);
    let mut neg_c: Vec<u64> = Vec::with_capacity(n);
    for i in 0usize..n {
        let (k, c) = p.terms[i];
        match split_signed_bound(c, RING_MAX_COEFF) {
            Option::Some((pc, nc)) => {
                keys.push(k);
                pos_c.push(pc);
                neg_c.push(nc);
            }
            Option::None => return Option::None,
        }
    }
    Option::Some((keys, pos_c, neg_c))
}

/// Native compiled mirror of `tactics::reflect::ring_check::Ring::check`:
/// normalizes `lhs`, `rhs`, and cofactor sum `sum_k c_k*(p_k - q_k)`, enforces `RING_MAX_COEFF`
/// bounds, and delegates polynomial equality & zero verification directly to certified
/// `ring_poly_eq_native` and `ring_poly_is_zero_native`.
pub fn ring_check_native(d: &RingProblem, c: &RingCert) -> bool with Alloc {
    let pl = match ring_norm_node(d, d.lhs, 64u32) {
        Option::Some(p) => p,
        Option::None => return false,
    };
    let pr = match ring_norm_node(d, d.rhs, 64u32) {
        Option::Some(p) => p,
        Option::None => return false,
    };
    let mut cf_sum = poly_zero();
    for ci in 0u32..c.cofactor_count {
        let cf = match c.cofactors.get(ci as usize) {
            Option::Some(x) => *x,
            Option::None => return false,
        };
        if cf.hyp >= d.hyp_count {
            return false;
        }
        let eq = match d.hyps.get(cf.hyp as usize) {
            Option::Some(e) => *e,
            Option::None => return false,
        };
        let pf = match ring_norm_node(d, cf.factor, 64u32) {
            Option::Some(p) => p,
            Option::None => return false,
        };
        let hp = match ring_norm_node(d, eq.lhs, 64u32) {
            Option::Some(p) => p,
            Option::None => return false,
        };
        let hq = match ring_norm_node(d, eq.rhs, 64u32) {
            Option::Some(p) => p,
            Option::None => return false,
        };
        let hdiff = match poly_add_scaled(&hp, &hq, -1i64) {
            Option::Some(p) => p,
            Option::None => return false,
        };
        let prod = match poly_mul(&pf, &hdiff) {
            Option::Some(p) => p,
            Option::None => return false,
        };
        cf_sum = match poly_add_scaled(&cf_sum, &prod, 1i64) {
            Option::Some(p) => p,
            Option::None => return false,
        };
    }
    let rhs_total = match poly_add_scaled(&pr, &cf_sum, 1i64) {
        Option::Some(p) => p,
        Option::None => return false,
    };
    let (ak, ap, an) = match split_poly_checked(&pl) {
        Option::Some(t) => t,
        Option::None => return false,
    };
    let (bk, bp, bn) = match split_poly_checked(&rhs_total) {
        Option::Some(t) => t,
        Option::None => return false,
    };
    if !ring_poly_eq_native(
        ak.as_slice(),
        ap.as_slice(),
        an.as_slice(),
        bk.as_slice(),
        bp.as_slice(),
        bn.as_slice(),
    ) {
        return false;
    }
    // Cross-check uncancelled `(lhs - rhs_total)` directly via certified `ring_poly_is_zero_native`
    let mut dk: Vec<u64> = Vec::with_capacity(ak.len());
    let mut dp: Vec<u64> = Vec::with_capacity(ak.len());
    let mut dn: Vec<u64> = Vec::with_capacity(ak.len());
    for i in 0usize..ak.len() {
        dk.push(ak[i]);
        dp.push(ap[i] + bn[i]);
        dn.push(an[i] + bp[i]);
    }
    ring_poly_is_zero_native(dk.as_slice(), dp.as_slice(), dn.as_slice())
}

// ---- Synthetic `N = 1,000`-Insn 4-Stage Accelerator & Reflective Checker Benchmark ------------------

fn build_synthetic_pcc_1000() -> PccFunArtifact with Alloc {
    let n_insns: usize = 1000usize;
    let mut body: Vec<PccInst> = Vec::with_capacity(n_insns);
    let mut walk: Vec<PccWalkEntry> = Vec::with_capacity(n_insns);
    let mut raw_words: Vec<u32> = Vec::with_capacity(n_insns + 1usize);
    let mut sites: Vec<(u32, u32, u32)> = Vec::new();
    let mut facts: Vec<(u32, u32, u32)> = Vec::new();

    for i in 0usize..n_insns {
        let kind = i % 3usize;
        let (src_op, mir_op, word) = if kind == 0usize {
            // ChkAdd lowered to WrapAdd (`add x0, x0, x1`) backed by a NoTrap fact!
            let site_id = u32::truncate(sites.len());
            sites.push((site_id, 0u32, u32::truncate(i)));
            facts.push((0u32, u32::truncate(i), site_id));
            (PccOp::ChkAdd, PccOp::WrapAdd, 0x8b01_0000u32)
        } else if kind == 1usize {
            // WrapSub (`sub x0, x0, x1`)
            (PccOp::WrapSub, PccOp::WrapSub, 0xcb01_0000u32)
        } else {
            // WrapXor (`eor x0, x0, x1`)
            (PccOp::WrapXor, PccOp::WrapXor, 0xca01_0000u32)
        };
        let a0 = if i == 0usize { PccOpnd::Param(0u32) } else { PccOpnd::Res(u32::truncate(i - 1usize)) };
        let a1 = PccOpnd::Param(1u32);
        let mut args: Vec<PccOpnd> = Vec::with_capacity(2usize);
        args.push(a0);
        args.push(a1);
        body.push(PccInst { src_op, mir_op, args });

        let mut wargs: Vec<u32> = Vec::with_capacity(2usize);
        wargs.push(if i == 0usize { 0u32 } else { u32::truncate(i + 1usize) });
        wargs.push(1u32);
        walk.push(PccWalkEntry {
            sym_op: mir_op,
            args: wargs,
            src_node: u32::truncate(i + 2usize),
            dst_reg: 0u32,
        });
        raw_words.push(word);
    }
    raw_words.push(0xd65f_03c0u32); // ret

    let mut ret_args: Vec<PccOpnd> = Vec::with_capacity(1usize);
    ret_args.push(PccOpnd::Res(u32::truncate(n_insns - 1usize)));
    let mut blocks: Vec<PccBlock> = Vec::with_capacity(1usize);
    blocks.push(PccBlock {
        blk_id: 0u32,
        num_params: 2u32,
        body,
        term: PccTerm::Return(ret_args),
    });
    let mut blk_offsets: Vec<u32> = Vec::with_capacity(1usize);
    blk_offsets.push(0u32);

    PccFunArtifact {
        fn_name: String::from_str("synth_1000"),
        fid: 1000u64,
        arity: 2u32,
        ret_arity: 1u32,
        head_blks: Vec::new(),
        topo_ranks: Vec::new(),
        site_masks: Vec::new(),
        sites,
        blocks,
        walk,
        facts,
        blk_offsets,
        raw_words,
        blk_param_regs: Vec::new(),
        blk_inst_regs: Vec::new(),
        param_names: Vec::new(),
        ret_name: String::new(),
        all_u64_sig: false,
        req_expr_lean: String::new(),
        ens_expr_lean: String::new(),
        pre_u64_le_pairs: Vec::new(),
        kernel_eq_lean_const: String::new(),
        is_slice_u32_sig: false,
        has_loop: false,
        kernel_prefix_lean_const: String::new(),
        tactile_proof_meta: Option::None,
        callees: Vec::new(),
        externs: Vec::new(),
        frame_bytes: 0u32,
        blk_param_is_slice: Vec::new(),
    }
}

/// Benchmarks compiled native `.tl` 4-stage PCB checking at `N = 1,000` insns AND all 4
/// compiled native `.tl` reflective checkers (`lia_check`, `bv_check`, `ring_check`, `cc_check`).
pub fn bench_accel_1000() -> (String, u8) with Alloc + World {
    let art = build_synthetic_pcc_1000();
    let iters: u64 = 100u64;
    let mut inst_ns_sum: u64 = 0u64;
    let mut cm_ns_sum: u64 = 0u64;
    let mut ma_ns_sum: u64 = 0u64;
    let mut lay_ns_sum: u64 = 0u64;
    let mut all_ok = true;

    // Pre-pack `PccPackedSoa` ONCE before the 100-iteration timed loop (zero heap allocations in loop!)
    let warm = check_pcc_artifact_fast(&art);
    if !warm.ok {
        all_ok = false;
    }
    match pack_pcc_soa(&art) {
        Option::Some(soa) => {
            for _ in 0u64..iters {
                let t0 = accel_now_ns();
                let s1_ok = accel_inst_check_with_soa(&soa);
                let t1 = accel_now_ns();
                let s2_ok = accel_sim_core_mir_with_soa(&soa);
                let t2 = accel_now_ns();
                let s3_ok = accel_sim_mir_a64_with_soa(&soa);
                let t3 = accel_now_ns();
                let s4_ok = accel_layout_check_with_soa(&soa);
                let t4 = accel_now_ns();
                if !(s1_ok && s2_ok && s3_ok && s4_ok) {
                    all_ok = false;
                }
                inst_ns_sum += t1.saturating_sub(t0);
                cm_ns_sum += t2.saturating_sub(t1);
                ma_ns_sum += t3.saturating_sub(t2);
                lay_ns_sum += t4.saturating_sub(t3);
            }
        }
        Option::None => {
            all_ok = false;
        }
    }
    let total_ns = inst_ns_sum + cm_ns_sum + ma_ns_sum + lay_ns_sum;
    let denom = iters * (art.raw_words.len() as u64);

    // ---- Reflective checkers (`lia_check`, `bv_check`, `ring_check`, `cc_check`) ----
    // 1. LIA: (a <= b && b <= c) ==> a <= c  (Farkas multipliers: [1, 1, 1])
    let mut l_nodes = Radix::<LiaNode>::new();
    let _ = l_nodes.push(LiaNode::Atom(0u32)); // 0: a
    let _ = l_nodes.push(LiaNode::Atom(1u32)); // 1: b
    let _ = l_nodes.push(LiaNode::Atom(2u32)); // 2: c
    let _ = l_nodes.push(LiaNode::Le(0u32, 1u32)); // 3: a <= b
    let _ = l_nodes.push(LiaNode::Le(1u32, 2u32)); // 4: b <= c
    let _ = l_nodes.push(LiaNode::And(3u32, 4u32)); // 5: hyps
    let _ = l_nodes.push(LiaNode::Le(0u32, 2u32)); // 6: goal a <= c
    let lia_prob = LiaProblem { nodes: l_nodes, hyps: 5u32, goal: 6u32, atoms: 3u32 };
    let mut l_mults = Radix::<u64>::new();
    let _ = l_mults.push(1u64);
    let _ = l_mults.push(1u64);
    let _ = l_mults.push(1u64);
    let lia_good = FarkasCert { mults: l_mults, eq_rev_mults: Radix::<u64>::new() };
    let mut l_bad_m = Radix::<u64>::new();
    let _ = l_bad_m.push(1u64);
    let _ = l_bad_m.push(0u64);
    let _ = l_bad_m.push(1u64);
    let lia_bad = FarkasCert { mults: l_bad_m, eq_rev_mults: Radix::<u64>::new() };

    let t_lia0 = accel_now_ns();
    let mut lia_ok = true;
    for _ in 0u64..1000u64 {
        if !lia_check_native(&lia_prob, &lia_good) || lia_check_native(&lia_prob, &lia_bad) {
            lia_ok = false;
        }
    }
    let lia_ns_per = accel_now_ns().saturating_sub(t_lia0) / 2000u64;

    // 2. BV: (x ^ y) ^ y == x (8-bit bitwise identity)
    let mut b_nodes = Radix::<BvNode>::new();
    let _ = b_nodes.push(BvNode::Atom(0u32, W::W8)); // 0: x
    let _ = b_nodes.push(BvNode::Atom(1u32, W::W8)); // 1: y
    let _ = b_nodes.push(BvNode::Xor(W::W8, 0u32, 1u32)); // 2: x ^ y
    let _ = b_nodes.push(BvNode::Xor(W::W8, 2u32, 1u32)); // 3: (x ^ y) ^ y
    let _ = b_nodes.push(BvNode::Eq(W::W8, 3u32, 0u32)); // 4: ((x ^ y) ^ y) == x
    let bv_prob = BvProblem { nodes: b_nodes, hyps: Radix::<u32>::new(), hyp_count: 0u32, goal: 4u32 };
    let bv_good = BvCert::Bitwise { num_atoms: 2u8 };

    let mut b_bad_nodes = Radix::<BvNode>::new();
    let _ = b_bad_nodes.push(BvNode::Atom(0u32, W::W8));
    let _ = b_bad_nodes.push(BvNode::Atom(1u32, W::W8));
    let _ = b_bad_nodes.push(BvNode::Xor(W::W8, 0u32, 1u32));
    let _ = b_bad_nodes.push(BvNode::Eq(W::W8, 2u32, 0u32)); // x ^ y == x (FALSE!)
    let bv_bad_prob = BvProblem { nodes: b_bad_nodes, hyps: Radix::<u32>::new(), hyp_count: 0u32, goal: 3u32 };

    let bv_bad_cert = BvCert::Exhaustive { num_atoms: 0u8, atom_bits: 0u8 };
    let t_bv0 = accel_now_ns();
    let mut bv_ok = !bv_check_native(&bv_prob, &bv_bad_cert);
    for _ in 0u64..1000u64 {
        if !bv_check_native(&bv_prob, &bv_good) || bv_check_native(&bv_bad_prob, &bv_good) {
            bv_ok = false;
        }
    }
    let bv_ns_per = accel_now_ns().saturating_sub(t_bv0) / 2000u64;

    // 3. RING: (x + y)^2 == x^2 + 2*x*y + y^2
    let mut r_nodes = Radix::<RingNode>::new();
    let mut r_exps = Radix::<ExpNode>::new();
    let _ = r_exps.push(ExpNode::Const(2u32)); // exp 0: 2
    let _ = r_nodes.push(RingNode::Atom(0u32)); // 0: x
    let _ = r_nodes.push(RingNode::Atom(1u32)); // 1: y
    let _ = r_nodes.push(RingNode::Add(0u32, 1u32)); // 2: x + y
    let _ = r_nodes.push(RingNode::Pow(2u32, 0u32)); // 3: (x + y)^2
    let _ = r_nodes.push(RingNode::Pow(0u32, 0u32)); // 4: x^2
    let _ = r_nodes.push(RingNode::Pow(1u32, 0u32)); // 5: y^2
    let _ = r_nodes.push(RingNode::NatLit(2u64)); // 6: 2
    let _ = r_nodes.push(RingNode::Mul(0u32, 1u32)); // 7: x * y
    let _ = r_nodes.push(RingNode::Mul(6u32, 7u32)); // 8: 2 * x * y
    let _ = r_nodes.push(RingNode::Add(4u32, 8u32)); // 9: x^2 + 2xy
    let _ = r_nodes.push(RingNode::Add(9u32, 5u32)); // 10: x^2 + 2xy + y^2
    let ring_prob = RingProblem {
        domain: RingDomain::Int,
        nodes: r_nodes,
        exps: r_exps,
        hyps: Radix::<RingEq>::new(),
        hyp_count: 0u32,
        lhs: 3u32,
        rhs: 10u32,
    };
    let ring_cert = RingCert { cofactors: Radix::<RingCofactor>::new(), cofactor_count: 0u32 };

    let mut r_bad_nodes = Radix::<RingNode>::new();
    let mut r_bad_exps = Radix::<ExpNode>::new();
    let _ = r_bad_exps.push(ExpNode::Const(2u32));
    let _ = r_bad_nodes.push(RingNode::Atom(0u32));
    let _ = r_bad_nodes.push(RingNode::Atom(1u32));
    let _ = r_bad_nodes.push(RingNode::Add(0u32, 1u32));
    let _ = r_bad_nodes.push(RingNode::Pow(2u32, 0u32)); // (x+y)^2
    let _ = r_bad_nodes.push(RingNode::Pow(0u32, 0u32)); // x^2
    let _ = r_bad_nodes.push(RingNode::Pow(1u32, 0u32)); // y^2
    let _ = r_bad_nodes.push(RingNode::Add(4u32, 5u32)); // x^2 + y^2 (FALSE!)
    let ring_bad_prob = RingProblem {
        domain: RingDomain::Int,
        nodes: r_bad_nodes,
        exps: r_bad_exps,
        hyps: Radix::<RingEq>::new(),
        hyp_count: 0u32,
        lhs: 3u32,
        rhs: 6u32,
    };

    // Also verify valid & tampered cofactor `RingCert`: hyp (x == y) ==> x^2 == y^2
    let mut rc_nodes = Radix::<RingNode>::new();
    let mut rc_exps = Radix::<ExpNode>::new();
    let _ = rc_exps.push(ExpNode::Const(2u32)); // exp 0: 2
    let _ = rc_nodes.push(RingNode::Atom(0u32)); // 0: x
    let _ = rc_nodes.push(RingNode::Atom(1u32)); // 1: y
    let _ = rc_nodes.push(RingNode::Pow(0u32, 0u32)); // 2: x^2
    let _ = rc_nodes.push(RingNode::Pow(1u32, 0u32)); // 3: y^2
    let _ = rc_nodes.push(RingNode::Add(0u32, 1u32)); // 4: x + y (valid cofactor)
    let mut rc_hyps = Radix::<RingEq>::new();
    let _ = rc_hyps.push(RingEq { lhs: 0u32, rhs: 1u32 });
    let ring_cf_prob = RingProblem {
        domain: RingDomain::Int,
        nodes: rc_nodes,
        exps: rc_exps,
        hyps: rc_hyps,
        hyp_count: 1u32,
        lhs: 2u32,
        rhs: 3u32,
    };
    let mut rc_good_cfs = Radix::<RingCofactor>::new();
    let _ = rc_good_cfs.push(RingCofactor { hyp: 0u32, factor: 4u32 });
    let ring_cf_good = RingCert { cofactors: rc_good_cfs, cofactor_count: 1u32 };
    let mut rc_bad_cfs = Radix::<RingCofactor>::new();
    let _ = rc_bad_cfs.push(RingCofactor { hyp: 0u32, factor: 0u32 }); // tampered cofactor: x*(x-y) != x^2 - y^2
    let ring_cf_bad = RingCert { cofactors: rc_bad_cfs, cofactor_count: 1u32 };

    let t_ring0 = accel_now_ns();
    let mut ring_ok = ring_check_native(&ring_cf_prob, &ring_cf_good)
        && !ring_check_native(&ring_cf_prob, &ring_cf_bad);
    for _ in 0u64..1000u64 {
        if !ring_check_native(&ring_prob, &ring_cert) || ring_check_native(&ring_bad_prob, &ring_cert) {
            ring_ok = false;
        }
    }
    let ring_ns_per = accel_now_ns().saturating_sub(t_ring0) / 2000u64;

    // 4. CC: (a == b && b == c) ==> f(a) == f(c)
    let mut c_nodes = Radix::<CcNode>::new();
    let _ = c_nodes.push(CcNode::Atom(0u32)); // 0: a
    let _ = c_nodes.push(CcNode::Atom(1u32)); // 1: b
    let _ = c_nodes.push(CcNode::Atom(2u32)); // 2: c
    let _ = c_nodes.push(CcNode::App1(7u32, 0u32)); // 3: f(a)
    let _ = c_nodes.push(CcNode::App1(7u32, 2u32)); // 4: f(c)
    let mut c_hyps = Radix::<CcEq>::new();
    let _ = c_hyps.push(CcEq { lhs: 0u32, rhs: 1u32 });
    let _ = c_hyps.push(CcEq { lhs: 1u32, rhs: 2u32 });
    let cc_prob = CcProblem { nodes: c_nodes, hyps: c_hyps, hyp_count: 2u32, goal_lhs: 3u32, goal_rhs: 4u32 };
    let mut c_steps = Radix::<CcStep>::new();
    let _ = c_steps.push(CcStep::Hyp(0u32)); // 0: a == b
    let _ = c_steps.push(CcStep::Hyp(1u32)); // 1: b == c
    let _ = c_steps.push(CcStep::Trans(0u32, 1u32)); // 2: a == c
    let _ = c_steps.push(CcStep::Cong1(3u32, 4u32, 2u32)); // 3: f(a) == f(c)
    let cc_good = CcCert { steps: c_steps, root: 3u32 };
    let mut c_bad_steps = Radix::<CcStep>::new();
    let _ = c_bad_steps.push(CcStep::Hyp(0u32));
    let _ = c_bad_steps.push(CcStep::Cong1(3u32, 4u32, 0u32)); // bad: a==b does not justify f(a)==f(c)
    let cc_bad = CcCert { steps: c_bad_steps, root: 1u32 };

    let t_cc0 = accel_now_ns();
    let mut cc_ok = true;
    for _ in 0u64..1000u64 {
        if !cc_check_native(&cc_prob, &cc_good) || cc_check_native(&cc_prob, &cc_bad) {
            cc_ok = false;
        }
    }
    let cc_ns_per = accel_now_ns().saturating_sub(t_cc0) / 2000u64;

    // 5. Certified `accel_core` 9-pairing live smoke check (ensures all 9 proven pairings run live)
    let mut paired9_ok = true;
    // Pairing 1: LIA Farkas
    let l_m: [u64; 3] = [1u64, 1u64, 1u64];
    let l_mn: [u64; 3] = [0u64, 0u64, 0u64];
    let l_pc: [u64; 9] = [1u64, 0u64, 0u64, 0u64, 1u64, 0u64, 0u64, 0u64, 1u64];
    let l_nc: [u64; 9] = [0u64, 1u64, 0u64, 0u64, 0u64, 1u64, 1u64, 0u64, 0u64];
    let l_pb: [u64; 3] = [0u64, 0u64, 1u64];
    let l_nb: [u64; 3] = [0u64, 0u64, 0u64];
    if !lia_farkas_check_native(
        3usize, 3usize, l_m.as_slice(), l_mn.as_slice(),
        l_pc.as_slice(), l_nc.as_slice(), l_pb.as_slice(), l_nb.as_slice(),
    ) {
        paired9_ok = false;
    }
    // Pairing 2: BV op
    if bv_eval_op_native(7u32, 8u32, bv_eval_op_native(7u32, 8u32, 0x5au64, 0x3cu64), 0x3cu64) != 0x5au64 {
        paired9_ok = false;
    }
    // Pairing 3: Ring poly zero
    let rk: [u64; 2] = [1u64, 2u64];
    let rp: [u64; 2] = [4u64, 7u64];
    let rn: [u64; 2] = [4u64, 7u64];
    if !ring_poly_is_zero_native(rk.as_slice(), rp.as_slice(), rn.as_slice()) {
        paired9_ok = false;
    }
    // Pairing 4: CC steps (Hyp 0: 0==1, Hyp 1: 1==2, Trans(0,1): 0==2)
    let cn_fn: [u32; 3] = [0u32, 0u32, 0u32];
    let ch_l: [u32; 2] = [0u32, 1u32];
    let ch_r: [u32; 2] = [1u32, 2u32];
    let cs_k: [u32; 3] = [1u32, 1u32, 3u32];
    let cs_l: [u32; 3] = [0u32, 1u32, 0u32];
    let cs_r: [u32; 3] = [1u32, 2u32, 2u32];
    let cs_p1: [u32; 3] = [0u32, 1u32, 0u32];
    let cs_p2: [u32; 3] = [0u32, 0u32, 1u32];
    let cs_p3: [u32; 3] = [0u32, 0u32, 0u32];
    if !cc_verify_steps_native(
        cn_fn.as_slice(), cn_fn.as_slice(), cn_fn.as_slice(), cn_fn.as_slice(),
        ch_l.as_slice(), ch_r.as_slice(),
        cs_k.as_slice(), cs_l.as_slice(), cs_r.as_slice(), cs_p1.as_slice(), cs_p2.as_slice(), cs_p3.as_slice(),
        2usize, 0u32, 2u32,
    ) {
        paired9_ok = false;
    }
    // Pairing 5: Stage 1 inst_check (`OP_CHK_ADD=10 -> OP_WRAP_ADD=20`)
    let s1_src: [u32; 1] = [10u32];
    let s1_tgt: [u32; 1] = [20u32];
    let s1_sf: [u8; 1] = [1u8];
    if !accel_inst_check_core(2u32, 2u32, 1u32, 1u32, s1_src.as_slice(), s1_tgt.as_slice(), s1_sf.as_slice(), s1_sf.as_slice()) {
        paired9_ok = false;
    }
    // Pairing 6: Stage 2 sim_core_mir
    let s2_a0: [u32; 1] = [0u32];
    let s2_a1: [u32; 1] = [1u32];
    let s2_ea: [u32; 1] = [0u32];
    if !accel_sim_core_mir_core(
        2u32, s1_src.as_slice(), s1_tgt.as_slice(), s1_tgt.as_slice(), s1_sf.as_slice(),
        s2_a0.as_slice(), s2_a1.as_slice(),
        s2_ea.as_slice(), s2_ea.as_slice(), s2_ea.as_slice(),
        0x1000u64, 8u64, 0x2000u64, 8u64, 0b01u64, 0b10u64,
    ) {
        paired9_ok = false;
    }
    // Pairing 7: Stage 3 sim_mir_a64
    let s3_reg: [u32; 1] = [0u32];
    if !accel_sim_mir_a64_core(s1_tgt.as_slice(), s3_reg.as_slice(), false, 0u64, 0u64, 0x10000u64, 0u64, 4096u64, false) {
        paired9_ok = false;
    }
    // Pairing 8: Stage 4 a64_decode + layout_check
    let s4_ws: [u32; 2] = [0x8b01_0000u32, 0xd65f_03c0u32];
    let s4_tags: [u32; 2] = [a64_decode_tag_native(0x8b01_0000u32), a64_decode_tag_native(0xd65f_03c0u32)];
    let empty_usize: [usize; 0] = [];
    let empty_u32: [u32; 0] = [];
    if !accel_layout_check_words(true, true, s4_ws.as_slice(), s4_tags.as_slice(), empty_usize.as_slice(), empty_u32.as_slice()) {
        paired9_ok = false;
    }
    // Pairing 9: Whole-image wf + link_check + data_check
    let wf_ct: [u32; 2] = [0u32, 0u32];
    let wf_hc: [u8; 2] = [0u8, 1u8];
    let wf_il: [u8; 2] = [1u8, 1u8];
    let wf_uses: [u32; 1] = [0u32];
    let wf_es: [u32; 1] = [0u32];
    let wf_ed: [u32; 1] = [1u32];
    let wf_ec: [u8; 1] = [0u8];
    let wf_rk: [u32; 2] = [0u32, 1u32];
    let wf_ex: [u8; 1] = [1u8];
    if !accel_pcb_wf_core(
        wf_ct.as_slice(), wf_hc.as_slice(), wf_il.as_slice(), 1u64, wf_uses.as_slice(), 1u32,
        wf_es.as_slice(), wf_ed.as_slice(), wf_ec.as_slice(), wf_rk.as_slice(),
        wf_ex.as_slice(), wf_ex.as_slice(), 1u64, 1u64,
    ) {
        paired9_ok = false;
    }
    let lk_va: [u64; 1] = [0x10000u64];
    let lk_fs: [u64; 1] = [0x1000u64];
    let lk_ms: [u64; 1] = [0x1000u64];
    let lk_fids: [u64; 2] = [100u64, 101u64];
    let lk_rk: [u32; 1] = [0u32];
    let lk_w0: [u32; 1] = [0x9400_0004u32];
    let lk_w1: [u32; 1] = [0u32];
    let lk_st: [u64; 1] = [0x10000u64];
    let lk_tg: [u64; 1] = [0x10010u64];
    let lk_ab: [u64; 1] = [0u64];
    let lk_hf: [u8; 1] = [0u8];
    let lk_fk: [u32; 1] = [0u32];
    if !accel_link_check_core(
        lk_va.as_slice(), lk_fs.as_slice(), lk_ms.as_slice(), true, 0usize, lk_fids.as_slice(),
        lk_rk.as_slice(), lk_w0.as_slice(), lk_w1.as_slice(), lk_st.as_slice(), lk_tg.as_slice(),
        lk_ab.as_slice(), lk_hf.as_slice(), lk_fk.as_slice(),
    ) {
        paired9_ok = false;
    }
    let dt_fo: [u64; 2] = [0u64, 8u64];
    let dt_fs: [u64; 2] = [8u64, 8u64];
    let dt_fa: [u64; 2] = [8u64, 8u64];
    let dt_bs: [u8; 4] = [0x42u8, 0u8, 0u8, 0u8];
    if !accel_data_check_core(
        16u64, 8u64, dt_fo.as_slice(), dt_fs.as_slice(), dt_fa.as_slice(),
        false, 0u64, 0u64, 0x20000u64, 0x1000u64, true, 0x20000u64,
        dt_bs.as_slice(), dt_bs.as_slice(),
    ) {
        paired9_ok = false;
    }

    let mut out = String::from_str("ACCEL_BENCH_1000 ok=");
    out.push_str(if all_ok && lia_ok && bv_ok && ring_ok && cc_ok && paired9_ok { "true" } else { "false" });
    out.push_str(" insns=");
    push_u64_dec(&mut out, art.raw_words.len() as u64);
    out.push_str(" iters=");
    push_u64_dec(&mut out, iters);
    out.push_str(" inst_us_per_insn=");
    push_f64_2dp_from_ns(&mut out, inst_ns_sum, denom);
    out.push_str(" sim_cm_us_per_insn=");
    push_f64_2dp_from_ns(&mut out, cm_ns_sum, denom);
    out.push_str(" sim_ma_us_per_insn=");
    push_f64_2dp_from_ns(&mut out, ma_ns_sum, denom);
    out.push_str(" layout_us_per_insn=");
    push_f64_2dp_from_ns(&mut out, lay_ns_sum, denom);
    out.push_str(" total_us_per_insn=");
    push_f64_2dp_from_ns(&mut out, total_ns, denom);
    out.push_str(" lia_ok=");
    out.push_str(if lia_ok { "true" } else { "false" });
    out.push_str(" lia_ns=");
    push_u64_dec(&mut out, lia_ns_per);
    out.push_str(" bv_ok=");
    out.push_str(if bv_ok { "true" } else { "false" });
    out.push_str(" bv_ns=");
    push_u64_dec(&mut out, bv_ns_per);
    out.push_str(" ring_ok=");
    out.push_str(if ring_ok { "true" } else { "false" });
    out.push_str(" ring_ns=");
    push_u64_dec(&mut out, ring_ns_per);
    out.push_str(" cc_ok=");
    out.push_str(if cc_ok { "true" } else { "false" });
    out.push_str(" cc_ns=");
    push_u64_dec(&mut out, cc_ns_per);
    out.push_str(" paired9_ok=");
    out.push_str(if paired9_ok { "true" } else { "false" });

    let rc = if all_ok && lia_ok && bv_ok && ring_ok && cc_ok && paired9_ok { 0u8 } else { 1u8 };
    (out, rc)
}

// ---- 14 General Native PCB Attack-Class Verifiers (Zero Hardcoded Names, Clean vs Tampered) ---------

/// Class 1: `Sim<CoreMir>` store kill-mask vs live-out and aliasing region check (delegates to certified `accel_core`).
pub fn check_store_live_safe_native(
    r0_base: u64, r0_len: u64, r1_base: u64, r1_len: u64, kill_mask: u64, live_out: u64,
) -> bool {
    core_check_store_live_safe(r0_base, r0_len, r1_base, r1_len, kill_mask, live_out)
}

/// Class 2: Aggregate `wf_layout` non-overlapping fields & enum niche range check.
pub fn check_wf_layout_native(
    total_size: u64, f0_off: u64, f0_sz: u64, f1_off: u64, f1_sz: u64, niche_ok: bool,
) -> bool {
    let f0_end = f0_off + f0_sz;
    let f1_end = f1_off + f1_sz;
    let disjoint = f0_end <= f1_off || f1_end <= f0_off;
    disjoint && f0_end <= total_size && f1_end <= total_size && niche_ok
}

/// Class 3: Object link relocation/fixup completeness check.
pub fn check_link_fixups_native(expected_sites: &[u64], present_fixups: &[u64]) -> bool {
    if expected_sites.len() != present_fixups.len() {
        return false;
    }
    for i in 0usize..expected_sites.len() {
        if expected_sites[i] != present_fixups[i] {
            return false;
        }
    }
    true
}

/// Class 4: Linear token single-use `wf` check (`Pcb.Wf`, delegates to certified `accel_core`).
pub fn check_wf_linear_tokens_native(linear_mask: u64, uses: &[u32]) -> bool {
    wf_linear_tokens_native(linear_mask, uses, 64u32)
}

/// Class 5: Token-returning extern freshness postcondition check (delegates to certified `accel_core`).
pub fn check_wf_extern_freshness_native(returns_token: bool, has_fresh_tok_post: bool) -> bool {
    let rt: [u8; 1] = [if returns_token { 1u8 } else { 0u8 }];
    let fp: [u8; 1] = [if has_fresh_tok_post { 1u8 } else { 0u8 }];
    wf_extern_freshness_native(rt.as_slice(), fp.as_slice())
}

/// Class 6: `layout_check` RX segment + 32-bit A64 decode-and-compare check.
pub fn check_rx_words_layout_native(perm_rx: bool, words: &[u32], ops: &[PccOp]) -> bool {
    if !perm_rx || words.len() != ops.len() + 1usize {
        return false;
    }
    for i in 0usize..ops.len() {
        if !a64_word_matches_pcc_op(ops[i], words[i]) {
            return false;
        }
    }
    words[ops.len()] == 0xd65f_03c0u32
}

/// Class 7: Large stack frame (`> 4096 B`) mandatory 4 KB guard-page probe check (delegates to certified `accel_core`).
pub fn check_ra_stack_probes_native(frame_bytes: u64, probe_step: u64, has_probe_loop: bool) -> bool {
    sim_ma_abi_ok_native(0u64, 0u64, 0x10000u64, frame_bytes, probe_step, has_probe_loop)
}

/// Class 8: `inst_check` monomorphized body op-for-op agreement check.
pub fn check_inst_body_match_native(src_ops: &[PccOp], tgt_ops: &[PccOp]) -> bool {
    if src_ops.len() != tgt_ops.len() {
        return false;
    }
    for i in 0usize..src_ops.len() {
        if src_ops[i] != tgt_ops[i] {
            return false;
        }
    }
    true
}

/// Class 9: `data_check` rodata symbol address & exact constant byte verification (delegates to certified `accel_core`).
pub fn check_data_rodata_native(
    exp_vaddr: u64, act_vaddr: u64, exp_bytes: &[u8], act_bytes: &[u8],
) -> bool {
    exp_vaddr == act_vaddr && data_bytes_eq_native(exp_bytes, act_bytes)
}

/// Class 10: AAPCS64 callee-saved register preservation (`x19..x28`) in `Sim<MirA64>` / shim ABI (delegates to certified `accel_core`).
pub fn check_callee_saved_abi_native(written_regs_mask: u64, saved_regs_mask: u64) -> bool {
    sim_ma_abi_ok_native(written_regs_mask, saved_regs_mask, 0x10000u64, 0u64, 4096u64, false)
}

/// Class 11: AAPCS64 16-byte stack pointer alignment at entry & call boundaries (delegates to certified `accel_core`).
pub fn check_sp_alignment_native(sp_addr: u64, sp_delta: u64) -> bool {
    sim_ma_abi_ok_native(0u64, 0u64, sp_addr, sp_delta, 4096u64, true)
}

/// Class 12: out-of-line `brk #imm16` trap-site immediate agreement check (delegates to certified `accel_core`).
pub fn check_trap_sites_native(words: &[u32], trap_sites: &[(usize, u16)]) -> bool {
    for i in 0usize..trap_sites.len() {
        let (widx, expected_imm) = trap_sites[i];
        if widx >= words.len() {
            return false;
        }
        let w = words[widx];
        if a64_decode_tag_native(w) != A64_TAG_BRK || a64_decode_brk_imm_native(w) != (expected_imm as u32) {
            return false;
        }
    }
    true
}

/// Class 13: Syscall contract postcondition weakening check (`kernel_ens ==> wrapper_ens`).
pub fn check_syscall_weakens_ens_native(kernel_ens_holds: bool, wrapper_ens_holds: bool) -> bool {
    !kernel_ens_holds || wrapper_ens_holds
}

/// Class 14: Syscall contract precondition strengthening check (`wrapper_req ==> kernel_req`).
pub fn check_syscall_weakens_req_native(wrapper_req_holds: bool, kernel_req_holds: bool) -> bool {
    !wrapper_req_holds || kernel_req_holds
}

/// Runs all 14 general native PCB attack-class verifiers on clean controls (must ACCEPT)
/// and tampered artifacts (must REJECT), returning a structured parity report.
pub fn run_parity_14_native() -> (String, u8) with Alloc {
    let mut clean_acc: usize = 0usize;
    let mut bad_rej: usize = 0usize;
    let mut out = String::new();

    // 1. Store kill-mask / aliasing &mut
    let c1 = check_store_live_safe_native(0x1000u64, 8u64, 0x2000u64, 8u64, 0b01u64, 0b10u64);
    let b1 = check_store_live_safe_native(0x1000u64, 8u64, 0x1004u64, 8u64, 0b01u64, 0b01u64);
    // 2. Aggregate wf_layout overlap / niche
    let c2 = check_wf_layout_native(16u64, 0u64, 8u64, 8u64, 8u64, true);
    let b2 = check_wf_layout_native(16u64, 0u64, 8u64, 4u64, 8u64, false);
    // 3. Link fixup completeness
    let exp_fx: [u64; 2] = [0x1000u64, 0x1008u64];
    let bad_fx: [u64; 1] = [0x1000u64];
    let c3 = check_link_fixups_native(exp_fx.as_slice(), exp_fx.as_slice());
    let b3 = check_link_fixups_native(exp_fx.as_slice(), bad_fx.as_slice());
    // 4. Duplicated linear token
    let ok_uses: [u32; 1] = [2u32];
    let dup_uses: [u32; 2] = [2u32, 2u32];
    let c4 = check_wf_linear_tokens_native(0b100u64, ok_uses.as_slice());
    let b4 = check_wf_linear_tokens_native(0b100u64, dup_uses.as_slice());
    // 5. Extern token freshness
    let c5 = check_wf_extern_freshness_native(true, true);
    let b5 = check_wf_extern_freshness_native(true, false);
    // 6. 1-bit flipped .text word (0xd503201f vs 0xd503201e)
    let ok_ops: [PccOp; 1] = [PccOp::WrapXor];
    let ok_ws: [u32; 2] = [0xd503_201fu32, 0xd65f_03c0u32];
    let bad_ws: [u32; 2] = [0xd503_201eu32, 0xd65f_03c0u32];
    let c6 = check_rx_words_layout_native(true, ok_ws.as_slice(), ok_ops.as_slice());
    let b6 = check_rx_words_layout_native(true, bad_ws.as_slice(), ok_ops.as_slice());
    // 7. Missing 4KB stack probes
    let c7 = check_ra_stack_probes_native(8192u64, 4096u64, true);
    let b7 = check_ra_stack_probes_native(8192u64, 4096u64, false);
    // 8. Monomorphized body 1-op mutation
    let s_ops: [PccOp; 2] = [PccOp::WrapAdd, PccOp::WrapXor];
    let b_ops: [PccOp; 2] = [PccOp::WrapSub, PccOp::WrapXor];
    let c8 = check_inst_body_match_native(s_ops.as_slice(), s_ops.as_slice());
    let b8 = check_inst_body_match_native(s_ops.as_slice(), b_ops.as_slice());
    // 9. Moved rodata constant
    let d_exp: [u8; 4] = [0x42u8, 0x00u8, 0x00u8, 0x00u8];
    let d_bad: [u8; 4] = [0x00u8, 0x00u8, 0x00u8, 0x00u8];
    let c9 = check_data_rodata_native(0x2000u64, 0x2000u64, d_exp.as_slice(), d_exp.as_slice());
    let b9 = check_data_rodata_native(0x2000u64, 0x2008u64, d_exp.as_slice(), d_bad.as_slice());
    // 10. Callee-saved x19 clobbered
    let c10 = check_callee_saved_abi_native(1u64 << 19u32, 1u64 << 19u32);
    let b10 = check_callee_saved_abi_native(1u64 << 19u32, 0u64);
    // 11. Misaligned SP at entry
    let c11 = check_sp_alignment_native(0x10000u64, 16u64);
    let b11 = check_sp_alignment_native(0x10000u64, 8u64);
    // 12. Swapped brk #imm16 trap immediates
    let ok_traps: [u32; 2] = [0xd420_0000u32, 0xd420_0020u32]; // brk #0, brk #1
    let bad_traps: [u32; 2] = [0xd420_0020u32, 0xd420_0000u32]; // brk #1, brk #0
    let exp_ts: [(usize, u16); 2] = [(0usize, 0u16), (1usize, 1u16)];
    let c12 = check_trap_sites_native(ok_traps.as_slice(), exp_ts.as_slice());
    let b12 = check_trap_sites_native(bad_traps.as_slice(), exp_ts.as_slice());
    // 13. Syscall postcondition weakening
    let c13 = check_syscall_weakens_ens_native(true, true);
    let b13 = check_syscall_weakens_ens_native(true, false);
    // 14. Syscall precondition weakening
    let c14 = check_syscall_weakens_req_native(true, true);
    let b14 = check_syscall_weakens_req_native(true, false);

    let results: [(bool, bool); 14] = [
        (c1, b1), (c2, b2), (c3, b3), (c4, b4), (c5, b5), (c6, b6), (c7, b7),
        (c8, b8), (c9, b9), (c10, b10), (c11, b11), (c12, b12), (c13, b13), (c14, b14),
    ];
    for i in 0usize..14usize {
        let (clean_ok, bad_ok) = results[i];
        if clean_ok { clean_acc += 1usize; }
        if !bad_ok { bad_rej += 1usize; }
        out.push_str("CLASS ");
        push_u64_dec(&mut out, (i + 1usize) as u64);
        out.push_str(" clean=");
        out.push_str(if clean_ok { "ACCEPT" } else { "REJECT" });
        out.push_str(" tampered=");
        out.push_str(if bad_ok { "ACCEPT" } else { "REJECT" });
        out.push('\n');
    }
    out.push_str("PARITY_14_NATIVE clean_accept=");
    push_u64_dec(&mut out, clean_acc as u64);
    out.push_str("/14 tampered_reject=");
    push_u64_dec(&mut out, bad_rej as u64);
    out.push_str("/14");

    let rc = if clean_acc == 14usize && bad_rej == 14usize { 0u8 } else { 1u8 };
    (out, rc)
}
