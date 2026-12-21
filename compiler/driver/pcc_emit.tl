//! 4-stage Binary PCC Certificate emitter (`compiler/driver/pcc_emit.tl`).
//!
//! Directly serializes the real compiler IR (`Core0` -> mono `Core0` -> `NoTrap`-elided `MIR`
//! -> `A64Phys`), real `InstWitness` / `SimWitness` / `LayoutWitness`, and the EXACT 32-bit
//! A64 instruction words emitted by `machine/a64/emit.tl` + `compiler/obj/macho.tl` (packed
//! into 512-bit 16-word `Pcb.ByteMap.chunks16` decimal literals) into a self-contained Lean 4
//! certificate module verified against `machine.lean.MirA64` on strict `{propext, Quot.sound}`.

use crate::kernel_cert::CertContract;
use crate::prove_synth::{
    KernelFnBinding, TactileBranchGuard, TactileContractProofKind, TactileLoopAccumOp, TactileLoopDir,
    TactileLoopProofMeta, push_u64_dec, synthesize_tactile_contract_proof_lean,
};
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

// ---- PCC IR & Witness Data Structures ---------------------------------------------------------------

#[derive(Copy, Clone, Eq)]
pub enum PccOp {
    WrapAdd,
    WrapSub,
    WrapMul,
    WrapDiv,
    WrapRem,
    WrapAnd,
    WrapOr,
    WrapXor,
    WrapShl,
    WrapShr,
    ChkAdd,
    ChkSub,
    ChkShl,
    ChkShr,
    Index,
    IndexU,
    Index32,
    IndexU32,
    SliceCopy,
    CmpEq,
    CmpNe,
    CmpLt,
    CmpLe,
    Select,
    AddLsr1,
    AddLsl1,
    Clz64,
    Widen,
    Trunc,
    MovConst(u64),
    MovReg,
    FrameSave(u32, i32),
    FrameRestore(u32, i32),
    FrameAdj(i32),
    LdrPhys(u8, u32, u32),
    StrPhys(u8, u32, u32),
    LoadMem(u32),
    StoreMem(u32),
    CallDirect(u64),
    CallExtern(u64),
    Nop,
}

#[derive(Copy, Clone, Eq)]
pub enum PccOpnd {
    Param(u32),
    Res(u32),
    Lit0,
    Lit1,
    LitU64(u64),
    LitBool(bool),
}

pub struct PccInst {
    pub src_op: PccOp,
    pub mir_op: PccOp,
    pub args: Vec<PccOpnd>,
}

impl Drop for PccInst {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccInst { src_op: _, mir_op: _, args } = self;
        let _ = args;
    }
}

pub struct PccEdge {
    pub to: u32,
    pub args: Vec<PccOpnd>,
}

impl Drop for PccEdge {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccEdge { to: _, args } = self;
        let _ = args;
    }
}

pub enum PccTerm {
    Jump(PccEdge),
    Branch { cond: PccOpnd, t_edge: PccEdge, f_edge: PccEdge },
    Switch { scrut: PccOpnd, arms: Vec<(u64, PccEdge)>, default: PccEdge },
    Return(Vec<PccOpnd>),
}

impl Drop for PccTerm {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            PccTerm::Jump(e) => { let _ = e; }
            PccTerm::Branch { cond: _, t_edge, f_edge } => { let _ = (t_edge, f_edge); }
            PccTerm::Switch { scrut: _, arms, default } => { let _ = (arms, default); }
            PccTerm::Return(vs) => { let _ = vs; }
        }
    }
}

pub struct PccBlock {
    pub blk_id: u32,
    pub num_params: u32,
    pub body: Vec<PccInst>,
    pub term: PccTerm,
}

impl Drop for PccBlock {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccBlock { blk_id: _, num_params: _, body, term } = self;
        let _ = (body, term);
    }
}

pub struct PccWalkEntry {
    pub sym_op: PccOp,
    pub args: Vec<u32>,
    pub src_node: u32,
    pub dst_reg: u32,
}

impl Drop for PccWalkEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccWalkEntry { sym_op: _, args, src_node: _, dst_reg: _ } = self;
        let _ = args;
    }
}

/// Complete 4-stage PCC artifact for one natively compiled function.
pub struct PccFunArtifact {
    pub fn_name: String,
    pub fid: u64,
    pub arity: u32,
    pub ret_arity: u32,
    pub head_blks: Vec<u32>,
    pub topo_ranks: Vec<(u32, u32)>,
    pub site_masks: Vec<(u32, u32)>,
    pub sites: Vec<(u32, u32, u32)>,
    pub blocks: Vec<PccBlock>,
    pub walk: Vec<PccWalkEntry>,
    pub facts: Vec<(u32, u32, u32)>,
    pub blk_offsets: Vec<u32>,
    pub raw_words: Vec<u32>,
    pub blk_param_regs: Vec<(u32, Vec<u32>)>,
    pub blk_inst_regs: Vec<(u32, Vec<u32>)>,
    pub param_names: Vec<String>,
    pub ret_name: String,
    pub all_u64_sig: bool,
    pub req_expr_lean: String,
    pub ens_expr_lean: String,
    pub pre_u64_le_pairs: Vec<(u32, u32)>,
    pub kernel_eq_lean_const: String,
    pub is_slice_u32_sig: bool,
    pub has_loop: bool,
    pub kernel_prefix_lean_const: String,
    pub tactile_proof_meta: Option<TactileLoopProofMeta>,
    pub callees: Vec<(u64, u32, u32)>,
    pub externs: Vec<(u64, u32, u32)>,
    pub frame_bytes: u32,
    pub blk_param_is_slice: Vec<Vec<bool>>,
}

impl Drop for PccFunArtifact {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccFunArtifact {
            fn_name,
            fid: _,
            arity: _,
            ret_arity: _,
            head_blks,
            topo_ranks,
            site_masks,
            sites,
            blocks,
            walk,
            facts,
            blk_offsets,
            raw_words,
            blk_param_regs,
            blk_inst_regs,
            param_names,
            ret_name,
            all_u64_sig: _,
            req_expr_lean,
            ens_expr_lean,
            pre_u64_le_pairs,
            kernel_eq_lean_const,
            is_slice_u32_sig: _,
            has_loop: _,
            kernel_prefix_lean_const,
            tactile_proof_meta,
            callees,
            externs,
            frame_bytes: _,
            blk_param_is_slice,
        } = self;
        let _ = (
            fn_name,
            head_blks,
            topo_ranks,
            site_masks,
            sites,
            blocks,
            walk,
            facts,
            blk_offsets,
            raw_words,
            blk_param_regs,
            blk_inst_regs,
            param_names,
            ret_name,
            req_expr_lean,
            ens_expr_lean,
            pre_u64_le_pairs,
            kernel_eq_lean_const,
            kernel_prefix_lean_const,
            tactile_proof_meta,
            callees,
            externs,
            blk_param_is_slice,
        );
    }
}

// ---- Exact 512-Bit (16 x u32) Little-Endian BigNat Decimal Formatter --------------------------------

/// Formats a little-endian slice of up to 16 `u32` words (`sum_{k} words[k] * 2^(32*k)`)
/// as an exact unsigned decimal string (`Pcb.ByteMap.chunks16` 512-bit `Nat` literal).
pub fn push_words_chunk16_dec(out: &mut String, words: &[u32]) with Alloc {
    let mut limbs: Vec<u32> = Vec::with_capacity(words.len());
    for i in 0usize..words.len() {
        limbs.push(words[i]);
    }
    while limbs.len() > 0usize && limbs[limbs.len() - 1usize] == 0u32
        decreases limbs.len()
    {
        let _ = limbs.pop();
    }
    if limbs.len() == 0usize {
        out.push_str("0");
        return;
    }
    let mut digits: Vec<u8> = Vec::with_capacity(160usize);
    let mut fuel: usize = 512usize;
    while limbs.len() > 0usize && fuel > 0usize
        decreases fuel
    {
        fuel -= 1usize;
        let mut rem: u64 = 0u64;
        let mut idx: usize = limbs.len();
        while idx > 0usize
            decreases idx
        {
            idx -= 1usize;
            let cur: u64 = (rem << 32u32) | (limbs[idx] as u64);
            let q: u32 = u32::truncate(cur / 10u64);
            rem = cur % 10u64;
            limbs.update(idx, |slot| *slot = q);
        }
        digits.push(48u8 + u8::truncate(rem));
        while limbs.len() > 0usize && limbs[limbs.len() - 1usize] == 0u32
            decreases limbs.len()
        {
            let _ = limbs.pop();
        }
    }
    let mut rev: Vec<u8> = Vec::with_capacity(digits.len());
    let mut i = digits.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        rev.push(digits[i]);
    }
    if let Result::Ok(s) = String::from_utf8(rev) {
        out.push_str(s.as_str());
    }
}

fn push_hex32(out: &mut String, w: u32) with Alloc {
    let hex = b"0123456789abcdef";
    let mut buf: Vec<u8> = Vec::with_capacity(10usize);
    buf.push(48u8);
    buf.push(120u8);
    let mut shift: u32 = 28u32;
    for _ in 0usize..8usize {
        let nib = ((w >> shift) & 0xfu32) as usize;
        buf.push(hex[nib]);
        if shift >= 4u32 {
            shift -= 4u32;
        }
    }
    if let Result::Ok(s) = String::from_utf8(buf) {
        out.push_str(s.as_str());
    }
}

// ---- Balanced `Pcb.Tree` and 16-Way `Pcb.Radix` Serializers -----------------------------------------

fn emit_balanced_tree(out: &mut String, entries: &[(String, String)], lo: usize, hi: usize) with Alloc
    decreases hi - lo
{
    if lo >= hi {
        out.push_str("Pcb.Tree.leaf");
        return;
    }
    let mid = lo + (hi - lo) / 2usize;
    out.push_str("(Pcb.Tree.node ");
    emit_balanced_tree(out, entries, lo, mid);
    out.push_str(" ");
    out.push_str(entries[mid].0.as_str());
    out.push_str(" ");
    out.push_str(entries[mid].1.as_str());
    out.push_str(" ");
    emit_balanced_tree(out, entries, mid + 1usize, hi);
    out.push_str(")");
}

fn emit_radix_rec(
    out: &mut String,
    items: &[Option<String>],
    stride: usize,
    offset: usize,
    fuel: u32,
) with Alloc
    decreases fuel
{
    if fuel == 0u32 || offset >= items.len() {
        out.push_str("Pcb.Radix.empty");
        return;
    }
    let mut count: usize = 0usize;
    let mut max_k: usize = 0usize;
    let mut idx = offset;
    let mut k: usize = 0usize;
    while idx < items.len()
        decreases items.len() - idx
    {
        if items[idx].is_some() {
            count += 1usize;
            max_k = k;
        }
        if stride == 0usize || idx + stride <= idx {
            break;
        }
        idx += stride;
        k += 1usize;
    }
    if count == 0usize {
        out.push_str("Pcb.Radix.empty");
        return;
    }
    if max_k == 0usize {
        match &items[offset] {
            Option::Some(v) => {
                out.push_str("(Pcb.Radix.leaf (");
                out.push_str(v.as_str());
                out.push_str("))");
            }
            Option::None => out.push_str("Pcb.Radix.empty"),
        }
        return;
    }
    out.push_str("(Pcb.Radix.node ");
    push_u64_dec(out, count as u64);
    let next_stride = stride * 16usize;
    for r in 0usize..16usize {
        out.push_str(" ");
        let child_off = offset + r * stride;
        if child_off < items.len() {
            emit_radix_rec(out, items, next_stride, child_off, fuel - 1u32);
        } else {
            out.push_str("Pcb.Radix.empty");
        }
    }
    out.push_str(")");
}

/// Emits a 16-way `Pcb.Radix` literal for arbitrary-length sparse arrays (depth 0..6).
fn emit_radix_16(out: &mut String, items: &[Option<String>]) with Alloc {
    emit_radix_rec(out, items, 1usize, 0usize, 8u32);
}

fn push_i32_lean_int(out: &mut String, v: i32) with Alloc {
    if v < 0i32 {
        out.push_str("(.negSucc ");
        let mag: u64 = (-(v as i64) - 1i64).cast_unsigned();
        push_u64_dec(out, mag);
        out.push_str(")");
    } else {
        out.push_str("(.ofNat ");
        let mag: u64 = (v as i64).cast_unsigned();
        push_u64_dec(out, mag);
        out.push_str(")");
    }
}

fn width_bits_to_lean_w(bits: u8) -> &'static str {
    if bits == 8u8 {
        ".W8"
    } else if bits == 16u8 {
        ".W16"
    } else if bits == 32u8 {
        ".W32"
    } else {
        ".W64"
    }
}

fn pcc_op_is_frame(op: PccOp) -> bool {
    match op {
        PccOp::FrameSave(_, _) | PccOp::FrameRestore(_, _) | PccOp::FrameAdj(_) => true,
        _ => false,
    }
}

fn push_pcc_op_core(out: &mut String, op: PccOp) with Alloc {
    match op {
        PccOp::WrapAdd => out.push_str("opCoreAdd"),
        PccOp::WrapSub => out.push_str("opCoreSub"),
        PccOp::WrapMul => out.push_str("opCoreMul"),
        PccOp::WrapDiv => out.push_str("opCoreDiv"),
        PccOp::WrapRem => out.push_str("opCoreRem"),
        PccOp::WrapAnd => out.push_str("opCoreAnd"),
        PccOp::WrapOr | PccOp::MovConst(_) | PccOp::MovReg | PccOp::Nop => out.push_str("opCoreOr"),
        PccOp::WrapXor => out.push_str("opCoreXor"),
        PccOp::WrapShl => out.push_str("opCoreShl"),
        PccOp::WrapShr => out.push_str("opCoreShr"),
        PccOp::ChkAdd => out.push_str("opCoreChkAdd"),
        PccOp::ChkSub => out.push_str("opCoreChkSub"),
        PccOp::ChkShl => out.push_str("opCoreChkShl"),
        PccOp::ChkShr => out.push_str("opCoreChkShr"),
        PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => out.push_str("opCoreIndex"),
        PccOp::SliceCopy | PccOp::Select => out.push_str("opCoreSelect"),
        PccOp::CmpEq => out.push_str("opCoreCmpEq"),
        PccOp::CmpNe => out.push_str("opCoreCmpNe"),
        PccOp::CmpLt => out.push_str("opCoreCmpLt"),
        PccOp::CmpLe => out.push_str("opCoreCmpLe"),
        PccOp::AddLsr1 => out.push_str("opCoreAddLsr1"),
        PccOp::AddLsl1 => out.push_str("opCoreAddLsl1"),
        PccOp::Clz64 => out.push_str("opCoreClz64"),
        PccOp::Widen => out.push_str("opCoreWiden"),
        PccOp::Trunc => out.push_str("opCoreTrunc"),
        PccOp::LoadMem(ty) => {
            out.push_str("{ op := .Load ");
            push_u64_dec(out, ty as u64);
            out.push_str(", tag := .PtrLoad }");
        }
        PccOp::StoreMem(ty) => {
            out.push_str("{ op := .Store ");
            push_u64_dec(out, ty as u64);
            out.push_str(", tag := .PtrStore }");
        }
        PccOp::LdrPhys(_, _, _) | PccOp::FrameRestore(_, _) => out.push_str("opCoreOr"),
        PccOp::StrPhys(_, _, _) | PccOp::FrameSave(_, _) | PccOp::FrameAdj(_) => out.push_str("opCoreOr"),
        PccOp::CallDirect(_) | PccOp::CallExtern(_) => out.push_str("opCoreOr"),
    }
}

fn push_pcc_op_mir(out: &mut String, op: PccOp) with Alloc {
    match op {
        PccOp::WrapAdd | PccOp::ChkAdd => out.push_str("opMirAdd"),
        PccOp::WrapSub | PccOp::ChkSub => out.push_str("opMirSub"),
        PccOp::WrapMul => out.push_str("opMirMul"),
        PccOp::WrapDiv => out.push_str("opMirDiv"),
        PccOp::WrapRem => out.push_str("opMirRem"),
        PccOp::WrapAnd => out.push_str("opMirAnd"),
        PccOp::WrapOr | PccOp::MovConst(_) | PccOp::MovReg | PccOp::Nop => out.push_str("opMirOr"),
        PccOp::WrapXor => out.push_str("opMirXor"),
        PccOp::WrapShl | PccOp::ChkShl => out.push_str("opMirShl"),
        PccOp::WrapShr | PccOp::ChkShr => out.push_str("opMirShr"),
        PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => out.push_str("opMirIndexU"),
        PccOp::SliceCopy | PccOp::Select => out.push_str("opMirSelect"),
        PccOp::CmpEq => out.push_str("opMirCmpEq"),
        PccOp::CmpNe => out.push_str("opMirCmpNe"),
        PccOp::CmpLt => out.push_str("opMirCmpLt"),
        PccOp::CmpLe => out.push_str("opMirCmpLe"),
        PccOp::AddLsr1 => out.push_str("opMirAddLsr1"),
        PccOp::AddLsl1 => out.push_str("opMirAddLsl1"),
        PccOp::Clz64 => out.push_str("opMirClz64"),
        PccOp::Widen => out.push_str("opMirWiden"),
        PccOp::Trunc => out.push_str("opMirTrunc"),
        PccOp::LoadMem(ty) => {
            out.push_str("(.Load ");
            push_u64_dec(out, ty as u64);
            out.push_str(")");
        }
        PccOp::StoreMem(ty) => {
            out.push_str("(.Store ");
            push_u64_dec(out, ty as u64);
            out.push_str(")");
        }
        PccOp::LdrPhys(_, _, _) | PccOp::FrameRestore(_, _) => out.push_str("opMirOr"),
        PccOp::StrPhys(_, _, _) | PccOp::FrameSave(_, _) | PccOp::FrameAdj(_) => out.push_str("opMirOr"),
        PccOp::CallDirect(_) | PccOp::CallExtern(_) => out.push_str("opMirOr"),
    }
}

fn push_pcc_op_phys(out: &mut String, op: PccOp) with Alloc {
    match op {
        PccOp::WrapAdd | PccOp::ChkAdd => out.push_str("opPhysAdd"),
        PccOp::WrapSub | PccOp::ChkSub => out.push_str("opPhysSub"),
        PccOp::WrapMul => out.push_str("opPhysMul"),
        PccOp::WrapDiv => out.push_str("opPhysDiv"),
        PccOp::WrapRem => out.push_str("opPhysRem"),
        PccOp::WrapAnd => out.push_str("opPhysAnd"),
        PccOp::WrapOr | PccOp::MovConst(_) | PccOp::MovReg | PccOp::Nop => out.push_str("opPhysOr"),
        PccOp::WrapXor => out.push_str("opPhysXor"),
        PccOp::WrapShl | PccOp::ChkShl => out.push_str("opPhysShl"),
        PccOp::WrapShr | PccOp::ChkShr => out.push_str("opPhysShr"),
        PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => out.push_str("opPhysIndexU"),
        PccOp::SliceCopy | PccOp::Select => out.push_str("opPhysSelect"),
        PccOp::CmpEq => out.push_str("opPhysCmpEq"),
        PccOp::CmpNe => out.push_str("opPhysCmpNe"),
        PccOp::CmpLt => out.push_str("opPhysCmpLt"),
        PccOp::CmpLe => out.push_str("opPhysCmpLe"),
        PccOp::AddLsr1 => out.push_str("opPhysAddLsr1"),
        PccOp::AddLsl1 => out.push_str("opPhysAddLsl1"),
        PccOp::Clz64 => out.push_str("opPhysClz64"),
        PccOp::Widen => out.push_str("opPhysWiden"),
        PccOp::Trunc => out.push_str("opPhysTrunc"),
        PccOp::LoadMem(ty) => {
            out.push_str("(.Sel (.Mir (.Load ");
            push_u64_dec(out, ty as u64);
            out.push_str(")))");
        }
        PccOp::StoreMem(ty) => {
            out.push_str("(.Sel (.Mir (.Store ");
            push_u64_dec(out, ty as u64);
            out.push_str(")))");
        }
        PccOp::FrameSave(reg, off) => {
            out.push_str("(.FrameSave ");
            push_u64_dec(out, reg as u64);
            out.push_str(" ");
            push_i32_lean_int(out, off);
            out.push_str(")");
        }
        PccOp::FrameRestore(reg, off) => {
            out.push_str("(.FrameRestore ");
            push_u64_dec(out, reg as u64);
            out.push_str(" ");
            push_i32_lean_int(out, off);
            out.push_str(")");
        }
        PccOp::FrameAdj(delta) => {
            out.push_str("(.FrameAdj ");
            push_i32_lean_int(out, delta);
            out.push_str(")");
        }
        PccOp::LdrPhys(bits, base_reg, off) => {
            out.push_str("(.LdrPhys ");
            out.push_str(width_bits_to_lean_w(bits));
            out.push_str(" ");
            push_u64_dec(out, base_reg as u64);
            out.push_str(" (.ofNat ");
            push_u64_dec(out, off as u64);
            out.push_str("))");
        }
        PccOp::StrPhys(bits, base_reg, off) => {
            out.push_str("(.StrPhys ");
            out.push_str(width_bits_to_lean_w(bits));
            out.push_str(" ");
            push_u64_dec(out, base_reg as u64);
            out.push_str(" (.ofNat ");
            push_u64_dec(out, off as u64);
            out.push_str("))");
        }
        PccOp::CallDirect(_) | PccOp::CallExtern(_) => out.push_str("opPhysOr"),
    }
}

fn push_pcc_op_sym(out: &mut String, op: PccOp) with Alloc {
    match op {
        PccOp::WrapAdd | PccOp::ChkAdd => out.push_str("symAdd"),
        PccOp::WrapSub | PccOp::ChkSub => out.push_str("symSub"),
        PccOp::WrapMul => out.push_str("symMul"),
        PccOp::WrapDiv => out.push_str("symDiv"),
        PccOp::WrapRem => out.push_str("symRem"),
        PccOp::WrapAnd => out.push_str("symAnd"),
        PccOp::WrapOr | PccOp::MovConst(_) | PccOp::MovReg | PccOp::Nop => out.push_str("symOr"),
        PccOp::WrapXor => out.push_str("symXor"),
        PccOp::WrapShl | PccOp::ChkShl => out.push_str("symShl"),
        PccOp::WrapShr | PccOp::ChkShr => out.push_str("symShr"),
        PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => out.push_str("symIndexU"),
        PccOp::SliceCopy | PccOp::Select => out.push_str("symSelect"),
        PccOp::CmpEq => out.push_str("symCmpEq"),
        PccOp::CmpNe => out.push_str("symCmpNe"),
        PccOp::CmpLt => out.push_str("symCmpLt"),
        PccOp::CmpLe => out.push_str("symCmpLe"),
        PccOp::AddLsr1 => out.push_str("symAddLsr1"),
        PccOp::AddLsl1 => out.push_str("symAddLsl1"),
        PccOp::Clz64 => out.push_str("symClz64"),
        PccOp::Widen => out.push_str("symWiden"),
        PccOp::Trunc => out.push_str("symTrunc"),
        PccOp::LoadMem(ty) => {
            out.push_str("(.Load ");
            push_u64_dec(out, ty as u64);
            out.push_str(")");
        }
        PccOp::StoreMem(ty) => {
            out.push_str("(.Store ");
            push_u64_dec(out, ty as u64);
            out.push_str(")");
        }
        PccOp::LdrPhys(_, _, _) | PccOp::FrameRestore(_, _) => out.push_str("symOr"),
        PccOp::StrPhys(_, _, _) | PccOp::FrameSave(_, _) | PccOp::FrameAdj(_) => out.push_str("symOr"),
        PccOp::CallDirect(_) | PccOp::CallExtern(_) => out.push_str("symOr"),
    }
}

fn emit_opnd(out: &mut String, o: PccOpnd, dialect_tag: u8) with Alloc {
    match o {
        PccOpnd::Param(k) => {
            out.push_str(".Param ");
            push_u64_dec(out, k as u64);
        }
        PccOpnd::Res(k) => {
            out.push_str(".Res ");
            push_u64_dec(out, k as u64);
        }
        PccOpnd::Lit0 => {
            if dialect_tag == 0u8 { out.push_str("litCore0"); }
            else if dialect_tag == 1u8 { out.push_str("litMir0"); }
            else { out.push_str("litPhys0"); }
        }
        PccOpnd::Lit1 => {
            if dialect_tag == 0u8 { out.push_str("litCore1"); }
            else if dialect_tag == 1u8 { out.push_str("litMir1"); }
            else { out.push_str("litPhys1"); }
        }
        PccOpnd::LitU64(v) => {
            if dialect_tag == 1u8 {
                out.push_str("(.Lit (.Word64 .W64 ");
            } else {
                out.push_str("(.Lit (.Word .W64 ");
            }
            push_u64_dec(out, v);
            out.push_str("))");
        }
        PccOpnd::LitBool(b) => {
            if b {
                if dialect_tag == 0u8 { out.push_str("litCoreTrue"); }
                else if dialect_tag == 1u8 { out.push_str("litMirTrue"); }
                else { out.push_str("litPhysTrue"); }
            } else {
                out.push_str("(.Lit (.Bool false))");
            }
        }
    }
}

fn emit_opnd_list(out: &mut String, os: &[PccOpnd], dialect_tag: u8) with Alloc {
    out.push_str("[");
    for i in 0usize..os.len() {
        if i > 0usize { out.push_str(", "); }
        emit_opnd(out, os[i], dialect_tag);
    }
    out.push_str("]");
}

fn emit_edge(out: &mut String, e: &PccEdge, dialect_tag: u8) with Alloc {
    out.push_str("{ to := ");
    push_u64_dec(out, e.to as u64);
    out.push_str(", args := ");
    emit_opnd_list(out, e.args.as_slice(), dialect_tag);
    out.push_str(" }");
}

fn pcc_op_is_cmp(op: PccOp) -> bool {
    match op {
        PccOp::CmpEq | PccOp::CmpNe | PccOp::CmpLt | PccOp::CmpLe => true,
        _ => false,
    }
}

/// Serializes one `PccBlock` for stage: `0=CoreSrc`, `1=CoreInst`, `2=Mir`, `3=Phys`.
fn format_block_stage(
    blk: &PccBlock,
    stage: u8,
    param_is_slice: &[bool],
) -> String with Alloc {
    let mut s = String::new();
    let dtag: u8 = if stage <= 1u8 { 0u8 } else if stage == 2u8 { 1u8 } else { 2u8 };
    s.push_str("{\n    params := [");
    for p in 0u32..blk.num_params {
        if p > 0u32 { s.push_str(", "); }
        let is_sl = (p as usize) < param_is_slice.len() && param_is_slice[p as usize];
        if stage <= 1u8 {
            if is_sl { s.push_str("7"); } else { s.push_str("0"); }
        } else {
            if is_sl { s.push_str(".Slice"); } else { s.push_str(".Word .W64"); }
        }
    }
    s.push_str("],\n    body := [");
    let mut emitted_count: usize = 0usize;
    for i in 0usize..blk.body.len() {
        let inst = &blk.body[i];
        if stage <= 2u8 && pcc_op_is_frame(inst.mir_op) {
            continue;
        }
        if emitted_count > 0usize {
            if (emitted_count & 63usize) == 0usize {
                s.push_str("] ++\n      [");
            } else {
                s.push_str(",\n      ");
            }
        } else {
            s.push_str("\n      ");
        }
        emitted_count += 1usize;
        let eff_op = if stage <= 1u8 { inst.src_op } else { inst.mir_op };
        match eff_op {
            PccOp::SliceCopy => {
                s.push_str("(.Op ");
                if stage <= 1u8 { s.push_str("opCoreSelect"); }
                else if stage == 2u8 { s.push_str("opMirSelect"); }
                else { s.push_str("opPhysSelect"); }
                s.push_str(" [");
                emit_opnd(&mut s, PccOpnd::LitBool(true), dtag);
                s.push_str(", ");
                let src_a = if inst.args.len() > 0usize { inst.args[0usize] } else { PccOpnd::Param(0u32) };
                emit_opnd(&mut s, src_a, dtag);
                s.push_str(", ");
                emit_opnd(&mut s, src_a, dtag);
                s.push_str("]");
                if stage <= 1u8 { s.push_str(", tyC7)"); } else { s.push_str(", tyMSlice)"); }
            }
            _ => {
                s.push_str("(.Op ");
                if stage <= 1u8 {
                    push_pcc_op_core(&mut s, inst.src_op);
                } else if stage == 2u8 {
                    push_pcc_op_mir(&mut s, inst.mir_op);
                } else {
                    push_pcc_op_phys(&mut s, inst.mir_op);
                }
                s.push_str(" ");
                emit_opnd_list(&mut s, inst.args.as_slice(), dtag);
                if stage <= 1u8 {
                    if pcc_op_is_cmp(inst.src_op) { s.push_str(", tyC1)"); }
                    else if inst.src_op == PccOp::Index32 || inst.src_op == PccOp::IndexU32 || inst.src_op == PccOp::Trunc || inst.src_op == PccOp::LoadMem(6u32) { s.push_str(", tyC6)"); }
                    else if inst.src_op == PccOp::LoadMem(8u32) { s.push_str(", tyC8)"); }
                    else { s.push_str(", tyC0)"); }
                } else {
                    if pcc_op_is_cmp(inst.mir_op) { s.push_str(", tyMBool)"); }
                    else if inst.mir_op == PccOp::Index32 || inst.mir_op == PccOp::IndexU32 || inst.mir_op == PccOp::Trunc || inst.mir_op == PccOp::LoadMem(6u32) { s.push_str(", tyM32)"); }
                    else if inst.mir_op == PccOp::LoadMem(8u32) { s.push_str(", tyM8)"); }
                    else { s.push_str(", tyM1)"); }
                }
            }
        }
    }
    s.push_str("],\n    term := ");
    match &blk.term {
        PccTerm::Jump(e) => {
            s.push_str(".Jump ");
            emit_edge(&mut s, e, dtag);
        }
        PccTerm::Branch { cond, t_edge, f_edge } => {
            s.push_str(".Branch (");
            emit_opnd(&mut s, *cond, dtag);
            s.push_str(") ");
            emit_edge(&mut s, t_edge, dtag);
            s.push_str(" ");
            emit_edge(&mut s, f_edge, dtag);
        }
        PccTerm::Switch { scrut, arms, default } => {
            s.push_str(".Switch (");
            emit_opnd(&mut s, *scrut, dtag);
            s.push_str(") ");
            let mut arm_entries: Vec<(String, String)> = Vec::with_capacity(arms.len());
            for ai in 0usize..arms.len() {
                let mut ks = String::new();
                push_u64_dec(&mut ks, arms[ai].0);
                let mut vs = String::new();
                emit_edge(&mut vs, &arms[ai].1, dtag);
                arm_entries.push((ks, vs));
            }
            emit_balanced_tree(&mut s, arm_entries.as_slice(), 0usize, arm_entries.len());
            s.push_str(" ");
            emit_edge(&mut s, default, dtag);
        }
        PccTerm::Return(vs) => {
            s.push_str(".Return ");
            emit_opnd_list(&mut s, vs.as_slice(), dtag);
        }
    }
    s.push_str("\n  }");
    s
}

// ---- `#[kernel("...")]` Lean Type & Import Helpers (Zero Hardcoded Names) ---------------------------

fn tl_ty_to_lean_ty(ty: &str) -> String with Alloc {
    if ty == "u64" {
        String::from_str("UInt64")
    } else if ty == "usize" || ty == "Nat" {
        String::from_str("Nat")
    } else if ty == "u32" {
        String::from_str("UInt32")
    } else if ty == "u16" {
        String::from_str("UInt16")
    } else if ty == "u8" {
        String::from_str("UInt8")
    } else if ty == "i64" || ty == "isize" {
        String::from_str("Int64")
    } else if ty == "i32" {
        String::from_str("Int32")
    } else if ty == "bool" {
        String::from_str("Bool")
    } else if ty == "()" {
        String::from_str("Unit")
    } else if ty == "&[u32]" {
        String::from_str("List UInt32")
    } else if ty == "&[u64]" {
        String::from_str("List UInt64")
    } else if ty == "&[u8]" {
        String::from_str("List UInt8")
    } else {
        String::from_str(ty)
    }
}

fn is_builtin_lean_ns(ns: &str) -> bool {
    ns == "Nat" || ns == "Int" || ns == "Bool" || ns == "UInt64" || ns == "UInt32"
        || ns == "UInt16" || ns == "UInt8" || ns == "Int64" || ns == "Int32"
        || ns == "String" || ns == "List" || ns == "Pcb" || ns == "Machine"
        || ns == "Init" || ns == "Prop" || ns == "Eq" || ns == "True" || ns == "False"
}

fn lean_module_prefix_opt(lean_name: &str) -> Option<String> with Alloc {
    let bs = lean_name.as_bytes();
    let mut last_dot: Option<usize> = Option::None;
    for i in 0usize..bs.len() {
        if bs[i] == b'.' {
            last_dot = Option::Some(i);
        }
    }
    let Option::Some(di) = last_dot else { return Option::None; };
    if di == 0usize { return Option::None; }
    let mut buf: Vec<u8> = Vec::with_capacity(di);
    buf.extend_from_slice(bs.sub_slice(0usize, di));
    match String::from_utf8(buf) {
        Result::Ok(m) => {
            if is_builtin_lean_ns(m.as_str()) { Option::None } else { Option::Some(m) }
        }
        Result::Err(_) => Option::None,
    }
}

// ---- Self-Contained Lean 4.35 Preamble (`import machine.lean.MachineA64`) ---------------------------

fn push_pcc_preamble(out: &mut String, kbinds: &[KernelFnBinding]) with Alloc {
    out.push_str("-- Auto-generated directly by the compiled Tactile `t8_pcc` (`compiler/driver/pcc_emit.tl`).\n");
    out.push_str("import machine.lean.MachineA64\n");
    // Emit `import <Mod>` for every unique external Lean module referenced by `#[kernel("...")]`!
    let mut imported_mods: Vec<String> = Vec::new();
    for ki in 0usize..kbinds.len() {
        if let Option::Some(m) = lean_module_prefix_opt(kbinds[ki].lean_name.as_str()) {
            let mut seen = false;
            for j in 0usize..imported_mods.len() {
                if imported_mods[j].as_str() == m.as_str() {
                    seen = true;
                    break;
                }
            }
            if !seen {
                out.push_str("import ");
                out.push_str(m.as_str());
                out.push_str("\n");
                imported_mods.push(m);
            }
        }
    }
    out.push_str("open Pcb Machine\n");
    out.push_str("set_option maxRecDepth 200000\n");
    out.push_str("set_option maxHeartbeats 0\n");
    out.push_str("set_option linter.unusedSimpArgs false\n");
    out.push_str("set_option linter.unusedVariables false\n");
    out.push_str("set_option autoImplicit false\n");
    out.push_str("noncomputable section\n\n");

    // Verify every `#[kernel("...")]` declaration's exact Lean 4 signature (rejects forged signatures!).
    for ki in 0usize..kbinds.len() {
        let kb = &kbinds[ki];
        out.push_str("example : ");
        for pi in 0usize..kb.param_tys.len() {
            let lt = tl_ty_to_lean_ty(kb.param_tys[pi].as_str());
            out.push_str(lt.as_str());
            out.push_str(" → ");
        }
        let rlt = tl_ty_to_lean_ty(kb.ret_ty.as_str());
        out.push_str(rlt.as_str());
        out.push_str(" := _root_.");
        out.push_str(kb.lean_name.as_str());
        out.push_str("\n");
    }
    if kbinds.len() > 0usize {
        out.push_str("\n");
    }

    out.push_str("def cOracle : Pcb.Oracle := Machine.a64EmptyOracle\n");
    out.push_str("@[inline] def cw (op : Pcb.SymOp) (a : List Nat) (n r : Nat) : Pcb.WalkEntry := { op := op, args := a, loc := { srcNode := n, placement := .Reg r }, rule := none }\n\n");
    out.push_str("def cExts : Pcb.Exts := ⟨fun k args =>\n");
    out.push_str("  match Pcb.OpKey.beq k ⟨2⟩ with\n");
    out.push_str("  | true =>\n");
    out.push_str("    match args with\n");
    out.push_str("    | [.Word .W64 lo, .Word .W64 diff] =>\n");
    out.push_str("      some [.Word .W64 (Nat.mod (Nat.add lo (Nat.shiftRight diff 1)) W.W64.modulus)]\n");
    out.push_str("    | _ => none\n");
    out.push_str("  | false =>\n");
    out.push_str("    match Pcb.OpKey.beq k ⟨3⟩ with\n");
    out.push_str("    | true =>\n");
    out.push_str("      match args with\n");
    out.push_str("      | [.Word .W64 x, .Word .W64 sh] =>\n");
    out.push_str("        some [.Word .W64 (Nat.mod (Nat.shiftLeft x sh) W.W64.modulus)]\n");
    out.push_str("      | _ => none\n");
    out.push_str("    | false =>\n");
    out.push_str("      match Pcb.OpKey.beq k ⟨4⟩ with\n");
    out.push_str("      | true =>\n");
    out.push_str("        match args with\n");
    out.push_str("        | [.Word .W64 x, .Word .W64 sh] =>\n");
    out.push_str("          some [.Word .W64 (Nat.mod (Nat.shiftRight x sh) W.W64.modulus)]\n");
    out.push_str("        | _ => none\n");
    out.push_str("      | false =>\n");
    out.push_str("        match Pcb.OpKey.beq k ⟨5⟩ with\n");
    out.push_str("        | true =>\n");
    out.push_str("          match args with\n");
    out.push_str("          | [.Word .W64 x] =>\n");
    out.push_str("            some [.Word .W64 (Machine.k_clz_nat .W64 x)]\n");
    out.push_str("          | _ => none\n");
    out.push_str("        | false =>\n");
    out.push_str("          match Pcb.OpKey.beq k ⟨6⟩ with\n");
    out.push_str("          | true =>\n");
    out.push_str("            match args with\n");
    out.push_str("            | [.Word .W64 a, .Word .W64 b] =>\n");
    out.push_str("              some [.Word .W64 (Nat.mod (Nat.add a (Nat.shiftLeft b 1)) W.W64.modulus)]\n");
    out.push_str("            | _ => none\n");
    out.push_str("          | false => none⟩\n\n");
    out.push_str("def cSpecExts : Pcb.Tree Pcb.OpKey Pcb.ExtRef :=\n");
    out.push_str("  Pcb.Tree.node (Pcb.Tree.node (Pcb.Tree.node .leaf ⟨2⟩ ⟨2⟩ .leaf) ⟨3⟩ ⟨3⟩ .leaf) ⟨4⟩ ⟨4⟩ (Pcb.Tree.node (Pcb.Tree.node .leaf ⟨5⟩ ⟨5⟩ .leaf) ⟨6⟩ ⟨6⟩ .leaf)\n\n");
    out.push_str("abbrev CCoreD := Pcb.CoreD cOracle cExts\n");
    out.push_str("abbrev CMirD := Machine.MirD cOracle cExts\n");
    out.push_str("abbrev CA64D := Machine.A64PhysD cOracle cExts\n");
    out.push_str("abbrev CBytesD := Pcb.BytesD (Machine.a64Isa cOracle cExts)\n\n");
    out.push_str("def cEmptyHead : Pcb.HeadSpec := { inv := [], framed := [], decreases := none }\n\n");

    // General precondition & symbolic evaluation support lemmas (strict `{propext, Quot.sound}`).
    out.push_str("def cMkW64ParamClause (k : Nat) : Pcb.Clause :=\n");
    out.push_str("  { name := none, span := { file := 0, lo := 0, hi := 0 },\n");
    out.push_str("    expr := .Op (.WordOp (.Cmp .Eq .U .W64)) (.cons (.Val (.Param k)) (.cons (.Val (.Param k)) .nil)) }\n\n");
    out.push_str("def cMkU64LeClause (i j : Nat) : Pcb.Clause :=\n");
    out.push_str("  { name := none, span := { file := 0, lo := 0, hi := 0 },\n");
    out.push_str("    expr := .Op (.WordOp (.Cmp .Le .U .W64)) (.cons (.Val (.Param i)) (.cons (.Val (.Param j)) .nil)) }\n\n");
    out.push_str("private theorem cEvalPreExpr_param {args : Pcb.Radix Pcb.Val} {n k : Nat} {v : Pcb.Val}\n");
    out.push_str("    (hLt : k < n) (hGet : args.get k = some v) :\n");
    out.push_str("    Pcb.evalPreExpr args n (.Val (.Param k)) = some (Pcb.valToSpecVal v) := by\n");
    out.push_str("  unfold Pcb.evalPreExpr\n  simp only [Pcb.natBlt_eq_true.mpr hLt, ↓reduceIte, hGet]\n\n");
    out.push_str("theorem cMkW64ParamClause_of_w64 {args : Pcb.Radix Pcb.Val} {n k v : Nat}\n");
    out.push_str("    (hLt : k < n) (hGet : args.get k = some (.Word .W64 v)) :\n");
    out.push_str("    Pcb.evalPreExpr args n (cMkW64ParamClause k).expr = some (.prop true) := by\n");
    out.push_str("  unfold cMkW64ParamClause; dsimp only; unfold Pcb.evalPreExpr\n");
    out.push_str("  simp only [Pcb.evalPreExprs, cEvalPreExpr_param hLt hGet, Pcb.valToSpecVal,\n");
    out.push_str("    Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp, Pcb.evalCmp, W.beq, Nat.beq_refl,\n");
    out.push_str("    Bool.and_self, ↓reduceIte]\n\n");
    out.push_str("theorem cMkU64LeClause_of_le {args : Pcb.Radix Pcb.Val} {n i j vi vj : Nat}\n");
    out.push_str("    (hLtI : i < n) (hLtJ : j < n)\n");
    out.push_str("    (hGetI : args.get i = some (.Word .W64 vi))\n");
    out.push_str("    (hGetJ : args.get j = some (.Word .W64 vj))\n");
    out.push_str("    (hLe : vi % W.W64.modulus ≤ vj % W.W64.modulus) :\n");
    out.push_str("    Pcb.evalPreExpr args n (cMkU64LeClause i j).expr = some (.prop true) := by\n");
    out.push_str("  unfold cMkU64LeClause; dsimp only; unfold Pcb.evalPreExpr\n");
    out.push_str("  simp only [Pcb.evalPreExprs, cEvalPreExpr_param hLtI hGetI, cEvalPreExpr_param hLtJ hGetJ,\n");
    out.push_str("    Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp, Pcb.evalCmp,\n");
    out.push_str("    W.beq, Bool.and_self, ↓reduceIte, Nat.mod_mod, Nat.ble_eq.mpr hLe]\n\n");
    out.push_str("theorem cMkW64ParamClause_elim {args : Pcb.Radix Pcb.Val} {n k : Nat}\n");
    out.push_str("    (hLt : k < n)\n");
    out.push_str("    (h : Pcb.evalPreExpr args n (cMkW64ParamClause k).expr = some (.prop true)) :\n");
    out.push_str("    ∃ v : Nat, args.get k = some (.Word .W64 v) := by\n");
    out.push_str("  unfold cMkW64ParamClause at h; dsimp only at h; unfold Pcb.evalPreExpr at h\n");
    out.push_str("  simp only [Pcb.evalPreExprs] at h\n");
    out.push_str("  cases hG : args.get k with\n");
    out.push_str("  | none =>\n");
    out.push_str("    have hP : Pcb.evalPreExpr args n (.Val (.Param k)) = none := by\n");
    out.push_str("      unfold Pcb.evalPreExpr; simp only [Pcb.natBlt_eq_true.mpr hLt, ↓reduceIte, hG]\n");
    out.push_str("    rw [hP] at h; nomatch h\n");
    out.push_str("  | some val =>\n");
    out.push_str("    rw [cEvalPreExpr_param hLt hG] at h\n");
    out.push_str("    cases val with\n");
    out.push_str("    | Word w v =>\n");
    out.push_str("      cases w with\n");
    out.push_str("      | W64 => exact ⟨v, rfl⟩\n");
    out.push_str("      | W8 | W16 | W32 => simp [Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp, W.beq] at h\n");
    out.push_str("    | Unit | Bool _ | Ptr _ | Agg _ _ | Arr _ | Fn _ | Tok _ =>\n");
    out.push_str("      simp [Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp] at h\n\n");
    out.push_str("theorem cNat_lor_zero (n : Nat) : Nat.lor n 0 = n := Nat.or_zero n\n");
    out.push_str("theorem cUInt64_ofNat_toNat (n : Nat) : (UInt64.ofNat n).toNat = n % W.W64.modulus := rfl\n");
    out.push_str("theorem cUInt64_toNat_mod (x : UInt64) : x.toNat % W.W64.modulus = x.toNat :=\n");
    out.push_str("  Nat.mod_eq_of_lt x.toBitVec.isLt\n");
    out.push_str("theorem cNat_ble_false_gt {a b : Nat} (h : Nat.ble a b = false) : b < a := by\n");
    out.push_str("  cases Nat.lt_or_ge b a with | inl hlt => exact hlt | inr hge => rw [Nat.ble_eq.mpr hge] at h; nomatch h\n");
    out.push_str("theorem cNat_ble_true_iff (a b : Nat) : (Nat.ble a b = true) ↔ a ≤ b := Iff.of_eq Nat.ble_eq\n");
    out.push_str("theorem cNat_ble_false_iff (a b : Nat) : (Nat.ble a b = false) ↔ b < a :=\n");
    out.push_str("  ⟨cNat_ble_false_gt, fun h => by cases hb : Nat.ble a b with | false => rfl | true => exact False.elim (Nat.not_le_of_gt h (Nat.ble_eq.mp hb))⟩\n");
    out.push_str("theorem cUInt64_mod_le_of_le {a b : UInt64} (h : a ≤ b) :\n");
    out.push_str("    a.toNat % W.W64.modulus ≤ b.toNat % W.W64.modulus :=\n");
    out.push_str("  @Eq.ndrec Nat b.toNat (fun k => a.toNat % W.W64.modulus ≤ k)\n");
    out.push_str("    (@Eq.ndrec Nat a.toNat (fun j => j ≤ b.toNat) h (a.toNat % W.W64.modulus) (Eq.symm (cUInt64_toNat_mod a)))\n");
    out.push_str("    (b.toNat % W.W64.modulus) (Eq.symm (cUInt64_toNat_mod b))\n");
    out.push_str("theorem cUInt64_ble_of_lt {a b : UInt64} (h : a < b) :\n");
    out.push_str("    Nat.ble (b.toNat % W.W64.modulus) (a.toNat % W.W64.modulus) = false :=\n");
    out.push_str("  (cNat_ble_false_iff _ _).mpr\n");
    out.push_str("    (@Eq.ndrec Nat b.toNat (fun k => a.toNat % W.W64.modulus < k)\n");
    out.push_str("      (@Eq.ndrec Nat a.toNat (fun j => j < b.toNat) h (a.toNat % W.W64.modulus) (Eq.symm (cUInt64_toNat_mod a)))\n");
    out.push_str("      (b.toNat % W.W64.modulus) (Eq.symm (cUInt64_toNat_mod b)))\n");
    out.push_str("theorem cUInt64_ble_of_not_lt {a b : UInt64} (h : ¬ a < b) :\n");
    out.push_str("    Nat.ble (b.toNat % W.W64.modulus) (a.toNat % W.W64.modulus) = true :=\n");
    out.push_str("  (cNat_ble_true_iff _ _).mpr\n");
    out.push_str("    (@Eq.ndrec Nat a.toNat (fun k => b.toNat % W.W64.modulus ≤ k)\n");
    out.push_str("      (@Eq.ndrec Nat b.toNat (fun j => j ≤ a.toNat) (Nat.le_of_not_lt h) (b.toNat % W.W64.modulus) (Eq.symm (cUInt64_toNat_mod b)))\n");
    out.push_str("      (a.toNat % W.W64.modulus) (Eq.symm (cUInt64_toNat_mod a)))\n");
    out.push_str("theorem cUInt64_nat_eq_lor (u : UInt64) :\n");
    out.push_str("    Nat.lor (u.toNat % W.W64.modulus) 0 = u.toNat :=\n");
    out.push_str("  Eq.trans (cNat_lor_zero _) (cUInt64_toNat_mod u)\n");
    out.push_str("def cMkSliceLenClause (arrIdx lenIdx : Nat) : Pcb.Clause :=\n");
    out.push_str("  { name := none, span := { file := 0, lo := 0, hi := 0 },\n");
    out.push_str("    expr := .Op (.WordOp (.Cmp .Eq .U .W64))\n");
    out.push_str("      (.cons (.Op (.WordOp .Len) (.cons (.Val (.Param arrIdx)) .nil))\n");
    out.push_str("             (.cons (.Val (.Param lenIdx)) .nil)) }\n");
    out.push_str("theorem cMkSliceLenClause_of_slice (xs : List UInt32) :\n");
    out.push_str("    Pcb.evalPreClauses [cMkSliceLenClause 0 1] [Machine.sliceU32ToVal xs, .Word .W64 xs.length] [] := by\n");
    out.push_str("  unfold Pcb.evalPreClauses Pcb.evalPreClausesAux cMkSliceLenClause\n");
    out.push_str("  refine ⟨?_, trivial⟩\n");
    out.push_str("  have hP0 := cEvalPreExpr_param (args := Pcb.Radix.ofList [Machine.sliceU32ToVal xs, .Word .W64 xs.length]) (n := 2) (k := 0) (v := Machine.sliceU32ToVal xs) (by decide) rfl\n");
    out.push_str("  have hP1 := cEvalPreExpr_param (args := Pcb.Radix.ofList [Machine.sliceU32ToVal xs, .Word .W64 xs.length]) (n := 2) (k := 1) (v := .Word .W64 xs.length) (by decide) rfl\n");
    out.push_str("  have hLen : Pcb.evalPreExpr (Pcb.Radix.ofList [Machine.sliceU32ToVal xs, .Word .W64 xs.length]) 2\n");
    out.push_str("      (.Op (.WordOp .Len) (.cons (.Val (.Param 0)) .nil)) = some (.word .W64 (xs.length % W.W64.modulus)) := by\n");
    out.push_str("    unfold Pcb.evalPreExpr; dsimp only [Pcb.evalPreExprs]; rw [hP0]\n");
    out.push_str("    simp only [Machine.sliceU32ToVal, Pcb.valToSpecVal,\n");
    out.push_str("      Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp, Machine.sliceU32ToValRadix_size xs, Nat.mod_mod]\n");
    out.push_str("  change Pcb.evalPreExpr (Pcb.Radix.ofList [Machine.sliceU32ToVal xs, .Word .W64 xs.length]) 2\n");
    out.push_str("    (.Op (.WordOp (.Cmp .Eq .U .W64)) (.cons (.Op (.WordOp .Len) (.cons (.Val (.Param 0)) .nil)) (.cons (.Val (.Param 1)) .nil))) = some (.prop true)\n");
    out.push_str("  unfold Pcb.evalPreExpr\n");
    out.push_str("  simp only [Pcb.evalPreExprs, hLen, hP1, Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore,\n");
    out.push_str("    Pcb.coreStepOp, Pcb.evalCmp, W.beq, Bool.and_self, ↓reduceIte, Nat.mod_mod, Nat.beq_refl]\n");
    out.push_str("theorem cMkSliceLenClause_elim (args : List Pcb.Val) (tr : Pcb.CoreTrace)\n");
    out.push_str("    (hLen : args.length = 2) (hPre : Pcb.evalPreClauses [cMkSliceLenClause 0 1] args tr) :\n");
    out.push_str("    ∃ (vr : Pcb.ValRadix) (n : Nat),\n");
    out.push_str("      args = [.Arr vr, .Word .W64 n] ∧ n % W.W64.modulus ≤ vr.size := by\n");
    out.push_str("  match args, hLen with\n");
    out.push_str("  | [a0, a1], _ =>\n");
    out.push_str("    unfold Pcb.evalPreClauses Pcb.evalPreClausesAux cMkSliceLenClause at hPre\n");
    out.push_str("    have h := hPre.1\n");
    out.push_str("    dsimp only [Pcb.evalPreExpr, Pcb.evalPreExprs] at h\n");
    out.push_str("    have hG0 : (Pcb.Radix.ofList [a0, a1]).get 0 = some a0 := rfl\n");
    out.push_str("    have hG1 : (Pcb.Radix.ofList [a0, a1]).get 1 = some a1 := rfl\n");
    out.push_str("    cases a0 with\n");
    out.push_str("    | Arr vr =>\n");
    out.push_str("      cases a1 with\n");
    out.push_str("      | Word w n =>\n");
    out.push_str("        cases w with\n");
    out.push_str("        | W64 =>\n");
    out.push_str("          dsimp only [Pcb.natBlt, hG0, hG1, Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp, Pcb.evalCmp, W.beq] at h\n");
    out.push_str("          injection h with hSv\n");
    out.push_str("          injection hSv with hBeq\n");
    out.push_str("          have hEq := Nat.eq_of_beq_eq_true hBeq\n");
    out.push_str("          repeat rw [Nat.mod_mod] at hEq\n");
    out.push_str("          exact ⟨vr, n, rfl, hEq ▸ Nat.mod_le vr.size W.W64.modulus⟩\n");
    out.push_str("        | W8 | W16 | W32 =>\n");
    out.push_str("          dsimp only [Pcb.natBlt, hG0, hG1, Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp, W.beq] at h; nomatch h\n");
    out.push_str("      | Unit | Bool _ | Ptr _ | Agg _ _ | Arr _ | Fn _ | Tok _ =>\n");
    out.push_str("        dsimp only [Pcb.natBlt, hG0, hG1, Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp] at h; nomatch h\n");
    out.push_str("    | Unit | Bool _ | Word _ _ | Ptr _ | Agg _ _ | Fn _ | Tok _ =>\n");
    out.push_str("      dsimp only [Pcb.natBlt, hG0, hG1, Pcb.valToSpecVal, Pcb.specValsToCore, Pcb.specValToCore, Pcb.coreStepOp] at h; nomatch h\n\n");

    out.push_str("private theorem cEval_runCore_fun {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    (p : Pcb.Prog (Pcb.CoreD Wo X)) (k : Nat) (fid : Pcb.FunId) (fd : Pcb.Fun (Pcb.CoreD Wo X))\n");
    out.push_str("    (blk : Pcb.Block (Pcb.CoreD Wo X)) (args : List Pcb.Val) (tr : Pcb.CoreTrace) (np d : Nat)\n");
    out.push_str("    (hGet : p.funs.get fid = some fd) (hAr : Nat.beq args.length fd.arity = true)\n");
    out.push_str("    (hBlk : fd.blocks.getNat fd.entry = some blk) (hLen : Nat.beq args.length blk.params.length = true)\n");
    out.push_str("    (hNp : args.length = np) (hD : Pcb.Radix.depthFor (np + Pcb.countBlockRes blk.body) = d) :\n");
    out.push_str("    Pcb.run_fun p (k + 1) fid args tr =\n");
    out.push_str("      Pcb.runInstsStep p (Pcb.runCore p k) fid fd fd.entry blk 0 np 0 d (Pcb.Radix.ofListDepth d args) blk.body tr := by\n");
    out.push_str("  subst hD; subst hNp; change Pcb.runCore p (k + 1) (.fun_ fid args tr) = _\n");
    out.push_str("  rw [Pcb.runCore_succ]; simp only [Pcb.runStep, hGet, hAr, Pcb.enterBlockStep, hBlk, hLen]\n\n");
    out.push_str("private theorem cEval_runCore_blk {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    (p : Pcb.Prog (Pcb.CoreD Wo X)) (k : Nat) (fid : Pcb.FunId) (fd : Pcb.Fun (Pcb.CoreD Wo X))\n");
    out.push_str("    (b : Nat) (blk : Pcb.Block (Pcb.CoreD Wo X)) (ps : List Pcb.Val) (tr : Pcb.CoreTrace) (np d : Nat)\n");
    out.push_str("    (hGet : p.funs.get fid = some fd) (hBlk : fd.blocks.getNat b = some blk)\n");
    out.push_str("    (hLen : Nat.beq ps.length blk.params.length = true)\n");
    out.push_str("    (hNp : ps.length = np) (hD : Pcb.Radix.depthFor (np + Pcb.countBlockRes blk.body) = d) :\n");
    out.push_str("    Pcb.runCore p (k + 1) (.block fid b ps tr) =\n");
    out.push_str("      Pcb.runInstsStep p (Pcb.runCore p k) fid fd b blk 0 np 0 d (Pcb.Radix.ofListDepth d ps) blk.body tr := by\n");
    out.push_str("  subst hD; subst hNp; rw [Pcb.runCore_succ]; simp only [Pcb.runStep, hGet, Pcb.enterBlockStep, hBlk, hLen]\n\n");
    out.push_str("private theorem cEval_step_op {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {prev : Pcb.RunTag (Pcb.CoreD Wo X) → Option (Pcb.Out (Pcb.CoreD Wo X))}\n");
    out.push_str("    {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {b : Nat} {blk : Pcb.Block (Pcb.CoreD Wo X)}\n");
    out.push_str("    {atIdx np nr d : Nat} {env : Pcb.Radix Pcb.Val}\n");
    out.push_str("    {o : Pcb.Tagged} {argOpnds : List (Pcb.Opnd (Pcb.CoreD Wo X))} {resTys : List Pcb.TyIx}\n");
    out.push_str("    {rest : List (Pcb.Inst (Pcb.CoreD Wo X) × List Pcb.TyIx)} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (argVals resVals : List Pcb.Val) (tr' : Pcb.CoreTrace) (nr' : Nat)\n");
    out.push_str("    (hArgs : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env argOpnds = some argVals)\n");
    out.push_str("    (hOp : Pcb.coreStepOp X o argVals tr = .Next resVals tr')\n");
    out.push_str("    (hRes : Nat.beq resVals.length resTys.length = true) (hNr' : nr + resVals.length = nr') :\n");
    out.push_str("    Pcb.runInstsStep p prev fid fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) tr =\n");
    out.push_str("      Pcb.runInstsStep p prev fid fd b blk (atIdx + 1) np nr' d (Pcb.bindResults (D := Pcb.CoreD Wo X) d (np + nr) resVals env) rest tr' := by\n");
    out.push_str("  subst hNr'; conv => lhs; unfold Pcb.runInstsStep\n  dsimp only; rw [hArgs]; dsimp only [Pcb.CoreD]; rw [hOp]; dsimp only; rw [hRes]\n\n");
    out.push_str("private theorem cEval_term_ret {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {prev : Pcb.RunTag (Pcb.CoreD Wo X) → Option (Pcb.Out (Pcb.CoreD Wo X))}\n");
    out.push_str("    {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {b : Nat} {blk : Pcb.Block (Pcb.CoreD Wo X)}\n");
    out.push_str("    {atIdx np nr d : Nat} {env : Pcb.Radix Pcb.Val} {tr : Pcb.CoreTrace}\n");
    out.push_str("    {rs : List (Pcb.Opnd (Pcb.CoreD Wo X))} {rvs : List Pcb.Val}\n");
    out.push_str("    (hT : blk.term = .Return rs) (hEv : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env rs = some rvs) :\n");
    out.push_str("    Pcb.runInstsStep p prev fid fd b blk atIdx np nr d env [] tr = some (.Ret rvs tr) := by\n");
    out.push_str("  unfold Pcb.runInstsStep Pcb.runTermStep; rw [hT]; dsimp only; rw [hEv]\n\n");
    out.push_str("private theorem cEval_term_jump {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {prev : Pcb.RunTag (Pcb.CoreD Wo X) → Option (Pcb.Out (Pcb.CoreD Wo X))}\n");
    out.push_str("    {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {b : Nat} {blk : Pcb.Block (Pcb.CoreD Wo X)}\n");
    out.push_str("    {atIdx np nr d : Nat} {env : Pcb.Radix Pcb.Val} {tr : Pcb.CoreTrace}\n");
    out.push_str("    {e : Pcb.Edge (Pcb.CoreD Wo X)} (evs : List Pcb.Val)\n");
    out.push_str("    (hT : blk.term = .Jump e) (hEv : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env e.args = some evs) :\n");
    out.push_str("    Pcb.runInstsStep p prev fid fd b blk atIdx np nr d env [] tr = prev (.block fid e.to evs tr) := by\n");
    out.push_str("  unfold Pcb.runInstsStep Pcb.runTermStep; rw [hT]; dsimp only; rw [hEv]\n\n");
    out.push_str("private theorem cEval_term_branch {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {prev : Pcb.RunTag (Pcb.CoreD Wo X) → Option (Pcb.Out (Pcb.CoreD Wo X))}\n");
    out.push_str("    {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {b : Nat} {blk : Pcb.Block (Pcb.CoreD Wo X)}\n");
    out.push_str("    {atIdx np nr d : Nat} {env : Pcb.Radix Pcb.Val} {tr : Pcb.CoreTrace}\n");
    out.push_str("    {cond : Pcb.Opnd (Pcb.CoreD Wo X)} {eT eF : Pcb.Edge (Pcb.CoreD Wo X)}\n");
    out.push_str("    (bv : Bool) (tvs fvs : List Pcb.Val)\n");
    out.push_str("    (hT : blk.term = .Branch cond eT eF)\n");
    out.push_str("    (hC : Pcb.evalOpnd (D := Pcb.CoreD Wo X) np nr env cond = some (.Bool bv))\n");
    out.push_str("    (hEvT : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env eT.args = some tvs)\n");
    out.push_str("    (hEvF : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env eF.args = some fvs) :\n");
    out.push_str("    Pcb.runInstsStep p prev fid fd b blk atIdx np nr d env [] tr =\n");
    out.push_str("      match bv with | true => prev (.block fid eT.to tvs tr) | false => prev (.block fid eF.to fvs tr) := by\n");
    out.push_str("  unfold Pcb.runInstsStep Pcb.runTermStep; rw [hT]; dsimp only\n");
    out.push_str("  cases bv with\n  | true => dsimp only; rw [hC]; dsimp only [Pcb.CoreD]; rw [hEvT]\n  | false => dsimp only; rw [hC]; dsimp only [Pcb.CoreD]; rw [hEvF]\n\n");
    out.push_str("private theorem cEval_term_switch {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {prev : Pcb.RunTag (Pcb.CoreD Wo X) → Option (Pcb.Out (Pcb.CoreD Wo X))}\n");
    out.push_str("    {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {b : Nat} {blk : Pcb.Block (Pcb.CoreD Wo X)}\n");
    out.push_str("    {atIdx np nr d : Nat} {env : Pcb.Radix Pcb.Val} {tr : Pcb.CoreTrace}\n");
    out.push_str("    {scrut : Pcb.Opnd (Pcb.CoreD Wo X)} {eZ eNZ : Pcb.Edge (Pcb.CoreD Wo X)}\n");
    out.push_str("    {w : W} (k : Nat) (zvs nzvs : List Pcb.Val)\n");
    out.push_str("    (hT : blk.term = .Switch scrut (.node .leaf 0 eZ .leaf) eNZ)\n");
    out.push_str("    (hS : Pcb.evalOpnd (D := Pcb.CoreD Wo X) np nr env scrut = some (.Word w k))\n");
    out.push_str("    (hEvZ : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env eZ.args = some zvs)\n");
    out.push_str("    (hEvNZ : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env eNZ.args = some nzvs) :\n");
    out.push_str("    Pcb.runInstsStep p prev fid fd b blk atIdx np nr d env [] tr =\n");
    out.push_str("      match k with | 0 => prev (.block fid eZ.to zvs tr) | _ + 1 => prev (.block fid eNZ.to nzvs tr) := by\n");
    out.push_str("  conv => lhs; unfold Pcb.runInstsStep Pcb.runTermStep; rw [hT]; dsimp only; rw [hS]; dsimp only [Pcb.CoreD]\n");
    out.push_str("  cases k with\n");
    out.push_str("  | zero => dsimp only [Pcb.Tree.getNat, Pcb.Tree.getBy, Nat.beq]; rw [hEvZ]\n");
    out.push_str("  | succ k' => dsimp only [Pcb.Tree.getNat, Pcb.Tree.getBy, Nat.beq, Pcb.natBlt, Nat.ble]; rw [hEvNZ]\n\n");
    out.push_str("private theorem cEval_step_stuck {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {prev : Pcb.RunTag (Pcb.CoreD Wo X) → Option (Pcb.Out (Pcb.CoreD Wo X))}\n");
    out.push_str("    {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {b : Nat} {blk : Pcb.Block (Pcb.CoreD Wo X)}\n");
    out.push_str("    {atIdx np nr d : Nat} {env : Pcb.Radix Pcb.Val}\n");
    out.push_str("    {o : Pcb.Tagged} {argOpnds : List (Pcb.Opnd (Pcb.CoreD Wo X))} {resTys : List Pcb.TyIx}\n");
    out.push_str("    {rest : List (Pcb.Inst (Pcb.CoreD Wo X) × List Pcb.TyIx)} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (argVals : List Pcb.Val)\n");
    out.push_str("    (hArgs : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env argOpnds = some argVals)\n");
    out.push_str("    (hOp : Pcb.coreStepOp X o argVals tr = .Stuck) :\n");
    out.push_str("    Pcb.runInstsStep p prev fid fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) tr = some .Stuck := by\n");
    out.push_str("  conv => lhs; unfold Pcb.runInstsStep\n");
    out.push_str("  dsimp only; rw [hArgs]; dsimp only [Pcb.CoreD]; rw [hOp]\n\n");
    out.push_str("private theorem cEval_term_switch_no_trap {Wo : Pcb.Oracle} {X : Pcb.Exts}\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {prev : Pcb.RunTag (Pcb.CoreD Wo X) → Option (Pcb.Out (Pcb.CoreD Wo X))}\n");
    out.push_str("    {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {b : Nat} {blk : Pcb.Block (Pcb.CoreD Wo X)}\n");
    out.push_str("    {atIdx np nr d : Nat} {env : Pcb.Radix Pcb.Val} {tr : Pcb.CoreTrace} {tc : Pcb.TrapCode}\n");
    out.push_str("    {scrut : Pcb.Opnd (Pcb.CoreD Wo X)} {eZ eNZ : Pcb.Edge (Pcb.CoreD Wo X)}\n");
    out.push_str("    (sv : Pcb.Val) (zvs nzvs : List Pcb.Val)\n");
    out.push_str("    (hT : blk.term = .Switch scrut (.node .leaf 0 eZ .leaf) eNZ)\n");
    out.push_str("    (hS : Pcb.evalOpnd (D := Pcb.CoreD Wo X) np nr env scrut = some sv)\n");
    out.push_str("    (hEvZ : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env eZ.args = some zvs)\n");
    out.push_str("    (hEvNZ : Pcb.evalOpnds (D := Pcb.CoreD Wo X) np nr env eNZ.args = some nzvs)\n");
    out.push_str("    (hZ : prev (.block fid eZ.to zvs tr) ≠ some (.Trapped tc))\n");
    out.push_str("    (hNZ : prev (.block fid eNZ.to nzvs tr) ≠ some (.Trapped tc)) :\n");
    out.push_str("    Pcb.runInstsStep p prev fid fd b blk atIdx np nr d env [] tr ≠ some (.Trapped tc) := by\n");
    out.push_str("  unfold Pcb.runInstsStep Pcb.runTermStep; rw [hT]; dsimp only; rw [hS]; dsimp only [Pcb.CoreD]\n");
    out.push_str("  cases sv with\n");
    out.push_str("  | Word _ k =>\n");
    out.push_str("    cases k with\n");
    out.push_str("    | zero => dsimp only [Pcb.Tree.getNat, Pcb.Tree.getBy, Nat.beq]; rw [hEvZ]; exact hZ\n");
    out.push_str("    | succ _ => dsimp only [Pcb.Tree.getNat, Pcb.Tree.getBy, Nat.beq, Pcb.natBlt, Nat.ble]; rw [hEvNZ]; exact hNZ\n");
    out.push_str("  | Agg k _ =>\n");
    out.push_str("    cases k with\n");
    out.push_str("    | zero => dsimp only [Pcb.Tree.getNat, Pcb.Tree.getBy, Nat.beq]; rw [hEvZ]; exact hZ\n");
    out.push_str("    | succ _ => dsimp only [Pcb.Tree.getNat, Pcb.Tree.getBy, Nat.beq, Pcb.natBlt, Nat.ble]; rw [hEvNZ]; exact hNZ\n");
    out.push_str("  | Unit | Bool _ | Ptr _ | Arr _ | Fn _ | Tok _ => intro h; nomatch h\n\n");

    out.push_str("theorem refines_at_trans_canonical {A B C : Pcb.Dialect}\n");
    out.push_str("    [Pcb.DialectBoundary A] [bB : Pcb.DialectBoundary B] [Pcb.DialectBoundary C] [Pcb.Composes B]\n");
    out.push_str("    {p : Pcb.Prog A} {q : Pcb.Prog B} {r : Pcb.Prog C} {fi : Pcb.MachIface} {fid : Pcb.FunId}\n");
    out.push_str("    (hqMatch : ∀ fb, q.funs.get fid = some fb → bB.specMatchesIface fb fi)\n");
    out.push_str("    (hPQ : ∀ n, Pcb.refines_at_upto p q (Pcb.iface_rel (A := A) (B := B) fi) fid n)\n");
    out.push_str("    (hQR : ∀ n, Pcb.refines_at_upto q r (Pcb.iface_rel (A := B) (B := C) fi) fid n) :\n");
    out.push_str("    ∀ n, Pcb.refines_at_upto p r (Pcb.iface_rel (A := A) (B := C) fi) fid n := by\n");
    out.push_str("  intro n a s c u hInitAC hSafeP\n");
    out.push_str("  have hCan := Pcb.Composes.compose_canonical (D := B) (A := A) (B := C) fi\n");
    out.push_str("  rcases hCan.2.1 fid a s c u hInitAC with ⟨b, t, hInitAB, hInitBC⟩\n");
    out.push_str("  have hReqQ : Pcb.progReq q fid b t := by\n");
    out.push_str("    unfold Pcb.progReq\n");
    out.push_str("    cases hGet : q.funs.get fid with\n");
    out.push_str("    | none => trivial\n");
    out.push_str("    | some fb =>\n");
    out.push_str("      rcases hInitBC with ⟨absArgs, absTr, _, _, hEntryB, _⟩\n");
    out.push_str("      exact bB.entry_implies_req fb fi fid b t absArgs absTr (hqMatch fb hGet) hEntryB\n");
    out.push_str("  have hNotStuckQ : ∀ k : Nat, Pcb.run_fun q k fid b t ≠ some .Stuck := by\n");
    out.push_str("    intro k hStuckQ\n");
    out.push_str("    rcases (hPQ k a s b t hInitAB hSafeP).2 k (Nat.le_refl k) .Stuck hStuckQ with ⟨m, o1, hRunP, hOutAB⟩\n");
    out.push_str("    have hNotStuckP : Pcb.run_fun p m fid a s ≠ some .Stuck := Pcb.safe_req_not_stuck hSafeP m\n");
    out.push_str("    have hStuckP := Pcb.iface_rel_out_stuck_reflect (A := A) (B := B) fi fid a s b t o1 hOutAB\n");
    out.push_str("    exact hNotStuckP (hStuckP ▸ hRunP)\n");
    out.push_str("  have hSubQ : ∀ k : Nat, Pcb.subcalls_req_upto q k fid b t := fun k =>\n");
    out.push_str("    (hPQ k a s b t hInitAB hSafeP).1 hReqQ\n");
    out.push_str("  have hSafeQ : Pcb.safe_req q fid b t :=\n");
    out.push_str("    (Pcb.safe_req_iff q fid b t).mpr ⟨hReqQ, hNotStuckQ, hSubQ⟩\n");
    out.push_str("  refine ⟨fun hReqR => (hQR n b t c u hInitBC hSafeQ).1 hReqR, ?_⟩\n");
    out.push_str("  intro k hkn o3 hRunR\n");
    out.push_str("  rcases (hQR n b t c u hInitBC hSafeQ).2 k hkn o3 hRunR with ⟨m2, o2, hRunQ, hOutBC⟩\n");
    out.push_str("  rcases (hPQ m2 a s b t hInitAB hSafeP).2 m2 (Nat.le_refl m2) o2 hRunQ with ⟨m1, o1, hRunP, hOutAB⟩\n");
    out.push_str("  exact ⟨m1, o1, hRunP, hCan.2.2 fid a s c u o1 o3 ⟨b, t, o2, hOutAB, hOutBC⟩⟩\n\n");
    out.push_str("theorem single_tree_get_eq {V : Type} {f fid : Pcb.FunId} {v v' : V}\n");
    out.push_str("    (hGet : (Pcb.Tree.node .leaf fid v .leaf).get f = some v') : f = fid ∧ v' = v := by\n");
    out.push_str("  have hEqF : f = fid := by\n");
    out.push_str("    unfold Pcb.Tree.get Pcb.Tree.getBy at hGet; dsimp only [KeyOrd.eq, KeyOrd.lt] at hGet\n");
    out.push_str("    cases hB : FunId.beq f fid with\n");
    out.push_str("    | true => exact FunId.eq_of_beq hB\n");
    out.push_str("    | false =>\n");
    out.push_str("      rw [hB] at hGet; dsimp only at hGet\n");
    out.push_str("      cases hLt : FunId.lt f fid with | true => rw [hLt] at hGet; nomatch hGet | false => rw [hLt] at hGet; nomatch hGet\n");
    out.push_str("  subst hEqF\n");
    out.push_str("  have hG : (Pcb.Tree.node .leaf f v .leaf).get f = some v := by\n");
    out.push_str("    unfold Pcb.Tree.get Pcb.Tree.getBy\n    have hBeq : FunId.beq f f = true := by unfold FunId.beq; exact Nat.beq_refl _\n    simp only [KeyOrd.eq, hBeq]\n");
    out.push_str("  exact ⟨rfl, Option.some.inj (hGet.symm.trans hG)⟩\n\n");
    out.push_str("theorem refines_bwd_of_single_fun {A B : Pcb.Dialect} [Pcb.DialectBoundary A] [Pcb.DialectBoundary B]\n");
    out.push_str("    {p : Pcb.Prog A} {q : Pcb.Prog B} {fid : Pcb.FunId} {fi : Pcb.MachIface}\n");
    out.push_str("    (hRef : ∀ n, Pcb.refines_at_upto p q (Pcb.iface_rel (A := A) (B := B) fi) fid n) :\n");
    out.push_str("    Pcb.refines_bwd p q (Pcb.iface_rel_prog (A := A) (B := B) (Pcb.Tree.node .leaf fid fi .leaf)) := by\n");
    out.push_str("  intro f a s b t hIn hSafe\n");
    out.push_str("  rcases hIn with ⟨fi', hGetIf, hEntry⟩\n");
    out.push_str("  rcases single_tree_get_eq hGetIf with ⟨rfl, rfl⟩\n");
    out.push_str("  refine ⟨fun hReq n => (hRef n a s b t hEntry hSafe).1 hReq, fun n o hRun => ?_⟩\n");
    out.push_str("  rcases (hRef n a s b t hEntry hSafe).2 n (Nat.le_refl n) o hRun with ⟨m, oA, hRunA, hOut⟩\n");
    out.push_str("  refine ⟨m, oA, hRunA, ?_⟩; dsimp only [Pcb.iface_rel_prog]; rw [hGetIf]; exact hOut\n\n");
    out.push_str("theorem core_prog_init_req_single {Wo : Pcb.Oracle} {X : Pcb.Exts} {B : Pcb.Dialect} [Pcb.DialectBoundary B]\n");
    out.push_str("    {p : Pcb.Prog (Pcb.CoreD Wo X)} {fid : Pcb.FunId} {fd : Pcb.Fun (Pcb.CoreD Wo X)} {fi : Pcb.MachIface}\n");
    out.push_str("    (hGet : p.funs.get fid = some fd) (hMatch : fd.arity = fi.arity ∧ fd.spec.contract.pre = fi.preClauses) :\n");
    out.push_str("    (Pcb.iface_rel_prog (A := Pcb.CoreD Wo X) (B := B) (Pcb.Tree.node .leaf fid fi .leaf)).init_req p := by\n");
    out.push_str("  intro f a s b t hIn\n");
    out.push_str("  rcases hIn with ⟨fi', hGetIf, absArgs, absTr, _, _, hEntryA, _⟩\n");
    out.push_str("  rcases single_tree_get_eq hGetIf with ⟨rfl, rfl⟩\n");
    out.push_str("  unfold Pcb.progReq; rw [hGet]\n");
    out.push_str("  exact (Pcb.coreDialectBoundary Wo X).entry_implies_req fd fi' f a s absArgs absTr hMatch hEntryA\n\n");

    out.push_str("def opCoreAdd     : Pcb.Tagged := { op := .Wrap .Add .W64 (.ArithWrap .Add .U .W64), tag := .MethodWrap .Add .U }\n");
    out.push_str("def opCoreSub     : Pcb.Tagged := { op := .Wrap .Sub .W64 (.ArithWrap .Sub .U .W64), tag := .MethodWrap .Sub .U }\n");
    out.push_str("def opCoreMul     : Pcb.Tagged := { op := .Wrap .Mul .W64 (.ArithWrap .Mul .U .W64), tag := .MethodWrap .Mul .U }\n");
    out.push_str("def opCoreDiv     : Pcb.Tagged := { op := .Wrap .Div .W64 (.ArithWrap .Div .U .W64), tag := .MethodWrap .Div .U }\n");
    out.push_str("def opCoreRem     : Pcb.Tagged := { op := .Wrap .Rem .W64 (.ArithWrap .Rem .U .W64), tag := .MethodWrap .Rem .U }\n");
    out.push_str("def opCoreAnd     : Pcb.Tagged := { op := .Wrap .And .W64 (.Bitwise .And .W64),      tag := .OpBitwise .And }\n");
    out.push_str("def opCoreOr      : Pcb.Tagged := { op := .Wrap .Or  .W64 (.Bitwise .Or .W64),       tag := .OpBitwise .Or }\n");
    out.push_str("def opCoreXor     : Pcb.Tagged := { op := .Wrap .Xor .W64 (.Bitwise .Xor .W64),      tag := .OpBitwise .Xor }\n");
    out.push_str("def opCoreShl     : Pcb.Tagged := { op := .Wrap .Shl .W64 (.ArithWrap .Shl .U .W64), tag := .MethodWrap .Shl .U }\n");
    out.push_str("def opCoreShr     : Pcb.Tagged := { op := .Wrap .Shr .W64 (.ArithWrap .Shr .U .W64), tag := .MethodWrap .Shr .U }\n");
    out.push_str("def opCoreChkAdd  : Pcb.Tagged := { op := .Chk .Add .U .W64,                         tag := .OpArith .Add .U }\n");
    out.push_str("def opCoreChkSub  : Pcb.Tagged := { op := .Chk .Sub .U .W64,                         tag := .OpArith .Sub .U }\n");
    out.push_str("def opCoreChkShl  : Pcb.Tagged := { op := .Chk .Shl .U .W64,                         tag := .OpArith .Shl .U }\n");
    out.push_str("def opCoreChkShr  : Pcb.Tagged := { op := .Chk .Shr .U .W64,                         tag := .OpArith .Shr .U }\n");
    out.push_str("def opCoreIndex   : Pcb.Tagged := { op := .Index,                                    tag := .SubscriptIdx }\n");
    out.push_str("def opCoreCmpEq   : Pcb.Tagged := { op := .Cmp .Eq .U .W64,                          tag := .OpCmp .Eq .U }\n");
    out.push_str("def opCoreCmpNe   : Pcb.Tagged := { op := .Cmp .Ne .U .W64,                          tag := .OpCmp .Ne .U }\n");
    out.push_str("def opCoreCmpLt   : Pcb.Tagged := { op := .Cmp .Lt .U .W64,                          tag := .OpCmp .Lt .U }\n");
    out.push_str("def opCoreCmpLe   : Pcb.Tagged := { op := .Cmp .Le .U .W64,                          tag := .OpCmp .Le .U }\n");
    out.push_str("def opCoreSelect  : Pcb.Tagged := { op := .Select,                                   tag := .CondSelect }\n");
    out.push_str("def opCoreAddLsr1 : Pcb.Tagged := { op := .Ext ⟨2⟩,                                  tag := .ExtCall ⟨2⟩ }\n");
    out.push_str("def opCoreClz64   : Pcb.Tagged := { op := .Ext ⟨5⟩,                                  tag := .ExtCall ⟨5⟩ }\n");
    out.push_str("def opCoreAddLsl1 : Pcb.Tagged := { op := .Ext ⟨6⟩,                                  tag := .ExtCall ⟨6⟩ }\n");
    out.push_str("def opCoreWiden   : Pcb.Tagged := { op := .Widen .U .W32 .W64,                       tag := .CastAs .U .W64 }\n");
    out.push_str("def opCoreTrunc   : Pcb.Tagged := { op := .Trunc .W64 .W32 (.ArithWrap .Add .U .W32), tag := .MethodTrunc .W32 }\n\n");
    out.push_str("def opMirAdd     : Machine.MirOp := .Wrap .Add .W64 (.ArithWrap .Add .U .W64)\n");
    out.push_str("def opMirSub     : Machine.MirOp := .Wrap .Sub .W64 (.ArithWrap .Sub .U .W64)\n");
    out.push_str("def opMirMul     : Machine.MirOp := .Wrap .Mul .W64 (.ArithWrap .Mul .U .W64)\n");
    out.push_str("def opMirDiv     : Machine.MirOp := .Wrap .Div .W64 (.ArithWrap .Div .U .W64)\n");
    out.push_str("def opMirRem     : Machine.MirOp := .Wrap .Rem .W64 (.ArithWrap .Rem .U .W64)\n");
    out.push_str("def opMirAnd     : Machine.MirOp := .Wrap .And .W64 (.Bitwise .And .W64)\n");
    out.push_str("def opMirOr      : Machine.MirOp := .Wrap .Or  .W64 (.Bitwise .Or .W64)\n");
    out.push_str("def opMirXor     : Machine.MirOp := .Wrap .Xor .W64 (.Bitwise .Xor .W64)\n");
    out.push_str("def opMirShl     : Machine.MirOp := .Wrap .Shl .W64 (.ArithWrap .Shl .U .W64)\n");
    out.push_str("def opMirShr     : Machine.MirOp := .Wrap .Shr .W64 (.ArithWrap .Shr .U .W64)\n");
    out.push_str("def opMirIndexU  : Machine.MirOp := .IndexU\n");
    out.push_str("def opMirCmpEq   : Machine.MirOp := .Cmp .Eq .U .W64\n");
    out.push_str("def opMirCmpNe   : Machine.MirOp := .Cmp .Ne .U .W64\n");
    out.push_str("def opMirCmpLt   : Machine.MirOp := .Cmp .Lt .U .W64\n");
    out.push_str("def opMirCmpLe   : Machine.MirOp := .Cmp .Le .U .W64\n");
    out.push_str("def opMirSelect  : Machine.MirOp := .Select\n");
    out.push_str("def opMirAddLsr1 : Machine.MirOp := .Ext ⟨2⟩\n");
    out.push_str("def opMirClz64   : Machine.MirOp := .Ext ⟨5⟩\n");
    out.push_str("def opMirAddLsl1 : Machine.MirOp := .Ext ⟨6⟩\n");
    out.push_str("def opMirWiden   : Machine.MirOp := .Widen .U .W32 .W64\n");
    out.push_str("def opMirTrunc   : Machine.MirOp := .Trunc .W64 .W32\n\n");
    out.push_str("def opPhysAdd     : Machine.A64PhysOp := .Sel (.Mir opMirAdd)\n");
    out.push_str("def opPhysSub     : Machine.A64PhysOp := .Sel (.Mir opMirSub)\n");
    out.push_str("def opPhysMul     : Machine.A64PhysOp := .Sel (.Mir opMirMul)\n");
    out.push_str("def opPhysDiv     : Machine.A64PhysOp := .Sel (.Mir opMirDiv)\n");
    out.push_str("def opPhysRem     : Machine.A64PhysOp := .Sel (.Mir opMirRem)\n");
    out.push_str("def opPhysAnd     : Machine.A64PhysOp := .Sel (.Mir opMirAnd)\n");
    out.push_str("def opPhysOr      : Machine.A64PhysOp := .Sel (.Mir opMirOr)\n");
    out.push_str("def opPhysXor     : Machine.A64PhysOp := .Sel (.Mir opMirXor)\n");
    out.push_str("def opPhysShl     : Machine.A64PhysOp := .Sel (.Mir opMirShl)\n");
    out.push_str("def opPhysShr     : Machine.A64PhysOp := .Sel (.Mir opMirShr)\n");
    out.push_str("def opPhysIndexU  : Machine.A64PhysOp := .Sel (.Mir opMirIndexU)\n");
    out.push_str("def opPhysCmpEq   : Machine.A64PhysOp := .Sel (.Mir opMirCmpEq)\n");
    out.push_str("def opPhysCmpNe   : Machine.A64PhysOp := .Sel (.Mir opMirCmpNe)\n");
    out.push_str("def opPhysCmpLt   : Machine.A64PhysOp := .Sel (.Mir opMirCmpLt)\n");
    out.push_str("def opPhysCmpLe   : Machine.A64PhysOp := .Sel (.Mir opMirCmpLe)\n");
    out.push_str("def opPhysSelect  : Machine.A64PhysOp := .Sel (.Mir opMirSelect)\n");
    out.push_str("def opPhysAddLsr1 : Machine.A64PhysOp := .Sel (.Mir opMirAddLsr1)\n");
    out.push_str("def opPhysClz64   : Machine.A64PhysOp := .Sel (.Mir opMirClz64)\n");
    out.push_str("def opPhysAddLsl1 : Machine.A64PhysOp := .Sel (.Mir opMirAddLsl1)\n");
    out.push_str("def opPhysWiden   : Machine.A64PhysOp := .Sel (.Mir opMirWiden)\n");
    out.push_str("def opPhysTrunc   : Machine.A64PhysOp := .Sel (.Mir opMirTrunc)\n\n");
    out.push_str("def symAdd     : Pcb.SymOp := .Word .Add .W64\n");
    out.push_str("def symSub     : Pcb.SymOp := .Word .Sub .W64\n");
    out.push_str("def symMul     : Pcb.SymOp := .Word .Mul .W64\n");
    out.push_str("def symDiv     : Pcb.SymOp := .Word .Div .W64\n");
    out.push_str("def symRem     : Pcb.SymOp := .Word .Rem .W64\n");
    out.push_str("def symAnd     : Pcb.SymOp := .Word .And .W64\n");
    out.push_str("def symOr      : Pcb.SymOp := .Word .Or  .W64\n");
    out.push_str("def symXor     : Pcb.SymOp := .Word .Xor .W64\n");
    out.push_str("def symShl     : Pcb.SymOp := .Word .Shl .W64\n");
    out.push_str("def symShr     : Pcb.SymOp := .Word .Shr .W64\n");
    out.push_str("def symCmpEq   : Pcb.SymOp := .Cmp .Eq .U .W64\n");
    out.push_str("def symCmpNe   : Pcb.SymOp := .Cmp .Ne .U .W64\n");
    out.push_str("def symCmpLt   : Pcb.SymOp := .Cmp .Lt .U .W64\n");
    out.push_str("def symCmpLe   : Pcb.SymOp := .Cmp .Le .U .W64\n");
    out.push_str("def symSelect  : Pcb.SymOp := .Select\n");
    out.push_str("def symAddLsr1 : Pcb.SymOp := .Ext ⟨2⟩\n");
    out.push_str("def symClz64   : Pcb.SymOp := .Ext ⟨5⟩\n");
    out.push_str("def symAddLsl1 : Pcb.SymOp := .Ext ⟨6⟩\n");
    out.push_str("def symIndexU  : Pcb.SymOp := .Elem\n");
    out.push_str("def symWiden   : Pcb.SymOp := .Conv .U .W32 .W64\n");
    out.push_str("def symTrunc   : Pcb.SymOp := .Trunc .W64 .W32\n\n");
    out.push_str("def tyC0     : List Pcb.TyIx := [0]\n");
    out.push_str("def tyC1     : List Pcb.TyIx := [1]\n");
    out.push_str("def tyC6     : List Pcb.TyIx := [6]\n");
    out.push_str("def tyC7     : List Pcb.TyIx := [7]\n");
    out.push_str("def tyC8     : List Pcb.TyIx := [8]\n");
    out.push_str("def tyM1     : List Machine.MirRegTy := [.Word .W64]\n");
    out.push_str("def tyM32    : List Machine.MirRegTy := [.Word .W32]\n");
    out.push_str("def tyM8     : List Machine.MirRegTy := [.Word .W8]\n");
    out.push_str("def tyMBool  : List Machine.MirRegTy := [.BoolTy]\n");
    out.push_str("def tyMSlice : List Machine.MirRegTy := [.Slice]\n\n");
    out.push_str("def litCore0    : Pcb.Opnd CCoreD := .Lit (.Word .W64 0)\n");
    out.push_str("def litCore1    : Pcb.Opnd CCoreD := .Lit (.Word .W64 1)\n");
    out.push_str("def litCoreTrue : Pcb.Opnd CCoreD := .Lit (.Bool true)\n");
    out.push_str("def litMir0     : Pcb.Opnd CMirD  := .Lit (.Word64 .W64 0)\n");
    out.push_str("def litMir1     : Pcb.Opnd CMirD  := .Lit (.Word64 .W64 1)\n");
    out.push_str("def litMirTrue  : Pcb.Opnd CMirD  := .Lit (.Bool true)\n");
    out.push_str("def litPhys0    : Pcb.Opnd CA64D  := .Lit (.Word .W64 0)\n");
    out.push_str("def litPhys1    : Pcb.Opnd CA64D  := .Lit (.Word .W64 1)\n");
    out.push_str("def litPhysTrue : Pcb.Opnd CA64D  := .Lit (.Bool true)\n\n");
    out.push_str("def srcTypes16 : Pcb.Radix Pcb.TyShape :=\n");
    out.push_str("  (Pcb.Radix.node 16 (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Bool)) (Pcb.Radix.leaf (.Unit)) (Pcb.Radix.leaf (.Ptr)) (Pcb.Radix.leaf (.Fn)) (Pcb.Radix.leaf (.Param 0)) (Pcb.Radix.leaf (.Word .W32)) (Pcb.Radix.leaf (.Slice 6)) (Pcb.Radix.leaf (.Word .W8)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)))\n");
    out.push_str("def dstTypes16 : Pcb.Radix Pcb.TyShape :=\n");
    out.push_str("  (Pcb.Radix.node 16 (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Bool)) (Pcb.Radix.leaf (.Unit)) (Pcb.Radix.leaf (.Ptr)) (Pcb.Radix.leaf (.Fn)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W32)) (Pcb.Radix.leaf (.Slice 6)) (Pcb.Radix.leaf (.Word .W8)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)) (Pcb.Radix.leaf (.Word .W64)))\n");
    out.push_str("def tyMap16 : Pcb.Radix Pcb.TyIx :=\n");
    out.push_str("  (Pcb.Radix.node 16 (Pcb.Radix.leaf (0)) (Pcb.Radix.leaf (1)) (Pcb.Radix.leaf (2)) (Pcb.Radix.leaf (3)) (Pcb.Radix.leaf (4)) (Pcb.Radix.leaf (0)) (Pcb.Radix.leaf (6)) (Pcb.Radix.leaf (7)) (Pcb.Radix.leaf (8)) (Pcb.Radix.leaf (9)) (Pcb.Radix.leaf (10)) (Pcb.Radix.leaf (11)) (Pcb.Radix.leaf (12)) (Pcb.Radix.leaf (13)) (Pcb.Radix.leaf (14)) (Pcb.Radix.leaf (15)))\n");
    out.push_str("def paramMap1 : Pcb.Radix Pcb.TyIx := Pcb.Radix.leaf 0\n\n");
    out.push_str("private theorem cCoreStep_chkSub_succ {X : Pcb.Exts} {m : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (hLt : m + 1 < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreChkSub [.Word .W64 (m + 1), .Word .W64 1] tr = .Next [.Word .W64 m] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreChkSub Pcb.evalChkBin\n");
    out.push_str("  dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hLt]; rfl\n\n");
    out.push_str("private theorem cCoreStep_or_zero_lt {X : Pcb.Exts} {n : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (hLt : n < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreOr [.Word .W64 n, .Word .W64 0] tr = .Next [.Word .W64 n] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreOr Pcb.evalWrapBin\n");
    out.push_str("  dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hLt, Nat.zero_mod, cNat_lor_zero]; rfl\n\n");
    out.push_str("private theorem cCoreStep_or_zero {X : Pcb.Exts} {n : Nat} {tr : Pcb.CoreTrace} :\n");
    out.push_str("    Pcb.coreStepOp X opCoreOr [.Word .W64 n, .Word .W64 0] tr = .Next [.Word .W64 (n % W.W64.modulus)] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreOr Pcb.evalWrapBin\n");
    out.push_str("  dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.zero_mod, cNat_lor_zero]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapSub_succ {X : Pcb.Exts} {m : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (hLt : m + 1 < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreSub [.Word .W64 (m + 1), .Word .W64 1] tr = .Next [.Word .W64 m] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreSub Pcb.evalWrapBin\n");
    out.push_str("  dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (by decide : 1 < W.W64.modulus)]\n");
    out.push_str("  have hM : m < W.W64.modulus := Nat.lt_of_succ_lt hLt\n");
    out.push_str("  have hEq : (m + 1 + W.W64.modulus - 1) % W.W64.modulus = m := by\n");
    out.push_str("    have h1 : m + 1 + W.W64.modulus - 1 = m + W.W64.modulus := by\n");
    out.push_str("      rw [Nat.add_right_comm, Nat.add_sub_cancel]\n");
    out.push_str("    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hM]\n");
    out.push_str("  rw [hEq]; rfl\n\n");
    out.push_str("private theorem cCoreStep_chkAdd_one {X : Pcb.Exts} {i : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (hLt : i + 1 < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreChkAdd [.Word .W64 i, .Word .W64 1] tr = .Next [.Word .W64 (i + 1)] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreChkAdd Pcb.evalChkBin\n");
    out.push_str("  dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hLt), Nat.mod_eq_of_lt (by decide : 1 < W.W64.modulus), Pcb.natBlt_eq_true.mpr hLt]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapAdd_one {X : Pcb.Exts} {i : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (hLt : i + 1 < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreAdd [.Word .W64 i, .Word .W64 1] tr = .Next [.Word .W64 (i + 1)] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreAdd Pcb.evalWrapBin\n");
    out.push_str("  dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hLt), Nat.mod_eq_of_lt (by decide : 1 < W.W64.modulus), Nat.mod_eq_of_lt hLt]; rfl\n\n");
    out.push_str("private class AndMem (P Q : Prop) where\n  elim : P → Q\n");
    out.push_str("private instance (priority := 100) (P : Prop) : AndMem P P := ⟨id⟩\n");
    out.push_str("private instance (priority := 50) {A B Q : Prop} [h : AndMem A Q] : AndMem (A ∧ B) Q := ⟨fun x => h.elim x.1⟩\n");
    out.push_str("private instance (priority := 40) {A B Q : Prop} [h : AndMem B Q] : AndMem (A ∧ B) Q := ⟨fun x => h.elim x.2⟩\n\n");
    out.push_str("theorem cUInt32_toNat_mod (x : UInt32) : x.toNat % W.W32.modulus = x.toNat :=\n  Nat.mod_eq_of_lt x.toBitVec.isLt\n");
    out.push_str("theorem cUInt32_toNat_lt_w64 (v : UInt32) : v.toNat < W.W64.modulus :=\n  Nat.lt_trans v.toBitVec.isLt (by decide : W.W32.modulus < W.W64.modulus)\n");
    out.push_str("theorem cUInt64_toNat_lt (u : UInt64) : u.toNat < W.W64.modulus := u.toBitVec.isLt\n");
    out.push_str("theorem cUInt64_blt_of_lt {a b : UInt64} (h : a < b) :\n");
    out.push_str("    Pcb.natBlt (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) = true := by\n");
    out.push_str("  rw [cUInt64_toNat_mod, cUInt64_toNat_mod]; exact Pcb.natBlt_eq_true.mpr h\n");
    out.push_str("theorem cUInt64_blt_of_not_lt {a b : UInt64} (h : ¬ a < b) :\n");
    out.push_str("    Pcb.natBlt (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) = false := by\n");
    out.push_str("  rw [cUInt64_toNat_mod, cUInt64_toNat_mod]; exact Pcb.natBlt_eq_false.mpr h\n");
    out.push_str("theorem cUInt64_ble_of_le {a b : UInt64} (h : a ≤ b) :\n");
    out.push_str("    Nat.ble (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) = true := by\n");
    out.push_str("  rw [cUInt64_toNat_mod, cUInt64_toNat_mod]; exact (cNat_ble_true_iff _ _).mpr h\n");
    out.push_str("theorem cUInt64_ble_of_not_le {a b : UInt64} (h : ¬ a ≤ b) :\n");
    out.push_str("    Nat.ble (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) = false := by\n");
    out.push_str("  rw [cUInt64_toNat_mod, cUInt64_toNat_mod]; exact (cNat_ble_false_iff _ _).mpr (Nat.lt_of_not_le h)\n");
    out.push_str("theorem cUInt64_beq_of_eq {a b : UInt64} (h : a = b) :\n");
    out.push_str("    Nat.beq (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) = true := by\n");
    out.push_str("  subst h; exact Nat.beq_refl _\n");
    out.push_str("theorem cUInt64_blt_of_le {a b : UInt64} (h : a ≤ b) :\n");
    out.push_str("    Pcb.natBlt (b.toNat % W.W64.modulus) (a.toNat % W.W64.modulus) = false := by\n");
    out.push_str("  rw [cUInt64_toNat_mod, cUInt64_toNat_mod]; exact Pcb.natBlt_eq_false.mpr (Nat.not_lt.mpr h)\n");
    out.push_str("theorem cUInt64_blt_of_not_le {a b : UInt64} (h : ¬ a ≤ b) :\n");
    out.push_str("    Pcb.natBlt (b.toNat % W.W64.modulus) (a.toNat % W.W64.modulus) = true := by\n");
    out.push_str("  rw [cUInt64_toNat_mod, cUInt64_toNat_mod]; exact Pcb.natBlt_eq_true.mpr (Nat.lt_of_not_le h)\n");
    out.push_str("theorem cUInt64_bne_of_eq {a b : UInt64} (h : a = b) :\n");
    out.push_str("    !(Nat.beq (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus)) = false := by\n");
    out.push_str("  subst h; rw [Nat.beq_refl]; rfl\n");
    out.push_str("theorem cUInt64_bne_of_ne {a b : UInt64} (h : ¬ a = b) :\n");
    out.push_str("    !(Nat.beq (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus)) = true := by\n");
    out.push_str("  cases hb : Nat.beq (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) with\n");
    out.push_str("  | false => rfl\n");
    out.push_str("  | true =>\n");
    out.push_str("    have h1 := Nat.eq_of_beq_eq_true hb\n");
    out.push_str("    rw [cUInt64_toNat_mod, cUInt64_toNat_mod] at h1\n");
    out.push_str("    exact absurd (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)) h\n");
    out.push_str("theorem cUInt64_beq_of_ne {a b : UInt64} (h : a ≠ b) :\n");
    out.push_str("    Nat.beq (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) = false := by\n");
    out.push_str("  cases hb : Nat.beq (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) with\n");
    out.push_str("  | false => rfl\n");
    out.push_str("  | true =>\n");
    out.push_str("    have h1 := Nat.eq_of_beq_eq_true hb\n");
    out.push_str("    rw [cUInt64_toNat_mod, cUInt64_toNat_mod] at h1\n");
    out.push_str("    exact absurd (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)) h\n");
    out.push_str("theorem cUInt64_beq_of_not_ne {a b : UInt64} (h : ¬ a ≠ b) :\n");
    out.push_str("    Nat.beq (a.toNat % W.W64.modulus) (b.toNat % W.W64.modulus) = true := by\n");
    out.push_str("  have hEq : a = b := Decidable.of_not_not h; subst hEq; exact Nat.beq_refl _\n");
    out.push_str("theorem cAdd_succ_shift {i rem n : Nat} (h : i + (rem + 1) + 1 = n) : (i + 1) + rem + 1 = n :=\n");
    out.push_str("  Eq.trans (congrArg (fun x => x + 1) (Eq.symm (Eq.trans (Eq.symm (Nat.add_assoc i rem 1))\n");
    out.push_str("    (Eq.trans (congrArg (fun x => x + 1) (Nat.add_comm i rem))\n");
    out.push_str("      (Eq.trans (Nat.add_assoc rem i 1) (Nat.add_comm rem (i + 1))))))) h\n");
    out.push_str("theorem cLt_of_add_succ_eq {a b n : Nat} (h : a + b + 1 = n) : a < n :=\n");
    out.push_str("  h ▸ Nat.lt_succ_of_le (Nat.le_add_right a b)\n");
    out.push_str("theorem cUInt64_add_u32_toNat (acc : UInt64) (v : UInt32) :\n");
    out.push_str("    ((acc.toNat % W.W64.modulus) + (v.toNat % W.W64.modulus)) % W.W64.modulus =\n");
    out.push_str("      (acc + UInt64.ofNat v.toNat).toNat := by\n");
    out.push_str("  have hV := cUInt32_toNat_lt_w64 v\n");
    out.push_str("  rw [cUInt64_toNat_mod acc, Nat.mod_eq_of_lt hV]\n");
    out.push_str("  change (acc.toNat + v.toNat) % W.W64.modulus = (acc.toNat + v.toNat % W.W64.modulus) % W.W64.modulus\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hV]\n");
    out.push_str("theorem cUInt64_xor_u32_toNat (acc : UInt64) (v : UInt32) :\n");
    out.push_str("    Nat.xor (acc.toNat % W.W64.modulus) (v.toNat % W.W64.modulus) =\n");
    out.push_str("      (acc ^^^ UInt64.ofNat v.toNat).toNat := by\n");
    out.push_str("  have hV := cUInt32_toNat_lt_w64 v\n");
    out.push_str("  rw [cUInt64_toNat_mod acc, Nat.mod_eq_of_lt hV]\n");
    out.push_str("  change Nat.xor acc.toNat v.toNat = Nat.xor acc.toNat (v.toNat % W.W64.modulus)\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hV]\n");
    out.push_str("theorem cUInt64_or_u32_toNat (acc : UInt64) (v : UInt32) :\n");
    out.push_str("    Nat.lor (acc.toNat % W.W64.modulus) (v.toNat % W.W64.modulus) =\n");
    out.push_str("      (acc ||| UInt64.ofNat v.toNat).toNat := by\n");
    out.push_str("  have hV := cUInt32_toNat_lt_w64 v\n");
    out.push_str("  rw [cUInt64_toNat_mod acc, Nat.mod_eq_of_lt hV]\n");
    out.push_str("  change Nat.lor acc.toNat v.toNat = Nat.lor acc.toNat (v.toNat % W.W64.modulus)\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hV]\n");
    out.push_str("theorem cUInt64_and_u32_toNat (acc : UInt64) (v : UInt32) :\n");
    out.push_str("    Nat.land (acc.toNat % W.W64.modulus) (v.toNat % W.W64.modulus) =\n");
    out.push_str("      (acc &&& UInt64.ofNat v.toNat).toNat := by\n");
    out.push_str("  have hV := cUInt32_toNat_lt_w64 v\n");
    out.push_str("  rw [cUInt64_toNat_mod acc, Nat.mod_eq_of_lt hV]\n");
    out.push_str("  change Nat.land acc.toNat v.toNat = Nat.land acc.toNat (v.toNat % W.W64.modulus)\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hV]\n\n");
    out.push_str("private theorem cCoreStep_widen_u32 {X : Pcb.Exts} (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreWiden [.Word .W32 v.toNat] tr = .Next [.Word .W64 v.toNat] tr := by\n");
    out.push_str("  change Pcb.Step.Next [Pcb.Val.Word .W64 (v.toNat % W.W32.modulus)] tr = Pcb.Step.Next [Pcb.Val.Word .W64 v.toNat] tr\n");
    out.push_str("  rw [cUInt32_toNat_mod v]\n\n");
    out.push_str("private theorem cCoreStep_widen_no_trap {X : Pcb.Exts} (v : Pcb.Val) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreWiden [v] tr = .Stuck ∨\n");
    out.push_str("    ∃ w : Nat, w < W.W64.modulus ∧ Pcb.coreStepOp X opCoreWiden [v] tr = .Next [.Word .W64 w] tr := by\n");
    out.push_str("  cases v with\n");
    out.push_str("  | Word wd n =>\n");
    out.push_str("    cases wd with\n");
    out.push_str("    | W32 => exact Or.inr ⟨n % W.W32.modulus, Nat.lt_trans (Nat.mod_lt n (by decide : 0 < W.W32.modulus)) (by decide : W.W32.modulus < W.W64.modulus), rfl⟩\n");
    out.push_str("    | W8 | W16 | W64 => exact Or.inl rfl\n");
    out.push_str("  | Unit | Bool _ | Ptr _ | Agg _ _ | Arr _ | Fn _ | Tok _ => exact Or.inl rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapAdd_u64_u32 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreAdd [.Word .W64 acc.toNat, .Word .W64 v.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc + UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreAdd Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [cUInt64_add_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapAdd_u32_u64 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreAdd [.Word .W64 v.toNat, .Word .W64 acc.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc + UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreAdd Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.add_comm, cUInt64_add_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapXor_u64_u32 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreXor [.Word .W64 acc.toNat, .Word .W64 v.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc ^^^ UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreXor Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [cUInt64_xor_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapXor_u32_u64 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreXor [.Word .W64 v.toNat, .Word .W64 acc.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc ^^^ UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreXor Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [show Nat.xor (v.toNat % W.W64.modulus) (acc.toNat % W.W64.modulus) = Nat.xor (acc.toNat % W.W64.modulus) (v.toNat % W.W64.modulus) from Nat.xor_comm _ _, cUInt64_xor_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapOr_u64_u32 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreOr [.Word .W64 acc.toNat, .Word .W64 v.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc ||| UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreOr Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [cUInt64_or_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapOr_u32_u64 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreOr [.Word .W64 v.toNat, .Word .W64 acc.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc ||| UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreOr Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [show Nat.lor (v.toNat % W.W64.modulus) (acc.toNat % W.W64.modulus) = Nat.lor (acc.toNat % W.W64.modulus) (v.toNat % W.W64.modulus) from Nat.or_comm _ _, cUInt64_or_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapAnd_u64_u32 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreAnd [.Word .W64 acc.toNat, .Word .W64 v.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc &&& UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreAnd Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [cUInt64_and_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_wrapAnd_u32_u64 {X : Pcb.Exts} (acc : UInt64) (v : UInt32) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreAnd [.Word .W64 v.toNat, .Word .W64 acc.toNat] tr =\n");
    out.push_str("      .Next [.Word .W64 (acc &&& UInt64.ofNat v.toNat).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreAnd Pcb.evalWrapBin; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [show Nat.land (v.toNat % W.W64.modulus) (acc.toNat % W.W64.modulus) = Nat.land (acc.toNat % W.W64.modulus) (v.toNat % W.W64.modulus) from Nat.and_comm _ _, cUInt64_and_u32_toNat]; rfl\n\n");
    out.push_str("private theorem cCoreStep_cmpLt_lt {X : Pcb.Exts} {a b : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (ha : a < W.W64.modulus) (hb : b < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreCmpLt [.Word .W64 a, .Word .W64 b] tr = .Next [.Bool (Pcb.natBlt a b)] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreCmpLt Pcb.evalCmp; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; rfl\n\n");
    out.push_str("private theorem cCoreStep_cmpLe_lt {X : Pcb.Exts} {a b : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (ha : a < W.W64.modulus) (hb : b < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreCmpLe [.Word .W64 a, .Word .W64 b] tr = .Next [.Bool (Nat.ble a b)] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreCmpLe Pcb.evalCmp; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; rfl\n\n");
    out.push_str("private theorem cCoreStep_cmpLt_mod {X : Pcb.Exts} {a b : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (ha : a < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreCmpLt [.Word .W64 a, .Word .W64 b] tr = .Next [.Bool (Pcb.natBlt a (b % W.W64.modulus))] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreCmpLt Pcb.evalCmp; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt ha]; rfl\n\n");
    out.push_str("private theorem cCoreStep_cmpLe_mod {X : Pcb.Exts} {a b : Nat} {tr : Pcb.CoreTrace}\n");
    out.push_str("    (hb : b < W.W64.modulus) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreCmpLe [.Word .W64 a, .Word .W64 b] tr = .Next [.Bool (Nat.ble (a % W.W64.modulus) b)] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreCmpLe Pcb.evalCmp; dsimp only [W.beq, Bool.and_self]\n");
    out.push_str("  rw [Nat.mod_eq_of_lt hb]; rfl\n\n");
    out.push_str("private theorem cCoreStep_index_slice32_elem {X : Pcb.Exts}\n");
    out.push_str("    (xs : List UInt32) (m : Nat) (hm : m < xs.length) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreIndex [Machine.sliceU32ToVal xs, .Word .W64 m] tr =\n");
    out.push_str("      .Next [.Word .W32 (xs[m]'hm).toNat] tr := by\n");
    out.push_str("  unfold Pcb.coreStepOp opCoreIndex Machine.sliceU32ToVal\n");
    out.push_str("  dsimp only\n");
    out.push_str("  rw [Machine.sliceU32ToValRadix_size xs, Pcb.natBlt_eq_true.mpr hm, Machine.sliceU32ToVal_get_eq xs m hm]; rfl\n\n");
    out.push_str("private theorem cCoreStep_index_no_trap {X : Pcb.Exts}\n");
    out.push_str("    (vr : Pcb.ValRadix) (m : Nat) (hm : m < vr.size) (tr : Pcb.CoreTrace) :\n");
    out.push_str("    Pcb.coreStepOp X opCoreIndex [.Arr vr, .Word .W64 m] tr = .Stuck ∨\n");
    out.push_str("    ∃ v : Pcb.Val, Pcb.coreStepOp X opCoreIndex [.Arr vr, .Word .W64 m] tr = .Next [v] tr := by\n");
    out.push_str("  have hStep : Pcb.coreStepOp X opCoreIndex [.Arr vr, .Word .W64 m] tr =\n");
    out.push_str("      if Pcb.natBlt m vr.size then\n");
    out.push_str("        match vr.get m with\n");
    out.push_str("        | some v => if Pcb.valHasTokBool v then .Stuck else .Next [v] tr\n");
    out.push_str("        | none => .Stuck\n");
    out.push_str("      else .Trap .Bounds := rfl\n");
    out.push_str("  rw [hStep, Pcb.natBlt_eq_true.mpr hm]\n");
    out.push_str("  cases vr.get m with\n");
    out.push_str("  | none => exact Or.inl rfl\n");
    out.push_str("  | some v =>\n");
    out.push_str("    cases hTok : Pcb.valHasTokBool v with\n");
    out.push_str("    | true => dsimp only [↓reduceIte]; rw [hTok]; exact Or.inl rfl\n");
    out.push_str("    | false => dsimp only [↓reduceIte]; rw [hTok]; exact Or.inr ⟨v, rfl⟩\n\n");
}

// ---- General Acyclic Symbolic Evaluator & `AsmFn` Eligibility Check (Zero Hardcoded Names) ----------

fn pcc_op_is_sym_supported(op: PccOp) -> bool {
    match op {
        PccOp::WrapAdd | PccOp::WrapSub | PccOp::WrapMul | PccOp::WrapAnd | PccOp::WrapOr
        | PccOp::WrapXor | PccOp::CmpEq | PccOp::CmpNe | PccOp::CmpLt | PccOp::CmpLe
        | PccOp::Select => true,
        _ => false,
    }
}

fn has_frame_ops(a: &PccFunArtifact) -> bool {
    for bi in 0usize..a.blocks.len() {
        let blk = &a.blocks[bi];
        for ii in 0usize..blk.body.len() {
            if pcc_op_is_frame(blk.body[ii].mir_op) {
                return true;
            }
        }
    }
    false
}

fn can_prove_wf_rfl(a: &PccFunArtifact) -> bool {
    if a.blocks.len() == 0usize || has_frame_ops(a) || !a.callees.is_empty() || !a.externs.is_empty() {
        return false;
    }
    for bi in 0usize..a.blocks.len() {
        let blk = &a.blocks[bi];
        for ii in 0usize..blk.body.len() {
            match blk.body[ii].src_op {
                PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32
                | PccOp::SliceCopy | PccOp::CallDirect(_) | PccOp::CallExtern(_)
                | PccOp::FrameSave(_, _) | PccOp::FrameRestore(_, _) | PccOp::FrameAdj(_)
                | PccOp::LdrPhys(_, _, _) | PccOp::StrPhys(_, _, _)
                | PccOp::LoadMem(_) | PccOp::StoreMem(_) => return false,
                _ => {}
            }
        }
        match &blk.term {
            PccTerm::Branch { cond, .. } => {
                match *cond {
                    PccOpnd::Res(r) => {
                        let ri = r as usize;
                        if ri >= blk.body.len() || !pcc_op_is_cmp(blk.body[ri].src_op) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            PccTerm::Switch { .. } => return false,
            _ => {}
        }
    }
    true
}

fn is_acyclic_sym_eval_supported(a: &PccFunArtifact) -> bool {
    let n = a.blocks.len();
    if n == 0usize || n > 16usize { return false; }
    for bi in 0usize..n {
        let blk = &a.blocks[bi];
        if (blk.blk_id as usize) != bi { return false; }
        for ii in 0usize..blk.body.len() {
            let inst = &blk.body[ii];
            if inst.src_op != inst.mir_op || !pcc_op_is_sym_supported(inst.src_op) {
                return false;
            }
        }
        match &blk.term {
            PccTerm::Return(vs) => {
                if vs.len() != 1usize { return false; }
            }
            PccTerm::Jump(e) => {
                if (e.to as usize) <= bi || (e.to as usize) >= n { return false; }
            }
            PccTerm::Branch { cond: _, t_edge, f_edge } => {
                if (t_edge.to as usize) <= bi || (t_edge.to as usize) >= n { return false; }
                if (f_edge.to as usize) <= bi || (f_edge.to as usize) >= n { return false; }
            }
            PccTerm::Switch { .. } => return false,
        }
    }
    true
}

fn is_asmfn_eligible(a: &PccFunArtifact) -> bool {
    if !a.all_u64_sig || a.arity < 1u32 || a.arity > 8u32 || a.ret_arity != 1u32 || a.sites.len() != 0usize {
        return false;
    }
    if has_frame_ops(a) || !a.callees.is_empty() || !a.externs.is_empty() {
        return false;
    }
    if a.param_names.len() != (a.arity as usize) || a.ret_name.is_empty() || a.ens_expr_lean.is_empty() {
        return false;
    }
    if a.blk_param_regs.len() != a.blocks.len() || !can_prove_wf_rfl(a) || !is_acyclic_sym_eval_supported(a) {
        return false;
    }
    // Entry block 0 must take its `arity` u64 arguments in AAPCS64 `x0..x{arity-1}`
    if a.blk_param_regs.len() == 0usize || a.blk_param_regs[0usize].0 != 0u32 {
        return false;
    }
    let e0 = &a.blk_param_regs[0usize].1;
    if e0.len() != (a.arity as usize) {
        return false;
    }
    for i in 0usize..(a.arity as usize) {
        if e0[i] != u32::truncate(i) {
            return false;
        }
    }
    let has_tactile_branch_proof = match &a.tactile_proof_meta {
        Option::Some(meta) => {
            meta.kind == TactileContractProofKind::BranchGuards
                && !meta.branches.is_empty()
                && meta.param_names.len() == (a.arity as usize)
                && !meta.kernel_top_const.is_empty()
        }
        Option::None => false,
    };
    has_tactile_branch_proof
}

// ---- General Syntax-Directed `&[u32]` Loop CFG Analyzer & Proof Emitter -----------------------------

#[derive(Copy, Clone, Eq)]
enum SliceSymKind {
    Slice,
    Len,
    Counter,
    CounterDec,
    CounterInc,
    Elem32,
    Elem64,
    Accum,
    AccumNext,
    Const(u64),
    CmpLtCounterLen,
    CmpLeLenCounter,
    CmpLtZeroLen,
    CmpLeLenZero,
    CmpEqElem(u64),
    CmpNeElem(u64),
    OtherW64,
}

struct SliceLoopPlan {
    loop_head: usize,
    head_roles: Vec<SliceSymKind>,
    step_blks: usize,
    max_exit_blks: usize,
}

impl Drop for SliceLoopPlan {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SliceLoopPlan { loop_head: _, head_roles, step_blks: _, max_exit_blks: _ } = self;
        let _ = head_roles;
    }
}

fn eval_slice_opnd_kind(o: PccOpnd, params: &[SliceSymKind], res: &[SliceSymKind]) -> SliceSymKind {
    match o {
        PccOpnd::Param(k) => {
            if (k as usize) < params.len() { params[k as usize] } else { SliceSymKind::OtherW64 }
        }
        PccOpnd::Res(r) => {
            if (r as usize) < res.len() { res[r as usize] } else { SliceSymKind::OtherW64 }
        }
        PccOpnd::Lit0 => SliceSymKind::Const(0u64),
        PccOpnd::Lit1 => SliceSymKind::Const(1u64),
        PccOpnd::LitU64(v) => SliceSymKind::Const(v),
        PccOpnd::LitBool(_) => SliceSymKind::OtherW64,
    }
}

fn eval_slice_inst_kind(
    op: PccOp,
    args: &[PccOpnd],
    params: &[SliceSymKind],
    res: &[SliceSymKind],
) -> SliceSymKind {
    match op {
        PccOp::SliceCopy => {
            if args.len() >= 1usize { eval_slice_opnd_kind(args[0usize], params, res) } else { SliceSymKind::Slice }
        }
        PccOp::MovConst(c) => SliceSymKind::Const(c),
        PccOp::MovReg => {
            if args.len() >= 1usize { eval_slice_opnd_kind(args[0usize], params, res) } else { SliceSymKind::OtherW64 }
        }
        PccOp::WrapOr => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if a1 == SliceSymKind::Const(0u64) {
                    return a0;
                }
                if a0 == SliceSymKind::Const(0u64) {
                    return a1;
                }
                if (a0 == SliceSymKind::Accum && a1 == SliceSymKind::Elem64)
                    || (a0 == SliceSymKind::Elem64 && a1 == SliceSymKind::Accum)
                {
                    return SliceSymKind::AccumNext;
                }
            }
            SliceSymKind::OtherW64
        }
        PccOp::ChkSub | PccOp::WrapSub => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if a0 == SliceSymKind::Counter && a1 == SliceSymKind::Const(1u64) {
                    return SliceSymKind::CounterDec;
                }
            }
            SliceSymKind::OtherW64
        }
        PccOp::ChkAdd | PccOp::WrapAdd => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if (a0 == SliceSymKind::Counter && a1 == SliceSymKind::Const(1u64))
                    || (a0 == SliceSymKind::Const(1u64) && a1 == SliceSymKind::Counter)
                {
                    return SliceSymKind::CounterInc;
                }
                if (a0 == SliceSymKind::Accum && a1 == SliceSymKind::Elem64)
                    || (a0 == SliceSymKind::Elem64 && a1 == SliceSymKind::Accum)
                {
                    return SliceSymKind::AccumNext;
                }
            }
            SliceSymKind::OtherW64
        }
        PccOp::WrapXor | PccOp::WrapAnd => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if (a0 == SliceSymKind::Accum && a1 == SliceSymKind::Elem64)
                    || (a0 == SliceSymKind::Elem64 && a1 == SliceSymKind::Accum)
                {
                    return SliceSymKind::AccumNext;
                }
            }
            SliceSymKind::OtherW64
        }
        PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => SliceSymKind::Elem32,
        PccOp::Widen => SliceSymKind::Elem64,
        PccOp::CmpLt => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if (a0 == SliceSymKind::CounterInc || a0 == SliceSymKind::Counter) && a1 == SliceSymKind::Len {
                    return SliceSymKind::CmpLtCounterLen;
                }
                if a0 == SliceSymKind::Const(0u64) && a1 == SliceSymKind::Len {
                    return SliceSymKind::CmpLtZeroLen;
                }
            }
            SliceSymKind::OtherW64
        }
        PccOp::CmpLe => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if a0 == SliceSymKind::Len && (a1 == SliceSymKind::CounterInc || a1 == SliceSymKind::Counter) {
                    return SliceSymKind::CmpLeLenCounter;
                }
                if a0 == SliceSymKind::Len && a1 == SliceSymKind::Const(0u64) {
                    return SliceSymKind::CmpLeLenZero;
                }
            }
            SliceSymKind::OtherW64
        }
        PccOp::CmpEq => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if (a0 == SliceSymKind::Elem32 || a0 == SliceSymKind::Elem64) {
                    if let SliceSymKind::Const(c) = a1 { return SliceSymKind::CmpEqElem(c); }
                }
                if (a1 == SliceSymKind::Elem32 || a1 == SliceSymKind::Elem64) {
                    if let SliceSymKind::Const(c) = a0 { return SliceSymKind::CmpEqElem(c); }
                }
            }
            SliceSymKind::OtherW64
        }
        PccOp::CmpNe => {
            if args.len() == 2usize {
                let a0 = eval_slice_opnd_kind(args[0usize], params, res);
                let a1 = eval_slice_opnd_kind(args[1usize], params, res);
                if (a0 == SliceSymKind::Elem32 || a0 == SliceSymKind::Elem64) {
                    if let SliceSymKind::Const(c) = a1 { return SliceSymKind::CmpNeElem(c); }
                }
                if (a1 == SliceSymKind::Elem32 || a1 == SliceSymKind::Elem64) {
                    if let SliceSymKind::Const(c) = a0 { return SliceSymKind::CmpNeElem(c); }
                }
            }
            SliceSymKind::OtherW64
        }
        _ => SliceSymKind::OtherW64,
    }
}

fn find_edge_to_head(blocks: &[PccBlock], cur: usize, head: usize, fuel: usize) -> Option<Vec<PccOpnd>> with Alloc
    decreases fuel
{
    if fuel == 0usize || cur >= blocks.len() { return Option::None; }
    let blk = &blocks[cur];
    match &blk.term {
        PccTerm::Jump(e) => {
            if (e.to as usize) == head {
                let mut v: Vec<PccOpnd> = Vec::with_capacity(e.args.len());
                for i in 0usize..e.args.len() { v.push(e.args[i]); }
                Option::Some(v)
            } else {
                Option::None
            }
        }
        PccTerm::Branch { cond: _, t_edge, f_edge } => {
            if (t_edge.to as usize) == head {
                let mut v: Vec<PccOpnd> = Vec::with_capacity(t_edge.args.len());
                for i in 0usize..t_edge.args.len() { v.push(t_edge.args[i]); }
                return Option::Some(v);
            }
            if (f_edge.to as usize) == head {
                let mut v: Vec<PccOpnd> = Vec::with_capacity(f_edge.args.len());
                for i in 0usize..f_edge.args.len() { v.push(f_edge.args[i]); }
                return Option::Some(v);
            }
            Option::None
        }
        PccTerm::Switch { scrut: _, arms, default } => {
            if (default.to as usize) == head {
                let mut v: Vec<PccOpnd> = Vec::with_capacity(default.args.len());
                for i in 0usize..default.args.len() { v.push(default.args[i]); }
                return Option::Some(v);
            }
            for ai in 0usize..arms.len() {
                if (arms[ai].1.to as usize) == head {
                    let e = &arms[ai].1;
                    let mut v: Vec<PccOpnd> = Vec::with_capacity(e.args.len());
                    for i in 0usize..e.args.len() { v.push(e.args[i]); }
                    return Option::Some(v);
                }
            }
            Option::None
        }
        PccTerm::Return(_) => Option::None,
    }
}

fn compute_back_edge_depth(blocks: &[PccBlock], cur: usize, head: usize, depth: usize, fuel: usize) -> Option<usize>
    decreases fuel
{
    if fuel == 0usize || cur >= blocks.len() { return Option::None; }
    match &blocks[cur].term {
        PccTerm::Return(_) => Option::None,
        PccTerm::Jump(e) => {
            if (e.to as usize) == head { Option::Some(depth + 1usize) }
            else { compute_back_edge_depth(blocks, e.to as usize, head, depth + 1usize, fuel - 1usize) }
        }
        PccTerm::Branch { cond: _, t_edge, f_edge } => {
            if (t_edge.to as usize) == head { return Option::Some(depth + 1usize); }
            if (f_edge.to as usize) == head { return Option::Some(depth + 1usize); }
            if let Option::Some(d) = compute_back_edge_depth(blocks, t_edge.to as usize, head, depth + 1usize, fuel - 1usize) {
                return Option::Some(d);
            }
            compute_back_edge_depth(blocks, f_edge.to as usize, head, depth + 1usize, fuel - 1usize)
        }
        PccTerm::Switch { scrut: _, arms, default } => {
            if (default.to as usize) == head { return Option::Some(depth + 1usize); }
            for ai in 0usize..arms.len() {
                if (arms[ai].1.to as usize) == head { return Option::Some(depth + 1usize); }
            }
            for ai in 0usize..arms.len() {
                if let Option::Some(d) = compute_back_edge_depth(blocks, arms[ai].1.to as usize, head, depth + 1usize, fuel - 1usize) {
                    return Option::Some(d);
                }
            }
            compute_back_edge_depth(blocks, default.to as usize, head, depth + 1usize, fuel - 1usize)
        }
    }
}

fn compute_exit_depth(blocks: &[PccBlock], cur: usize, head: usize, fuel: usize) -> usize
    decreases fuel
{
    if fuel == 0usize || cur >= blocks.len() { return 0usize; }
    match &blocks[cur].term {
        PccTerm::Return(_) => 1usize,
        PccTerm::Jump(e) => {
            if (e.to as usize) == head { 0usize }
            else {
                let d = compute_exit_depth(blocks, e.to as usize, head, fuel - 1usize);
                if d > 0usize { d + 1usize } else { 0usize }
            }
        }
        PccTerm::Branch { cond: _, t_edge, f_edge } => {
            let dt = if (t_edge.to as usize) == head { 0usize } else { compute_exit_depth(blocks, t_edge.to as usize, head, fuel - 1usize) };
            let df = if (f_edge.to as usize) == head { 0usize } else { compute_exit_depth(blocks, f_edge.to as usize, head, fuel - 1usize) };
            let mx = if dt > df { dt } else { df };
            if mx > 0usize { mx + 1usize } else { 0usize }
        }
        PccTerm::Switch { scrut: _, arms, default } => {
            let mut mx = if (default.to as usize) == head { 0usize } else { compute_exit_depth(blocks, default.to as usize, head, fuel - 1usize) };
            for ai in 0usize..arms.len() {
                let to = arms[ai].1.to as usize;
                if to != head {
                    let da = compute_exit_depth(blocks, to, head, fuel - 1usize);
                    if da > mx { mx = da; }
                }
            }
            if mx > 0usize { mx + 1usize } else { 0usize }
        }
    }
}

fn analyze_slice_loop_cfg(a: &PccFunArtifact, meta: &TactileLoopProofMeta) -> Option<SliceLoopPlan> with Alloc {
    let n = a.blocks.len();
    if n < 2usize { return Option::None; }
    for bi in 0usize..n {
        if (a.blocks[bi].blk_id as usize) != bi { return Option::None; }
    }
    // Locate the unique loop header from `a.head_blks` or CFG back-edges.
    let mut head_opt: Option<usize> = Option::None;
    for hi in 0usize..a.head_blks.len() {
        let h = a.head_blks[hi] as usize;
        if h > 0usize && h < n {
            head_opt = Option::Some(h);
            break;
        }
    }
    if head_opt.is_none() {
        for bi in 0usize..n {
            match &a.blocks[bi].term {
                PccTerm::Jump(e) => {
                    if (e.to as usize) <= bi && (e.to as usize) > 0usize { head_opt = Option::Some(e.to as usize); }
                }
                PccTerm::Branch { cond: _, t_edge, f_edge } => {
                    if (t_edge.to as usize) <= bi && (t_edge.to as usize) > 0usize { head_opt = Option::Some(t_edge.to as usize); }
                    if (f_edge.to as usize) <= bi && (f_edge.to as usize) > 0usize { head_opt = Option::Some(f_edge.to as usize); }
                }
                PccTerm::Switch { scrut: _, arms, default } => {
                    if (default.to as usize) <= bi && (default.to as usize) > 0usize { head_opt = Option::Some(default.to as usize); }
                    for ai in 0usize..arms.len() {
                        if (arms[ai].1.to as usize) <= bi && (arms[ai].1.to as usize) > 0usize {
                            head_opt = Option::Some(arms[ai].1.to as usize);
                        }
                    }
                }
                PccTerm::Return(_) => {}
            }
        }
    }
    let Option::Some(loop_head) = head_opt else { return Option::None; };
    if loop_head == 0usize || loop_head >= n { return Option::None; }

    // Trace entry block 0 (`[Slice, Len]`) to classify each parameter passed into `loop_head`.
    let mut p0: Vec<SliceSymKind> = Vec::with_capacity(2usize);
    p0.push(SliceSymKind::Slice);
    p0.push(SliceSymKind::Len);
    let blk0 = &a.blocks[0usize];
    let mut r0: Vec<SliceSymKind> = Vec::with_capacity(blk0.body.len());
    for ii in 0usize..blk0.body.len() {
        r0.push(eval_slice_inst_kind(blk0.body[ii].src_op, blk0.body[ii].args.as_slice(), p0.as_slice(), r0.as_slice()));
    }
    if let PccTerm::Switch { scrut: PccOpnd::Param(1u32), .. } = &blk0.term {
        return Option::None;
    }
    let Option::Some(entry_args) = find_edge_to_head(a.blocks.as_slice(), 0usize, loop_head, 4usize) else {
        return Option::None;
    };
    let h_np = a.blocks[loop_head].num_params as usize;
    if entry_args.len() != h_np { return Option::None; }

    let mut head_roles: Vec<SliceSymKind> = Vec::with_capacity(h_np);
    for pi in 0usize..h_np {
        let is_sl = loop_head < a.blk_param_is_slice.len()
            && pi < a.blk_param_is_slice[loop_head].len()
            && a.blk_param_is_slice[loop_head][pi];
        let k = eval_slice_opnd_kind(entry_args[pi], p0.as_slice(), r0.as_slice());
        if is_sl || k == SliceSymKind::Slice {
            head_roles.push(SliceSymKind::Slice);
        } else if k == SliceSymKind::Len {
            match meta.loop_dir {
                TactileLoopDir::BackwardDec => head_roles.push(SliceSymKind::Counter),
                TactileLoopDir::ForwardInc => head_roles.push(SliceSymKind::Len),
            }
        } else {
            head_roles.push(k);
        }
    }

    // For `ForwardInc`, distinguish `Counter` (index of `Index*` or arg of `ChkAdd/WrapAdd(_, 1)`) from `Accum`.
    if meta.loop_dir == TactileLoopDir::ForwardInc {
        let hblk = &a.blocks[loop_head];
        let mut ctr_param: Option<usize> = Option::None;
        for ii in 0usize..hblk.body.len() {
            let ins = &hblk.body[ii];
            match ins.src_op {
                PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => {
                    if ins.args.len() >= 2usize {
                        if let PccOpnd::Param(kp) = ins.args[1usize] {
                            ctr_param = Option::Some(kp as usize);
                        }
                    }
                }
                PccOp::ChkAdd | PccOp::WrapAdd => {
                    if ins.args.len() == 2usize {
                        if ins.args[1usize] == PccOpnd::Lit1 {
                            if let PccOpnd::Param(kp) = ins.args[0usize] {
                                ctr_param = Option::Some(kp as usize);
                            }
                        } else if ins.args[0usize] == PccOpnd::Lit1 {
                            if let PccOpnd::Param(kp) = ins.args[1usize] {
                                ctr_param = Option::Some(kp as usize);
                            }
                        }
                    }
                }
                PccOp::CmpLt => {
                    if ins.args.len() == 2usize {
                        if let PccOpnd::Param(kp) = ins.args[0usize] {
                            let idx = kp as usize;
                            if idx < head_roles.len() && head_roles[idx] != SliceSymKind::Len && head_roles[idx] != SliceSymKind::Slice {
                                ctr_param = Option::Some(idx);
                            }
                        }
                    }
                }
                PccOp::CmpLe => {
                    if ins.args.len() == 2usize {
                        if let PccOpnd::Param(kp) = ins.args[1usize] {
                            let idx = kp as usize;
                            if idx < head_roles.len() && head_roles[idx] != SliceSymKind::Len && head_roles[idx] != SliceSymKind::Slice {
                                ctr_param = Option::Some(idx);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let Option::Some(cp) = ctr_param else { return Option::None; };
        if cp >= h_np { return Option::None; }
        head_roles.update(cp, |slot| *slot = SliceSymKind::Counter);
        let mut found_acc = false;
        for pi in 0usize..h_np {
            if pi != cp {
                if let SliceSymKind::Const(c) = head_roles[pi] {
                    if c == meta.accum_init {
                        head_roles.update(pi, |slot| *slot = SliceSymKind::Accum);
                        found_acc = true;
                        break;
                    }
                }
            }
        }
        if !found_acc { return Option::None; }
    }

    let Option::Some(step_blks) = compute_back_edge_depth(a.blocks.as_slice(), loop_head, loop_head, 0usize, 16usize) else {
        return Option::None;
    };
    let exit_from_entry = compute_exit_depth(a.blocks.as_slice(), 0usize, loop_head, 16usize);
    let exit_from_head = compute_exit_depth(a.blocks.as_slice(), loop_head, loop_head, 16usize);
    let exit_e_sub = if exit_from_entry > 1usize { exit_from_entry - 1usize } else { 1usize };
    let exit_h_sub = if exit_from_head > step_blks { exit_from_head - step_blks } else { 1usize };
    let max_exit_blks = if exit_e_sub > exit_h_sub { exit_e_sub } else { exit_h_sub };

    Option::Some(SliceLoopPlan {
        loop_head,
        head_roles,
        step_blks,
        max_exit_blks,
    })
}

fn infer_early_exit_val(a: &PccFunArtifact, m: &TactileLoopProofMeta) -> Option<u64> with Alloc {
    if m.early_exit_eq_val.is_some() {
        return m.early_exit_eq_val;
    }
    let Option::Some(plan) = analyze_slice_loop_cfg(a, m) else {
        return Option::None;
    };
    if plan.loop_head >= a.blocks.len() {
        return Option::None;
    }
    match &a.blocks[plan.loop_head].term {
        PccTerm::Switch { scrut: _, arms, default: _ } => {
            if !arms.is_empty() {
                Option::Some(arms[0usize].0)
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

fn is_slice_u32_asmfn_eligible(a: &PccFunArtifact) -> bool with Alloc {
    if !a.is_slice_u32_sig || !a.has_loop || has_frame_ops(a) || !a.callees.is_empty() || !a.externs.is_empty() {
        return false;
    }
    if a.arity != 2u32 || a.ret_arity != 1u32 {
        return false;
    }
    if a.kernel_eq_lean_const.is_empty() || a.kernel_prefix_lean_const.is_empty() {
        return false;
    }
    if a.blocks.is_empty() || a.blk_param_regs.len() != a.blocks.len() || a.blk_param_is_slice.len() != a.blocks.len() {
        return false;
    }
    if a.blk_param_regs[0usize].0 != 0u32 || a.blk_param_regs[0usize].1.len() != 2usize {
        return false;
    }
    if a.blk_param_regs[0usize].1[0usize] != 0u32 || a.blk_param_regs[0usize].1[1usize] != 1u32 {
        return false;
    }
    if a.blk_param_is_slice[0usize].len() != 2usize {
        return false;
    }
    if !a.blk_param_is_slice[0usize][0usize] || a.blk_param_is_slice[0usize][1usize] {
        return false;
    }
    let Option::Some(m) = &a.tactile_proof_meta else {
        return false;
    };
    if m.kind != TactileContractProofKind::CountedWhileLoop {
        return false;
    }
    match m.loop_dir {
        TactileLoopDir::BackwardDec => {
            if infer_early_exit_val(a, m).is_none() { return false; }
        }
        TactileLoopDir::ForwardInc => {
            if m.accum_op == TactileLoopAccumOp::None { return false; }
        }
    }
    analyze_slice_loop_cfg(a, m).is_some()
}

fn sym_opnd_expr(o: PccOpnd, params: &[String], res: &[String]) -> String with Alloc {
    match o {
        PccOpnd::Param(k) => {
            if (k as usize) < params.len() { params[k as usize].clone() } else { String::from_str("0") }
        }
        PccOpnd::Res(k) => {
            if (k as usize) < res.len() { res[k as usize].clone() } else { String::from_str("0") }
        }
        PccOpnd::Lit0 => String::from_str("0"),
        PccOpnd::Lit1 => String::from_str("1"),
        PccOpnd::LitU64(v) => {
            let mut s = String::new();
            push_u64_dec(&mut s, v);
            s
        }
        PccOpnd::LitBool(b) => {
            if b { String::from_str("true") } else { String::from_str("false") }
        }
    }
}

fn sym_inst_expr(op: PccOp, args: &[PccOpnd], params: &[String], res: &[String]) -> String with Alloc {
    let mut s = String::new();
    match op {
        PccOp::CmpEq => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("(Nat.beq ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus))");
        }
        PccOp::CmpNe => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("(!(Nat.beq ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus)))");
        }
        PccOp::CmpLt => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("(Pcb.natBlt ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus))");
        }
        PccOp::CmpLe => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("(Nat.ble ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus))");
        }
        PccOp::WrapAdd => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("((("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) + (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus)) % W.W64.modulus)");
        }
        PccOp::WrapSub => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("(((("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) + W.W64.modulus) - (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus)) % W.W64.modulus)");
        }
        PccOp::WrapMul => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("((("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) * (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus)) % W.W64.modulus)");
        }
        PccOp::WrapAnd => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("(Nat.land ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus))");
        }
        PccOp::WrapOr => {
            let a = sym_opnd_expr(args[0usize], params, res);
            if args[1usize] == PccOpnd::Lit0 {
                s.push_str("(Nat.lor ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) 0)");
            } else {
                let b = sym_opnd_expr(args[1usize], params, res);
                s.push_str("(Nat.lor ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) (");
                s.push_str(b.as_str()); s.push_str(" % W.W64.modulus))");
            }
        }
        PccOp::WrapXor => {
            let a = sym_opnd_expr(args[0usize], params, res);
            let b = sym_opnd_expr(args[1usize], params, res);
            s.push_str("(Nat.xor ("); s.push_str(a.as_str()); s.push_str(" % W.W64.modulus) (");
            s.push_str(b.as_str()); s.push_str(" % W.W64.modulus))");
        }
        PccOp::Select => {
            let c = sym_opnd_expr(args[0usize], params, res);
            let t = sym_opnd_expr(args[1usize], params, res);
            let f = sym_opnd_expr(args[2usize], params, res);
            s.push_str("(match "); s.push_str(c.as_str()); s.push_str(" with | true => ");
            s.push_str(t.as_str()); s.push_str(" | false => "); s.push_str(f.as_str()); s.push_str(")");
        }
        _ => s.push_str("0"),
    }
    s
}

fn emit_sym_eval_expr(
    out: &mut String,
    blocks: &[PccBlock],
    blk_id: usize,
    params: &[String],
    is_out: bool,
    fuel: usize,
) with Alloc
    decreases fuel
{
    if fuel == 0usize || blk_id >= blocks.len() {
        if is_out { out.push_str("none"); } else { out.push_str("0"); }
        return;
    }
    let blk = &blocks[blk_id];
    let mut res: Vec<String> = Vec::with_capacity(blk.body.len());
    for ii in 0usize..blk.body.len() {
        let inst = &blk.body[ii];
        res.push(sym_inst_expr(inst.src_op, inst.args.as_slice(), params, res.as_slice()));
    }
    match &blk.term {
        PccTerm::Return(vs) => {
            let rv = sym_opnd_expr(vs[0usize], params, res.as_slice());
            if is_out {
                out.push_str("some (.Ret [.Word .W64 ");
                out.push_str(rv.as_str());
                out.push_str("] tr)");
            } else {
                out.push_str(rv.as_str());
            }
        }
        PccTerm::Jump(e) => {
            let mut next_p: Vec<String> = Vec::with_capacity(e.args.len());
            for ai in 0usize..e.args.len() {
                next_p.push(sym_opnd_expr(e.args[ai], params, res.as_slice()));
            }
            emit_sym_eval_expr(out, blocks, e.to as usize, next_p.as_slice(), is_out, fuel - 1usize);
        }
        PccTerm::Branch { cond, t_edge, f_edge } => {
            let ce = sym_opnd_expr(*cond, params, res.as_slice());
            let mut tp: Vec<String> = Vec::with_capacity(t_edge.args.len());
            for ai in 0usize..t_edge.args.len() {
                tp.push(sym_opnd_expr(t_edge.args[ai], params, res.as_slice()));
            }
            let mut fp: Vec<String> = Vec::with_capacity(f_edge.args.len());
            for ai in 0usize..f_edge.args.len() {
                fp.push(sym_opnd_expr(f_edge.args[ai], params, res.as_slice()));
            }
            out.push_str("(match ");
            out.push_str(ce.as_str());
            out.push_str(" with | true => ");
            emit_sym_eval_expr(out, blocks, t_edge.to as usize, tp.as_slice(), is_out, fuel - 1usize);
            out.push_str(" | false => ");
            emit_sym_eval_expr(out, blocks, f_edge.to as usize, fp.as_slice(), is_out, fuel - 1usize);
            out.push_str(")");
        }
        PccTerm::Switch { .. } => {
            if is_out { out.push_str("none"); } else { out.push_str("0"); }
        }
    }
}

fn push_indent(out: &mut String, n: usize) with Alloc {
    for _ in 0usize..n {
        out.push_str("  ");
    }
}

fn format_word_val_list(exprs: &[String]) -> String with Alloc {
    let mut s = String::from_str("[");
    for i in 0usize..exprs.len() {
        if i > 0usize { s.push_str(", "); }
        s.push_str(".Word .W64 ");
        s.push_str(exprs[i].as_str());
    }
    s.push_str("]");
    s
}

fn emit_run_eq_sym_proof(
    out: &mut String,
    pfx: &str,
    prog_sfx: &str,
    fun_sfx: &str,
    fid: u64,
    blocks: &[PccBlock],
    blk_id: usize,
    params: &[String],
    fuel_rem: usize,
    is_entry: bool,
    indent: usize,
) with Alloc
    decreases fuel_rem
{
    if fuel_rem == 0usize || blk_id >= blocks.len() {
        return;
    }
    let blk = &blocks[blk_id];
    let np = blk.num_params as usize;
    let total = np + blk.body.len();
    let d: u64 = if total <= 1usize { 0u64 } else if total <= 16usize { 1u64 } else { 2u64 };

    push_indent(out, indent);
    if is_entry {
        out.push_str("rw [cEval_runCore_fun ");
        out.push_str(pfx); out.push_str(prog_sfx); out.push_str(" ");
        push_u64_dec(out, (fuel_rem - 1usize) as u64);
        out.push_str(" ⟨"); push_u64_dec(out, fid); out.push_str("⟩ ");
        out.push_str(pfx); out.push_str(fun_sfx); out.push_str(" _ _ tr ");
        push_u64_dec(out, np as u64); out.push_str(" "); push_u64_dec(out, d);
        out.push_str(" rfl rfl rfl rfl rfl rfl]; dsimp only\n");
    } else {
        out.push_str("rw [cEval_runCore_blk ");
        out.push_str(pfx); out.push_str(prog_sfx); out.push_str(" ");
        push_u64_dec(out, (fuel_rem - 1usize) as u64);
        out.push_str(" ⟨"); push_u64_dec(out, fid); out.push_str("⟩ ");
        out.push_str(pfx); out.push_str(fun_sfx); out.push_str(" ");
        push_u64_dec(out, blk_id as u64); out.push_str(" _ _ tr ");
        push_u64_dec(out, np as u64); out.push_str(" "); push_u64_dec(out, d);
        out.push_str(" rfl rfl rfl rfl rfl]; dsimp only\n");
    }

    let mut res: Vec<String> = Vec::with_capacity(blk.body.len());
    for ii in 0usize..blk.body.len() {
        let inst = &blk.body[ii];
        let re = sym_inst_expr(inst.src_op, inst.args.as_slice(), params, res.as_slice());
        push_indent(out, indent);
        out.push_str("rw [cEval_step_op [");
        for ai in 0usize..inst.args.len() {
            if ai > 0usize { out.push_str(", "); }
            let ae = sym_opnd_expr(inst.args[ai], params, res.as_slice());
            if inst.src_op == PccOp::Select && ai == 0usize {
                out.push_str(".Bool ");
            } else {
                out.push_str(".Word .W64 ");
            }
            out.push_str(ae.as_str());
        }
        out.push_str("] [");
        if pcc_op_is_cmp(inst.src_op) {
            out.push_str(".Bool ");
        } else {
            out.push_str(".Word .W64 ");
        }
        out.push_str(re.as_str());
        out.push_str("] tr ");
        push_u64_dec(out, (ii + 1usize) as u64);
        out.push_str(" rfl rfl rfl rfl]\n");
        res.push(re);
    }

    match &blk.term {
        PccTerm::Return(_) => {
            if is_entry {
                push_indent(out, indent);
                out.push_str("unfold "); out.push_str(pfx); out.push_str("_symOut\n");
            }
            push_indent(out, indent);
            out.push_str("exact cEval_term_ret rfl rfl\n");
        }
        PccTerm::Jump(e) => {
            let mut next_p: Vec<String> = Vec::with_capacity(e.args.len());
            for ai in 0usize..e.args.len() {
                next_p.push(sym_opnd_expr(e.args[ai], params, res.as_slice()));
            }
            let evs = format_word_val_list(next_p.as_slice());
            push_indent(out, indent);
            out.push_str("rw [cEval_term_jump ");
            out.push_str(evs.as_str());
            out.push_str(" rfl rfl]\n");
            if is_entry {
                push_indent(out, indent);
                out.push_str("unfold "); out.push_str(pfx); out.push_str("_symOut\n");
            }
            emit_run_eq_sym_proof(
                out, pfx, prog_sfx, fun_sfx, fid, blocks,
                e.to as usize, next_p.as_slice(), fuel_rem - 1usize, false, indent,
            );
        }
        PccTerm::Branch { cond, t_edge, f_edge } => {
            let ce = sym_opnd_expr(*cond, params, res.as_slice());
            let mut tp: Vec<String> = Vec::with_capacity(t_edge.args.len());
            for ai in 0usize..t_edge.args.len() {
                tp.push(sym_opnd_expr(t_edge.args[ai], params, res.as_slice()));
            }
            let mut fp: Vec<String> = Vec::with_capacity(f_edge.args.len());
            for ai in 0usize..f_edge.args.len() {
                fp.push(sym_opnd_expr(f_edge.args[ai], params, res.as_slice()));
            }
            let tvs = format_word_val_list(tp.as_slice());
            let fvs = format_word_val_list(fp.as_slice());
            push_indent(out, indent);
            out.push_str("rw [cEval_term_branch ");
            out.push_str(ce.as_str()); out.push_str(" ");
            out.push_str(tvs.as_str()); out.push_str(" ");
            out.push_str(fvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");
            if is_entry {
                push_indent(out, indent);
                out.push_str("unfold "); out.push_str(pfx); out.push_str("_symOut\n");
            }
            push_indent(out, indent);
            out.push_str("cases "); out.push_str(ce.as_str()); out.push_str(" with\n");
            push_indent(out, indent);
            out.push_str("| true =>\n");
            emit_run_eq_sym_proof(
                out, pfx, prog_sfx, fun_sfx, fid, blocks,
                t_edge.to as usize, tp.as_slice(), fuel_rem - 1usize, false, indent + 1usize,
            );
            push_indent(out, indent);
            out.push_str("| false =>\n");
            emit_run_eq_sym_proof(
                out, pfx, prog_sfx, fun_sfx, fid, blocks,
                f_edge.to as usize, fp.as_slice(), fuel_rem - 1usize, false, indent + 1usize,
            );
        }
        PccTerm::Switch { .. } => {}
    }
}

// ---- Main 4-Stage Binary PCC Module Emitter ---------------------------------------------------------

fn emit_branch_cmp_rw(out: &mut String, op_str: &str, h_name: &str, is_pos: bool) with Alloc {
    if op_str == "<" || op_str == ">" {
        if is_pos {
            out.push_str("first | rw [cUInt64_ble_of_lt "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_blt_of_lt "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name); out.push_str("]");
        } else {
            out.push_str("first | rw [cUInt64_ble_of_not_lt "); out.push_str(h_name);
            out.push_str(", ite_eq_right "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_blt_of_not_lt "); out.push_str(h_name);
            out.push_str(", ite_eq_right "); out.push_str(h_name); out.push_str("]");
        }
    } else if op_str == "≤" || op_str == "<=" || op_str == "≥" || op_str == ">=" {
        if is_pos {
            out.push_str("first | rw [cUInt64_blt_of_le "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_ble_of_le "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name); out.push_str("]");
        } else {
            out.push_str("first | rw [cUInt64_blt_of_not_le "); out.push_str(h_name);
            out.push_str(", ite_eq_right "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_ble_of_not_le "); out.push_str(h_name);
            out.push_str(", ite_eq_right "); out.push_str(h_name); out.push_str("]");
        }
    } else if op_str == "=" {
        if is_pos {
            out.push_str("first | rw [cUInt64_bne_of_eq "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_beq_of_eq "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name); out.push_str("]");
        } else {
            out.push_str("first | rw [cUInt64_bne_of_ne "); out.push_str(h_name);
            out.push_str(", ite_eq_right "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_beq_of_ne "); out.push_str(h_name);
            out.push_str(", ite_eq_right "); out.push_str(h_name); out.push_str("]");
        }
    } else {
        if is_pos {
            out.push_str("first | rw [cUInt64_beq_of_ne "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_bne_of_ne "); out.push_str(h_name);
            out.push_str(", ite_eq_left "); out.push_str(h_name); out.push_str("]");
        } else {
            out.push_str("first | rw [cUInt64_beq_of_not_ne "); out.push_str(h_name);
            out.push_str(", ite_eq_right "); out.push_str(h_name);
            out.push_str("] | rw [cUInt64_bne_of_eq (Decidable.of_not_not "); out.push_str(h_name);
            out.push_str("), ite_eq_right "); out.push_str(h_name); out.push_str("]");
        }
    }
}

fn emit_symret_eq_coresym_cases(
    out: &mut String,
    branches: &[TactileBranchGuard],
    default_ret: &str,
    idx: usize,
    indent: usize,
) with Alloc
    decreases branches.len() - idx
{
    if idx >= branches.len() {
        push_indent(out, indent);
        out.push_str("try (dsimp only; first | rfl | exact cUInt64_nat_eq_lor ");
        out.push_str(default_ret);
        out.push_str(")\n");
        return;
    }
    let b = &branches[idx];
    let mut h_pos = String::from_str("h");
    push_u64_dec(&mut h_pos, idx as u64);
    let mut h_neg = String::from_str("hn");
    push_u64_dec(&mut h_neg, idx as u64);

    push_indent(out, indent);
    out.push_str("exact Decidable.byCases (p := ");
    out.push_str(b.lhs_param.as_str());
    out.push_str(" ");
    out.push_str(b.op_str.as_str());
    out.push_str(" ");
    out.push_str(b.rhs_param.as_str());
    out.push_str(")\n");

    push_indent(out, indent + 1usize);
    out.push_str("(fun "); out.push_str(h_pos.as_str()); out.push_str(" => by\n");
    push_indent(out, indent + 2usize);
    emit_branch_cmp_rw(out, b.op_str.as_str(), h_pos.as_str(), true);
    out.push_str("\n");
    push_indent(out, indent + 2usize);
    out.push_str("try (dsimp only; first | rfl | exact cUInt64_nat_eq_lor ");
    out.push_str(b.ret_param.as_str());
    out.push_str("))\n");

    push_indent(out, indent + 1usize);
    out.push_str("(fun "); out.push_str(h_neg.as_str()); out.push_str(" => by\n");
    push_indent(out, indent + 2usize);
    emit_branch_cmp_rw(out, b.op_str.as_str(), h_neg.as_str(), false);
    if idx + 1usize < branches.len() {
        out.push_str("; dsimp only\n");
    } else {
        out.push_str("\n");
    }
    emit_symret_eq_coresym_cases(out, branches, default_ret, idx + 1usize, indent + 2usize);
    push_indent(out, indent + 1usize);
    out.push_str(")\n");
}

// ---- General Syntax-Directed `&[u32]` Loop Proof Generator (ZERO Hardcoded Shapes, ZERO omega/simp) -

struct SliceSymVal {
    kind: SliceSymKind,
    val_lean: String,
    nat_lean: String,
    lt_proof: String,
    is_mod_w64: bool,
}

impl Drop for SliceSymVal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SliceSymVal { kind: _, val_lean, nat_lean, lt_proof, is_mod_w64: _ } = self;
        drop(val_lean);
        drop(nat_lean);
        drop(lt_proof);
    }
}

fn clone_sym_val(v: &SliceSymVal) -> SliceSymVal with Alloc {
    SliceSymVal {
        kind: v.kind,
        val_lean: v.val_lean.clone(),
        nat_lean: v.nat_lean.clone(),
        lt_proof: v.lt_proof.clone(),
        is_mod_w64: v.is_mod_w64,
    }
}

fn resolve_slice_opnd(o: PccOpnd, params: &[SliceSymVal], res: &[SliceSymVal]) -> SliceSymVal with Alloc {
    match o {
        PccOpnd::Param(k) => {
            if (k as usize) < params.len() {
                clone_sym_val(&params[k as usize])
            } else {
                SliceSymVal {
                    kind: SliceSymKind::Const(0u64),
                    val_lean: String::from_str(".Word .W64 0"),
                    nat_lean: String::from_str("0"),
                    lt_proof: String::from_str("(by decide : 0 < W.W64.modulus)"),
                    is_mod_w64: false,
                }
            }
        }
        PccOpnd::Res(k) => {
            if (k as usize) < res.len() {
                clone_sym_val(&res[k as usize])
            } else {
                SliceSymVal {
                    kind: SliceSymKind::Const(0u64),
                    val_lean: String::from_str(".Word .W64 0"),
                    nat_lean: String::from_str("0"),
                    lt_proof: String::from_str("(by decide : 0 < W.W64.modulus)"),
                    is_mod_w64: false,
                }
            }
        }
        PccOpnd::Lit0 => SliceSymVal {
            kind: SliceSymKind::Const(0u64),
            val_lean: String::from_str(".Word .W64 0"),
            nat_lean: String::from_str("0"),
            lt_proof: String::from_str("(by decide : 0 < W.W64.modulus)"),
            is_mod_w64: false,
        },
        PccOpnd::Lit1 => SliceSymVal {
            kind: SliceSymKind::Const(1u64),
            val_lean: String::from_str(".Word .W64 1"),
            nat_lean: String::from_str("1"),
            lt_proof: String::from_str("(by decide : 1 < W.W64.modulus)"),
            is_mod_w64: false,
        },
        PccOpnd::LitU64(v) => {
            let mut ns = String::new();
            push_u64_dec(&mut ns, v);
            let mut vs = String::from_str(".Word .W64 ");
            vs.push_str(ns.as_str());
            let mut lt = String::from_str("(by decide : ");
            lt.push_str(ns.as_str());
            lt.push_str(" < W.W64.modulus)");
            SliceSymVal {
                kind: SliceSymKind::Const(v),
                val_lean: vs,
                nat_lean: ns,
                lt_proof: lt,
                is_mod_w64: false,
            }
        }
        PccOpnd::LitBool(b) => {
            let s = if b { "true" } else { "false" };
            let mut vs = String::from_str(".Bool ");
            vs.push_str(s);
            SliceSymVal {
                kind: SliceSymKind::OtherW64,
                val_lean: vs,
                nat_lean: String::from_str(s),
                lt_proof: String::new(),
                is_mod_w64: false,
            }
        }
    }
}

fn slice_inst_args_str(op: PccOp, opnds: &[PccOpnd], params: &[SliceSymVal], res: &[SliceSymVal]) -> String with Alloc {
    if op == PccOp::SliceCopy && !opnds.is_empty() {
        let v = resolve_slice_opnd(opnds[0usize], params, res);
        let mut s = String::from_str("[.Bool true, ");
        s.push_str(v.val_lean.as_str());
        s.push_str(", ");
        s.push_str(v.val_lean.as_str());
        s.push_str("]");
        return s;
    }
    slice_val_list_str(opnds, params, res)
}

fn slice_val_list_str(opnds: &[PccOpnd], params: &[SliceSymVal], res: &[SliceSymVal]) -> String with Alloc {
    let mut s = String::from_str("[");
    for i in 0usize..opnds.len() {
        if i > 0usize {
            s.push_str(", ");
        }
        let v = resolve_slice_opnd(opnds[i], params, res);
        s.push_str(v.val_lean.as_str());
    }
    s.push_str("]");
    s
}

fn slice_blk_depth(blk: &PccBlock) -> u64 {
    let total = (blk.num_params as usize) + blk.body.len();
    if total <= 1usize { 0u64 } else if total <= 16usize { 1u64 } else { 2u64 }
}

fn format_fuel_term(var_part: &str, c_part: usize) -> String with Alloc {
    let mut s = String::new();
    if var_part.is_empty() {
        push_u64_dec(&mut s, c_part as u64);
    } else if c_part == 0usize {
        s.push_str(var_part);
    } else {
        s.push_str("(");
        s.push_str(var_part);
        s.push_str(" + ");
        push_u64_dec(&mut s, c_part as u64);
        s.push_str(")");
    }
    s
}

fn accum_op_lean_sym(op: TactileLoopAccumOp) -> &'static str {
    match op {
        TactileLoopAccumOp::WrapAdd => "+",
        TactileLoopAccumOp::WrapXor => "^^^",
        TactileLoopAccumOp::WrapOr => "|||",
        TactileLoopAccumOp::WrapAnd => "&&&",
        TactileLoopAccumOp::None => "+",
    }
}

fn accum_op_step_lemma(op: TactileLoopAccumOp, acc_first: bool) -> &'static str {
    match op {
        TactileLoopAccumOp::WrapAdd => if acc_first { "cCoreStep_wrapAdd_u64_u32" } else { "cCoreStep_wrapAdd_u32_u64" },
        TactileLoopAccumOp::WrapXor => if acc_first { "cCoreStep_wrapXor_u64_u32" } else { "cCoreStep_wrapXor_u32_u64" },
        TactileLoopAccumOp::WrapOr => if acc_first { "cCoreStep_wrapOr_u64_u32" } else { "cCoreStep_wrapOr_u32_u64" },
        TactileLoopAccumOp::WrapAnd => if acc_first { "cCoreStep_wrapAnd_u64_u32" } else { "cCoreStep_wrapAnd_u32_u64" },
        TactileLoopAccumOp::None => "cCoreStep_wrapAdd_u64_u32",
    }
}

struct SliceRunEnv {
    pfx: String,
    fid: u64,
    loop_head: usize,
    is_forward: bool,
    accum_op: TactileLoopAccumOp,
    c_lit: u64,
    is_base_case: bool,
    idx_expr: String,
    idx_lt_proof: String,
    idx_inc_lt_w64: String,
    acc_u64_expr: String,
    acc_next_u64_expr: String,
    ih_call: String,
    hsum_name: String,
    hi1_name: String,
}

impl Drop for SliceRunEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SliceRunEnv {
            pfx, fid: _, loop_head: _, is_forward: _, accum_op: _, c_lit: _, is_base_case: _,
            idx_expr, idx_lt_proof, idx_inc_lt_w64, acc_u64_expr, acc_next_u64_expr,
            ih_call, hsum_name, hi1_name,
        } = self;
        drop(pfx); drop(idx_expr); drop(idx_lt_proof); drop(idx_inc_lt_w64);
        drop(acc_u64_expr); drop(acc_next_u64_expr); drop(ih_call);
        drop(hsum_name); drop(hi1_name);
    }
}

fn emit_slice_accum_step(
    out: &mut String,
    pfx: &str,
    env: &SliceRunEnv,
    indent: usize,
    acc_first: bool,
) -> (String, SliceSymVal) with Alloc {
    push_indent(out, indent);
    out.push_str("have hAccStep : ("); out.push_str(env.acc_u64_expr.as_str());
    out.push_str(" "); out.push_str(accum_op_lean_sym(env.accum_op));
    out.push_str(" UInt64.ofNat (xs["); out.push_str(env.idx_expr.as_str());
    out.push_str("]'"); out.push_str(env.idx_lt_proof.as_str());
    out.push_str(").toNat) = "); out.push_str(env.acc_next_u64_expr.as_str());
    out.push_str(" := by conv => rhs; unfold "); out.push_str(pfx);
    out.push_str("_tactile_loop; rw [List.getElem?_eq_getElem "); out.push_str(env.idx_lt_proof.as_str());
    out.push_str("]\n");
    let mut op_pf = String::from_str("(by rw [");
    op_pf.push_str(accum_op_step_lemma(env.accum_op, acc_first));
    op_pf.push_str(" "); op_pf.push_str(env.acc_u64_expr.as_str());
    op_pf.push_str(" (xs["); op_pf.push_str(env.idx_expr.as_str());
    op_pf.push_str("]'"); op_pf.push_str(env.idx_lt_proof.as_str());
    op_pf.push_str(") [], hAccStep])");
    let mut nl = env.acc_next_u64_expr.clone();
    nl.push_str(".toNat");
    let mut vl = String::from_str(".Word .W64 ");
    vl.push_str(nl.as_str());
    let mut ltp = String::from_str("(cUInt64_toNat_lt ");
    ltp.push_str(env.acc_next_u64_expr.as_str());
    ltp.push_str(")");
    (op_pf, SliceSymVal { kind: SliceSymKind::AccumNext, val_lean: vl, nat_lean: nl, lt_proof: ltp, is_mod_w64: false })
}

fn emit_a64_bridge_witness(
    out: &mut String,
    pfx: &str,
    blk_param_regs: &[(u32, Vec<u32>)],
    check_fn: &str,
) with Alloc {
    let mut bw_entries: Vec<(String, String)> = Vec::with_capacity(blk_param_regs.len());
    for bi in 0usize..blk_param_regs.len() {
        let mut ks = String::new();
        push_u64_dec(&mut ks, blk_param_regs[bi].0 as u64);
        let mut vs = String::from_str("[");
        let regs = &blk_param_regs[bi].1;
        for ri in 0usize..regs.len() {
            if ri > 0usize { vs.push_str(", "); }
            push_u64_dec(&mut vs, regs[ri] as u64);
        }
        vs.push_str("]");
        bw_entries.push((ks, vs));
    }
    out.push_str("def "); out.push_str(pfx); out.push_str("_bw : Machine.A64BridgeWitness := {\n  blockParamRegs := ");
    emit_balanced_tree(out, bw_entries.as_slice(), 0usize, bw_entries.len());
    out.push_str("\n}\n");
    out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_bridge : Machine.");
    out.push_str(check_fn); out.push_str(" ");
    out.push_str(pfx); out.push_str("_funPhys "); out.push_str(pfx); out.push_str("_raw_img ");
    out.push_str(pfx); out.push_str("_layW "); out.push_str(pfx); out.push_str("_bw = true := rfl\n\n");
}

fn emit_slice_run_blk(
    out: &mut String,
    env: &SliceRunEnv,
    blocks: &[PccBlock],
    blk_id: usize,
    params: &[SliceSymVal],
    fuel_var: &str,
    fuel_const: usize,
    is_entry: bool,
    indent: usize,
    rec_fuel: usize,
) with Alloc
    decreases rec_fuel
{
    if rec_fuel == 0usize || blk_id >= blocks.len() || fuel_const == 0usize {
        return;
    }
    let blk = &blocks[blk_id];
    let pfx = env.pfx.as_str();
    let np = blk.num_params as u64;
    let d = slice_blk_depth(blk);
    let next_fuel_s = format_fuel_term(fuel_var, fuel_const - 1usize);

    push_indent(out, indent);
    if is_entry {
        out.push_str("rw [cEval_runCore_fun "); out.push_str(pfx); out.push_str("_progSrc ");
        out.push_str(next_fuel_s.as_str()); out.push_str(" ⟨"); push_u64_dec(out, env.fid);
        out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funSrc _ _ [] ");
        push_u64_dec(out, np); out.push_str(" "); push_u64_dec(out, d);
        out.push_str(" rfl rfl rfl rfl rfl rfl]; dsimp only\n");
    } else {
        out.push_str("rw [cEval_runCore_blk "); out.push_str(pfx); out.push_str("_progSrc ");
        out.push_str(next_fuel_s.as_str()); out.push_str(" ⟨"); push_u64_dec(out, env.fid);
        out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funSrc ");
        push_u64_dec(out, blk_id as u64); out.push_str(" _ _ [] ");
        push_u64_dec(out, np); out.push_str(" "); push_u64_dec(out, d);
        out.push_str(" rfl rfl rfl rfl rfl]; dsimp only\n");
    }

    let mut res: Vec<SliceSymVal> = Vec::with_capacity(blk.body.len());
    for ii in 0usize..blk.body.len() {
        let inst = &blk.body[ii];
        let args_s = slice_inst_args_str(inst.src_op, inst.args.as_slice(), params, res.as_slice());
        let mut op_pf = String::from_str("rfl");
        let rval: SliceSymVal = match inst.src_op {
            PccOp::SliceCopy => {
                resolve_slice_opnd(inst.args[0usize], params, res.as_slice())
            }
            PccOp::WrapOr => {
                let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                if inst.args[1usize] == PccOpnd::Lit0 {
                    op_pf = String::from_str("(cCoreStep_or_zero_lt ");
                    op_pf.push_str(a0.lt_proof.as_str());
                    op_pf.push_str(")");
                    a0
                } else if (a0.kind == SliceSymKind::Accum && a1.kind == SliceSymKind::Elem64)
                    || (a0.kind == SliceSymKind::Elem64 && a1.kind == SliceSymKind::Accum)
                {
                    let (pf_s, sv) = emit_slice_accum_step(out, pfx, env, indent, a0.kind == SliceSymKind::Accum);
                    op_pf = pf_s;
                    sv
                } else {
                    a0
                }
            }
            PccOp::ChkSub | PccOp::WrapSub => {
                let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                let lem = if inst.src_op == PccOp::ChkSub { "cCoreStep_chkSub_succ" } else { "cCoreStep_wrapSub_succ" };
                op_pf = String::from_str("(");
                op_pf.push_str(lem); op_pf.push_str(" ");
                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(")");
                let nl = env.idx_expr.clone();
                let mut vl = String::from_str(".Word .W64 ");
                vl.push_str(nl.as_str());
                let mut ltp = String::from_str("(Nat.lt_of_succ_lt ");
                ltp.push_str(a0.lt_proof.as_str());
                ltp.push_str(")");
                SliceSymVal { kind: SliceSymKind::CounterDec, val_lean: vl, nat_lean: nl, lt_proof: ltp, is_mod_w64: false }
            }
            PccOp::ChkAdd | PccOp::WrapAdd | PccOp::WrapXor | PccOp::WrapAnd => {
                let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                if (inst.src_op == PccOp::ChkAdd || inst.src_op == PccOp::WrapAdd)
                    && (a0.kind == SliceSymKind::Counter || a1.kind == SliceSymKind::Counter)
                    && (inst.args[0usize] == PccOpnd::Lit1 || inst.args[1usize] == PccOpnd::Lit1)
                {
                    let lem = if inst.src_op == PccOp::ChkAdd { "cCoreStep_chkAdd_one" } else { "cCoreStep_wrapAdd_one" };
                    op_pf = String::from_str("(");
                    op_pf.push_str(lem); op_pf.push_str(" ");
                    op_pf.push_str(env.idx_inc_lt_w64.as_str()); op_pf.push_str(")");
                    let mut nl = String::from_str("(");
                    nl.push_str(env.idx_expr.as_str()); nl.push_str(" + 1)");
                    let mut vl = String::from_str(".Word .W64 ");
                    vl.push_str(nl.as_str());
                    SliceSymVal {
                        kind: SliceSymKind::CounterInc,
                        val_lean: vl,
                        nat_lean: nl,
                        lt_proof: env.idx_inc_lt_w64.clone(),
                        is_mod_w64: false,
                    }
                } else {
                    let (pf_s, sv) = emit_slice_accum_step(out, pfx, env, indent, a0.kind == SliceSymKind::Accum);
                    op_pf = pf_s;
                    sv
                }
            }
            PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => {
                op_pf = String::from_str("(cCoreStep_index_slice32_elem xs ");
                op_pf.push_str(env.idx_expr.as_str()); op_pf.push_str(" ");
                op_pf.push_str(env.idx_lt_proof.as_str()); op_pf.push_str(" [])");
                let mut nl = String::from_str("(xs[");
                nl.push_str(env.idx_expr.as_str()); nl.push_str("]'");
                nl.push_str(env.idx_lt_proof.as_str()); nl.push_str(").toNat");
                let mut vl = String::from_str(".Word .W32 ");
                vl.push_str(nl.as_str());
                let mut ltp = String::from_str("(cUInt32_toNat_lt_w64 (xs[");
                ltp.push_str(env.idx_expr.as_str()); ltp.push_str("]'");
                ltp.push_str(env.idx_lt_proof.as_str()); ltp.push_str("))");
                SliceSymVal { kind: SliceSymKind::Elem32, val_lean: vl, nat_lean: nl, lt_proof: ltp, is_mod_w64: false }
            }
            PccOp::Widen => {
                op_pf = String::from_str("(cCoreStep_widen_u32 (xs[");
                op_pf.push_str(env.idx_expr.as_str()); op_pf.push_str("]'");
                op_pf.push_str(env.idx_lt_proof.as_str()); op_pf.push_str(") [])");
                let mut nl = String::from_str("(xs[");
                nl.push_str(env.idx_expr.as_str()); nl.push_str("]'");
                nl.push_str(env.idx_lt_proof.as_str()); nl.push_str(").toNat");
                let mut vl = String::from_str(".Word .W64 ");
                vl.push_str(nl.as_str());
                let mut ltp = String::from_str("(cUInt32_toNat_lt_w64 (xs[");
                ltp.push_str(env.idx_expr.as_str()); ltp.push_str("]'");
                ltp.push_str(env.idx_lt_proof.as_str()); ltp.push_str("))");
                SliceSymVal { kind: SliceSymKind::Elem64, val_lean: vl, nat_lean: nl, lt_proof: ltp, is_mod_w64: false }
            }
            PccOp::CmpLt => {
                let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                op_pf = String::from_str("(cCoreStep_cmpLt_lt ");
                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(" ");
                op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                let mut nl = String::from_str("(Pcb.natBlt ");
                nl.push_str(a0.nat_lean.as_str()); nl.push_str(" ");
                nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                let mut vl = String::from_str(".Bool ");
                vl.push_str(nl.as_str());
                let kind = if a0.kind == SliceSymKind::Const(0u64) && a1.kind == SliceSymKind::Len {
                    SliceSymKind::CmpLtZeroLen
                } else {
                    SliceSymKind::CmpLtCounterLen
                };
                SliceSymVal { kind, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
            }
            PccOp::CmpLe => {
                let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                op_pf = String::from_str("(cCoreStep_cmpLe_lt ");
                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(" ");
                op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                let mut nl = String::from_str("(Nat.ble ");
                nl.push_str(a0.nat_lean.as_str()); nl.push_str(" ");
                nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                let mut vl = String::from_str(".Bool ");
                vl.push_str(nl.as_str());
                let kind = if a0.kind == SliceSymKind::Len && a1.kind == SliceSymKind::Const(0u64) {
                    SliceSymKind::CmpLeLenZero
                } else {
                    SliceSymKind::CmpLeLenCounter
                };
                SliceSymVal { kind, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
            }
            _ => resolve_slice_opnd(PccOpnd::Lit0, params, res.as_slice()),
        };

        push_indent(out, indent);
        out.push_str("rw [cEval_step_op "); out.push_str(args_s.as_str());
        out.push_str(" ["); out.push_str(rval.val_lean.as_str());
        out.push_str("] [] "); push_u64_dec(out, (ii + 1usize) as u64);
        out.push_str(" rfl "); out.push_str(op_pf.as_str()); out.push_str(" rfl rfl]\n");
        res.push(rval);
    }

    match &blk.term {
        PccTerm::Return(_) => {
            if env.is_forward && env.is_base_case && !env.hsum_name.is_empty() {
                push_indent(out, indent);
                out.push_str("rw ["); out.push_str(env.hsum_name.as_str()); out.push_str("]\n");
            }
            push_indent(out, indent);
            out.push_str("exact cEval_term_ret rfl rfl\n");
        }
        PccTerm::Jump(e) => {
            let evs = slice_val_list_str(e.args.as_slice(), params, res.as_slice());
            push_indent(out, indent);
            out.push_str("rw [cEval_term_jump "); out.push_str(evs.as_str()); out.push_str(" rfl rfl]\n");
            if (e.to as usize) == env.loop_head {
                push_indent(out, indent);
                out.push_str(env.ih_call.as_str());
                out.push_str("\n");
            } else {
                let mut next_p: Vec<SliceSymVal> = Vec::with_capacity(e.args.len());
                for ai in 0usize..e.args.len() {
                    next_p.push(resolve_slice_opnd(e.args[ai], params, res.as_slice()));
                }
                emit_slice_run_blk(
                    out, env, blocks, e.to as usize, next_p.as_slice(),
                    fuel_var, fuel_const - 1usize, false, indent, rec_fuel - 1usize,
                );
            }
        }
        PccTerm::Branch { cond, t_edge, f_edge } => {
            let cv = resolve_slice_opnd(*cond, params, res.as_slice());
            let tvs = slice_val_list_str(t_edge.args.as_slice(), params, res.as_slice());
            let fvs = slice_val_list_str(f_edge.args.as_slice(), params, res.as_slice());
            push_indent(out, indent);
            out.push_str("rw [cEval_term_branch "); out.push_str(cv.nat_lean.as_str());
            out.push_str(" "); out.push_str(tvs.as_str());
            out.push_str(" "); out.push_str(fvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");

            if cv.kind == SliceSymKind::CmpLtCounterLen || cv.kind == SliceSymKind::CmpLeLenCounter {
                let take_true = if cv.kind == SliceSymKind::CmpLtCounterLen { !env.is_base_case } else { env.is_base_case };
                push_indent(out, indent);
                if env.is_base_case {
                    out.push_str("rw [show "); out.push_str(cv.nat_lean.as_str());
                    if cv.kind == SliceSymKind::CmpLtCounterLen {
                        out.push_str(" = false from by ");
                        if !env.hsum_name.is_empty() {
                            out.push_str("rw ["); out.push_str(env.hsum_name.as_str()); out.push_str("]; ");
                        }
                        out.push_str("exact Pcb.natBlt_eq_false.mpr (Nat.lt_irrefl _)]; dsimp only\n");
                    } else {
                        out.push_str(" = true from by ");
                        if !env.hsum_name.is_empty() {
                            out.push_str("rw ["); out.push_str(env.hsum_name.as_str()); out.push_str("]; ");
                        }
                        out.push_str("exact (cNat_ble_true_iff _ _).mpr (Nat.le_refl _)]; dsimp only\n");
                    }
                } else {
                    if cv.kind == SliceSymKind::CmpLtCounterLen {
                        out.push_str("rw [Pcb.natBlt_eq_true.mpr "); out.push_str(env.hi1_name.as_str()); out.push_str("]; dsimp only\n");
                    } else {
                        out.push_str("rw [(cNat_ble_false_iff _ _).mpr "); out.push_str(env.hi1_name.as_str()); out.push_str("]; dsimp only\n");
                    }
                }
                let chosen = if take_true { t_edge } else { f_edge };
                if (chosen.to as usize) == env.loop_head {
                    push_indent(out, indent);
                    out.push_str(env.ih_call.as_str());
                    out.push_str("\n");
                } else {
                    let mut next_p: Vec<SliceSymVal> = Vec::with_capacity(chosen.args.len());
                    for ai in 0usize..chosen.args.len() {
                        next_p.push(resolve_slice_opnd(chosen.args[ai], params, res.as_slice()));
                    }
                    emit_slice_run_blk(
                        out, env, blocks, chosen.to as usize, next_p.as_slice(),
                        fuel_var, fuel_const - 1usize, false, indent, rec_fuel - 1usize,
                    );
                }
            }
        }
        PccTerm::Switch { scrut, arms, default } => {
            let sv = resolve_slice_opnd(*scrut, params, res.as_slice());
            if arms.is_empty() { return; }
            let z_edge = &arms[0usize].1;
            let zvs = slice_val_list_str(z_edge.args.as_slice(), params, res.as_slice());
            let nzvs = slice_val_list_str(default.args.as_slice(), params, res.as_slice());
            push_indent(out, indent);
            out.push_str("rw [cEval_term_switch "); out.push_str(sv.nat_lean.as_str());
            out.push_str(" "); out.push_str(zvs.as_str());
            out.push_str(" "); out.push_str(nzvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");

            if sv.kind == SliceSymKind::Elem32 {
                push_indent(out, indent);
                out.push_str("conv => rhs; unfold "); out.push_str(pfx); out.push_str("_tactile_loop\n");
                push_indent(out, indent);
                out.push_str("rw [List.getElem?_eq_getElem "); out.push_str(env.idx_lt_proof.as_str()); out.push_str("]; dsimp only\n");
                push_indent(out, indent);
                out.push_str("cases hv : "); out.push_str(sv.nat_lean.as_str()); out.push_str(" with\n");

                push_indent(out, indent);
                out.push_str("| zero =>\n");
                push_indent(out, indent + 1usize);
                out.push_str("rw [ite_eq_left (show (0 == 0) = true from rfl)]; dsimp only\n");
                if env.is_base_case {
                    push_indent(out, indent + 1usize);
                    out.push_str("dsimp only ["); out.push_str(pfx); out.push_str("_tactile_loop]\n");
                }
                if (z_edge.to as usize) == env.loop_head {
                    push_indent(out, indent + 1usize);
                    out.push_str(env.ih_call.as_str()); out.push_str("\n");
                } else {
                    let mut zp: Vec<SliceSymVal> = Vec::with_capacity(z_edge.args.len());
                    for ai in 0usize..z_edge.args.len() {
                        zp.push(resolve_slice_opnd(z_edge.args[ai], params, res.as_slice()));
                    }
                    emit_slice_run_blk(
                        out, env, blocks, z_edge.to as usize, zp.as_slice(),
                        fuel_var, fuel_const - 1usize, false, indent + 1usize, rec_fuel - 1usize,
                    );
                }

                push_indent(out, indent);
                out.push_str("| succ v' =>\n");
                push_indent(out, indent + 1usize);
                out.push_str("rw [ite_eq_right (show ¬ ((v' + 1 == 0) = true) from fun h => nomatch h)]; dsimp only\n");
                if (default.to as usize) == env.loop_head {
                    push_indent(out, indent + 1usize);
                    out.push_str(env.ih_call.as_str()); out.push_str("\n");
                } else {
                    let mut nzp: Vec<SliceSymVal> = Vec::with_capacity(default.args.len());
                    for ai in 0usize..default.args.len() {
                        nzp.push(resolve_slice_opnd(default.args[ai], params, res.as_slice()));
                    }
                    emit_slice_run_blk(
                        out, env, blocks, default.to as usize, nzp.as_slice(),
                        fuel_var, fuel_const - 1usize, false, indent + 1usize, rec_fuel - 1usize,
                    );
                }
            } else {
                // Switch on loop counter (`0` -> exit, `succ` -> continue/back-edge)
                push_indent(out, indent);
                out.push_str("dsimp only\n");
                let chosen = if env.is_base_case { z_edge } else { default };
                if (chosen.to as usize) == env.loop_head {
                    push_indent(out, indent);
                    out.push_str(env.ih_call.as_str()); out.push_str("\n");
                } else {
                    let mut cp: Vec<SliceSymVal> = Vec::with_capacity(chosen.args.len());
                    for ai in 0usize..chosen.args.len() {
                        cp.push(resolve_slice_opnd(chosen.args[ai], params, res.as_slice()));
                    }
                    emit_slice_run_blk(
                        out, env, blocks, chosen.to as usize, cp.as_slice(),
                        fuel_var, fuel_const - 1usize, false, indent, rec_fuel - 1usize,
                    );
                }
            }
        }
    }
}

struct SliceNoTrapEnv {
    pfx: String,
    fid: u64,
    loop_head: usize,
    is_forward: bool,
    idx_expr: String,
    idx_vr_lt: String,
    idx_inc_lt_w64: String,
    len_expr: String,
    ih_prefix: String,
}

impl Drop for SliceNoTrapEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SliceNoTrapEnv {
            pfx, fid: _, loop_head: _, is_forward: _,
            idx_expr, idx_vr_lt, idx_inc_lt_w64, len_expr, ih_prefix,
        } = self;
        drop(pfx); drop(idx_expr); drop(idx_vr_lt); drop(idx_inc_lt_w64); drop(len_expr); drop(ih_prefix);
    }
}

fn emit_slice_notrap_blk(
    out: &mut String,
    env: &SliceNoTrapEnv,
    blocks: &[PccBlock],
    blk_id: usize,
    params: &[SliceSymVal],
    m_cur: &str,
    hm_cur: &str,
    step_depth: usize,
    is_entry_head: bool,
    indent: usize,
    rec_fuel: usize,
) with Alloc
    decreases rec_fuel
{
    if rec_fuel == 0usize || blk_id >= blocks.len() {
        return;
    }
    let blk = &blocks[blk_id];
    let pfx = env.pfx.as_str();
    let np = blk.num_params as u64;
    let d = slice_blk_depth(blk);

    let mut m_next = String::from_str("m");
    push_u64_dec(&mut m_next, (step_depth + 1usize) as u64);
    let mut hm_next = String::from_str("hm");
    push_u64_dec(&mut hm_next, (step_depth + 1usize) as u64);

    let mut cur_indent = indent;
    if !is_entry_head {
        push_indent(out, cur_indent);
        out.push_str("cases "); out.push_str(m_cur); out.push_str(" with\n");
        push_indent(out, cur_indent);
        out.push_str("| zero => intro h; nomatch h\n");
        push_indent(out, cur_indent);
        out.push_str("| succ "); out.push_str(m_next.as_str()); out.push_str(" =>\n");
        cur_indent = cur_indent + 1usize;
        if !hm_cur.is_empty() {
            push_indent(out, cur_indent);
            out.push_str("have "); out.push_str(hm_next.as_str()); out.push_str(" : ");
            out.push_str(m_next.as_str()); out.push_str(" ≤ M := Nat.le_trans (Nat.le_succ ");
            out.push_str(m_next.as_str()); out.push_str(") "); out.push_str(hm_cur); out.push_str("\n");
        }
    } else {
        m_next = String::from_str(m_cur);
        hm_next = String::from_str(hm_cur);
    }

    push_indent(out, cur_indent);
    out.push_str("rw [cEval_runCore_blk "); out.push_str(pfx); out.push_str("_progInst ");
    out.push_str(m_next.as_str()); out.push_str(" ⟨"); push_u64_dec(out, env.fid);
    out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funInst ");
    push_u64_dec(out, blk_id as u64); out.push_str(" _ _ tr ");
    push_u64_dec(out, np); out.push_str(" "); push_u64_dec(out, d);
    out.push_str(" rfl rfl rfl rfl rfl]; dsimp only\n");

    let mut res: Vec<SliceSymVal> = Vec::with_capacity(blk.body.len());
    for ii in 0usize..blk.body.len() {
        let inst = &blk.body[ii];
        let args_s = slice_inst_args_str(inst.src_op, inst.args.as_slice(), params, res.as_slice());
        match inst.src_op {
            PccOp::Index | PccOp::IndexU | PccOp::Index32 | PccOp::IndexU32 => {
                push_indent(out, cur_indent);
                out.push_str("rcases cCoreStep_index_no_trap vr "); out.push_str(env.idx_expr.as_str());
                out.push_str(" "); out.push_str(env.idx_vr_lt.as_str()); out.push_str(" tr with hStuck | ⟨vElem, hNext⟩\n");
                push_indent(out, cur_indent);
                out.push_str("· rw [cEval_step_stuck "); out.push_str(args_s.as_str()); out.push_str(" rfl hStuck]; intro h; nomatch h\n");
                push_indent(out, cur_indent);
                out.push_str("· rw [cEval_step_op "); out.push_str(args_s.as_str());
                out.push_str(" [vElem] tr "); push_u64_dec(out, (ii + 1usize) as u64);
                out.push_str(" rfl hNext rfl rfl]\n");
                cur_indent = cur_indent + 1usize;
                res.push(SliceSymVal {
                    kind: SliceSymKind::Elem32,
                    val_lean: String::from_str("vElem"),
                    nat_lean: String::from_str("vElem"),
                    lt_proof: String::new(),
                    is_mod_w64: false,
                });
            }
            PccOp::Widen => {
                push_indent(out, cur_indent);
                out.push_str("rcases cCoreStep_widen_no_trap vElem tr with hStuckW | ⟨wElem, hwLt, hNextW⟩\n");
                push_indent(out, cur_indent);
                out.push_str("· rw [cEval_step_stuck [vElem] rfl hStuckW]; intro h; nomatch h\n");
                push_indent(out, cur_indent);
                out.push_str("· rw [cEval_step_op [vElem] [.Word .W64 wElem] tr ");
                push_u64_dec(out, (ii + 1usize) as u64);
                out.push_str(" rfl hNextW rfl rfl]\n");
                cur_indent = cur_indent + 1usize;
                res.push(SliceSymVal {
                    kind: SliceSymKind::Elem64,
                    val_lean: String::from_str(".Word .W64 wElem"),
                    nat_lean: String::from_str("wElem"),
                    lt_proof: String::from_str("hwLt"),
                    is_mod_w64: false,
                });
            }
            _ => {
                let mut op_pf = String::from_str("rfl");
                let rval: SliceSymVal = match inst.src_op {
                    PccOp::SliceCopy => resolve_slice_opnd(inst.args[0usize], params, res.as_slice()),
                    PccOp::WrapOr => {
                        let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                        if inst.args[1usize] == PccOpnd::Lit0 {
                            if !a0.lt_proof.is_empty() {
                                op_pf = String::from_str("(cCoreStep_or_zero_lt ");
                                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(")");
                                a0
                            } else {
                                op_pf = String::from_str("cCoreStep_or_zero");
                                let mut nl = String::from_str("(");
                                nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus)");
                                let mut vl = String::from_str(".Word .W64 ");
                                vl.push_str(nl.as_str());
                                SliceSymVal {
                                    kind: a0.kind,
                                    val_lean: vl,
                                    nat_lean: nl,
                                    lt_proof: String::from_str("(Nat.mod_lt _ (by decide : 0 < W.W64.modulus))"),
                                    is_mod_w64: true,
                                }
                            }
                        } else {
                            let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                            let mut nl = String::from_str("(Nat.lor (");
                            nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus) (");
                            nl.push_str(a1.nat_lean.as_str()); nl.push_str(" % W.W64.modulus))");
                            let mut vl = String::from_str(".Word .W64 ");
                            vl.push_str(nl.as_str());
                            SliceSymVal { kind: SliceSymKind::AccumNext, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
                        }
                    }
                    PccOp::ChkSub | PccOp::WrapSub => {
                        let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                        let lem = if inst.src_op == PccOp::ChkSub { "cCoreStep_chkSub_succ" } else { "cCoreStep_wrapSub_succ" };
                        op_pf = String::from_str("(");
                        op_pf.push_str(lem); op_pf.push_str(" ");
                        op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(")");
                        let nl = env.idx_expr.clone();
                        let mut vl = String::from_str(".Word .W64 ");
                        vl.push_str(nl.as_str());
                        let mut ltp = String::from_str("(Nat.lt_of_succ_lt ");
                        ltp.push_str(a0.lt_proof.as_str()); ltp.push_str(")");
                        SliceSymVal { kind: SliceSymKind::CounterDec, val_lean: vl, nat_lean: nl, lt_proof: ltp, is_mod_w64: false }
                    }
                    PccOp::ChkAdd | PccOp::WrapAdd => {
                        let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                        let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                        if (a0.kind == SliceSymKind::Counter || a1.kind == SliceSymKind::Counter)
                            && (inst.args[0usize] == PccOpnd::Lit1 || inst.args[1usize] == PccOpnd::Lit1)
                        {
                            let lem = if inst.src_op == PccOp::ChkAdd { "cCoreStep_chkAdd_one" } else { "cCoreStep_wrapAdd_one" };
                            op_pf = String::from_str("(");
                            op_pf.push_str(lem); op_pf.push_str(" ");
                            op_pf.push_str(env.idx_inc_lt_w64.as_str()); op_pf.push_str(")");
                            let mut nl = String::from_str("(");
                            nl.push_str(env.idx_expr.as_str()); nl.push_str(" + 1)");
                            let mut vl = String::from_str(".Word .W64 ");
                            vl.push_str(nl.as_str());
                            SliceSymVal {
                                kind: SliceSymKind::CounterInc,
                                val_lean: vl,
                                nat_lean: nl,
                                lt_proof: env.idx_inc_lt_w64.clone(),
                                is_mod_w64: false,
                            }
                        } else {
                            let mut nl = String::from_str("(((");
                            nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus) + (");
                            nl.push_str(a1.nat_lean.as_str()); nl.push_str(" % W.W64.modulus)) % W.W64.modulus)");
                            let mut vl = String::from_str(".Word .W64 ");
                            vl.push_str(nl.as_str());
                            SliceSymVal { kind: SliceSymKind::AccumNext, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
                        }
                    }
                    PccOp::WrapXor => {
                        let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                        let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                        let mut nl = String::from_str("(Nat.xor (");
                        nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus) (");
                        nl.push_str(a1.nat_lean.as_str()); nl.push_str(" % W.W64.modulus))");
                        let mut vl = String::from_str(".Word .W64 ");
                        vl.push_str(nl.as_str());
                        SliceSymVal { kind: SliceSymKind::AccumNext, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
                    }
                    PccOp::WrapAnd => {
                        let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                        let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                        let mut nl = String::from_str("(Nat.land (");
                        nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus) (");
                        nl.push_str(a1.nat_lean.as_str()); nl.push_str(" % W.W64.modulus))");
                        let mut vl = String::from_str(".Word .W64 ");
                        vl.push_str(nl.as_str());
                        SliceSymVal { kind: SliceSymKind::AccumNext, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
                    }
                    PccOp::CmpLt => {
                        let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                        let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                        let mut nl = String::from_str("(Pcb.natBlt ");
                        nl.push_str(a0.nat_lean.as_str());
                        if !a1.lt_proof.is_empty() {
                            op_pf = String::from_str("(cCoreStep_cmpLt_lt ");
                            op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(" ");
                            op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                            nl.push_str(" "); nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                        } else {
                            op_pf = String::from_str("(cCoreStep_cmpLt_mod ");
                            op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(")");
                            nl.push_str(" ("); nl.push_str(a1.nat_lean.as_str()); nl.push_str(" % W.W64.modulus))");
                        }
                        let mut vl = String::from_str(".Bool ");
                        vl.push_str(nl.as_str());
                        SliceSymVal { kind: SliceSymKind::CmpLtCounterLen, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
                    }
                    PccOp::CmpLe => {
                        let a0 = resolve_slice_opnd(inst.args[0usize], params, res.as_slice());
                        let a1 = resolve_slice_opnd(inst.args[1usize], params, res.as_slice());
                        let mut nl = String::from_str("(Nat.ble ");
                        if !a0.lt_proof.is_empty() {
                            op_pf = String::from_str("(cCoreStep_cmpLe_lt ");
                            op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(" ");
                            op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                            nl.push_str(a0.nat_lean.as_str()); nl.push_str(" ");
                            nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                        } else {
                            op_pf = String::from_str("(cCoreStep_cmpLe_mod ");
                            op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                            nl.push_str("("); nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus) ");
                            nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                        }
                        let mut vl = String::from_str(".Bool ");
                        vl.push_str(nl.as_str());
                        SliceSymVal { kind: SliceSymKind::CmpLeLenCounter, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
                    }
                    _ => resolve_slice_opnd(PccOpnd::Lit0, params, res.as_slice()),
                };
                push_indent(out, cur_indent);
                out.push_str("rw [cEval_step_op "); out.push_str(args_s.as_str());
                out.push_str(" ["); out.push_str(rval.val_lean.as_str());
                out.push_str("] tr "); push_u64_dec(out, (ii + 1usize) as u64);
                out.push_str(" rfl "); out.push_str(op_pf.as_str()); out.push_str(" rfl rfl]\n");
                res.push(rval);
            }
        }
    }

    match &blk.term {
        PccTerm::Return(_) => {
            push_indent(out, cur_indent);
            out.push_str("rw [cEval_term_ret rfl rfl]; intro h; nomatch h\n");
        }
        PccTerm::Jump(e) => {
            let evs = slice_val_list_str(e.args.as_slice(), params, res.as_slice());
            push_indent(out, cur_indent);
            out.push_str("rw [cEval_term_jump "); out.push_str(evs.as_str()); out.push_str(" rfl rfl]\n");
            if (e.to as usize) == env.loop_head {
                push_indent(out, cur_indent);
                out.push_str("exact ih "); out.push_str(m_next.as_str()); out.push_str(" ");
                out.push_str(hm_next.as_str()); out.push_str(" "); out.push_str(env.ih_prefix.as_str()); out.push_str("\n");
            } else {
                let mut next_p: Vec<SliceSymVal> = Vec::with_capacity(e.args.len());
                for ai in 0usize..e.args.len() {
                    next_p.push(resolve_slice_opnd(e.args[ai], params, res.as_slice()));
                }
                emit_slice_notrap_blk(
                    out, env, blocks, e.to as usize, next_p.as_slice(),
                    m_next.as_str(), hm_next.as_str(), step_depth + 1usize, false, cur_indent, rec_fuel - 1usize,
                );
            }
        }
        PccTerm::Branch { cond, t_edge, f_edge } => {
            let cv = resolve_slice_opnd(*cond, params, res.as_slice());
            let tvs = slice_val_list_str(t_edge.args.as_slice(), params, res.as_slice());
            let fvs = slice_val_list_str(f_edge.args.as_slice(), params, res.as_slice());
            push_indent(out, cur_indent);
            out.push_str("rw [cEval_term_branch "); out.push_str(cv.nat_lean.as_str());
            out.push_str(" "); out.push_str(tvs.as_str());
            out.push_str(" "); out.push_str(fvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");

            push_indent(out, cur_indent);
            out.push_str("cases hCmp : "); out.push_str(cv.nat_lean.as_str()); out.push_str(" with\n");
            // `| true =>`
            push_indent(out, cur_indent);
            out.push_str("| true =>\n");
            push_indent(out, cur_indent + 1usize);
            out.push_str("dsimp only\n");
            if (t_edge.to as usize) == env.loop_head {
                push_indent(out, cur_indent + 1usize);
                out.push_str("have hiNext : i + 1 < n % W.W64.modulus := Pcb.natBlt_eq_true.mp hCmp\n");
                push_indent(out, cur_indent + 1usize);
                out.push_str("exact ih "); out.push_str(m_next.as_str()); out.push_str(" ");
                out.push_str(hm_next.as_str()); out.push_str(" (i + 1) n _ hiNext hModLe\n");
            } else {
                let mut tp: Vec<SliceSymVal> = Vec::with_capacity(t_edge.args.len());
                for ai in 0usize..t_edge.args.len() {
                    tp.push(resolve_slice_opnd(t_edge.args[ai], params, res.as_slice()));
                }
                emit_slice_notrap_blk(
                    out, env, blocks, t_edge.to as usize, tp.as_slice(),
                    m_next.as_str(), hm_next.as_str(), step_depth + 1usize, false, cur_indent + 1usize, rec_fuel - 1usize,
                );
            }
            // `| false =>`
            push_indent(out, cur_indent);
            out.push_str("| false =>\n");
            push_indent(out, cur_indent + 1usize);
            out.push_str("dsimp only\n");
            if (f_edge.to as usize) == env.loop_head {
                push_indent(out, cur_indent + 1usize);
                out.push_str("have hiNext : i + 1 < n % W.W64.modulus := cNat_ble_false_gt hCmp\n");
                push_indent(out, cur_indent + 1usize);
                out.push_str("exact ih "); out.push_str(m_next.as_str()); out.push_str(" ");
                out.push_str(hm_next.as_str()); out.push_str(" (i + 1) n _ hiNext hModLe\n");
            } else {
                let mut fp: Vec<SliceSymVal> = Vec::with_capacity(f_edge.args.len());
                for ai in 0usize..f_edge.args.len() {
                    fp.push(resolve_slice_opnd(f_edge.args[ai], params, res.as_slice()));
                }
                emit_slice_notrap_blk(
                    out, env, blocks, f_edge.to as usize, fp.as_slice(),
                    m_next.as_str(), hm_next.as_str(), step_depth + 1usize, false, cur_indent + 1usize, rec_fuel - 1usize,
                );
            }
        }
        PccTerm::Switch { scrut, arms, default } => {
            let sv = resolve_slice_opnd(*scrut, params, res.as_slice());
            if arms.is_empty() { return; }
            let z_edge = &arms[0usize].1;
            let zvs = slice_val_list_str(z_edge.args.as_slice(), params, res.as_slice());
            let nzvs = slice_val_list_str(default.args.as_slice(), params, res.as_slice());
            if sv.kind == SliceSymKind::Elem32 {
                push_indent(out, cur_indent);
                out.push_str("apply cEval_term_switch_no_trap vElem "); out.push_str(zvs.as_str());
                out.push_str(" "); out.push_str(nzvs.as_str()); out.push_str(" rfl rfl rfl rfl\n");
                // Zero arm
                push_indent(out, cur_indent);
                out.push_str("· ");
                if (z_edge.to as usize) == env.loop_head {
                    out.push_str("exact ih "); out.push_str(m_next.as_str()); out.push_str(" ");
                    out.push_str(hm_next.as_str()); out.push_str(" "); out.push_str(env.ih_prefix.as_str()); out.push_str("\n");
                } else {
                    out.push_str("\n");
                    let mut zp: Vec<SliceSymVal> = Vec::with_capacity(z_edge.args.len());
                    for ai in 0usize..z_edge.args.len() {
                        zp.push(resolve_slice_opnd(z_edge.args[ai], params, res.as_slice()));
                    }
                    emit_slice_notrap_blk(
                        out, env, blocks, z_edge.to as usize, zp.as_slice(),
                        m_next.as_str(), hm_next.as_str(), step_depth + 1usize, false, cur_indent + 1usize, rec_fuel - 1usize,
                    );
                }
                // Default arm
                push_indent(out, cur_indent);
                out.push_str("· ");
                if (default.to as usize) == env.loop_head {
                    out.push_str("exact ih "); out.push_str(m_next.as_str()); out.push_str(" ");
                    out.push_str(hm_next.as_str()); out.push_str(" "); out.push_str(env.ih_prefix.as_str()); out.push_str("\n");
                } else {
                    out.push_str("\n");
                    let mut nzp: Vec<SliceSymVal> = Vec::with_capacity(default.args.len());
                    for ai in 0usize..default.args.len() {
                        nzp.push(resolve_slice_opnd(default.args[ai], params, res.as_slice()));
                    }
                    emit_slice_notrap_blk(
                        out, env, blocks, default.to as usize, nzp.as_slice(),
                        m_next.as_str(), hm_next.as_str(), step_depth + 1usize, false, cur_indent + 1usize, rec_fuel - 1usize,
                    );
                }
            } else {
                // Switch on `k` (CounterDec) in `BackwardDec`
                push_indent(out, cur_indent);
                out.push_str("rw [cEval_term_switch "); out.push_str(sv.nat_lean.as_str());
                out.push_str(" "); out.push_str(zvs.as_str());
                out.push_str(" "); out.push_str(nzvs.as_str()); out.push_str(" rfl rfl rfl rfl]\n");
                push_indent(out, cur_indent);
                out.push_str("cases "); out.push_str(sv.nat_lean.as_str()); out.push_str(" with\n");
                push_indent(out, cur_indent);
                out.push_str("| zero =>\n");
                push_indent(out, cur_indent + 1usize);
                out.push_str("dsimp only\n");
                let mut zp: Vec<SliceSymVal> = Vec::with_capacity(z_edge.args.len());
                for ai in 0usize..z_edge.args.len() {
                    let mut zv = resolve_slice_opnd(z_edge.args[ai], params, res.as_slice());
                    if zv.nat_lean == sv.nat_lean {
                        zv.val_lean = String::from_str(".Word .W64 0");
                        zv.nat_lean = String::from_str("0");
                        zv.lt_proof = String::from_str("(by decide : 0 < W.W64.modulus)");
                    }
                    zp.push(zv);
                }
                emit_slice_notrap_blk(
                    out, env, blocks, z_edge.to as usize, zp.as_slice(),
                    m_next.as_str(), hm_next.as_str(), step_depth + 1usize, false, cur_indent + 1usize, rec_fuel - 1usize,
                );
                push_indent(out, cur_indent);
                out.push_str("| succ k' =>\n");
                push_indent(out, cur_indent + 1usize);
                out.push_str("dsimp only\n");
                push_indent(out, cur_indent + 1usize);
                out.push_str("exact ih "); out.push_str(m_next.as_str()); out.push_str(" ");
                out.push_str(hm_next.as_str()); out.push_str(" k' (Nat.lt_trans (Nat.lt_succ_self k') hk) (Nat.lt_of_succ_lt hLt)\n");
            }
        }
    }
}

fn build_head_params_lean(
    roles: &[SliceSymKind],
    slice_s: &str,
    ctr_s: &str,
    ctr_lt: &str,
    len_s: &str,
    len_lt: &str,
    acc_s: &str,
    acc_lt: &str,
) -> Vec<SliceSymVal> with Alloc {
    let mut ps: Vec<SliceSymVal> = Vec::with_capacity(roles.len());
    for i in 0usize..roles.len() {
        match roles[i] {
            SliceSymKind::Slice => ps.push(SliceSymVal {
                kind: SliceSymKind::Slice,
                val_lean: String::from_str(slice_s),
                nat_lean: String::from_str(slice_s),
                lt_proof: String::new(),
                is_mod_w64: false,
            }),
            SliceSymKind::Counter => {
                let mut vl = String::from_str(".Word .W64 ");
                vl.push_str(ctr_s);
                ps.push(SliceSymVal {
                    kind: SliceSymKind::Counter,
                    val_lean: vl,
                    nat_lean: String::from_str(ctr_s),
                    lt_proof: String::from_str(ctr_lt),
                    is_mod_w64: false,
                });
            }
            SliceSymKind::Len => {
                let mut vl = String::from_str(".Word .W64 ");
                vl.push_str(len_s);
                ps.push(SliceSymVal {
                    kind: SliceSymKind::Len,
                    val_lean: vl,
                    nat_lean: String::from_str(len_s),
                    lt_proof: String::from_str(len_lt),
                    is_mod_w64: false,
                });
            }
            SliceSymKind::Accum => {
                let mut vl = String::from_str(".Word .W64 ");
                vl.push_str(acc_s);
                ps.push(SliceSymVal {
                    kind: SliceSymKind::Accum,
                    val_lean: vl,
                    nat_lean: String::from_str(acc_s),
                    lt_proof: String::from_str(acc_lt),
                    is_mod_w64: false,
                });
            }
            SliceSymKind::Const(v) => {
                let mut ns = String::new();
                push_u64_dec(&mut ns, v);
                let mut vl = String::from_str(".Word .W64 ");
                vl.push_str(ns.as_str());
                let mut ltp = String::from_str("(by decide : ");
                ltp.push_str(ns.as_str()); ltp.push_str(" < W.W64.modulus)");
                ps.push(SliceSymVal {
                    kind: SliceSymKind::Const(v),
                    val_lean: vl,
                    nat_lean: ns,
                    lt_proof: ltp,
                    is_mod_w64: false,
                });
            }
            _ => ps.push(SliceSymVal {
                kind: SliceSymKind::OtherW64,
                val_lean: String::from_str(".Word .W64 0"),
                nat_lean: String::from_str("0"),
                lt_proof: String::from_str("(by decide : 0 < W.W64.modulus)"),
                is_mod_w64: false,
            }),
        }
    }
    ps
}

fn format_symval_list(vs: &[SliceSymVal]) -> String with Alloc {
    let mut s = String::from_str("[");
    for i in 0usize..vs.len() {
        if i > 0usize { s.push_str(", "); }
        s.push_str(vs[i].val_lean.as_str());
    }
    s.push_str("]");
    s
}

/// Emits syntax-directed `_vrLoop`, `_vrLoop_eq_tactile_loop`, `_mFn`, `_run_loop`, `_run_entry`,
/// `_no_trap_head`, `_inst_no_trap`, `_cites_hold` for ANY eligible `&[u32]` loop (`BackwardDec` or `ForwardInc`).
/// Returns `(entry_fuel_s, is_forward)`.
fn emit_slice_loop_proofs(
    out: &mut String,
    a: &PccFunArtifact,
    meta: &TactileLoopProofMeta,
    plan: &SliceLoopPlan,
) -> (String, bool) with Alloc {
    let pfx = a.fn_name.as_str();
    let is_forward = meta.loop_dir == TactileLoopDir::ForwardInc;
    let loop_head = plan.loop_head;
    let step_s = if plan.step_blks > 0usize { plan.step_blks } else { 1usize };
    let exit_from_entry = compute_exit_depth(a.blocks.as_slice(), 0usize, loop_head, 16usize);
    let exit_from_head = compute_exit_depth(a.blocks.as_slice(), loop_head, loop_head, 16usize);
    let max_ex_0 = if exit_from_entry > exit_from_head { exit_from_entry } else { exit_from_head };
    let max_ex = if max_ex_0 > 0usize { max_ex_0 } else { 1usize };
    let is_check_header = match &a.blocks[0usize].term {
        PccTerm::Jump(e) => (e.to as usize) == loop_head,
        _ => false,
    };
    let b_need = exit_from_entry + step_s - 1usize;
    let b_fuel = if is_check_header {
        max_ex
    } else if max_ex >= b_need {
        max_ex
    } else {
        b_need
    };
    let entry_c: usize = if is_check_header {
        b_fuel + 1usize
    } else {
        b_fuel + 1usize - step_s
    };

    let mut s_str = String::new();
    push_u64_dec(&mut s_str, step_s as u64);
    let mut b_str = String::new();
    push_u64_dec(&mut b_str, b_fuel as u64);
    let mut ec_str = String::new();
    push_u64_dec(&mut ec_str, entry_c as u64);
    let mut entry_fuel_fn = String::from_str("(fun xs => ");
    entry_fuel_fn.push_str(s_str.as_str());
    entry_fuel_fn.push_str(" * xs.length + ");
    entry_fuel_fn.push_str(ec_str.as_str());
    entry_fuel_fn.push_str(")");

    let c_lit_val: u64 = match meta.early_exit_eq_val {
        Option::Some(v) => v,
        Option::None => 0u64,
    };
    let mut c_lit_s = String::new();
    push_u64_dec(&mut c_lit_s, c_lit_val);
    let mut init_s = String::new();
    push_u64_dec(&mut init_s, meta.accum_init);
    let op_s = accum_op_lean_sym(meta.accum_op);

    // 1. `_vrLoop`, `_vrLoop_eq_tactile_loop`, `_mFn`
    if !is_forward {
        out.push_str("def "); out.push_str(pfx); out.push_str("_vrLoop (vr : Pcb.ValRadix) : Nat → Nat\n");
        out.push_str("  | 0 => 0\n");
        out.push_str("  | k + 1 =>\n");
        out.push_str("    match vr.get k with\n");
        out.push_str("    | some (.Word .W32 v) => if v == "); out.push_str(c_lit_s.as_str());
        out.push_str(" then "); out.push_str(pfx); out.push_str("_vrLoop vr k else k + 1\n");
        out.push_str("    | _ => 0\n\n");

        out.push_str("theorem "); out.push_str(pfx); out.push_str("_vrLoop_eq_tactile_loop (xs : List UInt32) :\n");
        out.push_str("    ∀ k : Nat, k ≤ xs.length → "); out.push_str(pfx); out.push_str("_vrLoop (Machine.sliceU32ToValRadix xs) k = ");
        out.push_str(pfx); out.push_str("_tactile_loop xs k := by\n");
        out.push_str("  intro k\n");
        out.push_str("  induction k with\n");
        out.push_str("  | zero => intro _; rfl\n");
        out.push_str("  | succ k ih =>\n");
        out.push_str("    intro hk\n");
        out.push_str("    have hLt : k < xs.length := hk\n");
        out.push_str("    unfold "); out.push_str(pfx); out.push_str("_vrLoop\n");
        out.push_str("    conv => rhs; unfold "); out.push_str(pfx); out.push_str("_tactile_loop\n");
        out.push_str("    rw [Machine.sliceU32ToVal_get_eq xs k hLt, List.getElem?_eq_getElem hLt]\n");
        out.push_str("    dsimp only\n");
        out.push_str("    rw [ih (Nat.le_of_succ_le hk)]\n\n");

        out.push_str("def "); out.push_str(pfx); out.push_str("_mFn (args : List Pcb.Val) (tr : Pcb.CoreTrace) : List Pcb.Val × Pcb.CoreTrace :=\n");
        out.push_str("  match args with\n");
        out.push_str("  | [.Arr vr, .Word .W64 n] => ([.Word .W64 ("); out.push_str(pfx); out.push_str("_vrLoop vr n)], tr)\n");
        out.push_str("  | _ => ([], tr)\n\n");
    } else {
        out.push_str("def "); out.push_str(pfx); out.push_str("_vrLoop (vr : Pcb.ValRadix) : Nat → UInt64\n");
        out.push_str("  | 0 => "); out.push_str(init_s.as_str()); out.push_str("\n");
        out.push_str("  | k + 1 =>\n");
        out.push_str("    match vr.get k with\n");
        out.push_str("    | some (.Word .W32 v) => "); out.push_str(pfx); out.push_str("_vrLoop vr k ");
        out.push_str(op_s); out.push_str(" UInt64.ofNat v\n");
        out.push_str("    | _ => "); out.push_str(pfx); out.push_str("_vrLoop vr k\n\n");

        out.push_str("theorem "); out.push_str(pfx); out.push_str("_vrLoop_eq_tactile_loop (xs : List UInt32) :\n");
        out.push_str("    ∀ k : Nat, k ≤ xs.length → "); out.push_str(pfx); out.push_str("_vrLoop (Machine.sliceU32ToValRadix xs) k = ");
        out.push_str(pfx); out.push_str("_tactile_loop xs k := by\n");
        out.push_str("  intro k\n");
        out.push_str("  induction k with\n");
        out.push_str("  | zero => intro _; rfl\n");
        out.push_str("  | succ k ih =>\n");
        out.push_str("    intro hk\n");
        out.push_str("    have hLt : k < xs.length := hk\n");
        out.push_str("    unfold "); out.push_str(pfx); out.push_str("_vrLoop\n");
        out.push_str("    conv => rhs; unfold "); out.push_str(pfx); out.push_str("_tactile_loop\n");
        out.push_str("    rw [Machine.sliceU32ToVal_get_eq xs k hLt, List.getElem?_eq_getElem hLt]\n");
        out.push_str("    dsimp only\n");
        out.push_str("    rw [ih (Nat.le_of_succ_le hk)]\n\n");

        out.push_str("def "); out.push_str(pfx); out.push_str("_mFn (args : List Pcb.Val) (tr : Pcb.CoreTrace) : List Pcb.Val × Pcb.CoreTrace :=\n");
        out.push_str("  match args with\n");
        out.push_str("  | [.Arr vr, .Word .W64 n] => ([.Word .W64 ("); out.push_str(pfx); out.push_str("_vrLoop vr n).toNat], tr)\n");
        out.push_str("  | _ => ([], tr)\n\n");
    }

    // 2. Syntax-directed `_run_loop` on `_progSrc`
    if !is_forward {
        let hp_gen = build_head_params_lean(
            plan.head_roles.as_slice(), "Machine.sliceU32ToVal xs", "(k + 1)", "hLt", "xs.length", "hLenLt", "", "",
        );
        let hp_gen_s = format_symval_list(hp_gen.as_slice());
        out.push_str("private theorem "); out.push_str(pfx); out.push_str("_run_loop (xs : List UInt32) (hLenLt : xs.length < W.W64.modulus) :\n");
        out.push_str("    ∀ (k : Nat), k < xs.length →\n");
        out.push_str("      Pcb.run_block "); out.push_str(pfx); out.push_str("_progSrc (");
        out.push_str(s_str.as_str()); out.push_str(" * k + "); out.push_str(b_str.as_str());
        out.push_str(") ⟨"); push_u64_dec(out, a.fid); out.push_str("⟩ ");
        push_u64_dec(out, loop_head as u64); out.push_str(" "); out.push_str(hp_gen_s.as_str()); out.push_str(" [] =\n");
        out.push_str("        some (.Ret [.Word .W64 ("); out.push_str(pfx); out.push_str("_tactile_loop xs (k + 1))] []) := by\n");
        out.push_str("  intro k\n");
        out.push_str("  induction k with\n");

        // Base case `k = 0`
        out.push_str("  | zero =>\n");
        out.push_str("    intro hk\n");
        out.push_str("    have hLt1 : 0 + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hk hLenLt\n");
        let hp0 = build_head_params_lean(
            plan.head_roles.as_slice(), "Machine.sliceU32ToVal xs", "1", "hLt1", "xs.length", "hLenLt", "", "",
        );
        let hp0_s = format_symval_list(hp0.as_slice());
        out.push_str("    change Pcb.runCore "); out.push_str(pfx); out.push_str("_progSrc ");
        out.push_str(b_str.as_str()); out.push_str(" (.block ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" ");
        out.push_str(hp0_s.as_str()); out.push_str(" []) = _\n");
        let env0 = SliceRunEnv {
            pfx: a.fn_name.clone(),
            fid: a.fid,
            loop_head,
            is_forward: false,
            accum_op: meta.accum_op,
            c_lit: c_lit_val,
            is_base_case: true,
            idx_expr: String::from_str("0"),
            idx_lt_proof: String::from_str("hk"),
            idx_inc_lt_w64: String::new(),
            acc_u64_expr: String::new(),
            acc_next_u64_expr: String::new(),
            ih_call: String::new(),
            hsum_name: String::new(),
            hi1_name: String::new(),
        };
        emit_slice_run_blk(out, &env0, a.blocks.as_slice(), loop_head, hp0.as_slice(), "", b_fuel, false, 2usize, 16usize);

        // Step case `k = k' + 1`
        out.push_str("  | succ k' ih =>\n");
        out.push_str("    intro hk\n");
        out.push_str("    have hLtSucc : (k' + 1) + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hk hLenLt\n");
        let hp1 = build_head_params_lean(
            plan.head_roles.as_slice(), "Machine.sliceU32ToVal xs", "(k' + 2)", "hLtSucc", "xs.length", "hLenLt", "", "",
        );
        let hp1_s = format_symval_list(hp1.as_slice());
        let mut fv1 = s_str.clone();
        fv1.push_str(" * k'");
        let f_step_tot = b_fuel + step_s;
        let f_step_s = format_fuel_term(fv1.as_str(), f_step_tot);
        out.push_str("    change Pcb.runCore "); out.push_str(pfx); out.push_str("_progSrc ");
        out.push_str(f_step_s.as_str()); out.push_str(" (.block ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" ");
        out.push_str(hp1_s.as_str()); out.push_str(" []) = _\n");
        let env1 = SliceRunEnv {
            pfx: a.fn_name.clone(),
            fid: a.fid,
            loop_head,
            is_forward: false,
            accum_op: meta.accum_op,
            c_lit: c_lit_val,
            is_base_case: false,
            idx_expr: String::from_str("(k' + 1)"),
            idx_lt_proof: String::from_str("hk"),
            idx_inc_lt_w64: String::new(),
            acc_u64_expr: String::new(),
            acc_next_u64_expr: String::new(),
            ih_call: String::from_str("exact ih (Nat.lt_trans (Nat.lt_succ_self k') hk)"),
            hsum_name: String::new(),
            hi1_name: String::new(),
        };
        emit_slice_run_blk(out, &env1, a.blocks.as_slice(), loop_head, hp1.as_slice(), fv1.as_str(), f_step_tot, false, 2usize, 16usize);
        out.push_str("\n");
    } else {
        // ForwardInc `_run_loop`: `acc = (<pfx>_tactile_loop xs i)`!
        let mut acc_i_u64 = String::from_str("(");
        acc_i_u64.push_str(pfx); acc_i_u64.push_str("_tactile_loop xs i)");
        let mut acc_i_nat = acc_i_u64.clone();
        acc_i_nat.push_str(".toNat");
        let mut acc_i_lt = String::from_str("(cUInt64_toNat_lt ");
        acc_i_lt.push_str(acc_i_u64.as_str()); acc_i_lt.push_str(")");
        let mut acc_i1_u64 = String::from_str("(");
        acc_i1_u64.push_str(pfx); acc_i1_u64.push_str("_tactile_loop xs (i + 1))");

        let hp_gen = build_head_params_lean(
            plan.head_roles.as_slice(), "Machine.sliceU32ToVal xs", "i", "hiLt", "xs.length", "hLenLt",
            acc_i_nat.as_str(), acc_i_lt.as_str(),
        );
        let hp_gen_s = format_symval_list(hp_gen.as_slice());

        out.push_str("private theorem "); out.push_str(pfx); out.push_str("_run_loop (xs : List UInt32) (hLenLt : xs.length < W.W64.modulus) :\n");
        if is_check_header {
            out.push_str("    ∀ (rem i : Nat), i + rem = xs.length →\n");
        } else {
            out.push_str("    ∀ (rem i : Nat), i + rem + 1 = xs.length →\n");
        }
        out.push_str("      Pcb.run_block "); out.push_str(pfx); out.push_str("_progSrc (");
        out.push_str(s_str.as_str()); out.push_str(" * rem + "); out.push_str(b_str.as_str());
        out.push_str(") ⟨"); push_u64_dec(out, a.fid); out.push_str("⟩ ");
        push_u64_dec(out, loop_head as u64); out.push_str(" "); out.push_str(hp_gen_s.as_str()); out.push_str(" [] =\n");
        out.push_str("        some (.Ret [.Word .W64 ("); out.push_str(pfx); out.push_str("_tactile_loop xs xs.length).toNat] []) := by\n");
        out.push_str("  intro rem\n");
        out.push_str("  induction rem with\n");

        // Base case `rem = 0`
        out.push_str("  | zero =>\n");
        out.push_str("    intro i hSum\n");
        if is_check_header {
            out.push_str("    have hiEq : i = xs.length := hSum\n");
            out.push_str("    have hiLt : i < W.W64.modulus := hiEq ▸ hLenLt\n");
        } else {
            out.push_str("    have hSum1 : i + 1 = xs.length := hSum\n");
            out.push_str("    have hi : i < xs.length := hSum1 ▸ Nat.lt_succ_self i\n");
            out.push_str("    have hiLt : i < W.W64.modulus := Nat.lt_trans hi hLenLt\n");
            out.push_str("    have hLtInc : i + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hi hLenLt\n");
        }
        out.push_str("    change Pcb.runCore "); out.push_str(pfx); out.push_str("_progSrc ");
        out.push_str(b_str.as_str()); out.push_str(" (.block ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" ");
        out.push_str(hp_gen_s.as_str()); out.push_str(" []) = _\n");
        let env0 = SliceRunEnv {
            pfx: a.fn_name.clone(),
            fid: a.fid,
            loop_head,
            is_forward: true,
            accum_op: meta.accum_op,
            c_lit: c_lit_val,
            is_base_case: true,
            idx_expr: String::from_str("i"),
            idx_lt_proof: String::from_str("hi"),
            idx_inc_lt_w64: String::from_str("hLtInc"),
            acc_u64_expr: acc_i_u64.clone(),
            acc_next_u64_expr: acc_i1_u64.clone(),
            ih_call: String::new(),
            hsum_name: String::from_str(if is_check_header { "hiEq" } else { "hSum1" }),
            hi1_name: String::new(),
        };
        emit_slice_run_blk(out, &env0, a.blocks.as_slice(), loop_head, hp_gen.as_slice(), "", b_fuel, false, 2usize, 16usize);

        // Step case `rem = r' + 1`
        out.push_str("  | succ r' ih =>\n");
        out.push_str("    intro i hSum\n");
        if is_check_header {
            out.push_str("    have hi : i < xs.length := cLt_of_add_succ_eq hSum\n");
            out.push_str("    have hiLt : i < W.W64.modulus := Nat.lt_trans hi hLenLt\n");
            out.push_str("    have hLtInc : i + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hi hLenLt\n");
            out.push_str("    have hNextSum : (i + 1) + r' = xs.length := Eq.trans (Eq.symm (Nat.add_assoc i 1 r')) (Eq.trans (congrArg (fun x => i + x) (Nat.add_comm 1 r')) hSum)\n");
        } else {
            out.push_str("    have hi : i < xs.length := cLt_of_add_succ_eq hSum\n");
            out.push_str("    have hiLt : i < W.W64.modulus := Nat.lt_trans hi hLenLt\n");
            out.push_str("    have hLtInc : i + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hi hLenLt\n");
            out.push_str("    have hNextSum : (i + 1) + r' + 1 = xs.length := cAdd_succ_shift hSum\n");
            out.push_str("    have hi1 : i + 1 < xs.length := cLt_of_add_succ_eq hNextSum\n");
        }
        let mut fv1 = s_str.clone();
        fv1.push_str(" * r'");
        let f_step_tot = b_fuel + step_s;
        let f_step_s = format_fuel_term(fv1.as_str(), f_step_tot);
        out.push_str("    change Pcb.runCore "); out.push_str(pfx); out.push_str("_progSrc ");
        out.push_str(f_step_s.as_str()); out.push_str(" (.block ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" ");
        out.push_str(hp_gen_s.as_str()); out.push_str(" []) = _\n");
        let env1 = SliceRunEnv {
            pfx: a.fn_name.clone(),
            fid: a.fid,
            loop_head,
            is_forward: true,
            accum_op: meta.accum_op,
            c_lit: c_lit_val,
            is_base_case: false,
            idx_expr: String::from_str("i"),
            idx_lt_proof: String::from_str("hi"),
            idx_inc_lt_w64: String::from_str("hLtInc"),
            acc_u64_expr: acc_i_u64,
            acc_next_u64_expr: acc_i1_u64,
            ih_call: String::from_str("exact ih (i + 1) hNextSum"),
            hsum_name: String::new(),
            hi1_name: String::from_str(if is_check_header { "hi" } else { "hi1" }),
        };
        emit_slice_run_blk(out, &env1, a.blocks.as_slice(), loop_head, hp_gen.as_slice(), fv1.as_str(), f_step_tot, false, 2usize, 16usize);
        out.push_str("\n");
    }

    // 3. Syntax-directed `_run_entry` on `_progSrc`
    out.push_str("private theorem "); out.push_str(pfx); out.push_str("_run_entry (xs : List UInt32) (hLenLt : xs.length < W.W64.modulus) :\n");
    out.push_str("    Pcb.run_fun "); out.push_str(pfx); out.push_str("_progSrc (");
    out.push_str(s_str.as_str()); out.push_str(" * xs.length + "); out.push_str(ec_str.as_str());
    out.push_str(") ⟨"); push_u64_dec(out, a.fid);
    out.push_str("⟩ [Machine.sliceU32ToVal xs, .Word .W64 xs.length] [] =\n");
    out.push_str("      some (.Ret [.Word .W64 ("); out.push_str(pfx); out.push_str("_tactile_loop xs xs.length)");
    if is_forward { out.push_str(".toNat"); }
    out.push_str("] []) := by\n");

    let blk0 = &a.blocks[0usize];
    let np0 = blk0.num_params as u64;
    let d0 = slice_blk_depth(blk0);
    let mut fv_ent = s_str.clone();
    fv_ent.push_str(" * xs.length");
    let ent_rem_s = format_fuel_term(fv_ent.as_str(), entry_c - 1usize);
    out.push_str("  rw [cEval_runCore_fun "); out.push_str(pfx); out.push_str("_progSrc ");
    out.push_str(ent_rem_s.as_str()); out.push_str(" ⟨"); push_u64_dec(out, a.fid);
    out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funSrc _ _ [] ");
    push_u64_dec(out, np0); out.push_str(" "); push_u64_dec(out, d0);
    out.push_str(" rfl rfl rfl rfl rfl rfl]; dsimp only\n");

    let mut p0_vals: Vec<SliceSymVal> = Vec::with_capacity(2usize);
    p0_vals.push(SliceSymVal {
        kind: SliceSymKind::Slice,
        val_lean: String::from_str("Machine.sliceU32ToVal xs"),
        nat_lean: String::from_str("Machine.sliceU32ToVal xs"),
        lt_proof: String::new(),
        is_mod_w64: false,
    });
    p0_vals.push(SliceSymVal {
        kind: SliceSymKind::Len,
        val_lean: String::from_str(".Word .W64 xs.length"),
        nat_lean: String::from_str("xs.length"),
        lt_proof: String::from_str("hLenLt"),
        is_mod_w64: false,
    });
    let mut r0_vals: Vec<SliceSymVal> = Vec::with_capacity(blk0.body.len());
    for ii in 0usize..blk0.body.len() {
        let inst = &blk0.body[ii];
        let args_s = slice_inst_args_str(inst.src_op, inst.args.as_slice(), p0_vals.as_slice(), r0_vals.as_slice());
        let mut op_pf = String::from_str("rfl");
        let rval: SliceSymVal = match inst.src_op {
            PccOp::SliceCopy => resolve_slice_opnd(inst.args[0usize], p0_vals.as_slice(), r0_vals.as_slice()),
            PccOp::WrapOr => {
                let a0 = resolve_slice_opnd(inst.args[0usize], p0_vals.as_slice(), r0_vals.as_slice());
                op_pf = String::from_str("(cCoreStep_or_zero_lt ");
                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(")");
                a0
            }
            PccOp::CmpLt => {
                let a0 = resolve_slice_opnd(inst.args[0usize], p0_vals.as_slice(), r0_vals.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], p0_vals.as_slice(), r0_vals.as_slice());
                op_pf = String::from_str("(cCoreStep_cmpLt_lt ");
                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(" ");
                op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                let mut nl = String::from_str("(Pcb.natBlt ");
                nl.push_str(a0.nat_lean.as_str()); nl.push_str(" ");
                nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                let mut vl = String::from_str(".Bool ");
                vl.push_str(nl.as_str());
                SliceSymVal { kind: SliceSymKind::CmpLtZeroLen, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
            }
            PccOp::CmpLe => {
                let a0 = resolve_slice_opnd(inst.args[0usize], p0_vals.as_slice(), r0_vals.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], p0_vals.as_slice(), r0_vals.as_slice());
                op_pf = String::from_str("(cCoreStep_cmpLe_lt ");
                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(" ");
                op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                let mut nl = String::from_str("(Nat.ble ");
                nl.push_str(a0.nat_lean.as_str()); nl.push_str(" ");
                nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                let mut vl = String::from_str(".Bool ");
                vl.push_str(nl.as_str());
                SliceSymVal { kind: SliceSymKind::CmpLeLenZero, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
            }
            _ => resolve_slice_opnd(PccOpnd::Lit0, p0_vals.as_slice(), r0_vals.as_slice()),
        };
        out.push_str("  rw [cEval_step_op "); out.push_str(args_s.as_str());
        out.push_str(" ["); out.push_str(rval.val_lean.as_str());
        out.push_str("] [] "); push_u64_dec(out, (ii + 1usize) as u64);
        out.push_str(" rfl "); out.push_str(op_pf.as_str()); out.push_str(" rfl rfl]\n");
        r0_vals.push(rval);
    }

    match &blk0.term {
        PccTerm::Jump(e) => {
            let evs = slice_val_list_str(e.args.as_slice(), p0_vals.as_slice(), r0_vals.as_slice());
            out.push_str("  rw [cEval_term_jump "); out.push_str(evs.as_str()); out.push_str(" rfl rfl]\n");
            if is_forward {
                out.push_str("  exact "); out.push_str(pfx); out.push_str("_run_loop xs hLenLt xs.length 0 (Nat.zero_add xs.length)\n\n");
            } else {
                out.push_str("  exact "); out.push_str(pfx); out.push_str("_run_loop xs hLenLt xs.length (Nat.le_refl xs.length)\n\n");
            }
        }
        PccTerm::Switch { scrut, arms, default } => {
            let sv = resolve_slice_opnd(*scrut, p0_vals.as_slice(), r0_vals.as_slice());
            let z_edge = &arms[0usize].1;
            let zvs = slice_val_list_str(z_edge.args.as_slice(), p0_vals.as_slice(), r0_vals.as_slice());
            let nzvs = slice_val_list_str(default.args.as_slice(), p0_vals.as_slice(), r0_vals.as_slice());
            out.push_str("  rw [cEval_term_switch "); out.push_str(sv.nat_lean.as_str());
            out.push_str(" "); out.push_str(zvs.as_str()); out.push_str(" "); out.push_str(nzvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");
            out.push_str("  cases hLen : xs.length with\n");
            out.push_str("  | zero =>\n");
            out.push_str("    dsimp only ["); out.push_str(pfx); out.push_str("_tactile_loop]\n");
            let mut zp: Vec<SliceSymVal> = Vec::with_capacity(z_edge.args.len());
            for ai in 0usize..z_edge.args.len() {
                let mut zv = resolve_slice_opnd(z_edge.args[ai], p0_vals.as_slice(), r0_vals.as_slice());
                if zv.kind == SliceSymKind::Len {
                    zv.val_lean = String::from_str(".Word .W64 0");
                    zv.nat_lean = String::from_str("0");
                    zv.lt_proof = String::from_str("(by decide : 0 < W.W64.modulus)");
                }
                zp.push(zv);
            }
            let env_z = SliceRunEnv {
                pfx: a.fn_name.clone(), fid: a.fid, loop_head, is_forward, accum_op: meta.accum_op,
                c_lit: c_lit_val, is_base_case: true, idx_expr: String::new(), idx_lt_proof: String::new(),
                idx_inc_lt_w64: String::new(), acc_u64_expr: String::new(), acc_next_u64_expr: String::new(),
                ih_call: String::new(), hsum_name: String::new(), hi1_name: String::new(),
            };
            emit_slice_run_blk(out, &env_z, a.blocks.as_slice(), z_edge.to as usize, zp.as_slice(), "", entry_c - 1usize, false, 2usize, 8usize);
            out.push_str("  | succ k =>\n");
            out.push_str("    dsimp only\n");
            if !is_forward {
                out.push_str("    have hk : k < xs.length := hLen ▸ Nat.lt_succ_self k\n");
                out.push_str("    exact "); out.push_str(pfx); out.push_str("_run_loop xs hLenLt k hk\n\n");
            } else {
                out.push_str("    have hSum : 0 + k + 1 = xs.length := Eq.trans (congrArg (fun x => x + 1) (Nat.zero_add k)) hLen.symm\n");
                out.push_str("    have hRun := "); out.push_str(pfx); out.push_str("_run_loop xs hLenLt k 0 hSum\n");
                out.push_str("    rw [hLen] at hRun; exact hRun\n\n");
            }
        }
        PccTerm::Branch { cond, t_edge, f_edge } => {
            let cv = resolve_slice_opnd(*cond, p0_vals.as_slice(), r0_vals.as_slice());
            let tvs = slice_val_list_str(t_edge.args.as_slice(), p0_vals.as_slice(), r0_vals.as_slice());
            let fvs = slice_val_list_str(f_edge.args.as_slice(), p0_vals.as_slice(), r0_vals.as_slice());
            let z_edge = if (t_edge.to as usize) == loop_head { f_edge } else { t_edge };
            out.push_str("  rw [cEval_term_branch "); out.push_str(cv.nat_lean.as_str());
            out.push_str(" "); out.push_str(tvs.as_str()); out.push_str(" "); out.push_str(fvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");
            out.push_str("  cases hLen : xs.length with\n");
            out.push_str("  | zero =>\n");
            out.push_str("    dsimp only [Pcb.natBlt, Nat.ble, "); out.push_str(pfx); out.push_str("_tactile_loop]\n");
            let mut zp: Vec<SliceSymVal> = Vec::with_capacity(z_edge.args.len());
            for ai in 0usize..z_edge.args.len() {
                let mut zv = resolve_slice_opnd(z_edge.args[ai], p0_vals.as_slice(), r0_vals.as_slice());
                if zv.kind == SliceSymKind::Len {
                    zv.val_lean = String::from_str(".Word .W64 0");
                    zv.nat_lean = String::from_str("0");
                    zv.lt_proof = String::from_str("(by decide : 0 < W.W64.modulus)");
                }
                zp.push(zv);
            }
            let env_z = SliceRunEnv {
                pfx: a.fn_name.clone(), fid: a.fid, loop_head, is_forward, accum_op: meta.accum_op,
                c_lit: c_lit_val, is_base_case: true, idx_expr: String::new(), idx_lt_proof: String::new(),
                idx_inc_lt_w64: String::new(), acc_u64_expr: String::new(), acc_next_u64_expr: String::new(),
                ih_call: String::new(), hsum_name: String::new(), hi1_name: String::new(),
            };
            emit_slice_run_blk(out, &env_z, a.blocks.as_slice(), z_edge.to as usize, zp.as_slice(), "", entry_c - 1usize, false, 2usize, 8usize);
            out.push_str("  | succ k =>\n");
            out.push_str("    dsimp only [Pcb.natBlt, Nat.ble]\n");
            if !is_forward {
                out.push_str("    have hk : k < xs.length := hLen ▸ Nat.lt_succ_self k\n");
                out.push_str("    exact "); out.push_str(pfx); out.push_str("_run_loop xs hLenLt k hk\n\n");
            } else {
                out.push_str("    have hSum : 0 + k + 1 = xs.length := Eq.trans (congrArg (fun x => x + 1) (Nat.zero_add k)) hLen.symm\n");
                out.push_str("    have hRun := "); out.push_str(pfx); out.push_str("_run_loop xs hLenLt k 0 hSum\n");
                out.push_str("    rw [hLen] at hRun; exact hRun\n\n");
            }
        }
        PccTerm::Return(_) => {
            out.push_str("  exact cEval_term_ret rfl rfl\n\n");
        }
    }

    // 4. Syntax-directed `_no_trap_head` and `_inst_no_trap` on `_progInst` (ZERO omega, ZERO simp!)
    if !is_forward {
        let hp_nt = build_head_params_lean(
            plan.head_roles.as_slice(), ".Arr vr", "(k + 1)", "hLt", "vr.size", "", "", "",
        );
        let hp_nt_s = format_symval_list(hp_nt.as_slice());
        out.push_str("private theorem "); out.push_str(pfx); out.push_str("_no_trap_head (vr : Pcb.ValRadix) (tr : Pcb.CoreTrace) (tc : Pcb.TrapCode) :\n");
        out.push_str("    ∀ (M m : Nat), m ≤ M → ∀ (k : Nat), k < vr.size → k + 1 < W.W64.modulus →\n");
        out.push_str("      Pcb.run_block "); out.push_str(pfx); out.push_str("_progInst m ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" "); out.push_str(hp_nt_s.as_str());
        out.push_str(" tr ≠ some (.Trapped tc) := by\n");
        out.push_str("  intro M\n  induction M with\n");
        out.push_str("  | zero =>\n    intro m hm _ _ _\n    cases m with\n");
        out.push_str("    | zero => intro h; nomatch h\n    | succ m' => exact False.elim (Nat.not_succ_le_zero m' hm)\n");
        out.push_str("  | succ M ih =>\n    intro m hm k hk hLt\n    cases m with\n");
        out.push_str("    | zero => intro h; nomatch h\n    | succ m1 =>\n");
        out.push_str("      have hm1 : m1 ≤ M := Nat.le_of_succ_le_succ hm\n");
        out.push_str("      change Pcb.runCore "); out.push_str(pfx); out.push_str("_progInst (m1 + 1) (.block ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" "); out.push_str(hp_nt_s.as_str()); out.push_str(" tr) ≠ _\n");
        let nt_env = SliceNoTrapEnv {
            pfx: a.fn_name.clone(),
            fid: a.fid,
            loop_head,
            is_forward: false,
            idx_expr: String::from_str("k"),
            idx_vr_lt: String::from_str("hk"),
            idx_inc_lt_w64: String::new(),
            len_expr: String::new(),
            ih_prefix: String::from_str("k' (Nat.lt_trans (Nat.lt_succ_self k') hk) (Nat.lt_of_succ_lt hLt)"),
        };
        emit_slice_notrap_blk(out, &nt_env, a.blocks.as_slice(), loop_head, hp_nt.as_slice(), "m1", "hm1", 1usize, true, 3usize, 16usize);
        out.push_str("\n");
    } else {
        let hp_nt = build_head_params_lean(
            plan.head_roles.as_slice(), ".Arr vr", "i", "hiLt", "n", "", "acc", "",
        );
        let hp_nt_s = format_symval_list(hp_nt.as_slice());
        out.push_str("private theorem "); out.push_str(pfx); out.push_str("_no_trap_head (vr : Pcb.ValRadix) (tr : Pcb.CoreTrace) (tc : Pcb.TrapCode) :\n");
        if is_check_header {
            out.push_str("    ∀ (M m : Nat), m ≤ M → ∀ (i n acc : Nat), i ≤ n % W.W64.modulus → n % W.W64.modulus ≤ vr.size →\n");
        } else {
            out.push_str("    ∀ (M m : Nat), m ≤ M → ∀ (i n acc : Nat), i < n % W.W64.modulus → n % W.W64.modulus ≤ vr.size →\n");
        }
        out.push_str("      Pcb.run_block "); out.push_str(pfx); out.push_str("_progInst m ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" "); out.push_str(hp_nt_s.as_str());
        out.push_str(" tr ≠ some (.Trapped tc) := by\n");
        out.push_str("  intro M\n  induction M with\n");
        out.push_str("  | zero =>\n    intro m hm _ _ _ _ _\n    cases m with\n");
        out.push_str("    | zero => intro h; nomatch h\n    | succ m' => exact False.elim (Nat.not_succ_le_zero m' hm)\n");
        out.push_str("  | succ M ih =>\n    intro m hm i n acc hi hModLe\n    cases m with\n");
        out.push_str("    | zero => intro h; nomatch h\n    | succ m1 =>\n");
        out.push_str("      have hm1 : m1 ≤ M := Nat.le_of_succ_le_succ hm\n");
        out.push_str("      have hNModLt : n % W.W64.modulus < W.W64.modulus := Nat.mod_lt n (by decide : 0 < W.W64.modulus)\n");
        if !is_check_header {
            out.push_str("      have hiVr : i < vr.size := Nat.lt_of_lt_of_le hi hModLe\n");
            out.push_str("      have hiLt : i < W.W64.modulus := Nat.lt_trans hi hNModLt\n");
            out.push_str("      have hLtInc : i + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hi hNModLt\n");
        } else {
            out.push_str("      have hiLt : i < W.W64.modulus := Nat.lt_of_le_of_lt hi hNModLt\n");
        }
        out.push_str("      change Pcb.runCore "); out.push_str(pfx); out.push_str("_progInst (m1 + 1) (.block ⟨"); push_u64_dec(out, a.fid);
        out.push_str("⟩ "); push_u64_dec(out, loop_head as u64); out.push_str(" "); out.push_str(hp_nt_s.as_str()); out.push_str(" tr) ≠ _\n");
        let nt_env = SliceNoTrapEnv {
            pfx: a.fn_name.clone(),
            fid: a.fid,
            loop_head,
            is_forward: true,
            idx_expr: String::from_str("i"),
            idx_vr_lt: String::from_str("hiVr"),
            idx_inc_lt_w64: String::from_str("hLtInc"),
            len_expr: String::from_str("n"),
            ih_prefix: String::from_str("(i + 1) n _ hiNext hModLe"),
        };
        emit_slice_notrap_blk(out, &nt_env, a.blocks.as_slice(), loop_head, hp_nt.as_slice(), "m1", "hm1", 1usize, true, 3usize, 16usize);
        out.push_str("\n");
    }

    // 5. Syntax-directed `_inst_no_trap` on `_progInst`
    out.push_str("private theorem "); out.push_str(pfx); out.push_str("_inst_no_trap (a : List Pcb.Val) (tr : Pcb.CoreTrace) (m : Nat) (tc : Pcb.TrapCode)\n");
    out.push_str("    (hSafe : Pcb.safe_req "); out.push_str(pfx); out.push_str("_progInst ⟨"); push_u64_dec(out, a.fid); out.push_str("⟩ a tr) :\n");
    out.push_str("    Pcb.run_fun "); out.push_str(pfx); out.push_str("_progInst m ⟨"); push_u64_dec(out, a.fid);
    out.push_str("⟩ a tr ≠ some (.Trapped tc) := by\n");
    out.push_str("  have hPre : Pcb.progReq "); out.push_str(pfx); out.push_str("_progInst ⟨"); push_u64_dec(out, a.fid);
    out.push_str("⟩ a tr := ((Pcb.safe_req_iff "); out.push_str(pfx); out.push_str("_progInst ⟨"); push_u64_dec(out, a.fid); out.push_str("⟩ a tr).mp hSafe).1\n");
    out.push_str("  cases m with\n  | zero => intro h; nomatch h\n  | succ m1 =>\n");
    out.push_str("    cases a with\n    | nil => intro h; nomatch h\n    | cons a0 r1 =>\n");
    out.push_str("      cases r1 with\n      | nil => intro h; nomatch h\n      | cons a1 r2 =>\n");
    out.push_str("        cases r2 with\n        | cons _ _ => intro h; nomatch h\n        | nil =>\n");
    out.push_str("          have ⟨vr, n, hEq, hModLe⟩ := cMkSliceLenClause_elim [a0, a1] tr rfl hPre\n");
    out.push_str("          injection hEq with ha0 hEq1; injection hEq1 with ha1 _; subst ha0; subst ha1\n");
    out.push_str("          rw [cEval_runCore_fun "); out.push_str(pfx); out.push_str("_progInst m1 ⟨"); push_u64_dec(out, a.fid);
    out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funInst _ _ tr ");
    push_u64_dec(out, np0); out.push_str(" "); push_u64_dec(out, d0);
    out.push_str(" rfl rfl rfl rfl rfl rfl]; dsimp only\n");

    let mut p0_nt: Vec<SliceSymVal> = Vec::with_capacity(2usize);
    p0_nt.push(SliceSymVal {
        kind: SliceSymKind::Slice,
        val_lean: String::from_str(".Arr vr"),
        nat_lean: String::from_str(".Arr vr"),
        lt_proof: String::new(),
        is_mod_w64: false,
    });
    p0_nt.push(SliceSymVal {
        kind: SliceSymKind::Len,
        val_lean: String::from_str(".Word .W64 n"),
        nat_lean: String::from_str("n"),
        lt_proof: String::new(),
        is_mod_w64: false,
    });
    let mut r0_nt: Vec<SliceSymVal> = Vec::with_capacity(blk0.body.len());
    for ii in 0usize..blk0.body.len() {
        let inst = &blk0.body[ii];
        let args_s = slice_inst_args_str(inst.src_op, inst.args.as_slice(), p0_nt.as_slice(), r0_nt.as_slice());
        let mut op_pf = String::from_str("rfl");
        let rval: SliceSymVal = match inst.src_op {
            PccOp::SliceCopy => resolve_slice_opnd(inst.args[0usize], p0_nt.as_slice(), r0_nt.as_slice()),
            PccOp::WrapOr => {
                let a0 = resolve_slice_opnd(inst.args[0usize], p0_nt.as_slice(), r0_nt.as_slice());
                if !a0.lt_proof.is_empty() {
                    op_pf = String::from_str("(cCoreStep_or_zero_lt ");
                    op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(")");
                    a0
                } else {
                    op_pf = String::from_str("cCoreStep_or_zero");
                    let mut nl = String::from_str("(");
                    nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus)");
                    let mut vl = String::from_str(".Word .W64 ");
                    vl.push_str(nl.as_str());
                    SliceSymVal {
                        kind: a0.kind,
                        val_lean: vl,
                        nat_lean: nl,
                        lt_proof: String::from_str("(Nat.mod_lt _ (by decide : 0 < W.W64.modulus))"),
                        is_mod_w64: true,
                    }
                }
            }
            PccOp::CmpLt => {
                let a0 = resolve_slice_opnd(inst.args[0usize], p0_nt.as_slice(), r0_nt.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], p0_nt.as_slice(), r0_nt.as_slice());
                op_pf = String::from_str("(cCoreStep_cmpLt_mod ");
                op_pf.push_str(a0.lt_proof.as_str()); op_pf.push_str(")");
                let mut nl = String::from_str("(Pcb.natBlt ");
                nl.push_str(a0.nat_lean.as_str()); nl.push_str(" (");
                nl.push_str(a1.nat_lean.as_str()); nl.push_str(" % W.W64.modulus))");
                let mut vl = String::from_str(".Bool ");
                vl.push_str(nl.as_str());
                SliceSymVal { kind: SliceSymKind::CmpLtZeroLen, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
            }
            PccOp::CmpLe => {
                let a0 = resolve_slice_opnd(inst.args[0usize], p0_nt.as_slice(), r0_nt.as_slice());
                let a1 = resolve_slice_opnd(inst.args[1usize], p0_nt.as_slice(), r0_nt.as_slice());
                op_pf = String::from_str("(cCoreStep_cmpLe_mod ");
                op_pf.push_str(a1.lt_proof.as_str()); op_pf.push_str(")");
                let mut nl = String::from_str("(Nat.ble (");
                nl.push_str(a0.nat_lean.as_str()); nl.push_str(" % W.W64.modulus) ");
                nl.push_str(a1.nat_lean.as_str()); nl.push_str(")");
                let mut vl = String::from_str(".Bool ");
                vl.push_str(nl.as_str());
                SliceSymVal { kind: SliceSymKind::CmpLeLenZero, val_lean: vl, nat_lean: nl, lt_proof: String::new(), is_mod_w64: false }
            }
            _ => resolve_slice_opnd(PccOpnd::Lit0, p0_nt.as_slice(), r0_nt.as_slice()),
        };
        out.push_str("          rw [cEval_step_op "); out.push_str(args_s.as_str());
        out.push_str(" ["); out.push_str(rval.val_lean.as_str());
        out.push_str("] tr "); push_u64_dec(out, (ii + 1usize) as u64);
        out.push_str(" rfl "); out.push_str(op_pf.as_str()); out.push_str(" rfl rfl]\n");
        r0_nt.push(rval);
    }

    let nt_exit_env = SliceNoTrapEnv {
        pfx: a.fn_name.clone(), fid: a.fid, loop_head, is_forward,
        idx_expr: String::new(), idx_vr_lt: String::new(), idx_inc_lt_w64: String::new(),
        len_expr: String::new(), ih_prefix: String::new(),
    };
    match &blk0.term {
        PccTerm::Jump(e) => {
            let evs = slice_val_list_str(e.args.as_slice(), p0_nt.as_slice(), r0_nt.as_slice());
            out.push_str("          rw [cEval_term_jump "); out.push_str(evs.as_str()); out.push_str(" rfl rfl]\n");
            out.push_str("          exact "); out.push_str(pfx); out.push_str("_no_trap_head vr tr tc m1 m1 (Nat.le_refl m1) 0 _ ");
            out.push_str(init_s.as_str()); out.push_str(" (Nat.zero_le _) (by first | exact hModLe | (rw [Nat.mod_mod]; exact hModLe))\n\n");
        }
        PccTerm::Switch { scrut, arms, default } => {
            let sv = resolve_slice_opnd(*scrut, p0_nt.as_slice(), r0_nt.as_slice());
            let z_edge = &arms[0usize].1;
            let zvs = slice_val_list_str(z_edge.args.as_slice(), p0_nt.as_slice(), r0_nt.as_slice());
            let nzvs = slice_val_list_str(default.args.as_slice(), p0_nt.as_slice(), r0_nt.as_slice());
            out.push_str("          rw [cEval_term_switch "); out.push_str(sv.nat_lean.as_str());
            out.push_str(" "); out.push_str(zvs.as_str()); out.push_str(" "); out.push_str(nzvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");
            out.push_str("          cases hMod : n % W.W64.modulus with\n");
            out.push_str("          | zero =>\n            dsimp only\n");
            let mut zp: Vec<SliceSymVal> = Vec::with_capacity(z_edge.args.len());
            for ai in 0usize..z_edge.args.len() {
                zp.push(resolve_slice_opnd(z_edge.args[ai], p0_nt.as_slice(), r0_nt.as_slice()));
            }
            emit_slice_notrap_blk(out, &nt_exit_env, a.blocks.as_slice(), z_edge.to as usize, zp.as_slice(), "m1", "", 1usize, false, 6usize, 8usize);
            out.push_str("          | succ k =>\n            dsimp only\n");
            if !is_forward {
                out.push_str("            have hk : k < vr.size := by rw [hMod] at hModLe; exact hModLe\n");
                out.push_str("            have hLt : k + 1 < W.W64.modulus := by rw [← hMod]; exact Nat.mod_lt n (by decide : 0 < W.W64.modulus)\n");
                out.push_str("            exact "); out.push_str(pfx); out.push_str("_no_trap_head vr tr tc m1 m1 (Nat.le_refl m1) k hk hLt\n\n");
            } else {
                out.push_str("            have hPos : 0 < n % W.W64.modulus := by rw [hMod]; exact Nat.zero_lt_succ k\n");
                out.push_str("            have hKMod : (k + 1) % W.W64.modulus = k + 1 := Nat.mod_eq_of_lt (by rw [← hMod]; exact Nat.mod_lt n (by decide : 0 < W.W64.modulus))\n");
                out.push_str("            exact "); out.push_str(pfx); out.push_str("_no_trap_head vr tr tc m1 m1 (Nat.le_refl m1) 0 _ ");
                out.push_str(init_s.as_str());
                out.push_str(" (by first | exact hPos | (rw [hKMod]; exact Nat.zero_lt_succ k)) (by first | exact hModLe | (rw [hKMod, ← hMod]; exact hModLe))\n\n");
            }
        }
        PccTerm::Branch { cond, t_edge, f_edge } => {
            let cv = resolve_slice_opnd(*cond, p0_nt.as_slice(), r0_nt.as_slice());
            let tvs = slice_val_list_str(t_edge.args.as_slice(), p0_nt.as_slice(), r0_nt.as_slice());
            let fvs = slice_val_list_str(f_edge.args.as_slice(), p0_nt.as_slice(), r0_nt.as_slice());
            let z_edge = if (t_edge.to as usize) == loop_head { f_edge } else { t_edge };
            out.push_str("          rw [cEval_term_branch "); out.push_str(cv.nat_lean.as_str());
            out.push_str(" "); out.push_str(tvs.as_str()); out.push_str(" "); out.push_str(fvs.as_str());
            out.push_str(" rfl rfl rfl rfl]\n");
            out.push_str("          cases hMod : n % W.W64.modulus with\n");
            out.push_str("          | zero =>\n            dsimp only [Pcb.natBlt, Nat.ble]\n");
            let mut zp: Vec<SliceSymVal> = Vec::with_capacity(z_edge.args.len());
            for ai in 0usize..z_edge.args.len() {
                zp.push(resolve_slice_opnd(z_edge.args[ai], p0_nt.as_slice(), r0_nt.as_slice()));
            }
            emit_slice_notrap_blk(out, &nt_exit_env, a.blocks.as_slice(), z_edge.to as usize, zp.as_slice(), "m1", "", 1usize, false, 6usize, 8usize);
            out.push_str("          | succ k =>\n            dsimp only [Pcb.natBlt, Nat.ble]\n");
            if !is_forward {
                out.push_str("            have hk : k < vr.size := by rw [hMod] at hModLe; exact hModLe\n");
                out.push_str("            have hLt : k + 1 < W.W64.modulus := by rw [← hMod]; exact Nat.mod_lt n (by decide : 0 < W.W64.modulus)\n");
                out.push_str("            exact "); out.push_str(pfx); out.push_str("_no_trap_head vr tr tc m1 m1 (Nat.le_refl m1) k hk hLt\n\n");
            } else {
                out.push_str("            have hPos : 0 < n % W.W64.modulus := by rw [hMod]; exact Nat.zero_lt_succ k\n");
                out.push_str("            have hKMod : (k + 1) % W.W64.modulus = k + 1 := Nat.mod_eq_of_lt (by rw [← hMod]; exact Nat.mod_lt n (by decide : 0 < W.W64.modulus))\n");
                out.push_str("            exact "); out.push_str(pfx); out.push_str("_no_trap_head vr tr tc m1 m1 (Nat.le_refl m1) 0 _ ");
                out.push_str(init_s.as_str());
                out.push_str(" (by first | exact hPos | (rw [hKMod]; exact Nat.zero_lt_succ k)) (by first | exact hModLe | (rw [hKMod, ← hMod]; exact hModLe))\n\n");
            }
        }
        PccTerm::Return(_) => {
            out.push_str("          rw [cEval_term_ret rfl rfl]; intro h; nomatch h\n\n");
        }
    }

    out.push_str("theorem "); out.push_str(pfx); out.push_str("_cites_hold :\n");
    out.push_str("    Pcb.cites_hold_prog (A := CCoreD) (Machine.corr_core_mir cOracle cExts).symEnv\n");
    out.push_str("      "); out.push_str(pfx); out.push_str("_progInst ⟨"); push_u64_dec(out, a.fid);
    out.push_str("⟩ (Pcb.simCites "); out.push_str(pfx); out.push_str("_simW_CM) :=\n");
    out.push_str("  ⟨fun _ _ a tr m _ hSafe => "); out.push_str(pfx); out.push_str("_inst_no_trap a tr m _ hSafe, fun _ h => nomatch h⟩\n\n");

    (entry_fuel_fn, is_forward)
}

/// Returns `true` iff `a` produces a genuine operand-exact `Machine.AsmFn` / `Machine.AsmFnSliceU32`
/// + `a64BridgeCheck` / `a64BridgeCheckSliceU32` theorem (zero opcode-mask-only inflation).
pub fn is_asmfn_certified_artifact(a: &PccFunArtifact) -> bool with Alloc {
    is_asmfn_eligible(a) || is_slice_u32_asmfn_eligible(a)
}

/// Emits a complete, self-contained Lean 4.35 4-stage Binary PCC certificate module for `arts`
/// and `#[kernel("...")]` bindings `kbinds`.
fn emit_pcc_cert_setup(out: &mut String, pfx: &str, fid: u64, code_bytes: u64) with Alloc {
    out.push_str("  let ifaces : Pcb.Tree Pcb.FunId Pcb.MachIface := Pcb.Tree.node .leaf ⟨");
    push_u64_dec(out, fid); out.push_str("⟩ "); out.push_str(pfx); out.push_str("_iface .leaf\n");
    out.push_str("  let witnesses : Pcb.Tree Pcb.FunId Pcb.LayoutWitness := Pcb.Tree.node .leaf ⟨");
    push_u64_dec(out, fid); out.push_str("⟩ "); out.push_str(pfx); out.push_str("_layW .leaf\n");
    out.push_str("  let pCoreW : ∀ w : Pcb.ExeWorld, Pcb.Prog (Pcb.CoreD w.toOracle cExts) :=\n");
    out.push_str("    fun w => Machine.castCoreProg cOracle w.toOracle "); out.push_str(pfx); out.push_str("_progSrc\n");
    out.push_str("  let pPhysW : Pcb.ExeWorld → Pcb.Prog CA64D := fun _ => "); out.push_str(pfx); out.push_str("_progPhys\n");
    out.push_str("  have hPlace : ∃ fp : Pcb.FunPlacement, fp ∈ "); out.push_str(pfx); out.push_str("_placements ∧ fp.fid = ");
    out.push_str(pfx); out.push_str("_exportSpec.fid ∧ fp.symId = ⟨1⟩ :=\n");
    out.push_str("    ⟨{ fid := ⟨"); push_u64_dec(out, fid); out.push_str("⟩, symId := ⟨1⟩, segIdx := 0, codeOff := 0, codeLen := ");
    push_u64_dec(out, code_bytes); out.push_str(" }, List.Mem.head _, rfl, rfl⟩\n");
}

fn emit_pcc_core_pre_and_chain(out: &mut String, pfx: &str, fid: u64, arity: u64) with Alloc {
    out.push_str("  have hCorePre : ∀ (w : Pcb.ExeWorld) (args : List Pcb.Val),\n");
    out.push_str("      w.keeps "); out.push_str(pfx); out.push_str("_ext → args.length = ");
    push_u64_dec(out, arity); out.push_str(" → ");
    out.push_str(pfx); out.push_str("_reqPred args [] → Pcb.progReq (pCoreW w) ⟨");
    push_u64_dec(out, fid); out.push_str("⟩ args [] := fun _ args _ _ hReq => hPreOfReq args hReq\n");
    out.push_str("  have hChain : ∀ w : Pcb.ExeWorld, w.keeps "); out.push_str(pfx); out.push_str("_ext →\n");
    out.push_str("      Pcb.PassChain ifaces (pCoreW w) (Pcb.bytes_prog (Machine.a64Isa cOracle cExts) (pPhysW w) ");
    out.push_str(pfx); out.push_str("_raw_img witnesses) := by\n");
    out.push_str("    intro w _\n");
    out.push_str("    have hStep1 : Pcb.refines_bwd (pCoreW w) "); out.push_str(pfx); out.push_str("_progSrc\n");
    out.push_str("        (Pcb.iface_rel_prog (A := Pcb.CoreD w.toOracle cExts) (B := CCoreD) ifaces) :=\n");
    out.push_str("      Machine.core_oracle_indep_refines "); out.push_str(pfx); out.push_str("_progSrc ifaces rfl rfl\n");
    out.push_str("    have hReqMid : (Pcb.iface_rel_prog (A := CCoreD) (B := CBytesD) ifaces).init_req ");
    out.push_str(pfx); out.push_str("_progSrc :=\n      core_prog_init_req_single (p := ");
    out.push_str(pfx); out.push_str("_progSrc) rfl ⟨rfl, rfl⟩\n");
    out.push_str("    have hStep2 : Pcb.refines_bwd "); out.push_str(pfx); out.push_str("_progSrc\n");
    out.push_str("        (Pcb.bytes_prog (Machine.a64Isa cOracle cExts) "); out.push_str(pfx); out.push_str("_progPhys ");
    out.push_str(pfx); out.push_str("_raw_img witnesses)\n");
    out.push_str("        (Pcb.iface_rel_prog (A := CCoreD) (B := CBytesD) ifaces) :=\n");
    out.push_str("      refines_bwd_of_single_fun cert_"); out.push_str(pfx); out.push_str("_end_to_end\n");
    out.push_str("    exact .step hStep1 hReqMid (.single hStep2)\n");
}

fn emit_single_prog_def(out: &mut String, pfx: &str, prog_sfx: &str, ty_s: &str, fid: u64, fun_sfx: &str) with Alloc {
    out.push_str("def "); out.push_str(pfx); out.push_str(prog_sfx); out.push_str(" : Pcb.Prog ");
    out.push_str(ty_s); out.push_str(" := { funs := Pcb.Tree.node .leaf ⟨"); push_u64_dec(out, fid);
    out.push_str("⟩ "); out.push_str(pfx); out.push_str(fun_sfx); out.push_str(" .leaf, externs := ");
    out.push_str(pfx); out.push_str("_externs }\n");
}

fn emit_trans_canonical_step(out: &mut String, pfx: &str, fid: u64, fun_sfx: &str, prog_sfx: &str, match_pf: &str, lhs_h: &str, rhs_h: &str) with Alloc {
    out.push_str("refines_at_trans_canonical\n    (fun fb hGet => by\n      have hEq : fb = ");
    out.push_str(pfx); out.push_str(fun_sfx); out.push_str(" := Option.some.inj (Eq.trans hGet.symm (show ");
    out.push_str(pfx); out.push_str(prog_sfx); out.push_str(".funs.get ⟨"); push_u64_dec(out, fid);
    out.push_str("⟩ = some "); out.push_str(pfx); out.push_str(fun_sfx); out.push_str(" from rfl))\n      subst hEq; exact ");
    out.push_str(match_pf); out.push_str(") "); out.push_str(lhs_h); out.push_str(" "); out.push_str(rhs_h); out.push_str("\n");
}

fn find_contract(contracts: &[CertContract], fid: u64) -> Option<usize> {
    for i in 0usize..contracts.len() {
        if contracts[i].fid == fid {
            return Option::Some(i);
        }
    }
    Option::None
}

/// `meta` with the spec constants and precondition of the translated contract.
fn meta_with_contract(meta: &TactileLoopProofMeta, cc: &CertContract) -> TactileLoopProofMeta with Alloc {
    let mut pnames: Vec<String> = Vec::with_capacity(meta.param_names.len());
    for i in 0usize..meta.param_names.len() { pnames.push(meta.param_names[i].clone()); }
    let mut branches: Vec<TactileBranchGuard> = Vec::with_capacity(meta.branches.len());
    for i in 0usize..meta.branches.len() {
        let g = &meta.branches[i];
        branches.push(TactileBranchGuard {
            lhs_param: g.lhs_param.clone(),
            op_str: g.op_str.clone(),
            rhs_param: g.rhs_param.clone(),
            ret_param: g.ret_param.clone(),
        });
    }
    TactileLoopProofMeta {
        kind: meta.kind,
        fn_name: meta.fn_name.clone(),
        param_names: pnames,
        ret_name: meta.ret_name.clone(),
        req_expr_lean: cc.req.clone(),
        ens_expr_lean: cc.ens.clone(),
        kernel_top_const: cc.top.clone(),
        kernel_prefix_const: cc.prefix.clone(),
        elem_lookup_const: meta.elem_lookup_const.clone(),
        loop_var: meta.loop_var.clone(),
        slice_param: meta.slice_param.clone(),
        elem_zero_lit: meta.elem_zero_lit.clone(),
        branches,
        default_ret_param: meta.default_ret_param.clone(),
        loop_dir: meta.loop_dir,
        accum_op: meta.accum_op,
        accum_init: meta.accum_init,
        early_exit_eq_val: meta.early_exit_eq_val,
    }
}

/// Emits the certificate for the artifacts that have a translated contract; every theorem states
/// that contract (`contracts`, built by `kernel_cert`), never names taken from the compiled code.
pub fn emit_pcc_lean_module(
    arts: &[PccFunArtifact],
    kbinds: &[KernelFnBinding],
    contracts: &[CertContract],
) -> String with Alloc {
    let mut out = String::new();
    push_pcc_preamble(&mut out, kbinds);

    for ai in 0usize..arts.len() {
        let a = &arts[ai];
        let pfx = a.fn_name.as_str();
        let asmfn_ok = is_asmfn_eligible(a);
        let slice_u32_ok = !asmfn_ok && is_slice_u32_asmfn_eligible(a);
        if !asmfn_ok && !slice_u32_ok {
            continue;
        }
        let Option::Some(ci) = find_contract(contracts, a.fid) else {
            continue;
        };
        let cc = &contracts[ci];
        if cc.is_slice != slice_u32_ok {
            continue;
        }
        let has_facts = !a.facts.is_empty();
        let wf_ok = can_prove_wf_rfl(a);

        // 1. Preconditions, MachIface, Callees, Externs, FunSpec (Src/Inst/Mir/Phys)
        if asmfn_ok {
            out.push_str("def "); out.push_str(pfx); out.push_str("_preClauses : List Pcb.Clause :=\n  [");
            for pi in 0u32..a.arity {
                if pi > 0u32 { out.push_str(", "); }
                out.push_str("cMkW64ParamClause ");
                push_u64_dec(&mut out, pi as u64);
            }
            for pi in 0usize..a.pre_u64_le_pairs.len() {
                out.push_str(", cMkU64LeClause ");
                push_u64_dec(&mut out, a.pre_u64_le_pairs[pi].0 as u64);
                out.push_str(" ");
                push_u64_dec(&mut out, a.pre_u64_le_pairs[pi].1 as u64);
            }
            out.push_str("]\n");
        } else {
            out.push_str("def "); out.push_str(pfx); out.push_str("_preClauses : List Pcb.Clause :=\n  [cMkSliceLenClause 0 1]\n");
        }
        out.push_str("def "); out.push_str(pfx); out.push_str("_contract : Pcb.Contract :=\n  { pre := ");
        out.push_str(pfx); out.push_str("_preClauses, post := [], rows := { hasDiv := false, hasTrap := false, caps := [] } }\n");
        out.push_str("def "); out.push_str(pfx); out.push_str("_iface : Pcb.MachIface := { arity := ");
        push_u64_dec(&mut out, a.arity as u64);
        out.push_str(", retArity := ");
        push_u64_dec(&mut out, a.ret_arity as u64);
        out.push_str(", preClauses := "); out.push_str(pfx); out.push_str("_preClauses, exported := true }\n");
        out.push_str("def "); out.push_str(pfx); out.push_str("_callees : Pcb.Tree Pcb.FunId Pcb.MachIface := .leaf\n");
        out.push_str("def "); out.push_str(pfx); out.push_str("_externs : Pcb.Tree Pcb.ExternId Pcb.ExternSig := .leaf\n");

        // heads tree
        let mut head_entries: Vec<(String, String)> = Vec::with_capacity(a.head_blks.len());
        for i in 0usize..a.head_blks.len() {
            let mut ks = String::new();
            push_u64_dec(&mut ks, a.head_blks[i] as u64);
            head_entries.push((ks, String::from_str("cEmptyHead")));
        }
        // topoRank tree
        let mut topo_entries: Vec<(String, String)> = Vec::with_capacity(a.topo_ranks.len());
        for i in 0usize..a.topo_ranks.len() {
            let mut ks = String::new();
            push_u64_dec(&mut ks, a.topo_ranks[i].0 as u64);
            let mut vs = String::new();
            push_u64_dec(&mut vs, a.topo_ranks[i].1 as u64);
            topo_entries.push((ks, vs));
        }
        // sitesMap radix
        let mut max_blk: usize = 0usize;
        for i in 0usize..a.site_masks.len() {
            let b = a.site_masks[i].0 as usize;
            if b + 1usize > max_blk { max_blk = b + 1usize; }
        }
        let mut sm_items: Vec<Option<String>> = Vec::with_capacity(max_blk);
        for _ in 0usize..max_blk { sm_items.push(Option::None); }
        for i in 0usize..a.site_masks.len() {
            let b = a.site_masks[i].0 as usize;
            let mut ms = String::new();
            push_u64_dec(&mut ms, a.site_masks[i].1 as u64);
            sm_items.update(b, |slot| *slot = Option::Some(ms));
        }

        for si in 0usize..2usize {
            let (sfx, tys) = if si == 0usize { ("_specSrc", "srcTypes16") } else { ("_specInst", "dstTypes16") };
            out.push_str("def "); out.push_str(pfx); out.push_str(sfx); out.push_str(" : Pcb.FunSpec := {\n  contract := ");
            out.push_str(pfx); out.push_str("_contract, heads := ");
            emit_balanced_tree(&mut out, head_entries.as_slice(), 0usize, head_entries.len());
            out.push_str(",\n  types := "); out.push_str(tys); out.push_str(", linear := 0, exts := cSpecExts,\n  topoRank := ");
            emit_balanced_tree(&mut out, topo_entries.as_slice(), 0usize, topo_entries.len());
            out.push_str(", sitesMap := ");
            emit_radix_16(&mut out, sm_items.as_slice());
            out.push_str("\n}\n");
        }

        out.push_str("def "); out.push_str(pfx); out.push_str("_specMir : Machine.MirFunSpec := { arity := ");
        push_u64_dec(&mut out, a.arity as u64);
        out.push_str(", retArity := ");
        push_u64_dec(&mut out, a.ret_arity as u64);
        out.push_str(", preClauses := "); out.push_str(pfx); out.push_str("_preClauses, regTys := .empty }\n");

        out.push_str("def "); out.push_str(pfx); out.push_str("_specPhys : Machine.A64FunSpec := { arity := ");
        push_u64_dec(&mut out, a.arity as u64);
        out.push_str(", retArity := ");
        push_u64_dec(&mut out, a.ret_arity as u64);
        out.push_str(", preClauses := "); out.push_str(pfx); out.push_str("_preClauses, frameBytes := ");
        push_u64_dec(&mut out, a.frame_bytes as u64);
        out.push_str(", hasProbe := false }\n");

        // sites & ptSite trees (always emitted for honest 4-stage PCC!)
        let mut origin_entries: Vec<(String, String)> = Vec::new();
        let mut site_entries: Vec<(String, String)> = Vec::with_capacity(a.sites.len());
        let mut ptsite_entries: Vec<(String, String)> = Vec::with_capacity(a.sites.len());
        for i in 0usize..a.sites.len() {
            let (sid, bid, at_i) = a.sites[i];
            let mut ks = String::new();
            push_u64_dec(&mut ks, sid as u64);
            let mut pts = String::from_str("{ blk := ");
            push_u64_dec(&mut pts, bid as u64);
            pts.push_str(", «at» := ");
            push_u64_dec(&mut pts, at_i as u64);
            pts.push_str(" }");
            site_entries.push((ks.clone(), pts));

            let packed: u64 = ((bid as u64) << 32u32) | (at_i as u64);
            let mut pks = String::new();
            push_u64_dec(&mut pks, packed);
            ptsite_entries.push((pks, ks.clone()));

            let mut os = String::from_str("{ «fun» := ⟨");
            push_u64_dec(&mut os, a.fid);
            os.push_str("⟩, site := ");
            push_u64_dec(&mut os, sid as u64);
            os.push_str(" }");
            origin_entries.push((ks, os));
        }
        out.push_str("def "); out.push_str(pfx); out.push_str("_sites : Pcb.Tree Nat Pcb.Pt := ");
        emit_balanced_tree(&mut out, site_entries.as_slice(), 0usize, site_entries.len());
        out.push_str("\n");
        out.push_str("def "); out.push_str(pfx); out.push_str("_ptSite : Pcb.Tree Nat Nat := ");
        emit_balanced_tree(&mut out, ptsite_entries.as_slice(), 0usize, ptsite_entries.len());
        out.push_str("\n\n");

        // 2. All 4 Dialect functions: FunSrc, FunInst, FunMir (frame-free), FunPhys (with exact frame ops!)
        let stage_names: [&str; 4usize] = ["_funSrc", "_funInst", "_funMir", "_funPhys"];
        let stage_tys: [&str; 4usize] = ["CCoreD", "CCoreD", "CMirD", "CA64D"];
        let stage_specs: [&str; 4usize] = ["_specSrc", "_specInst", "_specMir", "_specPhys"];
        for st in 0usize..4usize {
            if st == 1usize {
                out.push_str("noncomputable def "); out.push_str(pfx); out.push_str("_funInst : Pcb.Fun CCoreD := { ");
                out.push_str(pfx); out.push_str("_funSrc with spec := "); out.push_str(pfx); out.push_str("_specInst }\n");
                continue;
            }
            let mut blk_entries: Vec<(String, String)> = Vec::with_capacity(a.blocks.len());
            for bi in 0usize..a.blocks.len() {
                let mut ks = String::new();
                push_u64_dec(&mut ks, a.blocks[bi].blk_id as u64);
                let empty_sl: [bool; 0usize] = [];
                let p_sl: &[bool] = if bi < a.blk_param_is_slice.len() {
                    a.blk_param_is_slice[bi].as_slice()
                } else {
                    empty_sl.as_slice()
                };
                blk_entries.push((
                    ks,
                    format_block_stage(&a.blocks[bi], u8::truncate(st), p_sl),
                ));
            }
            out.push_str("noncomputable def "); out.push_str(pfx); out.push_str(stage_names[st]);
            out.push_str(" : Pcb.Fun "); out.push_str(stage_tys[st]); out.push_str(" := {\n");
            out.push_str("  arity := "); push_u64_dec(&mut out, a.arity as u64);
            out.push_str(", entry := 0, blocks := ");
            emit_balanced_tree(&mut out, blk_entries.as_slice(), 0usize, blk_entries.len());
            out.push_str(",\n  sites := ");
            if st <= 1usize {
                out.push_str(pfx); out.push_str("_sites");
            } else {
                out.push_str(".leaf");
            }
            out.push_str(", spec := "); out.push_str(pfx); out.push_str(stage_specs[st]);
            out.push_str("\n}\n");
        }
        out.push_str("\n");

        // 3. InstWitness, RegionFacts (when StoreMem present), SimWitness_CM, SimWitness_MA
        out.push_str("def "); out.push_str(pfx); out.push_str("_instW : Pcb.InstWitness := {\n");
        out.push_str("  tyMap := tyMap16, paramMap := paramMap1, dictSpecs := .leaf, inlines := [],\n");
        out.push_str("  calleeFacts := .leaf, siteOrigins := ");
        emit_balanced_tree(&mut out, origin_entries.as_slice(), 0usize, origin_entries.len());
        out.push_str(",\n  srcPtSite := "); out.push_str(pfx); out.push_str("_ptSite, tgtPtSite := ");
        out.push_str(pfx); out.push_str("_ptSite, calleePtSites := .leaf\n}\n");

        let mut hm_entries: Vec<(String, String)> = Vec::with_capacity(a.blocks.len());
        for bi in 0usize..a.blocks.len() {
            let b = &a.blocks[bi];
            let mut ks = String::new();
            push_u64_dec(&mut ks, b.blk_id as u64);
            let mut vs = String::from_str("{ srcBlk := ");
            push_u64_dec(&mut vs, b.blk_id as u64);
            vs.push_str(", paramNodes := [");
            for p in 0u32..b.num_params {
                if p > 0u32 { vs.push_str(", "); }
                push_u64_dec(&mut vs, p as u64);
            }
            vs.push_str("], lockstep := true }");
            hm_entries.push((ks, vs));
        }
        let mut walk_str = String::from_str("[");
        let mut emitted_walk: usize = 0usize;
        for wi in 0usize..a.walk.len() {
            let we = &a.walk[wi];
            if pcc_op_is_frame(we.sym_op) {
                continue;
            }
            if emitted_walk > 0usize {
                if (emitted_walk & 63usize) == 0usize {
                    walk_str.push_str("] ++\n  [");
                } else {
                    walk_str.push_str(", ");
                }
            }
            walk_str.push_str("cw ");
            push_pcc_op_sym(&mut walk_str, we.sym_op);
            walk_str.push_str(" [");
            for ai2 in 0usize..we.args.len() {
                if ai2 > 0usize { walk_str.push_str(", "); }
                push_u64_dec(&mut walk_str, we.args[ai2] as u64);
            }
            walk_str.push_str("] ");
            push_u64_dec(&mut walk_str, we.src_node as u64);
            walk_str.push_str(" ");
            push_u64_dec(&mut walk_str, we.dst_reg as u64);
            emitted_walk = emitted_walk + 1usize;
        }
        walk_str.push_str("]");

        out.push_str("noncomputable def "); out.push_str(pfx); out.push_str("_heads : Pcb.Tree Nat Pcb.HeadMap := ");
        emit_balanced_tree(&mut out, hm_entries.as_slice(), 0usize, hm_entries.len());
        out.push_str("\n");
        out.push_str("noncomputable def "); out.push_str(pfx); out.push_str("_walk : List Pcb.WalkEntry := ");
        out.push_str(walk_str.as_str());
        out.push_str("\n");

        out.push_str("noncomputable def "); out.push_str(pfx); out.push_str("_simW_CM : Pcb.SimWitness := {\n");
        out.push_str("  heads := "); out.push_str(pfx); out.push_str("_heads,\n  calls := .leaf,\n  walk := ");
        out.push_str(pfx); out.push_str("_walk,\n  facts := [");
        for fi in 0usize..a.facts.len() {
            if fi > 0usize { out.push_str(", "); }
            let (fb, fa, fs) = a.facts[fi];
            out.push_str("{ tgtPt := { blk := "); push_u64_dec(&mut out, fb as u64);
            out.push_str(", «at» := "); push_u64_dec(&mut out, fa as u64);
            out.push_str(" }, srcPt := { blk := "); push_u64_dec(&mut out, fb as u64);
            out.push_str(", «at» := "); push_u64_dec(&mut out, fa as u64);
            out.push_str(" }, site := "); push_u64_dec(&mut out, fs as u64);
            out.push_str(" }");
        }
        out.push_str("],\n  regions := .empty, live := .empty,\n  srcPtSite := ");
        out.push_str(pfx); out.push_str("_ptSite, tgtPtSite := .leaf,\n");
        out.push_str("  srcTopoRank := .leaf, tgtTopoRank := .leaf, srcCutSet := .leaf\n}\n");

        out.push_str("noncomputable def "); out.push_str(pfx); out.push_str("_simW_MA : Pcb.SimWitness := {\n");
        out.push_str("  heads := "); out.push_str(pfx); out.push_str("_heads,\n  calls := .leaf,\n  walk := ");
        out.push_str(pfx); out.push_str("_walk,\n  facts := [], regions := .empty, live := .empty,\n");
        out.push_str("  srcPtSite := .leaf, tgtPtSite := .leaf,\n");
        out.push_str("  srcTopoRank := .leaf, tgtTopoRank := .leaf, srcCutSet := .leaf\n}\n\n");

        // 4. Exact emitted 32-bit A64 words packed into `Pcb.ByteMap.chunks16`!
        let code_bytes: u64 = (a.raw_words.len() as u64) * 4u64;
        out.push_str("-- Exact .tl-emitted Mach-O __TEXT,__text 32-bit words (");
        push_u64_dec(&mut out, a.raw_words.len() as u64);
        out.push_str(" words, ");
        push_u64_dec(&mut out, code_bytes);
        if a.raw_words.len() <= 32usize {
            out.push_str(" bytes): [");
            for wi in 0usize..a.raw_words.len() {
                if wi > 0usize { out.push_str(", "); }
                push_hex32(&mut out, a.raw_words[wi]);
            }
            out.push_str("]\n");
        } else {
            out.push_str(" bytes)\n");
        }

        let num_chunks: usize = (a.raw_words.len() + 15usize) / 16usize;
        let mut chunk_items: Vec<Option<String>> = Vec::with_capacity(num_chunks);
        for ci in 0usize..num_chunks {
            let lo = ci * 16usize;
            let hi = if lo + 16usize < a.raw_words.len() { lo + 16usize } else { a.raw_words.len() };
            let mut cw: Vec<u32> = Vec::with_capacity(hi - lo);
            for k in lo..hi { cw.push(a.raw_words[k]); }
            let mut cs = String::new();
            push_words_chunk16_dec(&mut cs, cw.as_slice());
            chunk_items.push(Option::Some(cs));
        }

        out.push_str("def "); out.push_str(pfx); out.push_str("_bytes : Pcb.ByteMap := .chunks16 ");
        emit_radix_16(&mut out, chunk_items.as_slice());
        out.push_str("\n");

        out.push_str("def "); out.push_str(pfx); out.push_str("_seg : Pcb.Segment := {\n");
        out.push_str("  name := ⟨1⟩, vaddr := 16384, filesz := "); push_u64_dec(&mut out, code_bytes);
        out.push_str(", memsz := "); push_u64_dec(&mut out, code_bytes);
        out.push_str(",\n  align := 16384, perm := .RX, bytes := "); out.push_str(pfx); out.push_str("_bytes\n}\n");

        out.push_str("def "); out.push_str(pfx); out.push_str("_sym : Pcb.Symbol := {\n");
        out.push_str("  id := ⟨1⟩, name := ⟨1⟩, segIdx := 0, off := 0, size := ");
        push_u64_dec(&mut out, code_bytes);
        out.push_str(",\n  defined := true, isCode := true, funId := some ⟨");
        push_u64_dec(&mut out, a.fid);
        out.push_str("⟩, extId := none\n}\n");

        out.push_str("def "); out.push_str(pfx); out.push_str("_raw_img : Pcb.Image := {\n");
        out.push_str("  arch := .Aarch64, os := .Macos, segments := Pcb.Radix.leaf ");
        out.push_str(pfx); out.push_str("_seg,\n");
        out.push_str("  numSegments := 1, syms := Pcb.Tree.node .leaf ⟨1⟩ ");
        out.push_str(pfx); out.push_str("_sym .leaf,\n");
        out.push_str("  fixups := [], entrySeg := 0, entryOff := 0, requestedStack := 65536\n}\n");

        out.push_str("def "); out.push_str(pfx); out.push_str("_img : Machine.NamedImage := {\n");
        out.push_str("  image := "); out.push_str(pfx); out.push_str("_raw_img,\n");
        out.push_str("  symNames := fun s => if s == \""); out.push_str(pfx); out.push_str("\" then some ⟨1⟩ else none\n}\n");

        let mut bo_items: Vec<Option<String>> = Vec::with_capacity(a.blk_offsets.len());
        for bi in 0usize..a.blk_offsets.len() {
            let mut bs = String::new();
            push_u64_dec(&mut bs, a.blk_offsets[bi] as u64);
            bo_items.push(Option::Some(bs));
        }
        out.push_str("def "); out.push_str(pfx); out.push_str("_layW : Pcb.LayoutWitness := {\n");
        out.push_str("  fid := ⟨"); push_u64_dec(&mut out, a.fid);
        out.push_str("⟩, segIdx := 0, codeOff := 0, codeLen := "); push_u64_dec(&mut out, code_bytes);
        out.push_str(",\n  blkOffsets := ");
        emit_radix_16(&mut out, bo_items.as_slice());
        out.push_str(",\n  trapSites := .leaf\n}\n\n");

        // 5. All 4 stage theorems + `link_check` + `data_check` + `wf` + Honest 4-Stage End-to-End Proofs!
        out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_inst :\n");
        out.push_str("    Pcb.inst_check (Wo := cOracle) (X := cExts) .leaf ");
        out.push_str(pfx); out.push_str("_funSrc "); out.push_str(pfx); out.push_str("_funInst ");
        out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_instW ");
        out.push_str(pfx); out.push_str("_callees = true :=\n  Eq.refl true\n\n");

        out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_sim_cm :\n");
        out.push_str("    Machine.sim_check_core_mir_fast cOracle cExts ");
        out.push_str(pfx); out.push_str("_funInst "); out.push_str(pfx); out.push_str("_funMir ");
        out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_simW_CM ");
        out.push_str(pfx); out.push_str("_callees = true :=\n  Eq.refl true\n\n");

        out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_sim_ma :\n");
        out.push_str("    Machine.sim_check_mir_a64_fast cOracle cExts ");
        out.push_str(pfx); out.push_str("_funMir "); out.push_str(pfx); out.push_str("_funPhys ");
        out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_simW_MA ");
        out.push_str(pfx); out.push_str("_callees = true :=\n  Eq.refl true\n\n");

        out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_layout :\n");
        out.push_str("    Machine.a64LayoutCheckChunksFast cOracle cExts ");
        out.push_str(pfx); out.push_str("_funPhys "); out.push_str(pfx); out.push_str("_raw_img ");
        out.push_str(pfx); out.push_str("_layW "); out.push_str(pfx); out.push_str("_callees = true :=\n  Eq.refl true\n\n");

        emit_single_prog_def(&mut out, pfx, "_progSrc", "CCoreD", a.fid, "_funSrc");
        emit_single_prog_def(&mut out, pfx, "_progInst", "CCoreD", a.fid, "_funInst");
        emit_single_prog_def(&mut out, pfx, "_progMir", "CMirD", a.fid, "_funMir");
        emit_single_prog_def(&mut out, pfx, "_progPhys", "CA64D", a.fid, "_funPhys");
        out.push_str("def "); out.push_str(pfx); out.push_str("_progBytes : Pcb.Prog CBytesD := { funs := Pcb.Tree.node .leaf ⟨");
        push_u64_dec(&mut out, a.fid); out.push_str("⟩ (Pcb.bytes_fun (Machine.a64Isa cOracle cExts) ");
        out.push_str(pfx); out.push_str("_funPhys "); out.push_str(pfx); out.push_str("_raw_img "); out.push_str(pfx); out.push_str("_layW) .leaf, externs := ");
        out.push_str(pfx); out.push_str("_externs }\n\n");

        if wf_ok {
            out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_wf : Pcb.wf ");
            out.push_str(pfx); out.push_str("_progInst ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ = true := rfl\n");
        }
        out.push_str("def "); out.push_str(pfx); out.push_str("_objSlices : Pcb.Tree Pcb.FunId Pcb.ByteMap := Pcb.Tree.node .leaf ⟨");
        push_u64_dec(&mut out, a.fid); out.push_str("⟩ "); out.push_str(pfx); out.push_str("_bytes .leaf\n");
        out.push_str("def "); out.push_str(pfx); out.push_str("_placements : List Pcb.FunPlacement := [{ fid := ⟨");
        push_u64_dec(&mut out, a.fid); out.push_str("⟩, symId := ⟨1⟩, segIdx := 0, codeOff := 0, codeLen := ");
        push_u64_dec(&mut out, code_bytes); out.push_str(" }]\n");
        out.push_str("def "); out.push_str(pfx); out.push_str("_ext : Pcb.Contracts := { imports := .leaf, layouts := .leaf, numTys := 0, allowsThreads := false }\n");
        out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_link : Pcb.link_check ");
        out.push_str(pfx); out.push_str("_raw_img .empty [] "); out.push_str(pfx); out.push_str("_objSlices ");
        out.push_str(pfx); out.push_str("_placements = true := rfl\n");
        out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_data : Pcb.data_check ");
        out.push_str(pfx); out.push_str("_raw_img .empty "); out.push_str(pfx); out.push_str("_ext.layouts ");
        out.push_str(pfx); out.push_str("_ext.numTys .leaf .leaf [] = true := rfl\n\n");

        let mut slice_entry_fuel = String::new();
        let mut slice_is_forward = false;
        let k_arity = a.arity as usize;

        if asmfn_ok {
            emit_a64_bridge_witness(&mut out, pfx, a.blk_param_regs.as_slice(), "a64BridgeCheck");

            // General N-ary acyclic Core0 symbolic evaluator + proof (`run_eq_sym`, `run_inst_eq_sym`, `inst_safe`)
            let fuel_n: usize = a.blocks.len() + 2usize;
            let mut init_p: Vec<String> = Vec::with_capacity(k_arity);
            let mut p_sp = String::new();
            let mut a_sp = String::new();
            let mut h_sp = String::new();
            let mut p_words = String::from_str("[");
            for pi in 0usize..k_arity {
                let mut pn = String::from_str("p");
                push_u64_dec(&mut pn, pi as u64);
                if pi > 0usize {
                    p_sp.push_str(" ");
                    a_sp.push_str(", ");
                    h_sp.push_str(", ");
                    p_words.push_str(", ");
                }
                p_sp.push_str(pn.as_str());
                a_sp.push_str("a"); push_u64_dec(&mut a_sp, pi as u64);
                h_sp.push_str("h"); push_u64_dec(&mut h_sp, pi as u64);
                p_words.push_str(".Word .W64 "); p_words.push_str(pn.as_str());
                init_p.push(pn);
            }
            p_words.push_str("]");

            out.push_str("def "); out.push_str(pfx); out.push_str("_symRet ("); out.push_str(p_sp.as_str()); out.push_str(" : Nat) : Nat :=\n  ");
            emit_sym_eval_expr(&mut out, a.blocks.as_slice(), 0usize, init_p.as_slice(), false, fuel_n);
            out.push_str("\n\n");

            out.push_str("def "); out.push_str(pfx); out.push_str("_symOut ("); out.push_str(p_sp.as_str()); out.push_str(" : Nat) (tr : Pcb.CoreTrace) : Option (Pcb.Out CCoreD) :=\n  ");
            emit_sym_eval_expr(&mut out, a.blocks.as_slice(), 0usize, init_p.as_slice(), true, fuel_n);
            out.push_str("\n\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_run_eq_sym ("); out.push_str(p_sp.as_str()); out.push_str(" : Nat) (tr : Pcb.CoreTrace) :\n");
            out.push_str("    Pcb.run_fun "); out.push_str(pfx); out.push_str("_progSrc "); push_u64_dec(&mut out, fuel_n as u64);
            out.push_str(" ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ "); out.push_str(p_words.as_str()); out.push_str(" tr = ");
            out.push_str(pfx); out.push_str("_symOut "); out.push_str(p_sp.as_str()); out.push_str(" tr := by\n");
            emit_run_eq_sym_proof(&mut out, pfx, "_progSrc", "_funSrc", a.fid, a.blocks.as_slice(), 0usize, init_p.as_slice(), fuel_n, true, 1usize);
            out.push_str("\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_run_inst_eq_sym ("); out.push_str(p_sp.as_str()); out.push_str(" : Nat) (tr : Pcb.CoreTrace) :\n");
            out.push_str("    Pcb.run_fun "); out.push_str(pfx); out.push_str("_progInst "); push_u64_dec(&mut out, fuel_n as u64);
            out.push_str(" ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ "); out.push_str(p_words.as_str()); out.push_str(" tr = ");
            out.push_str(pfx); out.push_str("_symOut "); out.push_str(p_sp.as_str()); out.push_str(" tr := by\n");
            emit_run_eq_sym_proof(&mut out, pfx, "_progInst", "_funInst", a.fid, a.blocks.as_slice(), 0usize, init_p.as_slice(), fuel_n, true, 1usize);
            out.push_str("\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_symOut_eq_ret ("); out.push_str(p_sp.as_str()); out.push_str(" : Nat) (tr : Pcb.CoreTrace) :\n");
            out.push_str("    "); out.push_str(pfx); out.push_str("_symOut "); out.push_str(p_sp.as_str());
            out.push_str(" tr = some (.Ret [.Word .W64 ("); out.push_str(pfx); out.push_str("_symRet ");
            out.push_str(p_sp.as_str()); out.push_str(")] tr) := by\n");
            out.push_str("  unfold "); out.push_str(pfx); out.push_str("_symOut "); out.push_str(pfx); out.push_str("_symRet\n");
            out.push_str("  repeat (any_goals split)\n  all_goals rfl\n\n");

            out.push_str("def "); out.push_str(pfx); out.push_str("_mFn (args : List Pcb.Val) (tr : Pcb.CoreTrace) : List Pcb.Val × Pcb.CoreTrace :=\n");
            out.push_str("  match args with\n  | "); out.push_str(p_words.as_str()); out.push_str(" => ([.Word .W64 (");
            out.push_str(pfx); out.push_str("_symRet "); out.push_str(p_sp.as_str()); out.push_str(")], tr)\n  | _ => ([], tr)\n\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_pre_elim (args : List Pcb.Val) (tr : Pcb.CoreTrace)\n");
            out.push_str("    (hLen : args.length = "); push_u64_dec(&mut out, a.arity as u64);
            out.push_str(") (hPre : Pcb.progReq "); out.push_str(pfx); out.push_str("_progSrc ⟨");
            push_u64_dec(&mut out, a.fid); out.push_str("⟩ args tr) :\n");
            out.push_str("    ∃ "); out.push_str(p_sp.as_str()); out.push_str(" : Nat, args = "); out.push_str(p_words.as_str()); out.push_str(" := by\n");
            out.push_str("  match args, hLen with\n  | ["); out.push_str(a_sp.as_str()); out.push_str("], _ =>\n");
            out.push_str("    change Pcb.evalPreClauses "); out.push_str(pfx); out.push_str("_preClauses [");
            out.push_str(a_sp.as_str()); out.push_str("] tr at hPre\n");
            out.push_str("    unfold "); out.push_str(pfx); out.push_str("_preClauses Pcb.evalPreClauses Pcb.evalPreClausesAux at hPre\n");
            out.push_str("    rcases hPre with ⟨"); out.push_str(h_sp.as_str()); out.push_str(", _⟩\n");
            for pi in 0usize..k_arity {
                out.push_str("    have ⟨p"); push_u64_dec(&mut out, pi as u64);
                out.push_str(", hp"); push_u64_dec(&mut out, pi as u64);
                out.push_str("⟩ := cMkW64ParamClause_elim (by decide : "); push_u64_dec(&mut out, pi as u64);
                out.push_str(" < "); push_u64_dec(&mut out, a.arity as u64);
                out.push_str(") h"); push_u64_dec(&mut out, pi as u64); out.push_str("\n");
            }
            for pi in 0usize..k_arity {
                out.push_str("    have ha"); push_u64_dec(&mut out, pi as u64);
                out.push_str(" : a"); push_u64_dec(&mut out, pi as u64);
                out.push_str(" = .Word .W64 p"); push_u64_dec(&mut out, pi as u64);
                out.push_str(" := Option.some.inj hp"); push_u64_dec(&mut out, pi as u64); out.push_str("\n");
            }
            out.push_str("    exact ⟨");
            for pi in 0usize..k_arity {
                out.push_str("p"); push_u64_dec(&mut out, pi as u64); out.push_str(", ");
            }
            out.push_str("by rw [");
            for pi in 0usize..k_arity {
                if pi > 0usize { out.push_str(", "); }
                out.push_str("ha"); push_u64_dec(&mut out, pi as u64);
            }
            out.push_str("]⟩\n\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_inst_safe : Pcb.core_eq_safe ");
            out.push_str(pfx); out.push_str("_progInst ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ := by\n");
            out.push_str("  apply Machine.core_eq_safe_of_det "); out.push_str(pfx); out.push_str("_progInst ⟨");
            push_u64_dec(&mut out, a.fid); out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funInst ");
            out.push_str(pfx); out.push_str("_mFn "); push_u64_dec(&mut out, fuel_n as u64); out.push_str(" rfl rfl\n");
            out.push_str("  intro args tr hLen hPre\n");
            out.push_str("  rcases "); out.push_str(pfx); out.push_str("_pre_elim args tr hLen hPre with ⟨");
            for pi in 0usize..k_arity {
                out.push_str("p"); push_u64_dec(&mut out, pi as u64); out.push_str(", ");
            }
            out.push_str("hEq⟩\n");
            out.push_str("  subst hEq; rw ["); out.push_str(pfx); out.push_str("_run_inst_eq_sym, ");
            out.push_str(pfx); out.push_str("_symOut_eq_ret]; rfl\n\n");
        } else if slice_u32_ok {
            emit_a64_bridge_witness(&mut out, pfx, a.blk_param_regs.as_slice(), "a64BridgeCheckSliceU32");

            // Tactile-synthesized Nat.rec loop-invariant CIC proof + general syntax-directed Core0 proof (ZERO omega/simp!)
            let Option::Some(meta) = &a.tactile_proof_meta else {
                continue;
            };
            let Option::Some(plan) = analyze_slice_loop_cfg(a, meta) else {
                continue;
            };
            let resolved_ee = if meta.loop_dir == TactileLoopDir::BackwardDec {
                infer_early_exit_val(a, meta)
            } else {
                meta.early_exit_eq_val
            };
            let mut pnames_m: Vec<String> = Vec::with_capacity(meta.param_names.len());
            for pi in 0usize..meta.param_names.len() { pnames_m.push(meta.param_names[pi].clone()); }
            let eff_meta = TactileLoopProofMeta {
                kind: meta.kind,
                fn_name: meta.fn_name.clone(),
                param_names: pnames_m,
                ret_name: meta.ret_name.clone(),
                req_expr_lean: cc.req.clone(),
                ens_expr_lean: cc.ens.clone(),
                kernel_top_const: cc.top.clone(),
                kernel_prefix_const: cc.prefix.clone(),
                elem_lookup_const: meta.elem_lookup_const.clone(),
                loop_var: meta.loop_var.clone(),
                slice_param: meta.slice_param.clone(),
                elem_zero_lit: meta.elem_zero_lit.clone(),
                branches: Vec::new(),
                default_ret_param: meta.default_ret_param.clone(),
                loop_dir: meta.loop_dir,
                accum_op: meta.accum_op,
                accum_init: meta.accum_init,
                early_exit_eq_val: resolved_ee,
            };
            if let Option::Some(tactile_lean) = synthesize_tactile_contract_proof_lean(&eff_meta) {
                out.push_str(tactile_lean.as_str());
                out.push_str("\n");
            }
            let (ef, is_fwd) = emit_slice_loop_proofs(&mut out, a, &eff_meta, &plan);
            slice_entry_fuel = ef;
            slice_is_forward = is_fwd;
        }

        // Honest 4-Stage Composed End-to-End Refinement Theorem `cert_<pfx>_end_to_end` (AsmFn-certified functions)
        let mut p_src = String::from_str(pfx); p_src.push_str("_progSrc");
        let mut p_inst = String::from_str(pfx); p_inst.push_str("_progInst");
        let mut p_mir = String::from_str(pfx); p_mir.push_str("_progMir");
        let mut p_phys = String::from_str(pfx); p_phys.push_str("_progPhys");
        let mut p_bytes = String::from_str(pfx); p_bytes.push_str("_progBytes");
        out.push_str("theorem cert_"); out.push_str(pfx); out.push_str("_end_to_end :\n    ∀ n : Nat,\n      Pcb.refines_at_upto ");
        out.push_str(p_src.as_str()); out.push_str(" "); out.push_str(p_bytes.as_str());
        out.push_str("\n        (Pcb.iface_rel (A := CCoreD) (B := CBytesD) "); out.push_str(pfx);
        out.push_str("_iface) ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ n := by\n");

        out.push_str("  have hMatchPhys : (Machine.a64PhysDialectBoundary cOracle cExts).specMatchesIface ");
        out.push_str(pfx); out.push_str("_funPhys "); out.push_str(pfx); out.push_str("_iface := ⟨rfl, rfl, rfl, rfl⟩\n");
        out.push_str("  have hNoIndPhys : Pcb.funHasCallInd "); out.push_str(pfx); out.push_str("_funPhys = false := rfl\n");
        let no_ind_ma = "(fun h => Bool.noConfusion (Eq.trans h.symm hNoIndPhys))";
        let mut no_ind_lay = String::from_str("(fun h => Bool.noConfusion (Eq.trans h.symm (Machine.bytes_fun_no_callind (Machine.a64Isa cOracle cExts) ");
        no_ind_lay.push_str(pfx); no_ind_lay.push_str("_funPhys "); no_ind_lay.push_str(pfx); no_ind_lay.push_str("_raw_img ");
        no_ind_lay.push_str(pfx); no_ind_lay.push_str("_layW hNoIndPhys)))");

        // Stage 1: CoreSrc -> CoreInst
        out.push_str("  have hInst : ∀ n, Pcb.refines_at_upto "); out.push_str(p_src.as_str()); out.push_str(" "); out.push_str(p_inst.as_str());
        out.push_str("\n      (Pcb.iface_rel (A := CCoreD) (B := CCoreD) "); out.push_str(pfx); out.push_str("_iface) ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ n := fun n =>\n");
        out.push_str("    Pcb.inst_sound_fun .leaf "); out.push_str(pfx); out.push_str("_funSrc "); out.push_str(pfx); out.push_str("_funInst ");
        out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_instW "); out.push_str(pfx); out.push_str("_callees\n");
        out.push_str("      "); out.push_str(p_src.as_str()); out.push_str(" "); out.push_str(p_inst.as_str()); out.push_str(" ⟨"); push_u64_dec(&mut out, a.fid);
        out.push_str("⟩ n ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ cert_"); out.push_str(pfx); out.push_str("_inst\n");
        out.push_str("      rfl rfl (fun _ _ h => nomatch h) rfl (fun _ h => nomatch h)\n");
        out.push_str("      (fun _ _ h => nomatch h) (fun h => nomatch h)\n");

        // Stage 2: CoreInst -> MirD
        out.push_str("  have hCM : ∀ n, Pcb.refines_at_upto "); out.push_str(p_inst.as_str()); out.push_str(" "); out.push_str(p_mir.as_str());
        out.push_str("\n      (Pcb.iface_rel (A := CCoreD) (B := CMirD) "); out.push_str(pfx); out.push_str("_iface) ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ n := fun n =>\n");
        if !has_facts || slice_u32_ok {
            out.push_str("    Pcb.Sim.sound_prog (Machine.corr_core_mir cOracle cExts) "); out.push_str(pfx); out.push_str("_funInst "); out.push_str(pfx); out.push_str("_funMir\n");
            out.push_str("      "); out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_simW_CM "); out.push_str(pfx); out.push_str("_callees ");
            out.push_str(p_inst.as_str()); out.push_str(" "); out.push_str(p_mir.as_str()); out.push_str(" ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ n\n");
            out.push_str("      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩\n");
            out.push_str("      (Pcb.sim_check_fun_of_lockstep _ _ _ _ _ _ (Machine.sim_check_core_mir_fast_implies_lockstep cOracle cExts ");
            out.push_str(pfx); out.push_str("_funInst "); out.push_str(pfx); out.push_str("_funMir "); out.push_str(pfx); out.push_str("_iface ");
            out.push_str(pfx); out.push_str("_simW_CM "); out.push_str(pfx); out.push_str("_callees cert_"); out.push_str(pfx); out.push_str("_sim_cm))\n");
            out.push_str("      rfl rfl rfl ");
            if slice_u32_ok {
                out.push_str(pfx); out.push_str("_cites_hold ");
            } else {
                out.push_str("⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ ");
            }
            out.push_str("(fun _ _ h => nomatch h) (fun h => nomatch h)\n");
        } else {
            out.push_str("    Machine.mir_notrap_sim_fast_sound ");
            out.push_str(p_inst.as_str()); out.push_str(" "); out.push_str(p_mir.as_str()); out.push_str(" ⟨"); push_u64_dec(&mut out, a.fid);
            out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funInst "); out.push_str(pfx); out.push_str("_funMir\n");
            out.push_str("      "); out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_simW_CM "); out.push_str(pfx); out.push_str("_callees n cert_");
            out.push_str(pfx); out.push_str("_wf\n");
            out.push_str("      (fun fd hGet => by\n        have hEq : fd = "); out.push_str(pfx); out.push_str("_funInst := Option.some.inj (Eq.trans hGet.symm (show ");
            out.push_str(pfx); out.push_str("_progInst.funs.get ⟨"); push_u64_dec(&mut out, a.fid);
            out.push_str("⟩ = some "); out.push_str(pfx); out.push_str("_funInst from rfl))\n        subst hEq; rfl)\n      ");
            out.push_str(pfx); out.push_str("_inst_safe rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ cert_"); out.push_str(pfx); out.push_str("_sim_cm rfl rfl rfl\n");
            out.push_str("      (fun _ _ h => nomatch h) (fun h => nomatch h)\n");
        }

        // Stage 3: MirD -> A64PhysD
        out.push_str("  have hMA : ∀ n, Pcb.refines_at_upto "); out.push_str(p_mir.as_str()); out.push_str(" "); out.push_str(p_phys.as_str());
        out.push_str("\n      (Pcb.iface_rel (A := CMirD) (B := CA64D) "); out.push_str(pfx); out.push_str("_iface) ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ n := fun n =>\n");
        out.push_str("    Machine.simMirA64_fast_sound cOracle cExts "); out.push_str(pfx); out.push_str("_funMir ");
        out.push_str(pfx); out.push_str("_funPhys "); out.push_str(pfx); out.push_str("_iface ");
        out.push_str(pfx); out.push_str("_simW_MA "); out.push_str(pfx); out.push_str("_callees n\n");
        out.push_str("      ⟨rfl, rfl⟩ hMatchPhys cert_"); out.push_str(pfx); out.push_str("_sim_ma\n");
        out.push_str("      ⟨(fun _ _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩\n      ");
        out.push_str(p_mir.as_str()); out.push_str(" "); out.push_str(p_phys.as_str()); out.push_str(" ⟨"); push_u64_dec(&mut out, a.fid);
        out.push_str("⟩ rfl rfl rfl (fun _ _ h => nomatch h) "); out.push_str(no_ind_ma); out.push_str("\n");

        // Stage 4: A64PhysD -> CBytesD
        out.push_str("  have hLay : ∀ n, Pcb.refines_at_upto "); out.push_str(p_phys.as_str()); out.push_str(" "); out.push_str(p_bytes.as_str());
        out.push_str("\n      (Pcb.iface_rel (A := CA64D) (B := CBytesD) "); out.push_str(pfx); out.push_str("_iface) ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩ n := fun n =>\n");
        out.push_str("    Machine.a64_layout_chunks_sound cOracle cExts "); out.push_str(pfx); out.push_str("_funPhys "); out.push_str(pfx); out.push_str("_raw_img ");
        out.push_str(pfx); out.push_str("_layW "); out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_callees n\n");
        out.push_str("      hMatchPhys cert_"); out.push_str(pfx); out.push_str("_layout\n      ");
        out.push_str(p_phys.as_str()); out.push_str(" "); out.push_str(p_bytes.as_str()); out.push_str(" ⟨"); push_u64_dec(&mut out, a.fid);
        out.push_str("⟩ rfl rfl rfl (fun _ _ h => nomatch h) "); out.push_str(no_ind_lay.as_str()); out.push_str("\n");

        // Canonical transitivity composition across all 4 stages!
        out.push_str("  have h02 := ");
        emit_trans_canonical_step(&mut out, pfx, a.fid, "_funInst", "_progInst", "⟨rfl, rfl⟩", "hInst", "hCM");
        out.push_str("  have h03 := ");
        emit_trans_canonical_step(&mut out, pfx, a.fid, "_funMir", "_progMir", "⟨rfl, rfl⟩", "h02", "hMA");
        out.push_str("  exact ");
        emit_trans_canonical_step(&mut out, pfx, a.fid, "_funPhys", "_progPhys", "hMatchPhys", "h03", "hLay");
        out.push_str("\n");

        // 6. Full ZERO-HYPOTHESIS end-to-end `Pcb.top_fn` + N-ary `Machine.AsmFn` / `Machine.AsmFnSliceU32` theorem!
        if asmfn_ok {
            let rn = a.ret_name.as_str();
            let req_str = cc.req.as_str();
            let fuel_n: usize = a.blocks.len() + 2usize;

            let mut pnames_sp = String::new();
            let mut pnames_comma = String::new();
            let mut pnames_tonat = String::new();
            let mut pnames_words = String::from_str("[");
            let mut param_tys_s = String::from_str("[");
            for pi in 0usize..k_arity {
                let pn = a.param_names[pi].as_str();
                if pi > 0usize {
                    pnames_sp.push_str(" ");
                    pnames_comma.push_str(", ");
                    pnames_tonat.push_str(" ");
                    pnames_words.push_str(", ");
                    param_tys_s.push_str(", ");
                }
                pnames_sp.push_str(pn);
                pnames_comma.push_str(pn);
                pnames_tonat.push_str(pn); pnames_tonat.push_str(".toNat");
                pnames_words.push_str(".Word .W64 "); pnames_words.push_str(pn); pnames_words.push_str(".toNat");
                param_tys_s.push_str("0");
            }
            pnames_words.push_str("]");
            param_tys_s.push_str("]");

            let ens_str = cc.ens.as_str();

            out.push_str("def "); out.push_str(pfx); out.push_str("_reqPred (args : List Pcb.Val) (_tr : Pcb.CoreTrace) : Prop :=\n");
            out.push_str("  ∃ "); out.push_str(pnames_sp.as_str()); out.push_str(" : UInt64,\n");
            out.push_str("    args = "); out.push_str(pnames_words.as_str()); out.push_str(" ∧ ("); out.push_str(req_str); out.push_str(")\n\n");

            out.push_str("def "); out.push_str(pfx); out.push_str("_ensPred (args : List Pcb.Val) (_tr : Pcb.CoreTrace) (ret : List Pcb.Val) (_tr' : Pcb.CoreTrace) : Prop :=\n");
            out.push_str("  ∀ "); out.push_str(pnames_sp.as_str()); out.push_str(" : UInt64,\n");
            out.push_str("    args = "); out.push_str(pnames_words.as_str()); out.push_str(" → ("); out.push_str(req_str); out.push_str(") →\n");
            out.push_str("    ∃ "); out.push_str(rn); out.push_str(" : UInt64, ret = [.Word .W64 "); out.push_str(rn);
            out.push_str(".toNat] ∧ ("); out.push_str(ens_str); out.push_str(")\n\n");

            out.push_str("def "); out.push_str(pfx); out.push_str("_exportSpec : Pcb.ExportSpec := {\n");
            out.push_str("  fid := ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩,\n");
            out.push_str("  paramTys := "); out.push_str(param_tys_s.as_str()); out.push_str(", retTy := some 0, frameNeed := .Fin 0, footprint := 0,\n");
            out.push_str("  calleeSaved := [], trapMap := .leaf,\n");
            out.push_str("  requiresPred := "); out.push_str(pfx); out.push_str("_reqPred,\n");
            out.push_str("  ensuresPred := "); out.push_str(pfx); out.push_str("_ensPred,\n");
            out.push_str("  model := fun _ => Pcb.modelOfTotal "); out.push_str(pfx); out.push_str("_mFn\n}\n\n");

            // Tactile-synthesized term-mode N-ary BranchGuards CIC proof (ZERO omega, ZERO simp!)
            let mut emitted_tactile_branch = false;
            if let Option::Some(meta) = &a.tactile_proof_meta {
                if meta.kind == TactileContractProofKind::BranchGuards
                    && !meta.branches.is_empty()
                    && meta.param_names.len() == k_arity
                    && !meta.kernel_top_const.is_empty()
                {
                    let eff = meta_with_contract(meta, cc);
                    if let Option::Some(tactile_lean) = synthesize_tactile_contract_proof_lean(&eff) {
                        out.push_str(tactile_lean.as_str());
                        out.push_str("\n");

                        out.push_str("theorem "); out.push_str(pfx); out.push_str("_symRet_eq_coreSym (");
                        out.push_str(pnames_sp.as_str()); out.push_str(" : UInt64) :\n    ");
                        out.push_str(pfx); out.push_str("_symRet "); out.push_str(pnames_tonat.as_str());
                        out.push_str(" = ("); out.push_str(pfx); out.push_str("_coreSym ");
                        out.push_str(pnames_sp.as_str()); out.push_str(").toNat := by\n");
                        out.push_str("  unfold "); out.push_str(pfx); out.push_str("_symRet "); out.push_str(pfx); out.push_str("_coreSym\n");
                        emit_symret_eq_coresym_cases(&mut out, meta.branches.as_slice(), meta.default_ret_param.as_str(), 0usize, 1usize);
                        out.push_str("\n");

                        out.push_str(cc.post.as_str());

                        out.push_str("theorem "); out.push_str(pfx); out.push_str("_post_proof (");
                        out.push_str(pnames_sp.as_str()); out.push_str(" : UInt64) (hReq : "); out.push_str(req_str); out.push_str(") :\n");
                        out.push_str("    ∃ "); out.push_str(rn); out.push_str(" : UInt64,\n");
                        out.push_str("      [Pcb.Val.Word .W64 ("); out.push_str(pfx); out.push_str("_symRet ");
                        out.push_str(pnames_tonat.as_str());
                        out.push_str(")] = [Pcb.Val.Word .W64 "); out.push_str(rn); out.push_str(".toNat] ∧ (");
                        out.push_str(ens_str); out.push_str(") :=\n");
                        out.push_str("  ⟨"); out.push_str(pfx); out.push_str("_coreSym "); out.push_str(pnames_sp.as_str());
                        out.push_str(",\n   congrArg (fun v => [Pcb.Val.Word .W64 v]) ("); out.push_str(pfx); out.push_str("_symRet_eq_coreSym ");
                        out.push_str(pnames_sp.as_str()); out.push_str("),\n   ");
                        out.push_str(pfx); out.push_str("_contract_post "); out.push_str(pnames_sp.as_str()); out.push_str(" hReq⟩\n\n");
                        emitted_tactile_branch = true;
                    }
                }
            }
            if !emitted_tactile_branch {
                out.push_str("theorem "); out.push_str(pfx); out.push_str("_post_proof (");
                out.push_str(pnames_sp.as_str()); out.push_str(" : UInt64) (_hReq : "); out.push_str(req_str); out.push_str(") :\n");
                out.push_str("    ∃ "); out.push_str(rn); out.push_str(" : UInt64,\n");
                out.push_str("      [Pcb.Val.Word .W64 ("); out.push_str(pfx); out.push_str("_symRet ");
                out.push_str(pnames_tonat.as_str());
                out.push_str(")] = [Pcb.Val.Word .W64 "); out.push_str(rn); out.push_str(".toNat] ∧ (");
                out.push_str(ens_str); out.push_str(") := by\n");
                out.push_str("  refine ⟨UInt64.ofNat ("); out.push_str(pfx); out.push_str("_symRet ");
                out.push_str(pnames_tonat.as_str()); out.push_str("), ?_, ?_⟩\n");
                out.push_str("  · unfold "); out.push_str(pfx); out.push_str("_symRet\n");
                out.push_str("    repeat (any_goals split)\n");
                out.push_str("    all_goals first | rw [cUInt64_ofNat_toNat, cNat_lor_zero, cUInt64_toNat_mod] | rw [cUInt64_ofNat_toNat, cUInt64_toNat_mod]\n");
                out.push_str("  · unfold "); out.push_str(pfx); out.push_str("_symRet");
                out.push_str(" "); out.push_str(cc.top.as_str());
                out.push_str("\n    rfl\n\n");
            }

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_fn_certified :\n");
            out.push_str("    Pcb.fn_certified Machine.A64 Machine.a64Conv "); out.push_str(pfx); out.push_str("_raw_img ⟨1⟩\n");
            out.push_str("      "); out.push_str(pfx); out.push_str("_ext.layouts "); out.push_str(pfx); out.push_str("_ext.numTys ");
            out.push_str(pfx); out.push_str("_ext "); out.push_str(pfx); out.push_str("_exportSpec := by\n");
            emit_pcc_cert_setup(&mut out, pfx, a.fid, code_bytes);
            out.push_str("  have hCoreEq : ∀ w : Pcb.ExeWorld, w.keeps "); out.push_str(pfx); out.push_str("_ext →\n");
            out.push_str("      Pcb.core_eq_model (pCoreW w) "); out.push_str(pfx); out.push_str("_exportSpec.fid (");
            out.push_str(pfx); out.push_str("_exportSpec.model w) "); out.push_str(pfx); out.push_str("_exportSpec.ensuresPred := by\n");
            out.push_str("    intro w _\n");
            out.push_str("    apply Machine.core_eq_model_castCoreProg "); out.push_str(pfx); out.push_str("_progSrc ⟨");
            push_u64_dec(&mut out, a.fid); out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funSrc ");
            out.push_str(pfx); out.push_str("_mFn "); out.push_str(pfx); out.push_str("_ensPred ");
            push_u64_dec(&mut out, fuel_n as u64); out.push_str(" rfl rfl\n");
            out.push_str("    · intro args tr hLen hPre\n");
            out.push_str("      rcases "); out.push_str(pfx); out.push_str("_pre_elim args tr hLen hPre with ⟨");
            for pi in 0usize..k_arity {
                out.push_str("p"); push_u64_dec(&mut out, pi as u64); out.push_str(", ");
            }
            out.push_str("hEq⟩\n");
            out.push_str("      subst hEq; rw ["); out.push_str(pfx); out.push_str("_run_eq_sym, ");
            out.push_str(pfx); out.push_str("_symOut_eq_ret]; rfl\n");
            out.push_str("    · intro args tr _ _ "); out.push_str(pnames_sp.as_str());
            out.push_str(" hEq hReq\n      subst hEq; exact "); out.push_str(pfx); out.push_str("_post_proof ");
            out.push_str(pnames_sp.as_str()); out.push_str(" hReq\n");
            out.push_str("  have hCoreArity : ∀ (w : Pcb.ExeWorld) (fd : Pcb.Fun (Pcb.CoreD w.toOracle cExts)),\n");
            out.push_str("      w.keeps "); out.push_str(pfx); out.push_str("_ext → (pCoreW w).funs.get ⟨");
            push_u64_dec(&mut out, a.fid); out.push_str("⟩ = some fd → fd.arity = "); push_u64_dec(&mut out, a.arity as u64); out.push_str(" := by\n");
            out.push_str("    intro w fd _ hGet\n");
            out.push_str("    have hG0 : (pCoreW w).funs.get ⟨"); push_u64_dec(&mut out, a.fid);
            out.push_str("⟩ = some (Machine.castCoreFun "); out.push_str(pfx); out.push_str("_funSrc) := rfl\n");
            out.push_str("    have hEq := Option.some.inj (hGet.symm.trans hG0); subst hEq; rfl\n");
            out.push_str("  have hPreOfReq : ∀ args : List Pcb.Val, "); out.push_str(pfx); out.push_str("_reqPred args [] →\n");
            out.push_str("      Pcb.evalPreClauses "); out.push_str(pfx); out.push_str("_preClauses args [] := by\n");
            out.push_str("    intro args hReq\n    rcases hReq with ⟨"); out.push_str(pnames_comma.as_str());
            out.push_str(", hEq, hReqP⟩\n    subst hEq\n");
            out.push_str("    unfold "); out.push_str(pfx); out.push_str("_preClauses Pcb.evalPreClauses Pcb.evalPreClausesAux\n");
            out.push_str("    refine ⟨");
            for pi in 0usize..k_arity {
                if pi > 0usize { out.push_str(", "); }
                out.push_str("?_");
            }
            for _ in 0usize..a.pre_u64_le_pairs.len() { out.push_str(", ?_"); }
            out.push_str(", trivial⟩\n");
            for pi in 0usize..k_arity {
                out.push_str("    · exact cMkW64ParamClause_of_w64 (by decide : ");
                push_u64_dec(&mut out, pi as u64); out.push_str(" < ");
                push_u64_dec(&mut out, a.arity as u64); out.push_str(") rfl\n");
            }
            for pi in 0usize..a.pre_u64_le_pairs.len() {
                let li = a.pre_u64_le_pairs[pi].0 as usize;
                let ri = a.pre_u64_le_pairs[pi].1 as usize;
                out.push_str("    · exact cMkU64LeClause_of_le (by decide : ");
                push_u64_dec(&mut out, li as u64); out.push_str(" < ");
                push_u64_dec(&mut out, a.arity as u64); out.push_str(") (by decide : ");
                push_u64_dec(&mut out, ri as u64); out.push_str(" < ");
                push_u64_dec(&mut out, a.arity as u64);
                out.push_str(") rfl rfl (cUInt64_mod_le_of_le (AndMem.elim (Q := ");
                out.push_str(a.param_names[li].as_str()); out.push_str(" ≤ ");
                out.push_str(a.param_names[ri].as_str()); out.push_str(") hReqP))\n");
            }
            emit_pcc_core_pre_and_chain(&mut out, pfx, a.fid, a.arity as u64);
            out.push_str("  have hBridge : Pcb.BytesMachineBridge Machine.A64 (Machine.a64Isa cOracle cExts) ");
            out.push_str(pfx); out.push_str("_raw_img "); out.push_str(pfx); out.push_str("_ext .leaf witnesses ifaces pPhysW ⟨");
            push_u64_dec(&mut out, a.fid); out.push_str("⟩ ⟨1⟩ "); out.push_str(pfx); out.push_str("_exportSpec := by\n");
            out.push_str("    apply Machine.a64_bytes_machine_bridge "); out.push_str(pfx); out.push_str("_raw_img ");
            out.push_str(pfx); out.push_str("_ext .leaf witnesses ifaces pPhysW ⟨"); push_u64_dec(&mut out, a.fid);
            out.push_str("⟩ ⟨1⟩ "); out.push_str(pfx); out.push_str("_exportSpec "); out.push_str(pfx); out.push_str("_funPhys ");
            out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_layW "); out.push_str(pfx); out.push_str("_bw\n");
            out.push_str("      rfl rfl (fun _ _ => rfl) rfl\n");
            out.push_str("    · intro args _ hReq; exact hPreOfReq args hReq\n");
            out.push_str("    · intro args _ hReq; rcases hReq with ⟨");
            for _ in 0usize..k_arity { out.push_str("_, "); }
            out.push_str("hEq, _⟩; subst hEq; exact ⟨");
            for _ in 0usize..k_arity { out.push_str("rfl, "); }
            out.push_str("trivial⟩\n");
            out.push_str("    · exact cert_"); out.push_str(pfx); out.push_str("_bridge\n");
            out.push_str("  exact Pcb.top_fn Machine.A64 (Machine.a64Isa cOracle cExts) "); out.push_str(pfx); out.push_str("_raw_img .empty []\n");
            out.push_str("    "); out.push_str(pfx); out.push_str("_objSlices "); out.push_str(pfx); out.push_str("_placements .leaf .leaf [] ");
            out.push_str(pfx); out.push_str("_ext .leaf ifaces witnesses pCoreW pPhysW ⟨1⟩ "); out.push_str(pfx); out.push_str("_exportSpec\n");
            out.push_str("    cert_"); out.push_str(pfx); out.push_str("_link cert_"); out.push_str(pfx); out.push_str("_data hPlace hCoreEq hCoreArity hCorePre hChain hBridge\n\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_correct :\n");
            out.push_str("    Machine.AsmFn Machine.A64 "); out.push_str(pfx); out.push_str("_img \""); out.push_str(pfx); out.push_str("\"\n");
            out.push_str("      («requires» := fun ("); out.push_str(pnames_sp.as_str()); out.push_str(" : UInt64) => "); out.push_str(req_str); out.push_str(")\n");
            out.push_str("      («ensures»  := fun ("); out.push_str(pnames_sp.as_str()); out.push_str(" "); out.push_str(rn);
            out.push_str(" : UInt64) => "); out.push_str(ens_str); out.push_str(") := by\n");
            out.push_str("  apply Machine.asmFn_of_fn_certified "); out.push_str(pfx); out.push_str("_img \""); out.push_str(pfx);
            out.push_str("\" ⟨1⟩ "); out.push_str(pfx); out.push_str("_ext "); out.push_str(pfx); out.push_str("_exportSpec\n");
            out.push_str("    (fun ("); out.push_str(pnames_sp.as_str()); out.push_str(" : UInt64) => "); out.push_str(req_str); out.push_str(")\n");
            out.push_str("    (fun ("); out.push_str(pnames_sp.as_str()); out.push_str(" "); out.push_str(rn); out.push_str(" : UInt64) => "); out.push_str(ens_str); out.push_str(")\n");
            out.push_str("    rfl rfl rfl rfl (by unfold "); out.push_str(pfx); out.push_str("_exportSpec Pcb.stack_size Pcb.natInfGt ");
            out.push_str(pfx); out.push_str("_img "); out.push_str(pfx); out.push_str("_raw_img; decide)\n");
            out.push_str("  · intro args hArgsLen hReq\n    match args, hArgsLen with\n    | [");
            out.push_str(pnames_comma.as_str()); out.push_str("], _ => exact ⟨"); out.push_str(pnames_comma.as_str()); out.push_str(", rfl, hReq⟩\n");
            out.push_str("  · intro _ _ _ _ _ _ _ hTrap; unfold "); out.push_str(pfx); out.push_str("_exportSpec Pcb.modelOfTotal at hTrap; nomatch hTrap\n");
            out.push_str("  · intro args _ _ hArgsLen hReq hEns\n    match args, hArgsLen with\n    | [");
            out.push_str(pnames_comma.as_str()); out.push_str("], _ => exact hEns "); out.push_str(pnames_sp.as_str()); out.push_str(" rfl hReq\n");
            out.push_str("  · exact "); out.push_str(pfx); out.push_str("_fn_certified\n\n");
        } else if slice_u32_ok {
            out.push_str("def "); out.push_str(pfx); out.push_str("_reqPred (args : List Pcb.Val) (_tr : Pcb.CoreTrace) : Prop :=\n");
            out.push_str("  ∃ xs : List UInt32, xs.length < W.W64.modulus ∧ args = [Machine.sliceU32ToVal xs, .Word .W64 xs.length]\n\n");

            out.push_str("def "); out.push_str(pfx); out.push_str("_ensPred (args : List Pcb.Val) (_tr : Pcb.CoreTrace) (ret : List Pcb.Val) (_tr' : Pcb.CoreTrace) : Prop :=\n");
            out.push_str("  ∀ (vr : Pcb.ValRadix) (n : Nat), n < W.W64.modulus → args = [.Arr vr, .Word .W64 n] →\n");
            out.push_str("    ret = [.Word .W64 ("); out.push_str(pfx); out.push_str("_vrLoop vr n)");
            if slice_is_forward { out.push_str(".toNat"); }
            out.push_str("]\n\n");

            out.push_str("def "); out.push_str(pfx); out.push_str("_exportSpec : Pcb.ExportSpec := {\n");
            out.push_str("  fid := ⟨"); push_u64_dec(&mut out, a.fid); out.push_str("⟩,\n");
            out.push_str("  paramTys := [7, 0], retTy := some 0, frameNeed := .Fin 0, footprint := 0,\n");
            out.push_str("  calleeSaved := [], trapMap := .leaf,\n");
            out.push_str("  requiresPred := "); out.push_str(pfx); out.push_str("_reqPred,\n");
            out.push_str("  ensuresPred := "); out.push_str(pfx); out.push_str("_ensPred,\n");
            out.push_str("  model := fun _ => Pcb.modelOfTotal "); out.push_str(pfx); out.push_str("_mFn\n}\n\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_fn_certified :\n");
            out.push_str("    Machine.fn_certified_slice_u32 Machine.A64 Machine.a64Conv "); out.push_str(pfx); out.push_str("_raw_img ⟨1⟩\n");
            out.push_str("      "); out.push_str(pfx); out.push_str("_ext.layouts "); out.push_str(pfx); out.push_str("_ext.numTys ");
            out.push_str(pfx); out.push_str("_ext "); out.push_str(pfx); out.push_str("_exportSpec := by\n");
            emit_pcc_cert_setup(&mut out, pfx, a.fid, code_bytes);
            out.push_str("  have hCoreEq : ∀ w : Pcb.ExeWorld, w.keeps "); out.push_str(pfx); out.push_str("_ext →\n");
            out.push_str("      Machine.core_eq_model_slice_u32 (pCoreW w) "); out.push_str(pfx); out.push_str("_exportSpec.fid (");
            out.push_str(pfx); out.push_str("_exportSpec.model w) "); out.push_str(pfx); out.push_str("_exportSpec.requiresPred ");
            out.push_str(pfx); out.push_str("_exportSpec.ensuresPred := by\n");
            out.push_str("    intro w _\n");
            out.push_str("    apply Machine.core_eq_model_slice_u32_castCoreProg_fuel "); out.push_str(pfx); out.push_str("_progSrc ⟨");
            push_u64_dec(&mut out, a.fid); out.push_str("⟩ "); out.push_str(pfx); out.push_str("_funSrc ");
            out.push_str(pfx); out.push_str("_mFn "); out.push_str(pfx); out.push_str("_reqPred ");
            out.push_str(pfx); out.push_str("_ensPred "); out.push_str(slice_entry_fuel.as_str()); out.push_str(" rfl rfl\n");
            out.push_str("    · intro xs hLen _\n");
            out.push_str("      dsimp only ["); out.push_str(pfx); out.push_str("_mFn, Machine.sliceU32ToVal]\n");
            out.push_str("      rw ["); out.push_str(pfx); out.push_str("_vrLoop_eq_tactile_loop xs xs.length (Nat.le_refl xs.length)]\n");
            out.push_str("      exact "); out.push_str(pfx); out.push_str("_run_entry xs hLen\n");
            out.push_str("    · intro xs _ _ vr n _ hEq\n");
            out.push_str("      dsimp only ["); out.push_str(pfx); out.push_str("_mFn, Machine.sliceU32ToVal] at hEq ⊢\n");
            out.push_str("      injection hEq with h0 h1; injection h1 with h1a; injection h0 with hVr; injection h1a with _ hN\n");
            out.push_str("      subst hVr; subst hN; rfl\n");
            out.push_str("  have hPreOfReq : ∀ args : List Pcb.Val, "); out.push_str(pfx); out.push_str("_reqPred args [] →\n");
            out.push_str("      Pcb.evalPreClauses "); out.push_str(pfx); out.push_str("_preClauses args [] := by\n");
            out.push_str("    intro args hReq; rcases hReq with ⟨xs, _, hEq⟩; subst hEq; exact cMkSliceLenClause_of_slice xs\n");
            emit_pcc_core_pre_and_chain(&mut out, pfx, a.fid, 2u64);
            out.push_str("  have hBridge : Machine.SliceU32MachineBridge Machine.A64 (Machine.a64Isa cOracle cExts) ");
            out.push_str(pfx); out.push_str("_raw_img "); out.push_str(pfx); out.push_str("_ext .leaf witnesses ifaces pPhysW ⟨");
            push_u64_dec(&mut out, a.fid); out.push_str("⟩ ⟨1⟩ "); out.push_str(pfx); out.push_str("_exportSpec :=\n");
            out.push_str("    Machine.a64_slice_u32_bridge "); out.push_str(pfx); out.push_str("_raw_img ");
            out.push_str(pfx); out.push_str("_ext .leaf witnesses ifaces pPhysW ⟨"); push_u64_dec(&mut out, a.fid);
            out.push_str("⟩ ⟨1⟩ "); out.push_str(pfx); out.push_str("_exportSpec "); out.push_str(pfx); out.push_str("_funPhys ");
            out.push_str(pfx); out.push_str("_iface "); out.push_str(pfx); out.push_str("_layW "); out.push_str(pfx); out.push_str("_bw\n");
            out.push_str("      rfl rfl (fun _ _ => rfl) rfl (fun args _ hReq => hPreOfReq args hReq) rfl cert_"); out.push_str(pfx); out.push_str("_bridge\n");
            out.push_str("  exact Machine.top_fn_slice_u32_of_slice_model Machine.A64 (Machine.a64Isa cOracle cExts) "); out.push_str(pfx); out.push_str("_raw_img .empty []\n");
            out.push_str("    "); out.push_str(pfx); out.push_str("_objSlices "); out.push_str(pfx); out.push_str("_placements .leaf .leaf [] ");
            out.push_str(pfx); out.push_str("_ext .leaf ifaces witnesses pCoreW pPhysW ⟨1⟩ "); out.push_str(pfx); out.push_str("_exportSpec\n");
            out.push_str("    cert_"); out.push_str(pfx); out.push_str("_link cert_"); out.push_str(pfx); out.push_str("_data hPlace hCoreEq hCorePre hChain hBridge\n\n");

            out.push_str("theorem "); out.push_str(pfx); out.push_str("_correct :\n");
            out.push_str("    Machine.AsmFnSliceU32 Machine.A64 "); out.push_str(pfx); out.push_str("_img \""); out.push_str(pfx); out.push_str("\"\n");
            out.push_str("      («requires» := fun _ => True)\n");
            out.push_str("      («ensures»  := fun xs r => "); out.push_str(cc.ens.as_str()); out.push_str(") := by\n");
            out.push_str("  apply Machine.asmFnSliceU32_of_fn_certified "); out.push_str(pfx); out.push_str("_img \""); out.push_str(pfx); out.push_str("\" ⟨1⟩ ");
            out.push_str(pfx); out.push_str("_ext "); out.push_str(pfx); out.push_str("_exportSpec\n");
            out.push_str("    (fun _ => True) (fun xs r => "); out.push_str(cc.ens.as_str()); out.push_str(")\n");
            out.push_str("    rfl rfl rfl rfl (by unfold "); out.push_str(pfx); out.push_str("_exportSpec Pcb.stack_size Pcb.natInfGt ");
            out.push_str(pfx); out.push_str("_img "); out.push_str(pfx); out.push_str("_raw_img; decide)\n");
            out.push_str("  · intro xs hLen _; exact ⟨xs, hLen, rfl⟩\n");
            out.push_str("  · intro _ _ _ _ _ _ _ hTrap; unfold "); out.push_str(pfx); out.push_str("_exportSpec Pcb.modelOfTotal at hTrap; nomatch hTrap\n");
            out.push_str("  · intro xs retVals _ hLen _ hEns\n");
            out.push_str("    have hRet := hEns (Machine.sliceU32ToValRadix xs) xs.length hLen rfl\n");
            out.push_str("    rw ["); out.push_str(pfx); out.push_str("_vrLoop_eq_tactile_loop xs xs.length (Nat.le_refl xs.length)] at hRet\n");
            out.push_str("    have hPostLoop := "); out.push_str(pfx); out.push_str("_tactile_cic_post xs\n");
            out.push_str(cc.post.as_str());
            out.push_str("  · exact "); out.push_str(pfx); out.push_str("_fn_certified\n\n");
            out.push_str(cc.vcs.as_str());
        }
    }

    out.push_str("end\n");
    out
}
