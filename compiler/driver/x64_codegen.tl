//! MIR instructions and terminators to x86_64 (`compiler/driver/x64_codegen.tl`).
//!
//! Direct stack-slot translation: operands are loaded from frame slots, computed in scratch
//! registers and written back. Every checked operation keeps its runtime check. An operation with no
//! translation here is an error. The code shape is described in `x64_layout`.

use crate::x64_asm::{Gen, Mem, Rodata, x64_out_arg};
use crate::x64_layout::{X64_ABI_WORDS, X64_BLOCK_WORDS, X64_PARAM_REGS};
use crate::x64_types::{XShape, XTypes};
use crate::x64_values::{
    FnCtx, Want, x64_convert, x64_elems, x64_imm_for, x64_load_scalar, x64_mask, x64_put,
    x64_put_field,
};
use compiler::elab::core_build::CoreElabOutput;
use derive::copy::derive;
use ir::dialect::{Bin, CmpRel, DefaultOracle, ExternId, FunId, Sg, W};
use ir::fun::{Callee, Edge, Inst, Opnd, Term};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::trap::TrapKind;
use machine::mir::dialect::{MirD, MirOpX, MirValX};
use machine::x64::dialect::{
    REG_R8, REG_R9, REG_RAX, REG_RBP, REG_RCX, REG_RDI, REG_RDX, REG_RSI, X64CondX,
};
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Calling-convention view of one compiled function; `rets` is `[ret] ++ [&mut parameters]`.
pub struct FnSig {
    pub fid: FunId,
    pub name: String,
    /// Index into the lowered function list.
    pub lf: usize,
    /// Index into `core_out.prog.funs.entries`.
    pub core_idx: usize,
    pub params: Vec<u32>,
    pub rets: Vec<u32>,
    pub mut_params: Vec<usize>,
    /// Arguments in registers and the result in `rax` (`x64_reg_abi`). Otherwise `rdi` is a return
    /// buffer and arguments are in the caller's outgoing area.
    pub reg_abi: bool,
}

impl Drop for FnSig {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FnSig { fid: _, name, lf: _, core_idx: _, params, rets, mut_params, reg_abi: _ } = self;
        let _ = (name, params, rets, mut_params);
    }
}

/// Whether a signature uses the register ABI: every parameter is a scalar, a slice or `()`, together
/// they are at most `X64_ABI_WORDS` words, and the only result is a scalar or `()`. A `&mut`
/// parameter adds a result, so it excludes the signature.
pub fn x64_reg_abi(tys: &XTypes, params: &Vec<u32>, rets: &Vec<u32>) -> bool with trap {
    if rets.len() != 1usize {
        return false;
    }
    let rt = rets[0usize];
    if !(tys.is_scalar(rt) || tys.shape(rt) == XShape::Zero) {
        return false;
    }
    let mut words: u64 = 0u64;
    for i in 0usize..params.len() {
        let pt = params[i];
        let fits = match tys.shape(pt) {
            XShape::Zero | XShape::Slice(_) => true,
            _ => tys.is_scalar(pt),
        };
        if !fits {
            return false;
        }
        words += tys.words(pt);
        if words > X64_ABI_WORDS {
            return false;
        }
    }
    true
}

/// Register of parameter word `k < X64_BLOCK_WORDS`.
pub fn x64_param_reg(k: u64) -> u32 with trap {
    X64_PARAM_REGS[k as usize]
}

/// Words of the parameters of dense block `b`.
pub fn x64_block_words(tys: &XTypes, cx: &FnCtx, b: usize) -> u64 with trap {
    let mut words: u64 = 0u64;
    for i in 0usize..cx.blk_np[b] {
        words += tys.words(cx.slot_ty[cx.blk_base[b] + i]);
    }
    words
}

/// Whether the parameters of block `b` arrive in registers. Otherwise edges write its slots.
pub fn x64_reg_entry(tys: &XTypes, cx: &FnCtx, b: usize) -> bool with trap {
    x64_block_words(tys, cx, b) <= X64_BLOCK_WORDS
}

/// The first code of a register-entry block: the parameter words from registers to slots.
pub fn x64_block_head(g: &mut Gen, tys: &XTypes, cx: &FnCtx, b: usize) with Alloc + trap {
    if !x64_reg_entry(tys, cx, b) {
        return;
    }
    let mut k: u64 = 0u64;
    for i in 0usize..cx.blk_np[b] {
        let s = cx.blk_base[b] + i;
        for j in 0usize..(tys.words(cx.slot_ty[s]) as usize) {
            g.store(cx.mem(s).at((j as u64) * 8u64), x64_param_reg(k));
            k += 1u64;
        }
    }
}

/// Where the words of an argument are when they are loaded into parameter registers.
#[derive(Copy, Clone, Eq)]
enum X64Src {
    Empty,
    Slot(Mem),
    Imm(u64),
}

/// Finds the words of operand `op` passed as type `t`. When that takes more than loads they are
/// formed in a temporary, and the flag is set.
fn x64_word_src(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    t: u32,
) -> Result<(X64Src, bool), String> with Alloc + div + trap {
    if tys.words(t) == 0u64 {
        // Nothing to pass, but the operand must still have the type.
        x64_put(g, tys, ro, cx, op, Mem { base: REG_RBP, disp: 0i32 - 8i32 }, t)?;
        return Result::Ok((X64Src::Empty, false));
    }
    if let Opnd::Lit(v) = op {
        if tys.is_scalar(t) {
            if let Option::Some(n) = x64_imm_for(tys, v, t) {
                return Result::Ok((X64Src::Imm(n), false));
            }
        }
    } else if let Option::Some(s) = cx.slot(op) {
        if cx.slot_ty[s] == t {
            return Result::Ok((X64Src::Slot(cx.mem(s)), false));
        }
    }
    let tmp = g.alloc(tys.words(t));
    x64_put(g, tys, ro, cx, op, tmp, t)?;
    Result::Ok((X64Src::Slot(tmp), true))
}

/// Loads the words of `srcs`, whose types are `ts`, into the parameter registers. It emits only
/// `mov`s, so no load disturbs an earlier one.
fn x64_load_words(g: &mut Gen, tys: &XTypes, srcs: &Vec<X64Src>, ts: &Vec<u32>) with Alloc + trap {
    let mut k: u64 = 0u64;
    for i in 0usize..srcs.len() {
        match srcs[i] {
            X64Src::Empty => {}
            X64Src::Imm(n) => {
                g.mov_imm(x64_param_reg(k), n);
                k += 1u64;
            }
            X64Src::Slot(m) => {
                for j in 0usize..(tys.words(ts[i]) as usize) {
                    g.load(x64_param_reg(k), m.at((j as u64) * 8u64));
                    k += 1u64;
                }
            }
        }
    }
}

pub fn x64_find_sig(sigs: &[FnSig], fid: FunId) -> Option<usize> with trap {
    for i in 0usize..sigs.len() {
        if sigs[i].fid == fid {
            return Option::Some(i);
        }
    }
    Option::None
}

pub fn x64_dense(blk_ids: &[u32], id: u32) -> Option<usize> with trap {
    for i in 0usize..blk_ids.len() {
        if blk_ids[i] == id {
            return Option::Some(i);
        }
    }
    Option::None
}

fn x64_err(msg: &str) -> Result<(), String> with Alloc {
    Result::Err(String::from_str(msg))
}

fn x64_extern_name(core_out: &CoreElabOutput, fid: FunId, eid: ExternId) -> String
    with Alloc + trap
{
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 == fid {
            let eps = &core_out.names.entries[ni].1.extern_paths.entries;
            for ei in 0usize..eps.len() {
                if eps[ei].0.raw() == eid.raw() {
                    return eps[ei].1.clone();
                }
            }
        }
    }
    String::from_str("<unnamed extern>")
}

/// Class of a scalar operand: `Bool`, `Word(_)` or `Ptr`.
fn x64_class(
    tys: &XTypes,
    cx: &FnCtx,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
) -> XShape with trap {
    if let Opnd::Lit(v) = op {
        return match v {
            MirValX::Word64(w, _) => XShape::Word(*w),
            MirValX::Bool(_) => XShape::Bool,
            MirValX::Ptr(_) => XShape::Ptr,
            _ => XShape::Zero,
        };
    }
    match cx.slot(op) {
        Option::Some(s) => tys.shape(cx.slot_ty[s]),
        Option::None => XShape::Zero,
    }
}

fn x64_is_word_class(c: XShape) -> bool {
    match c {
        XShape::Word(_) => true,
        _ => false,
    }
}

/// Signed minimum of width `w`, sign-extended to 64 bits.
fn x64_smin(w: W) -> u64 {
    match w {
        W::W8 => 0xffff_ffff_ffff_ff80u64,
        W::W16 => 0xffff_ffff_ffff_8000u64,
        W::W32 => 0xffff_ffff_8000_0000u64,
        W::W64 => 0x8000_0000_0000_0000u64,
    }
}

/// Division of `rax` by `rcx` (both already extended to 64 bits) with the `x / 0` and
/// `MIN / -1` traps; quotient or remainder is left in `rax`.
fn x64_divide(g: &mut Gen, sg: Sg, w: W, is_rem: bool) with Alloc + trap {
    g.test(REG_RCX);
    g.trap_if(X64CondX::E, TrapKind::DivZero);
    if sg == Sg::S {
        g.mov_imm(REG_RDX, x64_smin(w));
        g.cmp(REG_RAX, REG_RDX);
        let skip = g.jcc(X64CondX::Ne);
        g.mov_imm(REG_RDX, u64::MAX);
        g.cmp(REG_RCX, REG_RDX);
        g.trap_if(X64CondX::E, TrapKind::Overflow);
        g.bind(skip);
    }
    g.div(sg, REG_RCX);
    if is_rem {
        g.mov(REG_RAX, REG_RDX);
    }
}

/// Checked `rax = rax op rcx` on canonical `w`-bit operands.
fn x64_chk_op(g: &mut Gen, bin: Bin, sg: Sg, w: W) with Alloc + trap {
    let signed = sg == Sg::S;
    match bin {
        Bin::Add | Bin::Sub | Bin::Mul => {
            if w != W::W64 {
                // The exact result of two narrow operands fits in 64 bits: check it re-extends.
                if signed {
                    g.sx(w, REG_RAX);
                    g.sx(w, REG_RCX);
                }
                g.alu(bin, REG_RAX, REG_RCX);
                g.mov(REG_RDX, REG_RAX);
                if signed { g.sx(w, REG_RDX); } else { g.zx(w, REG_RDX); }
                g.cmp(REG_RDX, REG_RAX);
                g.trap_if(X64CondX::Ne, TrapKind::Overflow);
            } else if bin == Bin::Mul {
                if signed {
                    g.alu(bin, REG_RAX, REG_RCX);
                } else {
                    g.mul_u(REG_RCX);
                }
                g.trap_if(X64CondX::O, TrapKind::Overflow);
            } else {
                g.alu(bin, REG_RAX, REG_RCX);
                g.trap_if(if signed { X64CondX::O } else { X64CondX::B }, TrapKind::Overflow);
            }
        }
        Bin::Div | Bin::Rem => {
            if signed {
                g.sx(w, REG_RAX);
                g.sx(w, REG_RCX);
            }
            x64_divide(g, sg, w, bin == Bin::Rem);
        }
        Bin::Shl | Bin::Shr => {
            g.mov_imm(REG_RDX, w.bits() as u64);
            g.cmp(REG_RCX, REG_RDX);
            g.trap_if(X64CondX::Ae, TrapKind::Overflow);
            if bin == Bin::Shr && signed {
                g.sx(w, REG_RAX);
                g.shift_cl(bin, Sg::S, REG_RAX);
            } else {
                g.shift_cl(bin, Sg::U, REG_RAX);
            }
        }
        Bin::And | Bin::Or | Bin::Xor => {
            g.alu(bin, REG_RAX, REG_RCX);
        }
    }
    g.zx(w, REG_RAX);
}

/// Wrapping `rax = rax op rcx`; shift counts are taken modulo the width. Division keeps the traps
/// because the semantics give it no value on those inputs.
fn x64_wrap_op(g: &mut Gen, bin: Bin, signed: bool, w: W) with Alloc + trap {
    let sg = if signed { Sg::S } else { Sg::U };
    match bin {
        Bin::Add | Bin::Sub | Bin::Mul | Bin::And | Bin::Or | Bin::Xor => {
            g.alu(bin, REG_RAX, REG_RCX);
        }
        Bin::Div | Bin::Rem => {
            if signed {
                g.sx(w, REG_RAX);
                g.sx(w, REG_RCX);
            }
            x64_divide(g, sg, w, bin == Bin::Rem);
        }
        Bin::Shl | Bin::Shr => {
            g.alu_imm(4u32, REG_RCX, (w.bits() - 1u32).cast_signed());
            if bin == Bin::Shr && signed {
                g.sx(w, REG_RAX);
                g.shift_cl(bin, Sg::S, REG_RAX);
            } else {
                g.shift_cl(bin, Sg::U, REG_RAX);
            }
        }
    }
    g.zx(w, REG_RAX);
}

/// Narrowing check of the value in `rax`, read as `sf`/`wf`, against the range of `st`/`wt`.
fn x64_narrow(g: &mut Gen, sf: Sg, wf: W, st: Sg, wt: W) with Alloc + trap {
    let max: u64 = match wt {
        W::W8 => if st == Sg::S { 0x7fu64 } else { 0xffu64 },
        W::W16 => if st == Sg::S { 0x7fffu64 } else { 0xffffu64 },
        W::W32 => if st == Sg::S { 0x7fff_ffffu64 } else { 0xffff_ffffu64 },
        W::W64 => if st == Sg::S { 0x7fff_ffff_ffff_ffffu64 } else { u64::MAX },
    };
    let mut done: Option<usize> = Option::None;
    if sf == Sg::S {
        g.sx(wf, REG_RAX);
        g.test(REG_RAX);
        let nonneg = g.jcc(X64CondX::Ns);
        if st == Sg::U {
            g.trap_always(TrapKind::Narrow);
        } else {
            g.mov(REG_RDX, REG_RAX);
            g.sx(wt, REG_RDX);
            g.cmp(REG_RDX, REG_RAX);
            g.trap_if(X64CondX::Ne, TrapKind::Narrow);
            done = Option::Some(g.jmp());
        }
        g.bind(nonneg);
    }
    g.mov_imm(REG_RCX, max);
    g.cmp(REG_RAX, REG_RCX);
    g.trap_if(X64CondX::A, TrapKind::Narrow);
    if let Option::Some(pos) = done {
        g.bind(pos);
    }
    g.zx(wt, REG_RAX);
}

/// Loads element of type `el` at `src` into the value storage `dst`.
fn x64_load_elem(g: &mut Gen, tys: &XTypes, src: Mem, el: u32, dst: Mem) with Alloc + trap {
    let s = tys.stride(el);
    if tys.is_scalar(el) && s < 8u64 {
        let w = if s == 1u64 { W::W8 } else if s == 2u64 { W::W16 } else { W::W32 };
        g.load_zx(w, REG_RAX, src);
        g.store(dst, REG_RAX);
    } else {
        g.copy_words(dst, src, tys.words(el));
    }
}

/// Stores operand `op` as an element of type `el` at `dst`, writing exactly the element's bytes.
fn x64_store_elem(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    dst: Mem,
    el: u32,
) -> Result<(), String> with Alloc + div + trap {
    let s = tys.stride(el);
    if tys.is_scalar(el) && s < 8u64 {
        let want = match tys.shape(el) {
            XShape::Word(w) => Want::Word(w),
            XShape::Bool => Want::Bool,
            _ => Want::Scalar,
        };
        x64_load_scalar(g, tys, cx, op, REG_RAX, want)?;
        let w = if s == 1u64 { W::W8 } else if s == 2u64 { W::W16 } else { W::W32 };
        g.store_w(w, dst, REG_RAX);
        return Result::Ok(());
    }
    x64_put(g, tys, ro, cx, op, dst, el)
}

/// Bounds-checks the index operand against `r9` and leaves the element address in `r8`.
fn x64_index_addr(
    g: &mut Gen,
    tys: &XTypes,
    cx: &FnCtx,
    idx: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    el: u32,
) -> Result<(), String> with Alloc + trap {
    x64_load_scalar(g, tys, cx, idx, REG_RDX, Want::Word(W::W64))?;
    g.cmp(REG_RDX, REG_R9);
    g.trap_if(X64CondX::Ae, TrapKind::Bounds);
    g.mov_imm(REG_RAX, tys.stride(el));
    g.alu(Bin::Mul, REG_RDX, REG_RAX);
    g.alu(Bin::Add, REG_R8, REG_RDX);
    Result::Ok(())
}

/// Compiles one instruction whose results start at slot `res0` and number `nres`.
pub fn x64_inst(
    g: &mut Gen,
    tys: &mut XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    core_out: &CoreElabOutput,
    sigs: &[FnSig],
    inst: &Inst<MirD<DefaultOracle, EmptyExts>>,
    res0: usize,
    nres: usize,
) -> Result<(), String> with Alloc + div + trap {
    let (op, args) = match inst {
        Inst::Call(callee, args) => {
            return x64_call(g, tys, ro, cx, core_out, sigs, *callee, args, res0, nres);
        }
        Inst::CallInd(_, _) => return x64_err("indirect calls are not supported"),
        Inst::Op(op, args) => (*op, args),
    };
    if let MirOpX::TokOp(_) = op {
        for k in 0usize..nres {
            if tys.words(cx.slot_ty[res0 + k]) != 0u64 {
                return x64_err("token operation producing a runtime value is not supported");
            }
        }
        return Result::Ok(());
    }
    let is_take = match op {
        MirOpX::Take(_) => true,
        _ => false,
    };
    if nres != 1usize && !(is_take && nres == 2usize) {
        return x64_err("operation has an unexpected number of results");
    }
    let dt = cx.slot_ty[res0];
    let dst = cx.mem(res0);
    let nargs = args.len();
    match op {
        MirOpX::Chk(bin, sg, w) => {
            if nargs != 2usize { return x64_err("malformed checked operation"); }
            let shift = bin == Bin::Shl || bin == Bin::Shr;
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Word(w))?;
            x64_load_scalar(g, tys, cx, &args[1usize], REG_RCX,
                if shift { Want::AnyWord } else { Want::Word(w) })?;
            x64_chk_op(g, bin, sg, w);
            g.store(dst, REG_RAX);
        }
        MirOpX::Wrap(bin, w, pk) => {
            if nargs != 2usize { return x64_err("malformed wrapping operation"); }
            let shift = bin == Bin::Shl || bin == Bin::Shr;
            let on_bool = tys.shape(dt) == XShape::Bool;
            let want = if on_bool { Want::Bool } else { Want::Word(w) };
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, want)?;
            x64_load_scalar(g, tys, cx, &args[1usize], REG_RCX,
                if shift { Want::AnyWord } else { want })?;
            x64_wrap_op(g, bin, pk.is_signed(), w);
            g.store(dst, REG_RAX);
        }
        MirOpX::Cmp(rel, sg, w) => {
            if nargs != 2usize { return x64_err("malformed comparison"); }
            let ca = x64_class(tys, cx, &args[0usize]);
            let cb = x64_class(tys, cx, &args[1usize]);
            let ordered = rel == CmpRel::Lt || rel == CmpRel::Le;
            if ordered {
                x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Word(w))?;
                x64_load_scalar(g, tys, cx, &args[1usize], REG_RCX, Want::Word(w))?;
                if sg == Sg::S {
                    g.sx(w, REG_RAX);
                    g.sx(w, REG_RCX);
                }
            } else {
                if !(ca == cb || (x64_is_word_class(ca) && x64_is_word_class(cb))) {
                    return x64_err("equality between values of different scalar types");
                }
                x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Scalar)?;
                x64_load_scalar(g, tys, cx, &args[1usize], REG_RCX, Want::Scalar)?;
            }
            g.cmp(REG_RAX, REG_RCX);
            let signed = sg == Sg::S;
            let cond = match rel {
                CmpRel::Eq => X64CondX::E,
                CmpRel::Ne => X64CondX::Ne,
                CmpRel::Lt => if signed { X64CondX::L } else { X64CondX::B },
                CmpRel::Le => if signed { X64CondX::Le } else { X64CondX::Be },
            };
            g.set_bool(cond, REG_RAX);
            g.store(dst, REG_RAX);
        }
        MirOpX::Widen(sg, wf, wt) => {
            if nargs != 1usize { return x64_err("malformed widening"); }
            let from_bool = x64_class(tys, cx, &args[0usize]) == XShape::Bool && wf == W::W8;
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX,
                if from_bool { Want::Bool } else { Want::Word(wf) })?;
            if sg == Sg::S {
                g.sx(wf, REG_RAX);
            }
            g.zx(wt, REG_RAX);
            g.store(dst, REG_RAX);
        }
        MirOpX::Trunc(wf, wt) => {
            if nargs != 1usize { return x64_err("malformed truncation"); }
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Word(wf))?;
            g.zx(wt, REG_RAX);
            g.store(dst, REG_RAX);
        }
        MirOpX::Narrow(sf, wf, st, wt) => {
            if nargs != 1usize { return x64_err("malformed narrowing"); }
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Word(wf))?;
            x64_narrow(g, sf, wf, st, wt);
            g.store(dst, REG_RAX);
        }
        MirOpX::Not(w) => {
            if nargs != 1usize { return x64_err("malformed complement"); }
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Word(w))?;
            g.alu_imm(6u32, REG_RAX, 0i32 - 1i32);
            g.zx(w, REG_RAX);
            g.store(dst, REG_RAX);
        }
        MirOpX::BNot => {
            if nargs != 1usize { return x64_err("malformed boolean negation"); }
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Bool)?;
            g.alu_imm(6u32, REG_RAX, 1i32);
            g.store(dst, REG_RAX);
        }
        MirOpX::Select => {
            if nargs != 3usize { return x64_err("malformed select"); }
            x64_load_scalar(g, tys, cx, &args[0usize], REG_RAX, Want::Bool)?;
            g.test(REG_RAX);
            let other = g.jcc(X64CondX::E);
            x64_put(g, tys, ro, cx, &args[1usize], dst, dt)?;
            let end = g.jmp();
            g.bind(other);
            x64_put(g, tys, ro, cx, &args[2usize], dst, dt)?;
            g.bind(end);
        }
        MirOpX::Make(_, discr) => match tys.shape(dt) {
            XShape::Arr(el, n) => {
                if nargs as u64 != n { return x64_err("array literal with the wrong element count"); }
                let s = tys.stride(el);
                for i in 0usize..nargs {
                    x64_store_elem(g, tys, ro, cx, &args[i], dst.at(s * (i as u64)), el)?;
                }
            }
            XShape::Agg => {
                let nf = tys.tys[dt as usize].fields.len();
                if nargs > nf { return x64_err("aggregate with too many fields"); }
                g.zero_words(dst, tys.words(dt));
                if nargs == 0usize && discr > 0u64 && tys.words(dt) > 0u64 {
                    g.mov_imm(REG_RAX, discr);
                    g.store(dst, REG_RAX);
                }
                let mut off: u64 = 0u64;
                for i in 0usize..nargs {
                    let ft = tys.tys[dt as usize].fields[i];
                    let in_enum = tys.tys[dt as usize].is_enum;
                    x64_put_field(g, tys, ro, cx, &args[i], dst.at(off * 8u64), ft, in_enum)?;
                    off += tys.slot_words(ft);
                }
            }
            XShape::Zero => {
                for i in 0usize..nargs {
                    x64_put(g, tys, ro, cx, &args[i], dst, dt)?;
                }
            }
            _ => return x64_err("`make` of a type that is not an array or aggregate"),
        },
        MirOpX::Get(i) | MirOpX::Take(i) => {
            if nargs != 1usize { return x64_err("malformed projection"); }
            let Option::Some(s) = cx.slot(&args[0usize]) else {
                return x64_err("projection from a literal");
            };
            let at = cx.slot_ty[s];
            let k = i as usize;
            match tys.shape(at) {
                XShape::Agg => {
                    if k >= tys.tys[at as usize].fields.len() {
                        return x64_err("projection of a missing field");
                    }
                    let ft = tys.tys[at as usize].fields[k];
                    let src = cx.mem(s).at(tys.field_off(at, k) * 8u64);
                    if dt == ft {
                        g.copy_words(dst, src, tys.words(dt));
                    } else if tys.words(dt) > tys.slot_words(ft) {
                        return x64_err("projection is larger than its field");
                    } else if tys.is_scalar(dt) {
                        // Enum payload read through a union field: keep the slot canonical.
                        g.load(REG_RAX, src);
                        match tys.shape(dt) {
                            XShape::Word(w) => g.zx(w, REG_RAX),
                            XShape::Bool => g.alu_imm(4u32, REG_RAX, 1i32),
                            _ => {}
                        }
                        g.store(dst, REG_RAX);
                    } else {
                        g.copy_words(dst, src, tys.words(dt));
                    }
                }
                XShape::Arr(el, n) => {
                    if (i as u64) >= n || dt != el { return x64_err("bad constant array projection"); }
                    x64_load_elem(g, tys, cx.mem(s).at((i as u64) * tys.stride(el)), el, dst);
                }
                _ => return x64_err("projection from a type that is not an aggregate or array"),
            }
            if nres == 2usize {
                x64_put(g, tys, ro, cx, &args[0usize], cx.mem(res0 + 1usize), cx.slot_ty[res0 + 1usize])?;
            }
        }
        MirOpX::Tag => {
            if nargs != 1usize { return x64_err("malformed tag read"); }
            let Option::Some(s) = cx.slot(&args[0usize]) else {
                return x64_err("tag of a literal");
            };
            let at = cx.slot_ty[s];
            if tys.shape(at) != XShape::Agg || tys.words(at) == 0u64 {
                return x64_err("`match` on a value that is not an enum (literal patterns) is not supported");
            }
            // Every enum starts with its `u64` discriminant.
            if tys.tys[at as usize].fields.len() == 0usize || tys.shape(tys.tys[at as usize].fields[0usize]) != XShape::Word(W::W64) {
                return x64_err("`match` or `==` on a struct or tuple is not supported (Core0 elaboration reads it as an enum tag)");
            }
            g.load(REG_RAX, cx.mem(s));
            g.store(dst, REG_RAX);
        }
        MirOpX::SetField(i) => {
            if nargs != 2usize || tys.shape(dt) != XShape::Agg {
                return x64_err("malformed field update");
            }
            let k = i as usize;
            if k >= tys.tys[dt as usize].fields.len() { return x64_err("update of a missing field"); }
            let ft = tys.tys[dt as usize].fields[k];
            let at = dst.at(tys.field_off(dt, k) * 8u64);
            x64_put(g, tys, ro, cx, &args[0usize], dst, dt)?;
            g.zero_words(at, tys.slot_words(ft));
            x64_put_field(g, tys, ro, cx, &args[1usize], at, ft, false)?;
        }
        MirOpX::ArrSplat(n) => {
            let XShape::Arr(el, m) = tys.shape(dt) else { return x64_err("splat of a non-array"); };
            if nargs != 1usize || m != (n as u64) { return x64_err("malformed splat"); }
            let s = tys.stride(el);
            if m > 0u64 {
                x64_store_elem(g, tys, ro, cx, &args[0usize], dst, el)?;
            }
            if m > 1u64 && s > 0u64 {
                // Forward `rep movsb` over an overlapping range repeats the first element.
                g.lea(REG_RSI, dst);
                g.lea(REG_RDI, dst.at(s));
                g.mov_imm(REG_RCX, (m - 1u64) * s);
                g.rep_movsb();
            }
        }
        MirOpX::Index | MirOpX::IndexU => {
            if nargs != 2usize { return x64_err("malformed index"); }
            let (el, _) = x64_elems(g, tys, cx, &args[0usize], REG_R8, REG_R9)?;
            if dt != el { return x64_err("element type mismatch in index"); }
            x64_index_addr(g, tys, cx, &args[1usize], el)?;
            x64_load_elem(g, tys, Mem { base: REG_R8, disp: 0i32 }, el, dst);
        }
        MirOpX::Update | MirOpX::UpdateU => {
            if nargs != 3usize { return x64_err("malformed element update"); }
            let Option::Some(s) = cx.slot(&args[0usize]) else {
                return x64_err("update of a literal array");
            };
            let at = cx.slot_ty[s];
            if dt != at { return x64_err("element update changes the array type"); }
            match tys.shape(at) {
                XShape::Arr(el, n) => {
                    x64_put(g, tys, ro, cx, &args[0usize], dst, dt)?;
                    g.lea(REG_R8, dst);
                    g.mov_imm(REG_R9, n);
                    x64_index_addr(g, tys, cx, &args[1usize], el)?;
                    x64_store_elem(g, tys, ro, cx, &args[2usize], Mem { base: REG_R8, disp: 0i32 }, el)?;
                }
                XShape::Slice(el) => {
                    // Written in place, which is only faithful for an exclusive `&mut` borrow.
                    if !cx.mut_der[s] {
                        return x64_err("element update through a slice not borrowed `&mut` by this function");
                    }
                    if let Option::Some(v) = cx.slot(&args[2usize]) {
                        // An array stored as something else is turned into a pointer to it.
                        let array = match tys.shape(cx.slot_ty[v]) {
                            XShape::Arr(_, _) => cx.slot_ty[v] != el,
                            _ => false,
                        };
                        if tys.has_ref(el) && (cx.frame_ref[v] || array) {
                            return x64_err("stores a pointer into its own frame through a slice");
                        }
                    }
                    g.load(REG_R8, cx.mem(s));
                    g.load(REG_R9, cx.mem(s).at(8u64));
                    x64_index_addr(g, tys, cx, &args[1usize], el)?;
                    x64_store_elem(g, tys, ro, cx, &args[2usize], Mem { base: REG_R8, disp: 0i32 }, el)?;
                    g.copy_words(dst, cx.mem(s), 2u64);
                }
                _ => return x64_err("element update of a type that is not an array or slice"),
            }
        }
        MirOpX::Len => {
            if nargs != 1usize { return x64_err("malformed length"); }
            let Option::Some(s) = cx.slot(&args[0usize]) else {
                return x64_err("literal array operand");
            };
            match tys.shape(cx.slot_ty[s]) {
                XShape::Arr(_, n) => g.mov_imm(REG_RAX, n),
                XShape::Slice(_) => g.load(REG_RAX, cx.mem(s).at(8u64)),
                _ => return x64_err("operand is not an array or slice"),
            }
            g.store(dst, REG_RAX);
        }
        MirOpX::SubSlice => {
            if nargs != 3usize { return x64_err("malformed sub-slice"); }
            let (el, _) = x64_elems(g, tys, cx, &args[0usize], REG_R8, REG_R9)?;
            if tys.shape(dt) != XShape::Slice(el) { return x64_err("sub-slice of the wrong type"); }
            x64_load_scalar(g, tys, cx, &args[1usize], REG_RDX, Want::Word(W::W64))?;
            x64_load_scalar(g, tys, cx, &args[2usize], REG_RAX, Want::Word(W::W64))?;
            g.cmp(REG_RDX, REG_RAX);
            g.trap_if(X64CondX::A, TrapKind::Bounds);
            g.cmp(REG_RAX, REG_R9);
            g.trap_if(X64CondX::A, TrapKind::Bounds);
            g.alu(Bin::Sub, REG_RAX, REG_RDX);
            g.mov_imm(REG_RCX, tys.stride(el));
            g.alu(Bin::Mul, REG_RDX, REG_RCX);
            g.alu(Bin::Add, REG_R8, REG_RDX);
            g.store(dst, REG_R8);
            g.store(dst.at(8u64), REG_RAX);
        }
        MirOpX::Load(_) => return x64_err("unsupported operation: raw pointer load"),
        MirOpX::Store(_) => return x64_err("unsupported operation: raw pointer store"),
        MirOpX::PtrAdd(_) => return x64_err("unsupported operation: pointer arithmetic"),
        MirOpX::SliceOf(_) => return x64_err("unsupported operation: slice_of"),
        MirOpX::FnRef(_) => return x64_err("unsupported operation: function value"),
        MirOpX::Ext(_) => return x64_err("unsupported operation: userland extension op"),
        MirOpX::TokOp(_) => return x64_err("unsupported operation: token operation"),
    }
    Result::Ok(())
}

fn x64_call(
    g: &mut Gen,
    tys: &mut XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    core_out: &CoreElabOutput,
    sigs: &[FnSig],
    callee: Callee,
    args: &Vec<Opnd<MirD<DefaultOracle, EmptyExts>>>,
    res0: usize,
    nres: usize,
) -> Result<(), String> with Alloc + div + trap {
    let cfid = match callee {
        Callee::Direct(f) => f,
        Callee::Extern(eid) => {
            let mut m = String::from_str("call to an external function is not supported: ");
            let name = x64_extern_name(core_out, g.fid, eid);
            m.push_str(name.as_str());
            return Result::Err(m);
        }
    };
    let Option::Some(ci) = x64_find_sig(sigs, cfid) else {
        return x64_err("call to a function that was not compiled");
    };
    if args.len() != sigs[ci].params.len() || nres > sigs[ci].rets.len() {
        return x64_err("call does not match the callee's signature");
    }
    if sigs[ci].reg_abi {
        return x64_call_regs(g, tys, ro, cx, &sigs[ci], ci, args, res0, nres);
    }
    let mut off: u64 = 0u64;
    for ai in 0usize..args.len() {
        let pt = sigs[ci].params[ai];
        let dst = x64_out_arg(off);
        let mut done = false;
        if let XShape::Slice(el) = tys.shape(pt) {
            let mut is_mut = false;
            for m in 0usize..sigs[ci].mut_params.len() {
                if sigs[ci].mut_params[m] == ai { is_mut = true; }
            }
            if is_mut {
                let Option::Some(s) = cx.slot(&args[ai]) else {
                    return x64_err("`&mut` slice argument is a literal");
                };
                match tys.shape(cx.slot_ty[s]) {
                    XShape::Arr(el2, n) => {
                        // The callee writes through the pointer; give it a private copy.
                        if el2 != el { return x64_err("`&mut` argument element type mismatch"); }
                        let words = tys.words(cx.slot_ty[s]);
                        let tmp = g.alloc(words);
                        g.copy_words(tmp, cx.mem(s), words);
                        g.lea(REG_RAX, tmp);
                        g.store(dst, REG_RAX);
                        g.mov_imm(REG_RAX, n);
                        g.store(dst.at(8u64), REG_RAX);
                        done = true;
                    }
                    _ => {
                        if !cx.mut_der[s] {
                            return x64_err("`&mut` slice argument not borrowed `&mut` by this function");
                        }
                    }
                }
            }
        }
        if !done {
            x64_put(g, tys, ro, cx, &args[ai], dst, pt)?;
        }
        off += tys.words(pt);
    }
    if off > g.out_words {
        g.out_words = off;
    }
    let mut rwords: u64 = 0u64;
    for k in 0usize..sigs[ci].rets.len() {
        rwords += tys.words(sigs[ci].rets[k]);
    }
    let rbuf = g.alloc(rwords);
    g.lea(REG_RDI, rbuf);
    g.call_fix_here(ci);
    let mut roff: u64 = 0u64;
    for k in 0usize..sigs[ci].rets.len() {
        let rt = sigs[ci].rets[k];
        if k < nres {
            x64_convert(g, tys, rbuf.at(roff * 8u64), rt, cx.mem(res0 + k), cx.slot_ty[res0 + k])?;
        } else if tys.words(rt) != 0u64 {
            return x64_err("call drops a result");
        }
        roff += tys.words(rt);
    }
    Result::Ok(())
}

/// A call to a register-ABI function, `sigs[ci]`.
fn x64_call_regs(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    sig: &FnSig,
    ci: usize,
    args: &Vec<Opnd<MirD<DefaultOracle, EmptyExts>>>,
    res0: usize,
    nres: usize,
) -> Result<(), String> with Alloc + div + trap {
    let mut srcs: Vec<X64Src> = Vec::with_capacity(args.len());
    let mut ts: Vec<u32> = Vec::with_capacity(args.len());
    for ai in 0usize..args.len() {
        let pt = sig.params[ai];
        let (src, _) = x64_word_src(g, tys, ro, cx, &args[ai], pt)?;
        srcs.push(src);
        ts.push(pt);
    }
    x64_load_words(g, tys, &srcs, &ts);
    g.call_fix_here(ci);
    let rt = sig.rets[0usize];
    if nres == 0usize {
        if tys.words(rt) != 0u64 {
            return x64_err("call drops a result");
        }
        return Result::Ok(());
    }
    if cx.slot_ty[res0] != rt {
        return x64_err("value does not have the type its destination requires");
    }
    if tys.words(rt) != 0u64 {
        g.store(cx.mem(res0), REG_RAX);
    }
    Result::Ok(())
}

/// A slice of a loop-carried array passed around its own loop would point into a slot that the edge
/// itself overwrites.
fn x64_self_alias(
    tys: &XTypes,
    cx: &FnCtx,
    tb: usize,
    e: &Edge<MirD<DefaultOracle, EmptyExts>>,
) -> bool with trap {
    if tb != cx.cur {
        return false;
    }
    let np = cx.blk_np[tb];
    let base = cx.blk_base[tb];
    for i in 0usize..np {
        if let Option::Some(s) = cx.slot(&e.args[i]) {
            if let XShape::Arr(_, _) = tys.shape(cx.slot_ty[s]) {
                if s >= base && s < base + np && cx.slot_ty[s] != cx.slot_ty[base + i] {
                    return true;
                }
            }
        }
    }
    false
}

/// Parameter moves along `e`, without the jump.
fn x64_edge(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    tb: usize,
    e: &Edge<MirD<DefaultOracle, EmptyExts>>,
) -> Result<(), String> with Alloc + div + trap {
    let np = cx.blk_np[tb];
    if e.args.len() != np {
        return x64_err("edge argument count does not match the block");
    }
    if x64_self_alias(tys, cx, tb, e) {
        return x64_err("slice of a loop-carried array carried around its own loop");
    }
    let base = cx.blk_base[tb];
    if x64_reg_entry(tys, cx, tb) {
        let mut srcs: Vec<X64Src> = Vec::with_capacity(np);
        let mut ts: Vec<u32> = Vec::with_capacity(np);
        for i in 0usize..np {
            let pt = cx.slot_ty[base + i];
            let (src, formed) = x64_word_src(g, tys, ro, cx, &e.args[i], pt)?;
            if formed {
                g.edge_converts = true;
            }
            srcs.push(src);
            ts.push(pt);
        }
        x64_load_words(g, tys, &srcs, &ts);
        return Result::Ok(());
    }
    x64_move_params(g, tys, ro, cx, tb, e)
}

/// The moves of `e` into the slots of the parameters of block `tb`, as one parallel assignment: an
/// argument may sit in a parameter's slot. Moves are ordered so that no slot is written while a
/// later move still reads it; what cannot be ordered goes through a staging area.
fn x64_move_params(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    tb: usize,
    e: &Edge<MirD<DefaultOracle, EmptyExts>>,
) -> Result<(), String> with Alloc + div + trap {
    let base = cx.blk_base[tb];
    // Parameters still to be written. An argument already in its parameter's slot needs no move.
    let mut pending: Vec<usize> = Vec::new();
    // Some argument is read through a pointer, which may point into any parameter's slot.
    let mut derefs = false;
    for i in 0usize..cx.blk_np[tb] {
        let p = base + i;
        if let Option::Some(s) = cx.slot(&e.args[i]) {
            if cx.slot_disp[s] == cx.slot_disp[p] && cx.slot_ty[s] == cx.slot_ty[p] {
                continue;
            }
            if let XShape::Slice(_) = tys.shape(cx.slot_ty[s]) {
                if let XShape::Arr(_, _) = tys.shape(cx.slot_ty[p]) {
                    derefs = true;
                }
            }
        }
        pending.push(i);
    }
    // Emit, one at a time, a move whose slot no other pending move reads.
    let mut k: usize = 0usize;
    while !derefs && k < pending.len() {
        let i = pending[k];
        let dst = cx.slot_disp[base + i];
        let mut read = false;
        for o in 0usize..pending.len() {
            if o != k {
                if let Option::Some(s) = cx.slot(&e.args[pending[o]]) {
                    read = read || cx.slot_disp[s] == dst;
                }
            }
        }
        if read {
            k += 1usize;
        } else {
            x64_put(g, tys, ro, cx, &e.args[i], cx.mem(base + i), cx.slot_ty[base + i])?;
            let _ = pending.swap_remove(k);
            k = 0usize;
        }
    }
    // The rest form cycles: read them all, then write them all.
    let mut total: u64 = 0u64;
    for k in 0usize..pending.len() {
        total += tys.words(cx.slot_ty[base + pending[k]]);
    }
    let stage = g.stage(total);
    let mut off: u64 = 0u64;
    for k in 0usize..pending.len() {
        let pt = cx.slot_ty[base + pending[k]];
        x64_put(g, tys, ro, cx, &e.args[pending[k]], stage.at(off * 8u64), pt)?;
        off += tys.words(pt);
    }
    off = 0u64;
    for k in 0usize..pending.len() {
        let words = tys.words(cx.slot_ty[base + pending[k]]);
        g.copy_words(cx.mem(base + pending[k]), stage.at(off * 8u64), words);
        off += words;
    }
    Result::Ok(())
}

/// Edge moves followed by the jump to the target block.
fn x64_goto(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    blk_ids: &[u32],
    e: &Edge<MirD<DefaultOracle, EmptyExts>>,
) -> Result<(), String> with Alloc + div + trap {
    let Option::Some(tb) = x64_dense(blk_ids, e.to) else {
        return x64_err("edge to a missing block");
    };
    x64_edge(g, tys, ro, cx, tb, e)?;
    let pos = g.jmp();
    g.jmp_fix.push((pos, tb));
    Result::Ok(())
}

pub fn x64_term(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    sig: &FnSig,
    sret: Mem,
    blk_ids: &[u32],
    term: &Term<MirD<DefaultOracle, EmptyExts>>,
) -> Result<(), String> with Alloc + div + trap {
    match term {
        Term::Jump(e) => x64_goto(g, tys, ro, cx, blk_ids, e),
        Term::Branch(cond, t, f) => {
            x64_load_scalar(g, tys, cx, cond, REG_RAX, Want::Bool)?;
            g.test(REG_RAX);
            let other = g.jcc(X64CondX::E);
            x64_goto(g, tys, ro, cx, blk_ids, t)?;
            g.bind(other);
            x64_goto(g, tys, ro, cx, blk_ids, f)
        }
        Term::Switch(scrut, cases, def) => {
            let c = x64_class(tys, cx, scrut);
            if !(c == XShape::Bool || x64_is_word_class(c)) {
                return x64_err("switch on a value that is not a word or boolean");
            }
            x64_load_scalar(g, tys, cx, scrut, REG_RAX, Want::Scalar)?;
            for i in 0usize..cases.entries.len() {
                g.mov_imm(REG_RCX, cases.entries[i].0);
                g.cmp(REG_RAX, REG_RCX);
                let next = g.jcc(X64CondX::Ne);
                x64_goto(g, tys, ro, cx, blk_ids, &cases.entries[i].1)?;
                g.bind(next);
            }
            x64_goto(g, tys, ro, cx, blk_ids, def)
        }
        Term::Return(vals) => {
            if vals.len() > sig.rets.len() {
                return x64_err("return with too many values");
            }
            if sig.reg_abi {
                x64_return_reg(g, tys, ro, cx, sig, vals)?;
            } else {
                g.load(REG_R9, sret);
                let mut off: u64 = 0u64;
                for i in 0usize..sig.rets.len() {
                    let rt = sig.rets[i];
                    if i < vals.len() {
                        x64_check_escape(tys, cx, &vals[i], rt)?;
                        x64_put(g, tys, ro, cx, &vals[i], Mem { base: REG_R9, disp: 0i32 }.at(off * 8u64), rt)?;
                    } else if tys.words(rt) != 0u64 {
                        return x64_err("return is missing a value");
                    }
                    off += tys.words(rt);
                }
            }
            g.frame_ret();
            Result::Ok(())
        }
        Term::Trap(code) => {
            g.cur_site = Option::Some(code.site);
            g.trap_always(code.kind);
            Result::Ok(())
        }
        Term::TailCall(_, _) => x64_err("tail calls are not supported"),
    }
}

/// Rejects returning, as type `rt`, a value that points into the frame.
fn x64_check_escape(
    tys: &XTypes,
    cx: &FnCtx,
    val: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    rt: u32,
) -> Result<(), String> with Alloc + trap {
    if let Option::Some(s) = cx.slot(val) {
        if tys.has_ref(rt) {
            let array = match tys.shape(cx.slot_ty[s]) {
                XShape::Arr(_, _) => cx.slot_ty[s] != rt,
                _ => false,
            };
            if cx.frame_ref[s] || array {
                return x64_err("would return a pointer into its own stack frame");
            }
        }
    }
    Result::Ok(())
}

/// Loads the result of a register-ABI function into `rax`.
fn x64_return_reg(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    sig: &FnSig,
    vals: &Vec<Opnd<MirD<DefaultOracle, EmptyExts>>>,
) -> Result<(), String> with Alloc + div + trap {
    let rt = sig.rets[0usize];
    if vals.len() == 0usize {
        if tys.words(rt) != 0u64 {
            return x64_err("return is missing a value");
        }
        return Result::Ok(());
    }
    x64_check_escape(tys, cx, &vals[0usize], rt)?;
    let (src, _) = x64_word_src(g, tys, ro, cx, &vals[0usize], rt)?;
    match src {
        X64Src::Empty => {}
        X64Src::Imm(n) => g.mov_imm(REG_RAX, n),
        X64Src::Slot(m) => g.load(REG_RAX, m),
    }
    Result::Ok(())
}
