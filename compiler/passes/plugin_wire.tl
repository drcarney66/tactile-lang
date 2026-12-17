//! Generic binary wire codec and native MIR simulation witness verifier for dynamic `[pipeline]`
//! pass execution (`compiler/passes/plugin_wire.tl`).

pub use crate::obj::macho::{ExtraSection, ExtraSectionReloc};
use derive::copy::derive;
use door::types::Diagnostic;
use ir::dialect::{
    Bin, BitSet, CmpRel, DefaultOracle, ExtRef, ExternId, FunId, OpKey, PrimKey, Pt, Radix, Sg,
    TokPrim, TrapCode, Tree, W,
};
use ir::fun::{Block, Callee, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::PassErr;
use ir::witness::{CallMap, FactUse, HeadMap, Loc, Placement, Rule, SimWitness, SymOp, SymPat, WalkEntry};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, i64, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::trap::TrapKind;
use machine::mir::dialect::{MirD, MirFunSpecX, MirOpX, MirRegTyX, MirValX};
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Canonical concrete MIR dialect over `DefaultOracle` and `EmptyExts`.
pub type StdMirD = MirD<DefaultOracle, EmptyExts>;

// ---- Generic Post-RA Frame Layout Metadata & Userland Trait -----------------------------------------

/// One local stack slot live at a call site (`fp + fp_offset`).
#[derive(Clone, Eq)]
pub struct LiveSlotInfo {
    pub fp_offset: i32,
    pub size_bytes: u32,
    pub type_path: String,
}

impl Drop for LiveSlotInfo {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LiveSlotInfo { fp_offset: _, size_bytes: _, type_path } = self;
        let _ = type_path;
    }
}

/// One `bl` call site inside a lowered function.
#[derive(Clone, Eq)]
pub struct CallSiteFrameInfo {
    pub ret_pc_off: u32,
    pub frame_bytes: u32,
    pub saved_fp_lr_off: i32,
    pub callee_save_offs: Vec<i32>,
    pub live_slots: Vec<LiveSlotInfo>,
}

impl Drop for CallSiteFrameInfo {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CallSiteFrameInfo { ret_pc_off: _, frame_bytes: _, saved_fp_lr_off: _, callee_save_offs, live_slots } = self;
        let _ = (callee_save_offs, live_slots);
    }
}

/// Post-RA frame layout summary for one emitted function.
#[derive(Clone, Eq)]
pub struct FunFrameLayout {
    pub sym_name: String,
    pub fn_path: String,
    pub code_bytes: u32,
    pub frame_bytes: u32,
    pub call_sites: Vec<CallSiteFrameInfo>,
}

impl Drop for FunFrameLayout {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FunFrameLayout { sym_name, fn_path, code_bytes: _, frame_bytes: _, call_sites } = self;
        let _ = (sym_name, fn_path, call_sites);
    }
}

/// Generic userland post-RA pass trait inspecting lowered frame layouts and producing
/// custom read-only object sections (`[pipeline] post_ra = [...]`).
pub trait PostRaPass {
    fn run_post_ra(
        &self,
        layouts: &[FunFrameLayout],
    ) -> Result<Vec<ExtraSection>, String> with Alloc;
}

// ---- Low-Level Little-Endian Wire Primitives --------------------------------------------------------

struct WireReader { pos: usize }

fn wire_err(msg: &str) -> String with Alloc { String::from_str(msg) }
fn push_u8(out: &mut Vec<u8>, v: u8) with Alloc { out.push(v); }

fn push_u16_le(out: &mut Vec<u8>, v: u16) with Alloc {
    out.push(u8::truncate(v));
    out.push(u8::truncate(v >> 8u32));
}

fn push_u32_le(out: &mut Vec<u8>, v: u32) with Alloc {
    out.push(u8::truncate(v));
    out.push(u8::truncate(v >> 8u32));
    out.push(u8::truncate(v >> 16u32));
    out.push(u8::truncate(v >> 24u32));
}

fn push_u64_le(out: &mut Vec<u8>, v: u64) with Alloc {
    push_u32_le(out, u32::truncate(v));
    push_u32_le(out, u32::truncate(v >> 32u32));
}

fn push_i32_le(out: &mut Vec<u8>, v: i32) with Alloc { push_u32_le(out, v.cast_unsigned()); }
fn push_i64_le(out: &mut Vec<u8>, v: i64) with Alloc { push_u64_le(out, v.cast_unsigned()); }

fn push_bytes(out: &mut Vec<u8>, bs: &[u8]) with Alloc {
    push_u32_le(out, u32::truncate(bs.len()));
    for i in 0usize..bs.len() { out.push(bs[i]); }
}

fn push_str(out: &mut Vec<u8>, s: &str) with Alloc { push_bytes(out, s.as_bytes()); }

impl WireReader {
    fn new() -> WireReader { WireReader { pos: 0usize } }

    fn take(&mut self, bs: &[u8], n: usize) -> Result<usize, String> with Alloc {
        if self.pos > bs.len() || bs.len() - self.pos < n {
            return Result::Err(wire_err("wire-eof"));
        }
        let start = self.pos;
        self.pos += n;
        Result::Ok(start)
    }

    fn read_u8(&mut self, bs: &[u8]) -> Result<u8, String> with Alloc {
        let off = self.take(bs, 1usize)?;
        Result::Ok(bs[off])
    }

    fn read_u16(&mut self, bs: &[u8]) -> Result<u16, String> with Alloc {
        let off = self.take(bs, 2usize)?;
        Result::Ok((bs[off] as u16) | ((bs[off + 1usize] as u16) << 8u32))
    }

    fn read_u32(&mut self, bs: &[u8]) -> Result<u32, String> with Alloc {
        let off = self.take(bs, 4usize)?;
        Result::Ok(
            (bs[off] as u32)
                | ((bs[off + 1usize] as u32) << 8u32)
                | ((bs[off + 2usize] as u32) << 16u32)
                | ((bs[off + 3usize] as u32) << 24u32),
        )
    }

    fn read_u64(&mut self, bs: &[u8]) -> Result<u64, String> with Alloc {
        let lo = self.read_u32(bs)? as u64;
        let hi = self.read_u32(bs)? as u64;
        Result::Ok(lo | (hi << 32u32))
    }

    fn read_i32(&mut self, bs: &[u8]) -> Result<i32, String> with Alloc { Result::Ok(self.read_u32(bs)?.cast_signed()) }
    fn read_i64(&mut self, bs: &[u8]) -> Result<i64, String> with Alloc { Result::Ok(self.read_u64(bs)?.cast_signed()) }

    fn read_bytes(&mut self, bs: &[u8]) -> Result<Vec<u8>, String> with Alloc {
        let len = self.read_u32(bs)? as usize;
        let off = self.take(bs, len)?;
        let mut out: Vec<u8> = Vec::with_capacity(len);
        for i in 0usize..len { out.push(bs[off + i]); }
        Result::Ok(out)
    }

    fn read_string(&mut self, bs: &[u8]) -> Result<String, String> with Alloc {
        let raw = self.read_bytes(bs)?;
        match String::from_utf8(raw) {
            Result::Ok(s) => Result::Ok(s),
            Result::Err(e) => { let _ = e; Result::Err(wire_err("wire-invalid-utf8")) }
        }
    }
}

// ---- MIR Scalar, Value, Op, Inst, Term & FunArena Wire Codec ----------------------------------------

fn enc_w(w: W) -> u8 { match w { W::W8 => 0u8, W::W16 => 1u8, W::W32 => 2u8, W::W64 => 3u8 } }
fn dec_w(r: &mut WireReader, bs: &[u8]) -> Result<W, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(W::W8), 1u8 => Result::Ok(W::W16),
        2u8 => Result::Ok(W::W32), 3u8 => Result::Ok(W::W64),
        _ => Result::Err(wire_err("wire-bad-w")),
    }
}

fn enc_sg(s: Sg) -> u8 { match s { Sg::U => 0u8, Sg::S => 1u8 } }
fn dec_sg(r: &mut WireReader, bs: &[u8]) -> Result<Sg, String> with Alloc {
    match r.read_u8(bs)? { 0u8 => Result::Ok(Sg::U), 1u8 => Result::Ok(Sg::S), _ => Result::Err(wire_err("wire-bad-sg")) }
}

fn enc_bin(b: Bin) -> u8 {
    match b {
        Bin::Add => 0u8, Bin::Sub => 1u8, Bin::Mul => 2u8, Bin::Div => 3u8, Bin::Rem => 4u8,
        Bin::And => 5u8, Bin::Or => 6u8, Bin::Xor => 7u8, Bin::Shl => 8u8, Bin::Shr => 9u8,
    }
}
fn dec_bin(r: &mut WireReader, bs: &[u8]) -> Result<Bin, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(Bin::Add), 1u8 => Result::Ok(Bin::Sub), 2u8 => Result::Ok(Bin::Mul),
        3u8 => Result::Ok(Bin::Div), 4u8 => Result::Ok(Bin::Rem), 5u8 => Result::Ok(Bin::And),
        6u8 => Result::Ok(Bin::Or), 7u8 => Result::Ok(Bin::Xor), 8u8 => Result::Ok(Bin::Shl),
        9u8 => Result::Ok(Bin::Shr), _ => Result::Err(wire_err("wire-bad-bin")),
    }
}

fn enc_cmp(c: CmpRel) -> u8 { match c { CmpRel::Eq => 0u8, CmpRel::Ne => 1u8, CmpRel::Lt => 2u8, CmpRel::Le => 3u8 } }
fn dec_cmp(r: &mut WireReader, bs: &[u8]) -> Result<CmpRel, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(CmpRel::Eq), 1u8 => Result::Ok(CmpRel::Ne),
        2u8 => Result::Ok(CmpRel::Lt), 3u8 => Result::Ok(CmpRel::Le),
        _ => Result::Err(wire_err("wire-bad-cmp")),
    }
}

fn enc_tok_prim(out: &mut Vec<u8>, tp: TokPrim) with Alloc {
    match tp {
        TokPrim::Split(k) => { push_u8(out, 0u8); push_u64_le(out, k); }
        TokPrim::Join => push_u8(out, 1u8),
        TokPrim::Take(i) => { push_u8(out, 2u8); push_u64_le(out, i); }
        TokPrim::PutElem(i) => { push_u8(out, 3u8); push_u64_le(out, i); }
        TokPrim::Freeze => push_u8(out, 4u8),
        TokPrim::Thaw => push_u8(out, 5u8),
    }
}
fn dec_tok_prim(r: &mut WireReader, bs: &[u8]) -> Result<TokPrim, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(TokPrim::Split(r.read_u64(bs)?)), 1u8 => Result::Ok(TokPrim::Join),
        2u8 => Result::Ok(TokPrim::Take(r.read_u64(bs)?)), 3u8 => Result::Ok(TokPrim::PutElem(r.read_u64(bs)?)),
        4u8 => Result::Ok(TokPrim::Freeze), 5u8 => Result::Ok(TokPrim::Thaw),
        _ => Result::Err(wire_err("wire-bad-tok-prim")),
    }
}

fn enc_prim_key(out: &mut Vec<u8>, pk: PrimKey) with Alloc {
    match pk {
        PrimKey::ArithChk(b, s, w) => { push_u8(out, 0u8); push_u8(out, enc_bin(b)); push_u8(out, enc_sg(s)); push_u8(out, enc_w(w)); }
        PrimKey::ArithWrap(b, s, w) => { push_u8(out, 1u8); push_u8(out, enc_bin(b)); push_u8(out, enc_sg(s)); push_u8(out, enc_w(w)); }
        PrimKey::ArithFolded(b, s, w) => { push_u8(out, 2u8); push_u8(out, enc_bin(b)); push_u8(out, enc_sg(s)); push_u8(out, enc_w(w)); }
        PrimKey::Bitwise(b, w) => { push_u8(out, 3u8); push_u8(out, enc_bin(b)); push_u8(out, enc_w(w)); }
        PrimKey::Cmp(c, s, w) => { push_u8(out, 4u8); push_u8(out, enc_cmp(c)); push_u8(out, enc_sg(s)); push_u8(out, enc_w(w)); }
        PrimKey::ExtOp(k) => { push_u8(out, 5u8); push_u64_le(out, k.raw()); }
        _ => push_u8(out, 6u8),
    }
}
fn dec_prim_key(r: &mut WireReader, bs: &[u8]) -> Result<PrimKey, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => { let b = dec_bin(r, bs)?; let s = dec_sg(r, bs)?; Result::Ok(PrimKey::ArithChk(b, s, dec_w(r, bs)?)) }
        1u8 => { let b = dec_bin(r, bs)?; let s = dec_sg(r, bs)?; Result::Ok(PrimKey::ArithWrap(b, s, dec_w(r, bs)?)) }
        2u8 => { let b = dec_bin(r, bs)?; let s = dec_sg(r, bs)?; Result::Ok(PrimKey::ArithFolded(b, s, dec_w(r, bs)?)) }
        3u8 => { let b = dec_bin(r, bs)?; Result::Ok(PrimKey::Bitwise(b, dec_w(r, bs)?)) }
        4u8 => { let c = dec_cmp(r, bs)?; let s = dec_sg(r, bs)?; Result::Ok(PrimKey::Cmp(c, s, dec_w(r, bs)?)) }
        5u8 => Result::Ok(PrimKey::ExtOp(OpKey::from_raw(r.read_u64(bs)?))),
        6u8 => Result::Ok(PrimKey::Select),
        _ => Result::Err(wire_err("wire-bad-prim-key")),
    }
}

fn enc_reg_ty(out: &mut Vec<u8>, ty: MirRegTyX) with Alloc {
    match ty {
        MirRegTyX::UnitTy => push_u8(out, 0u8), MirRegTyX::BoolTy => push_u8(out, 1u8),
        MirRegTyX::Word(w) => { push_u8(out, 2u8); push_u8(out, enc_w(w)); }
        MirRegTyX::Ptr => push_u8(out, 3u8), MirRegTyX::FnPtr => push_u8(out, 4u8),
        MirRegTyX::Slice => push_u8(out, 5u8),
        MirRegTyX::AggSlot(n) => { push_u8(out, 6u8); push_u32_le(out, n); }
        MirRegTyX::ArrSlot(n) => { push_u8(out, 7u8); push_u32_le(out, n); }
        MirRegTyX::Erased => push_u8(out, 8u8),
    }
}
fn dec_reg_ty(r: &mut WireReader, bs: &[u8]) -> Result<MirRegTyX, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(MirRegTyX::UnitTy), 1u8 => Result::Ok(MirRegTyX::BoolTy),
        2u8 => Result::Ok(MirRegTyX::Word(dec_w(r, bs)?)), 3u8 => Result::Ok(MirRegTyX::Ptr),
        4u8 => Result::Ok(MirRegTyX::FnPtr), 5u8 => Result::Ok(MirRegTyX::Slice),
        6u8 => Result::Ok(MirRegTyX::AggSlot(r.read_u32(bs)?)),
        7u8 => Result::Ok(MirRegTyX::ArrSlot(r.read_u32(bs)?)),
        8u8 => Result::Ok(MirRegTyX::Erased), _ => Result::Err(wire_err("wire-bad-reg-ty")),
    }
}

fn enc_mir_val(out: &mut Vec<u8>, v: &MirValX) with Alloc {
    match v {
        MirValX::Unit => push_u8(out, 0u8),
        MirValX::Bool(b) => { push_u8(out, 1u8); push_u8(out, if *b { 1u8 } else { 0u8 }); }
        MirValX::Word64(w, n) => { push_u8(out, 2u8); push_u8(out, enc_w(*w)); push_u64_le(out, *n); }
        MirValX::Ptr(p) => { push_u8(out, 3u8); push_u64_le(out, *p); }
        MirValX::Fn(fid) => { push_u8(out, 4u8); push_u64_le(out, fid.raw()); }
        MirValX::Agg(d, _) => { push_u8(out, 5u8); push_u64_le(out, *d); }
        MirValX::Arr(_) => push_u8(out, 6u8),
        MirValX::Slice(p, l, _) => { push_u8(out, 7u8); push_u64_le(out, *p); push_u64_le(out, *l); }
        MirValX::TokRef(_) => push_u8(out, 8u8),
    }
}
fn dec_mir_val(r: &mut WireReader, bs: &[u8]) -> Result<MirValX, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(MirValX::Unit),
        1u8 => Result::Ok(MirValX::Bool(r.read_u8(bs)? != 0u8)),
        2u8 => { let w = dec_w(r, bs)?; Result::Ok(MirValX::Word64(w, r.read_u64(bs)?)) }
        3u8 => Result::Ok(MirValX::Ptr(r.read_u64(bs)?)),
        4u8 => Result::Ok(MirValX::Fn(FunId::from_raw(r.read_u64(bs)?))),
        5u8 => Result::Ok(MirValX::Agg(r.read_u64(bs)?, Vec::new())),
        6u8 => Result::Ok(MirValX::Arr(Vec::new())),
        7u8 => { let p = r.read_u64(bs)?; Result::Ok(MirValX::Slice(p, r.read_u64(bs)?, Vec::new())) }
        8u8 => Result::Ok(MirValX::Unit),
        _ => Result::Err(wire_err("wire-bad-mir-val")),
    }
}

fn enc_mir_op(out: &mut Vec<u8>, op: MirOpX) with Alloc {
    match op {
        MirOpX::Wrap(b, w, pk) => { push_u8(out, 0u8); push_u8(out, enc_bin(b)); push_u8(out, enc_w(w)); enc_prim_key(out, pk); }
        MirOpX::Chk(b, s, w) => { push_u8(out, 1u8); push_u8(out, enc_bin(b)); push_u8(out, enc_sg(s)); push_u8(out, enc_w(w)); }
        MirOpX::Cmp(c, s, w) => { push_u8(out, 2u8); push_u8(out, enc_cmp(c)); push_u8(out, enc_sg(s)); push_u8(out, enc_w(w)); }
        MirOpX::Widen(s, wf, wt) => { push_u8(out, 3u8); push_u8(out, enc_sg(s)); push_u8(out, enc_w(wf)); push_u8(out, enc_w(wt)); }
        MirOpX::Trunc(wf, wt) => { push_u8(out, 4u8); push_u8(out, enc_w(wf)); push_u8(out, enc_w(wt)); }
        MirOpX::Narrow(sf, wf, st, wt) => { push_u8(out, 5u8); push_u8(out, enc_sg(sf)); push_u8(out, enc_w(wf)); push_u8(out, enc_sg(st)); push_u8(out, enc_w(wt)); }
        MirOpX::Not(w) => { push_u8(out, 6u8); push_u8(out, enc_w(w)); }
        MirOpX::BNot => push_u8(out, 7u8), MirOpX::Select => push_u8(out, 8u8),
        MirOpX::Make(ty, tag) => { push_u8(out, 9u8); push_u32_le(out, ty); push_u64_le(out, tag); }
        MirOpX::Get(i) => { push_u8(out, 10u8); push_u32_le(out, i); }
        MirOpX::Take(i) => { push_u8(out, 11u8); push_u32_le(out, i); }
        MirOpX::Tag => push_u8(out, 12u8),
        MirOpX::SetField(i) => { push_u8(out, 13u8); push_u32_le(out, i); }
        MirOpX::ArrSplat(n) => { push_u8(out, 14u8); push_u32_le(out, n); }
        MirOpX::Index => push_u8(out, 15u8), MirOpX::IndexU => push_u8(out, 16u8),
        MirOpX::Update => push_u8(out, 17u8), MirOpX::UpdateU => push_u8(out, 18u8),
        MirOpX::Len => push_u8(out, 19u8), MirOpX::SubSlice => push_u8(out, 20u8),
        MirOpX::Load(ty) => { push_u8(out, 21u8); push_u32_le(out, ty); }
        MirOpX::Store(ty) => { push_u8(out, 22u8); push_u32_le(out, ty); }
        MirOpX::PtrAdd(ty) => { push_u8(out, 23u8); push_u32_le(out, ty); }
        MirOpX::TokOp(tp) => { push_u8(out, 24u8); enc_tok_prim(out, tp); }
        MirOpX::SliceOf(ty) => { push_u8(out, 25u8); push_u32_le(out, ty); }
        MirOpX::FnRef(fid) => { push_u8(out, 26u8); push_u64_le(out, fid.raw()); }
        MirOpX::Ext(k) => { push_u8(out, 27u8); push_u64_le(out, k.raw()); }
    }
}
fn dec_mir_op(r: &mut WireReader, bs: &[u8]) -> Result<MirOpX, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => { let b = dec_bin(r, bs)?; let w = dec_w(r, bs)?; Result::Ok(MirOpX::Wrap(b, w, dec_prim_key(r, bs)?)) }
        1u8 => { let b = dec_bin(r, bs)?; let s = dec_sg(r, bs)?; Result::Ok(MirOpX::Chk(b, s, dec_w(r, bs)?)) }
        2u8 => { let c = dec_cmp(r, bs)?; let s = dec_sg(r, bs)?; Result::Ok(MirOpX::Cmp(c, s, dec_w(r, bs)?)) }
        3u8 => { let s = dec_sg(r, bs)?; let wf = dec_w(r, bs)?; Result::Ok(MirOpX::Widen(s, wf, dec_w(r, bs)?)) }
        4u8 => { let wf = dec_w(r, bs)?; Result::Ok(MirOpX::Trunc(wf, dec_w(r, bs)?)) }
        5u8 => { let sf = dec_sg(r, bs)?; let wf = dec_w(r, bs)?; let st = dec_sg(r, bs)?; Result::Ok(MirOpX::Narrow(sf, wf, st, dec_w(r, bs)?)) }
        6u8 => Result::Ok(MirOpX::Not(dec_w(r, bs)?)), 7u8 => Result::Ok(MirOpX::BNot), 8u8 => Result::Ok(MirOpX::Select),
        9u8 => { let ty = r.read_u32(bs)?; Result::Ok(MirOpX::Make(ty, r.read_u64(bs)?)) }
        10u8 => Result::Ok(MirOpX::Get(r.read_u32(bs)?)), 11u8 => Result::Ok(MirOpX::Take(r.read_u32(bs)?)),
        12u8 => Result::Ok(MirOpX::Tag), 13u8 => Result::Ok(MirOpX::SetField(r.read_u32(bs)?)),
        14u8 => Result::Ok(MirOpX::ArrSplat(r.read_u32(bs)?)), 15u8 => Result::Ok(MirOpX::Index),
        16u8 => Result::Ok(MirOpX::IndexU), 17u8 => Result::Ok(MirOpX::Update), 18u8 => Result::Ok(MirOpX::UpdateU),
        19u8 => Result::Ok(MirOpX::Len), 20u8 => Result::Ok(MirOpX::SubSlice),
        21u8 => Result::Ok(MirOpX::Load(r.read_u32(bs)?)), 22u8 => Result::Ok(MirOpX::Store(r.read_u32(bs)?)),
        23u8 => Result::Ok(MirOpX::PtrAdd(r.read_u32(bs)?)), 24u8 => Result::Ok(MirOpX::TokOp(dec_tok_prim(r, bs)?)),
        25u8 => Result::Ok(MirOpX::SliceOf(r.read_u32(bs)?)), 26u8 => Result::Ok(MirOpX::FnRef(FunId::from_raw(r.read_u64(bs)?))),
        27u8 => Result::Ok(MirOpX::Ext(OpKey::from_raw(r.read_u64(bs)?))),
        _ => Result::Err(wire_err("wire-bad-mir-op")),
    }
}

fn enc_opnd(out: &mut Vec<u8>, o: &Opnd<StdMirD>) with Alloc {
    match o {
        Opnd::Param(k) => { push_u8(out, 0u8); push_u32_le(out, *k); }
        Opnd::Res(k) => { push_u8(out, 1u8); push_u32_le(out, *k); }
        Opnd::Lit(v) => { push_u8(out, 2u8); enc_mir_val(out, v); }
    }
}
fn dec_opnd(r: &mut WireReader, bs: &[u8]) -> Result<Opnd<StdMirD>, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(Opnd::Param(r.read_u32(bs)?)),
        1u8 => Result::Ok(Opnd::Res(r.read_u32(bs)?)),
        2u8 => Result::Ok(Opnd::Lit(dec_mir_val(r, bs)?)),
        _ => Result::Err(wire_err("wire-bad-opnd")),
    }
}

fn enc_opnds(out: &mut Vec<u8>, args: &[Opnd<StdMirD>]) with Alloc {
    push_u32_le(out, u32::truncate(args.len()));
    for i in 0usize..args.len() { enc_opnd(out, &args[i]); }
}
fn dec_opnds(r: &mut WireReader, bs: &[u8]) -> Result<Vec<Opnd<StdMirD>>, String> with Alloc {
    let n = r.read_u32(bs)? as usize;
    let mut args: Vec<Opnd<StdMirD>> = Vec::with_capacity(n);
    for _ in 0usize..n { args.push(dec_opnd(r, bs)?); }
    Result::Ok(args)
}

fn enc_callee(out: &mut Vec<u8>, c: Callee) with Alloc {
    match c {
        Callee::Direct(fid) => { push_u8(out, 0u8); push_u64_le(out, fid.raw()); }
        Callee::Extern(eid) => { push_u8(out, 1u8); push_u64_le(out, eid.raw()); }
    }
}
fn dec_callee(r: &mut WireReader, bs: &[u8]) -> Result<Callee, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(Callee::Direct(FunId::from_raw(r.read_u64(bs)?))),
        1u8 => Result::Ok(Callee::Extern(ExternId::from_raw(r.read_u64(bs)?))),
        _ => Result::Err(wire_err("wire-bad-callee")),
    }
}

fn enc_edge(out: &mut Vec<u8>, e: &Edge<StdMirD>) with Alloc { push_u32_le(out, e.to); enc_opnds(out, e.args.as_slice()); }
fn dec_edge(r: &mut WireReader, bs: &[u8]) -> Result<Edge<StdMirD>, String> with Alloc {
    let to = r.read_u32(bs)?;
    Result::Ok(Edge { to, args: dec_opnds(r, bs)? })
}

fn enc_trap_kind(out: &mut Vec<u8>, k: TrapKind) with Alloc {
    match k {
        TrapKind::Overflow => push_u8(out, 0u8), TrapKind::Bounds => push_u8(out, 1u8),
        TrapKind::DivZero => push_u8(out, 2u8), TrapKind::Narrow => push_u8(out, 3u8),
        TrapKind::Unreachable => push_u8(out, 4u8), TrapKind::Requires => push_u8(out, 5u8),
        TrapKind::Abort(c) => { push_u8(out, 6u8); push_u16_le(out, c); }
    }
}
fn dec_trap_kind(r: &mut WireReader, bs: &[u8]) -> Result<TrapKind, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(TrapKind::Overflow), 1u8 => Result::Ok(TrapKind::Bounds),
        2u8 => Result::Ok(TrapKind::DivZero), 3u8 => Result::Ok(TrapKind::Narrow),
        4u8 => Result::Ok(TrapKind::Unreachable), 5u8 => Result::Ok(TrapKind::Requires),
        6u8 => Result::Ok(TrapKind::Abort(r.read_u16(bs)?)),
        _ => Result::Err(wire_err("wire-bad-trap-kind")),
    }
}

fn enc_inst(out: &mut Vec<u8>, inst: &Inst<StdMirD>) with Alloc {
    match inst {
        Inst::Op(op, args) => { push_u8(out, 0u8); enc_mir_op(out, *op); enc_opnds(out, args.as_slice()); }
        Inst::Call(c, args) => { push_u8(out, 1u8); enc_callee(out, *c); enc_opnds(out, args.as_slice()); }
        Inst::CallInd(tgt, args) => { push_u8(out, 2u8); enc_opnd(out, tgt); enc_opnds(out, args.as_slice()); }
    }
}
fn dec_inst(r: &mut WireReader, bs: &[u8]) -> Result<Inst<StdMirD>, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => { let op = dec_mir_op(r, bs)?; Result::Ok(Inst::Op(op, dec_opnds(r, bs)?)) }
        1u8 => { let c = dec_callee(r, bs)?; Result::Ok(Inst::Call(c, dec_opnds(r, bs)?)) }
        2u8 => { let tgt = dec_opnd(r, bs)?; Result::Ok(Inst::CallInd(tgt, dec_opnds(r, bs)?)) }
        _ => Result::Err(wire_err("wire-bad-inst")),
    }
}

fn enc_term(out: &mut Vec<u8>, term: &Term<StdMirD>) with Alloc {
    match term {
        Term::Jump(e) => { push_u8(out, 0u8); enc_edge(out, e); }
        Term::Branch(c, t, f) => { push_u8(out, 1u8); enc_opnd(out, c); enc_edge(out, t); enc_edge(out, f); }
        Term::Switch(s, cases, def) => {
            push_u8(out, 2u8); enc_opnd(out, s);
            let cs = cases.as_slice(); push_u32_le(out, u32::truncate(cs.len()));
            for i in 0usize..cs.len() { push_u64_le(out, cs[i].0); enc_edge(out, &cs[i].1); }
            enc_edge(out, def);
        }
        Term::TailCall(c, args) => { push_u8(out, 3u8); enc_callee(out, *c); enc_opnds(out, args.as_slice()); }
        Term::Return(args) => { push_u8(out, 4u8); enc_opnds(out, args.as_slice()); }
        Term::Trap(tc) => { push_u8(out, 5u8); enc_trap_kind(out, tc.kind); push_u64_le(out, tc.fun.raw()); push_u32_le(out, tc.site); }
    }
}
fn dec_term(r: &mut WireReader, bs: &[u8]) -> Result<Term<StdMirD>, String> with Alloc {
    match r.read_u8(bs)? {
        0u8 => Result::Ok(Term::Jump(dec_edge(r, bs)?)),
        1u8 => { let c = dec_opnd(r, bs)?; let t = dec_edge(r, bs)?; Result::Ok(Term::Branch(c, t, dec_edge(r, bs)?)) }
        2u8 => {
            let s = dec_opnd(r, bs)?;
            let n = r.read_u32(bs)? as usize;
            let mut cases: Tree<u64, Edge<StdMirD>> = Tree::new();
            for _ in 0usize..n { let k = r.read_u64(bs)?; let _ = cases.insert(k, dec_edge(r, bs)?); }
            Result::Ok(Term::Switch(s, cases, dec_edge(r, bs)?))
        }
        3u8 => { let c = dec_callee(r, bs)?; Result::Ok(Term::TailCall(c, dec_opnds(r, bs)?)) }
        4u8 => Result::Ok(Term::Return(dec_opnds(r, bs)?)),
        5u8 => {
            let kind = dec_trap_kind(r, bs)?;
            let fun = FunId::from_raw(r.read_u64(bs)?);
            Result::Ok(Term::Trap(TrapCode::new(kind, fun, r.read_u32(bs)?)))
        }
        _ => Result::Err(wire_err("wire-bad-term")),
    }
}

fn enc_mir_fun(out: &mut Vec<u8>, f: &FunArena<StdMirD>) with Alloc {
    push_u32_le(out, f.arity);
    push_u32_le(out, f.entry);
    let blks = f.blocks.as_slice();
    push_u32_le(out, u32::truncate(blks.len()));
    for bi in 0usize..blks.len() {
        push_u32_le(out, blks[bi].0);
        let blk = &blks[bi].1;
        push_u32_le(out, u32::truncate(blk.params.len()));
        for pi in 0usize..blk.params.len() { enc_reg_ty(out, blk.params[pi]); }
        push_u32_le(out, u32::truncate(blk.body.len()));
        for ai in 0usize..blk.body.len() {
            enc_inst(out, &blk.body[ai].0);
            let out_tys = blk.body[ai].1.as_slice();
            push_u32_le(out, u32::truncate(out_tys.len()));
            for ti in 0usize..out_tys.len() { enc_reg_ty(out, out_tys[ti]); }
        }
        enc_term(out, &blk.term);
    }
    let sites = f.sites.as_slice();
    push_u32_le(out, u32::truncate(sites.len()));
    for si in 0usize..sites.len() {
        push_u32_le(out, sites[si].0); push_u32_le(out, sites[si].1.blk); push_u32_le(out, sites[si].1.at);
    }
    push_u32_le(out, f.spec.arity);
    push_u32_le(out, f.spec.ret_arity);
    let rtys = f.spec.reg_tys.as_slice();
    push_u32_le(out, u32::truncate(rtys.len()));
    for ri in 0usize..rtys.len() { enc_reg_ty(out, rtys[ri]); }
    push_u64_le(out, f.spec.stack_bytes);
}

fn dec_mir_fun(r: &mut WireReader, bs: &[u8]) -> Result<FunArena<StdMirD>, String> with Alloc {
    let arity = r.read_u32(bs)?;
    let entry = r.read_u32(bs)?;
    let blk_n = r.read_u32(bs)? as usize;
    let mut blocks: Tree<u32, Block<StdMirD>> = Tree::new();
    for _ in 0usize..blk_n {
        let blk_id = r.read_u32(bs)?;
        let param_n = r.read_u32(bs)? as usize;
        let mut params: Vec<MirRegTyX> = Vec::with_capacity(param_n);
        for _ in 0usize..param_n { params.push(dec_reg_ty(r, bs)?); }
        let body_n = r.read_u32(bs)? as usize;
        let mut body: Vec<(Inst<StdMirD>, Vec<MirRegTyX>)> = Vec::with_capacity(body_n);
        for _ in 0usize..body_n {
            let inst = dec_inst(r, bs)?;
            let ty_n = r.read_u32(bs)? as usize;
            let mut out_tys: Vec<MirRegTyX> = Vec::with_capacity(ty_n);
            for _ in 0usize..ty_n { out_tys.push(dec_reg_ty(r, bs)?); }
            body.push((inst, out_tys));
        }
        let _ = blocks.insert(blk_id, Block { params, body, term: dec_term(r, bs)? });
    }
    let site_n = r.read_u32(bs)? as usize;
    let mut sites: Tree<u32, Pt> = Tree::new();
    for _ in 0usize..site_n {
        let sid = r.read_u32(bs)?; let pblk = r.read_u32(bs)?; let pat = r.read_u32(bs)?;
        let _ = sites.insert(sid, Pt::new(pblk, pat));
    }
    let spec_arity = r.read_u32(bs)?;
    let spec_ret = r.read_u32(bs)?;
    let rty_n = r.read_u32(bs)? as usize;
    let mut rty_vec: Vec<MirRegTyX> = Vec::with_capacity(rty_n);
    for _ in 0usize..rty_n { rty_vec.push(dec_reg_ty(r, bs)?); }
    let spec = MirFunSpecX {
        arity: spec_arity, ret_arity: spec_ret, reg_tys: Radix::from_vec(rty_vec),
        pre_clauses: Vec::new(), footprint: BitSet::empty(), stack_bytes: r.read_u64(bs)?,
    };
    Result::Ok(FunArena { arity, blocks, entry, sites, spec })
}

/// Encodes a batch of MIR functions into the compact binary wire format.
pub fn encode_mir_batch(funs: &[FunArena<StdMirD>]) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::new();
    push_u32_le(&mut out, u32::truncate(funs.len()));
    for i in 0usize..funs.len() { enc_mir_fun(&mut out, &funs[i]); }
    out
}

/// Decodes a batch of MIR functions from the compact binary wire format.
pub fn decode_mir_batch(bytes: &[u8]) -> Result<Vec<FunArena<StdMirD>>, String> with Alloc {
    let mut r = WireReader::new();
    let n = r.read_u32(bytes)? as usize;
    let mut out: Vec<FunArena<StdMirD>> = Vec::with_capacity(n);
    for _ in 0usize..n { out.push(dec_mir_fun(&mut r, bytes)?); }
    Result::Ok(out)
}

// ---- MIR Pass Results (`SimWitness` + `PassErr`) Wire Codec -----------------------------------------

fn enc_sim_witness(out: &mut Vec<u8>, w: &SimWitness) with Alloc {
    push_u32_le(out, u32::truncate(w.walk.len()));
    for i in 0usize..w.walk.len() {
        let e = &w.walk[i];
        push_u32_le(out, e.loc.src_node);
        match &e.rule {
            Option::None => push_u8(out, 0u8),
            Option::Some(rule) => match rule.side {
                Option::Some(ext) => { push_u8(out, 1u8); push_u64_le(out, ext.raw()); }
                Option::None => push_u8(out, 2u8),
            },
        }
    }
    let heads = w.heads.as_slice();
    push_u32_le(out, u32::truncate(heads.len()));
    for i in 0usize..heads.len() {
        push_u32_le(out, heads[i].0); push_u32_le(out, heads[i].1.src_blk);
        push_u8(out, if heads[i].1.is_cut { 1u8 } else { 0u8 });
        push_u8(out, if heads[i].1.lockstep { 1u8 } else { 0u8 });
    }
    let calls = w.calls.as_slice();
    push_u32_le(out, u32::truncate(calls.len()));
    for i in 0usize..calls.len() {
        let cm = &calls[i].1;
        push_u32_le(out, cm.tgt_pt.blk); push_u32_le(out, cm.tgt_pt.at);
        push_u32_le(out, cm.src_blk); push_u32_le(out, cm.src_at);
    }
    push_u32_le(out, u32::truncate(w.facts.len()));
    for i in 0usize..w.facts.len() {
        let fu = w.facts[i];
        push_u32_le(out, fu.tgt_pt.blk); push_u32_le(out, fu.tgt_pt.at);
        push_u32_le(out, fu.src_pt.blk); push_u32_le(out, fu.src_pt.at); push_u32_le(out, fu.site);
    }
}

fn dec_sim_witness(r: &mut WireReader, bs: &[u8]) -> Result<SimWitness, String> with Alloc {
    let mut w = SimWitness::empty();
    let walk_n = r.read_u32(bs)? as usize;
    for _ in 0usize..walk_n {
        let src_node = r.read_u32(bs)?;
        let rule: Option<Rule> = match r.read_u8(bs)? {
            0u8 => Option::None,
            1u8 => {
                let ext = ExtRef::from_raw(r.read_u64(bs)?);
                Option::Some(Rule { lhs: SymPat::Calc(ext, Vec::new()), rhs: SymPat::Calc(ext, Vec::new()), side: Option::Some(ext) })
            }
            2u8 => Option::Some(Rule { lhs: SymPat::Lit(0u64), rhs: SymPat::Lit(0u64), side: Option::None }),
            _ => return Result::Err(wire_err("wire-bad-rule-tag")),
        };
        w.walk.push(WalkEntry { op: SymOp::Select, args: Vec::new(), loc: Loc::new(src_node, Placement::Slot(src_node)), rule });
    }
    let head_n = r.read_u32(bs)? as usize;
    for _ in 0usize..head_n {
        let blk_id = r.read_u32(bs)?; let src_blk = r.read_u32(bs)?;
        let is_cut = r.read_u8(bs)? != 0u8; let lockstep = r.read_u8(bs)? != 0u8;
        let _ = w.heads.insert(blk_id, HeadMap { src_blk, param_nodes: Vec::new(), param_locs: Vec::new(), is_cut, lockstep });
    }
    let call_n = r.read_u32(bs)? as usize;
    for _ in 0usize..call_n {
        let tb = r.read_u32(bs)?; let ta = r.read_u32(bs)?; let sb = r.read_u32(bs)?; let sa = r.read_u32(bs)?;
        let pt = Pt::new(tb, ta);
        let _ = w.calls.insert(pt.pack(), CallMap { tgt_pt: pt, src_blk: sb, src_at: sa, arg_locs: Vec::new(), ret_locs: Vec::new(), saved_set: BitSet::empty() });
    }
    let fact_n = r.read_u32(bs)? as usize;
    for _ in 0usize..fact_n {
        let tb = r.read_u32(bs)?; let ta = r.read_u32(bs)?; let sb = r.read_u32(bs)?; let sa = r.read_u32(bs)?;
        w.facts.push(FactUse::new(Pt::new(tb, ta), Pt::new(sb, sa), r.read_u32(bs)?));
    }
    Result::Ok(w)
}

/// Encodes per-function MIR pass results (transformed MIR + `SimWitness`, or `PassErr`).
pub fn encode_mir_results(
    results: &[Result<(FunArena<StdMirD>, SimWitness), PassErr>],
) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::new();
    push_u32_le(&mut out, u32::truncate(results.len()));
    for i in 0usize..results.len() {
        match &results[i] {
            Result::Ok(pair) => { push_u8(&mut out, 0u8); enc_mir_fun(&mut out, &pair.0); enc_sim_witness(&mut out, &pair.1); }
            Result::Err(err) => {
                push_u8(&mut out, 1u8);
                push_str(&mut out, err.pass_path.as_str());
                match err.fun {
                    Option::None => push_u8(&mut out, 0u8),
                    Option::Some(fid) => { push_u8(&mut out, 1u8); push_u64_le(&mut out, fid.raw()); }
                }
                push_str(&mut out, err.diag.code.as_str());
                push_str(&mut out, err.diag.message.as_str());
            }
        }
    }
    out
}

/// Decodes per-function MIR pass results from the binary wire format.
pub fn decode_mir_results(
    bytes: &[u8],
) -> Result<Vec<Result<(FunArena<StdMirD>, SimWitness), PassErr>>, String> with Alloc {
    let mut r = WireReader::new();
    let n = r.read_u32(bytes)? as usize;
    let mut out: Vec<Result<(FunArena<StdMirD>, SimWitness), PassErr>> = Vec::with_capacity(n);
    for _ in 0usize..n {
        match r.read_u8(bytes)? {
            0u8 => { let f = dec_mir_fun(&mut r, bytes)?; out.push(Result::Ok((f, dec_sim_witness(&mut r, bytes)?))); }
            1u8 => {
                let pass_path = r.read_string(bytes)?;
                let fun: Option<FunId> = match r.read_u8(bytes)? {
                    0u8 => Option::None, 1u8 => Option::Some(FunId::from_raw(r.read_u64(bytes)?)),
                    _ => return Result::Err(wire_err("wire-bad-opt-fun")),
                };
                let code = r.read_string(bytes)?;
                let message = r.read_string(bytes)?;
                out.push(Result::Err(PassErr { pass_path, fun, diag: Diagnostic::error(code, message) }));
            }
            _ => return Result::Err(wire_err("wire-bad-mir-result")),
        }
    }
    Result::Ok(out)
}

// ---- Post-RA Frame Layouts & Extra Sections Wire Codecs ---------------------------------------------

/// Encodes lowered post-RA frame layout records for a `[pipeline] post_ra` pass.
pub fn encode_frame_layouts(layouts: &[FunFrameLayout]) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::new();
    push_u32_le(&mut out, u32::truncate(layouts.len()));
    for i in 0usize..layouts.len() {
        let fl = &layouts[i];
        push_str(&mut out, fl.sym_name.as_str()); push_str(&mut out, fl.fn_path.as_str());
        push_u32_le(&mut out, fl.code_bytes); push_u32_le(&mut out, fl.frame_bytes);
        push_u32_le(&mut out, u32::truncate(fl.call_sites.len()));
        for ci in 0usize..fl.call_sites.len() {
            let cs = &fl.call_sites[ci];
            push_u32_le(&mut out, cs.ret_pc_off); push_u32_le(&mut out, cs.frame_bytes);
            push_i32_le(&mut out, cs.saved_fp_lr_off);
            push_u32_le(&mut out, u32::truncate(cs.callee_save_offs.len()));
            for oi in 0usize..cs.callee_save_offs.len() { push_i32_le(&mut out, cs.callee_save_offs[oi]); }
            push_u32_le(&mut out, u32::truncate(cs.live_slots.len()));
            for si in 0usize..cs.live_slots.len() {
                let ls = &cs.live_slots[si];
                push_i32_le(&mut out, ls.fp_offset); push_u32_le(&mut out, ls.size_bytes);
                push_str(&mut out, ls.type_path.as_str());
            }
        }
    }
    out
}

/// Decodes lowered post-RA frame layout records from the binary wire format.
pub fn decode_frame_layouts(bytes: &[u8]) -> Result<Vec<FunFrameLayout>, String> with Alloc {
    let mut r = WireReader::new();
    let n = r.read_u32(bytes)? as usize;
    let mut out: Vec<FunFrameLayout> = Vec::with_capacity(n);
    for _ in 0usize..n {
        let sym_name = r.read_string(bytes)?; let fn_path = r.read_string(bytes)?;
        let code_bytes = r.read_u32(bytes)?; let frame_bytes = r.read_u32(bytes)?;
        let cs_n = r.read_u32(bytes)? as usize;
        let mut call_sites: Vec<CallSiteFrameInfo> = Vec::with_capacity(cs_n);
        for _ in 0usize..cs_n {
            let ret_pc_off = r.read_u32(bytes)?; let cs_frame = r.read_u32(bytes)?;
            let saved_fp_lr_off = r.read_i32(bytes)?;
            let cso_n = r.read_u32(bytes)? as usize;
            let mut callee_save_offs: Vec<i32> = Vec::with_capacity(cso_n);
            for _ in 0usize..cso_n { callee_save_offs.push(r.read_i32(bytes)?); }
            let ls_n = r.read_u32(bytes)? as usize;
            let mut live_slots: Vec<LiveSlotInfo> = Vec::with_capacity(ls_n);
            for _ in 0usize..ls_n {
                let fp_offset = r.read_i32(bytes)?; let size_bytes = r.read_u32(bytes)?;
                live_slots.push(LiveSlotInfo { fp_offset, size_bytes, type_path: r.read_string(bytes)? });
            }
            call_sites.push(CallSiteFrameInfo { ret_pc_off, frame_bytes: cs_frame, saved_fp_lr_off, callee_save_offs, live_slots });
        }
        out.push(FunFrameLayout { sym_name, fn_path, code_bytes, frame_bytes, call_sites });
    }
    Result::Ok(out)
}

/// Encodes custom object sections produced by a `[pipeline] post_ra` pass.
pub fn encode_extra_sections(secs: &[ExtraSection]) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::new();
    push_u32_le(&mut out, u32::truncate(secs.len()));
    for i in 0usize..secs.len() {
        let s = &secs[i];
        push_str(&mut out, s.segname.as_str()); push_str(&mut out, s.sectname.as_str());
        push_u32_le(&mut out, s.align_log2); push_bytes(&mut out, s.bytes.as_slice());
        push_u32_le(&mut out, u32::truncate(s.relocs.len()));
        for ri in 0usize..s.relocs.len() {
            let rel = &s.relocs[ri];
            push_u64_le(&mut out, rel.offset); push_str(&mut out, rel.target_sym.as_str());
            push_str(&mut out, rel.sub_sym.as_str()); push_i64_le(&mut out, rel.addend);
        }
    }
    out
}

/// Decodes custom object sections from the binary wire format.
pub fn decode_extra_sections(bytes: &[u8]) -> Result<Vec<ExtraSection>, String> with Alloc {
    let mut r = WireReader::new();
    let n = r.read_u32(bytes)? as usize;
    let mut out: Vec<ExtraSection> = Vec::with_capacity(n);
    for _ in 0usize..n {
        let segname = r.read_string(bytes)?; let sectname = r.read_string(bytes)?;
        let align_log2 = r.read_u32(bytes)?; let sec_bytes = r.read_bytes(bytes)?;
        let rel_n = r.read_u32(bytes)? as usize;
        let mut relocs: Vec<ExtraSectionReloc> = Vec::with_capacity(rel_n);
        for _ in 0usize..rel_n {
            let offset = r.read_u64(bytes)?; let target_sym = r.read_string(bytes)?;
            let sub_sym = r.read_string(bytes)?; let addend = r.read_i64(bytes)?;
            relocs.push(ExtraSectionReloc { offset, target_sym, sub_sym, addend });
        }
        out.push(ExtraSection { segname, sectname, align_log2, bytes: sec_bytes, relocs });
    }
    Result::Ok(out)
}

// ---- Native MIR Simulation Witness Verifier ---------------------------------------------------------

fn mir_val_eq(a: &MirValX, b: &MirValX) -> bool {
    match (a, b) {
        (MirValX::Unit, MirValX::Unit) => true,
        (MirValX::Bool(x), MirValX::Bool(y)) => *x == *y,
        (MirValX::Word64(wa, na), MirValX::Word64(wb, nb)) => *wa == *wb && *na == *nb,
        (MirValX::Ptr(pa), MirValX::Ptr(pb)) => *pa == *pb,
        (MirValX::Fn(fa), MirValX::Fn(fb)) => *fa == *fb,
        (MirValX::Agg(da, _), MirValX::Agg(db, _)) => *da == *db,
        (MirValX::Arr(_), MirValX::Arr(_)) => true,
        (MirValX::Slice(pa, la, _), MirValX::Slice(pb, lb, _)) => *pa == *pb && *la == *lb,
        (MirValX::TokRef(_), MirValX::TokRef(_)) => true,
        _ => false,
    }
}

fn opnd_eq(a: &Opnd<StdMirD>, b: &Opnd<StdMirD>) -> bool {
    match (a, b) {
        (Opnd::Param(x), Opnd::Param(y)) => *x == *y,
        (Opnd::Res(x), Opnd::Res(y)) => *x == *y,
        (Opnd::Lit(x), Opnd::Lit(y)) => mir_val_eq(x, y),
        _ => false,
    }
}

fn opnds_eq(a: &[Opnd<StdMirD>], b: &[Opnd<StdMirD>]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0usize..a.len() { if !opnd_eq(&a[i], &b[i]) { return false; } }
    true
}

fn reg_tys_eq(a: &[MirRegTyX], b: &[MirRegTyX]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0usize..a.len() { if a[i] != b[i] { return false; } }
    true
}

fn edge_eq(a: &Edge<StdMirD>, b: &Edge<StdMirD>) -> bool {
    a.to == b.to && opnds_eq(a.args.as_slice(), b.args.as_slice())
}

fn inst_eq(a: &Inst<StdMirD>, b: &Inst<StdMirD>) -> bool {
    match (a, b) {
        (Inst::Op(oa, aa), Inst::Op(ob, ab)) => *oa == *ob && opnds_eq(aa.as_slice(), ab.as_slice()),
        (Inst::Call(ca, aa), Inst::Call(cb, ab)) => *ca == *cb && opnds_eq(aa.as_slice(), ab.as_slice()),
        (Inst::CallInd(ta, aa), Inst::CallInd(tb, ab)) => opnd_eq(ta, tb) && opnds_eq(aa.as_slice(), ab.as_slice()),
        _ => false,
    }
}

fn term_eq(a: &Term<StdMirD>, b: &Term<StdMirD>) -> bool {
    match (a, b) {
        (Term::Jump(ea), Term::Jump(eb)) => edge_eq(ea, eb),
        (Term::Branch(ca, ta, fa), Term::Branch(cb, tb, fb)) => opnd_eq(ca, cb) && edge_eq(ta, tb) && edge_eq(fa, fb),
        (Term::Switch(sa, csa, da), Term::Switch(sb, csb, db)) => {
            if !opnd_eq(sa, sb) || !edge_eq(da, db) { return false; }
            let xs = csa.as_slice(); let ys = csb.as_slice();
            if xs.len() != ys.len() { return false; }
            for i in 0usize..xs.len() { if xs[i].0 != ys[i].0 || !edge_eq(&xs[i].1, &ys[i].1) { return false; } }
            true
        }
        (Term::TailCall(ca, aa), Term::TailCall(cb, ab)) => *ca == *cb && opnds_eq(aa.as_slice(), ab.as_slice()),
        (Term::Return(aa), Term::Return(ab)) => opnds_eq(aa.as_slice(), ab.as_slice()),
        (Term::Trap(ta), Term::Trap(tb)) => *ta == *tb,
        _ => false,
    }
}

fn pow2_matches_shift(k: u64, shift: u64, w: W) -> bool {
    k != 0u64 && (k & (k - 1u64)) == 0u64 && shift < (w.bits() as u64) && (1u64 << u32::truncate(shift)) == k
}

fn is_word_lit(o: &Opnd<StdMirD>, w: W, val: u64) -> bool {
    match o { Opnd::Lit(MirValX::Word64(ow, n)) => *ow == w && *n == val, _ => false }
}

fn is_identity_wrap(op: Bin, w: W, args: &[Opnd<StdMirD>], x: &Opnd<StdMirD>) -> bool {
    if args.len() != 2usize { return false; }
    match op {
        Bin::Add | Bin::Or | Bin::Xor => (opnd_eq(&args[0usize], x) && is_word_lit(&args[1usize], w, 0u64)) || (opnd_eq(&args[1usize], x) && is_word_lit(&args[0usize], w, 0u64)),
        Bin::Sub | Bin::Shl | Bin::Shr => opnd_eq(&args[0usize], x) && is_word_lit(&args[1usize], w, 0u64),
        Bin::Mul => (opnd_eq(&args[0usize], x) && is_word_lit(&args[1usize], w, 1u64)) || (opnd_eq(&args[1usize], x) && is_word_lit(&args[0usize], w, 1u64)),
        _ => false,
    }
}

fn is_sound_mir_rewrite(in_inst: &Inst<StdMirD>, out_inst: &Inst<StdMirD>) -> bool {
    let Inst::Op(MirOpX::Wrap(in_bin, in_w, _), in_args) = in_inst else { return false; };
    let Inst::Op(MirOpX::Wrap(out_bin, out_w, _), out_args) = out_inst else { return false; };
    if *in_w != *out_w || in_args.len() != 2usize || out_args.len() != 2usize { return false; }
    let w = *in_w;
    // 1. `Wrap(Mul, w)[x, 2^s]` or `[2^s, x]` -> `Wrap(Shl, w)[x, s]` (`s < w.bits()`).
    if *in_bin == Bin::Mul && *out_bin == Bin::Shl {
        let Opnd::Lit(MirValX::Word64(sw, out_s)) = &out_args[1usize] else { return false; };
        if *sw != w { return false; }
        if opnd_eq(&in_args[0usize], &out_args[0usize]) {
            if let Opnd::Lit(MirValX::Word64(kw, k)) = &in_args[1usize] {
                if *kw == w && pow2_matches_shift(*k, *out_s, w) { return true; }
            }
        }
        if opnd_eq(&in_args[1usize], &out_args[0usize]) {
            if let Opnd::Lit(MirValX::Word64(kw, k)) = &in_args[0usize] {
                if *kw == w && pow2_matches_shift(*k, *out_s, w) { return true; }
            }
        }
        return false;
    }
    // 2. Commutative operand swap `[a, b]` -> `[b, a]`.
    let comm = match *in_bin { Bin::Add | Bin::Mul | Bin::And | Bin::Or | Bin::Xor => true, _ => false };
    if *in_bin == *out_bin && comm && opnd_eq(&in_args[0usize], &out_args[1usize]) && opnd_eq(&in_args[1usize], &out_args[0usize]) {
        return true;
    }
    // 3. Algebraic identities preserving `x`: `x + 0`, `0 + x`, `x * 1`, `1 * x`.
    if *in_bin == Bin::Add {
        if is_word_lit(&in_args[1usize], w, 0u64) && is_identity_wrap(*out_bin, w, out_args.as_slice(), &in_args[0usize]) { return true; }
        if is_word_lit(&in_args[0usize], w, 0u64) && is_identity_wrap(*out_bin, w, out_args.as_slice(), &in_args[1usize]) { return true; }
    }
    if *in_bin == Bin::Mul {
        if is_word_lit(&in_args[1usize], w, 1u64) && is_identity_wrap(*out_bin, w, out_args.as_slice(), &in_args[0usize]) { return true; }
        if is_word_lit(&in_args[0usize], w, 1u64) && is_identity_wrap(*out_bin, w, out_args.as_slice(), &in_args[1usize]) { return true; }
    }
    false
}

/// Native structural + algebraic MIR simulation witness verifier.
pub fn verify_mir_sim_witness(
    in_f: &FunArena<StdMirD>,
    out_f: &FunArena<StdMirD>,
    w: &SimWitness,
) -> Result<(), String> with Alloc {
    if in_f.arity != out_f.arity || in_f.entry != out_f.entry {
        return Result::Err(wire_err("mir-sim-header-mismatch"));
    }
    let in_blks = in_f.blocks.as_slice();
    let out_blks = out_f.blocks.as_slice();
    if in_blks.len() != out_blks.len() {
        return Result::Err(wire_err("mir-sim-block-count-mismatch"));
    }
    let mut walk_idx: usize = 0usize;
    for bi in 0usize..in_blks.len() {
        if in_blks[bi].0 != out_blks[bi].0 { return Result::Err(wire_err("mir-sim-block-id-mismatch")); }
        let ib = &in_blks[bi].1;
        let ob = &out_blks[bi].1;
        if !reg_tys_eq(ib.params.as_slice(), ob.params.as_slice()) { return Result::Err(wire_err("mir-sim-param-mismatch")); }
        if ib.body.len() != ob.body.len() { return Result::Err(wire_err("mir-sim-inst-count-mismatch")); }
        if !term_eq(&ib.term, &ob.term) { return Result::Err(wire_err("mir-sim-term-mismatch")); }
        for ai in 0usize..ib.body.len() {
            if !reg_tys_eq(ib.body[ai].1.as_slice(), ob.body[ai].1.as_slice()) {
                return Result::Err(wire_err("mir-sim-res-ty-mismatch"));
            }
            let in_inst = &ib.body[ai].0;
            let out_inst = &ob.body[ai].0;
            if !inst_eq(in_inst, out_inst) {
                let has_rule = if walk_idx < w.walk.len() { w.walk[walk_idx].rule.is_some() } else { false };
                if !has_rule { return Result::Err(wire_err("missing-rule-citation")); }
                if !is_sound_mir_rewrite(in_inst, out_inst) {
                    return Result::Err(wire_err("uncertified-mir-rewrite"));
                }
            }
            walk_idx += 1usize;
        }
    }
    Result::Ok(())
}
