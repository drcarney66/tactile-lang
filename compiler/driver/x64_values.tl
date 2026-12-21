//! Operands, typed copies and literals for the x86_64 back end (`compiler/driver/x64_values.tl`).
//!
//! Scalars are stored zero-extended in 8-byte slots. Arrays and aggregates are stored inline; a
//! slice is `(ptr, len)`. Every copy is driven by the source and destination types, and a mismatch
//! is an error.

use crate::x64_asm::{Gen, Mem, Rodata};
use crate::x64_types::{XShape, XTypes};
use derive::copy::derive;
use ir::dialect::{DefaultOracle, Val, W};
use ir::fun::Opnd;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::trap::TrapKind;
use machine::mir::dialect::{MirD, MirValX};
use machine::x64::dialect::{REG_R10, REG_RAX, REG_RBP, REG_RCX, X64CondX};
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Per-function slot assignment. Slot `blk_base[b] + k` is parameter `k` of dense block `b` when
/// `k < blk_np[b]`, otherwise result `k - blk_np[b]`.
pub struct FnCtx {
    pub slot_ty: Vec<u32>,
    pub slot_disp: Vec<i32>,
    pub blk_base: Vec<usize>,
    pub blk_np: Vec<usize>,
    pub blk_ns: Vec<usize>,
    /// Dense index of the block being compiled.
    pub cur: usize,
    /// Slot may hold a pointer into this function's frame.
    pub frame_ref: Vec<bool>,
    /// Slot holds a slice derived from a `&mut` slice parameter.
    pub mut_der: Vec<bool>,
}

impl Drop for FnCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FnCtx { slot_ty, slot_disp, blk_base, blk_np, blk_ns, cur: _, frame_ref, mut_der } = self;
        let _ = (slot_ty, slot_disp, blk_base, blk_np, blk_ns, frame_ref, mut_der);
    }
}

impl FnCtx {
    /// Slot of a `Param`/`Res` operand of dense block `b`; `None` for literals and bad indices.
    pub fn slot_in(&self, b: usize, op: &Opnd<MirD<DefaultOracle, EmptyExts>>) -> Option<usize>
        with trap
    {
        match op {
            Opnd::Param(k) => {
                let i = *k as usize;
                if i < self.blk_np[b] { Option::Some(self.blk_base[b] + i) } else { Option::None }
            }
            Opnd::Res(r) => {
                let i = *r as usize;
                if i < self.blk_ns[b] - self.blk_np[b] {
                    Option::Some(self.blk_base[b] + self.blk_np[b] + i)
                } else {
                    Option::None
                }
            }
            Opnd::Lit(_) => Option::None,
        }
    }

    pub fn slot(&self, op: &Opnd<MirD<DefaultOracle, EmptyExts>>) -> Option<usize> with trap {
        self.slot_in(self.cur, op)
    }

    pub fn mem(&self, s: usize) -> Mem with trap {
        Mem { base: REG_RBP, disp: self.slot_disp[s] }
    }
}

/// Scalar type expected by an operation.
#[derive(Copy, Clone, Eq)]
pub enum Want {
    Word(W),
    AnyWord,
    Bool,
    Scalar,
}

pub fn x64_mask(w: W, n: u64) -> u64 {
    match w {
        W::W8 => n & 0xffu64,
        W::W16 => n & 0xffffu64,
        W::W32 => n & 0xffff_ffffu64,
        W::W64 => n,
    }
}

fn x64_want_accepts(shape: XShape, want: Want) -> bool {
    match shape {
        XShape::Word(a) => match want {
            Want::Word(b) => a == b,
            Want::AnyWord => true,
            Want::Scalar => true,
            Want::Bool => false,
        },
        XShape::Bool => want == Want::Bool || want == Want::Scalar,
        XShape::Ptr => want == Want::Scalar,
        XShape::Fn => want == Want::Scalar,
        _ => false,
    }
}

/// Canonical bits of a scalar literal and the shape class it belongs to.
fn x64_scalar_lit(v: &MirValX) -> Option<(u64, XShape)> {
    match v {
        MirValX::Word64(w, n) => Option::Some((x64_mask(*w, *n), XShape::Word(*w))),
        MirValX::Bool(b) => Option::Some((if *b { 1u64 } else { 0u64 }, XShape::Bool)),
        MirValX::Ptr(p) => Option::Some((*p, XShape::Ptr)),
        _ => Option::None,
    }
}

/// The canonical word of `v` when it is a scalar literal of exactly the class of `dt`.
pub fn x64_imm_for(tys: &XTypes, v: &MirValX, dt: u32) -> Option<u64> with trap {
    let Option::Some(lit) = x64_scalar_lit(v) else {
        return Option::None;
    };
    if tys.shape(dt) == lit.1 { Option::Some(lit.0) } else { Option::None }
}

/// Loads a scalar operand into `reg`, checking its type against `want`.
pub fn x64_load_scalar(
    g: &mut Gen,
    tys: &XTypes,
    cx: &FnCtx,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    reg: u32,
    want: Want,
) -> Result<(), String> with Alloc + trap {
    if let Opnd::Lit(v) = op {
        let Option::Some(lit) = x64_scalar_lit(v) else {
            return Result::Err(String::from_str("non-scalar literal where a scalar is required"));
        };
        if !x64_want_accepts(lit.1, want) {
            return Result::Err(String::from_str("scalar literal has the wrong type"));
        }
        g.mov_imm(reg, lit.0);
        return Result::Ok(());
    }
    let Option::Some(s) = cx.slot(op) else {
        return Result::Err(String::from_str("operand index out of range"));
    };
    if !x64_want_accepts(tys.shape(cx.slot_ty[s]), want) {
        return Result::Err(String::from_str("scalar operand has the wrong type"));
    }
    g.load(reg, cx.mem(s));
    Result::Ok(())
}

/// Copies the value of type `st` at `src` into `dst` of type `dt`. A value already there stays: two
/// values that share a slot (`x64_share_slots`) need no move.
pub fn x64_convert(
    g: &mut Gen,
    tys: &XTypes,
    src: Mem,
    st: u32,
    dst: Mem,
    dt: u32,
) -> Result<(), String> with Alloc + trap {
    if st == dt {
        if !(src == dst) {
            g.copy_words(dst, src, tys.words(dt));
        }
        return Result::Ok(());
    }
    match tys.shape(st) {
        XShape::Arr(e1, n) => {
            if tys.shape(dt) == XShape::Slice(e1) {
                g.lea(REG_RAX, src);
                g.store(dst, REG_RAX);
                g.mov_imm(REG_RAX, n);
                g.store(dst.at(8u64), REG_RAX);
                return Result::Ok(());
            }
        }
        XShape::Slice(e1) => {
            if let XShape::Arr(e2, n) = tys.shape(dt) {
                if e1 == e2 {
                    g.load(REG_RAX, src.at(8u64));
                    g.mov_imm(REG_RCX, n);
                    g.cmp(REG_RAX, REG_RCX);
                    // Core0 has no trap here, so this check must not borrow the site of the
                    // instruction being compiled: its function is then not v1.
                    let site = g.cur_site;
                    g.cur_site = Option::None;
                    g.trap_if(X64CondX::Ne, TrapKind::Unreachable);
                    g.cur_site = site;
                    g.load(REG_R10, src);
                    g.copy_bytes(dst, Mem { base: REG_R10, disp: 0i32 }, n * tys.stride(e2));
                    return Result::Ok(());
                }
            }
        }
        _ => {}
    }
    Result::Err(String::from_str("value does not have the type its destination requires"))
}

fn x64_write_le(buf: &mut Vec<u8>, pos: usize, x: u64, n: usize) with trap {
    for k in 0usize..n {
        let byte = u8::truncate(x >> (8u32 * u32::truncate(k)));
        buf.update(pos + k, |b| *b = byte);
    }
}

fn x64_ro_value(
    tys: &XTypes,
    ro: &mut Rodata,
    t: u32,
    v: &Val,
    buf: &mut Vec<u8>,
    pos: usize,
    fix: &mut Vec<(usize, u64)>,
) -> Result<(), String> with Alloc + div + trap {
    match tys.shape(t) {
        XShape::Zero => {
            if let Val::Unit = v {
                return Result::Ok(());
            }
        }
        XShape::Bool => {
            if let Val::Bool(b) = v {
                x64_write_le(buf, pos, if *b { 1u64 } else { 0u64 }, 1usize);
                return Result::Ok(());
            }
        }
        XShape::Word(w) => {
            if let Val::Word(w2, x) = v {
                if *w2 == w {
                    x64_write_le(buf, pos, *x, (w.bits() / 8u32) as usize);
                    return Result::Ok(());
                }
            }
        }
        XShape::Arr(el, m) => {
            if let Val::Arr(es) = v {
                if es.len() as u64 == m {
                    let s = usize::truncate(tys.stride(el));
                    for j in 0usize..es.len() {
                        x64_ro_value(tys, ro, el, &es[j], buf, pos + j * s, fix)?;
                    }
                    return Result::Ok(());
                }
            }
        }
        XShape::Slice(el) => {
            if let Val::Arr(es) = v {
                let off = x64_ro_array(tys, ro, el, es)?;
                fix.push((pos, off));
                x64_write_le(buf, pos + 8usize, es.len() as u64, 8usize);
                return Result::Ok(());
            }
        }
        _ => {}
    }
    Result::Err(String::from_str("unsupported element in a literal array"))
}

/// Appends the elements of a literal array to rodata and returns their offset.
pub fn x64_ro_array(
    tys: &XTypes,
    ro: &mut Rodata,
    el: u32,
    elems: &Vec<Val>,
) -> Result<u64, String> with Alloc + div + trap {
    let stride = tys.stride(el);
    let n = elems.len();
    if stride > 0u64 && n as u64 > 16777216u64 / stride {
        return Result::Err(String::from_str("literal array is too large"));
    }
    let total = usize::truncate(stride * (n as u64));
    let mut buf: Vec<u8> = Vec::with_capacity(total);
    for _ in 0usize..total {
        buf.push(0u8);
    }
    let mut fix: Vec<(usize, u64)> = Vec::new();
    for i in 0usize..n {
        x64_ro_value(tys, ro, el, &elems[i], &mut buf, usize::truncate(stride) * i, &mut fix)?;
    }
    while ro.bytes.len() % 8usize != 0usize {
        ro.bytes.push(0u8);
    }
    let base = ro.bytes.len();
    for i in 0usize..buf.len() {
        ro.bytes.push(buf[i]);
    }
    for i in 0usize..fix.len() {
        ro.ptr_fix.push((base + fix[i].0, fix[i].1));
    }
    Result::Ok(base as u64)
}

/// Writes a literal of the expected type `dt` into `dst`.
pub fn x64_put_lit(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    v: &MirValX,
    dst: Mem,
    dt: u32,
) -> Result<(), String> with Alloc + div + trap {
    if let Option::Some(lit) = x64_scalar_lit(v) {
        if tys.shape(dt) != lit.1 {
            return Result::Err(String::from_str("scalar literal has the wrong type"));
        }
        g.mov_imm(REG_RAX, lit.0);
        g.store(dst, REG_RAX);
        return Result::Ok(());
    }
    match v {
        MirValX::Unit | MirValX::TokRef(_) => {
            if tys.words(dt) == 0u64 {
                return Result::Ok(());
            }
        }
        MirValX::Arr(elems) => match tys.shape(dt) {
            XShape::Arr(el, n) => {
                if elems.len() as u64 == n {
                    let off = x64_ro_array(tys, ro, el, elems)?;
                    g.mov_ro(REG_R10, off);
                    g.copy_bytes(dst, Mem { base: REG_R10, disp: 0i32 }, n * tys.stride(el));
                    return Result::Ok(());
                }
            }
            XShape::Slice(el) => {
                let off = x64_ro_array(tys, ro, el, elems)?;
                g.mov_ro(REG_RAX, off);
                g.store(dst, REG_RAX);
                g.mov_imm(REG_RAX, elems.len() as u64);
                g.store(dst.at(8u64), REG_RAX);
                return Result::Ok(());
            }
            _ => {}
        },
        _ => {}
    }
    Result::Err(String::from_str("unsupported literal for this type"))
}

/// Writes operand `op` into `dst` of type `dt`.
pub fn x64_put(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    dst: Mem,
    dt: u32,
) -> Result<(), String> with Alloc + div + trap {
    if let Opnd::Lit(v) = op {
        return x64_put_lit(g, tys, ro, v, dst, dt);
    }
    let Option::Some(s) = cx.slot(op) else {
        return Result::Err(String::from_str("operand index out of range"));
    };
    x64_convert(g, tys, cx.mem(s), cx.slot_ty[s], dst, dt)
}

/// Writes operand `op` into aggregate field storage of declared type `ft`. Enum payloads live in
/// union fields whose type can differ from the variant's, so a smaller value is copied word for
/// word; the caller has zeroed the field. `in_enum` allows a scalar literal into such a union field.
pub fn x64_put_field(
    g: &mut Gen,
    tys: &XTypes,
    ro: &mut Rodata,
    cx: &FnCtx,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    dst: Mem,
    ft: u32,
    in_enum: bool,
) -> Result<(), String> with Alloc + div + trap {
    if let Opnd::Lit(v) = op {
        if in_enum {
            if let MirValX::Unit = v {
                // A `()` payload occupies no bytes of its (already zeroed) union slot.
                return Result::Ok(());
            }
        }
        if let Option::Some(lit) = x64_scalar_lit(v) {
            if tys.is_scalar(ft) || in_enum {
                g.mov_imm(REG_RAX, lit.0);
                g.store(dst, REG_RAX);
                return Result::Ok(());
            }
        }
        return x64_put_lit(g, tys, ro, v, dst, ft);
    }
    let Option::Some(s) = cx.slot(op) else {
        return Result::Err(String::from_str("operand index out of range"));
    };
    let st = cx.slot_ty[s];
    if st == ft {
        g.copy_words(dst, cx.mem(s), tys.words(ft));
        return Result::Ok(());
    }
    if let XShape::Arr(_, _) = tys.shape(st) {
        return x64_convert(g, tys, cx.mem(s), st, dst, ft);
    }
    if tys.words(st) > tys.slot_words(ft) {
        return Result::Err(String::from_str("value does not fit the aggregate field"));
    }
    g.copy_words(dst, cx.mem(s), tys.words(st));
    Result::Ok(())
}

/// Loads the element pointer of an array or slice operand into `preg` and its length into `lreg`;
/// returns the element type and whether the operand is a slice.
pub fn x64_elems(
    g: &mut Gen,
    tys: &XTypes,
    cx: &FnCtx,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    preg: u32,
    lreg: u32,
) -> Result<(u32, bool), String> with Alloc + trap {
    let Option::Some(s) = cx.slot(op) else {
        return Result::Err(String::from_str("literal array operand"));
    };
    match tys.shape(cx.slot_ty[s]) {
        XShape::Arr(el, n) => {
            g.lea(preg, cx.mem(s));
            g.mov_imm(lreg, n);
            Result::Ok((el, false))
        }
        XShape::Slice(el) => {
            g.load(preg, cx.mem(s));
            g.load(lreg, cx.mem(s).at(8u64));
            Result::Ok((el, true))
        }
        _ => Result::Err(String::from_str("operand is not an array or slice")),
    }
}
