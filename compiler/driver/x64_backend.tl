//! `Core0 -> FunArena<MirDX> -> x86_64 Linux` static ELF executables
//! (`compiler/driver/x64_backend.tl`).
//!
//! Consumes `CoreElabOutput` and `compiler/lower/lower.tl::lower_core_fun` output, lowered with NO
//! `NoTrap` citations so every runtime check stays. Each MIR block parameter and instruction result
//! owns a stack slot; `machine/x64/{isel,ra}` and `X64Emitter` are not used.
//!
//! Only functions reachable from `main` are emitted. Anything outside the supported fragment is an
//! error. There is no x86_64 machine-code certificate: the emitted bytes are trusted.
//!
//! A signature of scalars, slices and `()` that fits six words and returns a scalar or `()` uses the
//! register ABI: arguments in `rdi rsi rdx rcx r8 r9`, the result in `rax`. Every other signature
//! uses the memory ABI: `rdi` is the return buffer, arguments are 8-byte words in the caller's
//! outgoing area (`[rsp + 8k]`, read at `[rbp + 16 + 8k]`), and results are
//! `[ret] ++ [&mut parameter values]`. Neither is System V; both leave `rbx` and `r12`-`r15`
//! untouched and restore `rbp`.
//!
//! The entry block follows the prologue. `x64_layout` describes the code shape and the record kept
//! for each function; setting `TL_X64_LAYOUT=<path>` writes the listing of all records to `<path>`.

use crate::a64_opt_cert::{CoreMirLoweringResult, run_real_core_to_mir_lowering};
use crate::x64_asm::{Gen, Mem, Rodata, X64_MAX_FRAME_BYTES, x64_patch_rel32, x64_patch_u8};
use crate::x64_codegen::{
    FnSig, x64_block_head, x64_dense, x64_find_sig, x64_inst, x64_param_reg, x64_reg_abi,
    x64_reg_entry, x64_term,
};
use crate::x64_layout::{
    X64BlockLayout, X64FunLayout, X64Shape, X64TrapLayout, X64Value, X64_MAX_SUB_FRAME,
    x64_layout_text, x64_shape_of,
};
use crate::x64_slots::{x64_share_slots, x64_shared};
use crate::x64_types::{XShape, XTypes};
use crate::x64_values::FnCtx;
use compiler::elab::core_build::CoreElabOutput;
use compiler::obj::elf::{
    ElfExecLayout, ElfExecSegment, ObjSymBind, ObjSymKind, ObjSymbol, write_elf64_exec,
};
use door::types::{DeclHash, SymId};
use ir::dialect::{Bin, CmpRel, CoreDX, DefaultOracle, FunId, TyShape, W};
use ir::fun::{Callee, Edge, FunArena, Inst, Opnd, Term};
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use machine::mir::dialect::{MirD, MirOpX, MirValX};
use machine::x64::dialect::{REG_RAX, REG_RBP, REG_RDI};
use machine::x64::emit::{emit_syscall, emit_ud2};
use machine::x64::ra::X64_PROBE_THRESHOLD_BYTES;
use machine::x64::trap::{TrapTable, emit_trap_stubs};
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::env;
use std::os::fs::{OpenFlags, fstat, open, open_with, remove_file, write as fs_write};
use std::os::io::{close, write_all};
use tcb::spec::obj::image::ObjArch;
use tcb::spec::obj::reloc::SegPerm;

const X64_TEXT_VADDR: u64 = 0x0040_1000u64;
const X64_TEXT_OFF: u64 = 0x1000u64;
const X64_PAGE: u64 = 4096u64;
const X64_STACK_BYTES: u64 = 8388608u64;

pub struct X64CompileResult {
    pub exe_bytes: Vec<u8>,
    pub fun_count: usize,
    pub code_bytes: usize,
    pub trap_sites: usize,
    pub mir_funs_ok: usize,
    pub mir_core_funs: usize,
    /// One record per emitted function, `main` first.
    pub layouts: Vec<X64FunLayout>,
    pub err: String,
}

impl Drop for X64CompileResult {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let X64CompileResult {
            exe_bytes,
            fun_count: _,
            code_bytes: _,
            trap_sites: _,
            mir_funs_ok: _,
            mir_core_funs: _,
            layouts,
            err,
        } = self;
        let _ = (exe_bytes, layouts, err);
    }
}

fn x64_entry_index(fun: &FunArena<MirD<DefaultOracle, EmptyExts>>) -> Option<usize> with trap {
    for i in 0usize..fun.blocks.entries.len() {
        if fun.blocks.entries[i].0 == fun.entry {
            return Option::Some(i);
        }
    }
    Option::None
}

fn x64_lowered_index(res: &CoreMirLoweringResult, fid: FunId) -> Option<usize> with trap {
    for i in 0usize..res.funs.len() {
        if res.funs[i].fid == fid {
            return Option::Some(i);
        }
    }
    Option::None
}

/// Lowered-function indices reachable from `main` over direct calls, `main` first.
fn x64_reachable(res: &CoreMirLoweringResult) -> Result<Vec<usize>, String>
    with Alloc + div + trap
{
    let mut order: Vec<usize> = Vec::new();
    for i in 0usize..res.funs.len() {
        if res.funs[i].sym_name.as_str() == "main" {
            order.push(i);
        }
    }
    if order.len() != 1usize {
        return Result::Err(String::from_str("no `main` function at the crate root"));
    }
    let mut wi: usize = 0usize;
    while wi < order.len() {
        let cur = order[wi];
        wi += 1usize;
        let blks = &res.funs[cur].mir_fun.blocks.entries;
        for bi in 0usize..blks.len() {
            let insts = &blks[bi].1.body;
            for ii in 0usize..insts.len() {
                if let Inst::Call(callee, _) = &insts[ii].0 {
                    if let Callee::Direct(cfid) = callee {
                        let Option::Some(ci) = x64_lowered_index(res, *cfid) else {
                            return Result::Err(String::from_str("call to a function with no lowering"));
                        };
                        let mut seen = false;
                        for k in 0usize..order.len() {
                            if order[k] == ci { seen = true; }
                        }
                        if !seen {
                            order.push(ci);
                        }
                    }
                }
            }
        }
    }
    Result::Ok(order)
}

/// Builds the calling-convention signature of lowered function `lf` and returns it with the
/// function's `TyIx -> type id` map.
fn x64_signature(
    tys: &mut XTypes,
    core_out: &CoreElabOutput,
    res: &CoreMirLoweringResult,
    lf: usize,
) -> Result<(FnSig, Vec<u32>), String> with Alloc + div + trap {
    let fid = res.funs[lf].fid;
    let ci = res.funs[lf].core_fun_idx;
    let core_fun: &FunArena<CoreDX> = &core_out.prog.funs.entries[ci].1;
    let ty_map = tys.intern_fun(core_fun)?;

    let mut params: Vec<u32> = Vec::new();
    let mut found = false;
    for bi in 0usize..core_fun.blocks.entries.len() {
        if core_fun.blocks.entries[bi].0 == core_fun.entry {
            let blk = &core_fun.blocks.entries[bi].1;
            for p in 0usize..blk.params.len() {
                params.push(ty_map[blk.params[p].index() as usize]);
            }
            found = true;
        }
    }
    if !found {
        return Result::Err(String::from_str("function has no entry block"));
    }

    let mut rets: Vec<u32> = Vec::new();
    for i in 0usize..core_out.fn_ret_meta.len() {
        if core_out.fn_ret_meta[i].0 == fid && rets.len() == 0usize {
            let t = core_out.fn_ret_meta[i].2.index() as usize;
            if t >= ty_map.len() {
                return Result::Err(String::from_str("return type out of range"));
            }
            rets.push(ty_map[t]);
        }
    }
    if rets.len() != 1usize {
        return Result::Err(String::from_str("function has no recorded return type"));
    }
    let mut mut_params: Vec<usize> = Vec::new();
    for i in 0usize..core_out.fn_mut_params.len() {
        if core_out.fn_mut_params[i].0 == fid {
            let mps = &core_out.fn_mut_params[i].1;
            for k in 0usize..mps.len() {
                if mps[k] >= params.len() {
                    return Result::Err(String::from_str("`&mut` parameter position out of range"));
                }
                mut_params.push(mps[k]);
                rets.push(params[mps[k]]);
            }
        }
    }
    let reg_abi = x64_reg_abi(tys, &params, &rets);
    let sig = FnSig {
        fid,
        name: res.funs[lf].sym_name.clone(),
        lf,
        core_idx: ci,
        params,
        rets,
        mut_params,
        reg_abi,
    };
    Result::Ok((sig, ty_map))
}

/// Result type of an instruction: fixed by the operation where it is, else the Core table's.
fn x64_result_ty(
    tys: &mut XTypes,
    inst: &Inst<MirD<DefaultOracle, EmptyExts>>,
    core_ty: u32,
    bool_args: bool,
) -> u32 with Alloc + div + trap {
    let Inst::Op(op, _) = inst else { return core_ty; };
    match *op {
        MirOpX::Chk(_, _, w) => tys.word(w),
        MirOpX::Wrap(bin, w, _) => {
            if bool_args && (bin == Bin::And || bin == Bin::Or || bin == Bin::Xor) {
                tys.boolean()
            } else {
                tys.word(w)
            }
        }
        MirOpX::Not(w) => tys.word(w),
        MirOpX::Cmp(_, _, _) => tys.boolean(),
        MirOpX::BNot => tys.boolean(),
        MirOpX::Widen(_, _, wt) => tys.word(wt),
        MirOpX::Trunc(_, wt) => tys.word(wt),
        MirOpX::Narrow(_, _, _, wt) => tys.word(wt),
        MirOpX::Len => tys.word(W::W64),
        MirOpX::Tag => tys.word(W::W64),
        _ => core_ty,
    }
}

/// A slot of its own for a value of type `t`, or nothing yet if it may share one.
fn x64_private_slot(g: &mut Gen, tys: &XTypes, t: u32) -> i32 with trap {
    if x64_shared(tys, t) {
        return 0i32;
    }
    g.alloc(tys.words(t)).disp
}

/// Assigns a type to every block parameter and instruction result, and a frame slot to those that
/// keep a private one; `x64_share_slots` places the others.
fn x64_assign_slots(
    g: &mut Gen,
    tys: &mut XTypes,
    ty_map: &Vec<u32>,
    core_fun: &FunArena<CoreDX>,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
) -> Result<FnCtx, String> with Alloc + div + trap {
    let nblk = mir_fun.blocks.entries.len();
    if core_fun.blocks.entries.len() != nblk {
        return Result::Err(String::from_str("lowering changed the block structure"));
    }
    let mut cx = FnCtx {
        slot_ty: Vec::new(),
        slot_disp: Vec::new(),
        blk_base: Vec::with_capacity(nblk),
        blk_np: Vec::with_capacity(nblk),
        blk_ns: Vec::with_capacity(nblk),
        cur: 0usize,
        frame_ref: Vec::new(),
        mut_der: Vec::new(),
    };
    for bi in 0usize..nblk {
        let cb = &core_fun.blocks.entries[bi].1;
        let mb = &mir_fun.blocks.entries[bi].1;
        if core_fun.blocks.entries[bi].0 != mir_fun.blocks.entries[bi].0
            || cb.params.len() != mb.params.len()
            || cb.body.len() != mb.body.len()
        {
            return Result::Err(String::from_str("lowering changed the block structure"));
        }
        let base = cx.slot_ty.len();
        for p in 0usize..cb.params.len() {
            let t = ty_map[cb.params[p].index() as usize];
            if tys.shape(t) == XShape::Param {
                return Result::Err(String::from_str("value of an unmonomorphized generic type"));
            }
            cx.slot_ty.push(t);
            cx.slot_disp.push(x64_private_slot(g, tys, t));
        }
        for ii in 0usize..mb.body.len() {
            if cb.body[ii].1.len() != mb.body[ii].1.len() {
                return Result::Err(String::from_str("lowering changed an instruction's results"));
            }
            // Bitwise operators on two booleans keep the boolean type.
            let mut bool_args = false;
            if let Inst::Op(_, args) = &mb.body[ii].0 {
                bool_args = args.len() == 2usize;
                for a in 0usize..args.len() {
                    let is_bool = match &args[a] {
                        Opnd::Param(k) => {
                            let s = base + (*k as usize);
                            s < cx.slot_ty.len() && tys.shape(cx.slot_ty[s]) == XShape::Bool
                        }
                        Opnd::Res(r) => {
                            let s = base + cb.params.len() + (*r as usize);
                            s < cx.slot_ty.len() && tys.shape(cx.slot_ty[s]) == XShape::Bool
                        }
                        Opnd::Lit(_) => false,
                    };
                    if !is_bool {
                        bool_args = false;
                    }
                }
            }
            for k in 0usize..cb.body[ii].1.len() {
                let core_ty = ty_map[cb.body[ii].1[k].index() as usize];
                let t = x64_result_ty(tys, &mb.body[ii].0, core_ty, bool_args);
                if tys.shape(t) == XShape::Param {
                    return Result::Err(String::from_str("value of an unmonomorphized generic type"));
                }
                cx.slot_ty.push(t);
                cx.slot_disp.push(x64_private_slot(g, tys, t));
            }
        }
        cx.blk_base.push(base);
        cx.blk_np.push(cb.params.len());
        cx.blk_ns.push(cx.slot_ty.len() - base);
    }
    Result::Ok(cx)
}

fn x64_is_array_slot(tys: &XTypes, cx: &FnCtx, s: usize) -> bool with trap {
    match tys.shape(cx.slot_ty[s]) {
        XShape::Arr(_, _) => true,
        _ => false,
    }
}

/// The type operand `a` of `op` is copied into, when `op`, whose first result has type `rt`, stores
/// it by value.
fn x64_stored_as(tys: &XTypes, op: MirOpX, rt: u32, a: usize) -> Option<u32> with trap {
    let field = match op {
        MirOpX::Make(_, _) => match tys.shape(rt) {
            XShape::Arr(el, _) => return Option::Some(el),
            XShape::Agg => a,
            _ => return Option::None,
        },
        MirOpX::SetField(f) => {
            if a == 0usize { return Option::Some(rt); }
            f as usize
        }
        MirOpX::Select => return if a >= 1usize { Option::Some(rt) } else { Option::None },
        MirOpX::ArrSplat(_) => return match tys.shape(rt) {
            XShape::Arr(el, _) => Option::Some(el),
            _ => Option::None,
        },
        MirOpX::Update | MirOpX::UpdateU => return if a == 0usize {
            Option::Some(rt)
        } else if a == 2usize {
            match tys.shape(rt) {
                XShape::Arr(el, _) | XShape::Slice(el) => Option::Some(el),
                _ => Option::None,
            }
        } else {
            Option::None
        },
        _ => return Option::None,
    };
    if tys.shape(rt) == XShape::Agg && field < tys.tys[rt as usize].fields.len() {
        Option::Some(tys.tys[rt as usize].fields[field])
    } else {
        Option::None
    }
}

/// Whether operand `op` of block `b` may hand on a pointer into this frame: it already holds one, or
/// it is a frame-resident array that the consumer can turn into a slice.
fn x64_leaks(
    tys: &XTypes,
    cx: &FnCtx,
    b: usize,
    op: &Opnd<MirD<DefaultOracle, EmptyExts>>,
) -> bool with trap {
    match cx.slot_in(b, op) {
        Option::Some(s) => cx.frame_ref[s] || x64_is_array_slot(tys, cx, s),
        Option::None => false,
    }
}

fn x64_derived(cx: &FnCtx, b: usize, op: &Opnd<MirD<DefaultOracle, EmptyExts>>) -> bool with trap {
    match cx.slot_in(b, op) {
        Option::Some(s) => cx.mut_der[s],
        Option::None => false,
    }
}

/// Propagates both provenance facts along one edge from block `b`.
fn x64_flow_edge(
    tys: &XTypes,
    cx: &mut FnCtx,
    blk_ids: &[u32],
    b: usize,
    e: &Edge<MirD<DefaultOracle, EmptyExts>>,
) -> bool with trap {
    let Option::Some(tb) = x64_dense(blk_ids, e.to) else { return false; };
    let mut changed = false;
    for i in 0usize..e.args.len() {
        if i >= cx.blk_np[tb] {
            break;
        }
        let p = cx.blk_base[tb] + i;
        let leaks = match cx.slot_in(b, &e.args[i]) {
            Option::Some(s) => {
                cx.frame_ref[s]
                    || (x64_is_array_slot(tys, cx, s) && !x64_is_array_slot(tys, cx, p))
            }
            Option::None => false,
        };
        if leaks && tys.has_ref(cx.slot_ty[p]) && !cx.frame_ref[p] {
            cx.frame_ref[p] = true;
            changed = true;
        }
        if cx.mut_der[p] && !x64_derived(cx, b, &e.args[i]) {
            cx.mut_der[p] = false;
            changed = true;
        }
    }
    changed
}

/// The `&mut [T]` argument whose slice result `k` of a call hands back, when that slice cannot have
/// changed: a callee cannot rebind it, and elements that hold no reference bring no pointer in.
fn x64_same_slice(tys: &XTypes, sigs: &[FnSig], callee: &Callee, rt: u32, k: usize) -> Option<usize> with trap {
    let Callee::Direct(cfid) = callee else { return Option::None; };
    let Option::Some(ci) = x64_find_sig(sigs, *cfid) else { return Option::None; };
    if k == 0usize || k - 1usize >= sigs[ci].mut_params.len() {
        return Option::None;
    }
    match tys.shape(rt) {
        XShape::Slice(el) => if tys.has_ref(el) { Option::None } else { Option::Some(sigs[ci].mut_params[k - 1usize]) },
        _ => Option::None,
    }
}

/// Computes `frame_ref` (least fixpoint: may point into this frame) and `mut_der` (greatest
/// fixpoint: certainly derived from a `&mut` slice parameter).
fn x64_provenance(
    tys: &XTypes,
    cx: &mut FnCtx,
    sigs: &[FnSig],
    sig: &FnSig,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    blk_ids: &[u32],
    entry: usize,
) with Alloc + div + trap {
    for s in 0usize..cx.slot_ty.len() {
        cx.frame_ref.push(false);
        cx.mut_der.push(true);
    }
    for i in 0usize..cx.blk_np[entry] {
        let p = cx.blk_base[entry] + i;
        let mut is_mut = false;
        for m in 0usize..sig.mut_params.len() {
            if sig.mut_params[m] == i { is_mut = true; }
        }
        cx.mut_der[p] = is_mut;
    }
    let mut changed = true;
    while changed {
        changed = false;
        for b in 0usize..mir_fun.blocks.entries.len() {
            let mb = &mir_fun.blocks.entries[b].1;
            let mut rs = cx.blk_base[b] + cx.blk_np[b];
            for ii in 0usize..mb.body.len() {
                let nres = mb.body[ii].1.len();
                let mut leaks = false;
                match &mb.body[ii].0 {
                    Inst::Op(op, args) => {
                        let projects = match *op {
                            MirOpX::Get(_) | MirOpX::Take(_) | MirOpX::Index | MirOpX::IndexU => true,
                            _ => false,
                        };
                        // Any operand may reach a result, which keeps it if it can hold a pointer.
                        for a in 0usize..args.len() {
                            if projects {
                                if let Option::Some(s) = cx.slot_in(b, &args[a]) {
                                    leaks = leaks || cx.frame_ref[s];
                                }
                            } else if let Option::Some(s) = cx.slot_in(b, &args[a]) {
                                // An array stored as itself is copied, not pointed to.
                                let copied = nres > 0usize
                                    && x64_stored_as(tys, *op, cx.slot_ty[rs], a) == Option::Some(cx.slot_ty[s]);
                                leaks = leaks || cx.frame_ref[s] || (x64_is_array_slot(tys, cx, s) && !copied);
                            }
                        }
                        let derived = match *op {
                            MirOpX::SubSlice | MirOpX::Get(_) | MirOpX::Take(_)
                            | MirOpX::Update | MirOpX::UpdateU => {
                                args.len() > 0usize && x64_derived(cx, b, &args[0usize])
                            }
                            MirOpX::Select => {
                                args.len() == 3usize && x64_derived(cx, b, &args[1usize])
                                    && x64_derived(cx, b, &args[2usize])
                            }
                            _ => false,
                        };
                        if !derived {
                            for k in 0usize..nres {
                                if cx.mut_der[rs + k] {
                                    cx.mut_der[rs + k] = false;
                                    changed = true;
                                }
                            }
                        }
                    }
                    Inst::Call(callee, args) => {
                        let ci = match callee {
                            Callee::Direct(cfid) => x64_find_sig(sigs, *cfid),
                            _ => Option::None,
                        };
                        for a in 0usize..args.len() {
                            if let Option::Some(s) = cx.slot_in(b, &args[a]) {
                                // An array passed to an array parameter is copied into the callee.
                                let copied = match ci {
                                    Option::Some(ci) => a < sigs[ci].params.len() && sigs[ci].params[a] == cx.slot_ty[s],
                                    Option::None => false,
                                };
                                leaks = leaks || cx.frame_ref[s] || (x64_is_array_slot(tys, cx, s) && !copied);
                            }
                        }
                        for k in 0usize..nres {
                            let mut derived = false;
                            if let Callee::Direct(cfid) = callee {
                                if let Option::Some(ci) = x64_find_sig(sigs, *cfid) {
                                    if k >= 1usize && k - 1usize < sigs[ci].mut_params.len() {
                                        let a = sigs[ci].mut_params[k - 1usize];
                                        derived = a < args.len() && x64_derived(cx, b, &args[a]);
                                    }
                                }
                            }
                            if !derived && cx.mut_der[rs + k] {
                                cx.mut_der[rs + k] = false;
                                changed = true;
                            }
                        }
                    }
                    Inst::CallInd(_, _) => {}
                }
                if leaks {
                    for k in 0usize..nres {
                        let reaches = match &mb.body[ii].0 {
                            Inst::Call(callee, args) => match x64_same_slice(tys, sigs, callee, cx.slot_ty[rs + k], k) {
                                Option::Some(a) => a < args.len() && x64_leaks(tys, cx, b, &args[a]),
                                Option::None => true,
                            },
                            _ => true,
                        };
                        if reaches && tys.has_ref(cx.slot_ty[rs + k]) && !cx.frame_ref[rs + k] {
                            cx.frame_ref[rs + k] = true;
                            changed = true;
                        }
                    }
                }
                rs += nres;
            }
            match &mb.term {
                Term::Jump(e) => {
                    if x64_flow_edge(tys, cx, blk_ids, b, e) { changed = true; }
                }
                Term::Branch(_, t, f) => {
                    if x64_flow_edge(tys, cx, blk_ids, b, t) { changed = true; }
                    if x64_flow_edge(tys, cx, blk_ids, b, f) { changed = true; }
                }
                Term::Switch(_, cases, def) => {
                    for i in 0usize..cases.entries.len() {
                        if x64_flow_edge(tys, cx, blk_ids, b, &cases.entries[i].1) { changed = true; }
                    }
                    if x64_flow_edge(tys, cx, blk_ids, b, def) { changed = true; }
                }
                _ => {}
            }
        }
    }
}

/// The Core0 site registered at program point `(blk, at)`.
fn x64_core_site(core_fun: &FunArena<CoreDX>, blk: u32, at: u32) -> Option<u32> with trap {
    for i in 0usize..core_fun.sites.entries.len() {
        let pt = core_fun.sites.entries[i].1;
        if pt.blk == blk && pt.at == at {
            return Option::Some(core_fun.sites.entries[i].0);
        }
    }
    Option::None
}

fn x64_set_off(offs: &mut Vec<usize>, i: usize, off: usize) with trap {
    offs.update(i, |x| *x = off);
}

/// The words of a value of type `t` in the parameter registers from word `k` on, or `Option::None`
/// for a type outside shape v1.
fn x64_value(tys: &XTypes, t: u32, k: u64) -> Option<X64Value> with Alloc + trap {
    let Option::Some(shape) = x64_shape_of(tys, t) else {
        return Option::None;
    };
    let mut regs: Vec<u32> = Vec::new();
    for j in 0usize..(tys.words(t) as usize) {
        regs.push(x64_param_reg(k + (j as u64)));
    }
    Option::Some(X64Value { shape, regs })
}

/// Fills the shape-v1 fields of `lay`, or returns why the function does not have that shape. `g`
/// holds the body, whose offsets move by the prologue length `plen`.
fn x64_describe(
    lay: &mut X64FunLayout,
    tys: &XTypes,
    cx: &FnCtx,
    sig: &FnSig,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    blk_ids: &[u32],
    g: &Gen,
    blk_off: &Vec<usize>,
    ud2_off: &Vec<u32>,
    plen: usize,
    touch: bool,
) -> Result<(), String> with Alloc + trap {
    if !sig.reg_abi {
        return Result::Err(String::from_str("the signature does not use the register ABI"));
    }
    if lay.frame > X64_MAX_SUB_FRAME {
        return Result::Err(String::from_str("the stack frame is larger than 4096 bytes"));
    }
    if touch {
        return Result::Err(String::from_str("the prologue touches the stack (a caller with a frame over 1024 bytes)"));
    }
    if g.edge_converts {
        return Result::Err(String::from_str("a block edge converts a value"));
    }
    for b in 0usize..mir_fun.blocks.entries.len() {
        if let Term::Switch(_, _, _) = &mir_fun.blocks.entries[b].1.term {
            return Result::Err(String::from_str("a switch"));
        }
    }
    let outside = "a parameter or result type outside shape v1";
    let mut k: u64 = 0u64;
    for i in 0usize..sig.params.len() {
        let Option::Some(v) = x64_value(tys, sig.params[i], k) else {
            return Result::Err(String::from_str(outside));
        };
        k += tys.words(sig.params[i]);
        lay.params.push(v);
    }
    let Option::Some(ret) = x64_shape_of(tys, sig.rets[0usize]) else {
        return Result::Err(String::from_str(outside));
    };
    lay.ret = ret;
    for b in 0usize..blk_ids.len() {
        if !x64_reg_entry(tys, cx, b) {
            return Result::Err(String::from_str("a block takes more than 9 words"));
        }
        let mut params: Vec<X64Value> = Vec::with_capacity(cx.blk_np[b]);
        let mut w: u64 = 0u64;
        for i in 0usize..cx.blk_np[b] {
            let t = cx.slot_ty[cx.blk_base[b] + i];
            let Option::Some(v) = x64_value(tys, t, w) else {
                return Result::Err(String::from_str("a block parameter type outside shape v1"));
            };
            w += tys.words(t);
            params.push(v);
        }
        lay.blocks.push(X64BlockLayout { id: blk_ids[b], off: u32::truncate(plen + blk_off[b]), params });
    }
    for i in 0usize..g.traps.len() {
        let Option::Some(site) = g.trap_core[i] else {
            return Result::Err(String::from_str("a runtime check without a Core0 site"));
        };
        lay.traps.push(X64TrapLayout {
            off: u32::truncate(plen) + ud2_off[i],
            kind: g.traps[i].kind,
            site,
        });
    }
    Result::Ok(())
}

/// Compiles one function into a `Gen` holding its complete code, with `call_fix` and `ro_fix`
/// positions relative to the function start, and its layout record. The record's `file_off`,
/// `vaddr` and `len` are left to the linker.
fn x64_compile_fun(
    tys: &mut XTypes,
    ro: &mut Rodata,
    core_out: &CoreElabOutput,
    res: &CoreMirLoweringResult,
    sigs: &[FnSig],
    si: usize,
    ty_map: &Vec<u32>,
) -> Result<(Gen, X64FunLayout), String> with Alloc + div + trap {
    let sig = &sigs[si];
    let core_fun: &FunArena<CoreDX> = &core_out.prog.funs.entries[sig.core_idx].1;
    let mir_fun = &res.funs[sig.lf].mir_fun;

    let mut g = Gen::new(sig.fid);
    // The return buffer pointer of the memory ABI.
    let sret = if sig.reg_abi { Mem { base: REG_RBP, disp: 0i32 - 8i32 } } else { g.alloc(1u64) };
    let mut cx = x64_assign_slots(&mut g, tys, ty_map, core_fun, mir_fun)?;
    let mut blk_ids: Vec<u32> = Vec::with_capacity(mir_fun.blocks.entries.len());
    for bi in 0usize..mir_fun.blocks.entries.len() {
        blk_ids.push(mir_fun.blocks.entries[bi].0);
    }
    let Option::Some(entry) = x64_entry_index(mir_fun) else {
        return Result::Err(String::from_str("function has no entry block"));
    };
    if cx.blk_np[entry] != sig.params.len() {
        return Result::Err(String::from_str("entry block does not match the signature"));
    }
    x64_provenance(tys, &mut cx, sigs, sig, mir_fun, blk_ids.as_slice(), entry);
    x64_share_slots(&mut g, tys, &mut cx, mir_fun, blk_ids.as_slice());

    // The entry block comes first, so that the prologue falls into it.
    let mut blk_off: Vec<usize> = Vec::with_capacity(blk_ids.len());
    for _ in 0usize..blk_ids.len() {
        blk_off.push(0usize);
    }
    for k in 0usize..blk_ids.len() {
        let bi = if k == 0usize { entry } else if k <= entry { k - 1usize } else { k };
        cx.cur = bi;
        x64_set_off(&mut blk_off, bi, g.code.len());
        x64_block_head(&mut g, tys, &cx, bi);
        let mb = &mir_fun.blocks.entries[bi].1;
        let mut rs = cx.blk_base[bi] + cx.blk_np[bi];
        for ii in 0usize..mb.body.len() {
            let nres = mb.body[ii].1.len();
            g.cur_site = x64_core_site(core_fun, blk_ids[bi], u32::truncate(ii));
            x64_inst(&mut g, tys, ro, &cx, core_out, sigs, &mb.body[ii].0, rs, nres)?;
            rs += nres;
        }
        g.cur_site = x64_core_site(core_fun, blk_ids[bi], u32::truncate(mb.body.len()));
        x64_term(&mut g, tys, ro, &cx, sig, sret, blk_ids.as_slice(), &mb.term)?;
    }

    // Out-of-line `ud2` trap stubs.
    let mut table = TrapTable::new();
    let Result::Ok(stubs) = emit_trap_stubs(u32::truncate(g.code.len()), g.traps.as_slice(), &mut table)
    else {
        return Result::Err(String::from_str("trap stub emission failed"));
    };
    let mut ud2_off: Vec<u32> = Vec::with_capacity(stubs.len());
    for i in 0usize..stubs.len() {
        ud2_off.push(stubs[i].ud2_off);
        for k in 0usize..stubs[i].bytes.len() {
            g.code.push(stubs[i].bytes[k]);
        }
    }
    for i in 0usize..g.trap_fix.len() {
        let (pos, ti) = g.trap_fix[i];
        x64_patch_rel32(&mut g.code, pos, stubs[ti].stub_entry_off as usize);
    }
    for i in 0usize..g.jmp_fix.len() {
        let (pos, tb) = g.jmp_fix[i];
        x64_patch_rel32(&mut g.code, pos, blk_off[tb]);
    }

    // Prologue: the frame, then the entry block. Under the memory ABI it first stores the return
    // buffer and brings the arguments to where the entry block expects its parameters.
    let raw = g.frame_used + g.out_words * 8u64;
    if g.frame_overflow || g.out_words > X64_MAX_FRAME_BYTES / 8u64 || raw > X64_MAX_FRAME_BYTES {
        return Result::Err(String::from_str("stack frame exceeds the 4 MiB limit"));
    }
    let frame = u32::truncate((raw + 15u64) / 16u64 * 16u64);
    // A callee's pushes could step over the guard below an untouched frame: touch a large one.
    let touch = frame <= X64_MAX_SUB_FRAME && frame > X64_PROBE_THRESHOLD_BYTES
        && g.call_fix.len() > 0usize;
    let mut p = Gen::new(sig.fid);
    p.enter(frame, touch);
    if !sig.reg_abi {
        p.store(sret, REG_RDI);
        let in_regs = x64_reg_entry(tys, &cx, entry);
        let mut off: u64 = 0u64;
        for i in 0usize..cx.blk_np[entry] {
            let s = cx.blk_base[entry] + i;
            let words = tys.words(cx.slot_ty[s]);
            let src = Mem { base: REG_RBP, disp: 16i32 }.at(off * 8u64);
            if in_regs {
                for j in 0usize..(words as usize) {
                    p.load(x64_param_reg(off + (j as u64)), src.at((j as u64) * 8u64));
                }
            } else {
                p.copy_words(cx.mem(s), src, words);
            }
            off += words;
        }
    }
    if p.bad_encoding || g.bad_encoding {
        return Result::Err(String::from_str("instruction encoding failed"));
    }

    let plen = p.code.len();
    for i in 0usize..g.code.len() {
        p.code.push(g.code[i]);
    }
    for i in 0usize..g.call_fix.len() {
        p.call_fix.push((plen + g.call_fix[i].0, g.call_fix[i].1));
    }
    for i in 0usize..g.ro_fix.len() {
        p.ro_fix.push((plen + g.ro_fix[i].0, g.ro_fix[i].1));
    }
    for i in 0usize..g.traps.len() {
        p.traps.push(g.traps[i]);
    }

    let mut lay = X64FunLayout {
        name: sig.name.clone(),
        fid: sig.fid,
        file_off: 0u64,
        vaddr: 0u64,
        len: 0u64,
        not_v1: String::new(),
        frame,
        params: Vec::new(),
        ret: X64Shape::Unit,
        entry: blk_ids[entry],
        blocks: Vec::new(),
        traps: Vec::new(),
    };
    if let Result::Err(why) = x64_describe(&mut lay, tys, &cx, sig, mir_fun, blk_ids.as_slice(), &g, &blk_off, &ud2_off, plen, touch) {
        lay.not_v1 = why;
        lay.params = Vec::new();
        lay.blocks = Vec::new();
        lay.traps = Vec::new();
    }
    Result::Ok((p, lay))
}

fn x64_patch_u64(buf: &mut Vec<u8>, pos: usize, v: u64) with trap {
    for k in 0usize..8usize {
        x64_patch_u8(buf, pos + k, u8::truncate(v >> (8u32 * u32::truncate(k))));
    }
}

/// `_start`: call `main`, then `exit_group` with its `u8` result (or 0 for `()`).
fn x64_start(main_returns_byte: bool) -> Gen with Alloc + trap {
    let mut g = Gen::new(FunId::from_raw(0u64));
    // `xor ebp, ebp`
    g.byte(0x31u8);
    g.byte(0xedu8);
    // The kernel enters with `rsp` 16-byte aligned, as a call expects.
    g.call_fix_here(0usize);
    if main_returns_byte {
        g.mov(REG_RDI, REG_RAX);
    } else {
        g.mov_imm(REG_RDI, 0u64);
    }
    g.mov_imm(REG_RAX, 231u64);
    emit_syscall(&mut g.code);
    emit_ud2(&mut g.code);
    g
}

/// Whether `op` is the literal discriminant `discr` that leads every enum `make`.
fn x64_is_discr(op: &Opnd<MirD<DefaultOracle, EmptyExts>>, discr: u64) -> bool {
    match op {
        Opnd::Lit(v) => match v {
            MirValX::Word64(w, n) => *w == W::W64 && *n == discr,
            _ => false,
        },
        _ => false,
    }
}

/// Marks the enum types (their union payload slots may take a literal of another type) and rejects
/// the `tag` reads Core0 elaboration emits where no enum is involved: a pattern on a struct or
/// tuple, and `==` on a struct or payload enum, which would compare only the first word.
fn x64_check_tags(
    tys: &mut XTypes,
    core_fun: &FunArena<CoreDX>,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    ty_map: &Vec<u32>,
) -> Result<(), String> with Alloc + trap {
    if core_fun.blocks.entries.len() != mir_fun.blocks.entries.len() {
        return Result::Ok(());
    }
    for bi in 0usize..mir_fun.blocks.entries.len() {
        let cb = &core_fun.blocks.entries[bi].1;
        let mb = &mir_fun.blocks.entries[bi].1;
        if cb.body.len() != mb.body.len() {
            return Result::Ok(());
        }
        // Per block-local result: its type, whether it is the `tag` of a multi-word value, and
        // whether a `make` built it without a leading discriminant.
        let mut res_tys: Vec<u32> = Vec::new();
        let mut res_wide: Vec<bool> = Vec::new();
        let mut res_plain: Vec<bool> = Vec::new();
        for ii in 0usize..mb.body.len() {
            let mut wide = false;
            let mut plain = false;
            if let Inst::Op(op, args) = &mb.body[ii].0 {
                match *op {
                    MirOpX::Make(_, discr) => {
                        if discr > 0u64 && cb.body[ii].1.len() > 0usize {
                            let t = ty_map[cb.body[ii].1[0usize].index() as usize];
                            tys.tys[t as usize].is_enum = true;
                        }
                        plain = !(args.len() > 0usize && x64_is_discr(&args[0usize], discr));
                    }
                    MirOpX::Tag => {
                        if args.len() == 1usize {
                            let mut src: Option<u32> = Option::None;
                            match &args[0usize] {
                                Opnd::Param(k) => {
                                    src = Option::Some(ty_map[cb.params[*k as usize].index() as usize]);
                                }
                                Opnd::Res(r) => {
                                    if res_plain[*r as usize] {
                                        return Result::Err(String::from_str("`match` or `==` on a struct or tuple is not supported (Core0 elaboration reads it as an enum tag)"));
                                    }
                                    src = Option::Some(res_tys[*r as usize]);
                                }
                                Opnd::Lit(_) => {}
                            }
                            if let Option::Some(t) = src {
                                tys.tys[t as usize].is_enum = true;
                                wide = tys.words(t) > 1u64;
                            }
                        }
                    }
                    MirOpX::Cmp(rel, _, _) => {
                        if (rel == CmpRel::Eq || rel == CmpRel::Ne) && args.len() == 2usize {
                            let a = match &args[0usize] { Opnd::Res(r) => res_wide[*r as usize], _ => false };
                            let b = match &args[1usize] { Opnd::Res(r) => res_wide[*r as usize], _ => false };
                            if a && b {
                                return Result::Err(String::from_str("`==` on a struct or an enum with fields is not supported (Core0 elaboration compares only the first word)"));
                            }
                        }
                    }
                    _ => {}
                }
            }
            for k in 0usize..cb.body[ii].1.len() {
                res_tys.push(ty_map[cb.body[ii].1[k].index() as usize]);
                res_wide.push(wide);
                res_plain.push(plain);
            }
        }
    }
    Result::Ok(())
}

fn x64_link(
    tys: &mut XTypes,
    core_out: &CoreElabOutput,
    res: &CoreMirLoweringResult,
) -> Result<X64CompileResult, String> with Alloc + div + trap {
    let order = x64_reachable(res)?;
    let mut sigs: Vec<FnSig> = Vec::with_capacity(order.len());
    let mut ty_maps: Vec<Vec<u32>> = Vec::with_capacity(order.len());
    for i in 0usize..order.len() {
        match x64_signature(tys, core_out, res, order[i]) {
            Result::Ok(pair) => {
                let (sig, ty_map) = pair;
                sigs.push(sig);
                ty_maps.push(ty_map);
            }
            Result::Err(e) => {
                let mut m = String::from_str("in `");
                m.push_str(res.funs[order[i]].sym_name.as_str());
                m.push_str("`: ");
                m.push_str(e.as_str());
                return Result::Err(m);
            }
        }
    }

    for si in 0usize..sigs.len() {
        let core_fun = &core_out.prog.funs.entries[sigs[si].core_idx].1;
        if let Result::Err(e) = x64_check_tags(tys, core_fun, &res.funs[sigs[si].lf].mir_fun, &ty_maps[si]) {
            let mut m = String::from_str("in `");
            m.push_str(sigs[si].name.as_str());
            m.push_str("`: ");
            m.push_str(e.as_str());
            return Result::Err(m);
        }
    }

    // `main` is `sigs[0]`: no parameters, returning `u8` or `()`.
    if sigs[0usize].params.len() != 0usize || sigs[0usize].rets.len() != 1usize {
        return Result::Err(String::from_str("`main` must take no parameters"));
    }
    let main_byte = tys.shape(sigs[0usize].rets[0usize]) == XShape::Word(W::W8);
    if !main_byte && tys.shape(sigs[0usize].rets[0usize]) != XShape::Zero {
        return Result::Err(String::from_str("`main` must return `u8` or `()`"));
    }

    let mut ro = Rodata { bytes: Vec::new(), ptr_fix: Vec::new() };
    let start = x64_start(main_byte);
    let mut code: Vec<u8> = Vec::new();
    for i in 0usize..start.code.len() {
        code.push(start.code[i]);
    }
    let mut call_fix: Vec<(usize, usize)> = Vec::new();
    let mut ro_fix: Vec<(usize, u64)> = Vec::new();
    for i in 0usize..start.call_fix.len() {
        call_fix.push((start.call_fix[i].0, start.call_fix[i].1));
    }
    let mut fn_off: Vec<usize> = Vec::with_capacity(sigs.len());
    let mut fn_len: Vec<usize> = Vec::with_capacity(sigs.len());
    let mut layouts: Vec<X64FunLayout> = Vec::with_capacity(sigs.len());
    let mut trap_sites: usize = 0usize;
    for si in 0usize..sigs.len() {
        let pair = match x64_compile_fun(tys, &mut ro, core_out, res, sigs.as_slice(), si, &ty_maps[si]) {
            Result::Ok(pair) => pair,
            Result::Err(e) => {
                let mut m = String::from_str("in `");
                m.push_str(sigs[si].name.as_str());
                m.push_str("`: ");
                m.push_str(e.as_str());
                return Result::Err(m);
            }
        };
        let (f, record) = pair;
        while code.len() % 16usize != 0usize {
            code.push(0xccu8);
        }
        let base = code.len();
        fn_off.push(base);
        fn_len.push(f.code.len());
        let mut lay = record;
        lay.file_off = X64_TEXT_OFF + (base as u64);
        lay.vaddr = X64_TEXT_VADDR + (base as u64);
        lay.len = f.code.len() as u64;
        layouts.push(lay);
        trap_sites += f.traps.len();
        for i in 0usize..f.code.len() {
            code.push(f.code[i]);
        }
        for i in 0usize..f.call_fix.len() {
            call_fix.push((base + f.call_fix[i].0, f.call_fix[i].1));
        }
        for i in 0usize..f.ro_fix.len() {
            ro_fix.push((base + f.ro_fix[i].0, f.ro_fix[i].1));
        }
    }
    if code.len() > 0x4000_0000usize {
        return Result::Err(String::from_str("program is too large"));
    }

    let text_len = code.len() as u64;
    let ro_off = (text_len + X64_PAGE - 1u64) / X64_PAGE * X64_PAGE;
    let ro_vaddr = X64_TEXT_VADDR + ro_off;
    for i in 0usize..call_fix.len() {
        x64_patch_rel32(&mut code, call_fix[i].0, fn_off[call_fix[i].1]);
    }
    for i in 0usize..ro_fix.len() {
        x64_patch_u64(&mut code, ro_fix[i].0, ro_vaddr + ro_fix[i].1);
    }
    for i in 0usize..ro.ptr_fix.len() {
        let (pos, target) = ro.ptr_fix[i];
        x64_patch_u64(&mut ro.bytes, pos, ro_vaddr + target);
    }

    let mut symbols: Vec<ObjSymbol> = Vec::with_capacity(sigs.len() + 1usize);
    symbols.push(ObjSymbol {
        id: SymId(0u32),
        name: String::from_str("_start"),
        section: Option::Some(0u32),
        offset: 0u64,
        size: start.code.len() as u64,
        bind: ObjSymBind::Global,
        kind: ObjSymKind::Func,
        defined: true,
        fun_id: Option::None,
        ext_id: Option::None,
    });
    for si in 0usize..sigs.len() {
        symbols.push(ObjSymbol {
            id: SymId(u32::truncate(si) + 1u32),
            name: sigs[si].name.clone(),
            section: Option::Some(0u32),
            offset: fn_off[si] as u64,
            size: fn_len[si] as u64,
            bind: ObjSymBind::Global,
            kind: ObjSymKind::Func,
            defined: true,
            fun_id: Option::Some(sigs[si].fid),
            ext_id: Option::None,
        });
    }

    let code_bytes = code.len();
    let mut segments: Vec<ElfExecSegment> = Vec::with_capacity(2usize);
    segments.push(ElfExecSegment {
        vaddr: X64_TEXT_VADDR,
        file_off: X64_TEXT_OFF,
        file_size: text_len,
        mem_size: text_len,
        align: X64_PAGE,
        perm: SegPerm::RX,
        bytes: code,
    });
    if ro.bytes.len() > 0usize {
        let n = ro.bytes.len() as u64;
        segments.push(ElfExecSegment {
            vaddr: ro_vaddr,
            file_off: X64_TEXT_OFF + ro_off,
            file_size: n,
            mem_size: n,
            align: X64_PAGE,
            perm: SegPerm::R,
            bytes: ro.bytes.clone(),
        });
    }
    let layout = ElfExecLayout {
        arch: ObjArch::X64,
        entry_vaddr: X64_TEXT_VADDR,
        stack_bytes: X64_STACK_BYTES,
        segments,
        symbols,
        debug_sites: Vec::new(),
    };
    let Result::Ok(exe_bytes) = write_elf64_exec(&layout) else {
        return Result::Err(String::from_str("ELF writer rejected the layout"));
    };
    Result::Ok(X64CompileResult {
        exe_bytes,
        fun_count: sigs.len(),
        code_bytes,
        trap_sites,
        mir_funs_ok: res.mir_funs_ok,
        mir_core_funs: res.core_funs,
        layouts,
        err: String::new(),
    })
}

fn x64_failed(res: &CoreMirLoweringResult, err: String) -> X64CompileResult {
    X64CompileResult {
        exe_bytes: Vec::new(),
        fun_count: 0usize,
        code_bytes: 0usize,
        trap_sites: 0usize,
        mir_funs_ok: res.mir_funs_ok,
        mir_core_funs: res.core_funs,
        layouts: Vec::new(),
        err,
    }
}

/// Appends ` in <header>` for every Core0 function that did not lower.
fn x64_name_unlowered(core_out: &CoreElabOutput, res: &CoreMirLoweringResult, m: &mut String) with Alloc + trap {
    for fi in 0usize..core_out.prog.funs.entries.len() {
        let mut lowered = false;
        for i in 0usize..res.funs.len() {
            if res.funs[i].core_fun_idx == fi {
                lowered = true;
                break;
            }
        }
        if !lowered {
            let fid = core_out.prog.funs.entries[fi].0;
            for ni in 0usize..core_out.names.entries.len() {
                if core_out.names.entries[ni].0 == fid {
                    if let Option::Some(h) = &core_out.names.entries[ni].1.fn_header {
                        m.push_str(" in `");
                        m.push_str(h.as_str());
                        m.push('`');
                    }
                }
            }
        }
    }
}

/// Writes the listing of the layout records to `$TL_X64_LAYOUT`, when that is set.
fn x64_dump_layout(out: X64CompileResult) -> X64CompileResult with World + Alloc + div + trap {
    let path = match env::var("TL_X64_LAYOUT") {
        Result::Ok(p) => p,
        Result::Err(_) => String::new(),
    };
    if path.is_empty() {
        return out;
    }
    let text = x64_layout_text(out.layouts.as_slice(), out.exe_bytes.as_slice());
    if fs_write(path.as_str(), text.as_str().as_bytes()).is_ok() {
        return out;
    }
    let mut failed = out;
    failed.exe_bytes = Vec::new();
    failed.err = String::from_str("failed to write the layout listing to $TL_X64_LAYOUT");
    failed
}

/// Compiles the crate in `core_out` to a static x86_64 Linux executable. `err` is empty exactly
/// when `exe_bytes` holds the image.
pub fn compile_core_to_x64_linux_elf(core_out: &CoreElabOutput) -> X64CompileResult
    with Alloc + div + trap + World
{
    let no_sites: Vec<(FunId, u32, DeclHash)> = Vec::new();
    let res = run_real_core_to_mir_lowering(core_out, no_sites.as_slice());
    if core_out.error_count > 0usize {
        // A partial Core0 program would run with operations missing.
        return x64_failed(&res, String::from_str("Core0 elaboration reported errors; refusing to emit code"));
    }
    if res.mir_funs_ok != res.core_funs || res.funs.len() != res.core_funs {
        let mut m = String::from_str("Core to MIR lowering failed");
        x64_name_unlowered(core_out, &res, &mut m);
        m.push_str(": ");
        m.push_str(res.first_err.as_str());
        return x64_failed(&res, m);
    }
    let mut tys = XTypes::new();
    match x64_link(&mut tys, core_out, &res) {
        Result::Ok(out) => x64_dump_layout(out),
        Result::Err(e) => x64_failed(&res, e),
    }
}

/// Writes `bytes` to `path` with mode `0o755`. An existing regular file is replaced so that the
/// mode applies; special files are never unlinked.
pub fn x64_write_executable(path: &str, bytes: &[u8]) -> (ok: bool) with World + Alloc + div {
    if let Result::Ok(fd) = open(path.as_bytes()) {
        if let Result::Ok(md) = fstat(fd) {
            if md.is_file {
                let _ = remove_file(path);
            }
        }
        let _ = close(fd);
    }
    let Result::Ok(fd) = open_with(path.as_bytes(), OpenFlags::create_trunc(), 0o755u32) else {
        return false;
    };
    let wrote = write_all(fd, bytes).is_ok();
    let closed = close(fd).is_ok();
    wrote && closed
}
