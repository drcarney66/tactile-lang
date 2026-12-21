//! Unified `Core0 -> NoTrap MIR -> A64Phys -> Mach-O + 4-Stage PCC` Leaf Compiler
//! (`compiler/driver/a64_opt_cert.tl`).
//!
//! ZERO surface-AST readers, ZERO shape templates, ZERO hardcoded names:
//! 1. `run_real_core_to_mir_lowering` runs `compiler/elab/frame.tl`, `compiler/lower/{notrap,lower}.tl`,
//!    and `machine/a64/{isel,ra,frame}.tl` over every `FunArena<CoreDX>` in `core_out`, retaining every
//!    lowered `FunArena<MirDX>` (never discarding `lower_core_fun`'s output!).
//! 2. `try_emit_certified_a64_from_core_mir` lowers any pure leaf `FunArena<CoreDX>` + `FunArena<MirDX>`
//!    (including post-`[pipeline] mir` rewrites) directly into block-argument SSA, applies textbook CFG
//!    and SSA passes (empty-block folding, loop rotation, shifted-add fusion, DCE, single-pred CSE,
//!    fallthrough ordering), drives every trapping op through `compiler/lower/notrap.tl` using only real
//!    kernel-admitted `DeclHash`es, allocates registers, emits A64 machine words via `machine/a64/emit.tl`,
//!    and extracts 4-stage `PccFunArtifact`s + `CoreExpr` contract metadata directly from `Core0`.

use crate::pcc_emit::{
    PccBlock, PccEdge, PccFunArtifact, PccInst, PccOp, PccOpnd, PccTerm, PccWalkEntry,
};
use crate::prove_synth::{
    KernelFnBinding, TactileBranchGuard, TactileContractProofKind, TactileLoopAccumOp, TactileLoopDir,
    TactileLoopProofMeta, push_u64_dec,
};
use compiler::elab::core_build::{CoreElabOutput, ty_is_type_list};
use compiler::lower::lower::{CoreToMirConfig, convert_fun_dialect, lower_core_fun};
use compiler::lower::notrap::{FunNoTrapSet, LoweredCheckOp, NoTrapEntry, lower_trapping_core_op};
use compiler::model::theorems::{TranslateLemmaKind, select_op_translate_lemma};
use door::types::DeclHash;
use ir::dialect::{
    Bin, BitSet, CmpRel, CoreDX, CoreOp, DefaultOracle, FunId, PrimKey, Pt, Radix, Sg, TyIx,
    TyShape, Val, W,
};
use ir::fun::{CoreExpr, CoreOpnd, FunArena, Inst, NoTrap, Opnd, SpecOp, Term};
use ir::pass::Diag;
use ir::prog::MachIfaces;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::trap::TrapKind;
use machine::a64::dialect::A64CondX;
use machine::a64::emit::{
    EmittedFun, LayoutWitnessX, encode_add_sub_imm, encode_alu_reg, encode_alu_reg_shifted,
    encode_b, encode_b_cond, encode_cbz_cbnz, encode_cond_sel, encode_ldst_reg, encode_ldst_uoff,
    encode_madd_msub, encode_mov_reg, encode_movz, encode_ret,
};
use machine::a64::frame::FrameLayout;
use machine::a64::ra::CalleeSaveRecordX;
use machine::a64::trap::{PendingTrapSite, TrapTable, emit_trap_stubs};
use machine::mir::dialect::{MirD, MirDX, MirOpX, MirValX};
use machine::mir::layout::{LayoutId, ScalarKind, TypeDesc, build_layout_table};
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::default::Default;
use std::effect::Steps;
use tcb::spec::abi::layout_wf::ReprAttr;
use tcb::spec::obj::image::ObjOs;

// ---- Real `compiler/lower/{notrap,lower}.tl` + `machine/a64/{isel,ra,frame}` Driver -----------------

/// One `Core0` function lowered to `FunArena<MirDX>` by `compiler/lower/lower.tl::lower_core_fun`.
pub struct LoweredMirFun {
    pub fid: FunId,
    pub sym_name: String,
    pub short_name: String,
    pub core_fun_idx: usize,
    pub mir_fun: FunArena<MirD<DefaultOracle, EmptyExts>>,
    pub notrap_facts_cited: usize,
    pub has_trap_eff: bool,
    pub is_proved: bool,
    pub is_leaf_candidate: bool,
}

impl Drop for LoweredMirFun {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LoweredMirFun {
            fid: _,
            sym_name,
            short_name,
            core_fun_idx: _,
            mir_fun,
            notrap_facts_cited: _,
            has_trap_eff: _,
            is_proved: _,
            is_leaf_candidate: _,
        } = self;
        let _ = (sym_name, short_name, mir_fun);
    }
}

/// Complete output of `run_real_core_to_mir_lowering`, retaining every lowered `FunArena<MirDX>`.
pub struct CoreMirLoweringResult {
    pub core_funs: usize,
    pub mir_funs_ok: usize,
    pub notrap_facts_cited: usize,
    pub funs: Vec<LoweredMirFun>,
    pub first_err: String,
}

impl Drop for CoreMirLoweringResult {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreMirLoweringResult { core_funs: _, mir_funs_ok: _, notrap_facts_cited: _, funs, first_err } = self;
        let _ = (funs, first_err);
    }
}

fn core_header_to_sym_and_short(header: &str, fallback_idx: usize) -> (String, String) with Alloc {
    let raw = if header.starts_with("crate::") {
        let bs = header.as_bytes();
        let mut s = String::with_capacity(bs.len() - 7usize);
        for i in 7usize..bs.len() {
            s.push(bs[i] as char);
        }
        s
    } else if !header.is_empty() {
        String::from_str(header)
    } else {
        let mut s = String::from_str("fn_");
        push_u64_dec(&mut s, fallback_idx as u64);
        s
    };
    let bs = raw.as_bytes();
    let mut sym = String::with_capacity(bs.len());
    let mut last_sep: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len()
        decreases bs.len() - i
    {
        if i + 1usize < bs.len() && bs[i] == b':' && bs[i + 1usize] == b':' {
            sym.push('_');
            sym.push('_');
            i += 2usize;
            last_sep = i;
        } else {
            sym.push(bs[i] as char);
            i += 1usize;
        }
    }
    let mut short_nm = String::with_capacity(bs.len() - last_sep);
    for j in last_sep..bs.len() {
        short_nm.push(bs[j] as char);
    }
    (sym, short_nm)
}

fn ty_shape_to_type_desc(sh: &TyShape, ti: usize) -> TypeDesc with Alloc {
    match sh {
        TyShape::Unit | TyShape::Tok => TypeDesc::Scalar(ScalarKind::Unit),
        TyShape::Bool => TypeDesc::Scalar(ScalarKind::Bool),
        TyShape::Word(W::W8) => TypeDesc::Scalar(ScalarKind::U8),
        TyShape::Word(W::W16) => TypeDesc::Scalar(ScalarKind::U16),
        TyShape::Word(W::W32) => TypeDesc::Scalar(ScalarKind::U32),
        TyShape::Word(W::W64) => TypeDesc::Scalar(ScalarKind::U64),
        TyShape::Ptr | TyShape::Fn => TypeDesc::Scalar(ScalarKind::Ptr),
        TyShape::Slice(el) => {
            if (el.index() as usize) < ti {
                TypeDesc::Slice { elem: el.index() }
            } else {
                TypeDesc::Scalar(ScalarKind::Ptr)
            }
        }
        TyShape::Arr(el, count) => {
            if (el.index() as usize) < ti {
                TypeDesc::Array { elem: el.index(), count: *count }
            } else {
                TypeDesc::Scalar(ScalarKind::U64)
            }
        }
        TyShape::Agg(r) => {
            let rlen = r.len();
            let mut fields: Vec<u32> = Vec::with_capacity(rlen);
            let mut ok = true;
            for fi in 0usize..rlen {
                match r.get(fi) {
                    Option::Some(tyx) => {
                        if (tyx.index() as usize) < ti {
                            fields.push(tyx.index());
                        } else {
                            ok = false;
                        }
                    }
                    Option::None => {
                        ok = false;
                    }
                }
            }
            if ok && !fields.is_empty() {
                TypeDesc::Struct { repr: ReprAttr::Natural(1u64), fields }
            } else {
                TypeDesc::Scalar(ScalarKind::U64)
            }
        }
        TyShape::Param(_) => TypeDesc::Scalar(ScalarKind::U64),
    }
}

/// Runs the real compiled `compiler/lower/{notrap,lower}.tl` pass over every `Core0` function
/// in `core_out`, keeping every lowered `FunArena<MirDX>` (never discarding `lower_core_fun`'s output!).
/// Elides a trapping op at `(fid, site)` ONLY when `site_notrap_hashes` carries an explicit
/// kernel-admitted `(fid, site, DeclHash)` entry AND `!fun.spec.contract.rows.has_trap` (Rule 1).
pub fn run_real_core_to_mir_lowering(
    core_out: &CoreElabOutput,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
) -> CoreMirLoweringResult with Alloc + div + trap {
    let ifaces = MachIfaces::new();
    let core_funs = core_out.prog.funs.entries.len();
    let mut mir_funs_ok: usize = 0usize;
    let mut notrap_facts_cited: usize = 0usize;
    let mut lowered_funs: Vec<LoweredMirFun> = Vec::with_capacity(core_funs);
    let mut first_err = String::new();

    for fi in 0usize..core_funs {
        let fid = core_out.prog.funs.entries[fi].0;
        let fun: &FunArena<CoreDX> = &core_out.prog.funs.entries[fi].1;
        let ntys = fun.spec.types.len();
        let mut descs: Vec<TypeDesc> = Vec::with_capacity(ntys);
        let mut ty_map: Vec<LayoutId> = Vec::with_capacity(ntys);
        for ti in 0usize..ntys {
            let desc = match fun.spec.types.get(ti) {
                // A type list has no bytes.
                Option::Some(_) if ty_is_type_list(fun.spec.types.as_slice(), TyIx::new(u32::truncate(ti))) => {
                    TypeDesc::Scalar(ScalarKind::Unit)
                }
                Option::Some(sh) => ty_shape_to_type_desc(sh, ti),
                Option::None => TypeDesc::Scalar(ScalarKind::U64),
            };
            descs.push(desc);
            ty_map.push(LayoutId(u32::truncate(ti)));
        }
        let Result::Ok(lt) = build_layout_table(descs.as_slice()) else {
            if first_err.is_empty() { first_err.push_str("layout table construction failed"); }
            continue;
        };
        let has_trap_eff = fun.spec.contract.rows.has_trap;
        let mut nt = FunNoTrapSet::empty(fid);
        let mut fn_cited_count: usize = 0usize;
        if !has_trap_eff {
            for hi in 0usize..site_notrap_hashes.len() {
                if site_notrap_hashes[hi].0 == fid {
                    let sid = site_notrap_hashes[hi].1;
                    let sh = site_notrap_hashes[hi].2;
                    let _ = nt.insert(NoTrapEntry {
                        fact: NoTrap { fun: fid, site: sid },
                        proof_hash: sh,
                        per_site_trap_fn: false,
                    });
                    fn_cited_count += 1usize;
                }
            }
        }
        // Check whether every trapping CoreOp site in `fun` is covered by a per-site `NoTrap` citation.
        let mut all_trapping_sites_covered = !has_trap_eff;
        for bi in 0usize..fun.blocks.entries.len() {
            let blk_id = fun.blocks.entries[bi].0;
            let blk = &fun.blocks.entries[bi].1;
            for ii in 0usize..blk.body.len() {
                if let Inst::Op(t, _) = &blk.body[ii].0 {
                    if select_op_translate_lemma(t.op, has_trap_eff) == TranslateLemmaKind::ChkSafe {
                        let mut covered = false;
                        for si in 0usize..fun.sites.entries.len() {
                            if fun.sites.entries[si].1 == Pt::new(blk_id, u32::truncate(ii)) {
                                if nt.has_site(fun.sites.entries[si].0) {
                                    covered = true;
                                }
                                break;
                            }
                        }
                        if !covered {
                            all_trapping_sites_covered = false;
                        }
                    }
                }
            }
        }
        let fn_elide = !has_trap_eff && fn_cited_count > 0usize;
        let mut cfg = CoreToMirConfig::default();
        cfg.target_os = ObjOs::MacOs;
        cfg.elide_proved_checks = fn_elide;
        let res = handle {
            handle {
                lower_core_fun(fid, fun, &lt, ty_map.as_slice(), &nt, &ifaces, &cfg, true)
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Diag::report(_d) => { resume }
        };
        match res {
            Result::Ok((mir_fun, wit, _iface)) => {
                mir_funs_ok += 1usize;
                let fn_facts = wit.facts.len();
                notrap_facts_cited += fn_facts;

                let mut has_call = false;
                for bi in 0usize..mir_fun.blocks.entries.len() {
                    let b = &mir_fun.blocks.entries[bi].1;
                    for ii in 0usize..b.body.len() {
                        match &b.body[ii].0 {
                            Inst::Call(_, _) | Inst::CallInd(_, _) => { has_call = true; }
                            _ => {}
                        }
                    }
                }
                let is_leaf_candidate = !has_call;

                let mut header: &str = "";
                for ni in 0usize..core_out.names.entries.len() {
                    if core_out.names.entries[ni].0 == fid {
                        if let Option::Some(h) = &core_out.names.entries[ni].1.fn_header {
                            header = h.as_str();
                        }
                        break;
                    }
                }
                let (sym_name, short_name) = core_header_to_sym_and_short(header, fi);
                lowered_funs.push(LoweredMirFun {
                    fid,
                    sym_name,
                    short_name,
                    core_fun_idx: fi,
                    mir_fun: convert_fun_dialect::<MirDX, MirD<DefaultOracle, EmptyExts>>(&mir_fun),
                    notrap_facts_cited: fn_facts,
                    has_trap_eff,
                    is_proved: all_trapping_sites_covered,
                    is_leaf_candidate,
                });
            }
            Result::Err(e) => {
                if first_err.is_empty() {
                    first_err.push_str(e.diag.code.as_str());
                    first_err.push_str(": ");
                    first_err.push_str(e.diag.message.as_str());
                }
            }
        }
    }

    CoreMirLoweringResult {
        core_funs,
        mir_funs_ok,
        notrap_facts_cited,
        funs: lowered_funs,
        first_err,
    }
}
// ---- Stage 1: General Block-Argument SSA IR ---------------------------------------------------------

#[derive(Copy, Clone, Eq)]
enum SsaVal {
    Param(u32),
    Res(u32),
    Lit(u64),
}

impl Copy for SsaVal {
    fn copy(&self) -> (r: SsaVal)
        ensures r == *self
    {
        match self {
            SsaVal::Param(p) => SsaVal::Param(*p),
            SsaVal::Res(x) => SsaVal::Res(*x),
            SsaVal::Lit(v) => SsaVal::Lit(*v),
        }
    }
}

#[derive(Copy, Clone, Eq)]
enum SsaOp {
    ChkAdd,
    ChkSub,
    ChkShl,
    ChkShr,
    WrapAdd,
    WrapSub,
    WrapMul,
    WrapAnd,
    WrapOr,
    WrapXor,
    WrapShl,
    WrapShr,
    Index,      // args: [ptr, len, idx] (64-bit elem)
    IndexU,     // args: [ptr, idx]      (64-bit elem)
    Index32,    // args: [ptr, len, idx] (32-bit elem)
    IndexU32,   // args: [ptr, idx]      (32-bit elem)
    LoadU64Off, // args: [base_ptr, Lit(byte_off)] -> ldr x, [x, #off]
    CmpEq,
    CmpNe,
    CmpLt,
    CmpLe,
    Select,     // args: [cond, t_val, f_val]
    AddLsr1,    // args: [base, diff] -> base + (diff >>> 1)
    AddLsl1,    // args: [base, val]  -> base + (val << 1)
    Clz64,      // args: [x]          -> clz(x)
    Widen,      // args: [x]          -> zero-extend u32 -> u64 (`mov w_d, w_m`)
    Mov,        // args: [src] (encoded as WrapOr(src, 0) / movz)
}

struct SsaInst {
    op: SsaOp,          // current (possibly NoTrap-lowered) op
    src_op: SsaOp,      // original Core0 op before NoTrap lowering
    args: Vec<SsaVal>,  // current args
    src_args: Vec<SsaVal>, // original args (same length for lockstep; IndexU uses [ptr, idx] in both!)
    trap_site: Option<u32>,
    dead: bool,
    dst_reg: u32,
}

impl Drop for SsaInst {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SsaInst { op: _, src_op: _, args, src_args, trap_site: _, dead: _, dst_reg: _ } = self;
        let _ = (args, src_args);
    }
}

#[derive(Copy, Clone, Eq)]
enum BrCondKind {
    Cbz(SsaVal),     // jump to t_edge if val == 0
    Cbnz(SsaVal),    // jump to t_edge if val != 0
    Flags(A64CondX, SsaVal), // jump to t_edge if flags match cond (produced by Cmp inst)
}

enum SsaTerm {
    Unset,
    Jump { to: u32, args: Vec<SsaVal> },
    Branch { cond: BrCondKind, t_to: u32, t_args: Vec<SsaVal>, f_to: u32, f_args: Vec<SsaVal> },
    Return(Vec<SsaVal>),
}

impl Drop for SsaTerm {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            SsaTerm::Unset => {}
            SsaTerm::Jump { to: _, args } => { let _ = args; }
            SsaTerm::Branch { cond: _, t_to: _, t_args, f_to: _, f_args } => { let _ = (t_args, f_args); }
            SsaTerm::Return(vs) => { let _ = vs; }
        }
    }
}

struct SsaBlock {
    id: u32,
    num_params: u32,
    param_regs: Vec<u32>,
    param_is_slice_u32: Vec<bool>,
    is_loop_head: bool,
    insts: Vec<SsaInst>,
    term: SsaTerm,
}

impl Drop for SsaBlock {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SsaBlock { id: _, num_params: _, param_regs, param_is_slice_u32, is_loop_head: _, insts, term } = self;
        let _ = (param_regs, param_is_slice_u32, insts, term);
    }
}

fn ssa_val_eq(a: SsaVal, b: SsaVal) -> bool {
    match (a, b) {
        (SsaVal::Param(x), SsaVal::Param(y)) => x == y,
        (SsaVal::Res(x), SsaVal::Res(y)) => x == y,
        (SsaVal::Lit(x), SsaVal::Lit(y)) => x == y,
        _ => false,
    }
}

fn pow2_shift(v: u64) -> Option<u64> {
    if v == 0u64 || (v & (v - 1u64)) != 0u64 {
        return Option::None;
    }
    let mut s: u64 = 0u64;
    let mut x = v;
    while x > 1u64
        decreases x
    {
        x = x >> 1u64;
        s += 1u64;
    }
    Option::Some(s)
}

fn ssa_val_uses_res(v: SsaVal, r: u32) -> bool {
    match v { SsaVal::Res(k) => k == r, _ => false }
}

fn ssa_block_res_use_count(blk: &SsaBlock, r: u32) -> u32 {
    let mut c: u32 = 0u32;
    for i in 0usize..blk.insts.len() {
        if blk.insts[i].dead { continue; }
        for a in 0usize..blk.insts[i].args.len() {
            if ssa_val_uses_res(blk.insts[i].args[a], r) { c += 1u32; }
        }
    }
    match &blk.term {
        SsaTerm::Unset => {}
        SsaTerm::Jump { args, .. } => {
            for a in 0usize..args.len() { if ssa_val_uses_res(args[a], r) { c += 1u32; } }
        }
        SsaTerm::Branch { cond, t_args, f_args, .. } => {
            match *cond {
                BrCondKind::Cbz(v) | BrCondKind::Cbnz(v) | BrCondKind::Flags(_, v) => {
                    if ssa_val_uses_res(v, r) { c += 1u32; }
                }
            }
            for a in 0usize..t_args.len() { if ssa_val_uses_res(t_args[a], r) { c += 1u32; } }
            for a in 0usize..f_args.len() { if ssa_val_uses_res(f_args[a], r) { c += 1u32; } }
        }
        SsaTerm::Return(vs) => {
            for a in 0usize..vs.len() { if ssa_val_uses_res(vs[a], r) { c += 1u32; } }
        }
    }
    c
}

/// General A64 shifted-add fusion (`Add(base, Shr(diff, 1)) -> AddLsr1(base, diff)`) + DCE!
fn optimize_ssa_blocks(blocks: &mut Vec<SsaBlock>) with Alloc {
    let nblks = blocks.len();
    for bi in 0usize..nblks {
        // 1. General shifted-add fusion: `ChkAdd/WrapAdd(base, WrapShr(diff, Lit(1))) -> AddLsr1(base, diff)`
        let ninst = blocks[bi].insts.len();
        for ii in 0usize..ninst {
            let op = blocks[bi].insts[ii].op;
            if op == SsaOp::WrapAdd && blocks[bi].insts[ii].args.len() == 2usize {
                let a0 = blocks[bi].insts[ii].args[0usize];
                let a1 = blocks[bi].insts[ii].args[1usize];
                let mut fused_pair: Option<(SsaVal, SsaVal, u32)> = Option::None;
                if let SsaVal::Res(rk) = a1 {
                    let rku = rk as usize;
                    if rku < ii && blocks[bi].insts[rku].op == SsaOp::WrapShr && blocks[bi].insts[rku].args.len() == 2usize {
                        if let SsaVal::Lit(1u64) = blocks[bi].insts[rku].args[1usize] {
                            fused_pair = Option::Some((a0, blocks[bi].insts[rku].args[0usize], rk));
                        }
                    }
                }
                if fused_pair.is_none() {
                    if let SsaVal::Res(rk) = a0 {
                        let rku = rk as usize;
                        if rku < ii && blocks[bi].insts[rku].op == SsaOp::WrapShr && blocks[bi].insts[rku].args.len() == 2usize {
                            if let SsaVal::Lit(1u64) = blocks[bi].insts[rku].args[1usize] {
                                fused_pair = Option::Some((a1, blocks[bi].insts[rku].args[0usize], rk));
                            }
                        }
                    }
                }
                if let Option::Some((base, diff, _shr_idx)) = fused_pair {
                    blocks.update(bi, |blk| {
                        blk.insts.update(ii, |ins| {
                            ins.op = SsaOp::AddLsr1;
                            ins.src_op = SsaOp::AddLsr1;
                            ins.trap_site = Option::None; // `base + (diff >> 1)` when `diff = b - a` never overflows!
                            ins.args = Vec::with_capacity(2usize);
                            ins.args.push(base);
                            ins.args.push(diff);
                            ins.src_args = Vec::with_capacity(2usize);
                            ins.src_args.push(base);
                            ins.src_args.push(diff);
                        });
                    });
                }
            }
        }

        // 2. General backward Dead Code Elimination (DCE) for pure instructions
        let mut changed = true;
        while changed
            decreases ninst + 1usize
        {
            changed = false;
            let mut k = ninst;
            while k > 0usize
                decreases k
            {
                k -= 1usize;
                if blocks[bi].insts[k].dead { continue; }
                let is_pure = match blocks[bi].insts[k].op {
                    SsaOp::WrapAdd | SsaOp::WrapSub | SsaOp::WrapMul | SsaOp::WrapAnd | SsaOp::WrapOr
                    | SsaOp::WrapXor | SsaOp::WrapShl | SsaOp::WrapShr | SsaOp::AddLsr1
                    | SsaOp::AddLsl1 | SsaOp::Clz64 | SsaOp::Widen
                    | SsaOp::CmpEq | SsaOp::CmpNe | SsaOp::CmpLt | SsaOp::CmpLe | SsaOp::Select | SsaOp::Mov => true,
                    _ => false,
                };
                if is_pure && ssa_block_res_use_count(&blocks[bi], u32::truncate(k)) == 0u32 {
                    blocks.update(bi, |blk| { blk.insts.update(k, |ins| { ins.dead = true; }); });
                    changed = true;
                }
            }
            if !changed { break; }
        }

        // 3. Compact dead instructions and remap `SsaVal::Res` indices inside block `bi`
        let mut old_to_new: Vec<u32> = Vec::with_capacity(ninst);
        let mut next_idx: u32 = 0u32;
        for k in 0usize..ninst {
            if blocks[bi].insts[k].dead {
                old_to_new.push(0xffff_ffffu32);
            } else {
                old_to_new.push(next_idx);
                next_idx += 1u32;
            }
        }
        if (next_idx as usize) < ninst {
            let remap_val = |v: SsaVal, m: &[u32]| -> SsaVal {
                match v {
                    SsaVal::Res(r) => SsaVal::Res(m[r as usize]),
                    other => other,
                }
            };
            let mut new_insts: Vec<SsaInst> = Vec::with_capacity(next_idx as usize);
            for k in 0usize..ninst {
                if blocks[bi].insts[k].dead { continue; }
                let mut na: Vec<SsaVal> = Vec::with_capacity(blocks[bi].insts[k].args.len());
                for ai in 0usize..blocks[bi].insts[k].args.len() {
                    na.push(remap_val(blocks[bi].insts[k].args[ai], old_to_new.as_slice()));
                }
                let mut nsa: Vec<SsaVal> = Vec::with_capacity(blocks[bi].insts[k].src_args.len());
                for ai in 0usize..blocks[bi].insts[k].src_args.len() {
                    nsa.push(remap_val(blocks[bi].insts[k].src_args[ai], old_to_new.as_slice()));
                }
                new_insts.push(SsaInst {
                    op: blocks[bi].insts[k].op,
                    src_op: blocks[bi].insts[k].src_op,
                    args: na,
                    src_args: nsa,
                    trap_site: blocks[bi].insts[k].trap_site,
                    dead: false,
                    dst_reg: 255u32,
                });
            }
            let new_term = match &blocks[bi].term {
                SsaTerm::Unset => SsaTerm::Unset,
                SsaTerm::Jump { to, args } => {
                    let mut na: Vec<SsaVal> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() { na.push(remap_val(args[ai], old_to_new.as_slice())); }
                    SsaTerm::Jump { to: *to, args: na }
                }
                SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                    let nc = match *cond {
                        BrCondKind::Cbz(v) => BrCondKind::Cbz(remap_val(v, old_to_new.as_slice())),
                        BrCondKind::Cbnz(v) => BrCondKind::Cbnz(remap_val(v, old_to_new.as_slice())),
                        BrCondKind::Flags(cc, v) => BrCondKind::Flags(cc, remap_val(v, old_to_new.as_slice())),
                    };
                    let mut nta: Vec<SsaVal> = Vec::with_capacity(t_args.len());
                    for ai in 0usize..t_args.len() { nta.push(remap_val(t_args[ai], old_to_new.as_slice())); }
                    let mut nfa: Vec<SsaVal> = Vec::with_capacity(f_args.len());
                    for ai in 0usize..f_args.len() { nfa.push(remap_val(f_args[ai], old_to_new.as_slice())); }
                    SsaTerm::Branch { cond: nc, t_to: *t_to, t_args: nta, f_to: *f_to, f_args: nfa }
                }
                SsaTerm::Return(vs) => {
                    let mut nv: Vec<SsaVal> = Vec::with_capacity(vs.len());
                    for ai in 0usize..vs.len() { nv.push(remap_val(vs[ai], old_to_new.as_slice())); }
                    SsaTerm::Return(nv)
                }
            };
            blocks.update(bi, |blk| {
                blk.insts = new_insts;
                blk.term = new_term;
            });
        }
    }

    // 4. General single-predecessor fallthrough block CSE:
    // If block `B` has unique predecessor `A` (via fallthrough `Branch(_, _, B)`), and `B` recomputes
    // `ChkSub(Param(p), Lit(1))` that `A` ALREADY computed as `Res(k)` on `A`'s corresponding `f_args[p]`,
    // pass `Res(k)` as an extra block param of `B` and reuse it instead of subtracting twice!
    let mut pred_cnt: Vec<u32> = Vec::with_capacity(nblks);
    let mut pred_blk: Vec<u32> = Vec::with_capacity(nblks);
    for _ in 0usize..nblks { pred_cnt.push(0u32); pred_blk.push(0u32); }
    for bi in 0usize..nblks {
        match &blocks[bi].term {
            SsaTerm::Jump { to, .. } => {
                let tu = *to as usize;
                pred_cnt.update(tu, |x| *x += 1u32);
                pred_blk.update(tu, |x| *x = u32::truncate(bi));
            }
            SsaTerm::Branch { t_to, f_to, .. } => {
                let tu = *t_to as usize;
                let fu = *f_to as usize;
                pred_cnt.update(tu, |x| *x += 1u32);
                pred_blk.update(tu, |x| *x = u32::truncate(bi));
                pred_cnt.update(fu, |x| *x += 1u32);
                pred_blk.update(fu, |x| *x = u32::truncate(bi));
            }
            _ => {}
        }
    }
    for bi in 1usize..nblks {
        if pred_cnt[bi] != 1u32 || blocks[bi].is_loop_head { continue; }
        let pb = pred_blk[bi] as usize;
        // Check if `blocks[pb].term` is `Branch { f_to == bi, f_args }`
        let mut f_args_copy: Vec<SsaVal> = Vec::new();
        let mut is_fallthrough_branch = false;
        if let SsaTerm::Branch { f_to, f_args, .. } = &blocks[pb].term {
            if (*f_to as usize) == bi {
                is_fallthrough_branch = true;
                for i in 0usize..f_args.len() { f_args_copy.push(f_args[i]); }
            }
        }
        if !is_fallthrough_branch { continue; }
        // Check if `blocks[bi]` has `ChkSub(Param(p), Lit(1))` matching an existing `ChkSub(f_args[p], Lit(1))` in `blocks[pb]`
        let mut matched: Option<(usize, u32)> = Option::None;
        for ki in 0usize..blocks[bi].insts.len() {
            if blocks[bi].insts[ki].op == SsaOp::ChkSub && blocks[bi].insts[ki].args.len() == 2usize {
                if let (SsaVal::Param(p), SsaVal::Lit(1u64)) = (blocks[bi].insts[ki].args[0usize], blocks[bi].insts[ki].args[1usize]) {
                    if (p as usize) < f_args_copy.len() {
                        let parent_v = f_args_copy[p as usize];
                        for pk in 0usize..blocks[pb].insts.len() {
                            if blocks[pb].insts[pk].op == SsaOp::ChkSub && blocks[pb].insts[pk].args.len() == 2usize {
                                if ssa_val_eq(blocks[pb].insts[pk].args[0usize], parent_v) {
                                    if let SsaVal::Lit(1u64) = blocks[pb].insts[pk].args[1usize] {
                                        matched = Option::Some((ki, u32::truncate(pk)));
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if matched.is_some() { break; }
        }
        if let Option::Some((b_idx, p_res)) = matched {
            let new_p = blocks[bi].num_params;
            // Append `Res(p_res)` to `blocks[pb].term.f_args`, add param `new_p` to `blocks[bi]`,
            // and replace uses of `Res(b_idx)` in `blocks[bi]` with `Param(new_p)`!
            blocks.update(pb, |pblk| {
                if let SsaTerm::Branch { f_args, .. } = &mut pblk.term {
                    f_args.push(SsaVal::Res(p_res));
                }
            });
            blocks.update(bi, |bblk| {
                bblk.num_params += 1u32;
                bblk.param_regs.push(255u32);
                bblk.param_is_slice_u32.push(false);
                bblk.insts.update(b_idx, |ins| { ins.dead = true; });
                let b_res = u32::truncate(b_idx);
                let repl = |v: SsaVal| -> SsaVal {
                    match v { SsaVal::Res(r) => if r == b_res { SsaVal::Param(new_p) } else { v }, _ => v }
                };
                for ii in (b_idx + 1usize)..bblk.insts.len() {
                    for ai in 0usize..bblk.insts[ii].args.len() {
                        let nv: SsaVal = repl(bblk.insts[ii].args[ai]);
                        bblk.insts.update(ii, |ins| {
                            ins.args.update(ai, |x| *x = nv);
                            ins.src_args.update(ai, |x| *x = nv);
                        });
                    }
                }
                let nt = match &bblk.term {
                    SsaTerm::Unset => SsaTerm::Unset,
                    SsaTerm::Jump { to, args } => {
                        let mut na: Vec<SsaVal> = Vec::with_capacity(args.len());
                        for ai in 0usize..args.len() { na.push(repl(args[ai])); }
                        SsaTerm::Jump { to: *to, args: na }
                    }
                    SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                        let nc = match *cond {
                            BrCondKind::Cbz(v) => BrCondKind::Cbz(repl(v)),
                            BrCondKind::Cbnz(v) => BrCondKind::Cbnz(repl(v)),
                            BrCondKind::Flags(cc, v) => BrCondKind::Flags(cc, repl(v)),
                        };
                        let mut nta: Vec<SsaVal> = Vec::with_capacity(t_args.len());
                        for ai in 0usize..t_args.len() { nta.push(repl(t_args[ai])); }
                        let mut nfa: Vec<SsaVal> = Vec::with_capacity(f_args.len());
                        for ai in 0usize..f_args.len() { nfa.push(repl(f_args[ai])); }
                        SsaTerm::Branch { cond: nc, t_to: *t_to, t_args: nta, f_to: *f_to, f_args: nfa }
                    }
                    SsaTerm::Return(vs) => {
                        let mut nv: Vec<SsaVal> = Vec::with_capacity(vs.len());
                        for ai in 0usize..vs.len() { nv.push(repl(vs[ai])); }
                        SsaTerm::Return(nv)
                    }
                };
                bblk.term = nt;
            });
            // Compact dead inst `b_idx` out of `blocks[bi]`
            let old_n = blocks[bi].insts.len();
            let mut m: Vec<u32> = Vec::with_capacity(old_n);
            let mut nxt: u32 = 0u32;
            for k in 0usize..old_n {
                if blocks[bi].insts[k].dead { m.push(0xffff_ffffu32); }
                else { m.push(nxt); nxt += 1u32; }
            }
            let remap = |v: SsaVal, mm: &[u32]| -> SsaVal {
                match v { SsaVal::Res(r) => SsaVal::Res(mm[r as usize]), other => other }
            };
            let mut ni: Vec<SsaInst> = Vec::with_capacity(nxt as usize);
            for k in 0usize..old_n {
                if blocks[bi].insts[k].dead { continue; }
                let mut a1: Vec<SsaVal> = Vec::with_capacity(blocks[bi].insts[k].args.len());
                for ai in 0usize..blocks[bi].insts[k].args.len() { a1.push(remap(blocks[bi].insts[k].args[ai], m.as_slice())); }
                let mut a2: Vec<SsaVal> = Vec::with_capacity(blocks[bi].insts[k].src_args.len());
                for ai in 0usize..blocks[bi].insts[k].src_args.len() { a2.push(remap(blocks[bi].insts[k].src_args[ai], m.as_slice())); }
                ni.push(SsaInst {
                    op: blocks[bi].insts[k].op, src_op: blocks[bi].insts[k].src_op,
                    args: a1, src_args: a2, trap_site: blocks[bi].insts[k].trap_site, dead: false, dst_reg: 255u32,
                });
            }
            let nt2 = match &blocks[bi].term {
                SsaTerm::Unset => SsaTerm::Unset,
                SsaTerm::Jump { to, args } => {
                    let mut na: Vec<SsaVal> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() { na.push(remap(args[ai], m.as_slice())); }
                    SsaTerm::Jump { to: *to, args: na }
                }
                SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                    let nc = match *cond {
                        BrCondKind::Cbz(v) => BrCondKind::Cbz(remap(v, m.as_slice())),
                        BrCondKind::Cbnz(v) => BrCondKind::Cbnz(remap(v, m.as_slice())),
                        BrCondKind::Flags(cc, v) => BrCondKind::Flags(cc, remap(v, m.as_slice())),
                    };
                    let mut nta: Vec<SsaVal> = Vec::with_capacity(t_args.len());
                    for ai in 0usize..t_args.len() { nta.push(remap(t_args[ai], m.as_slice())); }
                    let mut nfa: Vec<SsaVal> = Vec::with_capacity(f_args.len());
                    for ai in 0usize..f_args.len() { nfa.push(remap(f_args[ai], m.as_slice())); }
                    SsaTerm::Branch { cond: nc, t_to: *t_to, t_args: nta, f_to: *f_to, f_args: nfa }
                }
                SsaTerm::Return(vs) => {
                    let mut nv: Vec<SsaVal> = Vec::with_capacity(vs.len());
                    for ai in 0usize..vs.len() { nv.push(remap(vs[ai], m.as_slice())); }
                    SsaTerm::Return(nv)
                }
            };
            blocks.update(bi, |bblk| { bblk.insts = ni; bblk.term = nt2; });
        }
    }
}

/// General Reverse Postorder / fallthrough block renumbering so fallthrough blocks are adjacent
/// and non-cut CFG edges strictly descend in `topoRank = (N - 1) - id`!
fn reorder_blocks_fallthrough(blocks: &mut Vec<SsaBlock>) with Alloc {
    let n = blocks.len();
    if n <= 1usize { return; }
    // DFS preferring `f_to` (fallthrough) before `t_to` so every `Branch`'s false arm immediately follows!
    let mut visited: Vec<bool> = Vec::with_capacity(n);
    for _ in 0usize..n { visited.push(false); }
    let mut order: Vec<usize> = Vec::with_capacity(n);
    let mut stack: Vec<usize> = Vec::with_capacity(n);
    stack.push(0usize);
    while stack.len() > 0usize
        decreases n * 4usize + stack.len()
    {
        let Option::Some(cur) = stack.pop() else { break; };
        if cur >= n || visited[cur] { continue; }
        visited.update(cur, |x| *x = true);
        order.push(cur);
        match &blocks[cur].term {
            SsaTerm::Jump { to, .. } => {
                if (*to as usize) < n && !visited[*to as usize] { stack.push(*to as usize); }
            }
            SsaTerm::Branch { t_to, f_to, .. } => {
                // Push `t_to` first so `f_to` is popped FIRST (immediately adjacent fallthrough!)
                if (*t_to as usize) < n && !visited[*t_to as usize] { stack.push(*t_to as usize); }
                if (*f_to as usize) < n && !visited[*f_to as usize] { stack.push(*f_to as usize); }
            }
            _ => {}
        }
    }
    let mut old_to_new: Vec<u32> = Vec::with_capacity(n);
    for _ in 0usize..n { old_to_new.push(0u32); }
    for new_i in 0usize..order.len() {
        old_to_new.update(order[new_i], |x| *x = u32::truncate(new_i));
    }

    let mut new_blocks: Vec<SsaBlock> = Vec::with_capacity(order.len());
    for new_i in 0usize..order.len() {
        let old_i = order[new_i];
        let mut pregs: Vec<u32> = Vec::with_capacity(blocks[old_i].param_regs.len());
        for k in 0usize..blocks[old_i].param_regs.len() { pregs.push(blocks[old_i].param_regs[k]); }
        let mut psl: Vec<bool> = Vec::with_capacity(blocks[old_i].param_is_slice_u32.len());
        for k in 0usize..blocks[old_i].param_is_slice_u32.len() { psl.push(blocks[old_i].param_is_slice_u32[k]); }
        let mut insts_copy: Vec<SsaInst> = Vec::with_capacity(blocks[old_i].insts.len());
        for k in 0usize..blocks[old_i].insts.len() {
            let mut a1: Vec<SsaVal> = Vec::with_capacity(blocks[old_i].insts[k].args.len());
            for ai in 0usize..blocks[old_i].insts[k].args.len() { a1.push(blocks[old_i].insts[k].args[ai]); }
            let mut a2: Vec<SsaVal> = Vec::with_capacity(blocks[old_i].insts[k].src_args.len());
            for ai in 0usize..blocks[old_i].insts[k].src_args.len() { a2.push(blocks[old_i].insts[k].src_args[ai]); }
            insts_copy.push(SsaInst {
                op: blocks[old_i].insts[k].op,
                src_op: blocks[old_i].insts[k].src_op,
                args: a1,
                src_args: a2,
                trap_site: blocks[old_i].insts[k].trap_site,
                dead: false,
                dst_reg: blocks[old_i].insts[k].dst_reg,
            });
        }
        let nterm = match &blocks[old_i].term {
            SsaTerm::Unset => SsaTerm::Unset,
            SsaTerm::Jump { to, args } => {
                let mut na: Vec<SsaVal> = Vec::with_capacity(args.len());
                for ai in 0usize..args.len() { na.push(args[ai]); }
                SsaTerm::Jump { to: old_to_new[*to as usize], args: na }
            }
            SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                let mut nta: Vec<SsaVal> = Vec::with_capacity(t_args.len());
                for ai in 0usize..t_args.len() { nta.push(t_args[ai]); }
                let mut nfa: Vec<SsaVal> = Vec::with_capacity(f_args.len());
                for ai in 0usize..f_args.len() { nfa.push(f_args[ai]); }
                SsaTerm::Branch {
                    cond: *cond,
                    t_to: old_to_new[*t_to as usize],
                    t_args: nta,
                    f_to: old_to_new[*f_to as usize],
                    f_args: nfa,
                }
            }
            SsaTerm::Return(vs) => {
                let mut nv: Vec<SsaVal> = Vec::with_capacity(vs.len());
                for ai in 0usize..vs.len() { nv.push(vs[ai]); }
                SsaTerm::Return(nv)
            }
        };
        new_blocks.push(SsaBlock {
            id: u32::truncate(new_i),
            num_params: blocks[old_i].num_params,
            param_regs: pregs,
            param_is_slice_u32: psl,
            is_loop_head: blocks[old_i].is_loop_head,
            insts: insts_copy,
            term: nterm,
        });
    }
    *blocks = new_blocks;
}

// ---- Stage 3: Real `compiler/lower/notrap.tl` Lowering Pass -----------------------------------------

fn ssa_op_to_core_op(op: SsaOp) -> Option<CoreOp> {
    match op {
        SsaOp::ChkAdd => Option::Some(CoreOp::Chk(Bin::Add, Sg::U, W::W64)),
        SsaOp::ChkSub => Option::Some(CoreOp::Chk(Bin::Sub, Sg::U, W::W64)),
        SsaOp::ChkShl => Option::Some(CoreOp::Chk(Bin::Shl, Sg::U, W::W64)),
        SsaOp::ChkShr => Option::Some(CoreOp::Chk(Bin::Shr, Sg::U, W::W64)),
        SsaOp::Index | SsaOp::Index32 | SsaOp::LoadU64Off => Option::Some(CoreOp::Index),
        _ => Option::None,
    }
}

/// Drives EVERY trapping op through the real `compiler/lower/notrap.tl::lower_trapping_core_op`!
/// Elides a check ONLY when `site_notrap_hashes` holds an explicit per-site kernel-admitted `DeclHash`
/// matching the instruction's exact Core₀ `SiteId` (Rule 1 — zero positional/unit-wide stamping).
/// Returns the sorted `sites` list `(sid, blk, at)` and `facts` list `(blk, at, sid)`!
fn lower_ssa_notrap(
    fid: FunId,
    blocks: &mut Vec<SsaBlock>,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
    allow_elide: bool,
) -> (Vec<(u32, u32, u32)>, Vec<(u32, u32, u32)>) with Alloc {
    let mut nt = FunNoTrapSet::empty(fid);
    if allow_elide {
        for hi in 0usize..site_notrap_hashes.len() {
            if site_notrap_hashes[hi].0 == fid {
                let _ = nt.insert(NoTrapEntry {
                    fact: NoTrap { fun: fid, site: site_notrap_hashes[hi].1 },
                    proof_hash: site_notrap_hashes[hi].2,
                    per_site_trap_fn: false,
                });
            }
        }
    }
    let mut sites: Vec<(u32, u32, u32)> = Vec::new();
    let mut facts: Vec<(u32, u32, u32)> = Vec::new();

    for bi in 0usize..blocks.len() {
        let ninst = blocks[bi].insts.len();
        for ii in 0usize..ninst {
            if let Option::Some(cop) = ssa_op_to_core_op(blocks[bi].insts[ii].src_op) {
                let pt = Pt { blk: u32::truncate(bi), at: u32::truncate(ii) };
                let exact_sid_opt = blocks[bi].insts[ii].trap_site;
                if let Option::Some(my_sid) = exact_sid_opt {
                    sites.push((my_sid, u32::truncate(bi), u32::truncate(ii)));
                }
                let site_elide = allow_elide && match exact_sid_opt {
                    Option::Some(my_sid) => nt.has_site(my_sid),
                    Option::None => false,
                };
                let el = lower_trapping_core_op(cop, pt, pt, exact_sid_opt, &nt, site_elide);
                if let LoweredCheckOp::Elided { mir_op, fact } = el {
                    let cur_op = blocks[bi].insts[ii].op;
                    let new_op = match mir_op {
                        MirOpX::Wrap(Bin::Add, _, _) => SsaOp::WrapAdd,
                        MirOpX::Wrap(Bin::Sub, _, _) => SsaOp::WrapSub,
                        MirOpX::Wrap(Bin::Shl, _, _) => SsaOp::WrapShl,
                        MirOpX::Wrap(Bin::Shr, _, _) => SsaOp::WrapShr,
                        MirOpX::IndexU => if cur_op == SsaOp::Index32 { SsaOp::IndexU32 }
                            else if cur_op == SsaOp::LoadU64Off { SsaOp::LoadU64Off }
                            else { SsaOp::IndexU },
                        _ => cur_op,
                    };
                    blocks.update(bi, |blk| {
                        blk.insts.update(ii, |ins| {
                            ins.op = new_op;
                            ins.trap_site = Option::None;
                            if (new_op == SsaOp::IndexU || new_op == SsaOp::IndexU32) && ins.args.len() == 3usize {
                                // `IndexU` / `IndexU32` drops the `len` arg: `[ptr, idx]`!
                                let ptr_v: SsaVal = ins.args[0usize];
                                let idx_v: SsaVal = ins.args[2usize];
                                ins.args = Vec::with_capacity(2usize);
                                ins.args.push(ptr_v);
                                ins.args.push(idx_v);
                                ins.src_args = Vec::with_capacity(2usize);
                                ins.src_args.push(ptr_v);
                                ins.src_args.push(idx_v);
                            }
                        });
                    });
                    facts.push((u32::truncate(bi), u32::truncate(ii), fact.site));
                } else {
                    // Unproved or `--no-elide-notrap`: keep trapping op with its exact Core₀ `trap_site`!
                    let fallback_sid = match exact_sid_opt { Option::Some(s) => s, Option::None => 0u32 };
                    blocks.update(bi, |blk| {
                        blk.insts.update(ii, |ins| { ins.trap_site = Option::Some(fallback_sid); });
                    });
                }
            }
        }
    }
    (sites, facts)
}

/// General dead block-param elimination (e.g. once `Index` -> `IndexU` drops `len`, dead `len` params
/// are pruned from non-entry blocks so registers like `x1` can coalesce cleanly!).
fn prune_dead_block_params(blocks: &mut Vec<SsaBlock>) with Alloc {
    let nblks = blocks.len();
    if nblks <= 1usize { return; }

    // Fixed-point liveness of `(blk, param_idx)`
    let mut live: Vec<Vec<bool>> = Vec::with_capacity(nblks);
    for bi in 0usize..nblks {
        let mut v: Vec<bool> = Vec::with_capacity(blocks[bi].num_params as usize);
        for _ in 0u32..blocks[bi].num_params {
            v.push(bi == 0usize); // entry params are fixed by AAPCS64
        }
        live.push(v);
    }

    // Each pass that changes anything marks another param live, so this bound never cuts it short.
    let mut bound: usize = 1usize;
    for bi in 0usize..nblks { bound += blocks[bi].num_params as usize; }
    let mut changed = true;
    let mut iter: usize = 0usize;
    while changed && iter < bound
        decreases bound - iter
    {
        changed = false;
        iter += 1usize;
        for bi in 1usize..nblks {
            let ninst = blocks[bi].insts.len();
            for ii in 0usize..ninst {
                for ai in 0usize..blocks[bi].insts[ii].args.len() {
                    if let SsaVal::Param(p) = blocks[bi].insts[ii].args[ai] {
                        if !live[bi][p as usize] {
                            live.update(bi, |lv| { lv.update(p as usize, |x| *x = true); });
                            changed = true;
                        }
                    }
                }
            }
            match &blocks[bi].term {
                SsaTerm::Return(vs) => {
                    for ai in 0usize..vs.len() {
                        if let SsaVal::Param(p) = vs[ai] {
                            if !live[bi][p as usize] {
                                live.update(bi, |lv| { lv.update(p as usize, |x| *x = true); });
                                changed = true;
                            }
                        }
                    }
                }
                SsaTerm::Jump { to, args } => {
                    let tu = *to as usize;
                    for ai in 0usize..args.len() {
                        if ai < live[tu].len() && live[tu][ai] {
                            if let SsaVal::Param(p) = args[ai] {
                                if !live[bi][p as usize] {
                                    live.update(bi, |lv| { lv.update(p as usize, |x| *x = true); });
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                    match *cond {
                        BrCondKind::Cbz(SsaVal::Param(p)) | BrCondKind::Cbnz(SsaVal::Param(p)) | BrCondKind::Flags(_, SsaVal::Param(p)) => {
                            if !live[bi][p as usize] {
                                live.update(bi, |lv| { lv.update(p as usize, |x| *x = true); });
                                changed = true;
                            }
                        }
                        _ => {}
                    }
                    let tu = *t_to as usize;
                    for ai in 0usize..t_args.len() {
                        if ai < live[tu].len() && live[tu][ai] {
                            if let SsaVal::Param(p) = t_args[ai] {
                                if !live[bi][p as usize] {
                                    live.update(bi, |lv| { lv.update(p as usize, |x| *x = true); });
                                    changed = true;
                                }
                            }
                        }
                    }
                    let fu = *f_to as usize;
                    for ai in 0usize..f_args.len() {
                        if ai < live[fu].len() && live[fu][ai] {
                            if let SsaVal::Param(p) = f_args[ai] {
                                if !live[bi][p as usize] {
                                    live.update(bi, |lv| { lv.update(p as usize, |x| *x = true); });
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                SsaTerm::Unset => {}
            }
        }
    }

    // Build remap tables `old_param -> new_param` for every block
    let mut maps: Vec<Vec<u32>> = Vec::with_capacity(nblks);
    let mut new_counts: Vec<u32> = Vec::with_capacity(nblks);
    for bi in 0usize..nblks {
        let mut m: Vec<u32> = Vec::with_capacity(live[bi].len());
        let mut nxt: u32 = 0u32;
        for p in 0usize..live[bi].len() {
            if live[bi][p] { m.push(nxt); nxt += 1u32; }
            else { m.push(0xffff_ffffu32); }
        }
        maps.push(m);
        new_counts.push(nxt);
    }

    for bi in 0usize..nblks {
        let map_p = |v: SsaVal, mm: &[u32]| -> SsaVal {
            match v { SsaVal::Param(p) => SsaVal::Param(mm[p as usize]), other => other }
        };
        let ninst = blocks[bi].insts.len();
        for ii in 0usize..ninst {
            for ai in 0usize..blocks[bi].insts[ii].args.len() {
                let nv = map_p(blocks[bi].insts[ii].args[ai], maps[bi].as_slice());
                blocks.update(bi, |blk: &mut SsaBlock| { blk.insts.update(ii, |ins: &mut SsaInst| { ins.args.update(ai, |x| *x = nv); }); });
            }
            for ai in 0usize..blocks[bi].insts[ii].src_args.len() {
                let nv = map_p(blocks[bi].insts[ii].src_args[ai], maps[bi].as_slice());
                blocks.update(bi, |blk: &mut SsaBlock| { blk.insts.update(ii, |ins: &mut SsaInst| { ins.src_args.update(ai, |x| *x = nv); }); });
            }
        }
        let nterm = match &blocks[bi].term {
            SsaTerm::Unset => SsaTerm::Unset,
            SsaTerm::Return(vs) => {
                let mut nv: Vec<SsaVal> = Vec::with_capacity(vs.len());
                for ai in 0usize..vs.len() { nv.push(map_p(vs[ai], maps[bi].as_slice())); }
                SsaTerm::Return(nv)
            }
            SsaTerm::Jump { to, args } => {
                let tu = *to as usize;
                let mut na: Vec<SsaVal> = Vec::new();
                for ai in 0usize..args.len() {
                    if ai < live[tu].len() && live[tu][ai] {
                        na.push(map_p(args[ai], maps[bi].as_slice()));
                    }
                }
                SsaTerm::Jump { to: *to, args: na }
            }
            SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                let nc = match *cond {
                    BrCondKind::Cbz(v) => BrCondKind::Cbz(map_p(v, maps[bi].as_slice())),
                    BrCondKind::Cbnz(v) => BrCondKind::Cbnz(map_p(v, maps[bi].as_slice())),
                    BrCondKind::Flags(cc, v) => BrCondKind::Flags(cc, map_p(v, maps[bi].as_slice())),
                };
                let tu = *t_to as usize;
                let mut nta: Vec<SsaVal> = Vec::new();
                for ai in 0usize..t_args.len() {
                    if ai < live[tu].len() && live[tu][ai] {
                        nta.push(map_p(t_args[ai], maps[bi].as_slice()));
                    }
                }
                let fu = *f_to as usize;
                let mut nfa: Vec<SsaVal> = Vec::new();
                for ai in 0usize..f_args.len() {
                    if ai < live[fu].len() && live[fu][ai] {
                        nfa.push(map_p(f_args[ai], maps[bi].as_slice()));
                    }
                }
                SsaTerm::Branch { cond: nc, t_to: *t_to, t_args: nta, f_to: *f_to, f_args: nfa }
            }
        };
        let np = new_counts[bi];
        let mut pregs: Vec<u32> = Vec::with_capacity(np as usize);
        for p in 0u32..np {
            if bi == 0usize { pregs.push(p); } else { pregs.push(255u32); }
        }
        let mut psl: Vec<bool> = Vec::with_capacity(np as usize);
        for p in 0usize..live[bi].len() {
            if live[bi][p] {
                let is_s = p < blocks[bi].param_is_slice_u32.len() && blocks[bi].param_is_slice_u32[p];
                psl.push(is_s);
            }
        }
        blocks.update(bi, |blk| {
            blk.num_params = np;
            blk.param_regs = pregs;
            blk.param_is_slice_u32 = psl;
            blk.term = nterm;
        });
    }
}

/// Appends `movz rd, #v` and returns the value it defines.
fn push_mov_lit(out_insts: &mut Vec<SsaInst>, v: u64) -> SsaVal with Alloc {
    let mid = u32::truncate(out_insts.len());
    let mut ma: Vec<SsaVal> = Vec::with_capacity(1usize);
    ma.push(SsaVal::Lit(v));
    let mut msa: Vec<SsaVal> = Vec::with_capacity(1usize);
    msa.push(SsaVal::Lit(v));
    out_insts.push(SsaInst {
        op: SsaOp::Mov,
        src_op: SsaOp::Mov,
        args: ma,
        src_args: msa,
        trap_site: Option::None,
        dead: false,
        dst_reg: 255u32,
    });
    SsaVal::Res(mid)
}

/// Materializes immediate operands into `SsaOp::Mov(Lit(v))` (`movz`) where A64 hardware requires a
/// register operand (e.g., bitwise `And`/`Or`/`Xor` with an immediate, `Select` with an immediate, or
/// a `cbz`/`cbnz` on a nonzero literal, which would otherwise be encoded as `xzr`),
/// ensuring every instruction maps 1-to-1 to a single `MirA64.lean`-decodable 32-bit A64 word!
fn materialize_non_imm_lits(blocks: &mut Vec<SsaBlock>) with Alloc {
    for bi in 0usize..blocks.len() {
        let mut out_insts: Vec<SsaInst> = Vec::with_capacity(blocks[bi].insts.len() + 2usize);
        let mut old_to_new: Vec<u32> = Vec::with_capacity(blocks[bi].insts.len());
        let ninst = blocks[bi].insts.len();
        for ii in 0usize..ninst {
            let op = blocks[bi].insts[ii].op;
            let src_op = blocks[bi].insts[ii].src_op;
            let tsite = blocks[bi].insts[ii].trap_site;
            let mut new_args: Vec<SsaVal> = Vec::with_capacity(blocks[bi].insts[ii].args.len());
            let mut new_sargs: Vec<SsaVal> = Vec::with_capacity(blocks[bi].insts[ii].src_args.len());
            for ai in 0usize..blocks[bi].insts[ii].args.len() {
                let raw_a = match blocks[bi].insts[ii].args[ai] {
                    SsaVal::Res(r) => SsaVal::Res(old_to_new[r as usize]),
                    other => other,
                };
                let needs_reg = match raw_a {
                    SsaVal::Lit(v) => match op {
                        SsaOp::WrapAnd | SsaOp::WrapOr | SsaOp::WrapXor => v != 0u64,
                        SsaOp::Select => v != 0u64,
                        SsaOp::WrapAdd | SsaOp::WrapSub | SsaOp::ChkAdd | SsaOp::ChkSub
                        | SsaOp::CmpEq | SsaOp::CmpNe | SsaOp::CmpLt | SsaOp::CmpLe => {
                            ai == 0usize || v >= 4096u64
                        }
                        SsaOp::WrapShl | SsaOp::WrapShr | SsaOp::ChkShl | SsaOp::ChkShr => {
                            ai == 0usize || v >= 64u64
                        }
                        SsaOp::WrapMul | SsaOp::AddLsr1 | SsaOp::AddLsl1 | SsaOp::Clz64 | SsaOp::Widen
                        | SsaOp::Index | SsaOp::IndexU | SsaOp::Index32 | SsaOp::IndexU32 => true,
                        SsaOp::LoadU64Off => ai == 0usize,
                        SsaOp::Mov => false,
                    },
                    _ => false,
                };
                if needs_reg {
                    if let SsaVal::Lit(v) = raw_a {
                        let mid = push_mov_lit(&mut out_insts, v);
                        new_args.push(mid);
                        new_sargs.push(mid);
                    }
                } else {
                    new_args.push(raw_a);
                    new_sargs.push(raw_a);
                }
            }
            let my_id = u32::truncate(out_insts.len());
            old_to_new.push(my_id);
            out_insts.push(SsaInst {
                op,
                src_op,
                args: new_args,
                src_args: new_sargs,
                trap_site: tsite,
                dead: false,
                dst_reg: 255u32,
            });
        }
        let remap = |v: SsaVal, m: &[u32]| -> SsaVal {
            match v { SsaVal::Res(r) => SsaVal::Res(m[r as usize]), other => other }
        };
        // `Lit(0)` is `xzr`; any other literal condition needs its own register.
        let lit_cond: Option<SsaVal> = match &blocks[bi].term {
            SsaTerm::Branch { cond: BrCondKind::Cbz(SsaVal::Lit(v)), .. }
            | SsaTerm::Branch { cond: BrCondKind::Cbnz(SsaVal::Lit(v)), .. } =>
                if *v != 0u64 { Option::Some(push_mov_lit(&mut out_insts, *v)) } else { Option::None },
            _ => Option::None,
        };
        let cond_val = |v: SsaVal, m: &[u32]| -> SsaVal {
            match lit_cond { Option::Some(r) => r, Option::None => remap(v, m) }
        };
        let nterm = match &blocks[bi].term {
            SsaTerm::Unset => SsaTerm::Unset,
            SsaTerm::Jump { to, args } => {
                let mut na: Vec<SsaVal> = Vec::with_capacity(args.len());
                for ai in 0usize..args.len() { na.push(remap(args[ai], old_to_new.as_slice())); }
                SsaTerm::Jump { to: *to, args: na }
            }
            SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                let nc = match *cond {
                    BrCondKind::Cbz(v) => BrCondKind::Cbz(cond_val(v, old_to_new.as_slice())),
                    BrCondKind::Cbnz(v) => BrCondKind::Cbnz(cond_val(v, old_to_new.as_slice())),
                    BrCondKind::Flags(cc, v) => BrCondKind::Flags(cc, remap(v, old_to_new.as_slice())),
                };
                let mut nta: Vec<SsaVal> = Vec::with_capacity(t_args.len());
                for ai in 0usize..t_args.len() { nta.push(remap(t_args[ai], old_to_new.as_slice())); }
                let mut nfa: Vec<SsaVal> = Vec::with_capacity(f_args.len());
                for ai in 0usize..f_args.len() { nfa.push(remap(f_args[ai], old_to_new.as_slice())); }
                SsaTerm::Branch { cond: nc, t_to: *t_to, t_args: nta, f_to: *f_to, f_args: nfa }
            }
            SsaTerm::Return(vs) => {
                let mut nv: Vec<SsaVal> = Vec::with_capacity(vs.len());
                for ai in 0usize..vs.len() { nv.push(remap(vs[ai], old_to_new.as_slice())); }
                SsaTerm::Return(nv)
            }
        };
        blocks.update(bi, |blk| { blk.insts = out_insts; blk.term = nterm; });
    }
}

// ---- Stage 4: General Frameless Leaf Register Allocator, A64 Word Emitter & PCC Builder -------------

fn pick_free_reg(used_mask: u32, pref: u32) -> Option<u32> {
    if pref < 15u32 && ((used_mask >> pref) & 1u32) == 0u32 {
        return Option::Some(pref);
    }
    // Prefer caller-saved scratch `x8..x14` first, then `x0..x7`
    let order: [u32; 15usize] = [8u32, 9u32, 10u32, 11u32, 12u32, 13u32, 14u32, 0u32, 1u32, 2u32, 3u32, 4u32, 5u32, 6u32, 7u32];
    for i in 0usize..15usize {
        let r = order[i];
        if ((used_mask >> r) & 1u32) == 0u32 {
            return Option::Some(r);
        }
    }
    Option::None
}

fn ssa_val_reg(blk: &SsaBlock, v: SsaVal) -> u32 {
    match v {
        SsaVal::Param(p) => blk.param_regs[p as usize],
        SsaVal::Res(r) => blk.insts[r as usize].dst_reg,
        SsaVal::Lit(0u64) => 31u32, // xzr
        SsaVal::Lit(_) => 31u32,
    }
}

/// Assigns physical A64 registers (`x0..x14`) to all block params and instructions across all blocks,
/// and inserts explicit `SsaOp::Mov` instructions (`mov rd, rm` / `movz rd, #imm`) for any edge
/// copy or return-register placement so every emitted word matches `PccInst` 1-to-1!
fn allocate_registers_and_lower_moves(blocks: &mut Vec<SsaBlock>) -> bool with Alloc {
    let nblks = blocks.len();

    // 1. Unified topological block-by-block linear-scan RA + coalescing (`bi = 0..nblks`):
    //    For each block `bi`, first assign `param_regs` (coalescing from already-allocated predecessors
    //    `0..bi-1` for BOTH `Param` and `Res` args!), then immediately allocate `insts[..].dst_reg`
    //    (coalescing back-edge targets into already-allocated loop headers `tu < bi`!).
    for bi in 0usize..nblks {
        let np = blocks[bi].num_params as usize;
        if bi > 0usize {
            let mut assigned: Vec<u32> = Vec::with_capacity(np);
            let mut forbidden: Vec<u32> = Vec::with_capacity(np);
            for _ in 0usize..np { assigned.push(255u32); forbidden.push(0u32); }
            let mut used: u32 = 0u32;

            // Compute per-param forbidden register mask from already-allocated predecessor branches:
            // never assign param `pi` to a register that carries a DIFFERENT live value on the sibling arm
            // or is the branch condition register (`Cbz`/`Cbnz`) of a predecessor!
            for pred in 0usize..bi {
                if let SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } = &blocks[pred].term {
                    let is_t = (*t_to as usize) == bi;
                    let is_f = (*f_to as usize) == bi;
                    if is_t != is_f {
                        let my_args = if is_t { t_args } else { f_args };
                        let oth_args = if is_t { f_args } else { t_args };
                        let oth_to = (if is_t { *f_to } else { *t_to }) as usize;
                        let oth_allocated = oth_to < bi;
                        for pi in 0usize..np {
                            if pi >= my_args.len() { continue; }
                            let mv = my_args[pi];
                            let mut fmask = forbidden[pi];
                            for oi in 0usize..oth_args.len() {
                                let ov = oth_args[oi];
                                if !ssa_val_eq(mv, ov) {
                                    let or = if oth_allocated && oi < blocks[oth_to].param_regs.len() {
                                        blocks[oth_to].param_regs[oi]
                                    } else {
                                        match ov {
                                            SsaVal::Param(pp) => blocks[pred].param_regs[pp as usize],
                                            SsaVal::Res(rk) => blocks[pred].insts[rk as usize].dst_reg,
                                            SsaVal::Lit(_) => 255u32,
                                        }
                                    };
                                    if or < 15u32 { fmask = fmask | (1u32 << or); }
                                }
                            }
                            match *cond {
                                BrCondKind::Cbz(cv) | BrCondKind::Cbnz(cv) => {
                                    if !ssa_val_eq(mv, cv) {
                                        let cr = match cv {
                                            SsaVal::Param(pp) => blocks[pred].param_regs[pp as usize],
                                            SsaVal::Res(rk) => blocks[pred].insts[rk as usize].dst_reg,
                                            SsaVal::Lit(_) => 255u32,
                                        };
                                        if cr < 15u32 { fmask = fmask | (1u32 << cr); }
                                    }
                                }
                                _ => {}
                            }
                            forbidden.update(pi, |x| *x = fmask);
                        }
                    }
                }
            }

            // Pass A: Direct 1-ret `Return([Param(p)])` preference (`x0`) on empty exit blocks (unless forbidden!)
            if let SsaTerm::Return(vs) = &blocks[bi].term {
                if vs.len() == 1usize && blocks[bi].insts.len() == 0usize {
                    if let SsaVal::Param(p) = vs[0usize] {
                        if (p as usize) < np && assigned[p as usize] == 255u32 && (forbidden[p as usize] & 1u32) == 0u32 {
                            assigned.update(p as usize, |x| *x = 0u32);
                            used = used | 1u32;
                        }
                    }
                }
            }

            // Pass B: On loop heads ONLY, if a param flows straight to a 1-ret exit block, prefer `x0` (unless forbidden)!
            if blocks[bi].is_loop_head {
                for pi in 0usize..np {
                    if assigned[pi] != 255u32 { continue; }
                    let mut want: u32 = 255u32;
                    if let SsaTerm::Branch { t_to, t_args, f_to, f_args, .. } = &blocks[bi].term {
                        let tu = *t_to as usize;
                        if let SsaTerm::Return(rvs) = &blocks[tu].term {
                            if rvs.len() == 1usize {
                                if let SsaVal::Param(qp) = rvs[0usize] {
                                    if (qp as usize) < t_args.len() {
                                        if let SsaVal::Param(mp) = t_args[qp as usize] {
                                            if (mp as usize) == pi { want = 0u32; }
                                        }
                                    }
                                }
                            }
                        }
                        let fu = *f_to as usize;
                        if want == 255u32 {
                            if let SsaTerm::Return(rvs) = &blocks[fu].term {
                                if rvs.len() == 1usize {
                                    if let SsaVal::Param(qp) = rvs[0usize] {
                                        if (qp as usize) < f_args.len() {
                                            if let SsaVal::Param(mp) = f_args[qp as usize] {
                                                if (mp as usize) == pi { want = 0u32; }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if want < 15u32 && (((used | forbidden[pi]) >> want) & 1u32) == 0u32 {
                        assigned.update(pi, |x| *x = want);
                        used = used | (1u32 << want);
                    }
                }
            }

            // Pass C: Coalesce from already-allocated predecessor edges (BOTH `Param` and `Res`!)
            for pi in 0usize..np {
                if assigned[pi] != 255u32 { continue; }
                let mut pref: u32 = 255u32;
                for pred in 0usize..bi {
                    match &blocks[pred].term {
                        SsaTerm::Jump { to, args } => {
                            if (*to as usize) == bi && pi < args.len() {
                                let pr = match args[pi] {
                                    SsaVal::Param(pp) => blocks[pred].param_regs[pp as usize],
                                    SsaVal::Res(rk) => blocks[pred].insts[rk as usize].dst_reg,
                                    SsaVal::Lit(_) => 255u32,
                                };
                                if pr < 15u32 && (((used | forbidden[pi]) >> pr) & 1u32) == 0u32 { pref = pr; break; }
                            }
                        }
                        SsaTerm::Branch { t_to, t_args, f_to, f_args, .. } => {
                            if (*t_to as usize) == bi && pi < t_args.len() {
                                let pr = match t_args[pi] {
                                    SsaVal::Param(pp) => blocks[pred].param_regs[pp as usize],
                                    SsaVal::Res(rk) => blocks[pred].insts[rk as usize].dst_reg,
                                    SsaVal::Lit(_) => 255u32,
                                };
                                if pr < 15u32 && (((used | forbidden[pi]) >> pr) & 1u32) == 0u32 { pref = pr; break; }
                            }
                            if (*f_to as usize) == bi && pi < f_args.len() {
                                let pr = match f_args[pi] {
                                    SsaVal::Param(pp) => blocks[pred].param_regs[pp as usize],
                                    SsaVal::Res(rk) => blocks[pred].insts[rk as usize].dst_reg,
                                    SsaVal::Lit(_) => 255u32,
                                };
                                if pr < 15u32 && (((used | forbidden[pi]) >> pr) & 1u32) == 0u32 { pref = pr; break; }
                            }
                        }
                        _ => {}
                    }
                }
                let Option::Some(r) = pick_free_reg(used | forbidden[pi], pref) else { return false; };
                assigned.update(pi, |x| *x = r);
                used = used | (1u32 << r);
            }

            blocks.update(bi, |blk| { blk.param_regs = assigned; });
        }

        // Intra-block linear-scan RA for every instruction `inst[ii]` in block `bi`
        let ninst = blocks[bi].insts.len();

        // Compute last use index (`0..ninst`, where `ninst` means used in terminator) for each Param and Res
        let mut param_last: Vec<i32> = Vec::with_capacity(np);
        for _ in 0usize..np { param_last.push(-1i32); }
        let mut res_last: Vec<i32> = Vec::with_capacity(ninst);
        for _ in 0usize..ninst { res_last.push(-1i32); }

        for ii in 0usize..ninst {
            for ai in 0usize..blocks[bi].insts[ii].args.len() {
                match blocks[bi].insts[ii].args[ai] {
                    SsaVal::Param(p) => { param_last.update(p as usize, |x| *x = i32::truncate(ii)); }
                    SsaVal::Res(r) => { res_last.update(r as usize, |x| *x = i32::truncate(ii)); }
                    SsaVal::Lit(_) => {}
                }
            }
        }
        let term_pos = i32::truncate(ninst);
        match &blocks[bi].term {
            SsaTerm::Unset => {}
            SsaTerm::Jump { args, .. } => {
                for ai in 0usize..args.len() {
                    match args[ai] {
                        SsaVal::Param(p) => { param_last.update(p as usize, |x| *x = term_pos); }
                        SsaVal::Res(r) => { res_last.update(r as usize, |x| *x = term_pos); }
                        SsaVal::Lit(_) => {}
                    }
                }
            }
            SsaTerm::Branch { cond, t_args, f_args, .. } => {
                match *cond {
                    BrCondKind::Cbz(v) | BrCondKind::Cbnz(v) | BrCondKind::Flags(_, v) => match v {
                        SsaVal::Param(p) => { param_last.update(p as usize, |x| *x = term_pos); }
                        SsaVal::Res(r) => { res_last.update(r as usize, |x| *x = term_pos); }
                        SsaVal::Lit(_) => {}
                    },
                }
                for ai in 0usize..t_args.len() {
                    match t_args[ai] {
                        SsaVal::Param(p) => { param_last.update(p as usize, |x| *x = term_pos); }
                        SsaVal::Res(r) => { res_last.update(r as usize, |x| *x = term_pos); }
                        SsaVal::Lit(_) => {}
                    }
                }
                for ai in 0usize..f_args.len() {
                    match f_args[ai] {
                        SsaVal::Param(p) => { param_last.update(p as usize, |x| *x = term_pos); }
                        SsaVal::Res(r) => { res_last.update(r as usize, |x| *x = term_pos); }
                        SsaVal::Lit(_) => {}
                    }
                }
            }
            SsaTerm::Return(vs) => {
                for ai in 0usize..vs.len() {
                    match vs[ai] {
                        SsaVal::Param(p) => { param_last.update(p as usize, |x| *x = term_pos); }
                        SsaVal::Res(r) => { res_last.update(r as usize, |x| *x = term_pos); }
                        SsaVal::Lit(_) => {}
                    }
                }
            }
        }

        for ii in 0usize..ninst {
            let op = blocks[bi].insts[ii].op;
            // Comparisons only set NZCV flags (`rd = xzr = 31`)!
            if op == SsaOp::CmpEq || op == SsaOp::CmpNe || op == SsaOp::CmpLt || op == SsaOp::CmpLe {
                blocks.update(bi, |blk| { blk.insts.update(ii, |ins| { ins.dst_reg = 31u32; }); });
                continue;
            }
            // Compute registers live STRICTLY AFTER instruction `ii`
            let mut live_after: u32 = 0u32;
            for p in 0usize..np {
                if param_last[p] > i32::truncate(ii) {
                    let pr = blocks[bi].param_regs[p];
                    if pr < 31u32 { live_after = live_after | (1u32 << pr); }
                }
            }
            for r in 0usize..ii {
                if res_last[r] > i32::truncate(ii) {
                    let rr = blocks[bi].insts[r].dst_reg;
                    if rr < 31u32 { live_after = live_after | (1u32 << rr); }
                }
            }

            // Coalescing preference: return reg or target block-param reg!
            let mut pref: u32 = 255u32;
            match &blocks[bi].term {
                SsaTerm::Return(vs) => {
                    for ri in 0usize..vs.len() {
                        if let SsaVal::Res(rk) = vs[ri] {
                            if (rk as usize) == ii { pref = u32::truncate(ri); break; }
                        }
                    }
                }
                SsaTerm::Jump { to, args } => {
                    let tu = *to as usize;
                    for ai in 0usize..args.len() {
                        if let SsaVal::Res(rk) = args[ai] {
                            if (rk as usize) == ii && ai < blocks[tu].param_regs.len() {
                                pref = blocks[tu].param_regs[ai];
                                break;
                            }
                        }
                    }
                }
                SsaTerm::Branch { t_to, t_args, f_to, f_args, .. } => {
                    let tu = *t_to as usize;
                    for ai in 0usize..t_args.len() {
                        if let SsaVal::Res(rk) = t_args[ai] {
                            if (rk as usize) == ii && ai < blocks[tu].param_regs.len() {
                                pref = blocks[tu].param_regs[ai];
                                break;
                            }
                        }
                    }
                    if pref == 255u32 {
                        let fu = *f_to as usize;
                        for ai in 0usize..f_args.len() {
                            if let SsaVal::Res(rk) = f_args[ai] {
                                if (rk as usize) == ii && ai < blocks[fu].param_regs.len() {
                                    pref = blocks[fu].param_regs[ai];
                                    break;
                                }
                            }
                        }
                    }
                }
                SsaTerm::Unset => {}
            }

            let Option::Some(dst) = pick_free_reg(live_after, pref) else { return false; };
            blocks.update(bi, |blk| { blk.insts.update(ii, |ins| { ins.dst_reg = dst; }); });
        }
    }

    // 3. Emit explicit `SsaOp::Mov` instructions before terminators to place Return values into `x0`/`x1`
    //    and align edge arguments into target block-param registers (parallel copy resolution)!
    //    NOTE: For `Branch`, moves MUST happen BEFORE any `Cmp` instruction that sets flags for `Branch`,
    //    unless they are `mov` (`orr`) / `movz` — which NEVER modify NZCV flags on A64!!
    for bi in 0usize..nblks {
        // Compute required `(src_val, src_reg, dst_reg)` parallel moves for this block's terminator
        let mut moves: Vec<(SsaVal, u32, u32)> = Vec::new();
        let mut has_edge_conflict = false;
        match &blocks[bi].term {
            SsaTerm::Return(vs) => {
                for ri in 0usize..vs.len() {
                    let sv = vs[ri];
                    let sr = match sv { SsaVal::Lit(_) => 255u32, _ => ssa_val_reg(&blocks[bi], sv) };
                    if sr != u32::truncate(ri) {
                        moves.push((sv, sr, u32::truncate(ri)));
                    }
                }
            }
            SsaTerm::Jump { to, args } => {
                let tu = *to as usize;
                for ai in 0usize..args.len() {
                    let sv = args[ai];
                    let sr = match sv { SsaVal::Lit(_) => 255u32, _ => ssa_val_reg(&blocks[bi], sv) };
                    let dr = blocks[tu].param_regs[ai];
                    if sr != dr {
                        moves.push((sv, sr, dr));
                    }
                }
            }
            SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                // Collect moves needed for BOTH arms; check if any `dst_reg` is clobbered inconsistently!
                let cond_reg = match *cond {
                    BrCondKind::Cbz(v) | BrCondKind::Cbnz(v) => ssa_val_reg(&blocks[bi], v),
                    BrCondKind::Flags(_, _) => 255u32,
                };
                let tu = *t_to as usize;
                let fu = *f_to as usize;
                let mut t_req: Vec<(SsaVal, u32, u32)> = Vec::new();
                for ai in 0usize..t_args.len() {
                    let sv = t_args[ai];
                    let sr = match sv { SsaVal::Lit(_) => 255u32, _ => ssa_val_reg(&blocks[bi], sv) };
                    let dr = blocks[tu].param_regs[ai];
                    if sr != dr { t_req.push((sv, sr, dr)); }
                }
                let mut f_req: Vec<(SsaVal, u32, u32)> = Vec::new();
                for ai in 0usize..f_args.len() {
                    let sv = f_args[ai];
                    let sr = match sv { SsaVal::Lit(_) => 255u32, _ => ssa_val_reg(&blocks[bi], sv) };
                    let dr = blocks[fu].param_regs[ai];
                    if sr != dr { f_req.push((sv, sr, dr)); }
                }
                // Check if `t_req` and `f_req` are compatible (same value for any shared `dr`, and no `dr`
                // overwrites a live source of the other arm, or `cond_reg` — if `cond_reg` IS overwritten,
                // we update `cond` to the new `Res`!).
                let mut merged = t_req;
                for fi in 0usize..f_req.len() {
                    let (fv, fsr, fdr) = f_req[fi];
                    let mut dup = false;
                    for ti in 0usize..merged.len() {
                        if merged[ti].2 == fdr {
                            if !ssa_val_eq(merged[ti].0, fv) { has_edge_conflict = true; }
                            dup = true;
                        }
                    }
                    if !dup { merged.push((fv, fsr, fdr)); }
                }
                // Also verify no move clobbers an un-moved register needed by the other arm or `cond_reg`
                let mut live_t_src: u32 = 0u32;
                for ai in 0usize..t_args.len() {
                    let sr = match t_args[ai] { SsaVal::Lit(_) => 255u32, v => ssa_val_reg(&blocks[bi], v) };
                    let dr = blocks[tu].param_regs[ai];
                    if sr == dr && sr < 31u32 { live_t_src = live_t_src | (1u32 << sr); }
                }
                let mut live_f_src: u32 = 0u32;
                for ai in 0usize..f_args.len() {
                    let sr = match f_args[ai] { SsaVal::Lit(_) => 255u32, v => ssa_val_reg(&blocks[bi], v) };
                    let dr = blocks[fu].param_regs[ai];
                    if sr == dr && sr < 31u32 { live_f_src = live_f_src | (1u32 << sr); }
                }
                for mi in 0usize..merged.len() {
                    let dr = merged[mi].2;
                    if dr < 31u32 && ((((live_t_src | live_f_src) >> dr) & 1u32) != 0u32) {
                        has_edge_conflict = true;
                    }
                    if dr == cond_reg {
                        // Safe only if `cond` value itself is the one being moved (we'll remap `cond`!)
                        let is_cond_src = match *cond {
                            BrCondKind::Cbz(cv) | BrCondKind::Cbnz(cv) => ssa_val_eq(cv, merged[mi].0),
                            _ => false,
                        };
                        if !is_cond_src { has_edge_conflict = true; }
                    }
                }
                if !has_edge_conflict {
                    moves = merged;
                }
            }
            SsaTerm::Unset => {}
        }

        if has_edge_conflict {
            return false;
        }

        // Order parallel moves topologically (using `x15` as cycle breaker if needed!)
        let mut ordered: Vec<(SsaVal, u32, u32)> = Vec::with_capacity(moves.len() + 2usize);
        let mut done: Vec<bool> = Vec::with_capacity(moves.len());
        for _ in 0usize..moves.len() { done.push(false); }
        let mut remaining = moves.len();
        let mut guard: usize = 0usize;
        while remaining > 0usize && guard < 32usize
            decreases 32usize - guard
        {
            guard += 1usize;
            let mut progressed = false;
            for i in 0usize..moves.len() {
                if done[i] { continue; }
                let dr = moves[i].2;
                let mut blocked = false;
                for j in 0usize..moves.len() {
                    if !done[j] && j != i && moves[j].1 == dr {
                        blocked = true;
                        break;
                    }
                }
                if !blocked {
                    ordered.push(moves[i]);
                    done.update(i, |x| *x = true);
                    remaining -= 1usize;
                    progressed = true;
                }
            }
            if !progressed {
                // Break cycle via scratch `x15`
                for i in 0usize..moves.len() {
                    if !done[i] {
                        let (sv, sr, _dr) = moves[i];
                        ordered.push((sv, sr, 15u32));
                        moves.update(i, |m| { m.1 = 15u32; });
                        break;
                    }
                }
            }
        }

        if remaining > 0usize {
            return false;
        }

        // Append each ordered move as a `SsaOp::Mov` instruction and update terminator operands!
        let mut moved_map: Vec<(SsaVal, u32, SsaVal)> = Vec::with_capacity(ordered.len());
        for mi in 0usize..ordered.len() {
            let (sv, sr, dr) = ordered[mi];
            // Closing a cycle: the source register is already overwritten, so read the `x15` copy.
            let mut src = sv;
            if sr == 15u32 {
                for k in 0usize..moved_map.len() {
                    if moved_map[k].1 == 15u32 && ssa_val_eq(moved_map[k].0, sv) { src = moved_map[k].2; }
                }
            }
            let new_res = SsaVal::Res(u32::truncate(blocks[bi].insts.len()));
            let mut ma: Vec<SsaVal> = Vec::with_capacity(1usize);
            ma.push(src);
            let mut msa: Vec<SsaVal> = Vec::with_capacity(1usize);
            msa.push(src);
            blocks.update(bi, |blk| {
                blk.insts.push(SsaInst {
                    op: SsaOp::Mov,
                    src_op: SsaOp::Mov,
                    args: ma,
                    src_args: msa,
                    trap_site: Option::None,
                    dead: false,
                    dst_reg: dr,
                });
            });
            moved_map.push((sv, dr, new_res));
        }
        if moved_map.len() > 0usize {
            let lookup_moved = |v: SsaVal, want_dr: u32, mm: &[(SsaVal, u32, SsaVal)]| -> SsaVal {
                for k in 0usize..mm.len() {
                    if ssa_val_eq(mm[k].0, v) && mm[k].1 == want_dr {
                        return mm[k].2;
                    }
                }
                v
            };
            let lookup_moved_any = |v: SsaVal, mm: &[(SsaVal, u32, SsaVal)]| -> SsaVal {
                for k in 0usize..mm.len() {
                    if ssa_val_eq(mm[k].0, v) && mm[k].1 != 15u32 { return mm[k].2; }
                }
                v
            };
            let nterm = match &blocks[bi].term {
                SsaTerm::Unset => SsaTerm::Unset,
                SsaTerm::Return(vs) => {
                    let mut nv: Vec<SsaVal> = Vec::with_capacity(vs.len());
                    for ri in 0usize..vs.len() {
                        nv.push(lookup_moved(vs[ri], u32::truncate(ri), moved_map.as_slice()));
                    }
                    SsaTerm::Return(nv)
                }
                SsaTerm::Jump { to, args } => {
                    let tu = *to as usize;
                    let mut na: Vec<SsaVal> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() {
                        na.push(lookup_moved(args[ai], blocks[tu].param_regs[ai], moved_map.as_slice()));
                    }
                    SsaTerm::Jump { to: *to, args: na }
                }
                SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                    let nc = match *cond {
                        BrCondKind::Cbz(v) => BrCondKind::Cbz(lookup_moved_any(v, moved_map.as_slice())),
                        BrCondKind::Cbnz(v) => BrCondKind::Cbnz(lookup_moved_any(v, moved_map.as_slice())),
                        BrCondKind::Flags(cc, v) => BrCondKind::Flags(cc, v),
                    };
                    let tu = *t_to as usize;
                    let mut nta: Vec<SsaVal> = Vec::with_capacity(t_args.len());
                    for ai in 0usize..t_args.len() {
                        nta.push(lookup_moved(t_args[ai], blocks[tu].param_regs[ai], moved_map.as_slice()));
                    }
                    let fu = *f_to as usize;
                    let mut nfa: Vec<SsaVal> = Vec::with_capacity(f_args.len());
                    for ai in 0usize..f_args.len() {
                        nfa.push(lookup_moved(f_args[ai], blocks[fu].param_regs[ai], moved_map.as_slice()));
                    }
                    SsaTerm::Branch { cond: nc, t_to: *t_to, t_args: nta, f_to: *f_to, f_args: nfa }
                }
            };
            blocks.update(bi, |blk| { blk.term = nterm; });
        }
        // CoreD `Switch` checks raw `Nat` equality (`CoreD.key (.Word .W64 n) = some n`),
        // whereas `Pcb.valToSpecVal` reduces `n % 2^64`. If block 0 still switches directly
        // on an unreduced entry `SsaVal::Param(p)`, normalize it through an in-place `Mov`
        // (`WrapOr(Param(p), 0)`) so the scrutinee is strictly reduced mod 2^64.
        if bi == 0usize {
            let unreduced_p: Option<u32> = match &blocks[0usize].term {
                SsaTerm::Branch { cond: BrCondKind::Cbz(SsaVal::Param(p)), .. }
                | SsaTerm::Branch { cond: BrCondKind::Cbnz(SsaVal::Param(p)), .. } => Option::Some(*p),
                _ => Option::None,
            };
            if let Option::Some(p) = unreduced_p {
                let pr = if (p as usize) < blocks[0usize].param_regs.len() {
                    blocks[0usize].param_regs[p as usize]
                } else {
                    p
                };
                let new_res = SsaVal::Res(u32::truncate(blocks[0usize].insts.len()));
                let mut ma: Vec<SsaVal> = Vec::with_capacity(1usize);
                ma.push(SsaVal::Param(p));
                let mut msa: Vec<SsaVal> = Vec::with_capacity(1usize);
                msa.push(SsaVal::Param(p));
                blocks.update(0usize, |blk| {
                    blk.insts.push(SsaInst {
                        op: SsaOp::Mov,
                        src_op: SsaOp::Mov,
                        args: ma,
                        src_args: msa,
                        trap_site: Option::None,
                        dead: false,
                        dst_reg: pr,
                    });
                });
                let nterm0 = match &blocks[0usize].term {
                    SsaTerm::Branch { cond: BrCondKind::Cbz(_), t_to, t_args, f_to, f_args }
                    | SsaTerm::Branch { cond: BrCondKind::Cbnz(_), t_to, t_args, f_to, f_args } => {
                        let is_cbz = match blocks[0usize].term {
                            SsaTerm::Branch { cond: BrCondKind::Cbz(_), .. } => true,
                            _ => false,
                        };
                        let mut nta: Vec<SsaVal> = Vec::with_capacity(t_args.len());
                        for ai in 0usize..t_args.len() {
                            nta.push(if ssa_val_eq(t_args[ai], SsaVal::Param(p)) { new_res } else { t_args[ai] });
                        }
                        let mut nfa: Vec<SsaVal> = Vec::with_capacity(f_args.len());
                        for ai in 0usize..f_args.len() {
                            nfa.push(if ssa_val_eq(f_args[ai], SsaVal::Param(p)) { new_res } else { f_args[ai] });
                        }
                        SsaTerm::Branch {
                            cond: if is_cbz { BrCondKind::Cbz(new_res) } else { BrCondKind::Cbnz(new_res) },
                            t_to: *t_to,
                            t_args: nta,
                            f_to: *f_to,
                            f_args: nfa,
                        }
                    }
                    _ => SsaTerm::Unset,
                };
                blocks.update(0usize, |blk| { blk.term = nterm0; });
            }
        }
    }
    true
}

fn ssa_val_to_pcc_opnd(v: SsaVal) -> PccOpnd {
    match v {
        SsaVal::Param(k) => PccOpnd::Param(k),
        SsaVal::Res(k) => PccOpnd::Res(k),
        SsaVal::Lit(0u64) => PccOpnd::Lit0,
        SsaVal::Lit(1u64) => PccOpnd::Lit1,
        SsaVal::Lit(n) => PccOpnd::LitU64(n),
    }
}

fn ssa_op_to_pcc_op(op: SsaOp) -> PccOp {
    match op {
        SsaOp::ChkAdd => PccOp::ChkAdd,
        SsaOp::ChkSub => PccOp::ChkSub,
        SsaOp::ChkShl => PccOp::ChkShl,
        SsaOp::ChkShr => PccOp::ChkShr,
        SsaOp::WrapAdd => PccOp::WrapAdd,
        SsaOp::WrapSub => PccOp::WrapSub,
        SsaOp::WrapMul => PccOp::WrapMul,
        SsaOp::WrapAnd => PccOp::WrapAnd,
        SsaOp::WrapOr | SsaOp::Mov => PccOp::WrapOr,
        SsaOp::WrapXor => PccOp::WrapXor,
        SsaOp::WrapShl => PccOp::WrapShl,
        SsaOp::WrapShr => PccOp::WrapShr,
        SsaOp::Index => PccOp::Index,
        SsaOp::Index32 => PccOp::Index32,
        SsaOp::IndexU | SsaOp::LoadU64Off => PccOp::IndexU,
        SsaOp::IndexU32 => PccOp::IndexU32,
        SsaOp::CmpEq => PccOp::CmpEq,
        SsaOp::CmpNe => PccOp::CmpNe,
        SsaOp::CmpLt => PccOp::CmpLt,
        SsaOp::CmpLe => PccOp::CmpLe,
        SsaOp::Select => PccOp::Select,
        SsaOp::AddLsr1 => PccOp::AddLsr1,
        SsaOp::AddLsl1 => PccOp::AddLsl1,
        SsaOp::Clz64 => PccOp::Clz64,
        SsaOp::Widen => PccOp::Widen,
    }
}

fn push_words_le(words: &[u32]) -> Vec<u8> with Alloc {
    let mut code: Vec<u8> = Vec::with_capacity(words.len() * 4usize);
    for i in 0usize..words.len() {
        let w = words[i];
        code.push(u8::truncate(w & 0xffu32));
        code.push(u8::truncate((w >> 8u32) & 0xffu32));
        code.push(u8::truncate((w >> 16u32) & 0xffu32));
        code.push(u8::truncate((w >> 24u32) & 0xffu32));
    }
    code
}

struct PccContractMeta {
    param_names: Vec<String>,
    ret_name: String,
    all_u64_sig: bool,
    is_slice_u32_sig: bool,
    req_expr_lean: String,
    ens_expr_lean: String,
    pre_u64_le_pairs: Vec<(u32, u32)>,
    kernel_eq_lean_const: String,
    kernel_prefix_lean_const: String,
    tactile_proof_meta: Option<TactileLoopProofMeta>,
}

impl Drop for PccContractMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccContractMeta {
            param_names,
            ret_name,
            all_u64_sig: _,
            is_slice_u32_sig: _,
            req_expr_lean,
            ens_expr_lean,
            pre_u64_le_pairs,
            kernel_eq_lean_const,
            kernel_prefix_lean_const,
            tactile_proof_meta,
        } = self;
        let _ = (
            param_names,
            ret_name,
            req_expr_lean,
            ens_expr_lean,
            pre_u64_le_pairs,
            kernel_eq_lean_const,
            kernel_prefix_lean_const,
            tactile_proof_meta,
        );
    }
}

/// Emits real 32-bit A64 hardware words via `machine/a64/emit.tl` + `machine/a64/trap.tl`, AND
/// extracts the exact 4-stage `PccFunArtifact` directly from the same SSA blocks + emitted words!
fn emit_ssa_to_a64_and_pcc(
    fid: FunId,
    fn_name: &str,
    arity: u32,
    ret_arity: u32,
    blocks: &[SsaBlock],
    sites: Vec<(u32, u32, u32)>,
    facts: Vec<(u32, u32, u32)>,
    elide_proved_checks: bool,
    meta: PccContractMeta,
) -> Option<(EmittedFun, Option<PccFunArtifact>)> with Alloc {
    let nblks = blocks.len();
    let mut words: Vec<u32> = Vec::with_capacity(32usize);
    let mut blk_word_starts: Vec<u32> = Vec::with_capacity(nblks);

    // Track branch patches: `(word_idx, kind_tag, target_blk, aux_u32)`
    // kind_tag: 0 = B, 1 = BCond(cond_code), 2 = Cbz(rt), 3 = Cbnz(rt)
    let mut br_patches: Vec<(usize, u8, u32, u32)> = Vec::new();
    let mut pending_traps: Vec<PendingTrapSite> = Vec::new();
    let mut trap_patches: Vec<(usize, usize, A64CondX)> = Vec::new();

    for bi in 0usize..nblks {
        blk_word_starts.push(u32::truncate(words.len()));
        let blk = &blocks[bi];
        // The `Cmp` whose result NZCV holds, so a `Flags` branch or `Select` never reads flags
        // clobbered by a later `subs`/`adds`; anything else goes to the framed backend.
        let mut nzcv_of: u32 = 0xffff_ffffu32;

        for ii in 0usize..blk.insts.len() {
            let ins = &blk.insts[ii];
            let rd = ins.dst_reg;
            match ins.op {
                SsaOp::Index | SsaOp::Index32 | SsaOp::ChkAdd | SsaOp::ChkSub => nzcv_of = 0xffff_ffffu32,
                SsaOp::CmpEq | SsaOp::CmpNe | SsaOp::CmpLt | SsaOp::CmpLe => nzcv_of = u32::truncate(ii),
                _ => {}
            }
            match ins.op {
                SsaOp::Mov => {
                    match ins.args[0usize] {
                        SsaVal::Lit(0u64) => {
                            let Result::Ok(w) = encode_mov_reg(W::W64, rd, 31u32) else { return Option::None; };
                            words.push(w);
                        }
                        SsaVal::Lit(v) => {
                            let (imm16, hw): (u16, u32) = if v <= 65535u64 {
                                (u16::truncate(v), 0u32)
                            } else if (v & 0xffffu64) == 0u64 && (v >> 16u32) <= 65535u64 {
                                (u16::truncate(v >> 16u32), 1u32)
                            } else if (v & 0xffff_ffffu64) == 0u64 && (v >> 32u32) <= 65535u64 {
                                (u16::truncate(v >> 32u32), 2u32)
                            } else if (v & 0xffff_ffff_ffffu64) == 0u64 {
                                (u16::truncate(v >> 48u32), 3u32)
                            } else {
                                return Option::None;
                            };
                            let Result::Ok(w) = encode_movz(W::W64, rd, imm16, hw) else { return Option::None; };
                            words.push(w);
                        }
                        other => {
                            let rm = ssa_val_reg(blk, other);
                            let Result::Ok(w) = encode_mov_reg(W::W64, rd, rm) else { return Option::None; };
                            words.push(w);
                        }
                    }
                }
                SsaOp::WrapAdd => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    match ins.args[1usize] {
                        SsaVal::Lit(v) => {
                            let Result::Ok(w) = encode_add_sub_imm(W::W64, false, false, rd, rn, u32::truncate(v), false) else { return Option::None; };
                            words.push(w);
                        }
                        other => {
                            let rm = ssa_val_reg(blk, other);
                            let Result::Ok(w) = encode_alu_reg(W::W64, Bin::Add, false, rd, rn, rm) else { return Option::None; };
                            words.push(w);
                        }
                    }
                }
                SsaOp::WrapSub => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    match ins.args[1usize] {
                        SsaVal::Lit(v) => {
                            let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, rd, rn, u32::truncate(v), false) else { return Option::None; };
                            words.push(w);
                        }
                        other => {
                            let rm = ssa_val_reg(blk, other);
                            let Result::Ok(w) = encode_alu_reg(W::W64, Bin::Sub, false, rd, rn, rm) else { return Option::None; };
                            words.push(w);
                        }
                    }
                }
                SsaOp::WrapMul => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    let rm = ssa_val_reg(blk, ins.args[1usize]);
                    let Result::Ok(w) = encode_madd_msub(W::W64, false, rd, rn, rm, 31u32) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::ChkAdd => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    match ins.args[1usize] {
                        SsaVal::Lit(v) => {
                            let Result::Ok(w) = encode_add_sub_imm(W::W64, false, true, rd, rn, u32::truncate(v), false) else { return Option::None; };
                            words.push(w);
                        }
                        other => {
                            let rm = ssa_val_reg(blk, other);
                            let Result::Ok(w) = encode_alu_reg(W::W64, Bin::Add, true, rd, rn, rm) else { return Option::None; };
                            words.push(w);
                        }
                    }
                    let sid = match ins.trap_site { Option::Some(s) => s, Option::None => 0u32 };
                    let pidx = pending_traps.len();
                    pending_traps.push(PendingTrapSite { fun: fid, site: sid, kind: TrapKind::Overflow, abort_x0: Option::None });
                    trap_patches.push((words.len(), pidx, A64CondX::Cs));
                    let Result::Ok(wb) = encode_b_cond(A64CondX::Cs, 0i32) else { return Option::None; };
                    words.push(wb);
                }
                SsaOp::ChkSub => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    match ins.args[1usize] {
                        SsaVal::Lit(v) => {
                            let Result::Ok(w) = encode_add_sub_imm(W::W64, true, true, rd, rn, u32::truncate(v), false) else { return Option::None; };
                            words.push(w);
                        }
                        other => {
                            let rm = ssa_val_reg(blk, other);
                            let Result::Ok(w) = encode_alu_reg(W::W64, Bin::Sub, true, rd, rn, rm) else { return Option::None; };
                            words.push(w);
                        }
                    }
                    let sid = match ins.trap_site { Option::Some(s) => s, Option::None => 0u32 };
                    let pidx = pending_traps.len();
                    pending_traps.push(PendingTrapSite { fun: fid, site: sid, kind: TrapKind::Overflow, abort_x0: Option::None });
                    trap_patches.push((words.len(), pidx, A64CondX::Cc));
                    let Result::Ok(wb) = encode_b_cond(A64CondX::Cc, 0i32) else { return Option::None; };
                    words.push(wb);
                }
                SsaOp::WrapAnd => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    let rm = ssa_val_reg(blk, ins.args[1usize]);
                    let Result::Ok(w) = encode_alu_reg(W::W64, Bin::And, false, rd, rn, rm) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::WrapOr => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    let rm = ssa_val_reg(blk, ins.args[1usize]);
                    let Result::Ok(w) = encode_alu_reg(W::W64, Bin::Or, false, rd, rn, rm) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::WrapXor => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    let rm = ssa_val_reg(blk, ins.args[1usize]);
                    let Result::Ok(w) = encode_alu_reg(W::W64, Bin::Xor, false, rd, rn, rm) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::WrapShl | SsaOp::ChkShl => {
                    let rm = ssa_val_reg(blk, ins.args[0usize]);
                    let SsaVal::Lit(sh) = ins.args[1usize] else { return Option::None; };
                    if ins.op == SsaOp::ChkShl {
                        // Checked shift amount `< 64`
                        let Result::Ok(wc) = encode_add_sub_imm(W::W64, true, true, 31u32, 31u32, 0u32, false) else { return Option::None; };
                        let _ = wc;
                        let sid = match ins.trap_site { Option::Some(s) => s, Option::None => 0u32 };
                        if sh >= 64u64 {
                            let pidx = pending_traps.len();
                            pending_traps.push(PendingTrapSite { fun: fid, site: sid, kind: TrapKind::Overflow, abort_x0: Option::None });
                            trap_patches.push((words.len(), pidx, A64CondX::Al));
                            let Result::Ok(wb) = encode_b_cond(A64CondX::Al, 0i32) else { return Option::None; };
                            words.push(wb);
                        }
                    }
                    // `add rd, xzr, rm, lsl #sh` (1 cycle on Apple Silicon, decoded by `MirA64.lean::a64DecodeWord`!)
                    let Result::Ok(w) = encode_alu_reg_shifted(W::W64, false, false, rd, 31u32, rm, 0u32, u32::truncate(sh)) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::WrapShr | SsaOp::ChkShr => {
                    let rm = ssa_val_reg(blk, ins.args[0usize]);
                    let SsaVal::Lit(sh) = ins.args[1usize] else { return Option::None; };
                    // `add rd, xzr, rm, lsr #sh` (1 cycle on Apple Silicon, decoded by `MirA64.lean::a64DecodeWord`!)
                    let Result::Ok(w) = encode_alu_reg_shifted(W::W64, false, false, rd, 31u32, rm, 1u32, u32::truncate(sh)) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::AddLsr1 => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    let rm = ssa_val_reg(blk, ins.args[1usize]);
                    let Result::Ok(w) = encode_alu_reg_shifted(W::W64, false, false, rd, rn, rm, 1u32, 1u32) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::AddLsl1 => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    let rm = ssa_val_reg(blk, ins.args[1usize]);
                    let Result::Ok(w) = encode_alu_reg_shifted(W::W64, false, false, rd, rn, rm, 0u32, 1u32) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::Clz64 => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    // `clz x_d, x_n` = 0xdac01000 | (rn << 5) | rd (decoded by `MirA64.lean::a64DecodeWord` as `.ExtWord .W64 4 rd rn 0`!)
                    words.push(0xdac0_1000u32 | ((rn & 0x1fu32) << 5u32) | (rd & 0x1fu32));
                }
                SsaOp::Widen => {
                    let rm = ssa_val_reg(blk, ins.args[0usize]);
                    // `mov w_d, w_m` (`orr w_d, wzr, w_m`) zero-extends 32-bit `u32` into 64-bit `x_d` (verified by `MachineA64.lean::a64BridgeStepInst`)!
                    let Result::Ok(w) = encode_mov_reg(W::W32, rd, rm) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::IndexU | SsaOp::IndexU32 => {
                    let ptr_r = ssa_val_reg(blk, ins.args[0usize]);
                    let idx_r = ssa_val_reg(blk, ins.args[1usize]);
                    let ew = if ins.op == SsaOp::IndexU32 { W::W32 } else { W::W64 };
                    let Result::Ok(w) = encode_ldst_reg(ew, true, rd, ptr_r, idx_r, true) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::LoadU64Off => {
                    let base_r = ssa_val_reg(blk, ins.args[0usize]);
                    let SsaVal::Lit(off) = ins.args[1usize] else { return Option::None; };
                    let Result::Ok(w) = encode_ldst_uoff(W::W64, true, rd, base_r, u32::truncate(off)) else { return Option::None; };
                    words.push(w);
                }
                SsaOp::Index | SsaOp::Index32 => {
                    let ptr_r = ssa_val_reg(blk, ins.args[0usize]);
                    let len_r = ssa_val_reg(blk, ins.args[1usize]);
                    let idx_r = ssa_val_reg(blk, ins.args[2usize]);
                    let Result::Ok(wc) = encode_alu_reg(W::W64, Bin::Sub, true, 31u32, idx_r, len_r) else { return Option::None; };
                    words.push(wc);
                    let sid = match ins.trap_site { Option::Some(s) => s, Option::None => 0u32 };
                    let pidx = pending_traps.len();
                    pending_traps.push(PendingTrapSite { fun: fid, site: sid, kind: TrapKind::Bounds, abort_x0: Option::None });
                    trap_patches.push((words.len(), pidx, A64CondX::Cs));
                    let Result::Ok(wb) = encode_b_cond(A64CondX::Cs, 0i32) else { return Option::None; };
                    words.push(wb);
                    let ew = if ins.op == SsaOp::Index32 { W::W32 } else { W::W64 };
                    let Result::Ok(wl) = encode_ldst_reg(ew, true, rd, ptr_r, idx_r, true) else { return Option::None; };
                    words.push(wl);
                }
                SsaOp::CmpEq | SsaOp::CmpNe | SsaOp::CmpLt | SsaOp::CmpLe => {
                    let rn = ssa_val_reg(blk, ins.args[0usize]);
                    match ins.args[1usize] {
                        SsaVal::Lit(v) => {
                            let Result::Ok(w) = encode_add_sub_imm(W::W64, true, true, 31u32, rn, u32::truncate(v), false) else { return Option::None; };
                            words.push(w);
                        }
                        other => {
                            let rm = ssa_val_reg(blk, other);
                            let Result::Ok(w) = encode_alu_reg(W::W64, Bin::Sub, true, 31u32, rn, rm) else { return Option::None; };
                            words.push(w);
                        }
                    }
                }
                SsaOp::Select => {
                    let rn = ssa_val_reg(blk, ins.args[1usize]);
                    let rm = ssa_val_reg(blk, ins.args[2usize]);
                    if !ssa_val_eq(ins.args[0usize], SsaVal::Res(nzcv_of)) { return Option::None; }
                    let cond = match blk.insts[nzcv_of as usize].op {
                        SsaOp::CmpEq => A64CondX::Eq,
                        SsaOp::CmpNe => A64CondX::Ne,
                        SsaOp::CmpLt => A64CondX::Cc,
                        _ => A64CondX::Ls,
                    };
                    let Result::Ok(w) = encode_cond_sel(W::W64, false, cond, rd, rn, rm) else { return Option::None; };
                    words.push(w);
                }
            }
        }

        // Emit block terminator
        match &blk.term {
            SsaTerm::Unset => return Option::None,
            SsaTerm::Return(_) => {
                words.push(encode_ret());
            }
            SsaTerm::Jump { to, .. } => {
                if (*to as usize) != bi + 1usize {
                    br_patches.push((words.len(), 0u8, *to, 0u32));
                    let Result::Ok(w) = encode_b(0i32) else { return Option::None; };
                    words.push(w);
                }
            }
            SsaTerm::Branch { cond, t_to, f_to, .. } => {
                match *cond {
                    BrCondKind::Cbz(v) => {
                        let rt = ssa_val_reg(blk, v);
                        br_patches.push((words.len(), 2u8, *t_to, rt));
                        let Result::Ok(w) = encode_cbz_cbnz(W::W64, false, rt, 0i32) else { return Option::None; };
                        words.push(w);
                    }
                    BrCondKind::Cbnz(v) => {
                        let rt = ssa_val_reg(blk, v);
                        br_patches.push((words.len(), 3u8, *t_to, rt));
                        let Result::Ok(w) = encode_cbz_cbnz(W::W64, true, rt, 0i32) else { return Option::None; };
                        words.push(w);
                    }
                    BrCondKind::Flags(cc, v) => {
                        if !ssa_val_eq(v, SsaVal::Res(nzcv_of)) { return Option::None; }
                        let ccode: u32 = match cc {
                            A64CondX::Eq => 0u32, A64CondX::Ne => 1u32,
                            A64CondX::Cs => 2u32, A64CondX::Cc => 3u32,
                            A64CondX::Hi => 8u32, A64CondX::Ls => 9u32,
                            _ => 0u32,
                        };
                        br_patches.push((words.len(), 1u8, *t_to, ccode));
                        let Result::Ok(w) = encode_b_cond(cc, 0i32) else { return Option::None; };
                        words.push(w);
                    }
                }
                if (*f_to as usize) != bi + 1usize {
                    br_patches.push((words.len(), 0u8, *f_to, 0u32));
                    let Result::Ok(w) = encode_b(0i32) else { return Option::None; };
                    words.push(w);
                }
            }
        }
    }

    // Patch all branch offsets
    for pi in 0usize..br_patches.len() {
        let (widx, kind, tgt_blk, aux) = br_patches[pi];
        let tgt_w = blk_word_starts[tgt_blk as usize].cast_signed();
        let rel = tgt_w - i32::truncate(widx);
        let patched = match kind {
            0u8 => encode_b(rel),
            1u8 => {
                let cc = match aux {
                    0u32 => A64CondX::Eq, 1u32 => A64CondX::Ne,
                    2u32 => A64CondX::Cs, 3u32 => A64CondX::Cc,
                    8u32 => A64CondX::Hi, 9u32 => A64CondX::Ls,
                    _ => A64CondX::Eq,
                };
                encode_b_cond(cc, rel)
            }
            2u8 => encode_cbz_cbnz(W::W64, false, aux, rel),
            _ => encode_cbz_cbnz(W::W64, true, aux, rel),
        };
        let Result::Ok(pw) = patched else { return Option::None; };
        words.update(widx, |x| *x = pw);
    }

    // Emit out-of-line `brk` trap stubs (only non-empty when `--no-elide-notrap`!)
    let stub_base = u32::truncate(words.len()) * 4u32;
    let mut trap_table = TrapTable::new();
    if pending_traps.len() > 0usize {
        let Result::Ok(stubs) = emit_trap_stubs(stub_base, pending_traps.as_slice(), &mut trap_table) else { return Option::None; };
        for si in 0usize..stubs.len() {
            for wi in 0usize..stubs[si].words.len() {
                words.push(stubs[si].words[wi]);
            }
        }
        for ti in 0usize..trap_patches.len() {
            let (widx, pidx, cond) = trap_patches[ti];
            if pidx >= stubs.len() { return Option::None; }
            let tgt_w = (stubs[pidx].stub_entry_off / 4u32).cast_signed();
            let rel = tgt_w - i32::truncate(widx);
            let Result::Ok(pw) = encode_b_cond(cond, rel) else { return Option::None; };
            words.update(widx, |x| *x = pw);
        }
    }

    let code = push_words_le(words.as_slice());
    let mut blk_offs_r: Radix<u32> = Radix::new();
    for bi in 0usize..nblks {
        let _ = blk_offs_r.push(blk_word_starts[bi] * 4u32);
    }
    let witness = LayoutWitnessX {
        fid,
        seg_idx: 0u32,
        code_off: 0u32,
        code_len: u32::truncate(code.len()),
        blk_offsets: blk_offs_r,
        trap_sites: trap_table.sites.clone(),
    };
    let frame = FrameLayout {
        is_frameless_leaf: true,
        outgoing_arg_bytes: 0u32,
        frame_bytes: 0u32,
        needs_probe: false,
        has_probe: false,
        slots: Vec::new(),
        callee_save: CalleeSaveRecordX {
            clobbered_mask: BitSet::empty(),
            saved_mask: BitSet::empty(),
            restored_mask: BitSet::empty(),
            save_slots: Vec::new(),
        },
    };
    let em = EmittedFun {
        fid,
        code,
        relocs: Vec::new(),
        witness,
        trap_table,
        frame,
    };

    let mut has_wrap_mul = false;
    for bi in 0usize..nblks {
        for ii in 0usize..blocks[bi].insts.len() {
            let ins = &blocks[bi].insts[ii];
            if ins.op == SsaOp::WrapMul || ins.src_op == SsaOp::WrapMul {
                has_wrap_mul = true;
            }
        }
    }

    if !elide_proved_checks || pending_traps.len() > 0usize || has_wrap_mul || nblks > 16usize || words.len() > 256usize {
        return Option::Some((em, Option::None));
    }

    // ---- Automatically extract 4-stage `PccFunArtifact` directly from `blocks` + `words`! ----
    // 1. Cut-set (`head_blks`: entry + any target of a back-edge `dst <= src`) and `topo_ranks` (`(N - 1) - bi`)
    let mut is_head: Vec<bool> = Vec::with_capacity(nblks);
    for bi in 0usize..nblks { is_head.push(bi == 0usize || blocks[bi].is_loop_head); }
    for bi in 0usize..nblks {
        match &blocks[bi].term {
            SsaTerm::Jump { to, .. } => { if (*to as usize) <= bi { is_head.update(*to as usize, |x| *x = true); } }
            SsaTerm::Branch { t_to, f_to, .. } => {
                if (*t_to as usize) <= bi { is_head.update(*t_to as usize, |x| *x = true); }
                if (*f_to as usize) <= bi { is_head.update(*f_to as usize, |x| *x = true); }
            }
            _ => {}
        }
    }
    let mut head_blks: Vec<u32> = Vec::new();
    let mut topo_ranks: Vec<(u32, u32)> = Vec::with_capacity(nblks);
    for bi in 0usize..nblks {
        if is_head[bi] { head_blks.push(u32::truncate(bi)); }
        topo_ranks.push((u32::truncate(bi), u32::truncate(nblks - 1usize - bi)));
    }

    // 2. Per-block `site_masks`
    let mut site_masks: Vec<(u32, u32)> = Vec::new();
    for bi in 0usize..nblks {
        let mut mask: u32 = 0u32;
        for si in 0usize..sites.len() {
            if sites[si].1 == u32::truncate(bi) {
                mask = mask | (1u32 << sites[si].2);
            }
        }
        if mask != 0u32 { site_masks.push((u32::truncate(bi), mask)); }
    }

    // 3. Build `PccBlock`s, `PccWalkEntry`s, and physical register witnesses in lockstep!
    let mut pcc_blocks: Vec<PccBlock> = Vec::with_capacity(nblks);
    let mut walk: Vec<PccWalkEntry> = Vec::new();
    let mut blk_offsets: Vec<u32> = Vec::with_capacity(nblks);
    let mut blk_param_regs: Vec<(u32, Vec<u32>)> = Vec::with_capacity(nblks);
    let mut blk_inst_regs: Vec<(u32, Vec<u32>)> = Vec::with_capacity(nblks);
    let mut blk_param_is_slice: Vec<Vec<bool>> = Vec::with_capacity(nblks);
    let mut has_loop = false;
    for bi in 0usize..nblks {
        if bi > 0usize && is_head[bi] { has_loop = true; }
    }

    for bi in 0usize..nblks {
        blk_offsets.push(blk_word_starts[bi] * 4u32);
        let blk = &blocks[bi];
        let mut pbody: Vec<PccInst> = Vec::with_capacity(blk.insts.len());
        let mut pregs_copy: Vec<u32> = Vec::with_capacity(blk.param_regs.len());
        for pi in 0usize..blk.param_regs.len() {
            pregs_copy.push(blk.param_regs[pi]);
        }
        blk_param_regs.push((u32::truncate(bi), pregs_copy));
        let mut psl_copy: Vec<bool> = Vec::with_capacity(blk.num_params as usize);
        for pi in 0usize..(blk.num_params as usize) {
            psl_copy.push(pi < blk.param_is_slice_u32.len() && blk.param_is_slice_u32[pi]);
        }
        blk_param_is_slice.push(psl_copy);
        let mut iregs: Vec<u32> = Vec::with_capacity(blk.insts.len());
        let mut inst_is_slice_u32: Vec<bool> = Vec::with_capacity(blk.insts.len());
        let mut next_node: u32 = blk.num_params;

        // Detect inverted flag-branch polarity so Core0/MIR/A64Phys match emitted A64 branch semantics!
        let mut br_cmp_idx: Option<usize> = Option::None;
        let mut br_cmp_cc: A64CondX = A64CondX::Eq;
        if let SsaTerm::Branch { cond: BrCondKind::Flags(cc, SsaVal::Res(ck)), .. } = &blk.term {
            br_cmp_idx = Option::Some(*ck as usize);
            br_cmp_cc = *cc;
        }

        for ii in 0usize..blk.insts.len() {
            let ins = &blk.insts[ii];
            let mut p_src_op = if ins.src_op == SsaOp::LoadU64Off { PccOp::Index } else { ssa_op_to_pcc_op(ins.src_op) };
            let mut p_mir_op = ssa_op_to_pcc_op(ins.op);
            let mut swap_cmp_args = false;
            if let Option::Some(cidx) = br_cmp_idx {
                if cidx == ii && ins.args.len() == 2usize {
                    if ins.op == SsaOp::CmpLt && br_cmp_cc == A64CondX::Cs {
                        p_src_op = PccOp::CmpLe;
                        p_mir_op = PccOp::CmpLe;
                        swap_cmp_args = true;
                    } else if ins.op == SsaOp::CmpLe && br_cmp_cc == A64CondX::Hi {
                        p_src_op = PccOp::CmpLt;
                        p_mir_op = PccOp::CmpLt;
                        swap_cmp_args = true;
                    } else if ins.op == SsaOp::CmpEq && br_cmp_cc == A64CondX::Ne {
                        p_src_op = PccOp::CmpNe;
                        p_mir_op = PccOp::CmpNe;
                    } else if ins.op == SsaOp::CmpNe && br_cmp_cc == A64CondX::Eq {
                        p_src_op = PccOp::CmpEq;
                        p_mir_op = PccOp::CmpEq;
                    }
                }
            }
            let is_cmp_op = ins.op == SsaOp::CmpEq || ins.op == SsaOp::CmpNe
                || ins.op == SsaOp::CmpLt || ins.op == SsaOp::CmpLe;
            iregs.push(if is_cmp_op { 31u32 } else { ins.dst_reg });

            let mut pargs: Vec<PccOpnd> = Vec::with_capacity(ins.args.len() + 1usize);
            let mut wargs: Vec<u32> = Vec::with_capacity(ins.args.len() + 1usize);
            if ins.op == SsaOp::Mov {
                let src_is_slice = match ins.args[0usize] {
                    SsaVal::Param(p) => (p as usize) < blk.param_is_slice_u32.len() && blk.param_is_slice_u32[p as usize],
                    SsaVal::Res(r) => (r as usize) < inst_is_slice_u32.len() && inst_is_slice_u32[r as usize],
                    SsaVal::Lit(_) => false,
                };
                let o0 = ssa_val_to_pcc_opnd(ins.args[0usize]);
                let n0 = match ins.args[0usize] {
                    SsaVal::Param(p) => p,
                    SsaVal::Res(r) => blk.num_params + r,
                    SsaVal::Lit(_) => 0u32,
                };
                if src_is_slice {
                    // Copying a `.Slice` register must use `Select [LitBool true, o0, o0]` (`PccOp::SliceCopy`)!
                    p_src_op = PccOp::SliceCopy;
                    p_mir_op = PccOp::SliceCopy;
                    pargs.push(o0);
                    wargs.push(0u32);
                    wargs.push(n0);
                    wargs.push(n0);
                    inst_is_slice_u32.push(true);
                } else {
                    // Represented as `WrapOr(v, Lit0)` (2 args)
                    pargs.push(o0);
                    pargs.push(PccOpnd::Lit0);
                    wargs.push(n0);
                    wargs.push(0u32);
                    inst_is_slice_u32.push(false);
                }
            } else {
                let n_args = if swap_cmp_args { 2usize } else { ins.args.len() };
                for oi in 0usize..n_args {
                    let ai = if swap_cmp_args { 1usize - oi } else { oi };
                    pargs.push(ssa_val_to_pcc_opnd(ins.args[ai]));
                    wargs.push(match ins.args[ai] {
                        SsaVal::Param(p) => p,
                        SsaVal::Res(r) => blk.num_params + r,
                        SsaVal::Lit(_) => 0u32,
                    });
                }
                inst_is_slice_u32.push(false);
            }
            pbody.push(PccInst { src_op: p_src_op, mir_op: p_mir_op, args: pargs });
            let w_reg = if ins.dst_reg < 31u32 { ins.dst_reg } else { 0u32 };
            walk.push(PccWalkEntry {
                sym_op: p_mir_op,
                args: wargs,
                src_node: next_node,
                dst_reg: w_reg,
            });
            next_node += 1u32;
        }
        blk_inst_regs.push((u32::truncate(bi), iregs));

        let pterm = match &blk.term {
            SsaTerm::Return(vs) => {
                let mut rvs: Vec<PccOpnd> = Vec::with_capacity(vs.len());
                for ri in 0usize..vs.len() { rvs.push(ssa_val_to_pcc_opnd(vs[ri])); }
                PccTerm::Return(rvs)
            }
            SsaTerm::Jump { to, args } => {
                let mut eargs: Vec<PccOpnd> = Vec::with_capacity(args.len());
                for ai in 0usize..args.len() { eargs.push(ssa_val_to_pcc_opnd(args[ai])); }
                PccTerm::Jump(PccEdge { to: *to, args: eargs })
            }
            SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } => {
                let mut ta: Vec<PccOpnd> = Vec::with_capacity(t_args.len());
                for ai in 0usize..t_args.len() { ta.push(ssa_val_to_pcc_opnd(t_args[ai])); }
                let mut fa: Vec<PccOpnd> = Vec::with_capacity(f_args.len());
                for ai in 0usize..f_args.len() { fa.push(ssa_val_to_pcc_opnd(f_args[ai])); }
                match *cond {
                    BrCondKind::Cbz(v) => {
                        let mut arms: Vec<(u64, PccEdge)> = Vec::with_capacity(1usize);
                        arms.push((0u64, PccEdge { to: *t_to, args: ta }));
                        PccTerm::Switch {
                            scrut: ssa_val_to_pcc_opnd(v),
                            arms,
                            default: PccEdge { to: *f_to, args: fa },
                        }
                    }
                    BrCondKind::Cbnz(v) => {
                        let mut arms: Vec<(u64, PccEdge)> = Vec::with_capacity(1usize);
                        arms.push((0u64, PccEdge { to: *f_to, args: fa }));
                        PccTerm::Switch {
                            scrut: ssa_val_to_pcc_opnd(v),
                            arms,
                            default: PccEdge { to: *t_to, args: ta },
                        }
                    }
                    BrCondKind::Flags(_, v) => PccTerm::Branch {
                        cond: ssa_val_to_pcc_opnd(v),
                        t_edge: PccEdge { to: *t_to, args: ta },
                        f_edge: PccEdge { to: *f_to, args: fa },
                    },
                }
            }
            SsaTerm::Unset => return Option::None,
        };

        pcc_blocks.push(PccBlock {
            blk_id: u32::truncate(bi),
            num_params: blk.num_params,
            body: pbody,
            term: pterm,
        });
    }

    let PccContractMeta {
        param_names,
        ret_name,
        all_u64_sig,
        is_slice_u32_sig,
        req_expr_lean,
        ens_expr_lean,
        pre_u64_le_pairs,
        kernel_eq_lean_const,
        kernel_prefix_lean_const,
        tactile_proof_meta,
    } = meta;

    let art = PccFunArtifact {
        fn_name: String::from_str(fn_name),
        fid: fid.0 as u64,
        arity,
        ret_arity,
        head_blks,
        topo_ranks,
        site_masks,
        sites,
        blocks: pcc_blocks,
        walk,
        facts,
        blk_offsets,
        raw_words: words,
        blk_param_regs,
        blk_inst_regs,
        param_names,
        ret_name,
        all_u64_sig,
        req_expr_lean,
        ens_expr_lean,
        pre_u64_le_pairs,
        kernel_eq_lean_const,
        is_slice_u32_sig,
        has_loop,
        kernel_prefix_lean_const,
        tactile_proof_meta,
        callees: Vec::new(),
        externs: Vec::new(),
        frame_bytes: 0u32,
        blk_param_is_slice,
    };

    Option::Some((em, Option::Some(art)))
}

// ---- General SSA <-> `FunArena<MirD<DefaultOracle, EmptyExts>>` Bridge ------------------------------
// ---- Textbook CFG Passes on `SsaBlock` (Empty-Block Folding & Loop Rotation) ------------------------

/// Moves a value of a block being merged into a predecessor: its params become the predecessor's
/// edge arguments and its results are renumbered past the predecessor's instructions.
fn subst_ssa_val(v: SsaVal, args: &[SsaVal], res_base: u32) -> SsaVal {
    match v {
        SsaVal::Param(p) => {
            let idx = p as usize;
            if idx < args.len() { args[idx] } else { v }
        }
        SsaVal::Res(r) => SsaVal::Res(res_base + r),
        SsaVal::Lit(_) => v,
    }
}

fn subst_ssa_vec(vs: &[SsaVal], args: &[SsaVal], res_base: u32) -> Vec<SsaVal> with Alloc {
    let mut out: Vec<SsaVal> = Vec::with_capacity(vs.len());
    for i in 0usize..vs.len() {
        out.push(subst_ssa_val(vs[i], args, res_base));
    }
    out
}

fn subst_br_cond(c: BrCondKind, args: &[SsaVal], res_base: u32) -> BrCondKind {
    match c {
        BrCondKind::Cbz(v) => BrCondKind::Cbz(subst_ssa_val(v, args, res_base)),
        BrCondKind::Cbnz(v) => BrCondKind::Cbnz(subst_ssa_val(v, args, res_base)),
        BrCondKind::Flags(cc, v) => BrCondKind::Flags(cc, subst_ssa_val(v, args, res_base)),
    }
}

fn ssa_vecs_eq(a: &[SsaVal], b: &[SsaVal]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0usize..a.len() {
        if !ssa_val_eq(a[i], b[i]) { return false; }
    }
    true
}

/// Folds empty `Jump`-only and `Return`-only join blocks produced by structured `Core0` `if`/`else`
/// elaboration, letting `reorder_blocks_fallthrough` drop now-unreachable empty join blocks.
/// Never folds a `Branch` arm into a target that would create conflicting `t_to == f_to` arguments,
/// and folds `Jump -> Return` BEFORE `Branch` arm forwarding so `if/else` return arms stay distinct.
fn fold_empty_jump_and_ret_blocks(blocks: &mut Vec<SsaBlock>) with Alloc {
    let n = blocks.len();
    if n <= 1usize { return; }
    for _pass in 0usize..8usize {
        let mut changed = false;
        // Phase A: Fold `Jump -> empty Return` and `Jump -> empty Jump` first!
        for bi in 0usize..n {
            let mut new_term_opt: Option<SsaTerm> = Option::None;
            if let SsaTerm::Jump { to, args } = &blocks[bi].term {
                let ti = *to as usize;
                if ti < n && ti != bi && !blocks[ti].is_loop_head && blocks[ti].insts.is_empty() {
                    match &blocks[ti].term {
                        SsaTerm::Return(rvs) => {
                            new_term_opt = Option::Some(SsaTerm::Return(subst_ssa_vec(rvs.as_slice(), args.as_slice(), 0u32)));
                        }
                        SsaTerm::Jump { to: to2, args: a2 } => {
                            if (*to2 as usize) != ti {
                                new_term_opt = Option::Some(SsaTerm::Jump {
                                    to: *to2,
                                    args: subst_ssa_vec(a2.as_slice(), args.as_slice(), 0u32),
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            if let Option::Some(nt) = new_term_opt {
                blocks.update(bi, |b| { b.term = nt; });
                changed = true;
            }
        }
        if changed { continue; }
        // Phase B: Forward `Branch` arms through empty `Jump`-only trampolines ONLY when safe (no conflicting join).
        for bi in 0usize..n {
            let mut new_term_opt: Option<SsaTerm> = Option::None;
            if let SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } = &blocks[bi].term {
                let mut nt_to = *t_to;
                let mut nt_args = t_args.clone();
                let mut nf_to = *f_to;
                let mut nf_args = f_args.clone();
                let mut bchg = false;
                let ti = nt_to as usize;
                if ti < n && ti != bi && !blocks[ti].is_loop_head && blocks[ti].insts.is_empty() {
                    if let SsaTerm::Jump { to: to2, args: a2 } = &blocks[ti].term {
                        if (*to2 as usize) != ti {
                            let cand_args = subst_ssa_vec(a2.as_slice(), nt_args.as_slice(), 0u32);
                            if *to2 != nf_to || ssa_vecs_eq(cand_args.as_slice(), nf_args.as_slice()) {
                                nt_args = cand_args;
                                nt_to = *to2;
                                bchg = true;
                            }
                        }
                    }
                }
                let fi = nf_to as usize;
                if fi < n && fi != bi && !blocks[fi].is_loop_head && blocks[fi].insts.is_empty() {
                    if let SsaTerm::Jump { to: to2, args: a2 } = &blocks[fi].term {
                        if (*to2 as usize) != fi {
                            let cand_args = subst_ssa_vec(a2.as_slice(), nf_args.as_slice(), 0u32);
                            if *to2 != nt_to || ssa_vecs_eq(cand_args.as_slice(), nt_args.as_slice()) {
                                nf_args = cand_args;
                                nf_to = *to2;
                                bchg = true;
                            }
                        }
                    }
                }
                if bchg {
                    new_term_opt = Option::Some(SsaTerm::Branch {
                        cond: *cond,
                        t_to: nt_to,
                        t_args: nt_args,
                        f_to: nf_to,
                        f_args: nf_args,
                    });
                }
            }
            if let Option::Some(nt) = new_term_opt {
                blocks.update(bi, |b| { b.term = nt; });
                changed = true;
            }
        }
        if !changed { break; }
    }
}

/// Textbook loop rotation on simple `while` headers: duplicates the 0/1-instruction header guard
/// into every `Jump` predecessor (entry preheader and loop latch) so the loop body becomes the cut
/// head with a single bottom-tested conditional back-edge.
fn rotate_simple_while_loops(blocks: &mut Vec<SsaBlock>) with Alloc {
    let n = blocks.len();
    for hi in 1usize..n {
        if !blocks[hi].is_loop_head { continue; }
        if blocks[hi].insts.len() > 1usize { continue; }
        let mut can_rotate = false;
        let mut h_cond = BrCondKind::Cbz(SsaVal::Lit(0u64));
        let mut h_t_to: u32 = 0u32;
        let mut h_t_args: Vec<SsaVal> = Vec::new();
        let mut h_f_to: u32 = 0u32;
        let mut h_f_args: Vec<SsaVal> = Vec::new();
        if let SsaTerm::Branch { cond, t_to, t_args, f_to, f_args } = &blocks[hi].term {
            if (*t_to as usize) != hi && (*f_to as usize) != hi {
                can_rotate = true;
                h_cond = *cond;
                h_t_to = *t_to;
                h_t_args = t_args.clone();
                h_f_to = *f_to;
                h_f_args = f_args.clone();
            }
        }
        if !can_rotate { continue; }
        let hu = u32::truncate(hi);
        let mut all_preds_are_jumps = true;
        let mut pred_cnt: usize = 0usize;
        for bi in 0usize..n {
            if bi == hi { continue; }
            match &blocks[bi].term {
                SsaTerm::Jump { to, .. } => {
                    if *to == hu { pred_cnt += 1usize; }
                }
                SsaTerm::Branch { t_to, f_to, .. } => {
                    if *t_to == hu || *f_to == hu {
                        all_preds_are_jumps = false;
                    }
                }
                _ => {}
            }
        }
        if !all_preds_are_jumps || pred_cnt < 2usize { continue; }
        let mut h_insts_copy: Vec<SsaInst> = Vec::with_capacity(blocks[hi].insts.len());
        for ii in 0usize..blocks[hi].insts.len() {
            h_insts_copy.push(SsaInst {
                op: blocks[hi].insts[ii].op,
                src_op: blocks[hi].insts[ii].src_op,
                args: blocks[hi].insts[ii].args.clone(),
                src_args: blocks[hi].insts[ii].src_args.clone(),
                trap_site: blocks[hi].insts[ii].trap_site,
                dead: false,
                dst_reg: 255u32,
            });
        }
        for bi in 0usize..n {
            if bi == hi { continue; }
            let mut jump_args_opt: Option<Vec<SsaVal>> = Option::None;
            if let SsaTerm::Jump { to, args } = &blocks[bi].term {
                if *to == hu {
                    jump_args_opt = Option::Some(args.clone());
                }
            }
            if let Option::Some(jargs) = jump_args_opt {
                let res_base = u32::truncate(blocks[bi].insts.len());
                let mut extra_insts: Vec<SsaInst> = Vec::with_capacity(h_insts_copy.len());
                for ii in 0usize..h_insts_copy.len() {
                    extra_insts.push(SsaInst {
                        op: h_insts_copy[ii].op,
                        src_op: h_insts_copy[ii].src_op,
                        args: subst_ssa_vec(h_insts_copy[ii].args.as_slice(), jargs.as_slice(), res_base),
                        src_args: subst_ssa_vec(h_insts_copy[ii].src_args.as_slice(), jargs.as_slice(), res_base),
                        trap_site: h_insts_copy[ii].trap_site,
                        dead: false,
                        dst_reg: 255u32,
                    });
                }
                let new_cond = subst_br_cond(h_cond, jargs.as_slice(), res_base);
                let nt_args = subst_ssa_vec(h_t_args.as_slice(), jargs.as_slice(), res_base);
                let nf_args = subst_ssa_vec(h_f_args.as_slice(), jargs.as_slice(), res_base);
                blocks.update(bi, |b| {
                    for ei in 0usize..extra_insts.len() {
                        b.insts.push(SsaInst {
                            op: extra_insts[ei].op,
                            src_op: extra_insts[ei].src_op,
                            args: extra_insts[ei].args.clone(),
                            src_args: extra_insts[ei].src_args.clone(),
                            trap_site: extra_insts[ei].trap_site,
                            dead: false,
                            dst_reg: 255u32,
                        });
                    }
                    b.term = SsaTerm::Branch {
                        cond: new_cond,
                        t_to: h_t_to,
                        t_args: nt_args,
                        f_to: h_f_to,
                        f_args: nf_args,
                    };
                });
            }
        }
        blocks.update(hi, |b| { b.is_loop_head = false; });
        let body_idx = h_t_to as usize;
        if body_idx < n {
            blocks.update(body_idx, |b| { b.is_loop_head = true; });
        }
    }
}

// ---- Stage 1 (Core0 + MirDX -> Block-Argument SSA Leaf Lowering, ZERO AST!) -------------------------

/// Classifies a `Core0` `TyIx` for frameless leaf lowering:
/// `0` = scalar (`Word`/`Bool`/`Unit`), `1` = `Slice(Word(W32))`, `2` = `Slice(Word(W64))`,
/// `3` = transparent 1-scalar-field `Agg([Word(_)])`, `9` = non-leaf.
fn core_ty_leaf_class(core_fun: &FunArena<CoreDX>, ty: TyIx) -> u8 {
    match core_fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Word(_)) | Option::Some(TyShape::Bool) | Option::Some(TyShape::Unit) => 0u8,
        Option::Some(TyShape::Slice(el)) => match core_fun.spec.types.get(el.index() as usize) {
            Option::Some(TyShape::Word(W::W32)) => 1u8,
            Option::Some(TyShape::Word(W::W64)) => 2u8,
            _ => 9u8,
        },
        Option::Some(TyShape::Agg(r)) => {
            if r.len() == 1usize {
                match r.get(0usize) {
                    Option::Some(ft) => match core_fun.spec.types.get(ft.index() as usize) {
                        Option::Some(TyShape::Word(_)) | Option::Some(TyShape::Bool) => 3u8,
                        _ => 9u8,
                    },
                    Option::None => 9u8,
                }
            } else {
                9u8
            }
        }
        _ => 9u8,
    }
}

#[derive(Copy, Clone)]
struct CoreSlotMap {
    is_slice: bool,
    elem_w: u8,
    val: SsaVal,
    len_val: SsaVal,
}

fn core_lit_to_u64(v: &Val) -> Option<u64> {
    match v {
        Val::Word(_, n) => Option::Some(*n),
        Val::Bool(b) => Option::Some(if *b { 1u64 } else { 0u64 }),
        Val::Unit => Option::Some(0u64),
        _ => Option::None,
    }
}

fn map_core_opnd(
    opnd: &Opnd<CoreDX>,
    pmap: &[CoreSlotMap],
    rmap: &[CoreSlotMap],
) -> Option<CoreSlotMap> {
    match opnd {
        Opnd::Param(p) => {
            let idx = *p as usize;
            if idx < pmap.len() { Option::Some(pmap[idx]) } else { Option::None }
        }
        Opnd::Res(r) => {
            let idx = *r as usize;
            if idx < rmap.len() { Option::Some(rmap[idx]) } else { Option::None }
        }
        Opnd::Lit(v) => match core_lit_to_u64(v) {
            Option::Some(n) => Option::Some(CoreSlotMap {
                is_slice: false,
                elem_w: 64u8,
                val: SsaVal::Lit(n),
                len_val: SsaVal::Lit(0u64),
            }),
            Option::None => Option::None,
        },
    }
}

fn map_mir_opnd_scalar(
    opnd: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    pmap: &[CoreSlotMap],
    rmap: &[CoreSlotMap],
) -> Option<SsaVal> {
    match opnd {
        Opnd::Param(p) => {
            let idx = *p as usize;
            if idx < pmap.len() && !pmap[idx].is_slice { Option::Some(pmap[idx].val) } else { Option::None }
        }
        Opnd::Res(r) => {
            let idx = *r as usize;
            if idx < rmap.len() && !rmap[idx].is_slice { Option::Some(rmap[idx].val) } else { Option::None }
        }
        Opnd::Lit(MirValX::Word64(_, n)) => Option::Some(SsaVal::Lit(*n)),
        Opnd::Lit(MirValX::Bool(b)) => Option::Some(SsaVal::Lit(if *b { 1u64 } else { 0u64 })),
        Opnd::Lit(MirValX::Unit) => Option::Some(SsaVal::Lit(0u64)),
        _ => Option::None,
    }
}

fn expand_edge_args(
    args: &[Opnd<CoreDX>],
    pmap: &[CoreSlotMap],
    rmap: &[CoreSlotMap],
) -> Option<Vec<SsaVal>> with Alloc {
    let mut out: Vec<SsaVal> = Vec::with_capacity(args.len() + 2usize);
    for i in 0usize..args.len() {
        let Option::Some(sm) = map_core_opnd(&args[i], pmap, rmap) else { return Option::None; };
        out.push(sm.val);
        if sm.is_slice {
            out.push(sm.len_val);
        }
    }
    Option::Some(out)
}

fn find_dense_blk_id(id_map: &[(u32, u32)], orig: u32) -> Option<u32> {
    for i in 0usize..id_map.len() {
        if id_map[i].0 == orig {
            return Option::Some(id_map[i].1);
        }
    }
    Option::None
}

fn try_match_mir_shl_rewrite(
    rw_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    blk_id: u32,
    at: usize,
) -> Option<(Opnd<MirD<DefaultOracle, EmptyExts>>, Opnd<MirD<DefaultOracle, EmptyExts>>)> with Alloc {
    for bi in 0usize..rw_fun.blocks.entries.len() {
        if rw_fun.blocks.entries[bi].0 == blk_id {
            let b = &rw_fun.blocks.entries[bi].1;
            if at < b.body.len() {
                if let Inst::Op(MirOpX::Wrap(Bin::Shl, W::W64, _), rw_args) = &b.body[at].0 {
                    if rw_args.len() == 2usize {
                        return Option::Some((rw_args[0usize].clone(), rw_args[1usize].clone()));
                    }
                }
            }
            break;
        }
    }
    Option::None
}

/// Lowers a pure leaf `FunArena<CoreDX>` + `FunArena<MirDX>` directly into optimized block-argument
/// `Vec<SsaBlock>` (ZERO surface-AST reading!). Returns `Option::None` for non-leaf functions
/// (calls, general aggregates, `Switch`, `Trap`, sub-64-bit checked arithmetic), which proceed to
/// the general framed MIR compiler.
fn lookup_core_site_opt(core_fun: &FunArena<CoreDX>, orig_blk_id: u32, ii: usize) -> Option<u32> {
    let my_pt = Pt::new(orig_blk_id, u32::truncate(ii));
    for si in 0usize..core_fun.sites.entries.len() {
        if core_fun.sites.entries[si].1 == my_pt {
            return Option::Some(core_fun.sites.entries[si].0);
        }
    }
    Option::None
}

fn push_core_ssa_inst(
    ssa_insts: &mut Vec<SsaInst>,
    rmap: &mut Vec<CoreSlotMap>,
    sop: SsaOp,
    args: Vec<SsaVal>,
    trap_site: Option<u32>,
    elem_w: u8,
) with Alloc {
    let r_idx = u32::truncate(ssa_insts.len());
    let src_args = args.clone();
    ssa_insts.push(SsaInst {
        op: sop,
        src_op: sop,
        args,
        src_args,
        trap_site,
        dead: false,
        dst_reg: 255u32,
    });
    rmap.push(CoreSlotMap { is_slice: false, elem_w, val: SsaVal::Res(r_idx), len_val: SsaVal::Lit(0u64) });
}

fn build_leaf_ssa_blocks_from_core_mir(
    core_out: &CoreElabOutput,
    core_fun_idx: usize,
    fid: FunId,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
    allow_elide: bool,
    rewritten_mir: Option<&FunArena<MirD<DefaultOracle, EmptyExts>>>,
) -> Option<(u32, u32, Vec<SsaBlock>)> with Alloc {
    let core_fun = &core_out.prog.funs.entries[core_fun_idx].1;
    let nblks = core_fun.blocks.entries.len();
    if nblks == 0usize { return Option::None; }

    // Order blocks densely `0..nblks-1` with `core_fun.entry` at index `0`.
    let mut orig_order: Vec<usize> = Vec::with_capacity(nblks);
    let mut entry_pos: Option<usize> = Option::None;
    for bi in 0usize..nblks {
        if core_fun.blocks.entries[bi].0 == core_fun.entry {
            entry_pos = Option::Some(bi);
            break;
        }
    }
    let Option::Some(ep) = entry_pos else { return Option::None; };
    orig_order.push(ep);
    for bi in 0usize..nblks {
        if bi != ep { orig_order.push(bi); }
    }
    let mut id_map: Vec<(u32, u32)> = Vec::with_capacity(nblks);
    for di in 0usize..nblks {
        id_map.push((core_fun.blocks.entries[orig_order[di]].0, u32::truncate(di)));
    }

    // Build each `SsaBlock` directly from `core_fun.blocks`.
    let mut blocks: Vec<SsaBlock> = Vec::with_capacity(nblks);
    let mut entry_arity: u32 = 0u32;
    let mut fn_ret_arity: u32 = 1u32;

    for di in 0usize..nblks {
        let orig_idx = orig_order[di];
        let orig_blk_id = core_fun.blocks.entries[orig_idx].0;
        let cblk = &core_fun.blocks.entries[orig_idx].1;
        let is_head = core_fun.spec.heads.get(&orig_blk_id).is_some();

        let mut pmap: Vec<CoreSlotMap> = Vec::with_capacity(cblk.params.len());
        let mut p_is_sl32: Vec<bool> = Vec::new();
        let mut p_cursor: u32 = 0u32;
        for pi in 0usize..cblk.params.len() {
            let cls = core_ty_leaf_class(core_fun, cblk.params[pi]);
            if cls == 9u8 { return Option::None; }
            if cls == 1u8 || cls == 2u8 {
                pmap.push(CoreSlotMap {
                    is_slice: true,
                    elem_w: if cls == 1u8 { 32u8 } else { 64u8 },
                    val: SsaVal::Param(p_cursor),
                    len_val: SsaVal::Param(p_cursor + 1u32),
                });
                p_is_sl32.push(cls == 1u8);
                p_is_sl32.push(false);
                p_cursor += 2u32;
            } else {
                pmap.push(CoreSlotMap {
                    is_slice: false,
                    elem_w: 64u8,
                    val: SsaVal::Param(p_cursor),
                    len_val: SsaVal::Lit(0u64),
                });
                p_is_sl32.push(false);
                p_cursor += 1u32;
            }
        }
        if di == 0usize {
            entry_arity = p_cursor;
            if entry_arity == 0u32 || entry_arity > 8u32 { return Option::None; }
        }
        let mut pregs: Vec<u32> = Vec::with_capacity(p_cursor as usize);
        for pi in 0u32..p_cursor { pregs.push(if di == 0usize { pi } else { 255u32 }); }

        let mut ssa_insts: Vec<SsaInst> = Vec::with_capacity(cblk.body.len());
        let mut rmap: Vec<CoreSlotMap> = Vec::with_capacity(cblk.body.len());

        for ii in 0usize..cblk.body.len() {
            if cblk.body[ii].1.len() != 1usize { return Option::None; }
            let rcls = core_ty_leaf_class(core_fun, cblk.body[ii].1[0usize]);
            if rcls == 9u8 { return Option::None; }

            match &cblk.body[ii].0 {
                Inst::Call(_, _) | Inst::CallInd(_, _) => return Option::None,
                Inst::Op(cop, cargs) => {
                    // Check for external `[pipeline] mir` rewrite (e.g. `MulPow2`: `Wrap(Mul) -> Wrap(Shl)`).
                    let mut handled_rw = false;
                    if let Option::Some(rw_fun) = rewritten_mir {
                        if let CoreOp::Wrap(Bin::Mul, W::W64, _) = cop.op {
                            if let Option::Some((rwo0, rwo1)) = try_match_mir_shl_rewrite(rw_fun, orig_blk_id, ii) {
                                let Option::Some(ra0) = map_mir_opnd_scalar(&rwo0, pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                                let Option::Some(ra1) = map_mir_opnd_scalar(&rwo1, pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                                let r_idx = u32::truncate(ssa_insts.len());
                                let mut a1: Vec<SsaVal> = Vec::with_capacity(2usize);
                                a1.push(ra0);
                                a1.push(ra1);
                                let a2 = a1.clone();
                                ssa_insts.push(SsaInst {
                                    op: SsaOp::WrapShl,
                                    src_op: SsaOp::WrapShl,
                                    args: a1,
                                    src_args: a2,
                                    trap_site: Option::None,
                                    dead: false,
                                    dst_reg: 255u32,
                                });
                                rmap.push(CoreSlotMap { is_slice: false, elem_w: 64u8, val: SsaVal::Res(r_idx), len_val: SsaVal::Lit(0u64) });
                                handled_rw = true;
                            }
                        }
                    }
                    if handled_rw { continue; }

                    match cop.op {
                        CoreOp::Len => {
                            if cargs.len() != 1usize { return Option::None; }
                            let Option::Some(sm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if !sm.is_slice { return Option::None; }
                            rmap.push(CoreSlotMap { is_slice: false, elem_w: 64u8, val: sm.len_val, len_val: SsaVal::Lit(0u64) });
                        }
                        CoreOp::Make(_, _) => {
                            if rcls == 3u8 && cargs.len() == 1usize {
                                let Option::Some(sm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                                rmap.push(sm);
                            } else {
                                return Option::None;
                            }
                        }
                        CoreOp::Get(0u32) => {
                            if cargs.len() != 1usize { return Option::None; }
                            let Option::Some(sm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if sm.is_slice { return Option::None; }
                            rmap.push(sm);
                        }
                        CoreOp::Index => {
                            if cargs.len() != 2usize { return Option::None; }
                            let Option::Some(bsm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            let Option::Some(ism) = map_core_opnd(&cargs[1usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if !bsm.is_slice || ism.is_slice { return Option::None; }
                            let sop = if bsm.elem_w == 32u8 { SsaOp::Index32 } else { SsaOp::Index };
                            let mut a1: Vec<SsaVal> = Vec::with_capacity(3usize);
                            a1.push(bsm.val);
                            a1.push(bsm.len_val);
                            a1.push(ism.val);
                            let sid = lookup_core_site_opt(core_fun, orig_blk_id, ii);
                            push_core_ssa_inst(&mut ssa_insts, &mut rmap, sop, a1, sid, bsm.elem_w);
                        }
                        CoreOp::Widen(Sg::U, W::W32, W::W64) => {
                            if cargs.len() != 1usize { return Option::None; }
                            let Option::Some(sm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if sm.is_slice { return Option::None; }
                            let mut a1: Vec<SsaVal> = Vec::with_capacity(1usize);
                            a1.push(sm.val);
                            push_core_ssa_inst(&mut ssa_insts, &mut rmap, SsaOp::Widen, a1, Option::None, 64u8);
                        }
                        CoreOp::Chk(bin, Sg::U, W::W64) => {
                            if cargs.len() != 2usize { return Option::None; }
                            let Option::Some(lsm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            let Option::Some(rsm) = map_core_opnd(&cargs[1usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if lsm.is_slice || rsm.is_slice { return Option::None; }
                            let mut sop_opt: Option<SsaOp> = Option::None;
                            let mut rv = rsm.val;
                            if bin == Bin::Add { sop_opt = Option::Some(SsaOp::ChkAdd); }
                            else if bin == Bin::Sub { sop_opt = Option::Some(SsaOp::ChkSub); }
                            else if bin == Bin::Shl { sop_opt = Option::Some(SsaOp::ChkShl); }
                            else if bin == Bin::Shr { sop_opt = Option::Some(SsaOp::ChkShr); }
                            else if bin == Bin::Div {
                                if let SsaVal::Lit(dv) = rsm.val {
                                    if let Option::Some(sh) = pow2_shift(dv) {
                                        if sh > 0u64 {
                                            sop_opt = Option::Some(SsaOp::WrapShr);
                                            rv = SsaVal::Lit(sh);
                                        }
                                    }
                                }
                            }
                            let Option::Some(sop) = sop_opt else { return Option::None; };
                            let mut a1: Vec<SsaVal> = Vec::with_capacity(2usize);
                            a1.push(lsm.val);
                            a1.push(rv);
                            let sid = lookup_core_site_opt(core_fun, orig_blk_id, ii);
                            push_core_ssa_inst(&mut ssa_insts, &mut rmap, sop, a1, sid, 64u8);
                        }
                        CoreOp::Wrap(bin, W::W64, pk) => {
                            let is_signed_wrap = match pk {
                                PrimKey::ArithWrap(_, Sg::S, _) | PrimKey::ArithFolded(_, Sg::S, _) => true,
                                _ => false,
                            };
                            if is_signed_wrap && (bin == Bin::Shr || bin == Bin::Div || bin == Bin::Rem) {
                                return Option::None;
                            }
                            if cargs.len() != 2usize { return Option::None; }
                            let Option::Some(lsm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            let Option::Some(rsm) = map_core_opnd(&cargs[1usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if lsm.is_slice || rsm.is_slice { return Option::None; }
                            let mut sop_opt: Option<SsaOp> = Option::None;
                            if bin == Bin::Add { sop_opt = Option::Some(SsaOp::WrapAdd); }
                            else if bin == Bin::Sub { sop_opt = Option::Some(SsaOp::WrapSub); }
                            else if bin == Bin::Mul { sop_opt = Option::Some(SsaOp::WrapMul); }
                            else if bin == Bin::And { sop_opt = Option::Some(SsaOp::WrapAnd); }
                            else if bin == Bin::Or { sop_opt = Option::Some(SsaOp::WrapOr); }
                            else if bin == Bin::Xor { sop_opt = Option::Some(SsaOp::WrapXor); }
                            else if bin == Bin::Shl { sop_opt = Option::Some(SsaOp::WrapShl); }
                            else if bin == Bin::Shr { sop_opt = Option::Some(SsaOp::WrapShr); }
                            let Option::Some(sop) = sop_opt else { return Option::None; };
                            let mut a1: Vec<SsaVal> = Vec::with_capacity(2usize);
                            a1.push(lsm.val);
                            a1.push(rsm.val);
                            let sid = lookup_core_site_opt(core_fun, orig_blk_id, ii);
                            push_core_ssa_inst(&mut ssa_insts, &mut rmap, sop, a1, sid, 64u8);
                        }
                        CoreOp::Cmp(rel, Sg::U, w) => {
                            if w != W::W64 && w != W::W32 { return Option::None; }
                            if cargs.len() != 2usize { return Option::None; }
                            let Option::Some(lsm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            let Option::Some(rsm) = map_core_opnd(&cargs[1usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if lsm.is_slice || rsm.is_slice { return Option::None; }
                            let sop = if rel == CmpRel::Eq { SsaOp::CmpEq }
                                else if rel == CmpRel::Ne { SsaOp::CmpNe }
                                else if rel == CmpRel::Lt { SsaOp::CmpLt }
                                else { SsaOp::CmpLe };
                            let mut a1: Vec<SsaVal> = Vec::with_capacity(2usize);
                            a1.push(lsm.val);
                            a1.push(rsm.val);
                            let sid = lookup_core_site_opt(core_fun, orig_blk_id, ii);
                            push_core_ssa_inst(&mut ssa_insts, &mut rmap, sop, a1, sid, 64u8);
                        }
                        CoreOp::Select => {
                            if cargs.len() != 3usize { return Option::None; }
                            let Option::Some(csm) = map_core_opnd(&cargs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            let Option::Some(tsm) = map_core_opnd(&cargs[1usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            let Option::Some(fsm) = map_core_opnd(&cargs[2usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                            if csm.is_slice || tsm.is_slice || fsm.is_slice { return Option::None; }
                            let mut a1: Vec<SsaVal> = Vec::with_capacity(3usize);
                            a1.push(csm.val);
                            a1.push(tsm.val);
                            a1.push(fsm.val);
                            push_core_ssa_inst(&mut ssa_insts, &mut rmap, SsaOp::Select, a1, Option::None, 64u8);
                        }
                        _ => return Option::None,
                    }
                }
            }
        }

        let ssa_term: SsaTerm = match &cblk.term {
            Term::Jump(edge) => {
                let Option::Some(dst) = find_dense_blk_id(id_map.as_slice(), edge.to) else { return Option::None; };
                let Option::Some(eargs) = expand_edge_args(edge.args.as_slice(), pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                SsaTerm::Jump { to: dst, args: eargs }
            }
            Term::Branch(cond_opnd, te, fe) => {
                let Option::Some(csm) = map_core_opnd(cond_opnd, pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                let Option::Some(tdst) = find_dense_blk_id(id_map.as_slice(), te.to) else { return Option::None; };
                let Option::Some(fdst) = find_dense_blk_id(id_map.as_slice(), fe.to) else { return Option::None; };
                let Option::Some(targs) = expand_edge_args(te.args.as_slice(), pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                let Option::Some(fargs) = expand_edge_args(fe.args.as_slice(), pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                let mut br_cond = BrCondKind::Cbnz(csm.val);
                if let SsaVal::Res(cr) = csm.val {
                    let ci = cr as usize;
                    if ci < ssa_insts.len() {
                        let cop2 = ssa_insts[ci].op;
                        let ca0 = if ssa_insts[ci].args.len() >= 1usize { ssa_insts[ci].args[0usize] } else { SsaVal::Lit(0u64) };
                        let ca1 = if ssa_insts[ci].args.len() >= 2usize { ssa_insts[ci].args[1usize] } else { SsaVal::Lit(0u64) };
                        if cop2 == SsaOp::CmpNe && ca1 == SsaVal::Lit(0u64) {
                            br_cond = BrCondKind::Cbnz(ca0);
                        } else if cop2 == SsaOp::CmpNe && ca0 == SsaVal::Lit(0u64) {
                            br_cond = BrCondKind::Cbnz(ca1);
                        } else if cop2 == SsaOp::CmpLt && ca0 == SsaVal::Lit(0u64) {
                            br_cond = BrCondKind::Cbnz(ca1);
                        } else if cop2 == SsaOp::CmpEq && ca1 == SsaVal::Lit(0u64) {
                            br_cond = BrCondKind::Cbz(ca0);
                        } else if cop2 == SsaOp::CmpEq && ca0 == SsaVal::Lit(0u64) {
                            br_cond = BrCondKind::Cbz(ca1);
                        } else if cop2 == SsaOp::CmpEq {
                            br_cond = BrCondKind::Flags(A64CondX::Eq, csm.val);
                        } else if cop2 == SsaOp::CmpNe {
                            br_cond = BrCondKind::Flags(A64CondX::Ne, csm.val);
                        } else if cop2 == SsaOp::CmpLt {
                            br_cond = BrCondKind::Flags(A64CondX::Cc, csm.val);
                        } else if cop2 == SsaOp::CmpLe {
                            br_cond = BrCondKind::Flags(A64CondX::Ls, csm.val);
                        }
                    }
                }
                SsaTerm::Branch { cond: br_cond, t_to: tdst, t_args: targs, f_to: fdst, f_args: fargs }
            }
            Term::Return(rvs) => {
                if rvs.len() != 1usize { return Option::None; }
                let Option::Some(rsm) = map_core_opnd(&rvs[0usize], pmap.as_slice(), rmap.as_slice()) else { return Option::None; };
                if rsm.is_slice { return Option::None; }
                fn_ret_arity = 1u32;
                let mut rv_vec: Vec<SsaVal> = Vec::with_capacity(1usize);
                rv_vec.push(rsm.val);
                SsaTerm::Return(rv_vec)
            }
            Term::Switch(_, _, _) | Term::TailCall(_, _) | Term::Trap(_) => return Option::None,
        };

        blocks.push(SsaBlock {
            id: u32::truncate(di),
            num_params: p_cursor,
            param_regs: pregs,
            param_is_slice_u32: p_is_sl32,
            is_loop_head: is_head,
            insts: ssa_insts,
            term: ssa_term,
        });
    }

    // Stage 2: General textbook CFG + SSA optimizations
    fold_empty_jump_and_ret_blocks(&mut blocks);
    rotate_simple_while_loops(&mut blocks);
    // Simplify `0 < v` (`CmpLt(Lit(0), v)`) into `Cbnz(v)` on entry so `inv_entry` + `optimize_ssa_blocks`
    // can drop the dead `CmpLt` and rotate the loop cleanly (e.g. `while i < n` starting at `i = 0`).
    if blocks.len() > 0usize {
        let mut simp_entry: Option<SsaTerm> = Option::None;
        if let SsaTerm::Branch { cond: BrCondKind::Flags(A64CondX::Cc, SsaVal::Res(ck)), t_to, t_args, f_to, f_args } = &blocks[0usize].term {
            let ci = *ck as usize;
            if ci < blocks[0usize].insts.len() && blocks[0usize].insts[ci].op == SsaOp::CmpLt && blocks[0usize].insts[ci].args.len() == 2usize {
                if blocks[0usize].insts[ci].args[0usize] == SsaVal::Lit(0u64) {
                    let rhs_v = blocks[0usize].insts[ci].args[1usize];
                    simp_entry = Option::Some(SsaTerm::Branch {
                        cond: BrCondKind::Cbnz(rhs_v),
                        t_to: *t_to,
                        t_args: t_args.clone(),
                        f_to: *f_to,
                        f_args: f_args.clone(),
                    });
                }
            }
        }
        if let Option::Some(nt) = simp_entry {
            blocks.update(0usize, |b| { b.term = nt; });
        }
    }
    // Invert entry `Cbnz(v) -> loop_head / exit_ret` into `Cbz(v) -> exit_ret / loop_head`
    // so `reorder_blocks_fallthrough` places the loop body immediately after entry (eliminating
    // the latch's unconditional jump to exit and letting exit coalesce with the loop body!).
    if blocks.len() > 2usize {
        let mut inv_entry: Option<SsaTerm> = Option::None;
        if let SsaTerm::Branch { cond: BrCondKind::Cbnz(v), t_to, t_args, f_to, f_args } = &blocks[0usize].term {
            let ti = *t_to as usize;
            let fi = *f_to as usize;
            if ti < blocks.len() && fi < blocks.len() && blocks[ti].is_loop_head {
                if let SsaTerm::Return(_) = &blocks[fi].term {
                    inv_entry = Option::Some(SsaTerm::Branch {
                        cond: BrCondKind::Cbz(*v),
                        t_to: *f_to,
                        t_args: f_args.clone(),
                        f_to: *t_to,
                        f_args: t_args.clone(),
                    });
                }
            }
        }
        if let Option::Some(nt) = inv_entry {
            blocks.update(0usize, |b| { b.term = nt; });
        }
    }
    // Stage 3: Real `compiler/lower/notrap.tl::lower_trapping_core_op` BEFORE `optimize_ssa_blocks`
    // so `AddLsr1` fusion NEVER elides an unproved `ChkAdd` trap (Rule 1)!
    let _ = lower_ssa_notrap(fid, &mut blocks, site_notrap_hashes, allow_elide);
    optimize_ssa_blocks(&mut blocks);
    reorder_blocks_fallthrough(&mut blocks);
    prune_dead_block_params(&mut blocks);

    // Soundness check: in the frameless leaf SSA emitter, `SsaOp::Cmp*` sets NZCV flags only (`rd = xzr`).
    // Reject any block where a `Cmp*` result is consumed as a value (Return, edge args, non-Select inst,
    // or Cbz/Cbnz) so such functions go through the general MIR backend (which materializes 0/1 via `csel`).
    for bi in 0usize..blocks.len() {
        let blk = &blocks[bi];
        for ii in 0usize..blk.insts.len() {
            let op = blk.insts[ii].op;
            if op != SsaOp::CmpEq && op != SsaOp::CmpNe && op != SsaOp::CmpLt && op != SsaOp::CmpLe {
                continue;
            }
            let rval = SsaVal::Res(u32::truncate(ii));
            let mut bad_use = false;
            for jj in (ii + 1usize)..blk.insts.len() {
                let jins = &blk.insts[jj];
                for ai in 0usize..jins.args.len() {
                    if ssa_val_eq(jins.args[ai], rval) {
                        if !(jins.op == SsaOp::Select && ai == 0usize) {
                            bad_use = true;
                        }
                    }
                }
            }
            match &blk.term {
                SsaTerm::Return(vs) => {
                    for ai in 0usize..vs.len() {
                        if ssa_val_eq(vs[ai], rval) { bad_use = true; }
                    }
                }
                SsaTerm::Jump { args, .. } => {
                    for ai in 0usize..args.len() {
                        if ssa_val_eq(args[ai], rval) { bad_use = true; }
                    }
                }
                SsaTerm::Branch { cond, t_args, f_args, .. } => {
                    match *cond {
                        BrCondKind::Cbz(cv) | BrCondKind::Cbnz(cv) => {
                            if ssa_val_eq(cv, rval) { bad_use = true; }
                        }
                        BrCondKind::Flags(_, _) => {}
                    }
                    for ai in 0usize..t_args.len() {
                        if ssa_val_eq(t_args[ai], rval) { bad_use = true; }
                    }
                    for ai in 0usize..f_args.len() {
                        if ssa_val_eq(f_args[ai], rval) { bad_use = true; }
                    }
                }
                SsaTerm::Unset => {}
            }
            if bad_use {
                return Option::None;
            }
        }
    }

    Option::Some((entry_arity, fn_ret_arity, blocks))
}

// ---- Core0 Contract & Loop/Branch Metadata Extraction (ZERO AST!) -----------------------------------

/// The Lean constant bound to the spec extern `raw`, matched by identity, never by name.
fn find_kbind_lean_name_core(kbinds: &[KernelFnBinding], raw: u64) -> Option<String> with Alloc {
    for i in 0usize..kbinds.len() {
        if kbinds[i].ext_raw == raw {
            return Option::Some(kbinds[i].lean_name.clone());
        }
    }
    Option::None
}

fn core_expr_to_lean_prop(
    core_out: &CoreElabOutput,
    expr: &CoreExpr,
    param_names: &[String],
    ret_name: &str,
    kbinds: &[KernelFnBinding],
    top_level: bool,
    fuel: u32,
) -> Option<String> with Alloc
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    match expr {
        CoreExpr::Result(_) => Option::Some(String::from_str(ret_name)),
        CoreExpr::Val(CoreOpnd::Param(p)) => {
            let idx = *p as usize;
            if idx < param_names.len() { Option::Some(param_names[idx].clone()) }
            else { Option::None }
        }
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, n))) => {
            let mut s = String::new();
            push_u64_dec(&mut s, *n);
            Option::Some(s)
        }
        CoreExpr::Val(CoreOpnd::Lit(Val::Bool(b))) => {
            Option::Some(String::from_str(if *b { "True" } else { "False" }))
        }
        CoreExpr::Call(eref, args) => {
            let Option::Some(lean_c) = find_kbind_lean_name_core(kbinds, eref.raw()) else { return Option::None; };
            let mut out = String::new();
            if !top_level && args.len() > 0usize { out.push('('); }
            out.push_str(lean_c.as_str());
            for i in 0usize..args.len() {
                let Option::Some(as_str) = core_expr_to_lean_prop(core_out, &args[i], param_names, ret_name, kbinds, false, next) else { return Option::None; };
                out.push(' ');
                out.push_str(as_str.as_str());
            }
            if !top_level && args.len() > 0usize { out.push(')'); }
            Option::Some(out)
        }
        CoreExpr::Op(op, args) => {
            // The checked-range wrapper keeps the value; the kernel obligations carry its bound.
            if let SpecOp::WordOp(CoreOp::Narrow(Sg::U, _, Sg::U, _)) = *op {
                if args.len() != 1usize { return Option::None; }
                return core_expr_to_lean_prop(core_out, &args[0usize], param_names, ret_name, kbinds, top_level, next);
            }
            if *op == SpecOp::Not && args.len() == 1usize {
                let Option::Some(inner) = core_expr_to_lean_prop(core_out, &args[0usize], param_names, ret_name, kbinds, false, next) else { return Option::None; };
                let mut out = String::from_str("¬");
                out.push_str(inner.as_str());
                return Option::Some(out);
            }
            if args.len() != 2usize { return Option::None; }
            let Option::Some(ls) = core_expr_to_lean_prop(core_out, &args[0usize], param_names, ret_name, kbinds, false, next) else { return Option::None; };
            let Option::Some(rs) = core_expr_to_lean_prop(core_out, &args[1usize], param_names, ret_name, kbinds, false, next) else { return Option::None; };
            let sep = match *op {
                SpecOp::And => " ∧ ",
                SpecOp::Or => " ∨ ",
                SpecOp::Eq => " = ",
                SpecOp::Ne => " ≠ ",
                SpecOp::Lt => " < ",
                SpecOp::Le => " ≤ ",
                SpecOp::IntAdd => " + ",
                SpecOp::IntSub => " - ",
                SpecOp::IntMul => " * ",
                _ => return Option::None,
            };
            let mut out = String::new();
            if !top_level { out.push('('); }
            out.push_str(ls.as_str());
            out.push_str(sep);
            out.push_str(rs.as_str());
            if !top_level { out.push(')'); }
            Option::Some(out)
        }
        _ => Option::None,
    }
}

fn collect_core_conjuncts(expr: &CoreExpr, out: &mut Vec<CoreExpr>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    if let CoreExpr::Op(SpecOp::And, args) = expr {
        if args.len() == 2usize {
            collect_core_conjuncts(&args[0usize], out, fuel - 1u32);
            collect_core_conjuncts(&args[1usize], out, fuel - 1u32);
            return;
        }
    }
    out.push(expr.clone());
}

fn collect_kbind_calls_in_core_expr(
    core_out: &CoreElabOutput,
    expr: &CoreExpr,
    kbinds: &[KernelFnBinding],
    out: &mut Vec<String>,
    fuel: u32,
) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    let next = fuel - 1u32;
    match expr {
        CoreExpr::Call(eref, args) => {
            if let Option::Some(lc) = find_kbind_lean_name_core(kbinds, eref.raw()) {
                out.push(lc);
            }
            for i in 0usize..args.len() {
                collect_kbind_calls_in_core_expr(core_out, &args[i], kbinds, out, next);
            }
        }
        CoreExpr::Op(_, args) => {
            for i in 0usize..args.len() {
                collect_kbind_calls_in_core_expr(core_out, &args[i], kbinds, out, next);
            }
        }
        _ => {}
    }
}

fn find_core_blk_idx(core_fun: &FunArena<CoreDX>, blk_id: u32) -> Option<usize> {
    for i in 0usize..core_fun.blocks.entries.len() {
        if core_fun.blocks.entries[i].0 == blk_id {
            return Option::Some(i);
        }
    }
    Option::None
}

/// Resolves a `Core0` block target following empty `Jump` join blocks until returning a `Param(k)`.
fn resolve_core_branch_ret_param(
    core_fun: &FunArena<CoreDX>,
    blk_id: u32,
    edge_args: &[Opnd<CoreDX>],
    fuel: u32,
) -> Option<u32> with Alloc
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let Option::Some(bidx) = find_core_blk_idx(core_fun, blk_id) else { return Option::None; };
    let blk = &core_fun.blocks.entries[bidx].1;
    if !blk.body.is_empty() { return Option::None; }
    match &blk.term {
        Term::Return(rvs) => {
            if rvs.len() == 1usize {
                if let Opnd::Param(p) = rvs[0usize] {
                    let pi = p as usize;
                    if pi < edge_args.len() {
                        if let Opnd::Param(orig_p) = edge_args[pi] {
                            return Option::Some(orig_p);
                        }
                    }
                }
            }
            Option::None
        }
        Term::Jump(e) => {
            // Substitute `e.args` through `edge_args`
            let mut next_args: Vec<Opnd<CoreDX>> = Vec::with_capacity(e.args.len());
            for i in 0usize..e.args.len() {
                match &e.args[i] {
                    Opnd::Param(p) => {
                        let pi = *p as usize;
                        if pi < edge_args.len() { next_args.push(edge_args[pi].clone()); }
                        else { return Option::None; }
                    }
                    other => next_args.push(other.clone()),
                }
            }
            resolve_core_branch_ret_param(core_fun, e.to, next_args.as_slice(), fuel - 1u32)
        }
        _ => Option::None,
    }
}

/// Extracts N-ary scalar `if/else` branch guard chains directly from `core_fun.blocks` (ZERO AST!).
fn extract_core_branch_chain(
    core_fun: &FunArena<CoreDX>,
    blk_id: u32,
    param_names: &[String],
    out: &mut Vec<TactileBranchGuard>,
    fuel: u32,
) -> Option<u32> with Alloc
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let Option::Some(bidx) = find_core_blk_idx(core_fun, blk_id) else { return Option::None; };
    let blk = &core_fun.blocks.entries[bidx].1;
    if blk.body.len() != 1usize { return Option::None; }
    let Inst::Op(cop, cargs) = &blk.body[0usize].0 else { return Option::None; };
    let CoreOp::Cmp(rel, Sg::U, W::W64) = cop.op else { return Option::None; };
    if cargs.len() != 2usize { return Option::None; }
    let Opnd::Param(lp) = cargs[0usize] else { return Option::None; };
    let Opnd::Param(rp) = cargs[1usize] else { return Option::None; };
    let li = lp as usize;
    let ri = rp as usize;
    if li >= param_names.len() || ri >= param_names.len() { return Option::None; }
    let op_str = match rel {
        CmpRel::Lt => String::from_str("<"),
        _ => return Option::None,
    };
    let Term::Branch(Opnd::Res(0u32), te, fe) = &blk.term else { return Option::None; };
    let Option::Some(ret_p) = resolve_core_branch_ret_param(core_fun, te.to, te.args.as_slice(), 8u32) else { return Option::None; };
    let rpi = ret_p as usize;
    if rpi >= param_names.len() { return Option::None; }
    out.push(TactileBranchGuard {
        lhs_param: param_names[li].clone(),
        rhs_param: param_names[ri].clone(),
        op_str,
        ret_param: param_names[rpi].clone(),
    });
    // Check if false arm returns directly or continues the branch chain.
    if let Option::Some(def_p) = resolve_core_branch_ret_param(core_fun, fe.to, fe.args.as_slice(), 8u32) {
        if (def_p as usize) < param_names.len() {
            return Option::Some(def_p);
        }
    }
    extract_core_branch_chain(core_fun, fe.to, param_names, out, fuel - 1u32)
}

/// Extracts `PccContractMeta` strictly from `Core0` (`core_out` + `core_fun` + `kbinds`), ZERO AST!
fn extract_pcc_contract_meta_from_core(
    core_out: &CoreElabOutput,
    core_fun: &FunArena<CoreDX>,
    fid: FunId,
    fn_name: &str,
    kbinds: &[KernelFnBinding],
) -> PccContractMeta with Alloc {
    let mut param_names: Vec<String> = Vec::new();
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 == fid {
            let cn = &core_out.names.entries[ni].1;
            for bni in 0usize..cn.blocks.entries.len() {
                if cn.blocks.entries[bni].0 == core_fun.entry {
                    let bn0 = &cn.blocks.entries[bni].1;
                    for pi in 0usize..bn0.param_names.len() {
                        param_names.push(bn0.param_names[pi].clone());
                    }
                    break;
                }
            }
            break;
        }
    }
    let mut ret_name = String::from_str("r");
    let mut ret_ty_opt: Option<TyIx> = Option::None;
    for mi in 0usize..core_out.fn_ret_meta.len() {
        if core_out.fn_ret_meta[mi].0 == fid {
            if !core_out.fn_ret_meta[mi].1.is_empty() {
                ret_name = core_out.fn_ret_meta[mi].1.clone();
            }
            ret_ty_opt = Option::Some(core_out.fn_ret_meta[mi].2);
            break;
        }
    }

    let mut all_u64 = true;
    let mut first_is_slice_u32 = false;
    let mut nparams: usize = 0usize;
    if let Option::Some(eidx) = find_core_blk_idx(core_fun, core_fun.entry) {
        let eblk = &core_fun.blocks.entries[eidx].1;
        nparams = eblk.params.len();
        for pi in 0usize..nparams {
            let pcls = core_ty_leaf_class(core_fun, eblk.params[pi]);
            if pi == 0usize && pcls == 1u8 {
                first_is_slice_u32 = true;
            }
            let is_w64 = match core_fun.spec.types.get(eblk.params[pi].index() as usize) {
                Option::Some(TyShape::Word(W::W64)) => true,
                _ => false,
            };
            if !is_w64 { all_u64 = false; }
        }
    } else {
        all_u64 = false;
    }
    let ret_is_w64 = match ret_ty_opt {
        Option::Some(rt) => match core_fun.spec.types.get(rt.index() as usize) {
            Option::Some(TyShape::Word(W::W64)) => true,
            _ => false,
        },
        Option::None => false,
    };
    if !ret_is_w64 { all_u64 = false; }
    let is_slice_u32_sig = nparams == 1usize && first_is_slice_u32 && ret_is_w64;

    let mut req_expr_lean = String::new();
    let mut ens_full_lean = String::new();
    let mut pre_u64_le_pairs: Vec<(u32, u32)> = Vec::new();
    let mut kernel_eq_lean_const = String::new();
    let mut kernel_eq_ens = String::new();

    for ci in 0usize..core_fun.spec.contract.pre.len() {
        let cl = &core_fun.spec.contract.pre[ci];
        if let Option::Some(rs) = core_expr_to_lean_prop(core_out, &cl.expr, param_names.as_slice(), ret_name.as_str(), kbinds, true, 24u32) {
            if !req_expr_lean.is_empty() { req_expr_lean.push_str(" ∧ "); }
            req_expr_lean.push_str(rs.as_str());
        }
        let mut conjs: Vec<CoreExpr> = Vec::new();
        collect_core_conjuncts(&cl.expr, &mut conjs, 16u32);
        for cj in 0usize..conjs.len() {
            if let CoreExpr::Op(SpecOp::Le, args) = &conjs[cj] {
                if args.len() == 2usize {
                    if let (CoreExpr::Val(CoreOpnd::Param(lp)), CoreExpr::Val(CoreOpnd::Param(rp))) = (&args[0usize], &args[1usize]) {
                        pre_u64_le_pairs.push((*lp, *rp));
                    }
                }
            }
        }
    }
    for ci in 0usize..core_fun.spec.contract.post.len() {
        let cl = &core_fun.spec.contract.post[ci];
        if let Option::Some(es) = core_expr_to_lean_prop(core_out, &cl.expr, param_names.as_slice(), ret_name.as_str(), kbinds, true, 24u32) {
            if !ens_full_lean.is_empty() { ens_full_lean.push_str(" ∧ "); }
            ens_full_lean.push_str(es.as_str());
        }
        if kernel_eq_lean_const.is_empty() {
            let mut conjs: Vec<CoreExpr> = Vec::new();
            collect_core_conjuncts(&cl.expr, &mut conjs, 16u32);
            for cj in 0usize..conjs.len() {
                if let CoreExpr::Op(SpecOp::Eq, args) = &conjs[cj] {
                    if args.len() == 2usize {
                        let mut kcall_idx: usize = 99usize;
                        if let CoreExpr::Result(_) = &args[0usize] { kcall_idx = 1usize; }
                        else if let CoreExpr::Result(_) = &args[1usize] { kcall_idx = 0usize; }
                        if kcall_idx < args.len() {
                            if let CoreExpr::Call(eref, cargs) = &args[kcall_idx] {
                                if let Option::Some(lc) = find_kbind_lean_name_core(kbinds, eref.raw()) {
                                    let mut eq_s = ret_name.clone();
                                    eq_s.push_str(" = ");
                                    eq_s.push_str(lc.as_str());
                                    let mut ok_args = true;
                                    for ai in 0usize..cargs.len() {
                                        match core_expr_to_lean_prop(core_out, &cargs[ai], param_names.as_slice(), ret_name.as_str(), kbinds, false, 16u32) {
                                            Option::Some(as_s) => { eq_s.push(' '); eq_s.push_str(as_s.as_str()); }
                                            Option::None => { ok_args = false; }
                                        }
                                    }
                                    if ok_args {
                                        kernel_eq_lean_const = lc;
                                        kernel_eq_ens = eq_s;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let mut ens_expr_lean = String::new();
    if !kernel_eq_ens.is_empty() {
        ens_expr_lean = kernel_eq_ens;
    } else {
        ens_expr_lean = ens_full_lean;
    }
    let mut kernel_prefix_lean_const = String::new();
    let mut tactile_proof_meta: Option<TactileLoopProofMeta> = Option::None;

    // 1. Counted while loop on `&[u32]` (`trim_limbs_len`, `sum_u32_widened`, etc.) directly from `core_fun.spec.heads` + `core_fun.blocks`!
    if is_slice_u32_sig && !kernel_eq_lean_const.is_empty() && param_names.len() == 1usize {
        for hi in 0usize..core_fun.spec.heads.entries.len() {
            let hspec = &core_fun.spec.heads.entries[hi].1;
            if hspec.inv.is_empty() || hspec.decreases.is_none() { continue; }
            let mut inv_kcalls: Vec<String> = Vec::new();
            for ii in 0usize..hspec.inv.len() {
                collect_kbind_calls_in_core_expr(core_out, &hspec.inv[ii].expr, kbinds, &mut inv_kcalls, 16u32);
            }
            for ki in 0usize..inv_kcalls.len() {
                if inv_kcalls[ki].as_str() != kernel_eq_lean_const.as_str() {
                    kernel_prefix_lean_const = inv_kcalls[ki].clone();
                    break;
                }
            }
            if !kernel_prefix_lean_const.is_empty() {
                // Classify loop direction (`BackwardDec` vs `ForwardInc`) and accumulation op directly from `core_fun.blocks`!
                let mut has_early_ret = false;
                let mut has_wrap_add = false;
                let mut has_wrap_xor = false;
                for bi in 0usize..core_fun.blocks.entries.len() {
                    let b = &core_fun.blocks.entries[bi].1;
                    for ii in 0usize..b.body.len() {
                        if let Inst::Op(cop, _) = &b.body[ii].0 {
                            match cop.op {
                                CoreOp::Wrap(Bin::Add, W::W64, _) => { has_wrap_add = true; }
                                CoreOp::Wrap(Bin::Xor, W::W64, _) => { has_wrap_xor = true; }
                                _ => {}
                            }
                        }
                    }
                    if bi > 0usize {
                        if let Term::Return(_) = &b.term {
                            if has_early_ret { break; }
                        }
                    }
                }
                let mut ret_blk_cnt: usize = 0usize;
                for bi in 0usize..core_fun.blocks.entries.len() {
                    if let Term::Return(_) = &core_fun.blocks.entries[bi].1.term {
                        ret_blk_cnt += 1usize;
                    }
                }
                has_early_ret = ret_blk_cnt >= 2usize;
                let (loop_dir, accum_op, early_exit_eq_val) = if has_early_ret {
                    (TactileLoopDir::BackwardDec, TactileLoopAccumOp::None, Option::Some(0u64))
                } else if has_wrap_xor {
                    (TactileLoopDir::ForwardInc, TactileLoopAccumOp::WrapXor, Option::None)
                } else if has_wrap_add {
                    (TactileLoopDir::ForwardInc, TactileLoopAccumOp::WrapAdd, Option::None)
                } else {
                    (TactileLoopDir::BackwardDec, TactileLoopAccumOp::None, Option::Some(0u64))
                };
                let mut pnames_c: Vec<String> = Vec::with_capacity(param_names.len());
                for pi in 0usize..param_names.len() { pnames_c.push(param_names[pi].clone()); }
                let mut loop_var_nm = String::from_str("i");
                if loop_dir == TactileLoopDir::BackwardDec {
                    loop_var_nm = ret_name.clone();
                }
                tactile_proof_meta = Option::Some(TactileLoopProofMeta {
                    kind: TactileContractProofKind::CountedWhileLoop,
                    fn_name: String::from_str(fn_name),
                    param_names: pnames_c,
                    ret_name: ret_name.clone(),
                    req_expr_lean: req_expr_lean.clone(),
                    ens_expr_lean: ens_expr_lean.clone(),
                    kernel_top_const: kernel_eq_lean_const.clone(),
                    kernel_prefix_const: kernel_prefix_lean_const.clone(),
                    elem_lookup_const: String::new(),
                    loop_var: loop_var_nm,
                    slice_param: param_names[0usize].clone(),
                    elem_zero_lit: String::from_str("0"),
                    branches: Vec::new(),
                    default_ret_param: String::new(),
                    loop_dir,
                    accum_op,
                    accum_init: 0u64,
                    early_exit_eq_val,
                });
                break;
            }
        }
    }

    // 2. General N-ary acyclic branch guard chain (`min_u64`, `clamp_u64`, `select_band_u64`, etc.) directly from `core_fun.blocks`!
    if tactile_proof_meta.is_none()
        && all_u64
        && param_names.len() >= 1usize
        && param_names.len() <= 8usize
    {
        let mut branches: Vec<TactileBranchGuard> = Vec::new();
        if let Option::Some(def_p) = extract_core_branch_chain(core_fun, core_fun.entry, param_names.as_slice(), &mut branches, 16u32) {
            if branches.len() >= 1usize && (def_p as usize) < param_names.len() {
                let mut pnames_c: Vec<String> = Vec::with_capacity(param_names.len());
                for pi in 0usize..param_names.len() { pnames_c.push(param_names[pi].clone()); }
                tactile_proof_meta = Option::Some(TactileLoopProofMeta {
                    kind: TactileContractProofKind::BranchGuards,
                    fn_name: String::from_str(fn_name),
                    param_names: pnames_c,
                    ret_name: ret_name.clone(),
                    req_expr_lean: req_expr_lean.clone(),
                    ens_expr_lean: ens_expr_lean.clone(),
                    kernel_top_const: kernel_eq_lean_const.clone(),
                    kernel_prefix_const: String::new(),
                    elem_lookup_const: String::new(),
                    loop_var: String::new(),
                    slice_param: String::new(),
                    elem_zero_lit: String::new(),
                    branches,
                    default_ret_param: param_names[def_p as usize].clone(),
                    loop_dir: TactileLoopDir::BackwardDec,
                    accum_op: TactileLoopAccumOp::None,
                    accum_init: 0u64,
                    early_exit_eq_val: Option::None,
                });
            }
        }
    }

    PccContractMeta {
        param_names,
        ret_name,
        all_u64_sig: all_u64,
        is_slice_u32_sig,
        req_expr_lean,
        ens_expr_lean,
        pre_u64_le_pairs,
        kernel_eq_lean_const,
        kernel_prefix_lean_const,
        tactile_proof_meta,
    }
}

// ---- Public Entry Point: Certified Frameless Leaf Emitter Directly From `Core0` + `MirDX` -----------

pub fn try_emit_certified_a64_from_core_mir(
    core_out: &CoreElabOutput,
    lf: &LoweredMirFun,
    pcc_name: &str,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
    rewritten_mir: Option<&FunArena<MirD<DefaultOracle, EmptyExts>>>,
    kbinds: &[KernelFnBinding],
) -> Option<(EmittedFun, Option<PccFunArtifact>)> with Alloc {
    if !lf.is_leaf_candidate {
        return Option::None;
    }
    if lf.core_fun_idx >= core_out.prog.funs.entries.len() {
        return Option::None;
    }
    let core_fun: &FunArena<CoreDX> = &core_out.prog.funs.entries[lf.core_fun_idx].1;
    let elide_proved_checks = lf.is_proved && !lf.has_trap_eff;

    let Option::Some((arity, ret_arity, mut blocks)) =
        build_leaf_ssa_blocks_from_core_mir(core_out, lf.core_fun_idx, lf.fid, site_notrap_hashes, elide_proved_checks, rewritten_mir)
    else {
        return Option::None;
    };

    materialize_non_imm_lits(&mut blocks);

    let mut final_sites: Vec<(u32, u32, u32)> = Vec::new();
    let mut final_facts: Vec<(u32, u32, u32)> = Vec::new();
    let mut fsid: u32 = 0u32;
    for bi in 0usize..blocks.len() {
        for ii in 0usize..blocks[bi].insts.len() {
            if ssa_op_to_core_op(blocks[bi].insts[ii].src_op).is_some() {
                final_sites.push((fsid, u32::truncate(bi), u32::truncate(ii)));
                if elide_proved_checks {
                    final_facts.push((u32::truncate(bi), u32::truncate(ii), fsid));
                }
                fsid += 1u32;
            }
        }
    }

    if !allocate_registers_and_lower_moves(&mut blocks) {
        return Option::None;
    }

    let meta = extract_pcc_contract_meta_from_core(core_out, core_fun, lf.fid, pcc_name, kbinds);

    emit_ssa_to_a64_and_pcc(
        lf.fid,
        pcc_name,
        arity,
        ret_arity,
        blocks.as_slice(),
        final_sites,
        final_facts,
        elide_proved_checks,
        meta,
    )
}
