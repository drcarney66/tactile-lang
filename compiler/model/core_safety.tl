//! Unified Pure-Core₀ Machine-Safety Verifier, Per-Site `NoTrap` `DeclHash` Producer, & Concrete
//! Core₀ Refuter (`compiler/model/core_safety.tl`).
//!
//! Single-machine `Core₀` verification:
//! - ZERO surface-AST readers (`AstArena` / `ExprKind` / `StmtKind`) and ZERO HIR expression walkers.
//! - Uses `compiler::model::shape::shape_function`, `compiler::model::dom::build_dom_tree`,
//!   `compiler::model::slice`, and `compiler::model::obligations::build_fun_obs_plan` directly over
//!   `FunArena<CoreDX>` from `elaborate_crate_to_core0`.
//! - Every safety proof emits a real closed CIC theorem into `SpecElabCtx` and records a unique
//!   per-`(FunId, SiteId)` `DeclHash` so `compiler::lower::notrap` removes a runtime trap check
//!   ONLY where that exact `(FunId, SiteId)` has a kernel-admitted `NoTrap` citation.

use crate::dom::build_dom_tree;
use crate::shape::{FunModelShape, shape_function};
use crate::slice::{
    ConjunctVarDeps, RegionVarTable, VarRef, collect_term_var_mask, slice_obligation_site,
};
use crate::spec_elab::{
    CtorFieldMeta, CtorMeta, DefMeta, FnEnsuresMeta, ProofState, SpecElabCtx, SpecElabErr,
    VarBind,
};
use compiler::elab::core_build::{
    CORE_QUANT_EXT_BASE, CoreElabOutput, CoreGhostCallArg, CoreMakeMeta, CorePointAssert,
    CoreQuantMeta,
};
use compiler::front::hir::{
    BuiltinAttrKind, HirArena, HirAttrKind, HirItemId, HirItemKind, HirMode, HirTyId, HirType,
    IntKind,
};
use door::types::{DeclHash, FunId};
use export::ndjson::DefHints;
use ir::dialect::{
    Bin, BitSet, CmpRel, CoreDX, CoreOp, PrimKey, Pt, Sg, TyIx, TyShape, Val, W,
};
use ir::fun::{
    Block, Callee, Clause, CoreExpr, CoreOpnd, Edge, FunArena, HeadSpec, Inst, Opnd, SpecOp,
    Term as CoreTerm,
};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::trap::TrapKind;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Steps;
use std::tools::blake3::Hasher as Blake3Hasher;
use term::arena::{BinderInfo, FVarId, TermArena, TermId, TermNode};
use term::debruijn::{instantiate1, open_binder};
use term::names::{Name, NameComponent, NameId};

// ---- Public Result Types ----------------------------------------------------------------------------

/// Per-`(FunId, SiteId)` kernel-verified `NoTrap` citation table produced by `prove_core_prog_safety`.
pub struct CoreSafetyReport {
    /// Exact per-site `(FunId, SiteId, DeclHash)` pairs proved in CIC.
    pub site_notrap_hashes: Vec<(FunId, u32, DeclHash)>,
    /// Number of non-trap executable Core₀ functions verified.
    pub funs_checked: usize,
    /// Number of real CIC machine-safety theorems emitted.
    pub sites_proved: usize,
}

impl Drop for CoreSafetyReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreSafetyReport { site_notrap_hashes, funs_checked: _, sites_proved: _ } = self;
        let _ = site_notrap_hashes;
    }
}

/// Concrete counterexample refutation found directly on `FunArena<CoreDX>`.
pub struct CoreRefutation {
    pub anchor: String,
    pub detail: String,
}

impl Drop for CoreRefutation {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreRefutation { anchor, detail } = self;
        let _ = (anchor, detail);
    }
}

// ---- Common Helpers ---------------------------------------------------------------------------------

fn width_max_u64(w: W) -> u64 {
    match w {
        W::W8 => 255u64,
        W::W16 => 65535u64,
        W::W32 => 4294967295u64,
        W::W64 => 18446744073709551615u64,
    }
}

fn width_bits_u64(w: W) -> u64 {
    match w {
        W::W8 => 8u64,
        W::W16 => 16u64,
        W::W32 => 32u64,
        W::W64 => 64u64,
    }
}

pub fn push_u64_dec_cs(out: &mut String, mut v: u64) with Alloc {
    if v == 0u64 {
        out.push('0');
        return;
    }
    let mut digs: Vec<u8> = Vec::new();
    while v > 0u64 decreases v {
        digs.push(u8::truncate(v % 10u64) + b'0');
        v /= 10u64;
    }
    let mut i = digs.len();
    while i > 0usize decreases i {
        i -= 1usize;
        if let Option::Some(c) = lang::char::char::from_u32(digs[i] as u32) {
            out.push(c);
        }
    }
}

fn core_fn_header_raw(core_out: &CoreElabOutput, fid: FunId, fi: usize) -> String with Alloc {
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 == fid {
            if let Option::Some(h) = &core_out.names.entries[ni].1.fn_header {
                if !h.is_empty() {
                    return h.clone();
                }
            }
            break;
        }
    }
    let mut s = String::from_str("fn_");
    push_u64_dec_cs(&mut s, fi as u64);
    s
}

fn short_fn_name_from_core(core_out: &CoreElabOutput, fid: FunId, fi: usize) -> String with Alloc {
    let header = core_fn_header_raw(core_out, fid, fi);
    let bs = header.as_bytes();
    let start: usize = if header.starts_with("crate::") && bs.len() > 7usize { 7usize } else { 0usize };
    let mut out = String::with_capacity(bs.len() - start);
    let mut i = start;
    while i < bs.len() decreases bs.len() - i {
        if i + 1usize < bs.len() && bs[i] == b':' && bs[i + 1usize] == b':' {
            out.push('_');
            out.push('_');
            i += 2usize;
        } else {
            out.push(bs[i] as char);
            i += 1usize;
        }
    }
    out
}

fn leaf_fn_name_from_core(core_out: &CoreElabOutput, fid: FunId, fi: usize) -> String with Alloc {
    let header = core_fn_header_raw(core_out, fid, fi);
    last_path_seg(header.as_str())
}

fn lookup_core_fun_idx(core_out: &CoreElabOutput, fid: FunId) -> Option<usize> {
    for i in 0usize..core_out.prog.funs.entries.len() {
        if core_out.prog.funs.entries[i].0 == fid {
            return Option::Some(i);
        }
    }
    Option::None
}

fn lookup_core_block_idx(fun: &FunArena<CoreDX>, blk_id: u32) -> Option<usize> {
    for i in 0usize..fun.blocks.entries.len() {
        if fun.blocks.entries[i].0 == blk_id {
            return Option::Some(i);
        }
    }
    Option::None
}

fn lookup_core_head_idx(fun: &FunArena<CoreDX>, blk_id: u32) -> Option<usize> {
    for i in 0usize..fun.spec.heads.entries.len() {
        if fun.spec.heads.entries[i].0 == blk_id {
            return Option::Some(i);
        }
    }
    Option::None
}

fn lookup_site_id_at(fun: &FunArena<CoreDX>, pt: Pt) -> Option<u32> {
    for i in 0usize..fun.sites.entries.len() {
        if fun.sites.entries[i].1 == pt {
            return Option::Some(fun.sites.entries[i].0);
        }
    }
    Option::None
}

fn lookup_mut_havoc(core_out: &CoreElabOutput, fid: FunId, pt: Pt) -> Option<bool> {
    for i in 0usize..core_out.mut_havoc_pts.len() {
        if core_out.mut_havoc_pts[i].0 == fid && core_out.mut_havoc_pts[i].1 == pt {
            return Option::Some(core_out.mut_havoc_pts[i].2);
        }
    }
    Option::None
}

fn lookup_extern_path(core_out: &CoreElabOutput, fid: FunId, eid: u64) -> String with Alloc {
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 == fid {
            let eps = &core_out.names.entries[ni].1.extern_paths.entries;
            for ei in 0usize..eps.len() {
                if eps[ei].0.raw() == eid {
                    return eps[ei].1.clone();
                }
            }
            break;
        }
    }
    String::new()
}

fn last_path_seg(s: &str) -> String with Alloc {
    let bs = s.as_bytes();
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len() decreases bs.len() - i {
        if i + 1usize < bs.len() && bs[i] == b':' && bs[i + 1usize] == b':' {
            i += 2usize;
            start = i;
        } else {
            i += 1usize;
        }
    }
    let mut out = String::with_capacity(bs.len() - start);
    for j in start..bs.len() {
        out.push(bs[j] as char);
    }
    out
}

fn compute_site_decl_hash(fid: FunId, sid: u32, thm_nid: NameId, ty: TermId, pf: TermId) -> DeclHash {
    let mut bh = Blake3Hasher::new();
    bh.update(b"tactile.core0.notrap.v1\0");
    bh.update_u64_le(fid.raw());
    bh.update_u32_le(sid);
    bh.update_u32_le(thm_nid.index());
    bh.update_u32_le(ty.index());
    bh.update_u32_le(pf.index());
    DeclHash(bh.finalize())
}

// =====================================================================================================
// PART 1: Pure-Core₀ Concrete Refuter (`refute_core_prog`)
// =====================================================================================================

#[derive(Copy, Eq)]
enum CVal {
    Int(i64),
    UInt(u64),
    Bool(bool),
    Seq { len: u64, elem: u64 },
    Agg { f0: u64, f1: u64, has_f1: bool },
    Unknown,
}

impl CVal {
    fn as_i64(self) -> Option<i64> {
        match self {
            CVal::Int(x) => Option::Some(x),
            CVal::UInt(u) => if u <= 9223372036854775807u64 { Option::Some(u.cast_signed()) } else { Option::None },
            _ => Option::None,
        }
    }

    fn as_u64(self) -> Option<u64> {
        match self {
            CVal::UInt(u) => Option::Some(u),
            CVal::Int(x) => if x >= 0i64 { Option::Some(x.cast_unsigned()) } else { Option::None },
            _ => Option::None,
        }
    }

    fn as_bool(self) -> Option<bool> {
        match self {
            CVal::Bool(b) => Option::Some(b),
            _ => Option::None,
        }
    }
}

/// Evaluates a `CoreExpr` concretely, checking left-to-right `spec_wf` (`Index` bounds & underflow).
/// Returns `(Option<CVal>, Option<&str>)` where the second element is a `wf` violation reason if any.
fn eval_core_expr_concrete(
    expr: &CoreExpr,
    params: &[CVal],
    ret_val: CVal,
    ghost_f1: Option<CVal>,
    check_wf: bool,
    fuel: u32,
) -> (CVal, bool)
    decreases fuel
{
    if fuel == 0u32 {
        return (CVal::Unknown, false);
    }
    let next = fuel - 1u32;
    match expr {
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, n))) | CoreExpr::Val(CoreOpnd::Lit(Val::Ptr(n))) => {
            (CVal::UInt(*n), false)
        }
        CoreExpr::Val(CoreOpnd::Lit(Val::Bool(b))) => (CVal::Bool(*b), false),
        CoreExpr::Val(CoreOpnd::Lit(_)) => (CVal::Unknown, false),
        CoreExpr::Val(CoreOpnd::Param(k)) | CoreExpr::Old(k) => {
            let ki = *k as usize;
            if ki < params.len() {
                (params[ki], false)
            } else if ki >= 1000usize && ki < 1016usize {
                (CVal::UInt(((ki - 1000usize) as u64) + 7u64), false)
            } else {
                (CVal::Unknown, false)
            }
        }
        CoreExpr::Val(CoreOpnd::Res(_)) => (CVal::Unknown, false),
        CoreExpr::Result(_) => (ret_val, false),
        CoreExpr::Call(_, _) => (CVal::Unknown, false),
        CoreExpr::Op(op, args) => match op {
            SpecOp::And => {
                if args.len() < 2usize { return (CVal::Unknown, false); }
                let (lv, lwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if lwf { return (CVal::Unknown, true); }
                if let Option::Some(false) = lv.as_bool() {
                    return (CVal::Bool(false), false);
                }
                let (rv, rwf) = eval_core_expr_concrete(&args[1usize], params, ret_val, ghost_f1, check_wf, next);
                if rwf { return (CVal::Unknown, true); }
                match (lv.as_bool(), rv.as_bool()) {
                    (Option::Some(a), Option::Some(b)) => (CVal::Bool(a && b), false),
                    _ => (CVal::Unknown, false),
                }
            }
            SpecOp::Or => {
                if args.len() < 2usize { return (CVal::Unknown, false); }
                let (lv, lwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if lwf { return (CVal::Unknown, true); }
                if let Option::Some(true) = lv.as_bool() {
                    return (CVal::Bool(true), false);
                }
                let (rv, rwf) = eval_core_expr_concrete(&args[1usize], params, ret_val, ghost_f1, check_wf, next);
                if rwf { return (CVal::Unknown, true); }
                match (lv.as_bool(), rv.as_bool()) {
                    (Option::Some(a), Option::Some(b)) => (CVal::Bool(a || b), false),
                    _ => (CVal::Unknown, false),
                }
            }
            SpecOp::Implies => {
                if args.len() < 2usize { return (CVal::Unknown, false); }
                let (lv, lwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if lwf { return (CVal::Unknown, true); }
                if let Option::Some(false) = lv.as_bool() {
                    return (CVal::Bool(true), false);
                }
                let (rv, rwf) = eval_core_expr_concrete(&args[1usize], params, ret_val, ghost_f1, check_wf, next);
                if rwf { return (CVal::Unknown, true); }
                match (lv.as_bool(), rv.as_bool()) {
                    (Option::Some(a), Option::Some(b)) => (CVal::Bool(!a || b), false),
                    _ => (CVal::Unknown, false),
                }
            }
            SpecOp::Not => {
                if args.len() < 1usize { return (CVal::Unknown, false); }
                let (v, wf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if wf { return (CVal::Unknown, true); }
                match v.as_bool() {
                    Option::Some(b) => (CVal::Bool(!b), false),
                    Option::None => (CVal::Unknown, false),
                }
            }
            SpecOp::IntAdd | SpecOp::IntSub | SpecOp::IntMul | SpecOp::IntTDiv | SpecOp::IntTMod => {
                if args.len() < 2usize { return (CVal::Unknown, false); }
                let (lv, lwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if lwf { return (CVal::Unknown, true); }
                let (rv, rwf) = eval_core_expr_concrete(&args[1usize], params, ret_val, ghost_f1, check_wf, next);
                if rwf { return (CVal::Unknown, true); }
                match (lv.as_i64(), rv.as_i64()) {
                    (Option::Some(a), Option::Some(b)) => match op {
                        SpecOp::IntAdd => (CVal::Int(a.wrapping_add(b)), false),
                        SpecOp::IntSub => (CVal::Int(a.wrapping_sub(b)), false),
                        SpecOp::IntMul => (CVal::Int(a.wrapping_mul(b)), false),
                        SpecOp::IntTDiv => if b == 0i64 { (CVal::Unknown, check_wf) } else { (CVal::Int(a / b), false) },
                        SpecOp::IntTMod => if b == 0i64 { (CVal::Unknown, check_wf) } else { (CVal::Int(a % b), false) },
                        _ => (CVal::Unknown, false),
                    },
                    _ => (CVal::Unknown, false),
                }
            }
            SpecOp::Eq | SpecOp::Ne | SpecOp::Lt | SpecOp::Le => {
                if args.len() < 2usize { return (CVal::Unknown, false); }
                let (lv, lwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if lwf { return (CVal::Unknown, true); }
                let (rv, rwf) = eval_core_expr_concrete(&args[1usize], params, ret_val, ghost_f1, check_wf, next);
                if rwf { return (CVal::Unknown, true); }
                match (lv.as_u64(), rv.as_u64()) {
                    (Option::Some(a), Option::Some(b)) => {
                        let res = match op {
                            SpecOp::Eq => a == b,
                            SpecOp::Ne => a != b,
                            SpecOp::Lt => a < b,
                            SpecOp::Le => a <= b,
                            _ => false,
                        };
                        (CVal::Bool(res), false)
                    }
                    _ => match (lv.as_i64(), rv.as_i64()) {
                        (Option::Some(a), Option::Some(b)) => {
                            let res = match op {
                                SpecOp::Eq => a == b,
                                SpecOp::Ne => a != b,
                                SpecOp::Lt => a < b,
                                SpecOp::Le => a <= b,
                                _ => false,
                            };
                            (CVal::Bool(res), false)
                        }
                        _ => (CVal::Unknown, false),
                    },
                }
            }
            SpecOp::WordOp(CoreOp::Len) => {
                if args.len() < 1usize { return (CVal::Unknown, false); }
                let (bv, bwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if bwf { return (CVal::Unknown, true); }
                match bv {
                    CVal::Seq { len, .. } => (CVal::UInt(len), false),
                    _ => (CVal::Unknown, false),
                }
            }
            SpecOp::WordOp(CoreOp::Index) => {
                if args.len() < 2usize { return (CVal::Unknown, false); }
                let (bv, bwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if bwf { return (CVal::Unknown, true); }
                let (iv, iwf) = eval_core_expr_concrete(&args[1usize], params, ret_val, ghost_f1, check_wf, next);
                if iwf { return (CVal::Unknown, true); }
                match bv {
                    CVal::Seq { len, elem } => match iv.as_i64() {
                        Option::Some(idx) => {
                            if idx < 0i64 || idx.cast_unsigned() >= len {
                                (CVal::Unknown, check_wf)
                            } else {
                                (CVal::UInt(elem), false)
                            }
                        }
                        Option::None => match iv.as_u64() {
                            Option::Some(u) => if u >= len { (CVal::Unknown, check_wf) } else { (CVal::UInt(elem), false) },
                            Option::None => (CVal::Unknown, false),
                        },
                    },
                    _ => (CVal::Unknown, false),
                }
            }
            SpecOp::WordOp(CoreOp::Get(fidx)) => {
                if args.len() < 1usize { return (CVal::Unknown, false); }
                let (bv, bwf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if bwf { return (CVal::Unknown, true); }
                match bv {
                    CVal::Agg { f0, f1, has_f1 } => {
                        if *fidx == 0u32 { (CVal::UInt(f0), false) }
                        else if *fidx == 1u32 && has_f1 { (CVal::UInt(f1), false) }
                        else if *fidx == 1u32 {
                            match ghost_f1 {
                                Option::Some(gv) => (gv, false),
                                Option::None => (CVal::Unknown, false),
                            }
                        } else { (CVal::Unknown, false) }
                    }
                    _ => (CVal::Unknown, false),
                }
            }
            _ => (CVal::Unknown, false),
        },
    }
}

fn eval_opnd_cval(opnd: &Opnd<CoreDX>, bparams: &[CVal], bres: &[CVal]) -> CVal {
    match opnd {
        Opnd::Lit(Val::Word(_, n)) | Opnd::Lit(Val::Ptr(n)) => CVal::UInt(*n),
        Opnd::Lit(Val::Bool(b)) => CVal::Bool(*b),
        Opnd::Lit(_) => CVal::Unknown,
        Opnd::Param(k) => {
            let ki = *k as usize;
            if ki < bparams.len() { bparams[ki] } else { CVal::Unknown }
        }
        Opnd::Res(r) => {
            let ri = *r as usize;
            if ri < bres.len() { bres[ri] } else { CVal::Unknown }
        }
    }
}

fn concrete_samples_for_shape(fun: &FunArena<CoreDX>, ty: TyIx) -> Vec<CVal> with Alloc {
    let mut out = Vec::<CVal>::new();
    match fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Word(w)) => {
            let mx = width_max_u64(*w);
            out.push(CVal::UInt(0u64));
            out.push(CVal::UInt(1u64));
            out.push(CVal::UInt(mx / 2u64 + 1u64));
            out.push(CVal::UInt(mx));
        }
        Option::Some(TyShape::Bool) => {
            out.push(CVal::Bool(false));
            out.push(CVal::Bool(true));
        }
        Option::Some(TyShape::Slice(el)) => {
            let emx = match fun.spec.types.get(el.index() as usize) {
                Option::Some(TyShape::Word(w)) => width_max_u64(*w),
                _ => 4294967295u64,
            };
            out.push(CVal::Seq { len: 0u64, elem: 0u64 });
            out.push(CVal::Seq { len: 1u64, elem: emx });
            out.push(CVal::Seq { len: 2u64, elem: 1u64 });
        }
        Option::Some(TyShape::Arr(el, n)) => {
            if *n == 0u64 {
                out.push(CVal::Unknown);
            } else {
                let emx = match fun.spec.types.get(el.index() as usize) {
                    Option::Some(TyShape::Word(w)) => width_max_u64(*w),
                    _ => 4294967295u64,
                };
                out.push(CVal::Seq { len: *n, elem: 0u64 });
                out.push(CVal::Seq { len: *n, elem: emx });
            }
        }
        _ => {
            out.push(CVal::Unknown);
        }
    }
    out
}

fn trap_tag_str(code: u8) -> &str {
    if code == 1u8 { "overflow" }
    else if code == 2u8 { "bounds" }
    else if code == 3u8 { "div0" }
    else if code == 4u8 { "shift" }
    else if code == 5u8 { "narrow" }
    else { "unreachable" }
}

fn lookup_core_names_idx(core_out: &CoreElabOutput, fid: FunId) -> Option<usize> {
    for i in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[i].0 == fid {
            return Option::Some(i);
        }
    }
    Option::None
}

fn core_entry_param_name(core_out: &CoreElabOutput, fid: FunId, entry_blk: u32, idx: u32, out: &mut String) with Alloc {
    if let Option::Some(ni) = lookup_core_names_idx(core_out, fid) {
        let cn = &core_out.names.entries[ni].1;
        for bi in 0usize..cn.blocks.entries.len() {
            if cn.blocks.entries[bi].0 == entry_blk {
                let pns = &cn.blocks.entries[bi].1.param_names;
                if (idx as usize) < pns.len() && !pns[idx as usize].is_empty() {
                    out.push_str(pns[idx as usize].as_str());
                    return;
                }
            }
        }
    }
    out.push('p');
    push_u64_dec_cs(out, idx as u64);
}

fn core_clause_label_name(core_out: &CoreElabOutput, fid: FunId, cname: ir::dialect::ClauseName, out: &mut String) -> bool with Alloc {
    if let Option::Some(ni) = lookup_core_names_idx(core_out, fid) {
        let cn = &core_out.names.entries[ni].1;
        for ci in 0usize..cn.clause_names.entries.len() {
            if cn.clause_names.entries[ci].0.raw() == cname.raw() {
                let s = cn.clause_names.entries[ci].1.as_str();
                if !s.is_empty() {
                    out.push_str(s);
                    return true;
                }
            }
        }
    }
    false
}

fn format_core_opnd_with_names(
    core_out: &CoreElabOutput,
    fid: FunId,
    cur_blk: u32,
    opnd: &Opnd<CoreDX>,
    out: &mut String,
) with Alloc {
    match opnd {
        Opnd::Param(k) => core_entry_param_name(core_out, fid, cur_blk, *k, out),
        Opnd::Lit(Val::Word(_, v)) => push_u64_dec_cs(out, *v),
        Opnd::Lit(Val::Bool(b)) => out.push_str(if *b { "true" } else { "false" }),
        Opnd::Res(r) => {
            out.push('r');
            push_u64_dec_cs(out, *r as u64);
        }
        _ => out.push('_'),
    }
}

fn push_bin_sym_str(bin: Bin, out: &mut String) with Alloc {
    match bin {
        Bin::Add => out.push_str(" + "),
        Bin::Sub => out.push_str(" - "),
        Bin::Mul => out.push_str(" * "),
        Bin::Div => out.push_str(" / "),
        Bin::Rem => out.push_str(" % "),
        Bin::Shl => out.push_str(" << "),
        Bin::Shr => out.push_str(" >> "),
        Bin::And => out.push_str(" & "),
        Bin::Or => out.push_str(" | "),
        Bin::Xor => out.push_str(" ^ "),
    }
}

fn format_core_expr_with_names(
    core_out: &CoreElabOutput,
    fid: FunId,
    entry_blk: u32,
    expr: &CoreExpr,
    out: &mut String,
    fuel: u32,
) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    let next = fuel - 1u32;
    match expr {
        CoreExpr::Val(CoreOpnd::Param(k)) => core_entry_param_name(core_out, fid, entry_blk, *k, out),
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, v))) => push_u64_dec_cs(out, *v),
        CoreExpr::Val(CoreOpnd::Lit(Val::Bool(b))) => out.push_str(if *b { "true" } else { "false" }),
        CoreExpr::Op(op, args) => match op {
            SpecOp::WordOp(CoreOp::Index) => {
                if args.len() >= 2usize {
                    format_core_expr_with_names(core_out, fid, entry_blk, &args[0usize], out, next);
                    out.push('[');
                    format_core_expr_with_names(core_out, fid, entry_blk, &args[1usize], out, next);
                    out.push(']');
                }
            }
            SpecOp::IntAdd | SpecOp::IntSub | SpecOp::IntMul | SpecOp::IntTDiv | SpecOp::IntTMod => {
                if args.len() >= 2usize {
                    format_core_expr_with_names(core_out, fid, entry_blk, &args[0usize], out, next);
                    match op {
                        SpecOp::IntAdd => out.push_str(" + "),
                        SpecOp::IntSub => out.push_str(" - "),
                        SpecOp::IntMul => out.push_str(" * "),
                        SpecOp::IntTDiv => out.push_str(" / "),
                        _ => out.push_str(" % "),
                    }
                    format_core_expr_with_names(core_out, fid, entry_blk, &args[1usize], out, next);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn find_first_wf_subexpr_str(
    core_out: &CoreElabOutput,
    fid: FunId,
    entry_blk: u32,
    expr: &CoreExpr,
    out: &mut String,
    fuel: u32,
) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 { return false; }
    let next = fuel - 1u32;
    if let CoreExpr::Op(op, args) = expr {
        match op {
            SpecOp::WordOp(CoreOp::Index) | SpecOp::IntTDiv | SpecOp::IntTMod => {
                format_core_expr_with_names(core_out, fid, entry_blk, expr, out, next);
                return !out.is_empty();
            }
            _ => {
                for i in 0usize..args.len() {
                    if find_first_wf_subexpr_str(core_out, fid, entry_blk, &args[i], out, next) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Executes `fun` concretely on `entry_args` up to 48 block steps.
/// Returns `(trap_code, Option<(CVal, Option<CVal>)>)`:
/// - `trap_code > 0` (`1=overflow, 2=bounds, 3=div0, 4=shift, 5=narrow, 6=unreachable`);
/// - `Option::Some((ret_v, ghost_f1))` if it returns cleanly with concrete return value.
fn run_core_fun_concrete(
    core_out: &CoreElabOutput,
    fid: FunId,
    fun: &FunArena<CoreDX>,
    entry_args: &[CVal],
    trap_detail: &mut String,
) -> (u8, Option<(CVal, Option<CVal>)>) with Alloc {
    let mut cur_blk = fun.entry;
    let mut cur_params = Vec::<CVal>::with_capacity(entry_args.len());
    for i in 0usize..entry_args.len() { cur_params.push(entry_args[i]); }
    let mut steps: u32 = 0u32;
    while steps < 48u32 decreases 48u32 - steps {
        steps += 1u32;
        let Option::Some(bi) = lookup_core_block_idx(fun, cur_blk) else {
            return (0u8, Option::None);
        };
        let blk = &fun.blocks.entries[bi].1;
        let mut bres = Vec::<CVal>::with_capacity(blk.body.len());
        let mut res_ghost_f1 = Vec::<Option<CVal>>::with_capacity(blk.body.len());
        for ii in 0usize..blk.body.len() {
            let mut val = CVal::Unknown;
            let mut gf1: Option<CVal> = Option::None;
            match &blk.body[ii].0 {
                Inst::Op(tagged, args) => match tagged.op {
                    CoreOp::Chk(bin, sg, w) => {
                        if args.len() >= 2usize {
                            let lv = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice());
                            let rv = eval_opnd_cval(&args[1usize], cur_params.as_slice(), bres.as_slice());
                            if sg == Sg::U {
                                if let (Option::Some(a), Option::Some(b)) = (lv.as_u64(), rv.as_u64()) {
                                    let mx = width_max_u64(w);
                                    let bits = width_bits_u64(w);
                                    match bin {
                                        Bin::Add => {
                                            if a > mx || b > mx || a > mx - b {
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[0usize], trap_detail);
                                                push_bin_sym_str(bin, trap_detail);
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[1usize], trap_detail);
                                                return (1u8, Option::None);
                                            }
                                            val = CVal::UInt(a + b);
                                        }
                                        Bin::Sub => {
                                            if b > a {
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[0usize], trap_detail);
                                                push_bin_sym_str(bin, trap_detail);
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[1usize], trap_detail);
                                                return (1u8, Option::None);
                                            }
                                            val = CVal::UInt(a - b);
                                        }
                                        Bin::Mul => {
                                            if b != 0u64 && a > mx / b {
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[0usize], trap_detail);
                                                push_bin_sym_str(bin, trap_detail);
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[1usize], trap_detail);
                                                return (1u8, Option::None);
                                            }
                                            val = CVal::UInt(a.wrapping_mul(b));
                                        }
                                        Bin::Div => {
                                            if b == 0u64 {
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[0usize], trap_detail);
                                                push_bin_sym_str(bin, trap_detail);
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[1usize], trap_detail);
                                                return (3u8, Option::None);
                                            }
                                            val = CVal::UInt(a / b);
                                        }
                                        Bin::Rem => {
                                            if b == 0u64 {
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[0usize], trap_detail);
                                                push_bin_sym_str(bin, trap_detail);
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[1usize], trap_detail);
                                                return (3u8, Option::None);
                                            }
                                            val = CVal::UInt(a % b);
                                        }
                                        Bin::Shl => {
                                            if b >= bits {
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[0usize], trap_detail);
                                                push_bin_sym_str(bin, trap_detail);
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[1usize], trap_detail);
                                                return (4u8, Option::None);
                                            }
                                            val = CVal::UInt((a << u32::truncate(b)) & mx);
                                        }
                                        Bin::Shr => {
                                            if b >= bits {
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[0usize], trap_detail);
                                                push_bin_sym_str(bin, trap_detail);
                                                format_core_opnd_with_names(core_out, fid, cur_blk, &args[1usize], trap_detail);
                                                return (4u8, Option::None);
                                            }
                                            val = CVal::UInt(a >> u32::truncate(b));
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                    }
                    CoreOp::Wrap(bin, w, _) => {
                        if args.len() >= 2usize {
                            let lv = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice());
                            let rv = eval_opnd_cval(&args[1usize], cur_params.as_slice(), bres.as_slice());
                            if let (Option::Some(a), Option::Some(b)) = (lv.as_u64(), rv.as_u64()) {
                                let mx = width_max_u64(w);
                                match bin {
                                    Bin::Add => { val = CVal::UInt(a.wrapping_add(b) & mx); }
                                    Bin::Sub => { val = CVal::UInt(a.wrapping_sub(b) & mx); }
                                    Bin::Mul => { val = CVal::UInt(a.wrapping_mul(b) & mx); }
                                    Bin::And => { val = CVal::UInt((a & b) & mx); }
                                    Bin::Or => { val = CVal::UInt((a | b) & mx); }
                                    Bin::Xor => { val = CVal::UInt((a ^ b) & mx); }
                                    _ => {}
                                }
                            }
                        }
                    }
                    CoreOp::Cmp(rel, sg, _) => {
                        if args.len() >= 2usize && sg == Sg::U {
                            let lv = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice());
                            let rv = eval_opnd_cval(&args[1usize], cur_params.as_slice(), bres.as_slice());
                            if let (Option::Some(a), Option::Some(b)) = (lv.as_u64(), rv.as_u64()) {
                                let bres_v = match rel {
                                    CmpRel::Eq => a == b,
                                    CmpRel::Ne => a != b,
                                    CmpRel::Lt => a < b,
                                    CmpRel::Le => a <= b,
                                };
                                val = CVal::Bool(bres_v);
                            }
                        }
                    }
                    CoreOp::BNot => {
                        if args.len() >= 1usize {
                            if let Option::Some(b) = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice()).as_bool() {
                                val = CVal::Bool(!b);
                            }
                        }
                    }
                    CoreOp::Widen(Sg::U, _, _) => {
                        if args.len() >= 1usize {
                            val = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice());
                        }
                    }
                    CoreOp::Trunc(_, w_to, _) => {
                        if args.len() >= 1usize {
                            if let Option::Some(u) = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice()).as_u64() {
                                val = CVal::UInt(u & width_max_u64(w_to));
                            }
                        }
                    }
                    CoreOp::Narrow(Sg::U, _, Sg::U, w_to) => {
                        if args.len() >= 1usize {
                            if let Option::Some(u) = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice()).as_u64() {
                                if u > width_max_u64(w_to) {
                                    return (5u8, Option::None);
                                }
                                val = CVal::UInt(u);
                            }
                        }
                    }
                    CoreOp::Len => {
                        if args.len() >= 1usize {
                            if let CVal::Seq { len, .. } = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice()) {
                                val = CVal::UInt(len);
                            }
                        }
                    }
                    CoreOp::Index | CoreOp::Update => {
                        if args.len() >= 2usize {
                            let bv = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice());
                            let iv = eval_opnd_cval(&args[1usize], cur_params.as_slice(), bres.as_slice());
                            if let (CVal::Seq { len, elem }, Option::Some(idx)) = (bv, iv.as_u64()) {
                                if idx >= len {
                                    return (2u8, Option::None);
                                }
                                val = if tagged.op == CoreOp::Index { CVal::UInt(elem) } else { bv };
                            }
                        }
                    }
                    CoreOp::Make(_, _) => {
                        let (f0, has_f0) = if args.len() >= 1usize {
                            match eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice()).as_u64() {
                                Option::Some(u) => (u, true),
                                Option::None => (0u64, false),
                            }
                        } else { (0u64, false) };
                        let (f1, has_f1) = if args.len() >= 2usize {
                            match eval_opnd_cval(&args[1usize], cur_params.as_slice(), bres.as_slice()).as_u64() {
                                Option::Some(u) => (u, true),
                                Option::None => (0u64, false),
                            }
                        } else { (0u64, false) };
                        let mut agg_f1 = f1;
                        let mut agg_has_f1 = has_f1;
                        let pt = Pt::new(cur_blk, u32::truncate(ii));
                        for gi in 0usize..core_out.ghost_field_exprs.len() {
                            if core_out.ghost_field_exprs[gi].0 == fid && core_out.ghost_field_exprs[gi].1 == pt {
                                let (gv, _) = eval_core_expr_concrete(&core_out.ghost_field_exprs[gi].3, entry_args, CVal::Unknown, Option::None, false, 32u32);
                                gf1 = Option::Some(gv);
                                if !agg_has_f1 {
                                    if let Option::Some(gu) = gv.as_u64() {
                                        agg_f1 = gu;
                                        agg_has_f1 = true;
                                    }
                                }
                                break;
                            }
                        }
                        if args.len() > 2usize
                            || (args.len() >= 1usize && !has_f0)
                            || (args.len() >= 2usize && !has_f1 && !agg_has_f1)
                        {
                            val = CVal::Unknown;
                        } else {
                            val = CVal::Agg { f0, f1: agg_f1, has_f1: agg_has_f1 };
                        }
                    }
                    CoreOp::Get(fidx) => {
                        if args.len() >= 1usize {
                            if let CVal::Agg { f0, f1, has_f1 } = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice()) {
                                if fidx == 0u32 { val = CVal::UInt(f0); }
                                else if fidx == 1u32 && has_f1 { val = CVal::UInt(f1); }
                            }
                        }
                    }
                    _ => {}
                },
                Inst::Call(_, _) | Inst::CallInd(_, _) => {
                    // Conservative: stop concrete execution on calls to avoid false positives.
                    return (0u8, Option::None);
                }
            }
            let n_outs = blk.body[ii].1.len();
            if n_outs >= 1usize {
                bres.push(val);
                res_ghost_f1.push(gf1);
                for _oi in 1usize..n_outs {
                    bres.push(CVal::Unknown);
                    res_ghost_f1.push(Option::None);
                }
            }
        }

        match &blk.term {
            CoreTerm::Jump(edge) => {
                let mut next_p = Vec::<CVal>::with_capacity(edge.args.len());
                for ai in 0usize..edge.args.len() {
                    next_p.push(eval_opnd_cval(&edge.args[ai], cur_params.as_slice(), bres.as_slice()));
                }
                cur_blk = edge.to;
                cur_params = next_p;
            }
            CoreTerm::Branch(cond, te, fe) => {
                let cv = eval_opnd_cval(cond, cur_params.as_slice(), bres.as_slice());
                let chosen = match cv.as_bool() {
                    Option::Some(true) => te,
                    Option::Some(false) => fe,
                    Option::None => return (0u8, Option::None),
                };
                let mut next_p = Vec::<CVal>::with_capacity(chosen.args.len());
                for ai in 0usize..chosen.args.len() {
                    next_p.push(eval_opnd_cval(&chosen.args[ai], cur_params.as_slice(), bres.as_slice()));
                }
                cur_blk = chosen.to;
                cur_params = next_p;
            }
            CoreTerm::Return(rvs) => {
                if rvs.len() == 0usize {
                    return (0u8, Option::Some((CVal::Unknown, Option::None)));
                }
                let rv = eval_opnd_cval(&rvs[0usize], cur_params.as_slice(), bres.as_slice());
                let mut rgf1: Option<CVal> = Option::None;
                if let Opnd::Res(r) = &rvs[0usize] {
                    if (*r as usize) < res_ghost_f1.len() {
                        rgf1 = res_ghost_f1[*r as usize];
                    }
                }
                return (0u8, Option::Some((rv, rgf1)));
            }
            CoreTerm::Trap(tc) => {
                if tc.kind == TrapKind::Unreachable {
                    return (6u8, Option::None);
                }
                return (0u8, Option::None);
            }
            _ => return (0u8, Option::None),
        }
    }
    (0u8, Option::None)
}

/// Refutes buggy `Core₀` functions directly over `core_out.prog.funs` (`FunArena<CoreDX>`):
/// 1. Left-to-right `spec_wf` on `fun.spec.contract.pre` (e.g. `unguarded_index.wf`).
/// 2. Concrete trap counterexamples on non-`trap` functions (e.g. `naive_midpoint.overflow`,
///    `shl_limbs.overflow`).
/// 3. Concrete `ensures` counterexamples (including erased `ghost` struct fields via
///    `core_out.ghost_field_exprs`, e.g. `bad_countdown_div.ensures`).
pub fn refute_core_prog(core_out: &CoreElabOutput) -> Vec<CoreRefutation> with Alloc {
    let mut out = Vec::<CoreRefutation>::new();
    let nfuns = core_out.prog.funs.entries.len();
    for fi in 0usize..nfuns {
        let fid = core_out.prog.funs.entries[fi].0;
        let fun = &core_out.prog.funs.entries[fi].1;
        let Option::Some(ebi) = lookup_core_block_idx(fun, fun.entry) else { continue; };
        let entry_blk = &fun.blocks.entries[ebi].1;
        let arity = entry_blk.params.len();
        if arity > 5usize { continue; }
        let fname = leaf_fn_name_from_core(core_out, fid, fi);

        let mut param_samples = Vec::<Vec<CVal>>::with_capacity(arity);
        for pi in 0usize..arity {
            param_samples.push(concrete_samples_for_shape(fun, entry_blk.params[pi]));
        }

        // Bounded cartesian product (at most 64 concrete boundary tuples per function -> microseconds).
        let mut tuples = Vec::<Vec<CVal>>::new();
        tuples.push(Vec::new());
        for pi in 0usize..arity {
            let mut next_tuples = Vec::<Vec<CVal>>::new();
            let sps = &param_samples[pi];
            for ti in 0usize..tuples.len() {
                for si in 0usize..sps.len() {
                    if next_tuples.len() >= 64usize { break; }
                    let mut row = Vec::<CVal>::with_capacity(pi + 1usize);
                    for k in 0usize..tuples[ti].len() { row.push(tuples[ti][k]); }
                    row.push(sps[si]);
                    next_tuples.push(row);
                }
                if next_tuples.len() >= 64usize { break; }
            }
            tuples = next_tuples;
        }

        let mut fun_refuted = false;
        for ti in 0usize..tuples.len() {
            if fun_refuted { break; }
            let args = tuples[ti].as_slice();

            // 1. Check `fun.spec.contract.pre` left-to-right for `spec_wf` AND precondition satisfaction.
            let mut pre_ok = true;
            for ci in 0usize..fun.spec.contract.pre.len() {
                let (pv, wf_bad) = eval_core_expr_concrete(&fun.spec.contract.pre[ci].expr, args, CVal::Unknown, Option::None, true, 32u32);
                if wf_bad {
                    let mut anch = fname.clone();
                    anch.push_str(".wf");
                    let mut wf_sub = String::new();
                    let _ = find_first_wf_subexpr_str(core_out, fid, fun.entry, &fun.spec.contract.pre[ci].expr, &mut wf_sub, 16u32);
                    let mut lbl = String::new();
                    let has_lbl = match fun.spec.contract.pre[ci].name {
                        Option::Some(cn) => core_clause_label_name(core_out, fid, cn, &mut lbl),
                        Option::None => false,
                    };
                    if has_lbl || !wf_sub.is_empty() {
                        anch.push('(');
                        if has_lbl {
                            anch.push_str(lbl.as_str());
                            if !wf_sub.is_empty() {
                                anch.push_str(": ");
                            }
                        }
                        anch.push_str(wf_sub.as_str());
                        anch.push(')');
                    }
                    out.push(CoreRefutation {
                        anchor: anch,
                        detail: String::from_str("left-to-right spec_wf violated on concrete Core0 input"),
                    });
                    fun_refuted = true;
                    break;
                }
                match pv.as_bool() {
                    Option::Some(true) => {}
                    _ => { pre_ok = false; break; }
                }
            }
            if fun_refuted || !pre_ok { continue; }

            // 2. Execute `fun.blocks` concretely on this valid input!
            let mut trap_detail = String::new();
            let (trap_code, ret_opt) = run_core_fun_concrete(core_out, fid, fun, args, &mut trap_detail);
            if !fun.spec.contract.rows.has_trap && trap_code > 0u8 {
                let mut anch = fname.clone();
                anch.push('.');
                anch.push_str(trap_tag_str(trap_code));
                if !trap_detail.is_empty() {
                    anch.push('(');
                    anch.push_str(trap_detail.as_str());
                    anch.push(')');
                }
                out.push(CoreRefutation {
                    anchor: anch,
                    detail: String::from_str("concrete Core0 counterexample triggers runtime trap"),
                });
                fun_refuted = true;
                continue;
            }

            // 3. Evaluate `fun.spec.contract.post` (`ensures`) on concrete return values!
            if let Option::Some((ret_v, ghost_f1)) = ret_opt {
                for ci in 0usize..fun.spec.contract.post.len() {
                    let (ev, _) = eval_core_expr_concrete(&fun.spec.contract.post[ci].expr, args, ret_v, ghost_f1, false, 32u32);
                    if let Option::Some(false) = ev.as_bool() {
                        let mut anch = fname.clone();
                        anch.push_str(".ensures");
                        out.push(CoreRefutation {
                            anchor: anch,
                            detail: String::from_str("concrete Core0 counterexample violates ensures"),
                        });
                        fun_refuted = true;
                        break;
                    }
                }
            }
        }
    }
    out
}

// =====================================================================================================
// PART 2: Pure-Core₀ Machine-Safety CIC Prover & Per-Site `NoTrap` Citation Producer
// =====================================================================================================

#[derive(Copy, Eq)]
struct CoreBind {
    name: NameId,
    fv: FVarId,
    ty: TermId,
}

#[derive(Copy, Eq)]
struct CoreElemBound {
    list_term: TermId,
    h_elem_term: TermId,
    max_val: u64,
}

#[derive(Copy, Eq)]
struct CoreFieldVal {
    base_term: TermId,
    field_idx: u32,
    val_term: TermId,
    val_ty: TyIx,
}

#[derive(Copy, Eq)]
struct CoreBoolProp {
    val_term: TermId,
    has_true: bool,
    true_prop: TermId,
    has_false: bool,
    false_prop: TermId,
}

fn mk_core_bool_prop(val_term: TermId, true_prop: Option<TermId>, false_prop: Option<TermId>) -> CoreBoolProp {
    let (ht, tp) = match true_prop {
        Option::Some(t) => (true, t),
        Option::None => (false, TermId::from_raw(0u32)),
    };
    let (hf, fp) = match false_prop {
        Option::Some(t) => (true, t),
        Option::None => (false, TermId::from_raw(0u32)),
    };
    CoreBoolProp { val_term, has_true: ht, true_prop: tp, has_false: hf, false_prop: fp }
}

impl CoreBoolProp {
    fn true_opt(&self) -> Option<TermId> {
        if self.has_true { Option::Some(self.true_prop) } else { Option::None }
    }
    fn false_opt(&self) -> Option<TermId> {
        if self.has_false { Option::Some(self.false_prop) } else { Option::None }
    }
}

#[derive(Copy, Eq)]
struct CoreConstEq {
    term: TermId,
    val: u64,
    pf: TermId,
}

struct CoreEnv {
    st: ProofState,
    binds: Vec<CoreBind>,
    elem_bounds: Vec<CoreElemBound>,
    fields: Vec<CoreFieldVal>,
    bool_props: Vec<CoreBoolProp>,
    arr_lens: Vec<(TermId, u64)>,
    arr_elems: Vec<(TermId, u64, TermId)>,
    len_roots: Vec<(TermId, TermId, TermId)>,
    const_eqs: Vec<CoreConstEq>,
    sym_len_fn: Option<TermId>,
}

impl Drop for CoreEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreEnv { st, binds, elem_bounds, fields, bool_props, arr_lens, arr_elems, len_roots, const_eqs, sym_len_fn: _ } = self;
        let _ = (st, binds, elem_bounds, fields, bool_props, arr_lens, arr_elems, len_roots, const_eqs);
    }
}

impl CoreEnv {
    fn new() -> CoreEnv {
        CoreEnv {
            st: ProofState::new(Option::None),
            binds: Vec::new(),
            elem_bounds: Vec::new(),
            fields: Vec::new(),
            bool_props: Vec::new(),
            arr_lens: Vec::new(),
            arr_elems: Vec::new(),
            len_roots: Vec::new(),
            const_eqs: Vec::new(),
            sym_len_fn: Option::None,
        }
    }

    fn clone_env(&self) -> CoreEnv with Alloc {
        let mut bs = Vec::<CoreBind>::with_capacity(self.binds.len());
        for i in 0usize..self.binds.len() { bs.push(self.binds[i]); }
        let mut ebs = Vec::<CoreElemBound>::with_capacity(self.elem_bounds.len());
        for i in 0usize..self.elem_bounds.len() { ebs.push(self.elem_bounds[i]); }
        let mut fs = Vec::<CoreFieldVal>::with_capacity(self.fields.len());
        for i in 0usize..self.fields.len() { fs.push(self.fields[i]); }
        let mut bps = Vec::<CoreBoolProp>::with_capacity(self.bool_props.len());
        for i in 0usize..self.bool_props.len() { bps.push(self.bool_props[i]); }
        let mut als = Vec::<(TermId, u64)>::with_capacity(self.arr_lens.len());
        for i in 0usize..self.arr_lens.len() { als.push(self.arr_lens[i]); }
        let mut aes = Vec::<(TermId, u64, TermId)>::with_capacity(self.arr_elems.len());
        for i in 0usize..self.arr_elems.len() { aes.push(self.arr_elems[i]); }
        let mut lrs = Vec::<(TermId, TermId, TermId)>::with_capacity(self.len_roots.len());
        for i in 0usize..self.len_roots.len() { lrs.push(self.len_roots[i]); }
        let mut ces = Vec::<CoreConstEq>::with_capacity(self.const_eqs.len());
        for i in 0usize..self.const_eqs.len() { ces.push(self.const_eqs[i]); }
        CoreEnv {
            st: self.st.clone_state(),
            binds: bs,
            elem_bounds: ebs,
            fields: fs,
            bool_props: bps,
            arr_lens: als,
            arr_elems: aes,
            len_roots: lrs,
            const_eqs: ces,
            sym_len_fn: self.sym_len_fn,
        }
    }

    fn lookup_const_eq(&self, t: TermId, out_val: &mut u64, out_pf: &mut TermId) -> bool {
        let mut i = self.const_eqs.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.const_eqs[i].term == t {
                *out_val = self.const_eqs[i].val;
                *out_pf = self.const_eqs[i].pf;
                return true;
            }
        }
        false
    }

    /// Evaluates a `Nat` expression `t` to a concrete `(*out_val, *out_pf)` where
    /// `*out_pf : Eq Nat t (nat_lit *out_val)` using only `Eq.refl` and `Eq.ndrec`.
    fn eval_const_nat_pf(
        &self,
        ctx: &mut SpecElabCtx,
        t: TermId,
        fuel: u32,
        out_val: &mut u64,
        out_pf: &mut TermId,
    ) -> bool with Alloc
        decreases fuel
    {
        if fuel == 0u32 {
            return false;
        }
        if let Option::Some(k) = ctx.try_nat_lit(t) {
            *out_val = k;
            *out_pf = ctx.mk_eq_refl(ctx.base.nat_ty, ctx.arena.nat_lit(k));
            return true;
        }
        if self.lookup_const_eq(t, out_val, out_pf) {
            return true;
        }
        let (h, a) = ctx.unfold_app_head(t);
        if h == ctx.base.nat_add && a.len() == 2usize {
            let mut va: u64 = 0u64;
            let mut pfa: TermId = TermId(0u32);
            if !self.eval_const_nat_pf(ctx, a[0usize], fuel - 1u32, &mut va, &mut pfa) {
                return false;
            }
            let mut vb: u64 = 0u64;
            let mut pfb: TermId = TermId(0u32);
            if !self.eval_const_nat_pf(ctx, a[1usize], fuel - 1u32, &mut vb, &mut pfb) {
                return false;
            }
            if va > 18446744073709551615u64 - vb {
                return false;
            }
            let sum_v = va + vb;
            let ta = a[0usize];
            let tb = a[1usize];
            let lit_va = ctx.arena.nat_lit(va);
            let lit_vb = ctx.arena.nat_lit(vb);
            let lit_sum = ctx.arena.nat_lit(sum_v);
            let (fv1, tv1) = ctx.fresh_fvar();
            let mot1 = ctx.mk_lam_fv(
                ctx.base.nm_x,
                BinderInfo::Default,
                ctx.base.nat_ty,
                fv1,
                ctx.mk_eq(ctx.base.nat_ty, ctx.mk_app2(ctx.base.nat_add, ta, tb), ctx.mk_app2(ctx.base.nat_add, tv1, tb)),
            );
            let step1 = ctx.mk_app6(
                ctx.base.eq_ndrec_0_1,
                ctx.base.nat_ty,
                ta,
                mot1,
                ctx.mk_eq_refl(ctx.base.nat_ty, ctx.mk_app2(ctx.base.nat_add, ta, tb)),
                lit_va,
                pfa,
            );
            let (fv2, tv2) = ctx.fresh_fvar();
            let mot2 = ctx.mk_lam_fv(
                ctx.base.nm_x,
                BinderInfo::Default,
                ctx.base.nat_ty,
                fv2,
                ctx.mk_eq(ctx.base.nat_ty, ctx.mk_app2(ctx.base.nat_add, ta, tb), ctx.mk_app2(ctx.base.nat_add, lit_va, tv2)),
            );
            let step2 = ctx.mk_app6(
                ctx.base.eq_ndrec_0_1,
                ctx.base.nat_ty,
                tb,
                mot2,
                step1,
                lit_vb,
                pfb,
            );
            let pf_def = ctx.mk_eq_refl(ctx.base.nat_ty, lit_sum);
            let pf_all = ctx.mk_app6(
                ctx.base.eq_trans_1,
                ctx.base.nat_ty,
                ctx.mk_app2(ctx.base.nat_add, ta, tb),
                ctx.mk_app2(ctx.base.nat_add, lit_va, lit_vb),
                lit_sum,
                step2,
                pf_def,
            );
            *out_val = sum_v;
            *out_pf = pf_all;
            return true;
        }
        false
    }

    fn lookup_len_root(&self, t: TermId) -> Option<(TermId, TermId)> {
        let mut i = self.len_roots.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.len_roots[i].0 == t {
                return Option::Some((self.len_roots[i].1, self.len_roots[i].2));
            }
        }
        Option::None
    }

    /// Assumes `len(new_t) == len(old_t)` AND chains via `Eq.trans` directly to `old_t`'s root length
    /// so nested loops/updates always remain a 1-hop equality in `self.st`!
    fn assume_same_len(&mut self, ctx: &mut SpecElabCtx, new_t: TermId, old_t: TermId) with Alloc + div {
        if let Option::Some(k) = self.lookup_arr_len(old_t) {
            if self.lookup_arr_len(new_t).is_none() {
                self.arr_lens.push((new_t, k));
            }
            return;
        }
        let old_l = self.list_len_term(ctx, old_t);
        let new_l = self.list_len_term(ctx, new_t);
        if new_l == old_l {
            return;
        }
        let h_step = self.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, new_l, old_l));
        if let Option::Some((root_l, pf_old_root)) = self.lookup_len_root(old_t) {
            let pf_trans = ctx.mk_app6(ctx.base.eq_trans_1, ctx.base.nat_ty, new_l, old_l, root_l, h_step, pf_old_root);
            let eq_root = ctx.mk_eq(ctx.base.nat_ty, new_l, root_l);
            ctx.assume_hyp(&mut self.st, pf_trans, eq_root, 4u32);
            let pf_symm = ctx.mk_app4(ctx.base.eq_symm_1, ctx.base.nat_ty, new_l, root_l, pf_trans);
            let eq_rev = ctx.mk_eq(ctx.base.nat_ty, root_l, new_l);
            ctx.assume_hyp(&mut self.st, pf_symm, eq_rev, 4u32);
            let (fv_m, tv_m) = ctx.fresh_fvar();
            let motive = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ctx.base.nat_ty, fv_m, ctx.mk_app2(ctx.base.nat_le, root_l, tv_m));
            let pf_le = ctx.mk_app6(ctx.base.eq_ndrec_0_1, ctx.base.nat_ty, root_l, motive, ctx.arena.app(ctx.base.nat_le_refl, root_l), new_l, pf_symm);
            ctx.assume_hyp(&mut self.st, pf_le, ctx.mk_app2(ctx.base.nat_le, root_l, new_l), 4u32);
            self.len_roots.push((new_t, root_l, pf_trans));
        } else {
            self.len_roots.push((new_t, old_l, h_step));
        }
        let n_fs = self.fields.len();
        for fi in 0usize..n_fs {
            let fv = self.fields[fi];
            if fv.base_term == old_t {
                let nf = self.fresh_var(ctx, ctx.base.nat_ty);
                self.fields.push(CoreFieldVal { base_term: new_t, field_idx: fv.field_idx, val_term: nf, val_ty: fv.val_ty });
                let nfl = self.list_len_term(ctx, nf);
                let ofl = self.list_len_term(ctx, fv.val_term);
                let _ = self.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, nfl, ofl));
            }
        }
    }

    fn ensure_sym_len_fn(&mut self, ctx: &mut SpecElabCtx) -> TermId with Alloc {
        if let Option::Some(f) = self.sym_len_fn {
            return f;
        }
        let fn_ty = ctx.mk_arrow(ctx.base.nat_ty, ctx.base.nat_ty);
        let f = self.fresh_var(ctx, fn_ty);
        self.sym_len_fn = Option::Some(f);
        f
    }

    fn is_bool_term(&self, ctx: &SpecElabCtx, t: TermId) -> bool {
        if t == ctx.base.bool_true || t == ctx.base.bool_false {
            return true;
        }
        if let TermNode::FVar(fv) = ctx.arena.term_node(t) {
            for i in 0usize..self.binds.len() {
                if self.binds[i].fv == fv {
                    return self.binds[i].ty == ctx.base.bool_ty;
                }
            }
        }
        false
    }

    fn is_list_term(&self, ctx: &mut SpecElabCtx, t: TermId) -> bool with Alloc {
        ctx.ensure_list_helpers();
        let list_ty = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
        if let TermNode::FVar(fv) = ctx.arena.term_node(t) {
            for i in 0usize..self.binds.len() {
                if self.binds[i].fv == fv {
                    return self.binds[i].ty == list_ty;
                }
            }
        }
        false
    }

    fn assume_prop(&mut self, ctx: &mut SpecElabCtx, prop_t: TermId) -> TermId with Alloc + div {
        let (fh, ht) = ctx.fresh_fvar();
        self.binds.push(CoreBind { name: ctx.base.nm_h, fv: fh, ty: prop_t });
        ctx.assume_hyp(&mut self.st, ht, prop_t, 6u32);
        // Record `len(x) = rhs` in `len_roots` so downstream `assume_same_len` loops chain to `rhs` in 1 hop!
        let (ph, pa) = ctx.unfold_app_head(prop_t);
        if let TermNode::Const { name, .. } = ctx.arena.term_node(ph) {
            if name == ctx.base.nm_eq && pa.len() == 3usize && pa[0usize] == ctx.base.nat_ty {
                let (lh, la) = ctx.unfold_app_head(pa[1usize]);
                if lh == ctx.helpers.list_len_def && la.len() == 2usize {
                    self.len_roots.push((la[1usize], pa[2usize], ht));
                    let pf_symm = ctx.mk_app4(ctx.base.eq_symm_1, ctx.base.nat_ty, pa[1usize], pa[2usize], ht);
                    let eq_rev = ctx.mk_eq(ctx.base.nat_ty, pa[2usize], pa[1usize]);
                    ctx.assume_hyp(&mut self.st, pf_symm, eq_rev, 4u32);
                    let (fv_m, tv_m) = ctx.fresh_fvar();
                    let motive = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ctx.base.nat_ty, fv_m, ctx.mk_app2(ctx.base.nat_le, pa[2usize], tv_m));
                    let pf_le = ctx.mk_app6(ctx.base.eq_ndrec_0_1, ctx.base.nat_ty, pa[2usize], motive, ctx.arena.app(ctx.base.nat_le_refl, pa[2usize]), pa[1usize], pf_symm);
                    ctx.assume_hyp(&mut self.st, pf_le, ctx.mk_app2(ctx.base.nat_le, pa[2usize], pa[1usize]), 4u32);
                }
                if let TermNode::FVar(_) = ctx.arena.term_node(pa[1usize]) {
                    let mut ev_val: u64 = 0u64;
                    let mut pf_rhs: TermId = TermId(0u32);
                    if self.eval_const_nat_pf(ctx, pa[2usize], 8u32, &mut ev_val, &mut pf_rhs) {
                        let lit_v = ctx.arena.nat_lit(ev_val);
                        let pf_eq = if pa[2usize] == lit_v {
                            ht
                        } else {
                            let p = ctx.mk_app6(ctx.base.eq_trans_1, ctx.base.nat_ty, pa[1usize], pa[2usize], lit_v, ht, pf_rhs);
                            ctx.assume_hyp(&mut self.st, p, ctx.mk_eq(ctx.base.nat_ty, pa[1usize], lit_v), 4u32);
                            p
                        };
                        self.const_eqs.push(CoreConstEq { term: pa[1usize], val: ev_val, pf: pf_eq });
                    }
                }
            }
        }
        // Sound forward modus ponens for non-dependent implications (`A -> B`) in `self.st.hyps`:
        // when `prop_t` matches `A`, derive `h_imp ht : B` and assume its conjuncts.
        let mut queue = Vec::<(TermId, TermId)>::new();
        queue.push((ht, prop_t));
        let mut qi: usize = 0usize;
        while qi < queue.len() && qi < 16usize {
            let (cur_pf, cur_p) = queue[qi];
            qi += 1usize;
            let hlen = self.st.hyps.len();
            for hi in 0usize..hlen {
                let h = self.st.hyps[hi];
                if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(h.prop_term) {
                    if dom == cur_p && !ctx.arena.has_bvar(body) {
                        let mp_pf = ctx.arena.app(h.proof_term, cur_pf);
                        ctx.assume_hyp(&mut self.st, mp_pf, body, 6u32);
                        queue.push((mp_pf, body));
                    }
                }
            }
        }
        ht
    }

    fn fresh_var(&mut self, ctx: &mut SpecElabCtx, ty: TermId) -> TermId with Alloc {
        let (fv, ft) = ctx.fresh_fvar();
        self.binds.push(CoreBind { name: ctx.base.nm_x, fv, ty });
        self.st.vars.push(VarBind { fvar: fv, term: ft, ty });
        ft
    }

    fn assume_word_range(&mut self, ctx: &mut SpecElabCtx, t: TermId, w: W) with Alloc + div {
        if ctx.try_nat_lit(t).is_none() {
            let max_v = width_max_u64(w);
            let p = ctx.mk_app2(ctx.base.nat_le, t, ctx.arena.nat_lit(max_v));
            let _ = self.assume_prop(ctx, p);
        }
    }

    fn lookup_arr_len(&self, t: TermId) -> Option<u64> {
        let mut i = self.arr_lens.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.arr_lens[i].0 == t {
                return Option::Some(self.arr_lens[i].1);
            }
        }
        Option::None
    }

    fn list_len_term(&mut self, ctx: &mut SpecElabCtx, list_t: TermId) -> TermId with Alloc {
        if let Option::Some(n) = self.lookup_arr_len(list_t) {
            return ctx.arena.nat_lit(n);
        }
        if self.is_list_term(ctx, list_t) {
            ctx.ensure_list_helpers();
            ctx.mk_app2(ctx.helpers.list_len_def, ctx.base.nat_ty, list_t)
        } else {
            let f = self.ensure_sym_len_fn(ctx);
            ctx.arena.app(f, list_t)
        }
    }

    fn assume_list_meta(&mut self, ctx: &mut SpecElabCtx, list_t: TermId, elem_w_opt: Option<W>, arr_len: Option<u64>) with Alloc + div {
        ctx.ensure_list_helpers();
        let len_t = ctx.mk_app2(ctx.helpers.list_len_def, ctx.base.nat_ty, list_t);
        if let Option::Some(n) = arr_len {
            self.arr_lens.push((list_t, n));
            let eq_p = ctx.mk_eq(ctx.base.nat_ty, len_t, ctx.arena.nat_lit(n));
            let _ = self.assume_prop(ctx, eq_p);
        } else {
            let le_p = ctx.mk_app2(ctx.base.nat_le, len_t, ctx.arena.nat_lit(18446744073709551615u64));
            let _ = self.assume_prop(ctx, le_p);
        }
        if let Option::Some(ew) = elem_w_opt {
            let max_v = width_max_u64(ew);
            let mut has_it = false;
            for i in 0usize..self.elem_bounds.len() {
                if self.elem_bounds[i].list_term == list_t {
                    has_it = true;
                    break;
                }
            }
            if !has_it {
                let (fk, kt) = ctx.fresh_fvar();
                let get_k = ctx.mk_app4(ctx.helpers.list_get_def, ctx.base.nat_ty, list_t, kt, ctx.arena.nat_lit(0u64));
                let body = ctx.mk_app2(ctx.base.nat_le, get_k, ctx.arena.nat_lit(max_v));
                let all_p = ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, ctx.base.nat_ty, fk, body);
                let h_el = self.assume_prop(ctx, all_p);
                self.elem_bounds.push(CoreElemBound { list_term: list_t, h_elem_term: h_el, max_val: max_v });
            }
        }
    }

    fn fresh_for_core_scalar(&mut self, ctx: &mut SpecElabCtx, fun: &FunArena<CoreDX>, ty: TyIx) -> TermId with Alloc + div {
        match fun.spec.types.get(ty.index() as usize) {
            Option::Some(TyShape::Word(w)) => {
                let t = self.fresh_var(ctx, ctx.base.nat_ty);
                self.assume_word_range(ctx, t, *w);
                t
            }
            Option::Some(TyShape::Slice(el)) => {
                ctx.ensure_list_helpers();
                let list_ty = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
                let t = self.fresh_var(ctx, list_ty);
                let ew = match fun.spec.types.get(el.index() as usize) {
                    Option::Some(TyShape::Word(w)) => Option::Some(*w),
                    _ => Option::None,
                };
                self.assume_list_meta(ctx, t, ew, Option::None);
                t
            }
            Option::Some(TyShape::Arr(el, n)) => {
                ctx.ensure_list_helpers();
                let list_ty = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
                let t = self.fresh_var(ctx, list_ty);
                let ew = match fun.spec.types.get(el.index() as usize) {
                    Option::Some(TyShape::Word(w)) => Option::Some(*w),
                    _ => Option::None,
                };
                self.assume_list_meta(ctx, t, ew, Option::Some(*n));
                t
            }
            Option::Some(TyShape::Bool) => self.fresh_var(ctx, ctx.base.bool_ty),
            _ => self.fresh_var(ctx, ctx.base.nat_ty),
        }
    }

    fn fresh_for_core_ty(&mut self, ctx: &mut SpecElabCtx, fun: &FunArena<CoreDX>, ty: TyIx) -> TermId with Alloc + div {
        if let Option::Some(TyShape::Agg(fs)) = fun.spec.types.get(ty.index() as usize) {
            let t = self.fresh_var(ctx, ctx.base.nat_ty);
            if fs.len() <= 8usize {
                for fi in 0usize..fs.len() {
                    let Option::Some(fty_ref) = fs.get(fi) else { continue; };
                    let fty = *fty_ref;
                    let ft = self.fresh_for_core_scalar(ctx, fun, fty);
                    self.fields.push(CoreFieldVal {
                        base_term: t,
                        field_idx: u32::truncate(fi),
                        val_term: ft,
                        val_ty: fty,
                    });
                }
            }
            t
        } else {
            self.fresh_for_core_scalar(ctx, fun, ty)
        }
    }

    fn lookup_bool_prop(&self, t: TermId) -> Option<CoreBoolProp> {
        let mut i = self.bool_props.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.bool_props[i].val_term == t {
                return Option::Some(self.bool_props[i]);
            }
        }
        Option::None
    }

    fn lookup_field(&self, base_t: TermId, fidx: u32) -> Option<(TermId, TyIx)> {
        let mut i = self.fields.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.fields[i].base_term == base_t && self.fields[i].field_idx == fidx {
                return Option::Some((self.fields[i].val_term, self.fields[i].val_ty));
            }
        }
        Option::None
    }

    fn get_or_fresh_field(&mut self, ctx: &mut SpecElabCtx, fun: &FunArena<CoreDX>, base_t: TermId, base_ty: TyIx, fidx: u32, out_ty: TyIx) -> TermId with Alloc + div {
        if let Option::Some((vt, _)) = self.lookup_field(base_t, fidx) {
            return vt;
        }
        let fty = match fun.spec.types.get(base_ty.index() as usize) {
            Option::Some(TyShape::Agg(fs)) => match fs.get(fidx as usize) {
                Option::Some(ft) => *ft,
                Option::None => out_ty,
            },
            _ => out_ty,
        };
        let ft = self.fresh_for_core_ty(ctx, fun, fty);
        self.fields.push(CoreFieldVal { base_term: base_t, field_idx: fidx, val_term: ft, val_ty: fty });
        ft
    }
}

fn core_ty_word(fun: &FunArena<CoreDX>, ty: TyIx) -> Option<W> {
    match fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Word(w)) => Option::Some(*w),
        _ => Option::None,
    }
}

fn core_opnd_term(
    ctx: &mut SpecElabCtx,
    opnd: &Opnd<CoreDX>,
    p_terms: &[TermId],
    r_terms: &[TermId],
) -> TermId with Alloc {
    match opnd {
        Opnd::Param(k) => {
            let ki = *k as usize;
            if ki < p_terms.len() { p_terms[ki] } else { ctx.arena.nat_lit(0u64) }
        }
        Opnd::Res(r) => {
            let ri = *r as usize;
            if ri < r_terms.len() { r_terms[ri] } else { ctx.arena.nat_lit(0u64) }
        }
        Opnd::Lit(Val::Word(_, n)) | Opnd::Lit(Val::Ptr(n)) => ctx.arena.nat_lit(*n),
        Opnd::Lit(Val::Bool(b)) => if *b { ctx.base.bool_true } else { ctx.base.bool_false },
        Opnd::Lit(_) => ctx.base.unit_val,
    }
}

fn core_opnd_ty(
    blk: &Block<CoreDX>,
    opnd: &Opnd<CoreDX>,
) -> TyIx {
    match opnd {
        Opnd::Param(k) => {
            let ki = *k as usize;
            if ki < blk.params.len() { blk.params[ki] } else { TyIx::new(0u32) }
        }
        Opnd::Res(r) => {
            let ri = *r as usize;
            let mut cursor: usize = 0usize;
            for ii in 0usize..blk.body.len() {
                let n = blk.body[ii].1.len();
                if ri < cursor + n {
                    return blk.body[ii].1[ri - cursor];
                }
                cursor += n;
            }
            TyIx::new(0u32)
        }
        _ => TyIx::new(0u32),
    }
}

/// Shared lowering for binary arithmetic, ordering, and power-of-two bitmask `SpecOp`s.
fn apply_core_bin_spec_op(
    ctx: &mut SpecElabCtx,
    op: SpecOp,
    a: TermId,
    b: TermId,
    expect_prop: bool,
) -> Option<TermId> with Alloc {
    match op {
        SpecOp::IntAdd => Option::Some(ctx.mk_app2(ctx.base.nat_add, a, b)),
        SpecOp::IntSub => Option::Some(ctx.mk_app2(ctx.base.nat_sub, a, b)),
        SpecOp::IntMul => Option::Some(ctx.mk_app2(ctx.base.nat_mul, a, b)),
        SpecOp::IntTDiv | SpecOp::IntEDiv => Option::Some(ctx.mk_app2(ctx.base.nat_div, a, b)),
        SpecOp::IntTMod | SpecOp::IntEMod => Option::Some(ctx.mk_app2(ctx.base.nat_mod, a, b)),
        SpecOp::Lt => {
            if expect_prop {
                Option::Some(ctx.mk_app2(ctx.base.nat_lt, a, b))
            } else {
                Option::Some(ctx.mk_app2(ctx.base.nat_ble, ctx.arena.app(ctx.base.nat_succ, a), b))
            }
        }
        SpecOp::Le => {
            if expect_prop {
                Option::Some(ctx.mk_app2(ctx.base.nat_le, a, b))
            } else {
                Option::Some(ctx.mk_app2(ctx.base.nat_ble, a, b))
            }
        }
        SpecOp::WordOp(CoreOp::Wrap(Bin::And, _, _)) => {
            if let Option::Some(mask) = ctx.try_nat_lit(b) {
                if mask < 0xffff_ffff_ffff_ffffu64 && ((mask + 1u64) & mask) == 0u64 {
                    return Option::Some(ctx.mk_app2(ctx.base.nat_mod, a, ctx.arena.nat_lit(mask + 1u64)));
                }
            }
            Option::None
        }
        SpecOp::WordOp(CoreOp::Wrap(_, _, PrimKey::ArithWrap(_, Sg::S, _))) => Option::None,
        SpecOp::WordOp(CoreOp::Wrap(Bin::Add, w, _)) => {
            let m = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(width_bits_u64(w)));
            Option::Some(ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_add, a, b), m))
        }
        SpecOp::WordOp(CoreOp::Wrap(Bin::Sub, w, _)) => {
            let m = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(width_bits_u64(w)));
            Option::Some(ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_sub, ctx.mk_app2(ctx.base.nat_add, a, m), b), m))
        }
        SpecOp::WordOp(CoreOp::Wrap(Bin::Mul, w, _)) => {
            let m = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(width_bits_u64(w)));
            Option::Some(ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_mul, a, b), m))
        }
        SpecOp::WordOp(CoreOp::Wrap(Bin::Shl, w, _)) => {
            let m = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(width_bits_u64(w)));
            let p2 = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b);
            Option::Some(ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_mul, a, p2), m))
        }
        SpecOp::WordOp(CoreOp::Wrap(Bin::Shr, _, _)) => {
            let p2 = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b);
            Option::Some(ctx.mk_app2(ctx.base.nat_div, a, p2))
        }
        _ => Option::None,
    }
}

/// Lowers a `CoreExpr` (`requires`, `invariant`, callee `pre`) into a CIC `TermId` over `env` and
/// parameter bindings `p_terms` (and `p_tys`), returning `Option::None` if any sub-expression is
/// not expressible in the Nat/List safety fragment (so callers fail closed on unexpressible obligations).
fn lower_core_expr_to_cic(
    ctx: &mut SpecElabCtx,
    core_out: &CoreElabOutput,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    p_terms: &[TermId],
    p_tys: &[TyIx],
    ret_term: Option<TermId>,
    expr: &CoreExpr,
    expect_prop: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return Option::None;
    }
    let next = fuel - 1u32;
    match expr {
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, n))) | CoreExpr::Val(CoreOpnd::Lit(Val::Ptr(n))) => {
            Option::Some(ctx.arena.nat_lit(*n))
        }
        CoreExpr::Val(CoreOpnd::Lit(Val::Bool(b))) => {
            if expect_prop {
                Option::Some(if *b { ctx.base.true_ty } else { ctx.base.false_ty })
            } else {
                Option::Some(if *b { ctx.base.bool_true } else { ctx.base.bool_false })
            }
        }
        CoreExpr::Val(CoreOpnd::Lit(_)) => Option::Some(ctx.base.unit_val),
        CoreExpr::Val(CoreOpnd::Param(k)) | CoreExpr::Old(k) => {
            let ki = *k as usize;
            if ki >= p_terms.len() {
                return Option::None;
            }
            let t = p_terms[ki];
            if !expect_prop {
                return Option::Some(t);
            }
            match env.lookup_bool_prop(t) {
                Option::Some(bp) => match bp.true_opt() {
                    Option::Some(p) => Option::Some(p),
                    Option::None => Option::Some(ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true)),
                },
                Option::None => Option::Some(ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true)),
            }
        }
        CoreExpr::Val(CoreOpnd::Res(_)) => Option::None,
        CoreExpr::Result(_) => ret_term,
        CoreExpr::Call(ext, args) => {
            let ext_name = resolve_ext_spec_name(core_out, ext.raw());
            if ext_name.is_empty() {
                return Option::None;
            }
            let cand_nid = ctx.unit_child_name(ext_name.as_str());
            if !ctx.def_by_cic_name.contains_key(&cand_nid.index()) {
                return Option::None;
            }
            let mut cur = ctx.arena.const_term(cand_nid, &[]);
            for ai in 0usize..args.len() {
                let at = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[ai], false, next)?;
                cur = ctx.arena.app(cur, at);
            }
            Option::Some(cur)
        }
        CoreExpr::Op(op, args) => match op {
            SpecOp::IntAdd
            | SpecOp::IntSub
            | SpecOp::IntMul
            | SpecOp::IntTDiv
            | SpecOp::IntEDiv
            | SpecOp::IntTMod
            | SpecOp::IntEMod
            | SpecOp::Lt
            | SpecOp::Le
            | SpecOp::WordOp(CoreOp::Wrap(Bin::And, _, _)) => {
                if args.len() < 2usize {
                    return Option::None;
                }
                let a = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], false, next)?;
                let b = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[1usize], false, next)?;
                apply_core_bin_spec_op(ctx, *op, a, b, true)
            }
            SpecOp::Eq | SpecOp::Ne => {
                if args.len() < 2usize {
                    return Option::None;
                }
                let a = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], false, next)?;
                let b = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[1usize], false, next)?;
                let ab = env.is_bool_term(ctx, a);
                let bb = env.is_bool_term(ctx, b);
                let al = env.is_list_term(ctx, a);
                let bl = env.is_list_term(ctx, b);
                let eq_ty = if ab && bb {
                    ctx.base.bool_ty
                } else if ab || bb {
                    if (ab && ctx.try_nat_lit(b).is_some()) || (bb && ctx.try_nat_lit(a).is_some()) {
                        return Option::None;
                    }
                    ctx.base.bool_ty
                } else if al && bl {
                    ctx.ensure_list_helpers();
                    ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty)
                } else if al || bl {
                    return Option::None;
                } else {
                    ctx.base.nat_ty
                };
                let eq_t = ctx.mk_eq(eq_ty, a, b);
                Option::Some(if *op == SpecOp::Eq { eq_t } else { ctx.arena.app(ctx.base.not_c, eq_t) })
            }
            SpecOp::And | SpecOp::Or | SpecOp::Implies => {
                if args.len() < 2usize {
                    return Option::None;
                }
                let a = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], true, next)?;
                let b = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[1usize], true, next)?;
                match op {
                    SpecOp::And => Option::Some(ctx.mk_app2(ctx.base.and_c, a, b)),
                    SpecOp::Or => Option::Some(ctx.mk_app2(ctx.base.or_c, a, b)),
                    _ => Option::Some(ctx.mk_arrow(a, b)),
                }
            }
            SpecOp::Not => {
                if args.is_empty() {
                    return Option::None;
                }
                let a = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], true, next)?;
                Option::Some(ctx.arena.app(ctx.base.not_c, a))
            }
            SpecOp::WordOp(CoreOp::Len) => {
                if args.is_empty() {
                    return Option::None;
                }
                let bt = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], false, next)?;
                Option::Some(env.list_len_term(ctx, bt))
            }
            SpecOp::WordOp(CoreOp::Index) => {
                if args.len() < 2usize {
                    return Option::None;
                }
                let bt = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], false, next)?;
                let it = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[1usize], false, next)?;
                if !env.is_list_term(ctx, bt) {
                    return Option::None;
                }
                ctx.ensure_list_helpers();
                Option::Some(ctx.mk_app4(ctx.helpers.list_get_def, ctx.base.nat_ty, bt, it, ctx.arena.nat_lit(0u64)))
            }
            SpecOp::WordOp(CoreOp::Get(fidx)) => {
                if args.is_empty() {
                    return Option::None;
                }
                let bt = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], false, next)?;
                let bty = match &args[0usize] {
                    CoreExpr::Val(CoreOpnd::Param(k)) => {
                        if (*k as usize) < p_tys.len() { p_tys[*k as usize] } else { TyIx::new(0u32) }
                    }
                    _ => TyIx::new(0u32),
                };
                Option::Some(env.get_or_fresh_field(ctx, fun, bt, bty, *fidx, TyIx::new(0u32)))
            }
            _ => Option::None,
        },
    }
}

fn unfold_abbrev_head_once_cs(ctx: &mut SpecElabCtx, t: TermId) -> TermId with Alloc {
    let head = ctx.app_head(t);
    if let TermNode::Const { name, .. } = ctx.arena.term_node(head) {
        if let Option::Some(def_val) = ctx.abbrev_by_cic_name.get(&name.index()) {
            let mut cur = *def_val;
            if head != t {
                let (_, args) = ctx.unfold_app_head(t);
                for ai in 0usize..args.len() {
                    match ctx.arena.term_node(cur) {
                        TermNode::Lam { body, .. } => {
                            cur = match term::debruijn::instantiate1(&mut ctx.arena, body, args[ai]) {
                                Result::Ok(r) => r,
                                Result::Err(_) => ctx.arena.app(cur, args[ai]),
                            };
                        }
                        _ => cur = ctx.arena.app(cur, args[ai]),
                    }
                }
            }
            return cur;
        }
    }
    t
}

fn collect_conjuncts_cs(ctx: &SpecElabCtx, p: TermId, out: &mut Vec<TermId>, limit: u32) with Alloc
    decreases limit
{
    if limit == 0u32 {
        out.push(p);
        return;
    }
    let (h, a) = ctx.unfold_app_head(p);
    if let TermNode::Const { name, .. } = ctx.arena.term_node(h) {
        if name == ctx.base.nm_and && a.len() == 2usize {
            collect_conjuncts_cs(ctx, a[0usize], out, limit - 1u32);
            collect_conjuncts_cs(ctx, a[1usize], out, limit - 1u32);
            return;
        }
    }
    out.push(p);
}

fn collect_term_fvars(
    arena: &TermArena,
    root: TermId,
    visited: &mut HashMap<u32, bool>,
    used_fvs: &mut HashMap<u32, bool>,
) with Alloc + div {
    if !arena.has_fvar(root) {
        return;
    }
    let mut stack = Vec::<TermId>::new();
    stack.push(root);
    while stack.len() > 0usize {
        let Option::Some(cur) = stack.pop() else { break; };
        if !arena.has_fvar(cur) {
            continue;
        }
        let cid = cur.index();
        if visited.contains_key(&cid) {
            continue;
        }
        let _ = visited.insert(cid, true);
        match arena.term_node(cur) {
            TermNode::FVar(fv) => {
                let _ = used_fvs.insert(fv.index(), true);
            }
            TermNode::App { fun, arg } => {
                stack.push(fun);
                stack.push(arg);
            }
            TermNode::Lam { dom, body, .. } | TermNode::ForallE { dom, body, .. } => {
                stack.push(dom);
                stack.push(body);
            }
            TermNode::LetE { ty, val, body } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            TermNode::Proj { expr, .. } => {
                stack.push(expr);
            }
            _ => {}
        }
    }
}

fn prove_and_emit_core_site(
    ctx: &mut SpecElabCtx,
    fid: FunId,
    fn_name: &str,
    kind_tag: &str,
    sid_opt: Option<u32>,
    site_seq: &mut u64,
    env: &mut CoreEnv,
    goal: TermId,
    site_hashes: &mut Vec<(FunId, u32, DeclHash)>,
) -> Result<(), SpecElabErr> with Alloc + div {
    // Cone-of-influence slicing (`compiler/model/slice.tl`) when hypothesis context is large.
    let mut pf_res: Result<TermId, String> = Result::Err(String::new());
    let mut used_slice = false;
    if env.st.hyps.len() > 8usize && env.binds.len() > 0usize {
        let mut rvars: Vec<VarRef> = Vec::with_capacity(env.binds.len());
        for bi in 0usize..env.binds.len() {
            rvars.push(VarRef::RegionParam(env.binds[bi].fv.index()));
        }
        let vtab = RegionVarTable { region_id: 0u32, vars: rvars };
        let tgt_mask = handle {
            collect_term_var_mask(&ctx.arena, &vtab, goal)
        } with {
            Steps::tick(_n) => { resume }
        };
        if !tgt_mask.is_empty() {
            let nhyps = env.st.hyps.len();
            let mut cdeps: Vec<ConjunctVarDeps> = Vec::with_capacity(nhyps);
            let mut active: Vec<u32> = Vec::with_capacity(nhyps);
            for hi in 0usize..nhyps {
                let hm = handle {
                    collect_term_var_mask(&ctx.arena, &vtab, env.st.hyps[hi].prop_term)
                } with {
                    Steps::tick(_n) => { resume }
                };
                let ig = hm.is_empty();
                cdeps.push(ConjunctVarDeps { conjunct_id: u32::truncate(hi), vars: hm, is_ground: ig });
                active.push(u32::truncate(hi));
            }
            let sliced = handle {
                slice_obligation_site(&vtab, cdeps.as_slice(), active.as_slice(), &tgt_mask)
            } with {
                Steps::tick(_n) => { resume }
            };
            if sliced.kept_conjuncts.len() < nhyps {
                let mut sub_st = ProofState::new(Option::None);
                for vi in 0usize..env.st.vars.len() {
                    sub_st.vars.push(env.st.vars[vi].copy());
                }
                for ki in 0usize..sliced.kept_conjuncts.len() {
                    let hidx = sliced.kept_conjuncts[ki] as usize;
                    if hidx < nhyps {
                        sub_st.hyps.push(env.st.hyps[hidx].copy());
                    }
                }
                for hi in 0usize..nhyps {
                    if cdeps[hi].is_ground {
                        sub_st.hyps.push(env.st.hyps[hi].copy());
                    }
                }
                let sres = prove_core_goal_conj(ctx, &mut sub_st, goal, 6u32);
                if sres.is_ok() {
                    pf_res = sres;
                    used_slice = true;
                }
            }
        }
    }
    if !used_slice {
        pf_res = prove_core_goal_conj(ctx, &mut env.st, goal, 6u32);
    }
    let pf = match pf_res {
        Result::Ok(p) => p,
        Result::Err(reason) => {
            let mut nm = String::from_str(fn_name);
            nm.push_str("_safe_");
            nm.push_str(kind_tag);
            nm.push('_');
            let seq_n = match sid_opt { Option::Some(s) => s as u64, Option::None => *site_seq };
            push_u64_dec_cs(&mut nm, seq_n);
            return Result::Err(SpecElabErr::ProofFailed { law_name: nm, detail: reason });
        }
    };
    let (full_ty, full_pf) = close_env_binds_cs(ctx, env, goal, pf);
    let mut thm_nm_s = String::from_str(fn_name);
    thm_nm_s.push_str("_safe_");
    thm_nm_s.push_str(kind_tag);
    thm_nm_s.push('_');
    push_u64_dec_cs(&mut thm_nm_s, *site_seq);
    *site_seq += 1u64;
    let thm_nid = ctx.unit_child_name(thm_nm_s.as_str());
    ctx.record_thm(thm_nid, Vec::new(), full_ty, full_pf, false);
    ctx.safety_obs_proved += 1usize;
    if let Option::Some(sid) = sid_opt {
        let dh = compute_site_decl_hash(fid, sid, thm_nid, full_ty, full_pf);
        // Record per-(fid, sid) hash once (first or latest; every site theorem is kernel-admitted).
        let mut found = false;
        for i in 0usize..site_hashes.len() {
            if site_hashes[i].0 == fid && site_hashes[i].1 == sid {
                found = true;
                break;
            }
        }
        if !found {
            site_hashes.push((fid, sid, dh));
        }
    }
    Result::Ok(())
}

fn close_env_binds_cs(ctx: &mut SpecElabCtx, env: &CoreEnv, goal: TermId, pf: TermId) -> (TermId, TermId) with Alloc + div {
    let mut full_ty = goal;
    let mut full_pf = pf;
    let mut vis = HashMap::<u32, bool>::new();
    let mut used_fvs = HashMap::<u32, bool>::new();
    collect_term_fvars(&ctx.arena, full_ty, &mut vis, &mut used_fvs);
    collect_term_fvars(&ctx.arena, full_pf, &mut vis, &mut used_fvs);
    let mut bi = env.binds.len();
    while bi > 0usize decreases bi {
        bi -= 1usize;
        let b = env.binds[bi];
        if used_fvs.contains_key(&b.fv.index()) {
            collect_term_fvars(&ctx.arena, b.ty, &mut vis, &mut used_fvs);
            full_ty = ctx.mk_forall_fv(b.name, BinderInfo::Default, b.ty, b.fv, full_ty);
            full_pf = ctx.mk_lam_fv(b.name, BinderInfo::Default, b.ty, b.fv, full_pf);
        }
    }
    (full_ty, full_pf)
}

fn try_rewrite_goal_with_eq_hyp(
    ctx: &mut SpecElabCtx,
    st: &ProofState,
    goal: TermId,
    ety: TermId,
    hl: TermId,
    hr: TermId,
    hpf: TermId,
    depth: u32,
) -> Option<TermId> with Alloc + div {
    let g_rw = ctx.replace_subterm(goal, hl, hr, 64u32);
    if g_rw != goal {
        let mut st_rw = st.clone_state();
        if let Result::Ok(p_rw) = prove_core_goal_conj(ctx, &mut st_rw, g_rw, depth) {
            let (fx, x) = ctx.fresh_fvar();
            let mot = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ety, fx, ctx.replace_subterm(goal, hl, x, 64u32));
            return Option::Some(ctx.mk_eq_ndrec(ety, hr, mot, p_rw, hl, ctx.mk_eq_symm(ety, hl, hr, hpf)));
        }
    }
    Option::None
}

fn push_unique_conjuncts_cs(ctx: &SpecElabCtx, prop: TermId, dst: &mut Vec<TermId>) with Alloc {
    let mut sub = Vec::<TermId>::new();
    collect_conjuncts_cs(ctx, prop, &mut sub, 32u32);
    for si in 0usize..sub.len() {
        let mut dup = false;
        for fi in 0usize..dst.len() {
            if dst[fi] == sub[si] { dup = true; break; }
        }
        if !dup { dst.push(sub[si]); }
    }
}

fn mk_bool_eq_false_of_not_true_cs(ctx: &mut SpecElabCtx, b_term: TermId, h_not_true: TermId) -> TermId with Alloc {
    let d = BinderInfo::Default;
    let bt = ctx.base.bool_ty;
    let (fb, b_t) = ctx.fresh_fvar();
    let (fh_f0, _) = ctx.fresh_fvar();
    let (fh_t0, h_t0) = ctx.fresh_fvar();
    let b_mot = ctx.mk_lam_fv(
        ctx.base.nm_x, d, bt, fb,
        ctx.mk_arrow(
            ctx.arena.app(ctx.base.not_c, ctx.mk_eq(bt, b_t, ctx.base.bool_true)),
            ctx.mk_eq(bt, b_t, ctx.base.bool_false),
        ),
    );
    let br_f = ctx.mk_lam_fv(
        ctx.base.nm_h, d,
        ctx.arena.app(ctx.base.not_c, ctx.mk_eq(bt, ctx.base.bool_false, ctx.base.bool_true)),
        fh_f0,
        ctx.mk_eq_refl(bt, ctx.base.bool_false),
    );
    let br_t = ctx.mk_lam_fv(
        ctx.base.nm_h, d,
        ctx.arena.app(ctx.base.not_c, ctx.mk_eq(bt, ctx.base.bool_true, ctx.base.bool_true)),
        fh_t0,
        ctx.mk_app2(
            ctx.base.false_elim_0,
            ctx.mk_eq(bt, ctx.base.bool_true, ctx.base.bool_false),
            ctx.arena.app(h_t0, ctx.mk_eq_refl(bt, ctx.base.bool_true)),
        ),
    );
    ctx.arena.app(ctx.mk_app4(ctx.base.bool_rec_0, b_mot, br_f, br_t, b_term), h_not_true)
}

fn mk_bool_eq_true_of_not_false_cs(ctx: &mut SpecElabCtx, b_term: TermId, h_not_false: TermId) -> TermId with Alloc {
    let d = BinderInfo::Default;
    let bt = ctx.base.bool_ty;
    let (fb, b_t) = ctx.fresh_fvar();
    let (fh_f0, h_f0) = ctx.fresh_fvar();
    let (fh_t0, _) = ctx.fresh_fvar();
    let b_mot = ctx.mk_lam_fv(
        ctx.base.nm_x, d, bt, fb,
        ctx.mk_arrow(
            ctx.arena.app(ctx.base.not_c, ctx.mk_eq(bt, b_t, ctx.base.bool_false)),
            ctx.mk_eq(bt, b_t, ctx.base.bool_true),
        ),
    );
    let br_f = ctx.mk_lam_fv(
        ctx.base.nm_h, d,
        ctx.arena.app(ctx.base.not_c, ctx.mk_eq(bt, ctx.base.bool_false, ctx.base.bool_false)),
        fh_f0,
        ctx.mk_app2(
            ctx.base.false_elim_0,
            ctx.mk_eq(bt, ctx.base.bool_false, ctx.base.bool_true),
            ctx.arena.app(h_f0, ctx.mk_eq_refl(bt, ctx.base.bool_false)),
        ),
    );
    let br_t = ctx.mk_lam_fv(
        ctx.base.nm_h, d,
        ctx.arena.app(ctx.base.not_c, ctx.mk_eq(bt, ctx.base.bool_true, ctx.base.bool_false)),
        fh_t0,
        ctx.mk_eq_refl(bt, ctx.base.bool_true),
    );
    ctx.arena.app(ctx.mk_app4(ctx.base.bool_rec_0, b_mot, br_f, br_t, b_term), h_not_false)
}

fn mk_nat_ble_eq_false_of_not_le_cs(ctx: &mut SpecElabCtx, a: TermId, b: TermId, h_not_le: TermId) -> TermId with Alloc {
    let d = BinderInfo::Default;
    let bt = ctx.base.bool_ty;
    let ble_ab = ctx.mk_app2(ctx.base.nat_ble, a, b);
    let (fx, x) = ctx.fresh_fvar();
    let (fh_f, _) = ctx.fresh_fvar();
    let (fh_t, h_t) = ctx.fresh_fvar();
    let mot = ctx.mk_lam_fv(
        ctx.base.nm_x, d, bt, fx,
        ctx.mk_arrow(ctx.mk_eq(bt, ble_ab, x), ctx.mk_eq(bt, x, ctx.base.bool_false)),
    );
    let br_f = ctx.mk_lam_fv(
        ctx.base.nm_h, d, ctx.mk_eq(bt, ble_ab, ctx.base.bool_false), fh_f,
        ctx.mk_eq_refl(bt, ctx.base.bool_false),
    );
    let br_t = ctx.mk_lam_fv(
        ctx.base.nm_h, d, ctx.mk_eq(bt, ble_ab, ctx.base.bool_true), fh_t,
        ctx.mk_app2(
            ctx.base.false_elim_0,
            ctx.mk_eq(bt, ctx.base.bool_true, ctx.base.bool_false),
            ctx.arena.app(h_not_le, ctx.mk_app3(ctx.base.nat_le_of_ble_eq_true, a, b, h_t)),
        ),
    );
    ctx.arena.app(ctx.mk_app4(ctx.base.bool_rec_0, mot, br_f, br_t, ble_ab), ctx.mk_eq_refl(bt, ble_ab))
}

fn prove_core_goal_conj(ctx: &mut SpecElabCtx, st: &mut ProofState, goal: TermId, depth: u32) -> Result<TermId, String> with Alloc + div
    decreases depth
{
    if depth == 0u32 {
        return ctx.prove_goal(st, goal, 4u32);
    }
    // Option constructor contradiction (`Option.None = Option.Some x` or symmetric -> `False.elim`).
    if ctx.helpers.opt_emitted {
        for hi in 0usize..st.hyps.len() {
            if let Option::Some((eh, ety, hl, hr)) = ctx.unfold_app3(st.hyps[hi].prop_term) {
                if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                    if name == ctx.base.nm_eq {
                        let (eth, eta) = ctx.unfold_app_head(ety);
                        if eta.len() == 1usize {
                            if let TermNode::Const { name: en, .. } = ctx.arena.term_node(eth) {
                                if en == ctx.helpers.opt_name {
                                    let (lh, la) = ctx.unfold_app_head(hl);
                                    let (rh, ra) = ctx.unfold_app_head(hr);
                                    if lh == ctx.helpers.opt_none_0 && rh == ctx.helpers.opt_some_0 && ra.len() == 2usize {
                                        return Result::Ok(mk_opt_none_eq_some_contra_cs(ctx, eta[0usize], ra[1usize], st.hyps[hi].proof_term, goal));
                                    }
                                    if rh == ctx.helpers.opt_none_0 && lh == ctx.helpers.opt_some_0 && la.len() == 2usize {
                                        let hsym = ctx.mk_eq_symm(ety, hl, hr, st.hyps[hi].proof_term);
                                        return Result::Ok(mk_opt_none_eq_some_contra_cs(ctx, eta[0usize], la[1usize], hsym, goal));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // Rewrite `Eq (Option T) scrut ctor` hypotheses into `goal` via `Eq.ndrec` before peeling `ForallE`.
    if ctx.helpers.opt_emitted {
        for hi in 0usize..st.hyps.len() {
            if let Option::Some((eh, ety, hl, hr)) = ctx.unfold_app3(st.hyps[hi].prop_term) {
                if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                    if name == ctx.base.nm_eq && hl != hr {
                        let (eth, eta) = ctx.unfold_app_head(ety);
                        if eta.len() == 1usize {
                            if let TermNode::Const { name: en, .. } = ctx.arena.term_node(eth) {
                                if en == ctx.helpers.opt_name {
                                    let (rh, _) = ctx.unfold_app_head(hr);
                                    if rh == ctx.helpers.opt_none_0 || rh == ctx.helpers.opt_some_0 {
                                        if let Option::Some(p) = try_rewrite_goal_with_eq_hyp(ctx, st, goal, ety, hl, hr, st.hyps[hi].proof_term, depth - 1u32) {
                                            return Result::Ok(p);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let (h, a) = ctx.unfold_app_head(goal);
    if let TermNode::Const { name, .. } = ctx.arena.term_node(h) {
        if name == ctx.base.nm_and && a.len() == 2usize {
            let p1 = prove_core_goal_conj(ctx, st, a[0usize], depth - 1u32)?;
            let p2 = prove_core_goal_conj(ctx, st, a[1usize], depth - 1u32)?;
            return Result::Ok(ctx.mk_app4(ctx.base.and_intro, a[0usize], a[1usize], p1, p2));
        }
        if name == ctx.base.nm_iff && a.len() == 2usize {
            let p1 = prove_core_goal_conj(ctx, st, ctx.mk_arrow(a[0usize], a[1usize]), depth - 1u32)?;
            let p2 = prove_core_goal_conj(ctx, st, ctx.mk_arrow(a[1usize], a[0usize]), depth - 1u32)?;
            return Result::Ok(ctx.mk_app4(ctx.base.iff_intro, a[0usize], a[1usize], p1, p2));
        }
        if name == ctx.base.nm_or && a.len() == 2usize {
            let mut st_l = st.clone_state();
            if let Result::Ok(p1) = prove_core_goal_conj(ctx, &mut st_l, a[0usize], depth - 1u32) {
                return Result::Ok(ctx.mk_app3(ctx.base.or_inl, a[0usize], a[1usize], p1));
            }
            let mut st_r = st.clone_state();
            if let Result::Ok(p2) = prove_core_goal_conj(ctx, &mut st_r, a[1usize], depth - 1u32) {
                return Result::Ok(ctx.mk_app3(ctx.base.or_inr, a[0usize], a[1usize], p2));
            }
        }
        if name == ctx.base.nm_exists && a.len() == 2usize {
            let (ety, pred) = (a[0usize], a[1usize]);
            let mut cands = Vec::<TermId>::new();
            for vi in 0usize..st.vars.len() {
                if st.vars[vi].ty == ety { cands.push(st.vars[vi].term); }
            }
            if ety == ctx.base.nat_ty {
                cands.push(ctx.arena.nat_lit(0u64));
                cands.push(ctx.arena.nat_lit(1u64));
            }
            for ci in 0usize..cands.len() {
                let w = cands[ci];
                let body_p = ctx.reduce_whnf(ctx.arena.app(pred, w), 8u32);
                let mut st_w = st.clone_state();
                if let Result::Ok(pf) = prove_core_goal_conj(ctx, &mut st_w, body_p, depth - 1u32) {
                    return Result::Ok(ctx.mk_app4(ctx.base.exists_intro_1, ety, pred, w, pf));
                }
            }
        }
    }
    if let TermNode::ForallE { bi, dom, body } = ctx.arena.term_node(goal) {
        let name = ctx.arena.binder_display_name(goal);
        if !ctx.arena.has_bvar(body) {
            let mut st2 = st.clone_state();
            let (fh, ht) = ctx.fresh_fvar();
            ctx.assume_hyp(&mut st2, ht, dom, 6u32);
            let dom_u = ctx.unfold_abbrevs(dom, 16u32);
            if dom_u != dom {
                ctx.assume_hyp(&mut st2, ht, dom_u, 6u32);
            }
            if let Result::Ok(pf_b) = prove_core_goal_conj(ctx, &mut st2, body, depth - 1u32) {
                return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, dom, fh, pf_b));
            }
        } else {
            let mut st2 = st.clone_state();
            let (fv, ft) = ctx.fresh_fvar();
            st2.vars.push(VarBind { fvar: fv, term: ft, ty: dom });
            let hlen = st2.hyps.len();
            for hi in 0usize..hlen {
                let hp = st2.hyps[hi].prop_term;
                let hpf = st2.hyps[hi].proof_term;
                if let TermNode::ForallE { dom: hdom, body: hbody, .. } = ctx.arena.term_node(hp) {
                    if hdom == dom && ctx.arena.has_bvar(hbody) {
                        if let Result::Ok(inst_p) = instantiate1(&mut ctx.arena, hbody, ft) {
                            let inst_pf = ctx.arena.app(hpf, ft);
                            ctx.assume_hyp(&mut st2, inst_pf, inst_p, 3u32);
                        }
                    }
                }
            }
            if let Result::Ok(body_i) = instantiate1(&mut ctx.arena, body, ft) {
                if let Result::Ok(pf_b) = prove_core_goal_conj(ctx, &mut st2, body_i, depth - 1u32) {
                    return Result::Ok(ctx.mk_lam_fv(name, bi, dom, fv, pf_b));
                }
            }
        }
    }
    // Rewrite `_list_len (_list_take ...)` hypotheses (`h : lhs = rhs`) into `goal` via `Eq.ndrec`.
    if ctx.helpers.list_take_helpers_emitted {
        for hi in 0usize..st.hyps.len() {
            if let Option::Some((eh, ety, hl, hr)) = ctx.unfold_app3(st.hyps[hi].prop_term) {
                if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                    if name == ctx.base.nm_eq && ety == ctx.base.nat_ty && hl != hr {
                        let (lh, _) = ctx.unfold_app_head(hl);
                        if lh == ctx.helpers.list_len_def {
                            if let Option::Some(p) = try_rewrite_goal_with_eq_hyp(ctx, st, goal, ety, hl, hr, st.hyps[hi].proof_term, depth - 1u32) {
                                return Result::Ok(p);
                            }
                        }
                    }
                }
            }
        }
    }
    let base_res = ctx.prove_goal(st, goal, 4u32);
    if base_res.is_ok() {
        return base_res;
    }
    if let Option::Some((eh, ety, lhs, rhs)) = ctx.unfold_app3(goal) {
        if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
            if name == ctx.base.nm_eq {
                let lw = ctx.reduce_whnf(lhs, 12u32);
                let rw = ctx.reduce_whnf(rhs, 12u32);
                if lw != lhs || rw != rhs {
                    if lw == rw {
                        return Result::Ok(ctx.mk_eq_refl(ety, lw));
                    }
                    let g2 = ctx.mk_eq(ety, lw, rw);
                    if let Result::Ok(p) = ctx.prove_goal(st, g2, 4u32) {
                        return Result::Ok(p);
                    }
                    if let Result::Ok(p) = ctx.prove_goal(st, g2, 6u32) {
                        return Result::Ok(p);
                    }
                }
            }
        }
    }
    let is_bool_eq_goal = if let Option::Some((eh, ety, _, _)) = ctx.unfold_app3(goal) {
        ety == ctx.base.bool_ty && match ctx.arena.term_node(eh) { TermNode::Const { name, .. } => name == ctx.base.nm_eq, _ => false }
    } else { false };
    // Single O(k) linear pass: rewrite `Eq Bool term Bool.{true,false}` (and 1-hop `Eq Bool` partners)
    // into unfolded `goal` via `Eq.ndrec`, reduce WHNF, and try `ctx.prove_goal` once (zero O(k!) branching!).
    if is_bool_eq_goal {
        let mut bool_cands = Vec::<(TermId, TermId, TermId)>::new();
            for hi in 0usize..st.hyps.len() {
                let hp = st.hyps[hi].prop_term;
                let hpf = st.hyps[hi].proof_term;
                if let Option::Some((eh, ety, hl, hr)) = ctx.unfold_app3(hp) {
                    if ety == ctx.base.bool_ty && hl != hr {
                        if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                            if name == ctx.base.nm_eq && (hr == ctx.base.bool_true || hr == ctx.base.bool_false) {
                                bool_cands.push((hl, hr, hpf));
                                for hj in 0usize..st.hyps.len() {
                                    if hj == hi { continue; }
                                    if let Option::Some((eh2, ety2, hl2, hr2)) = ctx.unfold_app3(st.hyps[hj].prop_term) {
                                        if ety2 == ctx.base.bool_ty && hl2 != hr2 {
                                            if let TermNode::Const { name: n2, .. } = ctx.arena.term_node(eh2) {
                                                if n2 == ctx.base.nm_eq {
                                                    if hl2 == hl && hr2 != hr {
                                                        let hp2 = ctx.mk_eq_trans(ctx.base.bool_ty, hr2, hl, hr, ctx.mk_eq_symm(ctx.base.bool_ty, hl, hr2, st.hyps[hj].proof_term), hpf);
                                                        bool_cands.push((hr2, hr, hp2));
                                                    } else if hr2 == hl && hl2 != hr {
                                                        let hp2 = ctx.mk_eq_trans(ctx.base.bool_ty, hl2, hl, hr, st.hyps[hj].proof_term, hpf);
                                                        bool_cands.push((hl2, hr, hp2));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if let Option::Some((lh, la, lb)) = ctx.unfold_app2(hp) {
                    if let TermNode::Const { name, .. } = ctx.arena.term_node(lh) {
                        if name == ctx.base.nm_nat_le {
                            let ble_t = ctx.mk_app2(ctx.base.nat_ble, la, lb);
                            let pf_t = ctx.mk_app3(ctx.base.nat_ble_eq_true_of_le, la, lb, hpf);
                            bool_cands.push((ble_t, ctx.base.bool_true, pf_t));
                        }
                    }
                } else if let Option::Some((nh, inner)) = ctx.unfold_app1(hp) {
                    if let TermNode::Const { name, .. } = ctx.arena.term_node(nh) {
                        if name == ctx.base.nm_not {
                            if let Option::Some((lh, la, lb)) = ctx.unfold_app2(inner) {
                                if let TermNode::Const { name: ln, .. } = ctx.arena.term_node(lh) {
                                    if ln == ctx.base.nm_nat_le {
                                        let ble_t = ctx.mk_app2(ctx.base.nat_ble, la, lb);
                                        let pf_f = mk_nat_ble_eq_false_of_not_le_cs(ctx, la, lb, hpf);
                                        bool_cands.push((ble_t, ctx.base.bool_false, pf_f));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        if !bool_cands.is_empty() {
            let mut cur_g = goal;
            if let Option::Some((eh, ety, lhs, rhs)) = ctx.unfold_app3(goal) {
                if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                    if name == ctx.base.nm_eq {
                        let lu0 = ctx.reduce_whnf(lhs, 12u32);
                        let lu = if lu0 != lhs { lu0 } else { ctx.unfold_abbrevs(lhs, 16u32) };
                        let ru0 = ctx.reduce_whnf(rhs, 12u32);
                        let ru = if ru0 != rhs { ru0 } else { ctx.unfold_abbrevs(rhs, 16u32) };
                        if lu != lhs || ru != rhs {
                            cur_g = ctx.mk_eq(ety, lu, ru);
                        }
                    }
                }
            }
            let mut applied = Vec::<(TermId, TermId, TermId, TermId)>::new();
            for ci in 0usize..bool_cands.len() {
                let (b_lhs, b_val, b_pf) = bool_cands[ci];
                let next_g = ctx.replace_subterm(cur_g, b_lhs, b_val, 64u32);
                if next_g != cur_g {
                    applied.push((cur_g, b_lhs, b_val, b_pf));
                    cur_g = next_g;
                }
            }
            if !applied.is_empty() {
                let cur_g_red = if let Option::Some((eh, ety, lhs, rhs)) = ctx.unfold_app3(cur_g) {
                    if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                        if name == ctx.base.nm_eq {
                            ctx.mk_eq(ety, ctx.reduce_whnf(lhs, 16u32), ctx.reduce_whnf(rhs, 16u32))
                        } else { cur_g }
                    } else { cur_g }
                } else { cur_g };
                let mut st_rw = st.clone_state();
                if let Result::Ok(mut pf) = ctx.prove_goal(&mut st_rw, cur_g_red, 4u32) {
                    let mut ai = applied.len();
                    while ai > 0usize decreases ai {
                        ai -= 1usize;
                        let (g_before, b_lhs, b_val, b_pf) = applied[ai];
                        let (fx, x) = ctx.fresh_fvar();
                        let mot = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ctx.base.bool_ty, fx, ctx.replace_subterm(g_before, b_lhs, x, 64u32));
                        pf = ctx.mk_eq_ndrec(ctx.base.bool_ty, b_val, mot, pf, b_lhs, ctx.mk_eq_symm(ctx.base.bool_ty, b_lhs, b_val, b_pf));
                    }
                    return Result::Ok(pf);
                }
            }
        }
    }
    // Split `Not (And P Q)` hypotheses via `Decidable.byCases P` ONLY for `Eq Bool` goals,
    // and NEVER re-split an `And P Q` whose `P` or `Not P` is already in `st.hyps`!
    // Run BEFORE depth-6 `prove_goal` so multi-conjunct `&&` functions do not burn depth-6
    // law-matching across hundreds of laws on unsplit goals.
    if depth >= 2u32 && is_bool_eq_goal {
        for hi in 0usize..st.hyps.len() {
            let hp = st.hyps[hi].prop_term;
            let hpf = st.hyps[hi].proof_term;
            if let Option::Some((nh, inner)) = ctx.unfold_app1(hp) {
                if let TermNode::Const { name, .. } = ctx.arena.term_node(nh) {
                    if name == ctx.base.nm_not {
                        if let Option::Some((ah, p_prop, q_prop)) = ctx.unfold_app2(inner) {
                            if let TermNode::Const { name: an, .. } = ctx.arena.term_node(ah) {
                                if an == ctx.base.nm_and {
                                    let not_p_prop = ctx.arena.app(ctx.base.not_c, p_prop);
                                    let mut already_split = false;
                                    for hk in 0usize..st.hyps.len() {
                                        if st.hyps[hk].prop_term == p_prop || st.hyps[hk].prop_term == not_p_prop {
                                            already_split = true;
                                            break;
                                        }
                                    }
                                    if already_split { continue; }
                                    if let Option::Some(dec_p) = ctx.build_decidable(p_prop, 16u32) {
                                        let d = BinderInfo::Default;
                                        let (fhp, hp_t) = ctx.fresh_fvar();
                                        let (fhnp, hnp_t) = ctx.fresh_fvar();
                                        let (fhq, hq_t) = ctx.fresh_fvar();
                                        let mut st_t = st.clone_state();
                                        ctx.assume_hyp(&mut st_t, hp_t, p_prop, 6u32);
                                        let not_q_pf = ctx.mk_lam_fv(
                                            ctx.base.nm_h, d, q_prop, fhq,
                                            ctx.arena.app(hpf, ctx.mk_app4(ctx.base.and_intro, p_prop, q_prop, hp_t, hq_t)),
                                        );
                                        ctx.assume_hyp(&mut st_t, not_q_pf, ctx.arena.app(ctx.base.not_c, q_prop), 6u32);
                                        if let Result::Ok(pf_t) = prove_core_goal_conj(ctx, &mut st_t, goal, depth - 1u32) {
                                            let mut st_f = st.clone_state();
                                            ctx.assume_hyp(&mut st_f, hnp_t, not_p_prop, 6u32);
                                            if let Option::Some((eh, ety, hl, hr)) = ctx.unfold_app3(p_prop) {
                                                if ety == ctx.base.bool_ty && hr == ctx.base.bool_true {
                                                    if let TermNode::Const { name: en, .. } = ctx.arena.term_node(eh) {
                                                        if en == ctx.base.nm_eq {
                                                            let hbf = mk_bool_eq_false_of_not_true_cs(ctx, hl, hnp_t);
                                                            ctx.assume_hyp(&mut st_f, hbf, ctx.mk_eq(ctx.base.bool_ty, hl, ctx.base.bool_false), 6u32);
                                                        }
                                                    }
                                                }
                                            }
                                            if let Result::Ok(pf_f) = prove_core_goal_conj(ctx, &mut st_f, goal, depth - 1u32) {
                                                return Result::Ok(ctx.mk_app5(
                                                    ctx.base.decidable_by_cases_0,
                                                    p_prop,
                                                    goal,
                                                    dec_p,
                                                    ctx.mk_lam_fv(ctx.base.nm_h, d, p_prop, fhp, pf_t),
                                                    ctx.mk_lam_fv(ctx.base.nm_h, d, not_p_prop, fhnp, pf_f),
                                                ));
                                            }
                                        }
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
    // Fast path BEFORE deep abbreviation unfolding:
    // (1) Instant O(1) depth-1 check (direct hyp / rfl / True) without entering `unfold_abbrevs`.
    if let Result::Ok(p1) = ctx.prove_goal(st, goal, 1u32) {
        return Result::Ok(p1);
    }
    // (2) For `Eq ty lhs rhs`, try 1-step head-abbreviation unfolding + `Nat.add`/`Nat.mul` congruence
    //     BEFORE full recursive `unfold_abbrevs(goal, 16)` (prevents 64-bit recursive abbrev blowups like `bv_bitwise64`).
    if let Option::Some((eh, ety, lhs, rhs)) = ctx.unfold_app3(goal) {
        if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
            if name == ctx.base.nm_eq {
                let l1 = unfold_abbrev_head_once_cs(ctx, lhs);
                let r1 = unfold_abbrev_head_once_cs(ctx, rhs);
                if l1 != lhs || r1 != rhs {
                    let g1 = ctx.mk_eq(ety, l1, r1);
                    let mut st_1 = st.clone_state();
                    if let Result::Ok(p1) = prove_core_goal_conj(ctx, &mut st_1, g1, depth - 1u32) {
                        return Result::Ok(p1);
                    }
                }
                if ety == ctx.base.nat_ty {
                    if let (Option::Some((lh, la, lb)), Option::Some((rh, ra, rb))) = (ctx.unfold_app2(l1), ctx.unfold_app2(r1)) {
                        if lh == rh && (lh == ctx.base.nat_add || lh == ctx.base.nat_mul) {
                            let mut st_a = st.clone_state();
                            let mut st_b = st.clone_state();
                            if let (Result::Ok(pa), Result::Ok(pb)) = (
                                prove_core_goal_conj(ctx, &mut st_a, ctx.mk_eq(ety, la, ra), depth - 1u32),
                                prove_core_goal_conj(ctx, &mut st_b, ctx.mk_eq(ety, lb, rb), depth - 1u32),
                            ) {
                                let (fx, x) = ctx.fresh_fvar();
                                let p1 = ctx.mk_congr_arg(ety, ety, la, ra, ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ety, fx, ctx.mk_app2(lh, x, lb)), pa);
                                let p2 = ctx.mk_congr_arg(ety, ety, lb, rb, ctx.arena.app(lh, ra), pb);
                                return Result::Ok(ctx.mk_eq_trans(ety, ctx.mk_app2(lh, la, lb), ctx.mk_app2(lh, ra, lb), ctx.mk_app2(lh, ra, rb), p1, p2));
                            }
                        }
                    }
                }
            }
        }
    }
    if let Result::Ok(p4) = ctx.prove_goal(st, goal, 4u32) {
        return Result::Ok(p4);
    }
    // Unfold & WHNF-reduce named predicate abbreviations (e.g., `bignat_wf`, `limbs_bounded`).
    {
        if !is_bool_eq_goal {
            let gr = ctx.reduce_whnf(goal, 24u32);
            if gr != goal {
                let mut st_r = st.clone_state();
                if let Result::Ok(pr) = prove_core_goal_conj(ctx, &mut st_r, gr, depth - 1u32) {
                    return Result::Ok(pr);
                }
            }
        }
        let gu = ctx.unfold_abbrevs(goal, 16u32);
        if gu != goal {
            let mut st_u = st.clone_state();
            if let Result::Ok(pu) = prove_core_goal_conj(ctx, &mut st_u, gu, depth - 1u32) {
                return Result::Ok(pu);
            }
        }
    }
    if let Result::Ok(p6) = ctx.prove_goal(st, goal, 6u32) {
        return Result::Ok(p6);
    }
    let mut has_forall_hyp = false;
    for hi in 0usize..st.hyps.len() {
        if let TermNode::ForallE { body, .. } = ctx.arena.term_node(st.hyps[hi].prop_term) {
            if ctx.arena.has_bvar(body) {
                has_forall_hyp = true;
                break;
            }
        }
    }
    if has_forall_hyp {
        if let Result::Ok(p8) = ctx.prove_goal(st, goal, 8u32) {
            return Result::Ok(p8);
        }
    }
    // Deep `Nat.add` congruence (e.g. 8-term byte reconstruction `b0 + b1*2 + ... + b7*128`):
    // peel congruence directly without wasting `prove_goal` depth!
    if let Option::Some((eh, ety, lhs, rhs)) = ctx.unfold_app3(goal) {
        if ety == ctx.base.nat_ty {
            if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                if name == ctx.base.nm_eq {
                    let lu = ctx.unfold_abbrevs(lhs, 16u32);
                    let ru = ctx.unfold_abbrevs(rhs, 16u32);
                    if let (Option::Some((lh, la, lb)), Option::Some((rh, ra, rb))) = (ctx.unfold_app2(lu), ctx.unfold_app2(ru)) {
                        if lh == rh && (lh == ctx.base.nat_add || lh == ctx.base.nat_mul) {
                            let mut st_a = st.clone_state();
                            let mut st_b = st.clone_state();
                            if let (Result::Ok(pa), Result::Ok(pb)) = (
                                prove_core_goal_conj(ctx, &mut st_a, ctx.mk_eq(ety, la, ra), depth - 1u32),
                                prove_core_goal_conj(ctx, &mut st_b, ctx.mk_eq(ety, lb, rb), depth - 1u32),
                            ) {
                                let (fx, x) = ctx.fresh_fvar();
                                let p1 = ctx.mk_congr_arg(ety, ety, la, ra, ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ety, fx, ctx.mk_app2(lh, x, lb)), pa);
                                let p2 = ctx.mk_congr_arg(ety, ety, lb, rb, ctx.arena.app(lh, ra), pb);
                                return Result::Ok(ctx.mk_eq_trans(ety, ctx.mk_app2(lh, la, lb), ctx.mk_app2(lh, ra, lb), ctx.mk_app2(lh, ra, rb), p1, p2));
                            }
                        }
                    }
                }
            }
        }
    }
    // Split outermost `ite` inside `Nat.le` / `Nat.lt` goals (e.g. `1 <= ite c 8 (ite ...)`).
    if depth >= 2u32 {
        if let TermNode::Const { name, .. } = ctx.arena.term_node(h) {
            if (name == ctx.base.nm_nat_le || name == ctx.base.nm_nat_lt) && a.len() == 2usize {
                let mut ite_hit: Option<(TermId, TermId, TermId, TermId, TermId, TermId)> = Option::None;
                for si in 0usize..2usize {
                    if let Option::Some((ih, ity, ic, idec, itv, iev)) = ctx.unfold_app5(a[si]) {
                        if let TermNode::Const { name: iname, .. } = ctx.arena.term_node(ih) {
                            if iname == ctx.base.nm_ite {
                                ite_hit = Option::Some((a[si], ity, ic, idec, itv, iev));
                                break;
                            }
                        }
                    }
                }
                if let Option::Some((ite_t, ity, ic, idec, itv, iev)) = ite_hit {
                    let d = BinderInfo::Default;
                    let (fht, ht) = ctx.fresh_fvar();
                    let (fhf, hf) = ctx.fresh_fvar();
                    let g_t = ctx.replace_subterm(goal, ite_t, itv, 32u32);
                    let g_f = ctx.replace_subterm(goal, ite_t, iev, 32u32);
                    let mut st_t = st.clone_state();
                    ctx.assume_hyp(&mut st_t, ht, ic, 6u32);
                    if let Result::Ok(pf_t) = prove_core_goal_conj(ctx, &mut st_t, g_t, depth - 1u32) {
                        let not_ic = ctx.arena.app(ctx.base.not_c, ic);
                        let mut st_f = st.clone_state();
                        ctx.assume_hyp(&mut st_f, hf, not_ic, 6u32);
                        if let Result::Ok(pf_f) = prove_core_goal_conj(ctx, &mut st_f, g_f, depth - 1u32) {
                            let (fx, x) = ctx.fresh_fvar();
                            let mot = ctx.mk_lam_fv(ctx.base.nm_x, d, ity, fx, ctx.replace_subterm(goal, ite_t, x, 32u32));
                            let eq_t = ctx.mk_eq_symm(ity, ite_t, itv, ctx.mk_app6(ctx.base.ite_eq_left_1, ic, idec, ht, ity, itv, iev));
                            let eq_f = ctx.mk_eq_symm(ity, ite_t, iev, ctx.mk_app6(ctx.base.ite_eq_right_1, ic, idec, hf, ity, itv, iev));
                            let br_t = ctx.mk_lam_fv(ctx.base.nm_h, d, ic, fht, ctx.mk_eq_ndrec(ity, itv, mot, pf_t, ite_t, eq_t));
                            let br_f = ctx.mk_lam_fv(ctx.base.nm_h, d, not_ic, fhf, ctx.mk_eq_ndrec(ity, iev, mot, pf_f, ite_t, eq_f));
                            return Result::Ok(ctx.mk_app5(ctx.base.decidable_by_cases_0, ic, goal, idec, br_t, br_f));
                        }
                    }
                }
            }
        }
    }
    // Additive bounds transitivity: `Nat.lt (Nat.add a b) tgt` from `a <= A`, `b < B`, `A + B <= tgt`.
    if let TermNode::Const { name, .. } = ctx.arena.term_node(h) {
        if name == ctx.base.nm_nat_lt && a.len() == 2usize {
            let lhs = a[0usize];
            let tgt = a[1usize];
            let (lh, la_args) = ctx.unfold_app_head(lhs);
            if let TermNode::Const { name: lname, .. } = ctx.arena.term_node(lh) {
                if lname == ctx.base.nm_nat_add && la_args.len() == 2usize {
                    let xa = la_args[0usize];
                    let xb = la_args[1usize];
                    let hlen = st.hyps.len();
                    for hi in 0usize..hlen {
                        let hp = st.hyps[hi].prop_term;
                        let (hh, ha) = ctx.unfold_app_head(hp);
                        if let TermNode::Const { name: hnm, .. } = ctx.arena.term_node(hh) {
                            if hnm == ctx.base.nm_nat_lt && ha.len() == 2usize && ha[0usize] == xb {
                                let ub_b = ha[1usize];
                                let pf_b_lt = st.hyps[hi].proof_term;
                                for hj in 0usize..hlen {
                                    let hp2 = st.hyps[hj].prop_term;
                                    let (hh2, ha2) = ctx.unfold_app_head(hp2);
                                    if let TermNode::Const { name: hnm2, .. } = ctx.arena.term_node(hh2) {
                                        if (hnm2 == ctx.base.nm_nat_lt || hnm2 == ctx.base.nm_nat_le)
                                            && ha2.len() == 2usize
                                            && ha2[0usize] == xa
                                        {
                                            let ub_a = ha2[1usize];
                                            let le_a_goal = ctx.mk_app2(ctx.base.nat_le, xa, ub_a);
                                            if let Result::Ok(pf_a_le) = ctx.prove_goal(st, le_a_goal, 3u32) {
                                                let ab_sum = ctx.mk_app2(ctx.base.nat_add, ub_a, ub_b);
                                                let le_tgt_goal = ctx.mk_app2(ctx.base.nat_le, ab_sum, tgt);
                                                if let Result::Ok(pf_sum_le) = ctx.prove_goal(st, le_tgt_goal, 4u32) {
                                                    let a_ub_b = ctx.mk_app2(ctx.base.nat_add, xa, ub_b);
                                                    let pf1 = ctx.mk_app4(ctx.base.nat_add_lt_add_left, xb, ub_b, pf_b_lt, xa);
                                                    let pf2 = ctx.mk_app4(ctx.helpers.nat_add_le_add_right, xa, ub_a, pf_a_le, ub_b);
                                                    let pf12 = ctx.mk_app5(ctx.base.nat_lt_of_lt_of_le, lhs, a_ub_b, ab_sum, pf1, pf2);
                                                    return Result::Ok(ctx.mk_app5(ctx.base.nat_lt_of_lt_of_le, lhs, ab_sum, tgt, pf12, pf_sum_le));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // Quantified loop-invariant step split (`forall k: Nat, k < b + 1 -> P(k)` / `b - 1 <= k -> P(k)`),
    // handling both conjoined `(lo <= k /\ k < hi) -> P` and curried `lo <= k -> k < hi -> P`.
    let (nat, d) = (ctx.base.nat_ty, BinderInfo::Default);
    if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(goal) {
        if dom == nat && ctx.arena.loose_bvar_bound(body) > 0u32 {
            let (fk, k_t) = ctx.fresh_fvar();
            if let Result::Ok(opened) = open_binder(&mut ctx.arena, body, fk) {
                let mut gdoms = Vec::<TermId>::new();
                let mut cur_body = opened;
                for _ in 0usize..4usize {
                    if let TermNode::ForallE { dom: gd, body: gb, .. } = ctx.arena.term_node(cur_body) {
                        if ctx.arena.loose_bvar_bound(gb) == 0u32 {
                            gdoms.push(gd);
                            cur_body = gb;
                            continue;
                        }
                    }
                    break;
                }
                if !gdoms.is_empty() {
                    let gbody = cur_body;
                    let mut gp = Vec::<TermId>::new();
                    for di in 0usize..gdoms.len() {
                        collect_conjuncts_cs(ctx, gdoms[di], &mut gp, 4u32);
                    }
                    for gi in 0usize..gp.len() {
                        let (ph, pa) = ctx.unfold_app_head(gp[gi]);
                        if let TermNode::Const { name: pn, .. } = ctx.arena.term_node(ph) {
                            let mut found = false;
                            let mut is_up = false;
                            let mut bm1 = nat;
                            let mut b = nat;
                            let mut cond = ctx.base.true_ty;
                            let mut dec = ctx.base.true_ty;
                            if pn == ctx.base.nm_nat_lt && pa.len() == 2usize && pa[0usize] == k_t {
                                if let TermNode::App { fun: sf, arg: b0 } = ctx.arena.term_node(ctx.reduce_whnf(pa[1usize], 8u32)) {
                                    if sf == ctx.base.nat_succ {
                                        found = true; is_up = true; bm1 = b0; b = b0;
                                        cond = ctx.mk_app2(ctx.base.nat_lt, k_t, b0);
                                        dec = ctx.mk_app2(ctx.base.nat_dec_lt, k_t, b0);
                                    }
                                }
                            } else if pn == ctx.base.nm_nat_le && pa.len() == 2usize && pa[1usize] == k_t {
                                let (sh, sa) = ctx.unfold_app_head(pa[0usize]);
                                if let TermNode::Const { name: sn, .. } = ctx.arena.term_node(sh) {
                                    if sn == ctx.base.nm_nat_sub && sa.len() == 2usize && ctx.try_nat_lit(sa[1usize]) == Option::Some(1u64) {
                                        found = true; is_up = false; bm1 = pa[0usize]; b = sa[0usize];
                                        cond = ctx.mk_eq(nat, k_t, pa[0usize]);
                                        dec = ctx.mk_app2(ctx.base.nat_dec_eq, k_t, pa[0usize]);
                                    }
                                }
                            }
                            if found {
                                let not_c = ctx.arena.app(ctx.base.not_c, cond);
                                let mut g_fvs = Vec::<(FVarId, TermId)>::with_capacity(gdoms.len());
                                for _ in 0usize..gdoms.len() { g_fvs.push(ctx.fresh_fvar()); }
                                let (fh1, h1) = ctx.fresh_fvar();
                                let (fh2, h2) = ctx.fresh_fvar();
                                let mut s1 = st.clone_state();
                                s1.vars.push(VarBind { fvar: fk, term: k_t, ty: nat });
                                for di in 0usize..gdoms.len() { ctx.assume_hyp(&mut s1, g_fvs[di].1, gdoms[di], 4u32); }
                                ctx.assume_hyp(&mut s1, h1, cond, 4u32);
                                let pf1_res = if is_up {
                                    instantiate_univ_hyps_for_var_cs(ctx, &mut s1, k_t, nat);
                                    ctx.prove_goal(&mut s1, gbody, 10u32)
                                } else {
                                    match ctx.prove_goal(&mut s1, gbody, 10u32) {
                                        Result::Ok(p) => Result::Ok(p),
                                        Result::Err(_) => {
                                            let sub_g = ctx.subst_fvar(gbody, fk, bm1);
                                            match ctx.prove_goal(&mut s1, sub_g, 10u32) {
                                                Result::Ok(ps) => Result::Ok(ctx.mk_eq_ndrec(nat, bm1, ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fk, gbody), ps, k_t, ctx.mk_eq_symm(nat, k_t, bm1, h1))),
                                                Result::Err(e) => Result::Err(e),
                                            }
                                        }
                                    }
                                };
                                if let Result::Ok(pf1) = pf1_res {
                                    let mut s2 = st.clone_state();
                                    s2.vars.push(VarBind { fvar: fk, term: k_t, ty: nat });
                                    for di in 0usize..gdoms.len() { ctx.assume_hyp(&mut s2, g_fvs[di].1, gdoms[di], 4u32); }
                                    ctx.assume_hyp(&mut s2, h2, not_c, 4u32);
                                    let mut eq_kb_opt: Option<TermId> = Option::None;
                                    if is_up {
                                        if let Result::Ok(h_kb) = ctx.prove_goal(&mut s2, ctx.mk_app2(ctx.base.nat_le, k_t, b), 4u32) {
                                            let heq = ctx.mk_app4(ctx.helpers.nat_le_antisymm, k_t, b, h_kb, ctx.mk_app3(ctx.helpers.nat_le_of_not_lt, k_t, b, h2));
                                            ctx.assume_hyp(&mut s2, heq, ctx.mk_eq(nat, k_t, b), 4u32);
                                            eq_kb_opt = Option::Some(heq);
                                        }
                                    } else if let Result::Ok(hpos) = ctx.prove_goal(st, ctx.mk_app2(ctx.base.nat_le, ctx.arena.nat_lit(1u64), b), 4u32) {
                                        if let Result::Ok(h_bk0) = ctx.prove_goal(&mut s2, ctx.mk_app2(ctx.base.nat_le, bm1, k_t), 4u32) {
                                            let (lt_t, eq_bk) = (ctx.mk_app2(ctx.base.nat_lt, bm1, k_t), ctx.mk_eq(nat, bm1, k_t));
                                            let (feq, heq) = ctx.fresh_fvar();
                                            let (flt, hlt) = ctx.fresh_fvar();
                                            let (fx, x) = ctx.fresh_fvar();
                                            let h_lt = ctx.mk_app6(ctx.base.or_elim, eq_bk, lt_t, lt_t, ctx.mk_app3(ctx.base.nat_eq_or_lt_of_le, bm1, k_t, h_bk0), ctx.mk_lam_fv(ctx.base.nm_h, d, eq_bk, feq, ctx.mk_app2(ctx.base.false_elim_0, lt_t, ctx.arena.app(h2, ctx.mk_eq_symm(nat, bm1, k_t, heq)))), ctx.mk_lam_fv(ctx.base.nm_h, d, lt_t, flt, hlt));
                                            ctx.assume_hyp(&mut s2, ctx.mk_eq_ndrec(nat, ctx.mk_app2(ctx.base.nat_add, bm1, ctx.arena.nat_lit(1u64)), ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fx, ctx.mk_app2(ctx.base.nat_le, x, k_t)), h_lt, b, ctx.mk_app3(ctx.base.nat_sub_add_cancel, b, ctx.arena.nat_lit(1u64), hpos)), ctx.mk_app2(ctx.base.nat_le, b, k_t), 4u32);
                                            instantiate_univ_hyps_for_var_cs(ctx, &mut s2, k_t, nat);
                                        }
                                    }
                                    let pf2_res = match ctx.prove_goal(&mut s2, gbody, 10u32) {
                                        Result::Ok(p) => Result::Ok(p),
                                        Result::Err(e) => match eq_kb_opt {
                                            Option::Some(heq_kb) => {
                                                let sub_g = ctx.subst_fvar(gbody, fk, b);
                                                match ctx.prove_goal(&mut s2, sub_g, 10u32) {
                                                    Result::Ok(ps) => Result::Ok(ctx.mk_eq_ndrec(nat, b, ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fk, gbody), ps, k_t, ctx.mk_eq_symm(nat, k_t, b, heq_kb))),
                                                    Result::Err(e2) => Result::Err(e2),
                                                }
                                            }
                                            Option::None => Result::Err(e),
                                        },
                                    };
                                    if let Result::Ok(pf2) = pf2_res {
                                        let mut res_pf = ctx.mk_app5(ctx.base.decidable_by_cases_0, cond, gbody, dec, ctx.mk_lam_fv(ctx.base.nm_h, d, cond, fh1, pf1), ctx.mk_lam_fv(ctx.base.nm_h, d, not_c, fh2, pf2));
                                        let mut di2 = gdoms.len();
                                        while di2 > 0usize decreases di2 {
                                            di2 -= 1usize;
                                            res_pf = ctx.mk_lam_fv(ctx.base.nm_h, d, gdoms[di2], g_fvs[di2].0, res_pf);
                                        }
                                        return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fk, res_pf));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    base_res
}

fn instantiate_univ_hyps_for_var_cs(ctx: &mut SpecElabCtx, st: &mut ProofState, var_t: TermId, var_ty: TermId) with Alloc + div {
    let mut to_add = Vec::<(TermId, TermId)>::new();
    for hi in 0usize..st.hyps.len() {
        let (hp, hprop) = (st.hyps[hi].proof_term, st.hyps[hi].prop_term);
        if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(hprop) {
            if dom == var_ty && ctx.arena.loose_bvar_bound(body) > 0u32 {
                if let Result::Ok(inst_p) = instantiate1(&mut ctx.arena, body, var_t) {
                    let mut cur_pf = ctx.arena.app(hp, var_t);
                    let mut cur_p = inst_p;
                    let mut had_arrow = false;
                    let mut ok_all = true;
                    for _ in 0usize..4usize {
                        if let TermNode::ForallE { dom: gdom, body: gbody, .. } = ctx.arena.term_node(cur_p) {
                            if ctx.arena.loose_bvar_bound(gbody) == 0u32 {
                                had_arrow = true;
                                match ctx.prove_goal(st, gdom, 3u32) {
                                    Result::Ok(gpf) => {
                                        cur_pf = ctx.arena.app(cur_pf, gpf);
                                        cur_p = gbody;
                                        continue;
                                    }
                                    Result::Err(_) => { ok_all = false; break; }
                                }
                            }
                        }
                        break;
                    }
                    if !had_arrow || ok_all {
                        to_add.push((cur_pf, cur_p));
                    }
                }
            }
        }
    }
    for ai in 0usize..to_add.len() { ctx.assume_hyp(st, to_add[ai].0, to_add[ai].1, 4u32); }
}

/// Checks whether a path context is dead (can prove `False`). Whenever a branch is pruned,
/// closes and records the `False` proof term into `ctx` (`<fn>_unreachable_<seq>`) so all
/// CIC kernels verify every contradiction used to prune reachability.
fn prune_if_contradictory(
    ctx: &mut SpecElabCtx,
    fn_name: &str,
    site_seq: &mut u64,
    env: &mut CoreEnv,
) -> bool with Alloc + div {
    match ctx.prove_goal(&mut env.st, ctx.base.false_ty, 2u32) {
        Result::Ok(pf) => {
            let (full_ty, full_pf) = close_env_binds_cs(ctx, env, ctx.base.false_ty, pf);
            let mut thm_nm_s = String::from_str(fn_name);
            thm_nm_s.push_str("_unreachable_");
            push_u64_dec_cs(&mut thm_nm_s, *site_seq);
            *site_seq += 1u64;
            let thm_nid = ctx.unit_child_name(thm_nm_s.as_str());
            ctx.record_thm(thm_nid, Vec::new(), full_ty, full_pf, false);
            true
        }
        Result::Err(_) => false,
    }
}

// Lattice value for sound forward dataflow tracking of loop-head parameter invariance:
// `0` = Unset, `1` = Exact(k), `2` = SameLen(k), `3` = Top (modified / unknown).
#[derive(Copy, Eq)]
struct ParamOrigin {
    tag: u8,
    head_param: u32,
}

fn origin_join(a: ParamOrigin, b: ParamOrigin) -> ParamOrigin {
    if a.tag == 0u8 { return b; }
    if b.tag == 0u8 { return a; }
    if a.tag == 3u8 || b.tag == 3u8 { return ParamOrigin { tag: 3u8, head_param: 0u32 }; }
    if a.head_param != b.head_param { return ParamOrigin { tag: 3u8, head_param: 0u32 }; }
    if a.tag == 1u8 && b.tag == 1u8 { return a; }
    ParamOrigin { tag: 2u8, head_param: a.head_param }
}

fn eval_opnd_origin(opnd: &Opnd<CoreDX>, p_orig: &[ParamOrigin], r_orig: &[ParamOrigin]) -> ParamOrigin {
    match opnd {
        Opnd::Param(k) => {
            let ki = *k as usize;
            if ki < p_orig.len() { p_orig[ki] } else { ParamOrigin { tag: 3u8, head_param: 0u32 } }
        }
        Opnd::Res(r) => {
            let ri = *r as usize;
            if ri < r_orig.len() { r_orig[ri] } else { ParamOrigin { tag: 3u8, head_param: 0u32 } }
        }
        Opnd::Lit(_) => ParamOrigin { tag: 3u8, head_param: 0u32 },
    }
}

fn region_local_idx(region_blocks: &[u32], bid: u32) -> Option<usize> {
    for i in 0usize..region_blocks.len() {
        if region_blocks[i] == bid {
            return Option::Some(i);
        }
    }
    Option::None
}

fn propagate_origin_edge(
    e: &Edge<CoreDX>,
    head_blk: u32,
    region_blocks: &[u32],
    p_orig: &[ParamOrigin],
    r_orig: &[ParamOrigin],
    blk_orig: &mut Vec<Vec<ParamOrigin>>,
    back_orig: &mut Vec<ParamOrigin>,
    changed: &mut bool,
) {
    if e.to == head_blk {
        for ai in 0usize..e.args.len() {
            if ai < back_orig.len() {
                let ao = eval_opnd_origin(&e.args[ai], p_orig, r_orig);
                let joined = origin_join(back_orig[ai], ao);
                if joined != back_orig[ai] {
                    back_orig[ai] = joined;
                    *changed = true;
                }
            }
        }
        return;
    }
    let Option::Some(tri) = region_local_idx(region_blocks, e.to) else { return; };
    for ai in 0usize..e.args.len() {
        if ai < blk_orig[tri].len() {
            let ao = eval_opnd_origin(&e.args[ai], p_orig, r_orig);
            let joined = origin_join(blk_orig[tri][ai], ao);
            if joined != blk_orig[tri][ai] {
                blk_orig[tri][ai] = joined;
                *changed = true;
            }
        }
    }
}

/// Collects every block in `fun` dominated by `head_blk` (i.e., NOT reachable from `fun.entry`
/// without passing through `head_blk`). This includes `head_blk`, its entire body, and all nested
/// inner loops while strictly excluding every enclosing outer loop header and pre-header!
fn collect_dominated_loop_blocks(fun: &FunArena<CoreDX>, head_blk: u32) -> Vec<u32> with Alloc {
    let nblks = fun.blocks.entries.len();
    let mut outside = Vec::<bool>::with_capacity(nblks);
    for _ in 0usize..nblks { outside.push(false); }
    let mut stack = Vec::<usize>::new();
    if let Option::Some(ebi) = lookup_core_block_idx(fun, fun.entry) {
        if fun.entry != head_blk {
            outside[ebi] = true;
            stack.push(ebi);
        }
    }
    let max_steps = nblks * 4usize + 4usize;
    for _step in 0usize..max_steps {
        let Option::Some(bi) = stack.pop() else { break; };
        let blk = &fun.blocks.entries[bi].1;
        match &blk.term {
            CoreTerm::Jump(e) => {
                if e.to != head_blk {
                    if let Option::Some(tbi) = lookup_core_block_idx(fun, e.to) {
                        if !outside[tbi] { outside[tbi] = true; stack.push(tbi); }
                    }
                }
            }
            CoreTerm::Branch(_, te, fe) => {
                if te.to != head_blk {
                    if let Option::Some(tbi) = lookup_core_block_idx(fun, te.to) {
                        if !outside[tbi] { outside[tbi] = true; stack.push(tbi); }
                    }
                }
                if fe.to != head_blk {
                    if let Option::Some(tbi) = lookup_core_block_idx(fun, fe.to) {
                        if !outside[tbi] { outside[tbi] = true; stack.push(tbi); }
                    }
                }
            }
            CoreTerm::Switch(_, cases, de) => {
                for ci in 0usize..cases.entries.len() {
                    let tgt = cases.entries[ci].1.to;
                    if tgt != head_blk {
                        if let Option::Some(tbi) = lookup_core_block_idx(fun, tgt) {
                            if !outside[tbi] { outside[tbi] = true; stack.push(tbi); }
                        }
                    }
                }
                if de.to != head_blk {
                    if let Option::Some(tbi) = lookup_core_block_idx(fun, de.to) {
                        if !outside[tbi] { outside[tbi] = true; stack.push(tbi); }
                    }
                }
            }
            _ => {}
        }
    }
    let mut dom_blks = Vec::<u32>::new();
    for bi in 0usize..nblks {
        if !outside[bi] {
            dom_blks.push(fun.blocks.entries[bi].0);
        }
    }
    dom_blks
}

/// Sound whole-region forward dataflow fixpoint determining, for every parameter `pi` of `head_blk`,
/// `(is_invariant, keeps_len)` across ALL paths and back-edges inside `region_blocks` (including
/// arbitrary nested `if`/`else`/`match` blocks with shifted parameter indices and `for` step blocks).
fn compute_loop_param_invariance(
    core_out: &CoreElabOutput,
    fid: FunId,
    fun: &FunArena<CoreDX>,
    head_blk: u32,
    region_blocks: &[u32],
) -> Vec<(bool, bool)> with Alloc {
    let nreg = region_blocks.len();
    let Option::Some(hbi) = lookup_core_block_idx(fun, head_blk) else {
        return Vec::new();
    };
    let np = fun.blocks.entries[hbi].1.params.len();
    let unset = ParamOrigin { tag: 0u8, head_param: 0u32 };
    let top = ParamOrigin { tag: 3u8, head_param: 0u32 };

    let mut blk_orig = Vec::<Vec<ParamOrigin>>::with_capacity(nreg);
    let mut blk_idx_map = Vec::<Option<usize>>::with_capacity(nreg);
    for ri in 0usize..nreg {
        let bid = region_blocks[ri];
        let bi_opt = lookup_core_block_idx(fun, bid);
        blk_idx_map.push(bi_opt);
        let pcnt = match bi_opt {
            Option::Some(bi) => fun.blocks.entries[bi].1.params.len(),
            Option::None => 0usize,
        };
        let mut v = Vec::<ParamOrigin>::with_capacity(pcnt);
        for pi in 0usize..pcnt {
            if bid == head_blk {
                v.push(ParamOrigin { tag: 1u8, head_param: u32::truncate(pi) });
            } else {
                v.push(unset);
            }
        }
        blk_orig.push(v);
    }

    let mut back_orig = Vec::<ParamOrigin>::with_capacity(np);
    for _ in 0usize..np { back_orig.push(unset); }

    let max_iters = (nreg * 3usize) + 4usize;
    for _iter in 0usize..max_iters {
        let mut changed = false;
        for ri in 0usize..nreg {
            let Option::Some(bi) = blk_idx_map[ri] else { continue; };
            let bid = region_blocks[ri];
            let blk = &fun.blocks.entries[bi].1;
            // Skip blocks that have not yet been reached from `head_blk`.
            if bid != head_blk && blk.params.len() > 0usize {
                let mut any_set = false;
                for pi in 0usize..blk_orig[ri].len() {
                    if blk_orig[ri][pi].tag != 0u8 {
                        any_set = true;
                        break;
                    }
                }
                if !any_set { continue; }
            }
            // Snapshot `p_orig` for this block so we can mutably borrow `blk_orig` on edges.
            let mut p_snap = Vec::<ParamOrigin>::with_capacity(blk_orig[ri].len());
            for pi in 0usize..blk_orig[ri].len() { p_snap.push(blk_orig[ri][pi]); }

            let mut r_orig = Vec::<ParamOrigin>::with_capacity(blk.body.len());
            for ii in 0usize..blk.body.len() {
                let n_outs = blk.body[ii].1.len();
                if n_outs == 0usize { continue; }
                let pt = Pt::new(bid, u32::truncate(ii));
                let mut o0 = top;
                if let Option::Some(kl) = lookup_mut_havoc(core_out, fid, pt) {
                    if kl {
                        if let Inst::Op(_, args) = &blk.body[ii].0 {
                            if args.len() >= 2usize {
                                let base_o = eval_opnd_origin(&args[1usize], p_snap.as_slice(), r_orig.as_slice());
                                if base_o.tag == 1u8 || base_o.tag == 2u8 {
                                    o0 = ParamOrigin { tag: 2u8, head_param: base_o.head_param };
                                }
                            }
                        }
                    }
                } else if let Inst::Op(t, args) = &blk.body[ii].0 {
                    if t.op == CoreOp::Update && args.len() >= 1usize {
                        let base_o = eval_opnd_origin(&args[0usize], p_snap.as_slice(), r_orig.as_slice());
                        if base_o.tag == 1u8 || base_o.tag == 2u8 {
                            o0 = ParamOrigin { tag: 2u8, head_param: base_o.head_param };
                        }
                    }
                }
                r_orig.push(o0);
                for _oi in 1usize..n_outs { r_orig.push(top); }
            }

            match &blk.term {
                CoreTerm::Jump(e) => {
                    propagate_origin_edge(e, head_blk, region_blocks, p_snap.as_slice(), r_orig.as_slice(), &mut blk_orig, &mut back_orig, &mut changed);
                }
                CoreTerm::Branch(_, te, fe) => {
                    propagate_origin_edge(te, head_blk, region_blocks, p_snap.as_slice(), r_orig.as_slice(), &mut blk_orig, &mut back_orig, &mut changed);
                    propagate_origin_edge(fe, head_blk, region_blocks, p_snap.as_slice(), r_orig.as_slice(), &mut blk_orig, &mut back_orig, &mut changed);
                }
                CoreTerm::Switch(_, cases, de) => {
                    for ci in 0usize..cases.entries.len() {
                        propagate_origin_edge(&cases.entries[ci].1, head_blk, region_blocks, p_snap.as_slice(), r_orig.as_slice(), &mut blk_orig, &mut back_orig, &mut changed);
                    }
                    propagate_origin_edge(de, head_blk, region_blocks, p_snap.as_slice(), r_orig.as_slice(), &mut blk_orig, &mut back_orig, &mut changed);
                }
                _ => {}
            }
        }
        if !changed { break; }
    }

    let mut out = Vec::<(bool, bool)>::with_capacity(np);
    for pi in 0usize..np {
        let bo = back_orig[pi];
        let is_inv = bo.tag == 0u8 || (bo.tag == 1u8 && bo.head_param == u32::truncate(pi));
        let keeps_len = is_inv || (bo.tag == 2u8 && bo.head_param == u32::truncate(pi));
        out.push((is_inv, keeps_len));
    }
    out
}

/// Checks whether `head_blk` is structurally a `for` loop head: `params.len() >= 2`,
/// `body[0]` is `CoreOp::Cmp(Lt | Le, Sg::U, W::W64)(Param(0), Param(1))`, and `term` branches on `Res(0)`.
fn detect_for_loop_head(fun: &FunArena<CoreDX>, head_blk: u32) -> Option<bool> {
    let Option::Some(bi) = lookup_core_block_idx(fun, head_blk) else { return Option::None; };
    let blk = &fun.blocks.entries[bi].1;
    if blk.params.len() < 2usize || blk.body.len() != 1usize {
        return Option::None;
    }
    if let Inst::Op(t, args) = &blk.body[0usize].0 {
        if args.len() == 2usize && args[0usize] == Opnd::Param(0u32) && args[1usize] == Opnd::Param(1u32) {
            if t.op == CoreOp::Cmp(CmpRel::Lt, Sg::U, W::W64) {
                return Option::Some(false);
            }
            if t.op == CoreOp::Cmp(CmpRel::Le, Sg::U, W::W64) {
                return Option::Some(true);
            }
        }
    }
    Option::None
}

fn term_fvars_in_binds(ctx: &SpecElabCtx, t: TermId, binds: &[CoreBind], fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 {
        return false;
    }
    let next = fuel - 1u32;
    match ctx.arena.term_node(t) {
        TermNode::FVar(fv) => {
            for i in 0usize..binds.len() {
                if binds[i].fv == fv {
                    return true;
                }
            }
            false
        }
        TermNode::App { fun: f, arg: a } => {
            term_fvars_in_binds(ctx, f, binds, next) && term_fvars_in_binds(ctx, a, binds, next)
        }
        TermNode::Lam { dom: ty, body: b, .. } | TermNode::ForallE { dom: ty, body: b, .. } => {
            term_fvars_in_binds(ctx, ty, binds, next) && term_fvars_in_binds(ctx, b, binds, next)
        }
        TermNode::LetE { ty, val: v, body: b } => {
            term_fvars_in_binds(ctx, ty, binds, next)
                && term_fvars_in_binds(ctx, v, binds, next)
                && term_fvars_in_binds(ctx, b, binds, next)
        }
        TermNode::Proj { expr: e, .. } => term_fvars_in_binds(ctx, e, binds, next),
        _ => true,
    }
}

fn assume_core_expr_conjuncts(
    ctx: &mut SpecElabCtx,
    core_out: &CoreElabOutput,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    p_terms: &[TermId],
    p_tys: &[TyIx],
    ret_term: Option<TermId>,
    expr: &CoreExpr,
    fuel: u32,
) with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    if let CoreExpr::Op(SpecOp::And, args) = expr {
        if args.len() >= 2usize {
            assume_core_expr_conjuncts(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[0usize], fuel - 1u32);
            assume_core_expr_conjuncts(ctx, core_out, fun, env, p_terms, p_tys, ret_term, &args[1usize], fuel - 1u32);
            return;
        }
    }
    if let Option::Some(p) = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, ret_term, expr, true, 32u32) {
        let mut parts = Vec::<TermId>::new();
        collect_conjuncts_cs(ctx, p, &mut parts, 12u32);
        for pi in 0usize..parts.len() {
            let _ = env.assume_prop(ctx, parts[pi]);
        }
    }
}

fn try_prove_core_expr_conjuncts(
    ctx: &mut SpecElabCtx,
    core_out: &CoreElabOutput,
    fid: FunId,
    fn_name: &str,
    tag: &str,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    p_terms: &[TermId],
    p_tys: &[TyIx],
    expr: &CoreExpr,
    sseq: &mut u64,
    shashes: &mut Vec<(FunId, u32, DeclHash)>,
    proved_idx: &mut Vec<usize>,
    cur_slot: &mut usize,
    fuel: u32,
) with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    if let CoreExpr::Op(SpecOp::And, args) = expr {
        if args.len() >= 2usize {
            try_prove_core_expr_conjuncts(ctx, core_out, fid, fn_name, tag, fun, env, p_terms, p_tys, &args[0usize], sseq, shashes, proved_idx, cur_slot, fuel - 1u32);
            try_prove_core_expr_conjuncts(ctx, core_out, fid, fn_name, tag, fun, env, p_terms, p_tys, &args[1usize], sseq, shashes, proved_idx, cur_slot, fuel - 1u32);
            return;
        }
    }
    let my_slot = *cur_slot;
    *cur_slot += 1usize;
    if let Option::Some(p) = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, Option::None, expr, true, 32u32) {
        let mut parts = Vec::<TermId>::new();
        collect_conjuncts_cs(ctx, p, &mut parts, 12u32);
        let mut all_ok = parts.len() > 0usize;
        for pi in 0usize..parts.len() {
            if prove_and_emit_core_site(ctx, fid, fn_name, tag, Option::None, sseq, env, parts[pi], shashes).is_err() {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            proved_idx.push(my_slot);
        }
    }
}

fn assume_proved_core_expr_conjuncts(
    ctx: &mut SpecElabCtx,
    core_out: &CoreElabOutput,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    p_terms: &[TermId],
    p_tys: &[TyIx],
    expr: &CoreExpr,
    proved_idx: &[usize],
    cur_slot: &mut usize,
    fuel: u32,
) with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    if let CoreExpr::Op(SpecOp::And, args) = expr {
        if args.len() >= 2usize {
            assume_proved_core_expr_conjuncts(ctx, core_out, fun, env, p_terms, p_tys, &args[0usize], proved_idx, cur_slot, fuel - 1u32);
            assume_proved_core_expr_conjuncts(ctx, core_out, fun, env, p_terms, p_tys, &args[1usize], proved_idx, cur_slot, fuel - 1u32);
            return;
        }
    }
    let my_slot = *cur_slot;
    *cur_slot += 1usize;
    let mut is_proved = false;
    for i in 0usize..proved_idx.len() {
        if proved_idx[i] == my_slot {
            is_proved = true;
            break;
        }
    }
    if !is_proved {
        return;
    }
    if let Option::Some(p) = lower_core_expr_to_cic(ctx, core_out, fun, env, p_terms, p_tys, Option::None, expr, true, 32u32) {
        let mut parts = Vec::<TermId>::new();
        collect_conjuncts_cs(ctx, p, &mut parts, 12u32);
        for pi in 0usize..parts.len() {
            let _ = env.assume_prop(ctx, parts[pi]);
        }
    }
}

struct EdgeArrival {
    from_blk: u32,
    env: CoreEnv,
    arg_terms: Vec<TermId>,
    path_props: Vec<TermId>,
    proved_inv_slots: Vec<usize>,
}

impl Drop for EdgeArrival {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let EdgeArrival { from_blk: _, env, arg_terms, path_props, proved_inv_slots } = self;
        let _ = (env, arg_terms, path_props, proved_inv_slots);
    }
}

fn propagate_core_edge(
    ctx_p: &mut SpecElabCtx,
    core_out: &CoreElabOutput,
    fid: FunId,
    fn_name: &str,
    fun: &FunArena<CoreDX>,
    from_blk: u32,
    p_terms: &[TermId],
    r_terms: &[TermId],
    visited_blks: &[bool],
    edge: &Edge<CoreDX>,
    edge_env: CoreEnv,
    edge_path_props: Vec<TermId>,
    arrs: &mut Vec<Vec<EdgeArrival>>,
    sseq: &mut u64,
    shashes: &mut Vec<(FunId, u32, DeclHash)>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let mut e_args = Vec::<TermId>::with_capacity(edge.args.len());
    for ai in 0usize..edge.args.len() {
        e_args.push(core_opnd_term(ctx_p, &edge.args[ai], p_terms, r_terms));
    }
    let Option::Some(tbi) = lookup_core_block_idx(fun, edge.to) else {
        return Result::Ok(());
    };
    if !visited_blks[tbi] {
        let mut proved_inv_slots = Vec::<usize>::new();
        if let Option::Some(hi) = lookup_core_head_idx(fun, edge.to) {
            let hspec: &HeadSpec = &fun.spec.heads.entries[hi].1;
            let tgt_tys = fun.blocks.entries[tbi].1.params.as_slice();
            let mut chk_env = edge_env.clone_env();
            let mut slot_cursor: usize = 0usize;
            for ci in 0usize..hspec.inv.len() {
                try_prove_core_expr_conjuncts(
                    ctx_p,
                    core_out,
                    fid,
                    fn_name,
                    "inv_init",
                    fun,
                    &mut chk_env,
                    e_args.as_slice(),
                    tgt_tys,
                    &hspec.inv[ci].expr,
                    sseq,
                    shashes,
                    &mut proved_inv_slots,
                    &mut slot_cursor,
                    16u32,
                );
            }
        }
        arrs[tbi].push(EdgeArrival {
            from_blk,
            env: edge_env,
            arg_terms: e_args,
            path_props: edge_path_props,
            proved_inv_slots,
        });
    }
    Result::Ok(())
}

/// Verifies every safety site in a single non-`trap` `FunArena<CoreDX>`, using `shape_function`,
/// `build_dom_tree`, and `build_fun_obs_plan` directly over `Core₀`.
fn prove_core_fun_safety(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    fi: usize,
    site_hashes: &mut Vec<(FunId, u32, DeclHash)>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let fid = core_out.prog.funs.entries[fi].0;
    let fun = &core_out.prog.funs.entries[fi].1;
    let fn_name = short_fn_name_from_core(core_out, fid, fi);

    // 1. Run real `compiler/model/{shape,dom,slice,obligations}.tl` over `fun`!
    let mut hir_item_opt: Option<HirItemId> = Option::None;
    for ii in 0usize..core_out.item_funs.len() {
        if core_out.item_funs[ii].1 == fid {
            hir_item_opt = Option::Some(core_out.item_funs[ii].0);
            break;
        }
    }
    let fun_nm = Name::str1(fn_name.as_str());
    let shape_res = handle {
        shape_function(hir, fid, fun_nm, hir_item_opt, fun)
    } with {
        Steps::tick(_n) => { resume }
    };
    let Result::Ok(shape) = shape_res else {
        return Result::Err(SpecElabErr::ProofFailed {
            law_name: fn_name.clone(),
            detail: String::from_str("shape_function rejected Core0 CFG"),
        });
    };

    // `with trap` functions keep all runtime trap checks (0 `NoTrap` citations emitted).
    if fun.spec.contract.rows.has_trap {
        return Result::Ok(());
    }

    let Option::Some(ebi) = lookup_core_block_idx(fun, fun.entry) else {
        return Result::Ok(());
    };
    let entry_blk = &fun.blocks.entries[ebi].1;

    // 2. Build entry `CoreEnv` with parameter `FVar`s, machine-type bounds, and `requires` clauses.
    let mut entry_env = CoreEnv::new();
    let _ = entry_env.ensure_sym_len_fn(ctx);
    let mut entry_p_terms = Vec::<TermId>::with_capacity(entry_blk.params.len());
    for pi in 0usize..entry_blk.params.len() {
        let pt = entry_env.fresh_for_core_ty(ctx, fun, entry_blk.params[pi]);
        entry_p_terms.push(pt);
    }
    for ci in 0usize..fun.spec.contract.pre.len() {
        assume_core_expr_conjuncts(
            ctx,
            core_out,
            fun,
            &mut entry_env,
            entry_p_terms.as_slice(),
            entry_blk.params.as_slice(),
            Option::None,
            &fun.spec.contract.pre[ci].expr,
            16u32,
        );
    }

    // 3. Compute dense block index & per-block incoming edge arrival lists across the whole function.
    let nblks = fun.blocks.entries.len();
    let mut all_fun_blks = Vec::<u32>::with_capacity(nblks);
    let mut arrivals = Vec::<Vec<EdgeArrival>>::with_capacity(nblks);
    let mut blk_exit_envs = Vec::<Option<CoreEnv>>::with_capacity(nblks);
    for bi in 0usize..nblks {
        all_fun_blks.push(fun.blocks.entries[bi].0);
        arrivals.push(Vec::new());
        blk_exit_envs.push(Option::None);
    }
    // Seed entry block with initial `entry_env` & `entry_p_terms`.
    arrivals[ebi].push(EdgeArrival {
        from_blk: fun.entry,
        env: entry_env,
        arg_terms: entry_p_terms,
        path_props: Vec::new(),
        proved_inv_slots: Vec::new(),
    });

    let mut site_seq: u64 = 0u64;

    // 4. Walk every region in `shape.regions` in multi-pass RPO worklist order so post-loop
    //    and nested-loop exit blocks are NEVER skipped before their loop heads run!
    let mut visited_blks = Vec::<bool>::with_capacity(nblks);
    for _ in 0usize..nblks { visited_blks.push(false); }

    let max_passes = shape.regions.len() + 2usize;
    for _pass in 0usize..max_passes {
        let mut visited_any = false;
        for ri in 0usize..shape.regions.len() {
            let reg = &shape.regions[ri];
            let dom_tree = handle {
                build_dom_tree(reg)
            } with {
                Steps::tick(_n) => { resume }
            };

            for rpo_i in 0usize..reg.rpo_blocks.len() {
                let blk_id = reg.rpo_blocks[rpo_i];
                let Option::Some(bi) = lookup_core_block_idx(fun, blk_id) else { continue; };
                if visited_blks[bi] { continue; }
                if arrivals[bi].len() == 0usize { continue; }
                visited_blks[bi] = true;
                visited_any = true;

                let blk = &fun.blocks.entries[bi].1;
                let is_loop_head = lookup_core_head_idx(fun, blk_id).is_some();

                // Build `cur_env` and `p_terms` for `blk_id`.
                let (mut cur_env, p_terms): (CoreEnv, Vec<TermId>) = if is_loop_head {
                    let base_env = arrivals[bi][0usize].env.clone_env();
                    let mut lenv = base_env;
                    let mut lparams = Vec::<TermId>::with_capacity(blk.params.len());
                    let entry_args_ref: &[TermId] = arrivals[bi][0usize].arg_terms.as_slice();
                    let dom_loop_blks = collect_dominated_loop_blocks(fun, blk_id);
                    let loop_inv_flags = compute_loop_param_invariance(core_out, fid, fun, blk_id, dom_loop_blks.as_slice());
                    for pi in 0usize..blk.params.len() {
                        let (is_inv, keeps_len) = if pi < loop_inv_flags.len() { loop_inv_flags[pi] } else { (false, false) };
                        if is_inv && pi < entry_args_ref.len() {
                            lparams.push(entry_args_ref[pi]);
                        } else {
                            let hv = lenv.fresh_for_core_ty(ctx, fun, blk.params[pi]);
                            if keeps_len && pi < entry_args_ref.len() {
                                lenv.assume_same_len(ctx, hv, entry_args_ref[pi]);
                            }
                            lparams.push(hv);
                        }
                    }
                    // Structural `for`-loop lower bound: `lo <= Param(0)`.
                    if detect_for_loop_head(fun, blk_id).is_some() && entry_args_ref.len() >= 1usize && lparams.len() >= 1usize {
                        let _ = lenv.assume_prop(ctx, ctx.mk_app2(ctx.base.nat_le, entry_args_ref[0usize], lparams[0usize]));
                    }
                    // Assume ONLY invariant conjuncts whose `inv_init` CIC proof succeeded on loop entry!
                    if let Option::Some(hi) = lookup_core_head_idx(fun, blk_id) {
                        let hspec: &HeadSpec = &fun.spec.heads.entries[hi].1;
                        let proved_slots = arrivals[bi][0usize].proved_inv_slots.as_slice();
                        let mut slot_cursor: usize = 0usize;
                        for ci in 0usize..hspec.inv.len() {
                            assume_proved_core_expr_conjuncts(
                                ctx,
                                core_out,
                                fun,
                                &mut lenv,
                                lparams.as_slice(),
                                blk.params.as_slice(),
                                &hspec.inv[ci].expr,
                                proved_slots,
                                &mut slot_cursor,
                                16u32,
                            );
                        }
                    }
                    (lenv, lparams)
            } else if arrivals[bi].len() == 0usize {
                // Unreachable block (e.g., all predecessors were dead or returned): skip!
                continue;
            } else if arrivals[bi].len() == 1usize {
                let mut aenv = arrivals[bi][0usize].env.clone_env();
                let mut ap = Vec::<TermId>::with_capacity(blk.params.len());
                for pi in 0usize..blk.params.len() {
                    if pi < arrivals[bi][0usize].arg_terms.len() {
                        ap.push(arrivals[bi][0usize].arg_terms[pi]);
                    } else {
                        ap.push(aenv.fresh_for_core_ty(ctx, fun, blk.params[pi]));
                    }
                }
                (aenv, ap)
            } else {
                // Multi-predecessor join: start from immediate dominator's environment (never exponential!),
                // keep any block param agreed upon by all incoming edges, reconstruct short-circuit `&&`/`||`
                // boolean propositions on 2-predecessor Bool joins, and havoc other differing params.
                let mut menv = if rpo_i < dom_tree.nodes.len() {
                    if let Option::Some(ir) = dom_tree.nodes[rpo_i].idom_rpo {
                        let idom_rpo = ir as usize;
                        if idom_rpo < reg.rpo_blocks.len() && idom_rpo != rpo_i {
                            match lookup_core_block_idx(fun, reg.rpo_blocks[idom_rpo]) {
                                Option::Some(dbi) => match &blk_exit_envs[dbi] {
                                    Option::Some(de) => de.clone_env(),
                                    Option::None => arrivals[bi][0usize].env.clone_env(),
                                },
                                Option::None => arrivals[bi][0usize].env.clone_env(),
                            }
                        } else {
                            arrivals[bi][0usize].env.clone_env()
                        }
                    } else {
                        arrivals[bi][0usize].env.clone_env()
                    }
                } else {
                    arrivals[bi][0usize].env.clone_env()
                };
                let mut mp = Vec::<TermId>::with_capacity(blk.params.len());
                for pi in 0usize..blk.params.len() {
                    let mut all_same = pi < arrivals[bi][0usize].arg_terms.len();
                    let first_t = if all_same { arrivals[bi][0usize].arg_terms[pi] } else { ctx.arena.nat_lit(0u64) };
                    if all_same {
                        for ai in 1usize..arrivals[bi].len() {
                            if pi >= arrivals[bi][ai].arg_terms.len() || arrivals[bi][ai].arg_terms[pi] != first_t {
                                all_same = false;
                                break;
                            }
                        }
                    }
                    if all_same {
                        mp.push(first_t);
                    } else {
                        let hv = menv.fresh_for_core_ty(ctx, fun, blk.params[pi]);
                        // Short-circuit `&&` / `||` reconstruction on 2-predecessor Bool joins!
                        if arrivals[bi].len() == 2usize
                            && pi < arrivals[bi][0usize].arg_terms.len()
                            && pi < arrivals[bi][1usize].arg_terms.len()
                        {
                            let is_bool_p = match fun.spec.types.get(blk.params[pi].index() as usize) {
                                Option::Some(TyShape::Bool) => true,
                                _ => false,
                            };
                            if is_bool_p {
                                let a0 = arrivals[bi][0usize].arg_terms[pi];
                                let a1 = arrivals[bi][1usize].arg_terms[pi];
                                // Check `&&` join (one edge passes `false`, the other passes `b_term`).
                                let and_other: Option<usize> = if a0 == ctx.base.bool_false {
                                    Option::Some(1usize)
                                } else if a1 == ctx.base.bool_false {
                                    Option::Some(0usize)
                                } else {
                                    Option::None
                                };
                                if let Option::Some(oi) = and_other {
                                    let b_term = arrivals[bi][oi].arg_terms[pi];
                                    let mut flat_parts = Vec::<TermId>::new();
                                    let mut all_captured = true;
                                    for ppi in 0usize..arrivals[bi][oi].path_props.len() {
                                        let pp = arrivals[bi][oi].path_props[ppi];
                                        if term_fvars_in_binds(ctx, pp, menv.binds.as_slice(), 24u32) {
                                            push_unique_conjuncts_cs(ctx, pp, &mut flat_parts);
                                        } else {
                                            all_captured = false;
                                        }
                                    }
                                    let mut b_captured = false;
                                    if let Option::Some(bp) = arrivals[bi][oi].env.lookup_bool_prop(b_term) {
                                        if let Option::Some(btp) = bp.true_opt() {
                                            if term_fvars_in_binds(ctx, btp, menv.binds.as_slice(), 24u32) {
                                                push_unique_conjuncts_cs(ctx, btp, &mut flat_parts);
                                                b_captured = true;
                                            }
                                        }
                                    }
                                    if !b_captured {
                                        all_captured = false;
                                    }
                                    let mut conj_opt: Option<TermId> = Option::None;
                                    for fi in 0usize..flat_parts.len() {
                                        conj_opt = match conj_opt {
                                            Option::None => Option::Some(flat_parts[fi]),
                                            Option::Some(acc) => Option::Some(ctx.mk_app2(ctx.base.and_c, acc, flat_parts[fi])),
                                        };
                                    }
                                    if let Option::Some(conj) = conj_opt {
                                        // Only emit `false_prop = Not(conj)` when EVERY conjunct of `a && b` was
                                        // captured; otherwise `!(a && b)` does NOT imply `!a`!
                                        let false_p = if all_captured {
                                            Option::Some(ctx.arena.app(ctx.base.not_c, conj))
                                        } else {
                                            Option::None
                                        };
                                        menv.bool_props.push(mk_core_bool_prop(hv, Option::Some(conj), false_p));
                                    }
                                } else {
                                    // Check `||` join (one edge passes `true`, the other passes `b_term`).
                                    let or_other: Option<usize> = if a0 == ctx.base.bool_true {
                                        Option::Some(1usize)
                                    } else if a1 == ctx.base.bool_true {
                                        Option::Some(0usize)
                                    } else {
                                        Option::None
                                    };
                                    if let Option::Some(oi) = or_other {
                                        let b_term = arrivals[bi][oi].arg_terms[pi];
                                        let mut fconj_opt: Option<TermId> = Option::None;
                                        for ppi in 0usize..arrivals[bi][oi].path_props.len() {
                                            let pp = arrivals[bi][oi].path_props[ppi];
                                            if term_fvars_in_binds(ctx, pp, menv.binds.as_slice(), 24u32) {
                                                fconj_opt = match fconj_opt {
                                                    Option::None => Option::Some(pp),
                                                    Option::Some(acc) => Option::Some(ctx.mk_app2(ctx.base.and_c, acc, pp)),
                                                };
                                            }
                                        }
                                        if let Option::Some(bp) = arrivals[bi][oi].env.lookup_bool_prop(b_term) {
                                            if let Option::Some(bfp) = bp.false_opt() {
                                                if term_fvars_in_binds(ctx, bfp, menv.binds.as_slice(), 24u32) {
                                                    fconj_opt = match fconj_opt {
                                                        Option::None => Option::Some(bfp),
                                                        Option::Some(acc) => Option::Some(ctx.mk_app2(ctx.base.and_c, acc, bfp)),
                                                    };
                                                }
                                            }
                                        }
                                        if let Option::Some(fconj) = fconj_opt {
                                            menv.bool_props.push(mk_core_bool_prop(hv, Option::None, Option::Some(fconj)));
                                        }
                                    }
                                }
                            }
                        }
                        // Multi-predecessor constant range tightening for `Word` join parameters
                        // (e.g., `if cond { 1usize } else { 0usize }` -> `0 <= hv && hv <= 1`).
                        if core_ty_word(fun, blk.params[pi]).is_some() && arrivals[bi].len() >= 2usize {
                            let mut all_lits = true;
                            let mut min_v: u64 = 18446744073709551615u64;
                            let mut max_v: u64 = 0u64;
                            for ai in 0usize..arrivals[bi].len() {
                                if pi < arrivals[bi][ai].arg_terms.len() {
                                    let norm_a = ctx.normalize_term(arrivals[bi][ai].arg_terms[pi], 4u32);
                                    match ctx.try_nat_lit(norm_a) {
                                        Option::Some(v) => {
                                            if v < min_v { min_v = v; }
                                            if v > max_v { max_v = v; }
                                        }
                                        Option::None => { all_lits = false; break; }
                                    }
                                } else {
                                    all_lits = false;
                                    break;
                                }
                            }
                            if all_lits && min_v <= max_v {
                                if min_v > 0u64 {
                                    let _ = menv.assume_prop(ctx, ctx.mk_app2(ctx.base.nat_le, ctx.arena.nat_lit(min_v), hv));
                                }
                                let _ = menv.assume_prop(ctx, ctx.mk_app2(ctx.base.nat_le, hv, ctx.arena.nat_lit(max_v)));
                            } else if arrivals[bi].len() == 2usize
                                && pi < arrivals[bi][0usize].arg_terms.len()
                                && pi < arrivals[bi][1usize].arg_terms.len()
                            {
                                // Relational 2-way join upper bounds (handles `min(a, b)`, `clamp(x, hi)`, etc.):
                                // if EVERY incoming edge proves `arg_i <= ub` for `ub in {a0, a1}`, then `hv <= ub`.
                                let a0 = arrivals[bi][0usize].arg_terms[pi];
                                let a1 = arrivals[bi][1usize].arg_terms[pi];
                                let mut cands = Vec::<TermId>::with_capacity(4usize);
                                cands.push(a0);
                                cands.push(a1);
                                // Also try folded constant upper bounds for `x + k` joins (e.g. cascaded `if` increments).
                                for kci in 0usize..2usize {
                                    let ak = if kci == 0usize { a0 } else { a1 };
                                    let (ah, aargs) = ctx.unfold_app_head(ak);
                                    if let TermNode::Const { name: anm, .. } = ctx.arena.term_node(ah) {
                                        if anm == ctx.base.nm_nat_add && aargs.len() == 2usize {
                                            if let Option::Some(kv) = ctx.try_nat_lit(aargs[1usize]) {
                                                let base_x = aargs[0usize];
                                                let mut best_c: Option<u64> = Option::None;
                                                for mhi in 0usize..menv.st.hyps.len() {
                                                    let (mhh, mha) = ctx.unfold_app_head(menv.st.hyps[mhi].prop_term);
                                                    if let TermNode::Const { name: mnm, .. } = ctx.arena.term_node(mhh) {
                                                        if mnm == ctx.base.nm_nat_le && mha.len() == 2usize && mha[0usize] == base_x {
                                                            if let Option::Some(cv) = ctx.try_nat_lit(mha[1usize]) {
                                                                let better = match best_c {
                                                                    Option::None => true,
                                                                    Option::Some(prev) => cv < prev,
                                                                };
                                                                if better { best_c = Option::Some(cv); }
                                                            }
                                                        }
                                                    }
                                                }
                                                if let Option::Some(cv) = best_c {
                                                    if cv <= 18446744073709551615u64 - kv {
                                                        cands.push(ctx.arena.nat_lit(cv + kv));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                for ci in 0usize..cands.len() {
                                    let ub = cands[ci];
                                    if term_fvars_in_binds(ctx, ub, menv.binds.as_slice(), 24u32) {
                                        let g0 = ctx.mk_app2(ctx.base.nat_le, a0, ub);
                                        let g1 = ctx.mk_app2(ctx.base.nat_le, a1, ub);
                                        if ctx.prove_goal(&mut arrivals[bi][0usize].env.st, g0, 3u32).is_ok()
                                            && ctx.prove_goal(&mut arrivals[bi][1usize].env.st, g1, 3u32).is_ok()
                                        {
                                            let _ = menv.assume_prop(ctx, ctx.mk_app2(ctx.base.nat_le, hv, ub));
                                        }
                                    }
                                }
                            }
                        }
                        // Preserve common container length across multi-predecessor joins
                        // when EVERY incoming edge proved the same root length `common_root`.
                        if arrivals[bi].len() >= 2usize && pi < arrivals[bi][0usize].arg_terms.len() {
                            let a0 = arrivals[bi][0usize].arg_terms[pi];
                            let root0_opt = match arrivals[bi][0usize].env.lookup_len_root(a0) {
                                Option::Some((rl, _)) => Option::Some(rl),
                                Option::None => Option::None,
                            };
                            if let Option::Some(common_root) = root0_opt {
                                if term_fvars_in_binds(ctx, common_root, menv.binds.as_slice(), 24u32) {
                                    let mut all_match_root = true;
                                    for ai in 1usize..arrivals[bi].len() {
                                        if pi >= arrivals[bi][ai].arg_terms.len() {
                                            all_match_root = false;
                                            break;
                                        }
                                        let aa = arrivals[bi][ai].arg_terms[pi];
                                        let matches_r = match arrivals[bi][ai].env.lookup_len_root(aa) {
                                            Option::Some((rl, _)) => rl == common_root,
                                            Option::None => {
                                                let al = menv.list_len_term(ctx, aa);
                                                al == common_root
                                            }
                                        };
                                        if !matches_r {
                                            all_match_root = false;
                                            break;
                                        }
                                    }
                                    if all_match_root {
                                        let new_l = menv.list_len_term(ctx, hv);
                                        let h_eq = menv.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, new_l, common_root));
                                        menv.len_roots.push((hv, common_root, h_eq));
                                    }
                                }
                            }
                        }
                        mp.push(hv);
                    }
                }
                (menv, mp)
            };

            let mut cur_path_props = Vec::<TermId>::new();
            if !is_loop_head && arrivals[bi].len() == 1usize {
                for ppi in 0usize..arrivals[bi][0usize].path_props.len() {
                    cur_path_props.push(arrivals[bi][0usize].path_props[ppi]);
                }
            } else if !is_loop_head && arrivals[bi].len() >= 2usize {
                // Keep any path proposition guaranteed along EVERY incoming edge (intersection).
                for ppi in 0usize..arrivals[bi][0usize].path_props.len() {
                    let cand = arrivals[bi][0usize].path_props[ppi];
                    let mut in_all = true;
                    for ai in 1usize..arrivals[bi].len() {
                        let mut found_in_ai = false;
                        for ppj in 0usize..arrivals[bi][ai].path_props.len() {
                            if arrivals[bi][ai].path_props[ppj] == cand {
                                found_in_ai = true;
                                break;
                            }
                        }
                        if !found_in_ai {
                            in_all = false;
                            break;
                        }
                    }
                    if in_all && term_fvars_in_binds(ctx, cand, cur_env.binds.as_slice(), 24u32) {
                        cur_path_props.push(cand);
                    }
                }
            }

            if prune_if_contradictory(ctx, fn_name.as_str(), &mut site_seq, &mut cur_env) {
                continue;
            }

            // 5. Step through every instruction in `blk.body`!
            let mut r_terms = Vec::<TermId>::with_capacity(blk.body.len());
            for ii in 0usize..blk.body.len() {
                let pt = Pt::new(blk_id, u32::truncate(ii));
                let sid_opt = lookup_site_id_at(fun, pt);
                let n_outs = blk.body[ii].1.len();
                let out_ty = if n_outs > 0usize { blk.body[ii].1[0usize] } else { TyIx::new(0u32) };

                // Check if this point is a `&mut` havoc boundary!
                if let Option::Some(keeps_len) = lookup_mut_havoc(core_out, fid, pt) {
                    if n_outs >= 1usize {
                        let hv = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                        if keeps_len {
                            if let Inst::Op(_, args) = &blk.body[ii].0 {
                                if args.len() >= 2usize {
                                    let old_t = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                    cur_env.assume_same_len(ctx, hv, old_t);
                                }
                            }
                        }
                        r_terms.push(hv);
                        for oi in 1usize..n_outs {
                            let extra_t = cur_env.fresh_for_core_ty(ctx, fun, blk.body[ii].1[oi]);
                            r_terms.push(extra_t);
                        }
                    }
                    continue;
                }

                let mut res_t = ctx.base.unit_val;
                match &blk.body[ii].0 {
                    Inst::Op(tagged, args) => match tagged.op {
                        CoreOp::Chk(bin, sg, w) => {
                            if sg == Sg::S {
                                return Result::Err(SpecElabErr::ProofFailed {
                                    law_name: fn_name.clone(),
                                    detail: String::from_str("signed checked arithmetic safety unproved"),
                                });
                            }
                            if args.len() < 2usize {
                                return Result::Err(SpecElabErr::ProofFailed {
                                    law_name: fn_name.clone(),
                                    detail: String::from_str("malformed CoreOp::Chk"),
                                });
                            }
                            let lt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                            let rt = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                            let mx = width_max_u64(w);
                            let bits = width_bits_u64(w);
                            match bin {
                                Bin::Add => {
                                    let sum = ctx.mk_app2(ctx.base.nat_add, lt, rt);
                                    let goal = ctx.mk_app2(ctx.base.nat_le, sum, ctx.arena.nat_lit(mx));
                                    prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "add", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                    res_t = sum;
                                }
                                Bin::Sub => {
                                    let goal = ctx.mk_app2(ctx.base.nat_le, rt, lt);
                                    prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "sub", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                    res_t = ctx.mk_app2(ctx.base.nat_sub, lt, rt);
                                }
                                Bin::Mul => {
                                    let prod = ctx.mk_app2(ctx.base.nat_mul, lt, rt);
                                    let goal = ctx.mk_app2(ctx.base.nat_le, prod, ctx.arena.nat_lit(mx));
                                    prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "mul", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                    res_t = prod;
                                }
                                Bin::Div | Bin::Rem => {
                                    let goal = ctx.mk_app2(ctx.base.nat_lt, ctx.arena.nat_lit(0u64), rt);
                                    prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "div0", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                    res_t = if bin == Bin::Div {
                                        ctx.mk_app2(ctx.base.nat_div, lt, rt)
                                    } else {
                                        ctx.mk_app2(ctx.base.nat_mod, lt, rt)
                                    };
                                }
                                Bin::Shl | Bin::Shr => {
                                    let goal = ctx.mk_app2(ctx.base.nat_lt, rt, ctx.arena.nat_lit(bits));
                                    prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "shift", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                    let rn = ctx.normalize_term(rt, 6u32);
                                    let mut exact_done = false;
                                    if let Option::Some(sh) = ctx.try_nat_lit(rn) {
                                        if sh < 64u64 {
                                            let pow2 = ctx.arena.nat_lit(1u64 << u32::truncate(sh));
                                            if bin == Bin::Shr {
                                                let div_t = ctx.mk_app2(ctx.base.nat_div, lt, pow2);
                                                let norm_d = ctx.normalize_term(div_t, 4u32);
                                                res_t = if ctx.try_nat_lit(norm_d).is_some() { norm_d } else { div_t };
                                                exact_done = true;
                                            } else {
                                                let sh_t = ctx.mk_app2(ctx.base.nat_mul, lt, pow2);
                                                let norm_s = ctx.normalize_term(sh_t, 4u32);
                                                let cand_s = if ctx.try_nat_lit(norm_s).is_some() { norm_s } else { sh_t };
                                                let fit_g = ctx.mk_app2(ctx.base.nat_le, cand_s, ctx.arena.nat_lit(mx));
                                                if ctx.prove_goal(&mut cur_env.st, fit_g, 4u32).is_ok() {
                                                    res_t = cand_s;
                                                    exact_done = true;
                                                }
                                            }
                                        }
                                    }
                                    if !exact_done {
                                        res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                    }
                                }
                                _ => {
                                    res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                }
                            }
                        }
                        CoreOp::Wrap(bin, w, _) => {
                            if args.len() >= 2usize {
                                let lt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let rt = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                let mut handled = false;
                                if bin == Bin::And {
                                    let rn = ctx.normalize_term(rt, 6u32);
                                    if let Option::Some(mask) = ctx.try_nat_lit(rn) {
                                        if mask < 0xffff_ffff_ffff_ffffu64 && ((mask + 1u64) & mask) == 0u64 {
                                            res_t = ctx.mk_app2(ctx.base.nat_mod, lt, ctx.arena.nat_lit(mask + 1u64));
                                            let le_mask = ctx.mk_app2(ctx.base.nat_le, res_t, ctx.arena.nat_lit(mask));
                                            if let Result::Ok(pf_m) = ctx.prove_goal(&mut cur_env.st, le_mask, 4u32) {
                                                ctx.assume_hyp(&mut cur_env.st, pf_m, le_mask, 4u32);
                                            }
                                            handled = true;
                                        }
                                    }
                                } else if bin == Bin::Shr {
                                    let rn = ctx.normalize_term(rt, 6u32);
                                    if let Option::Some(sh) = ctx.try_nat_lit(rn) {
                                        if sh < 64u64 {
                                            let pow2 = ctx.arena.nat_lit(1u64 << u32::truncate(sh));
                                            res_t = ctx.mk_app2(ctx.base.nat_div, lt, pow2);
                                            handled = true;
                                        }
                                    }
                                }
                                if !handled {
                                    res_t = cur_env.fresh_var(ctx, ctx.base.nat_ty);
                                    cur_env.assume_word_range(ctx, res_t, w);
                                }
                            }
                        }
                        CoreOp::Narrow(sg_f, _, sg_t, w_t) => {
                            if sg_f == Sg::S || sg_t == Sg::S {
                                return Result::Err(SpecElabErr::ProofFailed {
                                    law_name: fn_name.clone(),
                                    detail: String::from_str("signed narrow safety unproved"),
                                });
                            }
                            if args.len() >= 1usize {
                                let vt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let goal = ctx.mk_app2(ctx.base.nat_le, vt, ctx.arena.nat_lit(width_max_u64(w_t)));
                                prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "narrow", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                res_t = vt;
                            }
                        }
                        CoreOp::Widen(sg, w_f, _) => {
                            if args.len() >= 1usize {
                                let vt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                if sg == Sg::U {
                                    cur_env.assume_word_range(ctx, vt, w_f);
                                    res_t = vt;
                                } else {
                                    res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                }
                            }
                        }
                        CoreOp::Trunc(_, w_t, _) => {
                            if args.len() >= 1usize {
                                let vt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let fit_g = ctx.mk_app2(ctx.base.nat_le, vt, ctx.arena.nat_lit(width_max_u64(w_t)));
                                if ctx.prove_goal(&mut cur_env.st, fit_g, 4u32).is_ok() {
                                    res_t = vt;
                                } else {
                                    res_t = cur_env.fresh_var(ctx, ctx.base.nat_ty);
                                    cur_env.assume_word_range(ctx, res_t, w_t);
                                }
                            }
                        }
                        CoreOp::Cmp(rel, sg, _) => {
                            res_t = cur_env.fresh_var(ctx, ctx.base.bool_ty);
                            if args.len() >= 2usize && sg == Sg::U {
                                let lt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let rt = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                let prop_t = match rel {
                                    CmpRel::Eq => ctx.mk_eq(ctx.base.nat_ty, lt, rt),
                                    CmpRel::Ne => ctx.arena.app(ctx.base.not_c, ctx.mk_eq(ctx.base.nat_ty, lt, rt)),
                                    CmpRel::Lt => ctx.mk_app2(ctx.base.nat_lt, lt, rt),
                                    CmpRel::Le => ctx.mk_app2(ctx.base.nat_le, lt, rt),
                                };
                                let not_p = ctx.arena.app(ctx.base.not_c, prop_t);
                                cur_env.bool_props.push(mk_core_bool_prop(res_t, Option::Some(prop_t), Option::Some(not_p)));
                            }
                        }
                        CoreOp::BNot => {
                            res_t = cur_env.fresh_var(ctx, ctx.base.bool_ty);
                            if args.len() >= 1usize {
                                let at = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                if let Option::Some(bp) = cur_env.lookup_bool_prop(at) {
                                    cur_env.bool_props.push(mk_core_bool_prop(res_t, bp.false_opt(), bp.true_opt()));
                                }
                            }
                        }
                        CoreOp::Len => {
                            if args.len() >= 1usize {
                                let bt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                res_t = cur_env.list_len_term(ctx, bt);
                                cur_env.assume_word_range(ctx, res_t, W::W64);
                            }
                        }
                        CoreOp::Index | CoreOp::IndexU(_) => {
                            if args.len() >= 2usize {
                                let bt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let it = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                let len_t = cur_env.list_len_term(ctx, bt);
                                let goal = ctx.mk_app2(ctx.base.nat_lt, it, len_t);
                                prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "bounds", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                if cur_env.is_list_term(ctx, bt) {
                                    let mut known_elem: Option<TermId> = Option::None;
                                    if let Option::Some(k_idx) = ctx.try_nat_lit(it) {
                                        let mut aei = cur_env.arr_elems.len();
                                        while aei > 0usize decreases aei {
                                            aei -= 1usize;
                                            if cur_env.arr_elems[aei].0 == bt && cur_env.arr_elems[aei].1 == k_idx {
                                                known_elem = Option::Some(cur_env.arr_elems[aei].2);
                                                break;
                                            }
                                        }
                                    }
                                    if let Option::Some(ke) = known_elem {
                                        res_t = ke;
                                    } else {
                                        ctx.ensure_list_helpers();
                                        let elem_val = ctx.mk_app4(ctx.helpers.list_get_def, ctx.base.nat_ty, bt, it, ctx.arena.nat_lit(0u64));
                                        let mut used_eb = false;
                                        for ebi in 0usize..cur_env.elem_bounds.len() {
                                            if cur_env.elem_bounds[ebi].list_term == bt {
                                                let pf_el = ctx.arena.app(cur_env.elem_bounds[ebi].h_elem_term, it);
                                                let prop_el = ctx.mk_app2(ctx.base.nat_le, elem_val, ctx.arena.nat_lit(cur_env.elem_bounds[ebi].max_val));
                                                ctx.assume_hyp(&mut cur_env.st, pf_el, prop_el, 4u32);
                                                used_eb = true;
                                                break;
                                            }
                                        }
                                        if !used_eb {
                                            if let Option::Some(ow) = core_ty_word(fun, out_ty) {
                                                cur_env.assume_word_range(ctx, elem_val, ow);
                                            }
                                        }
                                        res_t = elem_val;
                                    }
                                } else {
                                    res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                }
                            }
                        }
                        CoreOp::Update => {
                            if args.len() >= 2usize {
                                let bt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let it = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                let len_t = cur_env.list_len_term(ctx, bt);
                                let goal = ctx.mk_app2(ctx.base.nat_lt, it, len_t);
                                prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "bounds", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                let new_len = cur_env.list_len_term(ctx, res_t);
                                let _ = cur_env.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, new_len, len_t));
                            }
                        }
                        CoreOp::SubSlice => {
                            if args.len() >= 3usize {
                                let bt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let lot = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                let hit = core_opnd_term(ctx, &args[2usize], p_terms.as_slice(), r_terms.as_slice());
                                let len_t = cur_env.list_len_term(ctx, bt);
                                let g1 = ctx.mk_app2(ctx.base.nat_le, lot, hit);
                                let g2 = ctx.mk_app2(ctx.base.nat_le, hit, len_t);
                                let goal = ctx.mk_app2(ctx.base.and_c, g1, g2);
                                prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "subslice", sid_opt, &mut site_seq, &mut cur_env, goal, site_hashes)?;
                                res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                let new_len = cur_env.list_len_term(ctx, res_t);
                                let _ = cur_env.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, new_len, ctx.mk_app2(ctx.base.nat_sub, hit, lot)));
                            }
                        }
                        CoreOp::ArrSplat(n) => {
                            ctx.ensure_list_helpers();
                            let list_ty = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
                            res_t = cur_env.fresh_var(ctx, list_ty);
                            let ew = match fun.spec.types.get(out_ty.index() as usize) {
                                Option::Some(TyShape::Arr(el, _)) => core_ty_word(fun, *el),
                                _ => Option::None,
                            };
                            cur_env.assume_list_meta(ctx, res_t, ew, Option::Some(n as u64));
                        }
                        CoreOp::Make(cty, discr) => {
                            match fun.spec.types.get(cty.index() as usize) {
                                Option::Some(TyShape::Arr(el, arr_n)) => {
                                    ctx.ensure_list_helpers();
                                    let list_ty = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
                                    res_t = cur_env.fresh_var(ctx, list_ty);
                                    let cnt = if *arr_n > 0u64 { *arr_n } else { args.len() as u64 };
                                    cur_env.assume_list_meta(ctx, res_t, core_ty_word(fun, *el), Option::Some(cnt));
                                    for ai in 0usize..args.len() {
                                        let at = core_opnd_term(ctx, &args[ai], p_terms.as_slice(), r_terms.as_slice());
                                        cur_env.arr_elems.push((res_t, ai as u64, at));
                                    }
                                }
                                _ => {
                                    res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                    for ai in 0usize..args.len() {
                                        let at = core_opnd_term(ctx, &args[ai], p_terms.as_slice(), r_terms.as_slice());
                                        let aty = core_opnd_ty(blk, &args[ai]);
                                        cur_env.fields.push(CoreFieldVal {
                                            base_term: res_t,
                                            field_idx: u32::truncate(ai),
                                            val_term: at,
                                            val_ty: aty,
                                        });
                                    }
                                    if args.len() == 0usize && discr > 0u64 {
                                        cur_env.fields.push(CoreFieldVal {
                                            base_term: res_t,
                                            field_idx: 0u32,
                                            val_term: ctx.arena.nat_lit(discr),
                                            val_ty: TyIx::new(0u32),
                                        });
                                    }
                                }
                            }
                        }
                        CoreOp::Tag => {
                            if args.len() >= 1usize {
                                let bt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let bty = core_opnd_ty(blk, &args[0usize]);
                                res_t = cur_env.get_or_fresh_field(ctx, fun, bt, bty, 0u32, out_ty);
                            }
                        }
                        CoreOp::Get(fidx) | CoreOp::Take(fidx) => {
                            if args.len() >= 1usize {
                                let bt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let bty = core_opnd_ty(blk, &args[0usize]);
                                res_t = cur_env.get_or_fresh_field(ctx, fun, bt, bty, fidx, out_ty);
                            }
                        }
                        CoreOp::SetField(fidx) => {
                            res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                            if args.len() >= 2usize {
                                let bt = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let nt = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                let nty = core_opnd_ty(blk, &args[1usize]);
                                let flen = cur_env.fields.len();
                                for fvi in 0usize..flen {
                                    let fv = cur_env.fields[fvi];
                                    if fv.base_term == bt && fv.field_idx != fidx {
                                        cur_env.fields.push(CoreFieldVal {
                                            base_term: res_t,
                                            field_idx: fv.field_idx,
                                            val_term: fv.val_term,
                                            val_ty: fv.val_ty,
                                        });
                                    }
                                }
                                cur_env.fields.push(CoreFieldVal {
                                    base_term: res_t,
                                    field_idx: fidx,
                                    val_term: nt,
                                    val_ty: nty,
                                });
                            }
                        }
                        CoreOp::Select => {
                            if args.len() >= 3usize {
                                let ct = core_opnd_term(ctx, &args[0usize], p_terms.as_slice(), r_terms.as_slice());
                                let tt = core_opnd_term(ctx, &args[1usize], p_terms.as_slice(), r_terms.as_slice());
                                let et = core_opnd_term(ctx, &args[2usize], p_terms.as_slice(), r_terms.as_slice());
                                let mut built_ite = false;
                                if let Option::Some(bp) = cur_env.lookup_bool_prop(ct) {
                                    if let Option::Some(cp) = bp.true_opt() {
                                        if let Option::Some(cd) = ctx.build_decidable(cp, 8u32) {
                                            res_t = ctx.mk_app5(ctx.base.ite_1, ctx.base.nat_ty, cp, cd, tt, et);
                                            if let Option::Some(ow) = core_ty_word(fun, out_ty) {
                                                cur_env.assume_word_range(ctx, res_t, ow);
                                            }
                                            built_ite = true;
                                        }
                                    }
                                }
                                if !built_ite {
                                    res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                }
                            }
                        }
                        _ => {
                            res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                        }
                    },
                    Inst::Call(callee, args) => {
                        let mut arg_ts = Vec::<TermId>::with_capacity(args.len());
                        let mut arg_tys = Vec::<TyIx>::with_capacity(args.len());
                        for ai in 0usize..args.len() {
                            arg_ts.push(core_opnd_term(ctx, &args[ai], p_terms.as_slice(), r_terms.as_slice()));
                            arg_tys.push(core_opnd_ty(blk, &args[ai]));
                        }
                        match *callee {
                            Callee::Direct(callee_fid) => {
                                if let Option::Some(cfi) = lookup_core_fun_idx(core_out, callee_fid) {
                                    let callee_fun = &core_out.prog.funs.entries[cfi].1;
                                    // Prove EVERY `requires` clause of `callee_fun`!
                                    for ci in 0usize..callee_fun.spec.contract.pre.len() {
                                        let c_tys: &[TyIx] = match lookup_core_block_idx(callee_fun, callee_fun.entry) {
                                            Option::Some(cebi) => callee_fun.blocks.entries[cebi].1.params.as_slice(),
                                            Option::None => arg_tys.as_slice(),
                                        };
                                        let req_t = match lower_core_expr_to_cic(
                                            ctx,
                                            core_out,
                                            callee_fun,
                                            &mut cur_env,
                                            arg_ts.as_slice(),
                                            c_tys,
                                            Option::None,
                                            &callee_fun.spec.contract.pre[ci].expr,
                                            true,
                                            32u32,
                                        ) {
                                            Option::Some(p) => p,
                                            Option::None => {
                                                let mut msg = String::from_str("callee requires clause unexpressible in Core0 safety fragment (callee=");
                                                msg.push_str(short_fn_name_from_core(core_out, callee_fid, cfi).as_str());
                                                msg.push(')');
                                                return Result::Err(SpecElabErr::ProofFailed {
                                                    law_name: fn_name.clone(),
                                                    detail: msg,
                                                });
                                            }
                                        };
                                        prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "pre", sid_opt, &mut site_seq, &mut cur_env, req_t, site_hashes)?;
                                    }
                                    res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                    // Instantiate callee's verified `ensures` (`post`) clauses on `res_t`!
                                    if callee_fun.spec.contract.post.len() > 0usize {
                                        let c_tys: &[TyIx] = match lookup_core_block_idx(callee_fun, callee_fun.entry) {
                                            Option::Some(cebi) => callee_fun.blocks.entries[cebi].1.params.as_slice(),
                                            Option::None => arg_tys.as_slice(),
                                        };
                                        for pci in 0usize..callee_fun.spec.contract.post.len() {
                                            assume_core_expr_conjuncts(
                                                ctx,
                                                core_out,
                                                callee_fun,
                                                &mut cur_env,
                                                arg_ts.as_slice(),
                                                c_tys,
                                                Option::Some(res_t),
                                                &callee_fun.spec.contract.post[pci].expr,
                                                16u32,
                                            );
                                        }
                                    }
                                } else {
                                    res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                }
                            }
                            Callee::Extern(eid) => {
                                // Zero short-name extern string magic: check only declared
                                // `ExternSig.contract` clauses in `core_out.prog.externs`!
                                let mut matched_ei: Option<usize> = Option::None;
                                for ei in 0usize..core_out.prog.externs.entries.len() {
                                    if core_out.prog.externs.entries[ei].0.raw() == eid.raw() {
                                        matched_ei = Option::Some(ei);
                                        let esig = &core_out.prog.externs.entries[ei].1;
                                        for ci in 0usize..esig.contract.pre.len() {
                                            let req_t = match lower_core_expr_to_cic(
                                                ctx,
                                                core_out,
                                                fun,
                                                &mut cur_env,
                                                arg_ts.as_slice(),
                                                arg_tys.as_slice(),
                                                Option::None,
                                                &esig.contract.pre[ci].expr,
                                                true,
                                                32u32,
                                            ) {
                                                Option::Some(p) => p,
                                                Option::None => {
                                                    return Result::Err(SpecElabErr::ProofFailed {
                                                        law_name: fn_name.clone(),
                                                        detail: String::from_str("extern requires clause unexpressible in Core0 safety fragment"),
                                                    });
                                                }
                                            };
                                            prove_and_emit_core_site(ctx, fid, fn_name.as_str(), "pre", sid_opt, &mut site_seq, &mut cur_env, req_t, site_hashes)?;
                                        }
                                        break;
                                    }
                                }
                                res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                                // Instantiate declared extern `post` (`ensures`) clauses from `core_out.prog.externs`!
                                if let Option::Some(ei) = matched_ei {
                                    let esig = &core_out.prog.externs.entries[ei].1;
                                    for pci in 0usize..esig.contract.post.len() {
                                        assume_core_expr_conjuncts(
                                            ctx,
                                            core_out,
                                            fun,
                                            &mut cur_env,
                                            arg_ts.as_slice(),
                                            arg_tys.as_slice(),
                                            Option::Some(res_t),
                                            &esig.contract.post[pci].expr,
                                            16u32,
                                        );
                                    }
                                }
                            }
                        }
                    }
                    Inst::CallInd(_, _) => {
                        res_t = cur_env.fresh_for_core_ty(ctx, fun, out_ty);
                    }
                }
                if n_outs >= 1usize {
                    r_terms.push(res_t);
                    for oi in 1usize..n_outs {
                        let extra_t = cur_env.fresh_for_core_ty(ctx, fun, blk.body[ii].1[oi]);
                        r_terms.push(extra_t);
                    }
                }
            }

            // Save block exit environment for immediate-dominator lookups at downstream joins.
            blk_exit_envs[bi] = Option::Some(cur_env.clone_env());

            // 6. Propagate outgoing edges (and verify loop-head invariants on pre-entry edges!).
            match &blk.term {
                CoreTerm::Jump(e) => {
                    propagate_core_edge(ctx, core_out, fid, fn_name.as_str(), fun, blk_id, p_terms.as_slice(), r_terms.as_slice(), visited_blks.as_slice(), e, cur_env, cur_path_props, &mut arrivals, &mut site_seq, site_hashes)?;
                }
                CoreTerm::Branch(cond, te, fe) => {
                    let ct = core_opnd_term(ctx, cond, p_terms.as_slice(), r_terms.as_slice());
                    let bp_opt = cur_env.lookup_bool_prop(ct);
                    let mut t_env = cur_env.clone_env();
                    let mut f_env = cur_env;
                    let mut t_pp = Vec::<TermId>::with_capacity(cur_path_props.len() + 4usize);
                    let mut f_pp = Vec::<TermId>::with_capacity(cur_path_props.len() + 4usize);
                    for ppi in 0usize..cur_path_props.len() {
                        t_pp.push(cur_path_props[ppi]);
                        f_pp.push(cur_path_props[ppi]);
                    }
                    if let Option::Some(bp) = bp_opt {
                        if let Option::Some(tp) = bp.true_opt() {
                            let mut t_parts = Vec::<TermId>::new();
                            collect_conjuncts_cs(ctx, tp, &mut t_parts, 32u32);
                            for pi in 0usize..t_parts.len() {
                                let _ = t_env.assume_prop(ctx, t_parts[pi]);
                                t_pp.push(t_parts[pi]);
                            }
                        }
                        if let Option::Some(fp) = bp.false_opt() {
                            let mut f_parts = Vec::<TermId>::new();
                            collect_conjuncts_cs(ctx, fp, &mut f_parts, 32u32);
                            for pi in 0usize..f_parts.len() {
                                let _ = f_env.assume_prop(ctx, f_parts[pi]);
                                f_pp.push(f_parts[pi]);
                            }
                        }
                    } else if let Opnd::Lit(Val::Bool(b)) = cond {
                        if *b {
                            let _ = f_env.assume_prop(ctx, ctx.base.false_ty);
                        } else {
                            let _ = t_env.assume_prop(ctx, ctx.base.false_ty);
                        }
                    }
                    if !prune_if_contradictory(ctx, fn_name.as_str(), &mut site_seq, &mut t_env) {
                        propagate_core_edge(ctx, core_out, fid, fn_name.as_str(), fun, blk_id, p_terms.as_slice(), r_terms.as_slice(), visited_blks.as_slice(), te, t_env, t_pp, &mut arrivals, &mut site_seq, site_hashes)?;
                    }
                    if !prune_if_contradictory(ctx, fn_name.as_str(), &mut site_seq, &mut f_env) {
                        propagate_core_edge(ctx, core_out, fid, fn_name.as_str(), fun, blk_id, p_terms.as_slice(), r_terms.as_slice(), visited_blks.as_slice(), fe, f_env, f_pp, &mut arrivals, &mut site_seq, site_hashes)?;
                    }
                }
                CoreTerm::Switch(scrut, cases, de) => {
                    let st = core_opnd_term(ctx, scrut, p_terms.as_slice(), r_terms.as_slice());
                    let mut def_env = cur_env.clone_env();
                    let mut def_pp = Vec::<TermId>::with_capacity(cur_path_props.len() + cases.entries.len());
                    for ppi in 0usize..cur_path_props.len() {
                        def_pp.push(cur_path_props[ppi]);
                    }
                    for ci in 0usize..cases.entries.len() {
                        let cval = cases.entries[ci].0;
                        let ce = &cases.entries[ci].1;
                        let mut c_env = cur_env.clone_env();
                        let mut c_pp = Vec::<TermId>::with_capacity(cur_path_props.len() + 1usize);
                        for ppi in 0usize..cur_path_props.len() {
                            c_pp.push(cur_path_props[ppi]);
                        }
                        let eq_p = if cur_env.is_bool_term(ctx, st) {
                            let bv = if cval == 0u64 { ctx.base.bool_false } else { ctx.base.bool_true };
                            ctx.mk_eq(ctx.base.bool_ty, st, bv)
                        } else {
                            ctx.mk_eq(ctx.base.nat_ty, st, ctx.arena.nat_lit(cval))
                        };
                        let _ = c_env.assume_prop(ctx, eq_p);
                        c_pp.push(eq_p);
                        if !prune_if_contradictory(ctx, fn_name.as_str(), &mut site_seq, &mut c_env) {
                            propagate_core_edge(ctx, core_out, fid, fn_name.as_str(), fun, blk_id, p_terms.as_slice(), r_terms.as_slice(), visited_blks.as_slice(), ce, c_env, c_pp, &mut arrivals, &mut site_seq, site_hashes)?;
                        }
                        let ne_p = ctx.arena.app(ctx.base.not_c, eq_p);
                        let _ = def_env.assume_prop(ctx, ne_p);
                        def_pp.push(ne_p);
                    }
                    if !prune_if_contradictory(ctx, fn_name.as_str(), &mut site_seq, &mut def_env) {
                        propagate_core_edge(ctx, core_out, fid, fn_name.as_str(), fun, blk_id, p_terms.as_slice(), r_terms.as_slice(), visited_blks.as_slice(), de, def_env, def_pp, &mut arrivals, &mut site_seq, site_hashes)?;
                    }
                }
                CoreTerm::Trap(tc) => {
                    if tc.kind == TrapKind::Unreachable {
                        prove_and_emit_core_site(
                            ctx,
                            fid,
                            fn_name.as_str(),
                            "unreachable",
                            Option::Some(tc.site),
                            &mut site_seq,
                            &mut cur_env,
                            ctx.base.false_ty,
                            site_hashes,
                        )?;
                    }
                }
                CoreTerm::Return(_) | CoreTerm::TailCall(_, _) => {}
            }
        }
        }
        if !visited_any { break; }
    }

    Result::Ok(())
}

/// Verifies machine-safety for EVERY non-`trap` executable `Core₀` function in `core_out`,
/// emitting real closed CIC theorems into `ctx` and returning the exact per-`(FunId, SiteId)`
/// `NoTrap` `DeclHash` table (+ Rule 1).
pub fn prove_core_prog_safety(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
) -> Result<CoreSafetyReport, SpecElabErr> with Alloc + div {
    ctx.ensure_foundational_helpers();
    let mut site_hashes = Vec::<(FunId, u32, DeclHash)>::new();
    let before = ctx.safety_obs_proved;
    let mut funs_checked: usize = 0usize;
    let nfuns = core_out.prog.funs.entries.len();
    for fi in 0usize..nfuns {
        let fun = &core_out.prog.funs.entries[fi].1;
        if !fun.spec.contract.rows.has_trap {
            funs_checked += 1usize;
        }
        prove_core_fun_safety(ctx, hir, core_out, fi, &mut site_hashes)?;
    }
    Result::Ok(CoreSafetyReport {
        site_notrap_hashes: site_hashes,
        funs_checked,
        sites_proved: ctx.safety_obs_proved.saturating_sub(before),
    })
}

// =====================================================================================================
// PART 3: Pure-Core₀ Functional CIC Models & Genuine `ensures` / `div`-Fuel Proving
// =====================================================================================================

struct CoreFnMeta {
    fi: usize, fid: FunId, item_id: HirItemId, full_name: String, short_name: String, def_cic_name: NameId, has_ensures: bool, is_div_self_rec: bool
}
impl Drop for CoreFnMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreFnMeta { full_name, short_name, .. } = self;
        let _ = (full_name, short_name);
    }
}
struct CoreParamSpec { name_id: NameId, fv: FVarId, term: TermId, ty: TermId, is_ghost: bool }
struct CoreLoopVar { param_idx: usize, fv: FVarId, var_t: TermId, ty: TermId, init: TermId }
struct CoreEnumField { scrut: TermId, fidx: u32, val: TermId, ty: TermId }
struct CoreEvalOut { val: TermId, pf: TermId }

struct CoreExecEnv {
    st: ProofState,
    bool_props: Vec<CoreBoolProp>,
    enum_fields: Vec<CoreEnumField>,
    ghost_params: Vec<TermId>,
    ghost_param_tys: Vec<TermId>,
    entry_params: Vec<TermId>,
    fn_name: String,
}
impl Drop for CoreExecEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreExecEnv { st, bool_props, enum_fields, ghost_params, ghost_param_tys, entry_params, fn_name } = self;
        let _ = (st, bool_props, enum_fields, ghost_params, ghost_param_tys, entry_params, fn_name);
    }
}
impl CoreExecEnv {
    fn clone_env(&self) -> CoreExecEnv with Alloc {
        let mut bp = Vec::<CoreBoolProp>::with_capacity(self.bool_props.len());
        for i in 0usize..self.bool_props.len() { bp.push(self.bool_props[i]); }
        let mut ef = Vec::<CoreEnumField>::with_capacity(self.enum_fields.len());
        for i in 0usize..self.enum_fields.len() {
            ef.push(CoreEnumField { scrut: self.enum_fields[i].scrut, fidx: self.enum_fields[i].fidx, val: self.enum_fields[i].val, ty: self.enum_fields[i].ty });
        }
        CoreExecEnv {
            st: self.st.clone_state(), bool_props: bp, enum_fields: ef, ghost_params: self.ghost_params.clone(), ghost_param_tys: self.ghost_param_tys.clone(), entry_params: self.entry_params.clone(), fn_name: self.fn_name.clone()
        }
    }
    fn lookup_bool_true_prop(&self, t: TermId) -> Option<TermId> {
        let mut i = self.bool_props.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.bool_props[i].val_term == t { return self.bool_props[i].true_opt(); }
        }
        Option::None
    }
    fn lookup_bool_false_prop(&self, t: TermId) -> Option<TermId> {
        let mut i = self.bool_props.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.bool_props[i].val_term == t { return self.bool_props[i].false_opt(); }
        }
        Option::None
    }
    fn lookup_enum_field(&self, scrut: TermId, fidx: u32) -> Option<(TermId, TermId)> {
        let mut i = self.enum_fields.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.enum_fields[i].scrut == scrut && self.enum_fields[i].fidx == fidx {
                return Option::Some((self.enum_fields[i].val, self.enum_fields[i].ty));
            }
        }
        Option::None
    }
}

enum CoreExecSink {
    Top { ret_ty: TermId, r_fv: FVarId, post_tmpl: TermId },
    LoopStep {
        state_ty: TermId, has_opt: bool, opt_ret_ty: TermId, ret_ty: TermId, vars_ty: TermId, vars: Vec<CoreLoopVar>, head_blk: u32, exit_blk: u32, outer_r_fv: FVarId, outer_post_tmpl: TermId, k_t: TermId, fuel_t: TermId, old_meas: TermId, hm_pf: TermId, inv_prop: TermId, cond_prop: TermId, dec_meas: TermId, is_uncond_loop: bool
    },
    DivFuel {
        self_fid: FunId, ret_ty: TermId, opt_ty: TermId, ih_val_kp: TermId, ih_pf: TermId, p_fvs: Vec<FVarId>, req_tmpls: Vec<TermId>, r_fv: FVarId, r_t: TermId, post_tmpl: TermId, heq_s: TermId
    },
}
impl Drop for CoreExecSink {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            CoreExecSink::LoopStep { vars, .. } => { let _ = vars; }
            CoreExecSink::DivFuel { p_fvs, req_tmpls, .. } => { let _ = (p_fvs, req_tmpls); }
            _ => {
            }
        }
    }
}
impl CoreExecSink {
    fn result_ty(&self) -> TermId {
        match self {
            CoreExecSink::Top { ret_ty, .. } => *ret_ty, CoreExecSink::LoopStep { state_ty, .. } => *state_ty, CoreExecSink::DivFuel { opt_ty, .. } => *opt_ty
        }
    }
    fn ret_ty(&self) -> TermId {
        match self {
            CoreExecSink::Top { ret_ty, .. } | CoreExecSink::LoopStep { ret_ty, .. } | CoreExecSink::DivFuel { ret_ty, .. } => *ret_ty
        }
    }
    fn goal_at(&self, ctx: &mut SpecElabCtx, val_t: TermId) -> TermId with Alloc {
        match self {
            CoreExecSink::Top { r_fv, post_tmpl, .. } => ctx.subst_fvar(*post_tmpl, *r_fv, val_t),
            CoreExecSink::LoopStep {
                has_opt, ret_ty, outer_r_fv, outer_post_tmpl, vars, inv_prop, cond_prop, dec_meas, k_t, fuel_t, is_uncond_loop, ..
            }
            => {
                mk_core_loop_inv_prop(ctx, *has_opt, *ret_ty, *outer_r_fv, *outer_post_tmpl, vars.as_slice(), *inv_prop, *cond_prop, *dec_meas, ctx.arena.app(ctx.base.nat_succ, *k_t), *fuel_t, val_t, *is_uncond_loop)
            }
            CoreExecSink::DivFuel { post_tmpl, .. } => *post_tmpl,
        }
    }
}

fn core_exec_err(m: &str) -> SpecElabErr with Alloc { SpecElabErr::UnsupportedExpr(String::from_str(m)) }
fn core_proof_err(l: &str, m: &str) -> SpecElabErr with Alloc {
    SpecElabErr::ProofFailed { law_name: String::from_str(l), detail: String::from_str(m) }
}
fn fold_prop_ands_cs(ctx: &mut SpecElabCtx, parts: &[TermId]) -> TermId with Alloc {
    if parts.is_empty() { return ctx.base.true_ty; }
    let mut a = parts[parts.len() - 1usize];
    let mut i = parts.len() - 1usize;
    while i > 0usize decreases i {
        i -= 1usize;
        a = ctx.mk_app2(ctx.base.and_c, parts[i], a);
    }
    a
}
pub(crate) fn unpack_prod_val_cs(ctx: &mut SpecElabCtx, st: TermId, idx: usize, total: usize) -> TermId with Alloc {
    if total <= 1usize { return st; }
    ctx.ensure_prod_inductive();
    let mut c = st;
    for _ in 0usize..idx { c = ctx.arena.proj(ctx.helpers.prod_name, 1u32, c); }
    if idx + 1usize < total { c = ctx.arena.proj(ctx.helpers.prod_name, 0u32, c); }
    c
}
pub(crate) fn unpack_prod_ty_cs(ctx: &SpecElabCtx, ty: TermId, idx: usize, total: usize) -> TermId with Alloc {
    if total <= 1usize { return ty; }
    let mut c = ty;
    for _ in 0usize..idx {
        let (_, a) = ctx.unfold_app_head(c);
        if a.len() == 2usize {
            c = a[1usize];
        } else { return c; }
    }
    if idx + 1usize < total {
        let (_, a) = ctx.unfold_app_head(c);
        if a.len() == 2usize { return a[0usize]; }
    }
    c
}
fn prod_arity_cs(ctx: &SpecElabCtx, ty: TermId, limit: u32) -> usize with Alloc decreases limit {
    if limit == 0u32 || !ctx.helpers.prod_emitted { return 1usize; }
    let (h, a) = ctx.unfold_app_head(ty);
    if let TermNode::Const { name, .. } = ctx.arena.term_node(h) {
        if name == ctx.helpers.prod_name && a.len() == 2usize {
            return 1usize + prod_arity_cs(ctx, a[1usize], limit - 1u32);
        }
    }
    1usize
}
fn pack_core_lvar_ty(ctx: &mut SpecElabCtx, vars: &[CoreLoopVar]) -> TermId with Alloc {
    if vars.is_empty() { return ctx.base.unit_ty; }
    ctx.ensure_prod_inductive();
    let mut a = vars[vars.len() - 1usize].ty;
    let mut i = vars.len() - 1usize;
    while i > 0usize decreases i {
        i -= 1usize;
        a = ctx.mk_app2(ctx.helpers.prod_0_0, vars[i].ty, a);
    }
    a
}
fn pack_core_lvars_vals(ctx: &mut SpecElabCtx, vals: &[TermId], vars: &[CoreLoopVar], use_init: bool) -> TermId with Alloc {
    if vars.is_empty() { return ctx.base.unit_val; }
    ctx.ensure_prod_inductive();
    let last = vars.len() - 1usize;
    let mut av = if !vals.is_empty() { vals[last] } else if use_init { vars[last].init } else {
        vars[last].var_t
    };
    let mut at = vars[last].ty;
    let mut i = last;
    while i > 0usize decreases i {
        i -= 1usize;
        let v = if !vals.is_empty() { vals[i] } else if use_init { vars[i].init } else { vars[i].var_t };
        av = ctx.mk_app4(ctx.helpers.prod_mk_0_0, vars[i].ty, at, v, av);
        at = ctx.mk_app2(ctx.helpers.prod_0_0, vars[i].ty, at);
    }
    av
}
fn unpack_core_vars(ctx: &mut SpecElabCtx, st: TermId, n: usize) -> Vec<TermId> with Alloc {
    let mut o = Vec::<TermId>::with_capacity(n);
    for j in 0usize..n { o.push(unpack_prod_val_cs(ctx, st, j, n)); }
    o
}
fn subst_core_lvars(ctx: &mut SpecElabCtx, t: TermId, vars: &[CoreLoopVar], vals: &[TermId]) -> TermId with Alloc {
    let mut tmp = Vec::<FVarId>::with_capacity(vars.len());
    let mut cur = t;
    for j in 0usize..vars.len() {
        let (tf, tt) = ctx.fresh_fvar();
        tmp.push(tf);
        cur = ctx.subst_fvar(cur, vars[j].fv, tt);
    }
    for j in 0usize..vars.len() {
        cur = ctx.subst_fvar(cur, tmp[j], if !vals.is_empty() { vals[j] } else { vars[j].init }
        );
    }
    cur
}
fn mk_core_iter_term(ctx: &mut SpecElabCtx, sty: TermId, init_st: TermId, step_fn: TermId, k_t: TermId) -> TermId with Alloc {
    let (fm, _) = ctx.fresh_fvar();
    let (fk, _) = ctx.fresh_fvar();
    let (facc, acc) = ctx.fresh_fvar();
    let d = BinderInfo::Default;
    ctx.mk_app4(ctx.base.nat_rec_1, ctx.mk_lam_fv(ctx.base.nm_x, d, ctx.base.nat_ty, fm, sty), init_st, ctx.mk_lam_fv(ctx.base.nm_x, d, ctx.base.nat_ty, fk, ctx.mk_lam_fv(ctx.base.nm_ih, d, sty, facc, ctx.arena.app(step_fn, acc))), k_t)
}

fn mk_core_loop_inv_prop(ctx: &mut SpecElabCtx, has_opt: bool, ret_ty: TermId, r_fv: FVarId, post_tmpl: TermId, vars: &[CoreLoopVar], inv_prop: TermId, cond_prop: TermId, dec_meas: TermId, k_t: TermId, fuel_t: TermId, st_t: TermId, is_uncond_loop: bool) -> TermId with Alloc {
    let uvs = unpack_core_vars(ctx, if has_opt { ctx.arena.proj(ctx.helpers.prod_name, 1u32, st_t) } else {
        st_t
    },
    vars.len());
    let meas_s = subst_core_lvars(ctx, dec_meas, vars, uvs.as_slice());
    let lhs_m = if is_uncond_loop {
        ctx.mk_app2(ctx.base.nat_add, ctx.mk_app2(ctx.base.nat_add, meas_s, ctx.arena.nat_lit(1u64)), k_t)
    } else { ctx.mk_app2(ctx.base.nat_add, meas_s, k_t) };
    let dec_b = ctx.mk_app2(ctx.base.nat_le, lhs_m, fuel_t);
    let cond_p = if is_uncond_loop {
        dec_b
    } else { ctx.mk_arrow(subst_core_lvars(ctx, cond_prop, vars, uvs.as_slice()), dec_b) };
    let none_p = ctx.mk_app2(ctx.base.and_c, subst_core_lvars(ctx, inv_prop, vars, uvs.as_slice()), cond_p);
    if !has_opt { return none_p; }
    let (fom, _) = ctx.fresh_fvar();
    let (fr, r_t) = ctx.fresh_fvar();
    let d = BinderInfo::Default;
    ctx.mk_app5(ctx.helpers.opt_rec_1_0, ret_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, ctx.arena.app(ctx.helpers.opt_0, ret_ty), fom, ctx.base.prop_ty), none_p, ctx.mk_lam_fv(ctx.base.nm_x, d, ret_ty, fr, ctx.subst_fvar(post_tmpl, r_fv, r_t)), ctx.arena.proj(ctx.helpers.prod_name, 0u32, st_t))
}

fn mk_core_ite_ndrec(ctx: &mut SpecElabCtx, sty: TermId, c: TermId, dec: TermId, h: TermId, left: bool, tv: TermId, ev: TermId, mot: TermId, pf: TermId) -> TermId with Alloc {
    let ite = ctx.mk_app5(ctx.base.ite_1, sty, c, dec, tv, ev);
    let src = if left { tv } else { ev };
    ctx.mk_eq_ndrec(sty, src, mot, pf, ite, ctx.mk_eq_symm(sty, ite, src, ctx.mk_app6(if left { ctx.base.ite_eq_left_1 } else {
        ctx.base.ite_eq_right_1
    },
    c, dec, h, sty, tv, ev)))
}

fn combine_core_ite(ctx: &mut SpecElabCtx, sink: &CoreExecSink, c: TermId, dec: TermId, fh_t: FVarId, ht: TermId, tv: TermId, tp: TermId, fh_f: FVarId, hf: TermId, ev: TermId, ep: TermId, prove: bool) -> CoreEvalOut with Alloc {
    let sty = sink.result_ty();
    let val = ctx.mk_app5(ctx.base.ite_1, sty, c, dec, tv, ev);
    if !prove {
        return CoreEvalOut { val, pf: ctx.base.true_intro };
    }
    let d = BinderInfo::Default;
    if let CoreExecSink::DivFuel { opt_ty, r_t, post_tmpl, heq_s, .. } = sink {
        let some_r = ctx.mk_app2(ctx.helpers.opt_some_0, sink.ret_ty(), *r_t);
        let eq_t = ctx.mk_eq_trans(*opt_ty, tv, val, some_r, ctx.mk_eq_symm(*opt_ty, val, tv, ctx.mk_app6(ctx.base.ite_eq_left_1, c, dec, ht, *opt_ty, tv, ev)), *heq_s);
        let eq_f = ctx.mk_eq_trans(*opt_ty, ev, val, some_r, ctx.mk_eq_symm(*opt_ty, val, ev, ctx.mk_app6(ctx.base.ite_eq_right_1, c, dec, hf, *opt_ty, tv, ev)), *heq_s);
        let tp2 = ctx.replace_subterm(tp, *heq_s, eq_t, 32u32);
        let ep2 = ctx.replace_subterm(ep, *heq_s, eq_f, 32u32);
        return CoreEvalOut { val, pf: ctx.mk_app5(ctx.base.decidable_by_cases_0, c, *post_tmpl, dec, ctx.mk_lam_fv(ctx.base.nm_h, d, c, fh_t, tp2), ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.arena.app(ctx.base.not_c, c), fh_f, ep2)) };
    }
    let (fx, x) = ctx.fresh_fvar();
    let mot = ctx.mk_lam_fv(ctx.base.nm_x, d, sty, fx, sink.goal_at(ctx, x));
    CoreEvalOut {
        val, pf: ctx.mk_app5(ctx.base.decidable_by_cases_0, c, sink.goal_at(ctx, val), dec, ctx.mk_lam_fv(ctx.base.nm_h, d, c, fh_t, mk_core_ite_ndrec(ctx, sty, c, dec, ht, true, tv, ev, mot, tp)), ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.arena.app(ctx.base.not_c, c), fh_f, mk_core_ite_ndrec(ctx, sty, c, dec, hf, false, tv, ev, mot, ep)))
    }
}

fn mk_opt_none_eq_some_contra_cs(ctx: &mut SpecElabCtx, elem_ty: TermId, x_t: TermId, heq: TermId, target_prop: TermId) -> TermId with Alloc {
    ctx.ensure_option_inductive();
    let (opt_ty, none_t, some_x, d) = (ctx.arena.app(ctx.helpers.opt_0, elem_ty), ctx.arena.app(ctx.helpers.opt_none_0, elem_ty), ctx.mk_app2(ctx.helpers.opt_some_0, elem_ty, x_t), BinderInfo::Default);
    let (fo, o_t) = ctx.fresh_fvar();
    let (fm, _) = ctx.fresh_fvar();
    let (fx, _) = ctx.fresh_fvar();
    let pred = ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ty, fo, ctx.mk_app5(ctx.helpers.opt_rec_1_0, elem_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ty, fm, ctx.base.prop_ty), ctx.base.true_ty, ctx.mk_lam_fv(ctx.base.nm_x, d, elem_ty, fx, ctx.base.false_ty), o_t));
    ctx.mk_app2(ctx.base.false_elim_0, target_prop, ctx.mk_eq_ndrec(opt_ty, none_t, pred, ctx.base.true_intro, some_x, heq))
}

fn mk_opt_some_inj_cs(ctx: &mut SpecElabCtx, elem_ty: TermId, a_t: TermId, b_t: TermId, heq: TermId) -> TermId with Alloc {
    ctx.ensure_option_inductive();
    let (opt_ty, some_a, some_b, d) = (ctx.arena.app(ctx.helpers.opt_0, elem_ty), ctx.mk_app2(ctx.helpers.opt_some_0, elem_ty, a_t), ctx.mk_app2(ctx.helpers.opt_some_0, elem_ty, b_t), BinderInfo::Default);
    let (fo, o_t) = ctx.fresh_fvar();
    let (fm, _) = ctx.fresh_fvar();
    let (fx, x_t) = ctx.fresh_fvar();
    let proj_fn = ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ty, fo, ctx.mk_app5(ctx.helpers.opt_rec_1_0, elem_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ty, fm, elem_ty), a_t, ctx.mk_lam_fv(ctx.base.nm_x, d, elem_ty, fx, x_t), o_t));
    ctx.mk_congr_arg(opt_ty, elem_ty, some_a, some_b, proj_fn, heq)
}

fn subst_hyps_on_branch_cs(ctx: &mut SpecElabCtx, st: &mut ProofState, scrut_ty: TermId, scrut_t: TermId, rhs_val: TermId, h_eq: TermId) with Alloc {
    let mut new_hyps = Vec::<(TermId, TermId)>::new();
    let eq_self = ctx.mk_eq(scrut_ty, scrut_t, rhs_val);
    let sfv_opt = match ctx.arena.term_node(scrut_t) { TermNode::FVar(fv) => Option::Some(fv), _ => Option::None };
    for hi in 0usize..st.hyps.len() {
        let (hp, hprop) = (st.hyps[hi].proof_term, st.hyps[hi].prop_term);
        if hprop == eq_self { continue; }
        match sfv_opt {
            Option::Some(sfv) => if ctx.term_contains_fvar(hprop, sfv) {
                let sub = ctx.subst_fvar(hprop, sfv, rhs_val);
                let red = ctx.reduce_whnf(sub, 24u32);
                if red != sub && red != hprop {
                    new_hyps.push((ctx.mk_eq_ndrec(scrut_ty, scrut_t, ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, scrut_ty, sfv, hprop), hp, rhs_val, h_eq), red));
                }
            },
            Option::None => {
                let (fv_tmp, tmp_t) = ctx.fresh_fvar();
                let abs = ctx.replace_subterm(hprop, scrut_t, tmp_t, 24u32);
                if abs != hprop {
                    let red = ctx.reduce_whnf(ctx.subst_fvar(abs, fv_tmp, rhs_val), 24u32);
                    if red != hprop {
                        new_hyps.push((ctx.mk_eq_ndrec(scrut_ty, scrut_t, ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, scrut_ty, fv_tmp, abs), hp, rhs_val, h_eq), red));
                    }
                }
            }
        }
    }
    for ni in 0usize..new_hyps.len() { ctx.assume_hyp(st, new_hyps[ni].0, new_hyps[ni].1, 8u32); }
}

fn hir_name_to_string(n: &Name) -> String with Alloc {
    let mut s = String::new();
    let comps = n.components();
    for i in 0usize..comps.len() {
        if i > 0usize { s.push_str("::"); }
        match &comps[i] {
            NameComponent::Str(seg) => s.push_str(seg.as_str()), NameComponent::Num(k) => push_u64_dec_cs(&mut s, *k)
        }
    }
    s
}

/// Structural classification of external HIR enum ADTs (`0` = other, `1` = 2-variant `Option`-shaped, `2` = 3-unit-variant `Ordering`-shaped).
fn classify_ext_enum_shape(hir: &HirArena, item_id: HirItemId) -> u8 {
    if (item_id.index() as usize) >= hir.items.len() { return 0u8; }
    if let HirItemKind::Enum { variants, .. } = &hir.items[item_id.index() as usize].kind {
        if variants.len() == 2usize {
            let v0 = variants[0usize].index() as usize;
            let v1 = variants[1usize].index() as usize;
            if v0 < hir.variants.len() && v1 < hir.variants.len() && hir.variants[v0].fields.is_empty() && hir.variants[v1].fields.len() == 1usize {
                return 1u8;
            }
        }
        if variants.len() == 3usize {
            let mut all_unit = true;
            for vi in 0usize..3usize {
                let idx = variants[vi].index() as usize;
                if idx >= hir.variants.len() || !hir.variants[idx].fields.is_empty() {
                    all_unit = false;
                    break;
                }
            }
            if all_unit { return 2u8; }
        }
    }
    0u8
}

fn hir_item_has_prim_attr(hir: &HirArena, item_id: HirItemId) -> bool {
    if (item_id.index() as usize) >= hir.items.len() { return false; }
    let attrs = &hir.items[item_id.index() as usize].attrs;
    for i in 0usize..attrs.len() {
        let aidx = attrs[i].index() as usize;
        if aidx < hir.attrs.len() {
            match &hir.attrs[aidx].kind {
                HirAttrKind::Builtin(BuiltinAttrKind::Prim) | HirAttrKind::Builtin(BuiltinAttrKind::Lang) => return true, _ => {
                }
            }
        }
    }
    false
}

fn hir_ty_to_cic_ty_cs(ctx: &mut SpecElabCtx, hir: &HirArena, tid: HirTyId, fuel: u32) -> TermId with Alloc + div decreases fuel {
    if fuel == 0u32 || (tid.index() as usize) >= hir.types.len() { return ctx.base.nat_ty; }
    let next = fuel - 1u32;
    match hir.ty(tid) {
        HirType::Int(IntKind::Int) => ctx.base.int_ty,
        HirType::Int(_) | HirType::Char => ctx.base.nat_ty,
        HirType::Bool => ctx.base.bool_ty,
        HirType::Unit | HirType::Never => ctx.base.unit_ty,
        HirType::Prop => ctx.base.prop_ty,
        HirType::Str => {
            ctx.ensure_list_helpers();
            ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty)
        }
        HirType::Slice(el) | HirType::Array { elem: el, .. } => {
            ctx.ensure_list_helpers();
            let et = hir_ty_to_cic_ty_cs(ctx, hir, *el, next);
            ctx.arena.app(ctx.base.list_0, et)
        }
        HirType::Ref { inner, .. } | HirType::MutRef(inner) | HirType::RawPtr { inner, .. } => hir_ty_to_cic_ty_cs(ctx, hir, *inner, next),
        HirType::Tuple(ts) => {
            if ts.is_empty() { ctx.base.unit_ty } else if ts.len() == 1usize { hir_ty_to_cic_ty_cs(ctx, hir, ts[0usize], next) } else {
                ctx.ensure_prod_inductive();
                let mut acc = hir_ty_to_cic_ty_cs(ctx, hir, ts[ts.len() - 1usize], next);
                let mut i = ts.len() - 1usize;
                while i > 0usize decreases i {
                    i -= 1usize;
                    let lt = hir_ty_to_cic_ty_cs(ctx, hir, ts[i], next);
                    acc = ctx.mk_app2(ctx.helpers.prod_0_0, lt, acc);
                }
                acc
            }
        }
        HirType::GhostFn { params, ret } => {
            let mut acc = hir_ty_to_cic_ty_cs(ctx, hir, *ret, next);
            let mut i = params.len();
            while i > 0usize decreases i {
                i -= 1usize;
                let pt = hir_ty_to_cic_ty_cs(ctx, hir, params[i], next);
                acc = ctx.mk_arrow(pt, acc);
            }
            acc
        }
        HirType::Adt { item, args } => {
            if (item.index() as usize) >= hir.items.len() { return ctx.base.nat_ty; }
            let it = &hir.items[item.index() as usize];
            if let HirItemKind::TypeAlias { rhs: Option::Some(r), .. } = &it.kind {
                return hir_ty_to_cic_ty_cs(ctx, hir, *r, next);
            }
            let full_s = hir_name_to_string(&it.name);
            let sname = last_path_seg(full_s.as_str());
            if let Option::Some(ik_ref) = ctx.induct_by_short.get(&sname) {
                let ik = *ik_ref;
                let (mut ind_cic, mut nparams) = (NameId::ANONYMOUS, 0usize);
                if let Option::Some(im) = ctx.inducts.get(&ik) {
                    ind_cic = im.cic_name;
                    nparams = im.num_params as usize;
                }
                if ind_cic != NameId::ANONYMOUS {
                    let mut cur = ctx.arena.const_term(ind_cic, &[]);
                    let lim = if args.len() < nparams { args.len() } else { nparams };
                    for ai in 0usize..lim {
                        let at = hir_ty_to_cic_ty_cs(ctx, hir, args[ai], next);
                        cur = ctx.arena.app(cur, at);
                    }
                    return cur;
                }
            }
            let eshape = classify_ext_enum_shape(hir, *item);
            if eshape == 1u8 {
                ctx.ensure_option_inductive();
                let at = if args.len() == 1usize { hir_ty_to_cic_ty_cs(ctx, hir, args[0usize], next) } else {
                    ctx.base.nat_ty
                };
                return ctx.arena.app(ctx.helpers.opt_0, at);
            }
            if eshape == 2u8 && args.is_empty() {
                let onm = ctx.ensure_ordering_inductive();
                return ctx.arena.const_term(onm, &[]);
            }
            // External sequence container (`std::alloc::vec::Vec`, `lang::seq::Seq`) or byte buffer (`std::string::String`).
            if let HirItemKind::Struct { fields, .. } = &it.kind {
                if args.len() == 1usize {
                    ctx.ensure_list_helpers();
                    let at = hir_ty_to_cic_ty_cs(ctx, hir, args[0usize], next);
                    return ctx.arena.app(ctx.base.list_0, at);
                }
                if args.is_empty() && fields.is_empty()
                    && (hir_item_has_prim_attr(hir, *item)
                        || full_s.as_str() == "std::alloc::vec::Vec"
                        || full_s.as_str() == "lang::seq::Seq"
                        || full_s.as_str() == "std::string::String")
                {
                    ctx.ensure_list_helpers();
                    return ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
                }
            }
            if args.len() == 1usize {
                ctx.ensure_list_helpers();
                let at = hir_ty_to_cic_ty_cs(ctx, hir, args[0usize], next);
                return ctx.arena.app(ctx.base.list_0, at);
            }
            ctx.base.nat_ty
        }
        _ => ctx.base.nat_ty,
    }
}

fn core_ty_to_cic_ty_fallback(ctx: &mut SpecElabCtx, fun: &FunArena<CoreDX>, ty: TyIx) -> TermId with Alloc + div {
    match fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Bool) => ctx.base.bool_ty,
        Option::Some(TyShape::Unit) => ctx.base.unit_ty,
        Option::Some(TyShape::Slice(el)) | Option::Some(TyShape::Arr(el, _)) => {
            ctx.ensure_list_helpers();
            let et = core_ty_to_cic_ty_fallback(ctx, fun, *el);
            ctx.arena.app(ctx.base.list_0, et)
        }
        _ => ctx.base.nat_ty,
    }
}

fn infer_exec_cic_ty(ctx: &mut SpecElabCtx, env: &CoreExecEnv, t: TermId) -> TermId with Alloc + div {
    if t == ctx.base.unit_val { return ctx.base.unit_ty; }
    if let TermNode::Proj { struct_name, field_idx, expr } = ctx.arena.term_node(t) {
        if ctx.helpers.prod_emitted && struct_name == ctx.helpers.prod_name {
            let bt = infer_exec_cic_ty(ctx, env, expr);
            let (_, ba) = ctx.unfold_app_head(bt);
            if ba.len() == 2usize {
                return if field_idx == 0u32 { ba[0usize] } else { ba[1usize] };
            }
        }
        if let Option::Some(ik) = ctx.induct_by_cic_name.get(&struct_name.index()) {
            if let Option::Some(im) = ctx.inducts.get(ik) {
                if !im.ctors.is_empty() && (field_idx as usize) < im.ctors[0usize].fields.len() {
                    return im.ctors[0usize].fields[field_idx as usize].ty;
                }
            }
        }
    }
    let (h, a) = ctx.unfold_app_head(t);
    if h == ctx.base.ite_1 && a.len() >= 1usize { return a[0usize]; }
    if (h == ctx.base.list_nil_0 || h == ctx.base.list_cons_0 || h == ctx.base.list_append_0) && a.len() >= 1usize {
        return ctx.arena.app(ctx.base.list_0, a[0usize]);
    }
    if ctx.helpers.list_helpers_emitted && h == ctx.helpers.list_snoc_def && a.len() >= 1usize {
        return ctx.arena.app(ctx.base.list_0, a[0usize]);
    }
    if ctx.helpers.list_take_helpers_emitted && h == ctx.helpers.list_take_def && a.len() >= 1usize {
        return ctx.arena.app(ctx.base.list_0, a[0usize]);
    }
    if ctx.helpers.list_helpers_emitted && h == ctx.helpers.list_get_def && a.len() >= 1usize {
        return a[0usize];
    }
    if ctx.helpers.opt_emitted && (h == ctx.helpers.opt_none_0 || h == ctx.helpers.opt_some_0) && a.len() >= 1usize {
        return ctx.arena.app(ctx.helpers.opt_0, a[0usize]);
    }
    if ctx.helpers.prod_emitted && h == ctx.helpers.prod_mk_0_0 && a.len() >= 2usize {
        return ctx.mk_app2(ctx.helpers.prod_0_0, a[0usize], a[1usize]);
    }
    if let TermNode::FVar(fv) = ctx.arena.term_node(h) {
        for ki in 0usize..ctx.kernel_fn_fvars.len() {
            if ctx.kernel_fn_fvars[ki].fvar == fv { return ctx.kernel_fn_fvars[ki].ret_ty; }
        }
    }
    ctx.infer_cic_ty(t, env.st.vars.as_slice())
}

fn list_elem_ty_cs(ctx: &SpecElabCtx, list_ty: TermId) -> Option<TermId> with Alloc {
    let (h, a) = ctx.unfold_app_head(list_ty);
    if h == ctx.base.list_0 && a.len() == 1usize { Option::Some(a[0usize]) } else { Option::None }
}

fn lookup_induct_for_cic_ty(ctx: &SpecElabCtx, ty: TermId) -> Option<u32> with Alloc {
    let (h, _) = ctx.unfold_app_head(ty);
    if let TermNode::Const { name, .. } = ctx.arena.term_node(h) {
        if let Option::Some(ik) = ctx.induct_by_cic_name.get(&name.index()) { return Option::Some(*ik); }
    }
    Option::None
}

fn resolve_ext_spec_name(core_out: &CoreElabOutput, raw_ext: u64) -> String with Alloc {
    for si in 0usize..core_out.spec_ext_names.len() {
        if core_out.spec_ext_names[si].0 == raw_ext { return core_out.spec_ext_names[si].1.clone(); }
    }
    String::new()
}

fn lookup_def_cic_by_ext_name(ctx: &SpecElabCtx, ext_name: &str) -> Option<NameId> with Alloc {
    let exact = String::from_str(ext_name);
    if let Option::Some(n) = ctx.def_by_path.get(&exact) { return Option::Some(*n); }
    let bs = ext_name.as_bytes();
    let (mut last_sep, mut prev_sep, mut i): (Option<usize>, Option<usize>, usize) = (Option::None, Option::None, 0usize);
    while i + 1usize < bs.len() decreases bs.len() - i {
        if bs[i] == b':' && bs[i + 1usize] == b':' {
            prev_sep = last_sep;
            last_sep = Option::Some(i);
            i += 2usize;
        } else { i += 1usize; }
    }
    if let Option::Some(ls) = last_sep {
        let seg_start = match prev_sep { Option::Some(ps) => ps + 2usize, Option::None => 0usize };
        if seg_start < ls {
            let mut two = String::with_capacity(bs.len() - seg_start);
            for j in seg_start..bs.len() { two.push(bs[j] as char); }
            if let Option::Some(n) = ctx.def_by_path.get(&two) { return Option::Some(*n); }
        }
    }
    let last = last_path_seg(ext_name);
    if let Option::Some(n) = ctx.def_by_path.get(&last) { return Option::Some(*n); }
    let ucn = ctx.unit_child_name(last.as_str());
    if ctx.def_by_cic_name.contains_key(&ucn.index()) { return Option::Some(ucn); }
    Option::None
}

fn extract_tag_match_arm(expr: &CoreExpr) -> Option<(CoreExpr, Option<u64>, CoreExpr)> with Alloc {
    if let CoreExpr::Op(SpecOp::Implies, args) = expr {
        if args.len() == 2usize {
            if let CoreExpr::Op(SpecOp::Eq, cargs) = &args[0usize] {
                if cargs.len() == 2usize {
                    if let (CoreExpr::Op(SpecOp::WordOp(CoreOp::Get(0u32)), gargs), CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, k)))) = (&cargs[0usize], &cargs[1usize]) {
                        if gargs.len() == 1usize {
                            return Option::Some((gargs[0usize].clone(), Option::Some(*k), args[1usize].clone()));
                        }
                    }
                }
            }
            if let CoreExpr::Op(SpecOp::Ne, cargs) = &args[0usize] {
                if cargs.len() == 2usize {
                    if let CoreExpr::Op(SpecOp::WordOp(CoreOp::Get(0u32)), gargs) = &cargs[0usize] {
                        if gargs.len() == 1usize {
                            let mut cur = &args[1usize];
                            for _ in 0usize..16usize {
                                if let CoreExpr::Op(SpecOp::Implies, ia) = cur {
                                    if ia.len() == 2usize {
                                        if let CoreExpr::Op(SpecOp::Ne, _) = &ia[0usize] {
                                            cur = &ia[1usize];
                                            continue;
                                        }
                                    }
                                }
                                break;
                            }
                            return Option::Some((gargs[0usize].clone(), Option::None, cur.clone()));
                        }
                    }
                }
            }
        }
    }
    Option::None
}

fn collect_spec_match_arms(expr: &CoreExpr, out: &mut Vec<(Option<u64>, CoreExpr)>, scrut_out: &mut Option<CoreExpr>, fuel: u32) -> bool with Alloc decreases fuel {
    if fuel == 0u32 { return false; }
    if let CoreExpr::Op(SpecOp::And, args) = expr {
        if args.len() == 2usize {
            return collect_spec_match_arms(&args[0usize], out, scrut_out, fuel - 1u32) && collect_spec_match_arms(&args[1usize], out, scrut_out, fuel - 1u32);
        }
        return false;
    }
    if let Option::Some((sc, key_opt, body)) = extract_tag_match_arm(expr) {
        if scrut_out.is_none() { *scrut_out = Option::Some(sc); }
        out.push((key_opt, body));
        return true;
    }
    false
}

/// Lossless `CoreExpr -> CIC TermId` lowering for functional models (`ensures`, `invariant`,
/// `decreases`, `assert`, ghost fields/args, quantifiers). Zero bare short-name spoofing.
fn lower_core_spec_to_cic_exec(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId],
    ret_term: Option<TermId>, ret_ty: TermId, ret_parts_cnt: usize,
    q_binds: &mut Vec<(u32, TermId, TermId)>, expr: &CoreExpr, expect_prop: bool, fuel: u32,
) -> Option<TermId> with Alloc + div decreases fuel {
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    match expr {
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, n))) | CoreExpr::Val(CoreOpnd::Lit(Val::Ptr(n))) => Option::Some(ctx.arena.nat_lit(*n)),
        CoreExpr::Val(CoreOpnd::Lit(Val::Bool(b))) => Option::Some(if expect_prop { if *b { ctx.base.true_ty } else {
            ctx.base.false_ty
        }
        } else if *b { ctx.base.bool_true } else { ctx.base.bool_false }
        ),
        CoreExpr::Val(CoreOpnd::Lit(_)) => Option::Some(ctx.base.unit_val),
        CoreExpr::Val(CoreOpnd::Param(k)) => {
            let ku = *k;
            if ku >= 2000u32 {
                let mut qi = q_binds.len();
                while qi > 0usize decreases qi {
                    qi -= 1usize;
                    if q_binds[qi].0 == ku {
                        let qt = q_binds[qi].1;
                        return Option::Some(if expect_prop && q_binds[qi].2 == ctx.base.bool_ty { ctx.mk_eq(ctx.base.bool_ty, qt, ctx.base.bool_true) } else {
                            qt
                        }
                        );
                    }
                }
                return Option::None;
            }
            if ku >= 1000u32 {
                let gi = (ku - 1000u32) as usize;
                if gi < env.ghost_params.len() {
                    let (gt, gty) = (env.ghost_params[gi], env.ghost_param_tys[gi]);
                    return Option::Some(if expect_prop && gty == ctx.base.bool_ty { ctx.mk_eq(ctx.base.bool_ty, gt, ctx.base.bool_true) } else {
                        gt
                    }
                    );
                }
                return Option::None;
            }
            let ki = ku as usize;
            if ki >= p_terms.len() { return Option::None; }
            let t = p_terms[ki];
            if !expect_prop { return Option::Some(t); }
            if let Option::Some(tp) = env.lookup_bool_true_prop(t) { return Option::Some(tp); }
            Option::Some(if ki < p_tys.len() && p_tys[ki] == ctx.base.prop_ty { t } else {
                ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true)
            }
            )
        }
        CoreExpr::Old(k) => {
            let ku = *k;
            if ku >= 1000u32 {
                let gi = (ku - 1000u32) as usize;
                if gi < env.ghost_params.len() { return Option::Some(env.ghost_params[gi]); }
                return Option::None;
            }
            let ki = ku as usize;
            if ki < env.entry_params.len() { Option::Some(env.entry_params[ki]) } else if ki < p_terms.len() { Option::Some(p_terms[ki]) } else {
                Option::None
            }
        }
        CoreExpr::Val(CoreOpnd::Res(r)) => {
            let ri = *r as usize;
            if ri >= r_terms.len() { return Option::None; }
            let t = r_terms[ri];
            if !expect_prop { return Option::Some(t); }
            if let Option::Some(tp) = env.lookup_bool_true_prop(t) { return Option::Some(tp); }
            Option::Some(ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true))
        }
        CoreExpr::Result(k) => {
            let Option::Some(rt) = ret_term else { return Option::None; };
            let val = if ret_parts_cnt > 1usize { unpack_prod_val_cs(ctx, rt, *k as usize, ret_parts_cnt) } else { rt };
            if !expect_prop { return Option::Some(val); }
            let vt = if ret_parts_cnt > 1usize { unpack_prod_ty_cs(ctx, ret_ty, *k as usize, ret_parts_cnt) } else {
                ret_ty
            };
            Option::Some(if vt == ctx.base.prop_ty { val } else {
                ctx.mk_eq(ctx.base.bool_ty, val, ctx.base.bool_true)
            }
            )
        }
        CoreExpr::Call(ext, args) => {
            let raw = ext.raw();
            if raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE < (core_out.quant_metas.len() as u64) {
                let qid = u32::truncate(raw - CORE_QUANT_EXT_BASE);
                let mut q_idx_opt: Option<usize> = Option::None;
                for qi in 0usize..core_out.quant_metas.len() {
                    if core_out.quant_metas[qi].q_id == qid {
                        q_idx_opt = Option::Some(qi);
                        break;
                    }
                }
                let Option::Some(qidx) = q_idx_opt else { return Option::None; };
                if args.is_empty() { return Option::None; }
                let is_forall = core_out.quant_metas[qidx].is_forall;
                let nb = core_out.quant_metas[qidx].binder_slots.len();
                let mut fvs = Vec::<(FVarId, TermId)>::with_capacity(nb);
                let (mark, st_mark) = (q_binds.len(), env.st.vars.len());
                for bi in 0usize..nb {
                    let bty = hir_ty_to_cic_ty_cs(ctx, hir, core_out.quant_metas[qidx].binder_tys[bi], 24u32);
                    let (fv, ft) = ctx.fresh_fvar();
                    fvs.push((fv, bty));
                    q_binds.push((core_out.quant_metas[qidx].binder_slots[bi], ft, bty));
                    env.st.vars.push(VarBind { fvar: fv, term: ft, ty: bty });
                }
                let body_opt = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], true, next);
                while q_binds.len() > mark { let _ = q_binds.pop(); }
                while env.st.vars.len() > st_mark { let _ = env.st.vars.pop(); }
                let Option::Some(mut cur) = body_opt else { return Option::None; };
                let mut bi2 = nb;
                while bi2 > 0usize decreases bi2 {
                    bi2 -= 1usize;
                    let (fv, bty) = fvs[bi2];
                    cur = if is_forall { ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, bty, fv, cur) } else {
                        ctx.mk_app2(ctx.base.exists_1, bty, ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, bty, fv, cur))
                    };
                }
                return Option::Some(cur);
            }
            let ext_name = resolve_ext_spec_name(core_out, raw);
            if ext_name.is_empty() { return Option::None; }
            let short = last_path_seg(ext_name.as_str());
            // Qualified standard algebraic/sequence ops (NEVER bare short names!).
            if ext_name.ends_with("Seq::empty") && args.is_empty() {
                ctx.ensure_list_helpers();
                return Option::Some(ctx.arena.app(ctx.base.list_nil_0, ctx.base.nat_ty));
            }
            if ext_name.ends_with("Seq::singleton") && args.len() == 1usize {
                ctx.ensure_list_helpers();
                let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let vt = infer_exec_cic_ty(ctx, env, v);
                return Option::Some(ctx.mk_app3(ctx.base.list_cons_0, vt, v, ctx.arena.app(ctx.base.list_nil_0, vt)));
            }
            if (ext_name.ends_with("Seq::push") || ext_name.as_str() == "push") && args.len() == 2usize {
                ctx.ensure_list_helpers();
                let s = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                if ext_name.as_str() != "push" || list_elem_ty_cs(ctx, infer_exec_cic_ty(ctx, env, s)).is_some() {
                    let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                    let ety = match list_elem_ty_cs(ctx, infer_exec_cic_ty(ctx, env, s)) { Option::Some(e) => e, Option::None => infer_exec_cic_ty(ctx, env, v) };
                    return Option::Some(ctx.mk_app3(ctx.helpers.list_snoc_def, ety, s, v));
                }
            }
            if ext_name.ends_with("Seq::append") && args.len() == 2usize {
                ctx.ensure_list_helpers();
                let a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let b = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                let ety = match list_elem_ty_cs(ctx, infer_exec_cic_ty(ctx, env, a)) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
                return Option::Some(ctx.mk_app3(ctx.base.list_append_0, ety, a, b));
            }
            if ext_name.ends_with("Option::Some") && args.len() == 1usize {
                ctx.ensure_option_inductive();
                let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                return Option::Some(ctx.mk_app2(ctx.helpers.opt_some_0, infer_exec_cic_ty(ctx, env, v), v));
            }
            if ext_name.ends_with("Option::None") && args.is_empty() {
                ctx.ensure_option_inductive();
                let (rh, ra) = ctx.unfold_app_head(ret_ty);
                let ety = if ctx.helpers.opt_emitted && ra.len() == 1usize { match ctx.arena.term_node(rh) {
                    TermNode::Const { name, .. } => if name == ctx.helpers.opt_name { ra[0usize] } else {
                        ctx.base.nat_ty
                    },
                    _ => ctx.base.nat_ty
                }
                } else { ctx.base.nat_ty };
                return Option::Some(ctx.arena.app(ctx.helpers.opt_none_0, ety));
            }
            if ext_name.ends_with("Ordering::Less") || ext_name.ends_with("Ordering::Equal") || ext_name.ends_with("Ordering::Greater") {
                let onm = ctx.ensure_ordering_inductive();
                return Option::Some(ctx.arena.const_term(ctx.arena.name_str(onm, short.as_str()), &[]));
            }
            for ki in 0usize..ctx.kernel_fn_fvars.len() {
                if ctx.kernel_fn_fvars[ki].name == short || ctx.kernel_fn_fvars[ki].name == ext_name {
                    let mut cur = ctx.kernel_fn_fvars[ki].fvar_term;
                    for ai in 0usize..args.len() {
                        let at = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[ai], false, next)?;
                        cur = ctx.arena.app(cur, at);
                    }
                    return Option::Some(cur);
                }
            }
            let dn_opt = match lookup_def_cic_by_ext_name(ctx, ext_name.as_str()) {
                Option::Some(dn) => Option::Some(dn),
                Option::None => match elaborate_core_exec_fn_by_name(ctx, hir, core_out, ext_name.as_str(), short.as_str()) { Result::Ok(dn) => Option::Some(dn), Result::Err(_) => Option::None },
            };
            if let Option::Some(dn) = dn_opt {
                let mut cur = ctx.arena.const_term(dn, &[]);
                for ai in 0usize..args.len() {
                    let at = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[ai], false, next)?;
                    cur = ctx.arena.app(cur, at);
                }
                let rt = match ctx.def_ret_by_cic.get(&dn.index()) { Option::Some(t) => *t, Option::None => ctx.base.nat_ty };
                return Option::Some(if expect_prop && rt == ctx.base.bool_ty { ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true) } else {
                    cur
                }
                );
            }
            // Registered local struct/enum constructor (`Type::Ctor`).
            let bs = ext_name.as_bytes();
            let (mut last_sep, mut prev_sep, mut si): (Option<usize>, Option<usize>, usize) = (Option::None, Option::None, 0usize);
            while si + 1usize < bs.len() decreases bs.len() - si {
                if bs[si] == b':' && bs[si + 1usize] == b':' {
                    prev_sep = last_sep;
                    last_sep = Option::Some(si);
                    si += 2usize;
                } else { si += 1usize; }
            }
            if let Option::Some(ls) = last_sep {
                let ts = match prev_sep { Option::Some(ps) => ps + 2usize, Option::None => 0usize };
                let mut ty_s = String::with_capacity(ls - ts);
                for j in ts..ls { ty_s.push(bs[j] as char); }
                if let Option::Some(ik_ref) = ctx.induct_by_short.get(&ty_s) {
                    let mut cnm_opt: Option<NameId> = Option::None;
                    if let Option::Some(im) = ctx.inducts.get(ik_ref) {
                        for ci in 0usize..im.ctors.len() {
                            if im.ctors[ci].short_name == short {
                                cnm_opt = Option::Some(im.ctors[ci].cic_name);
                                break;
                            }
                        }
                    }
                    if let Option::Some(cnm) = cnm_opt {
                        let mut cur = ctx.arena.const_term(cnm, &[]);
                        for ai in 0usize..args.len() {
                            let at = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[ai], false, next)?;
                            cur = ctx.arena.app(cur, at);
                        }
                        return Option::Some(cur);
                    }
                }
            }
            Option::None
        }
        CoreExpr::Op(op, args) => match op {
            SpecOp::IntAdd
            | SpecOp::IntSub
            | SpecOp::IntMul
            | SpecOp::IntTDiv
            | SpecOp::IntEDiv
            | SpecOp::IntTMod
            | SpecOp::IntEMod
            | SpecOp::Lt
            | SpecOp::Le
            | SpecOp::WordOp(CoreOp::Wrap(Bin::Add, _, _))
            | SpecOp::WordOp(CoreOp::Wrap(Bin::Sub, _, _))
            | SpecOp::WordOp(CoreOp::Wrap(Bin::Mul, _, _))
            | SpecOp::WordOp(CoreOp::Wrap(Bin::And, _, _))
            | SpecOp::WordOp(CoreOp::Wrap(Bin::Shl, _, _))
            | SpecOp::WordOp(CoreOp::Wrap(Bin::Shr, _, _)) => {
                if args.len() < 2usize { return Option::None; }
                let a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let b = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                apply_core_bin_spec_op(ctx, *op, a, b, expect_prop)
            }
            SpecOp::Eq | SpecOp::Ne => {
                if args.len() < 2usize { return Option::None; }
                let mut a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let mut b = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                let (ta, tb) = (infer_exec_cic_ty(ctx, env, a), infer_exec_cic_ty(ctx, env, b));
                let eq_ty = if ta != ctx.base.nat_ty { ta } else { tb };
                if let Option::Some(ety) = list_elem_ty_cs(ctx, eq_ty) {
                    let nil_n = ctx.arena.app(ctx.base.list_nil_0, ctx.base.nat_ty);
                    if a == nil_n && ety != ctx.base.nat_ty {
                        a = ctx.arena.app(ctx.base.list_nil_0, ety);
                    }
                    if b == nil_n && ety != ctx.base.nat_ty {
                        b = ctx.arena.app(ctx.base.list_nil_0, ety);
                    }
                }
                let eq_t = ctx.mk_eq(eq_ty, a, b);
                let res_p = if *op == SpecOp::Eq { eq_t } else { ctx.arena.app(ctx.base.not_c, eq_t) };
                if expect_prop { Option::Some(res_p) } else if eq_ty == ctx.base.nat_ty {
                    let beq = ctx.mk_app2(ctx.base.nat_beq, a, b);
                    Option::Some(if *op == SpecOp::Eq { beq } else {
                        ctx.arena.app(ctx.base.bool_not, beq)
                    }
                    )
                } else { Option::Some(res_p) }
            }
            SpecOp::And => {
                if args.len() < 2usize { return Option::None; }
                if expect_prop {
                    let mut arms = Vec::<(Option<u64>, CoreExpr)>::new();
                    let mut scrut_opt: Option<CoreExpr> = Option::None;
                    if collect_spec_match_arms(expr, &mut arms, &mut scrut_opt, 16u32) && !arms.is_empty() {
                        if let Option::Some(scrut_e) = scrut_opt {
                            if let Option::Some(st_t) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &scrut_e, false, next) {
                                let sty = infer_exec_cic_ty(ctx, env, st_t);
                                let (sh, sa) = ctx.unfold_app_head(sty);
                                if ctx.helpers.opt_emitted && sa.len() == 1usize {
                                    if let TermNode::Const { name, .. } = ctx.arena.term_node(sh) {
                                        if name == ctx.helpers.opt_name {
                                            let ety = sa[0usize];
                                            let (mut none_p, mut some_p) = (ctx.base.true_ty, ctx.base.true_ty);
                                            let (fv_s, s_t) = ctx.fresh_fvar();
                                            for ai in 0usize..arms.len() {
                                                let ko = arms[ai].0;
                                                if (ko == Option::Some(0u64) || ko.is_none()) && none_p == ctx.base.true_ty {
                                                    if let Option::Some(p) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &arms[ai].1, true, next) {
                                                        none_p = p;
                                                    }
                                                }
                                                if (ko == Option::Some(1u64) || ko.is_none()) && some_p == ctx.base.true_ty {
                                                    let (em, vm) = (env.enum_fields.len(), env.st.vars.len());
                                                    env.enum_fields.push(CoreEnumField { scrut: st_t, fidx: 1u32, val: s_t, ty: ety });
                                                    env.st.vars.push(VarBind { fvar: fv_s, term: s_t, ty: ety });
                                                    if let Option::Some(p) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &arms[ai].1, true, next) {
                                                        some_p = p;
                                                    }
                                                    while env.enum_fields.len() > em {
                                                        let _ = env.enum_fields.pop();
                                                    }
                                                    while env.st.vars.len() > vm {
                                                        let _ = env.st.vars.pop();
                                                    }
                                                }
                                            }
                                            let (fom, _) = ctx.fresh_fvar();
                                            return Option::Some(ctx.mk_app5(ctx.helpers.opt_rec_1_0, ety, ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, sty, fom, ctx.base.prop_ty), none_p, ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ety, fv_s, some_p), st_t));
                                        }
                                    }
                                }
                                if let Option::Some(ik) = lookup_induct_for_cic_ty(ctx, sty) {
                                    let mut rec_nm = NameId::ANONYMOUS;
                                    let mut cfields = Vec::<Vec<(TermId, bool)>>::new();
                                    if let Option::Some(im) = ctx.inducts.get(&ik) {
                                        if im.ctors.len() > 1usize {
                                            rec_nm = im.rec_name;
                                            for ci in 0usize..im.ctors.len() {
                                                let mut fs = Vec::<(TermId, bool)>::with_capacity(im.ctors[ci].fields.len());
                                                for fi_c in 0usize..im.ctors[ci].fields.len() {
                                                    fs.push((im.ctors[ci].fields[fi_c].ty, im.ctors[ci].fields[fi_c].is_rec));
                                                }
                                                cfields.push(fs);
                                            }
                                        }
                                    }
                                    if rec_nm != NameId::ANONYMOUS {
                                        let (_, ind_params) = ctx.unfold_app_head(sty);
                                        let (fom, _) = ctx.fresh_fvar();
                                        let d = BinderInfo::Default;
                                        let mut rec_t = ctx.arena.const_term(rec_nm, &[ctx.base.lvl_one]);
                                        for pi in 0usize..ind_params.len() { rec_t = ctx.arena.app(rec_t, ind_params[pi]); }
                                        rec_t = ctx.arena.app(rec_t, ctx.mk_lam_fv(ctx.base.nm_t, d, sty, fom, ctx.base.prop_ty));
                                        for ci in 0usize..cfields.len() {
                                            let (em, vm) = (env.enum_fields.len(), env.st.vars.len());
                                            let mut fvs_c = Vec::<(FVarId, TermId, bool)>::with_capacity(cfields[ci].len());
                                            for fic in 0usize..cfields[ci].len() {
                                                let (fv, ft) = ctx.fresh_fvar();
                                                let fty = cfields[ci][fic].0;
                                                fvs_c.push((fv, fty, cfields[ci][fic].1));
                                                env.enum_fields.push(CoreEnumField { scrut: st_t, fidx: u32::truncate(fic + 1usize), val: ft, ty: fty });
                                                env.st.vars.push(VarBind { fvar: fv, term: ft, ty: fty });
                                            }
                                            let mut arm_p = ctx.base.true_ty;
                                            for ai in 0usize..arms.len() {
                                                let ko = arms[ai].0;
                                                if ko == Option::Some(ci as u64) || ko.is_none() {
                                                    if let Option::Some(p) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &arms[ai].1, true, next) {
                                                        arm_p = p;
                                                        break;
                                                    }
                                                }
                                            }
                                            while env.enum_fields.len() > em { let _ = env.enum_fields.pop(); }
                                            while env.st.vars.len() > vm { let _ = env.st.vars.pop(); }
                                            let mut ri = fvs_c.len();
                                            while ri > 0usize decreases ri {
                                                ri -= 1usize;
                                                if fvs_c[ri].2 {
                                                    let (fih, _) = ctx.fresh_fvar();
                                                    arm_p = ctx.mk_lam_fv(ctx.base.nm_ih, d, ctx.base.prop_ty, fih, arm_p);
                                                }
                                            }
                                            let mut fi_c = fvs_c.len();
                                            while fi_c > 0usize decreases fi_c {
                                                fi_c -= 1usize;
                                                arm_p = ctx.mk_lam_fv(ctx.base.nm_x, d, fvs_c[fi_c].1, fvs_c[fi_c].0, arm_p);
                                            }
                                            rec_t = ctx.arena.app(rec_t, arm_p);
                                        }
                                        return Option::Some(ctx.arena.app(rec_t, st_t));
                                    }
                                }
                            }
                        }
                    }
                }
                let a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], expect_prop, next)?;
                let b = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], expect_prop, next)?;
                Option::Some(ctx.mk_app2(if expect_prop { ctx.base.and_c } else { ctx.base.bool_and }, a, b))
            }
            SpecOp::Or => {
                if args.len() < 2usize { return Option::None; }
                let a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], expect_prop, next)?;
                let b = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], expect_prop, next)?;
                Option::Some(ctx.mk_app2(if expect_prop { ctx.base.or_c } else { ctx.base.bool_or }, a, b))
            }
            SpecOp::Not => {
                if args.is_empty() { return Option::None; }
                let a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], expect_prop, next)?;
                Option::Some(ctx.arena.app(if expect_prop { ctx.base.not_c } else { ctx.base.bool_not }, a))
            }
            SpecOp::Implies | SpecOp::Iff => {
                if args.len() < 2usize { return Option::None; }
                let a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], true, next)?;
                let b = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], true, next)?;
                Option::Some(if *op == SpecOp::Implies { ctx.mk_arrow(a, b) } else {
                    ctx.mk_app2(ctx.base.iff_c, a, b)
                }
                )
            }
            SpecOp::WordOp(CoreOp::Len) => {
                if args.is_empty() { return Option::None; }
                let bt = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                ctx.ensure_list_helpers();
                let ety = match list_elem_ty_cs(ctx, infer_exec_cic_ty(ctx, env, bt)) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
                Option::Some(ctx.mk_app2(ctx.helpers.list_len_def, ety, bt))
            }
            SpecOp::WordOp(CoreOp::Index) => {
                if args.len() < 2usize { return Option::None; }
                let bt = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let it = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                ctx.ensure_list_helpers();
                let ety = match list_elem_ty_cs(ctx, infer_exec_cic_ty(ctx, env, bt)) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
                let dval = ctx.default_val_of_ty(ety, 8u32)?;
                Option::Some(ctx.mk_app4(ctx.helpers.list_get_def, ety, bt, it, dval))
            }
            SpecOp::WordOp(CoreOp::Get(fidx)) => {
                if args.is_empty() { return Option::None; }
                let bt = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                if let Option::Some((fv_t, _)) = env.lookup_enum_field(bt, *fidx) {
                    return Option::Some(fv_t);
                }
                let bty = infer_exec_cic_ty(ctx, env, bt);
                let pa = prod_arity_cs(ctx, bty, 16u32);
                if pa > 1usize { return Option::Some(unpack_prod_val_cs(ctx, bt, *fidx as usize, pa)); }
                if let Option::Some(ik) = lookup_induct_for_cic_ty(ctx, bty) {
                    let mut inm = NameId::ANONYMOUS;
                    if let Option::Some(im) = ctx.inducts.get(&ik) { if im.ctors.len() == 1usize {
                        inm = im.cic_name;
                    }
                    }
                    if inm != NameId::ANONYMOUS { return Option::Some(ctx.arena.proj(inm, *fidx, bt)); }
                }
                Option::None
            }
            SpecOp::WordOp(CoreOp::Widen(sg, fw, tw)) => {
                if args.is_empty() { return Option::None; }
                let av = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                Option::Some(eval_widen_cic(ctx, *sg, *fw, *tw, av))
            }
            SpecOp::WordOp(CoreOp::Select) => {
                if args.len() < 3usize { return Option::None; }
                let cp = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], true, next)?;
                let tv = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], expect_prop, next)?;
                let ev = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[2usize], expect_prop, next)?;
                if expect_prop {
                    Option::Some(ctx.mk_app2(ctx.base.and_c, ctx.mk_arrow(cp, tv), ctx.mk_arrow(ctx.arena.app(ctx.base.not_c, cp), ev)))
                }
                else {
                    let dec = ctx.build_decidable(cp, 16u32)?;
                    Option::Some(ctx.mk_app5(ctx.base.ite_1, infer_exec_cic_ty(ctx, env, tv), cp, dec, tv, ev))
                }
            }
            SpecOp::WordOp(CoreOp::Make(_, _)) => {
                if args.is_empty() { return Option::Some(ctx.base.unit_val); }
                let mut vs = Vec::<TermId>::with_capacity(args.len());
                let mut ts = Vec::<TermId>::with_capacity(args.len());
                for ai in 0usize..args.len() {
                    let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[ai], false, next)?;
                    ts.push(infer_exec_cic_ty(ctx, env, v));
                    vs.push(v);
                }
                if vs.len() == 1usize { return Option::Some(vs[0usize]); }
                ctx.ensure_prod_inductive();
                let last = vs.len() - 1usize;
                let mut av = vs[last];
                let mut at = ts[last];
                let mut i = last;
                while i > 0usize decreases i {
                    i -= 1usize;
                    av = ctx.mk_app4(ctx.helpers.prod_mk_0_0, ts[i], at, vs[i], av);
                    at = ctx.mk_app2(ctx.helpers.prod_0_0, ts[i], at);
                }
                Option::Some(av)
            }
            _ => Option::None,
        },
    }
}

fn assume_core_loop_exit_not_cond(ctx: &mut SpecElabCtx, st: &mut ProofState, law_nm: &str, cond_prop: TermId, dec_meas: TermId, fuel_t: TermId, inv_prop: TermId, inv_fin_pf: TermId, h_exit_pf: TermId) -> Result<(), SpecElabErr> with Alloc + div {
    let (nat, d, zero, one) = (ctx.base.nat_ty, BinderInfo::Default, ctx.arena.nat_lit(0u64), ctx.arena.nat_lit(1u64));
    let (fhc_ex, hc_ex) = ctx.fresh_fvar();
    let (fx_l, x_l) = ctx.fresh_fvar();
    let hpos = {
        let mut snc = st.clone_state();
        ctx.assume_hyp(&mut snc, hc_ex, cond_prop, 8u32);
        match ctx.prove_goal(&mut snc, ctx.mk_app2(ctx.base.nat_lt, zero, dec_meas), 8u32) {
            Result::Ok(p) => p, Result::Err(_) => return Result::Err(core_proof_err(law_nm, "measure > 0"))
        }
    };
    let (s_fuel, one_f, z_f) = (ctx.arena.app(ctx.base.nat_succ, fuel_t), ctx.mk_app2(ctx.base.nat_add, one, fuel_t), ctx.mk_app2(ctx.base.nat_add, zero, fuel_t));
    let s2 = ctx.mk_app5(ctx.base.nat_le_trans, one_f, ctx.mk_app2(ctx.base.nat_add, dec_meas, fuel_t), fuel_t, ctx.mk_app4(ctx.helpers.nat_add_le_add_right, one, dec_meas, hpos, fuel_t), ctx.arena.app(h_exit_pf, hc_ex));
    let eq_1f = ctx.mk_eq_trans(nat, one_f, ctx.arena.app(ctx.base.nat_succ, z_f), s_fuel, ctx.mk_app2(ctx.base.nat_succ_add, zero, fuel_t), ctx.mk_congr_arg(nat, nat, z_f, fuel_t, ctx.base.nat_succ, ctx.arena.app(ctx.base.nat_zero_add, fuel_t)));
    let not_c_pf = ctx.mk_lam_fv(ctx.base.nm_h, d, cond_prop, fhc_ex, ctx.mk_app2(ctx.base.nat_lt_irrefl, fuel_t, ctx.mk_eq_ndrec(nat, one_f, ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fx_l, ctx.mk_app2(ctx.base.nat_le, x_l, fuel_t)), s2, s_fuel, eq_1f)));
    ctx.assume_hyp(st, not_c_pf, ctx.arena.app(ctx.base.not_c, cond_prop), 8u32);
    let (ch, ca) = ctx.unfold_app_head(cond_prop);
    if let TermNode::Const { name: cn, .. } = ctx.arena.term_node(ch) {
        if cn == ctx.base.nm_nat_lt && ca.len() == 2usize {
            if let Result::Ok(h_xy) = ctx.prove_goal(st, ctx.mk_app2(ctx.base.nat_le, ca[0usize], ca[1usize]), 4u32) {
                let heq = ctx.mk_app4(ctx.helpers.nat_le_antisymm, ca[0usize], ca[1usize], h_xy, ctx.mk_app3(ctx.helpers.nat_le_of_not_lt, ca[0usize], ca[1usize], not_c_pf));
                ctx.assume_hyp(st, heq, ctx.mk_eq(nat, ca[0usize], ca[1usize]), 4u32);
                let (sfv, dst, eqd) = match (ctx.arena.term_node(ca[0usize]), ctx.arena.term_node(ca[1usize])) {
                    (TermNode::FVar(fv), _) => (Option::Some(fv), ca[1usize], heq),
                    (_, TermNode::FVar(fv)) => (Option::Some(fv), ca[0usize], ctx.mk_eq_symm(nat, ca[0usize], ca[1usize], heq)),
                    _ => (Option::None, zero, heq),
                };
                if let Option::Some(cfv) = sfv {
                    let ie = ctx.subst_fvar(inv_prop, cfv, dst);
                    if ie != inv_prop {
                        ctx.assume_hyp(st, ctx.mk_eq_ndrec(nat, ctx.arena.fvar(cfv), ctx.mk_lam_fv(ctx.base.nm_x, d, nat, cfv, inv_prop), inv_fin_pf, dst, eqd), ie, 8u32);
                    }
                }
            }
        }
    }
    Result::Ok(())
}

fn wrap_core_opt_proof(ctx: &mut SpecElabCtx, has_opt: bool, opt_ret_ty: TermId, ret_ty: TermId, vars_ty: TermId, packed_vars: TermId, fs_st: FVarId, goal_tmpl: TermId, opt_t: TermId, r_fv: FVarId, post_tmpl: TermId, none_pf: TermId) -> TermId with Alloc {
    if !has_opt { return none_pf; }
    let (fo_m, om_t) = ctx.fresh_fvar();
    let (fr_s, r_s) = ctx.fresh_fvar();
    let (fh_rs, h_rs) = ctx.fresh_fvar();
    let d = BinderInfo::Default;
    ctx.mk_app5(ctx.helpers.opt_rec_0_0, ret_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ret_ty, fo_m, ctx.subst_fvar(goal_tmpl, fs_st, ctx.mk_app4(ctx.helpers.prod_mk_0_0, opt_ret_ty, vars_ty, om_t, packed_vars))), none_pf, ctx.mk_lam_fv(ctx.base.nm_x, d, ret_ty, fr_s, ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.subst_fvar(post_tmpl, r_fv, r_s), fh_rs, h_rs)), opt_t)
}

fn wrap_core_prod_rec_proof(ctx: &mut SpecElabCtx, st_t: TermId, has_opt: bool, opt_ret_ty: TermId, opt_fv: FVarId, opt_t: TermId, vars: &[CoreLoopVar], vars_ty: TermId, state_ty: TermId, st_fv: FVarId, goal_tmpl: TermId, inner_pf: TermId) -> TermId with Alloc {
    let (m, d) = (vars.len(), BinderInfo::Default);
    let (mut cur_pf, mut rest_fv, mut rest_ty) = if m == 0usize { (inner_pf, ctx.fresh_fvar().0, vars_ty) } else {
        (inner_pf, vars[m - 1usize].fv, vars[m - 1usize].ty)
    };
    let mut j = if m > 0usize { m - 1usize } else { 0usize };
    while j > 0usize decreases j {
        j -= 1usize;
        let pair_ty = ctx.mk_app2(ctx.helpers.prod_0_0, vars[j].ty, rest_ty);
        let (fp, p_t) = ctx.fresh_fvar();
        let (mut p_full, mut p_fty, mut k) = (p_t, pair_ty, j);
        while k > 0usize decreases k {
            k -= 1usize;
            p_full = ctx.mk_app4(ctx.helpers.prod_mk_0_0, vars[k].ty, p_fty, vars[k].var_t, p_full);
            p_fty = ctx.mk_app2(ctx.helpers.prod_0_0, vars[k].ty, p_fty);
        }
        if has_opt { p_full = ctx.mk_app4(ctx.helpers.prod_mk_0_0, opt_ret_ty, vars_ty, opt_t, p_full); }
        cur_pf = ctx.mk_app5(ctx.helpers.prod_rec_0_0_0, vars[j].ty, rest_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, pair_ty, fp, ctx.subst_fvar(goal_tmpl, st_fv, p_full)), ctx.mk_lam_fv(ctx.base.nm_x, d, vars[j].ty, vars[j].fv, ctx.mk_lam_fv(ctx.base.nm_y, d, rest_ty, rest_fv, cur_pf)), p_t);
        rest_fv = fp;
        rest_ty = pair_ty;
    }
    if has_opt {
        let (fs, s) = ctx.fresh_fvar();
        return ctx.mk_app5(ctx.helpers.prod_rec_0_0_0, opt_ret_ty, vars_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, state_ty, fs, ctx.subst_fvar(goal_tmpl, st_fv, s)), ctx.mk_lam_fv(ctx.base.nm_x, d, opt_ret_ty, opt_fv, ctx.mk_lam_fv(ctx.base.nm_y, d, vars_ty, rest_fv, cur_pf)), st_t);
    }
    if m == 0usize { cur_pf } else { ctx.subst_fvar(cur_pf, rest_fv, st_t) }
}

fn eval_core_opnd_exec(ctx: &mut SpecElabCtx, opnd: &Opnd<CoreDX>, p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId]) -> (TermId, TermId) with Alloc {
    let t = core_opnd_term(ctx, opnd, p_terms, r_terms);
    let ty = match opnd {
        Opnd::Param(k) => if (*k as usize) < p_tys.len() { p_tys[*k as usize] } else { ctx.base.nat_ty },
        Opnd::Res(r) => if (*r as usize) < r_tys.len() { r_tys[*r as usize] } else { ctx.base.nat_ty },
        Opnd::Lit(Val::Bool(_)) => ctx.base.bool_ty,
        Opnd::Lit(Val::Word(_, _)) | Opnd::Lit(Val::Ptr(_)) => ctx.base.nat_ty,
        Opnd::Lit(_) => ctx.base.unit_ty,
    };
    (t, ty)
}

fn lookup_make_meta_cs(core_out: &CoreElabOutput, fid: FunId, pt: Pt) -> Option<usize> {
    for i in 0usize..core_out.make_metas.len() {
        if core_out.make_metas[i].fid == fid && core_out.make_metas[i].pt == pt {
            return Option::Some(i);
        }
    }
    Option::None
}

fn count_callee_hir_params(hir: &HirArena, core_out: &CoreElabOutput, callee_fid: FunId, fallback: usize) -> usize {
    for i in 0usize..core_out.item_funs.len() {
        if core_out.item_funs[i].1 == callee_fid {
            let iid = core_out.item_funs[i].0;
            if (iid.index() as usize) < hir.items.len() {
                if let HirItemKind::Fn { params, .. } = &hir.items[iid.index() as usize].kind {
                    return params.len();
                }
            }
        }
    }
    fallback
}

fn lookup_ghost_call_arg_cs(core_out: &CoreElabOutput, fid: FunId, pt: Pt, arg_idx: usize) -> Option<usize> {
    for i in 0usize..core_out.ghost_call_args.len() {
        if core_out.ghost_call_args[i].fid == fid && core_out.ghost_call_args[i].pt == pt && core_out.ghost_call_args[i].arg_idx == arg_idx {
            return Option::Some(i);
        }
    }
    Option::None
}

fn run_point_asserts_at(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, pt: Pt, env: &mut CoreExecEnv, p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId], prove: bool) with Alloc + div {
    if !prove { return; }
    for pai in 0usize..core_out.point_asserts.len() {
        let pa = &core_out.point_asserts[pai];
        if pa.fid != fid || pa.pt != pt { continue; }
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        if let Option::Some(prop_t) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, Option::None, ctx.base.unit_ty, 1usize, &mut qb, &pa.expr, true, 32u32) {
            if !pa.is_lemma {
                ctx.instantiate_fn_ensures_in_term(prop_t, &mut env.st, 16u32);
                let mut st_try = env.st.clone_state();
                for ui in 0usize..pa.unfold_names.len() {
                    let hint_s = last_path_seg(pa.unfold_names[ui].as_str());
                    for di in 0usize..ctx.decls.len() {
                        if let crate::spec_elab::SpecDecl::Thm { name, ty, .. } = &ctx.decls[di] {
                            let tnm = *name;
                            let tty = *ty;
                            let mat = ctx.arena.names().materialize(tnm);
                            let lstr = hir_name_to_string(&mat);
                            if last_path_seg(lstr.as_str()) == hint_s {
                                let lpf = ctx.arena.const_term(tnm, &[]);
                                ctx.assume_hyp(&mut st_try, lpf, tty, 4u32);
                            }
                        }
                    }
                }
                if let Result::Ok(pf) = prove_core_goal_conj(ctx, &mut st_try, prop_t, 6u32) {
                    ctx.assume_hyp(&mut env.st, pf, prop_t, 6u32);
                }
            }
        }
    }
}

fn eval_widen_cic(ctx: &mut SpecElabCtx, sg: Sg, from_w: W, to_w: W, av: TermId) -> TermId with Alloc {
    let (fb, tb) = (width_bits_u64(from_w), width_bits_u64(to_w));
    if sg != Sg::S || tb <= fb || fb == 0u64 || fb >= 64u64 {
        return av;
    }
    let av_m = ctx.mk_app2(ctx.base.nat_mod, av, ctx.arena.nat_lit(1u64 << u32::truncate(fb)));
    let half = ctx.arena.nat_lit(1u64 << u32::truncate(fb - 1u64));
    let ext_v: u64 = if tb >= 64u64 { 0u64.wrapping_sub(1u64 << u32::truncate(fb)) } else { (1u64 << u32::truncate(tb)) - (1u64 << u32::truncate(fb)) };
    let cond = ctx.mk_app2(ctx.base.nat_lt, av_m, half);
    let dec = ctx.mk_app2(ctx.base.nat_dec_lt, av_m, half);
    ctx.mk_app5(ctx.base.ite_1, ctx.base.nat_ty, cond, dec, av_m, ctx.mk_app2(ctx.base.nat_add, av_m, ctx.arena.nat_lit(ext_v)))
}

fn eval_core_cmp_exec(
    ctx: &mut SpecElabCtx,
    env: &mut CoreExecEnv,
    rel: CmpRel,
    a0: TermId,
    ta: TermId,
    b0: TermId,
    tb: TermId,
) -> Option<TermId> with Alloc + div {
    let a = if ta == ctx.base.nat_ty && tb != ctx.base.nat_ty { coerce_unit_enum_lit_cs(ctx, a0, tb) } else { a0 };
    let b = if tb == ctx.base.nat_ty && ta != ctx.base.nat_ty { coerce_unit_enum_lit_cs(ctx, b0, ta) } else { b0 };
    let is_bool = ta == ctx.base.bool_ty || tb == ctx.base.bool_ty;
    let is_non_nat = is_bool || ta != ctx.base.nat_ty || tb != ctx.base.nat_ty;
    if is_non_nat && (rel == CmpRel::Eq || rel == CmpRel::Ne) {
        let eq_ty = if is_bool { ctx.base.bool_ty } else if ta != ctx.base.nat_ty { ta } else { tb };
        let eq_p = ctx.mk_eq(eq_ty, a, b);
        let p = if rel == CmpRel::Eq { eq_p } else { ctx.arena.app(ctx.base.not_c, eq_p) };
        let np = if rel == CmpRel::Eq { ctx.arena.app(ctx.base.not_c, eq_p) } else { eq_p };
        let dec = ctx.build_decidable(p, 16u32)?;
        let v = ctx.mk_app2(ctx.base.decidable_decide, p, dec);
        env.bool_props.push(mk_core_bool_prop(v, Option::Some(p), Option::Some(np)));
        return Option::Some(v);
    }
    let (tp, fp, bv) = match rel {
        CmpRel::Lt => (ctx.mk_app2(ctx.base.nat_lt, a, b), ctx.mk_app2(ctx.base.nat_le, b, a), ctx.mk_app2(ctx.base.nat_ble, ctx.arena.app(ctx.base.nat_succ, a), b)),
        CmpRel::Le => (ctx.mk_app2(ctx.base.nat_le, a, b), ctx.mk_app2(ctx.base.nat_lt, b, a), ctx.mk_app2(ctx.base.nat_ble, a, b)),
        CmpRel::Eq => {
            let ep = ctx.mk_eq(ctx.base.nat_ty, a, b);
            (ep, ctx.arena.app(ctx.base.not_c, ep), ctx.mk_app2(ctx.base.nat_beq, a, b))
        }
        CmpRel::Ne => {
            let ep = ctx.mk_eq(ctx.base.nat_ty, a, b);
            (ctx.arena.app(ctx.base.not_c, ep), ep, ctx.arena.app(ctx.base.bool_not, ctx.mk_app2(ctx.base.nat_beq, a, b)))
        }
    };
    env.bool_props.push(mk_core_bool_prop(bv, Option::Some(tp), Option::Some(fp)));
    Option::Some(bv)
}

fn eval_core_block_body_exec(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>,
    blk_id: u32, blk: &Block<CoreDX>, env: &mut CoreExecEnv, p_terms: &[TermId], p_tys: &[TermId],
    r_terms: &mut Vec<TermId>, r_tys: &mut Vec<TermId>, sink: &CoreExecSink, prove: bool,
) -> Result<Option<TermId>, SpecElabErr> with Alloc + div {
    let mut div_self_res_opt: Option<TermId> = Option::None;
    for ii in 0usize..blk.body.len() {
        let pt = Pt::new(blk_id, u32::truncate(ii));
        run_point_asserts_at(ctx, hir, core_out, fid, pt, env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), prove);
        let (inst, out_tys) = (&blk.body[ii].0, &blk.body[ii].1);
        let n_outs = out_tys.len();
        if n_outs == 0usize { continue; }
        // Qualified `std::alloc::vec::Vec::{push,truncate}` at `mut_havoc_pts`; FAIL CLOSED on all other `&mut` havocs!
        if lookup_mut_havoc(core_out, fid, pt).is_some() {
            let mut handled_vec = false;
            if ii > 0usize {
                if let Inst::Call(Callee::Extern(eid), cargs) = &blk.body[ii - 1usize].0 {
                    let epath = lookup_extern_path(core_out, fid, eid.raw());
                    let eps = epath.as_str();
                    let is_vpush = eps == "std::alloc::vec::Vec::push";
                    let is_vtrunc = eps == "std::alloc::vec::Vec::truncate";
                    if (is_vpush || is_vtrunc) && cargs.len() == 2usize {
                        let (old_v, old_ty) = eval_core_opnd_exec(ctx, &cargs[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                        let (arg_v, arg_ty) = eval_core_opnd_exec(ctx, &cargs[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                        if let Option::Some(mut ety) = list_elem_ty_cs(ctx, old_ty) {
                            ctx.ensure_list_helpers();
                            let mut out_list_ty = old_ty;
                            let nv = if is_vpush {
                                let nil_old = ctx.arena.app(ctx.base.list_nil_0, ety);
                                if old_v == nil_old {
                                    if ety == ctx.base.nat_ty && arg_ty != ctx.base.nat_ty {
                                        ety = arg_ty;
                                        out_list_ty = ctx.arena.app(ctx.base.list_0, ety);
                                    }
                                    let nil_t = ctx.arena.app(ctx.base.list_nil_0, ety);
                                    ctx.mk_app3(ctx.base.list_cons_0, ety, arg_v, nil_t)
                                } else {
                                    ctx.reduce_whnf(ctx.mk_app3(ctx.helpers.list_snoc_def, ety, old_v, arg_v), 16u32)
                                }
                            } else {
                                ctx.ensure_list_take_helpers();
                                let nt = ctx.mk_app3(ctx.helpers.list_take_def, ety, arg_v, old_v);
                                if prove {
                                    if let Result::Ok(hle) = ctx.prove_goal(&mut env.st, ctx.mk_app2(ctx.base.nat_le, arg_v, ctx.mk_app2(ctx.helpers.list_len_def, ety, old_v)), 6u32) {
                                        ctx.assume_hyp(&mut env.st, ctx.mk_app4(ctx.helpers.list_len_take, ety, arg_v, old_v, hle), ctx.mk_eq(ctx.base.nat_ty, ctx.mk_app2(ctx.helpers.list_len_def, ety, nt), arg_v), 4u32);
                                    }
                                    if let Option::Some(dval) = ctx.default_val_of_ty(ety, 8u32) {
                                        let (fk_t, k_t) = ctx.fresh_fvar();
                                        let gt_prop = ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, ctx.base.nat_ty, fk_t, ctx.mk_arrow(ctx.mk_app2(ctx.base.nat_lt, k_t, arg_v), ctx.mk_eq(ety, ctx.mk_app4(ctx.helpers.list_get_def, ety, nt, k_t, dval), ctx.mk_app4(ctx.helpers.list_get_def, ety, old_v, k_t, dval))));
                                        ctx.assume_hyp(&mut env.st, ctx.mk_app4(ctx.helpers.list_get_take, ety, dval, arg_v, old_v), gt_prop, 4u32);
                                    }
                                }
                                nt
                            };
                            if prove { ctx.instantiate_fn_ensures_in_term(nv, &mut env.st, 16u32); }
                            r_terms.push(nv);
                            r_tys.push(out_list_ty);
                            for _oi in 1usize..n_outs {
                                r_terms.push(ctx.base.unit_val);
                                r_tys.push(ctx.base.unit_ty);
                            }
                            handled_vec = true;
                        }
                    }
                }
            }
            if !handled_vec {
                return Result::Err(core_exec_err("unmodeled &mut mutation in Core0 functional model"));
            }
            continue;
        }
        let (mut v0, mut t0) = (ctx.base.unit_val, ctx.base.unit_ty);
        match inst {
            Inst::Op(tagged, args) => match tagged.op {
                CoreOp::Chk(bin, sg, _) => {
                    if sg == Sg::S || args.len() < 2usize {
                        return Result::Err(core_exec_err("unsupported chk op"));
                    }
                    let (a, _) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (b, _) = eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    t0 = ctx.base.nat_ty;
                    v0 = match bin {
                        Bin::Add => if let Option::Some(0u64) = ctx.try_nat_lit(b) { a } else {
                            ctx.mk_app2(ctx.base.nat_add, a, b)
                        },
                        Bin::Sub => ctx.mk_app2(ctx.base.nat_sub, a, b),
                        Bin::Mul => ctx.mk_app2(ctx.base.nat_mul, a, b), Bin::Div => ctx.mk_app2(ctx.base.nat_div, a, b),
                        Bin::Rem => ctx.mk_app2(ctx.base.nat_mod, a, b),
                        Bin::Shl => ctx.mk_app2(ctx.base.nat_mul, a, ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b)),
                        Bin::Shr => ctx.mk_app2(ctx.base.nat_div, a, ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b)),
                        _ => return Result::Err(core_exec_err("unsupported chk binop")),
                    };
                }
                CoreOp::Wrap(bin, w, _) => {
                    if args.len() < 2usize { return Result::Err(core_exec_err("wrap arity")); }
                    let (a, _) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (b, _) = eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    t0 = ctx.base.nat_ty;
                    let m = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(width_bits_u64(w)));
                    v0 = match bin {
                        Bin::Add => ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_add, a, b), m),
                        Bin::Sub => ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_sub, ctx.mk_app2(ctx.base.nat_add, a, m), b), m),
                        Bin::Mul => ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_mul, a, b), m),
                        Bin::And => match ctx.try_nat_lit(b) {
                            Option::Some(mk) => if mk < 0xffff_ffff_ffff_ffffu64 && ((mk + 1u64) & mk) == 0u64 { ctx.mk_app2(ctx.base.nat_mod, a, ctx.arena.nat_lit(mk + 1u64)) } else {
                                let fn_land = ctx.arena.const_term(ctx.arena.intern_name(&Name::str2("Nat", "land")), &[]);
                                ctx.mk_app2(fn_land, a, b)
                            },
                            Option::None => {
                                let fn_land = ctx.arena.const_term(ctx.arena.intern_name(&Name::str2("Nat", "land")), &[]);
                                ctx.mk_app2(fn_land, a, b)
                            }
                        },
                        Bin::Or => {
                            let fn_lor = ctx.arena.const_term(ctx.arena.intern_name(&Name::str2("Nat", "lor")), &[]);
                            ctx.mk_app2(fn_lor, a, b)
                        }
                        Bin::Xor => {
                            let fn_xor = ctx.arena.const_term(ctx.arena.intern_name(&Name::str2("Nat", "xor")), &[]);
                            ctx.mk_app2(fn_xor, a, b)
                        }
                        Bin::Shl => ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_mul, a, ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b)), m),
                        Bin::Shr => ctx.mk_app2(ctx.base.nat_div, a, ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b)),
                        _ => return Result::Err(core_exec_err("unsupported wrap binop")),
                    };
                }
                CoreOp::Widen(sg, fw, tw) => {
                    if args.is_empty() { return Result::Err(core_exec_err("widen arity")); }
                    let av = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                    v0 = eval_widen_cic(ctx, sg, fw, tw, av);
                    t0 = ctx.base.nat_ty;
                }
                CoreOp::Trunc(_, to_w, _) => {
                    if args.is_empty() { return Result::Err(core_exec_err("cast arity")); }
                    let a = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                    let bits = width_bits_u64(to_w);
                    let m = if bits < 64u64 { ctx.arena.nat_lit(1u64 << u32::truncate(bits)) } else {
                        ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(64u64))
                    };
                    v0 = ctx.mk_app2(ctx.base.nat_mod, a, m);
                    t0 = ctx.base.nat_ty;
                }
                CoreOp::Narrow(sg_f, _, sg_t, _) => {
                    if sg_f == Sg::S || sg_t == Sg::S || args.is_empty() {
                        return Result::Err(core_exec_err("unsupported signed narrow"));
                    }
                    v0 = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                    t0 = ctx.base.nat_ty;
                }
                CoreOp::Cmp(rel, sg, _) => {
                    if sg == Sg::S || args.len() < 2usize {
                        return Result::Err(core_exec_err("unsupported cmp"));
                    }
                    let (a0, ta) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (b0, tb) = eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    v0 = match eval_core_cmp_exec(ctx, env, rel, a0, ta, b0, tb) {
                        Option::Some(v) => v,
                        Option::None => return Result::Err(core_exec_err("non-decidable eq")),
                    };
                    t0 = ctx.base.bool_ty;
                }
                CoreOp::BNot => {
                    if args.is_empty() { return Result::Err(core_exec_err("not arity")); }
                    let (a, ta) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    if ta != ctx.base.bool_ty { return Result::Err(core_exec_err("non-bool not")); }
                    t0 = ctx.base.bool_ty;
                    v0 = ctx.arena.app(ctx.base.bool_not, a);
                    let tp_a = env.lookup_bool_true_prop(a);
                    let fp_a = env.lookup_bool_false_prop(a);
                    if tp_a.is_some() || fp_a.is_some() {
                        env.bool_props.push(mk_core_bool_prop(v0, fp_a, tp_a));
                    } else {
                        env.bool_props.push(mk_core_bool_prop(v0, Option::Some(ctx.mk_eq(ctx.base.bool_ty, a, ctx.base.bool_false)), Option::Some(ctx.mk_eq(ctx.base.bool_ty, a, ctx.base.bool_true))));
                    }
                }
                CoreOp::Len => {
                    if args.is_empty() { return Result::Err(core_exec_err("len arity")); }
                    let (bt, bty) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    ctx.ensure_list_helpers();
                    let ety = match list_elem_ty_cs(ctx, bty) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
                    v0 = ctx.mk_app2(ctx.helpers.list_len_def, ety, bt);
                    t0 = ctx.base.nat_ty;
                }
                CoreOp::Index | CoreOp::IndexU(_) => {
                    if args.len() < 2usize { return Result::Err(core_exec_err("index arity")); }
                    let (bt, bty) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (it, _) = eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    ctx.ensure_list_helpers();
                    let ety = match list_elem_ty_cs(ctx, bty) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
                    let Option::Some(dval) = ctx.default_val_of_ty(ety, 8u32) else {
                        return Result::Err(core_exec_err("no default for indexed elem"));
                    };
                    v0 = ctx.mk_app4(ctx.helpers.list_get_def, ety, bt, it, dval);
                    t0 = ety;
                }
                CoreOp::Select => {
                    if args.len() < 3usize { return Result::Err(core_exec_err("select arity")); }
                    let (ct, _) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (tv, tty) = eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (ev, _) = eval_core_opnd_exec(ctx, &args[2usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let cp = match env.lookup_bool_true_prop(ct) {
                        Option::Some(p) => p, Option::None => ctx.mk_eq(ctx.base.bool_ty, ct, ctx.base.bool_true)
                    };
                    let Option::Some(dec) = ctx.build_decidable(cp, 16u32) else {
                        return Result::Err(core_exec_err("select dec"));
                    };
                    v0 = ctx.mk_app5(ctx.base.ite_1, tty, cp, dec, tv, ev);
                    t0 = tty;
                }
                CoreOp::Get(fidx) => {
                    if args.is_empty() { return Result::Err(core_exec_err("get arity")); }
                    let (bt, bty) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    if let Option::Some((fv_t, fv_ty)) = env.lookup_enum_field(bt, fidx) {
                        v0 = fv_t;
                        t0 = fv_ty;
                    }
                    else {
                        let pa = prod_arity_cs(ctx, bty, 16u32);
                        if pa > 1usize {
                            v0 = unpack_prod_val_cs(ctx, bt, fidx as usize, pa);
                            t0 = unpack_prod_ty_cs(ctx, bty, fidx as usize, pa);
                        }
                        else if let Option::Some(ik) = lookup_induct_for_cic_ty(ctx, bty) {
                            let mut ok = false;
                            if let Option::Some(im) = ctx.inducts.get(&ik) {
                                if im.ctors.len() == 1usize && (fidx as usize) < im.ctors[0usize].fields.len() {
                                    v0 = ctx.arena.proj(im.cic_name, fidx, bt);
                                    t0 = im.ctors[0usize].fields[fidx as usize].ty;
                                    ok = true;
                                }
                            }
                            if !ok { return Result::Err(core_exec_err("unsupported struct Get")); }
                    } else {
                        let mut m = String::from_str("unsupported Get target in ");
                        m.push_str(env.fn_name.as_str());
                        return Result::Err(SpecElabErr::UnsupportedExpr(m));
                    }
                    }
                }
                CoreOp::SetField(fidx) => {
                    if args.len() < 2usize { return Result::Err(core_exec_err("setfield arity")); }
                    let (bt, bty) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (nv, _) = eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let Option::Some(ik) = lookup_induct_for_cic_ty(ctx, bty) else {
                        return Result::Err(core_exec_err("setfield base"));
                    };
                    let (mut inm, mut cnm, mut nf) = (NameId::ANONYMOUS, NameId::ANONYMOUS, 0usize);
                    if let Option::Some(im) = ctx.inducts.get(&ik) {
                        if im.ctors.len() == 1usize {
                            inm = im.cic_name;
                            cnm = im.ctors[0usize].cic_name;
                            nf = im.ctors[0usize].fields.len();
                        }
                    }
                    if cnm == NameId::ANONYMOUS || (fidx as usize) >= nf {
                        return Result::Err(core_exec_err("setfield ctor"));
                    }
                    let (_, ty_args) = ctx.unfold_app_head(bty);
                    let mut cur = ctx.arena.const_term(cnm, &[]);
                    for ai in 0usize..ty_args.len() { cur = ctx.arena.app(cur, ty_args[ai]); }
                    for fi_s in 0usize..nf {
                        cur = ctx.arena.app(cur, if fi_s == (fidx as usize) { nv } else {
                            ctx.arena.proj(inm, u32::truncate(fi_s), bt)
                        }
                        );
                    }
                    v0 = cur;
                    t0 = bty;
                }
                CoreOp::Tag => {
                    if args.is_empty() { return Result::Err(core_exec_err("tag arity")); }
                    let (bt, bty) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    v0 = bt;
                    t0 = bty;
                }
                CoreOp::Make(_, discr) => {
                    if let Option::Some(mi) = lookup_make_meta_cs(core_out, fid, pt) {
                        let (item_opt, res_hir_ty) = (core_out.make_metas[mi].item_opt, core_out.make_metas[mi].res_hir_ty);
                        if let Option::Some(adt_id) = item_opt {
                            let full_s = if (adt_id.index() as usize) < hir.items.len() { hir_name_to_string(&hir.items[adt_id.index() as usize].name) } else {
                                String::new()
                            };
                            let sname = last_path_seg(full_s.as_str());
                            let eshape = classify_ext_enum_shape(hir, adt_id);
                            if let Option::Some(ik_ref) = ctx.induct_by_short.get(&sname) {
                                let ik = *ik_ref;
                                let is_enum = (adt_id.index() as usize) < hir.items.len() && match &hir.items[adt_id.index() as usize].kind { HirItemKind::Enum { .. } => true, _ => false };
                                let (mut cnm, mut inm, mut nf, mut np) = (NameId::ANONYMOUS, NameId::ANONYMOUS, 0usize, 0usize);
                                if let Option::Some(im) = ctx.inducts.get(&ik) {
                                    inm = im.cic_name;
                                    np = im.num_params as usize;
                                    let cidx = if is_enum { discr as usize } else { 0usize };
                                    if cidx < im.ctors.len() {
                                        cnm = im.ctors[cidx].cic_name;
                                        nf = im.ctors[cidx].fields.len();
                                    }
                                }
                                if cnm == NameId::ANONYMOUS {
                                    return Result::Err(core_exec_err("unknown ADT ctor"));
                                }
                                let res_ty_cic = hir_ty_to_cic_ty_cs(ctx, hir, res_hir_ty, 16u32);
                                let (_, r_args) = ctx.unfold_app_head(res_ty_cic);
                                let (mut cur, mut full_ty) = (ctx.arena.const_term(cnm, &[]), ctx.arena.const_term(inm, &[]));
                                for pi in 0usize..np {
                                    let pta = if pi < r_args.len() { r_args[pi] } else {
                                        ctx.base.nat_ty
                                    };
                                    cur = ctx.arena.app(cur, pta);
                                    full_ty = ctx.arena.app(full_ty, pta);
                                }
                                let mut ac: usize = if is_enum { 1usize } else { 0usize };
                                for fi_f in 0usize..nf {
                                    let mut gfi: Option<usize> = Option::None;
                                    for gi in 0usize..core_out.ghost_field_exprs.len() {
                                        if core_out.ghost_field_exprs[gi].0 == fid && core_out.ghost_field_exprs[gi].1 == pt && core_out.ghost_field_exprs[gi].2 == fi_f {
                                            gfi = Option::Some(gi);
                                            break;
                                        }
                                    }
                                    if let Option::Some(gi) = gfi {
                                        let mut qb = Vec::<(u32, TermId, TermId)>::new();
                                        let Option::Some(gv) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), Option::None, ctx.base.unit_ty, 1usize, &mut qb, &core_out.ghost_field_exprs[gi].3, false, 32u32) else {
                                            return Result::Err(core_exec_err("ghost field"));
                                        };
                                        cur = ctx.arena.app(cur, gv);
                                    } else if ac < args.len() {
                                        cur = ctx.arena.app(cur, eval_core_opnd_exec(ctx, &args[ac], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0);
                                        ac += 1usize;
                                    } else {
                                        return Result::Err(core_exec_err("Make field arity"));
                                    }
                                }
                                v0 = cur;
                                t0 = full_ty;
                            } else if eshape == 1u8 {
                                ctx.ensure_option_inductive();
                                let ety = if discr == 1u64 && args.len() >= 2usize { eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).1 } else {
                                    let rty = hir_ty_to_cic_ty_cs(ctx, hir, res_hir_ty, 16u32);
                                    let (_, ra) = ctx.unfold_app_head(rty);
                                    if ra.len() == 1usize { ra[0usize] } else {
                                        let (_, sa) = ctx.unfold_app_head(sink.ret_ty());
                                        if sa.len() == 1usize { sa[0usize] } else { ctx.base.nat_ty }
                                    }
                                };
                                t0 = ctx.arena.app(ctx.helpers.opt_0, ety);
                                v0 = if discr == 1u64 && args.len() >= 2usize {
                                    ctx.mk_app2(ctx.helpers.opt_some_0, ety, eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0)
                                } else { ctx.arena.app(ctx.helpers.opt_none_0, ety) };
                            } else if eshape == 2u8 {
                                let onm = ctx.ensure_ordering_inductive();
                                let vnm = if discr == 0u64 { "Less" } else if discr == 1u64 { "Equal" } else {
                                    "Greater"
                                };
                                v0 = ctx.arena.const_term(ctx.arena.name_str(onm, vnm), &[]);
                                t0 = ctx.arena.const_term(onm, &[]);
                            } else {
                                return Result::Err(core_exec_err("unknown ADT in Make"));
                            }
                        } else if let HirType::Array { elem, .. } | HirType::Slice(elem) = hir.ty(res_hir_ty) {
                            ctx.ensure_list_helpers();
                            let ety = hir_ty_to_cic_ty_cs(ctx, hir, *elem, 16u32);
                            let mut cur = ctx.arena.app(ctx.base.list_nil_0, ety);
                            let mut ai = args.len();
                            while ai > 0usize decreases ai {
                                ai -= 1usize;
                                cur = ctx.mk_app3(ctx.base.list_cons_0, ety, eval_core_opnd_exec(ctx, &args[ai], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0, cur);
                            }
                            v0 = cur;
                            t0 = ctx.arena.app(ctx.base.list_0, ety);
                        } else if args.is_empty() {
                            v0 = ctx.base.unit_val;
                            t0 = ctx.base.unit_ty;
                        } else if args.len() == 1usize {
                            let p = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                            v0 = p.0;
                            t0 = p.1;
                        } else {
                            ctx.ensure_prod_inductive();
                            let last = args.len() - 1usize;
                            let (mut av, mut at) = eval_core_opnd_exec(ctx, &args[last], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                            let mut ai = last;
                            while ai > 0usize decreases ai {
                                ai -= 1usize;
                                let (lv, lt) = eval_core_opnd_exec(ctx, &args[ai], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                                av = ctx.mk_app4(ctx.helpers.prod_mk_0_0, lt, at, lv, av);
                                at = ctx.mk_app2(ctx.helpers.prod_0_0, lt, at);
                            }
                            v0 = av;
                            t0 = at;
                        }
                    } else {
                        ctx.ensure_list_helpers();
                        let ety = if !args.is_empty() {
                            eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).1
                        } else { ctx.base.nat_ty };
                        let mut cur = ctx.arena.app(ctx.base.list_nil_0, ety);
                        let mut ai = args.len();
                        while ai > 0usize decreases ai {
                            ai -= 1usize;
                            cur = ctx.mk_app3(ctx.base.list_cons_0, ety, eval_core_opnd_exec(ctx, &args[ai], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0, cur);
                        }
                        v0 = cur;
                        t0 = ctx.arena.app(ctx.base.list_0, ety);
                    }
                }
                CoreOp::ArrSplat(cnt) => {
                    if args.is_empty() || cnt > 64u32 { return Result::Err(core_exec_err("ArrSplat")); }
                    ctx.ensure_list_helpers();
                    let (av, ety) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let mut cur = ctx.arena.app(ctx.base.list_nil_0, ety);
                    for _ in 0u32..cnt { cur = ctx.mk_app3(ctx.base.list_cons_0, ety, av, cur); }
                    v0 = cur;
                    t0 = ctx.arena.app(ctx.base.list_0, ety);
                }
                _ => return Result::Err(core_exec_err("unsupported CoreOp in functional model")),
            },
            Inst::Call(callee, cargs) => match callee {
                Callee::Direct(callee_fid) => {
                    let is_div_self = match sink { CoreExecSink::DivFuel { self_fid, .. } => *callee_fid == *self_fid, _ => false };
                    let (head_t, ret_t) = if is_div_self {
                        match sink {
                            CoreExecSink::DivFuel { ih_val_kp, opt_ty, .. } => (*ih_val_kp, *opt_ty), _ => (ctx.base.unit_val, ctx.base.unit_ty)
                        }
                    } else {
                        if let CoreExecSink::DivFuel { .. } = sink {
                            return Result::Err(core_exec_err("cross-fn call inside div-fuel fn"));
                        }
                        let Option::Some(cfi) = lookup_core_fun_idx(core_out, *callee_fid) else {
                            return Result::Err(core_exec_err("missing direct callee"));
                        };
                        let ccic = elaborate_core_fun_by_idx(ctx, hir, core_out, cfi)?;
                        let rt = match ctx.def_ret_by_cic.get(&ccic.index()) {
                            Option::Some(r) => *r, Option::None => core_ty_to_cic_ty_fallback(ctx, fun, out_tys[0usize])
                        };
                        (ctx.arena.const_term(ccic, &[]), rt)
                    };
                    let mut callee_iid_opt: Option<HirItemId> = Option::None;
                    for ifi in 0usize..core_out.item_funs.len() {
                        if core_out.item_funs[ifi].1 == *callee_fid { callee_iid_opt = Option::Some(core_out.item_funs[ifi].0); break; }
                    }
                    let mut call_t = head_t;
                    let total_args = count_callee_hir_params(hir, core_out, *callee_fid, cargs.len());
                    let mut rc: usize = 0usize;
                    for sai in 0usize..total_args {
                        if let Option::Some(gci) = lookup_ghost_call_arg_cs(core_out, fid, pt, sai) {
                            let mut qb = Vec::<(u32, TermId, TermId)>::new();
                            let Option::Some(gv) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), Option::None, ctx.base.unit_ty, 1usize, &mut qb, &core_out.ghost_call_args[gci].expr, false, 32u32) else {
                                return Result::Err(core_exec_err("ghost call arg"));
                            };
                            call_t = ctx.arena.app(call_t, gv);
                        } else if rc < cargs.len() {
                            let mut av = eval_core_opnd_exec(ctx, &cargs[rc], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                            if let Option::Some(ciid) = callee_iid_opt {
                                if (ciid.index() as usize) < hir.items.len() {
                                    if let HirItemKind::Fn { params: cparams, .. } = &hir.items[ciid.index() as usize].kind {
                                        if sai < cparams.len() && (cparams[sai].index() as usize) < hir.locals.len() {
                                            let exp_ty = hir_ty_to_cic_ty_cs(ctx, hir, hir.locals[cparams[sai].index() as usize].ty, 16u32);
                                            let (ah, aargs) = ctx.unfold_app_head(av);
                                            let (eh, eargs) = ctx.unfold_app_head(exp_ty);
                                            if aargs.len() == 1usize && eargs.len() == 1usize && aargs[0usize] != eargs[0usize] {
                                                if ctx.helpers.opt_emitted && ah == ctx.helpers.opt_none_0 && eh == ctx.helpers.opt_0 {
                                                    av = ctx.arena.app(ctx.helpers.opt_none_0, eargs[0usize]);
                                                } else if ah == ctx.base.list_nil_0 && eh == ctx.base.list_0 {
                                                    av = ctx.arena.app(ctx.base.list_nil_0, eargs[0usize]);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            call_t = ctx.arena.app(call_t, av);
                            rc += 1usize;
                        }
                    }
                    v0 = call_t;
                    t0 = ret_t;
                    if is_div_self {
                        div_self_res_opt = Option::Some(call_t);
                    } else if prove { ctx.instantiate_fn_ensures_in_term(v0, &mut env.st, 16u32); }
                }
                Callee::Extern(eid) => {
                    let epath = lookup_extern_path(core_out, fid, eid.raw());
                    let eps = epath.as_str();
                    let is_vec_ctor = (eps == "std::alloc::vec::Vec::new" || eps == "std::alloc::vec::Vec::with_capacity" || eps == "Vec::new" || eps == "Vec::with_capacity") && cargs.len() <= 1usize;
                    if is_vec_ctor {
                        ctx.ensure_list_helpers();
                        let mut ety = match fun.spec.types.get(out_tys[0usize].index() as usize) {
                            Option::Some(TyShape::Slice(el)) | Option::Some(TyShape::Arr(el, _)) => core_ty_to_cic_ty_fallback(ctx, fun, *el), _ => ctx.base.nat_ty
                        };
                        if let Option::Some(mi) = lookup_make_meta_cs(core_out, fid, pt) {
                            let rty = hir_ty_to_cic_ty_cs(ctx, hir, core_out.make_metas[mi].res_hir_ty, 16u32);
                            if let Option::Some(el_t) = list_elem_ty_cs(ctx, rty) { ety = el_t; }
                        }
                        v0 = ctx.arena.app(ctx.base.list_nil_0, ety);
                        t0 = ctx.arena.app(ctx.base.list_0, ety);
                } else if (eps == "std::clone::Clone::clone" || eps == "std::clone::Clone::copy" || eps == "std::alloc::vec::Vec::as_slice") && cargs.len() == 1usize {
                        let p = eval_core_opnd_exec(ctx, &cargs[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                        v0 = p.0;
                        t0 = p.1;
                    } else if (eps == "std::alloc::vec::Vec::push" || eps == "std::alloc::vec::Vec::truncate")
                        && cargs.len() == 2usize
                        && list_elem_ty_cs(ctx, eval_core_opnd_exec(ctx, &cargs[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).1).is_some()
                    {
                        v0 = ctx.base.unit_val;
                        t0 = ctx.base.unit_ty;
                    } else if let Option::Some(dn) = {
                        let mut q_opt: Option<NameId> = Option::None;
                        let mut has_sep = false;
                        let ebs = eps.as_bytes();
                        let mut ebi: usize = 0usize;
                        while ebi + 1usize < ebs.len() decreases ebs.len() - ebi {
                            if ebs[ebi] == b':' && ebs[ebi + 1usize] == b':' {
                                has_sep = true;
                                break;
                            }
                            ebi += 1usize;
                        }
                        if !cargs.is_empty() && !has_sep {
                            let (_, rty0) = eval_core_opnd_exec(ctx, &cargs[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                            if let Option::Some(ik) = lookup_induct_for_cic_ty(ctx, rty0) {
                                let mut icic = NameId::ANONYMOUS;
                                if let Option::Some(im) = ctx.inducts.get(&ik) { icic = im.cic_name; }
                                if icic != NameId::ANONYMOUS {
                                    let mat = ctx.arena.names().materialize(icic);
                                    let mut qn = last_path_seg(hir_name_to_string(&mat).as_str());
                                    qn.push_str("::");
                                    qn.push_str(eps);
                                    q_opt = lookup_def_cic_by_ext_name(ctx, qn.as_str());
                                }
                            }
                        }
                        match q_opt {
                            Option::Some(d) => Option::Some(d),
                            Option::None => lookup_def_cic_by_ext_name(ctx, eps),
                        }
                    } {
                        let mut call_t = ctx.arena.const_term(dn, &[]);
                        for ai in 0usize..cargs.len() {
                            call_t = ctx.arena.app(call_t, eval_core_opnd_exec(ctx, &cargs[ai], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0);
                        }
                        v0 = call_t;
                        t0 = match ctx.def_ret_by_cic.get(&dn.index()) {
                            Option::Some(rt) => *rt, Option::None => core_ty_to_cic_ty_fallback(ctx, fun, out_tys[0usize])
                        };
                        if prove { ctx.instantiate_fn_ensures_in_term(v0, &mut env.st, 16u32); }
                    } else {
                        let mut m = String::from_str("unsupported extern call in ");
                        m.push_str(env.fn_name.as_str());
                        m.push_str(": ");
                        m.push_str(eps);
                        return Result::Err(SpecElabErr::UnsupportedExpr(m));
                    }
                }
                Callee::Indirect(_) => return Result::Err(core_exec_err("indirect call in functional model")),
            },
            Inst::CallInd(_, _) => return Result::Err(core_exec_err("indirect call in functional model")),
        }
        r_terms.push(v0);
        r_tys.push(t0);
        if n_outs > 1usize {
            return Result::Err(core_exec_err("unsupported &mut call in functional model"));
        }
    }
    run_point_asserts_at(ctx, hir, core_out, fid, Pt::new(blk_id, u32::truncate(blk.body.len())), env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), prove);
    Result::Ok(div_self_res_opt)
}

fn core_edge_eval_args(ctx: &mut SpecElabCtx, edge: &Edge<CoreDX>, p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId]) -> (Vec<TermId>, Vec<TermId>) with Alloc {
    let mut ts = Vec::<TermId>::with_capacity(edge.args.len());
    let mut tys = Vec::<TermId>::with_capacity(edge.args.len());
    for ai in 0usize..edge.args.len() {
        let (v, ty) = eval_core_opnd_exec(ctx, &edge.args[ai], p_terms, p_tys, r_terms, r_tys);
        ts.push(v);
        tys.push(ty);
    }
    (ts, tys)
}

fn block_has_point_asserts(core_out: &CoreElabOutput, fid: FunId, blk_id: u32) -> bool {
    for i in 0usize..core_out.point_asserts.len() {
        if core_out.point_asserts[i].fid == fid && core_out.point_asserts[i].pt.blk == blk_id {
            return true;
        }
    }
    false
}

fn block_is_pure_expr(blk: &Block<CoreDX>) -> bool {
    if blk.body.len() > 16usize { return false; }
    for ii in 0usize..blk.body.len() {
        match &blk.body[ii].0 {
            Inst::Call(_, _) | Inst::CallInd(_, _) => return false,
            Inst::Op(tagged, _) => match tagged.op {
                CoreOp::Load(_) | CoreOp::Store(_) => return false,
                _ => {}
            },
        }
    }
    true
}

fn merge_pure_branch_val(ctx: &mut SpecElabCtx, env: &mut CoreExecEnv, te_env: &CoreExecEnv, fe_env: &CoreExecEnv, ct: TermId, tv: TermId, tty: TermId, fv: TermId, fty: TermId, allow_bool_sc: bool) -> Option<(TermId, TermId)> with Alloc {
    let cp = match env.lookup_bool_true_prop(ct) {
        Option::Some(p) => p, Option::None => ctx.mk_eq(ctx.base.bool_ty, ct, ctx.base.bool_true)
    };
    let np = match env.lookup_bool_false_prop(ct) { Option::Some(p) => p, Option::None => ctx.arena.app(ctx.base.not_c, cp) };
    if allow_bool_sc && tty == ctx.base.bool_ty && fty == ctx.base.bool_ty {
        if fv == ctx.base.bool_false {
            let bpr = match te_env.lookup_bool_true_prop(tv) {
                Option::Some(p) => p, Option::None => ctx.mk_eq(ctx.base.bool_ty, tv, ctx.base.bool_true)
            };
            let bpnr = match te_env.lookup_bool_false_prop(tv) {
                Option::Some(p) => p, Option::None => ctx.arena.app(ctx.base.not_c, bpr)
            };
            let mv = ctx.mk_app2(ctx.base.bool_and, ct, tv);
            env.bool_props.push(mk_core_bool_prop(mv, Option::Some(ctx.mk_app2(ctx.base.and_c, cp, bpr)), Option::Some(ctx.mk_app2(ctx.base.or_c, np, bpnr))));
            return Option::Some((mv, ctx.base.bool_ty));
        }
        if tv == ctx.base.bool_true {
            let bpr = match fe_env.lookup_bool_true_prop(fv) {
                Option::Some(p) => p, Option::None => ctx.mk_eq(ctx.base.bool_ty, fv, ctx.base.bool_true)
            };
            let bpnr = match fe_env.lookup_bool_false_prop(fv) {
                Option::Some(p) => p, Option::None => ctx.arena.app(ctx.base.not_c, bpr)
            };
            let mv = ctx.mk_app2(ctx.base.bool_or, ct, fv);
            env.bool_props.push(mk_core_bool_prop(mv, Option::Some(ctx.mk_app2(ctx.base.or_c, cp, bpr)), Option::Some(ctx.mk_app2(ctx.base.and_c, np, bpnr))));
            return Option::Some((mv, ctx.base.bool_ty));
        }
    }
    if tty == ctx.base.unit_ty { return Option::None; }
    let dec = ctx.build_decidable(cp, 16u32)?;
    Option::Some((ctx.mk_app5(ctx.base.ite_1, tty, cp, dec, tv, fv), tty))
}

fn is_short_circuit_bool_blk(core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, blk_id: u32) -> Option<(u32, bool)> {
    let mut is_sc_blk = false;
    for sci in 0usize..core_out.short_circuit_blks.len() {
        if core_out.short_circuit_blks[sci].0 == fid && core_out.short_circuit_blks[sci].1 == blk_id {
            is_sc_blk = true;
            break;
        }
    }
    if !is_sc_blk { return Option::None; }
    let bi = lookup_core_block_idx(fun, blk_id)?;
    let blk = &fun.blocks.entries[bi].1;
    if !blk.body.is_empty() { return Option::None; }
    if let CoreTerm::Jump(je) = &blk.term {
        if !je.args.is_empty() {
            if let Opnd::Lit(Val::Bool(b)) = &je.args[0usize] { return Option::Some((je.to, *b)); }
        }
    }
    Option::None
}

fn try_eval_pure_arm_to_join(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, blk_id: u32, p_terms: &[TermId], p_tys: &[TermId], env: &mut CoreExecEnv, sink: &CoreExecSink, require_pure: bool, allow_nested_ite: bool, depth: u32) -> Option<(u32, Vec<TermId>, Vec<TermId>)> with Alloc + div decreases depth {
    if depth == 0u32 || block_has_point_asserts(core_out, fid, blk_id) || lookup_core_head_idx(fun, blk_id).is_some() {
        return Option::None;
    }
    let bi = lookup_core_block_idx(fun, blk_id)?;
    let blk = &fun.blocks.entries[bi].1;
    if blk.body.len() > 16usize { return Option::None; }
    if require_pure && !block_is_pure_expr(blk) { return Option::None; }
    let (mut r_terms, mut r_tys) = (Vec::<TermId>::with_capacity(blk.body.len()), Vec::<TermId>::with_capacity(blk.body.len()));
    if eval_core_block_body_exec(ctx, hir, core_out, fid, fun, blk_id, blk, env, p_terms, p_tys, &mut r_terms, &mut r_tys, sink, false).is_err() {
        return Option::None;
    }
    match &blk.term {
        CoreTerm::Jump(je) => {
            if lookup_core_head_idx(fun, je.to).is_some() { return Option::None; }
            let (jts, jtys) = core_edge_eval_args(ctx, je, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            Option::Some((je.to, jts, jtys))
        }
        CoreTerm::Branch(cond, te, fe) => {
            let te_sc = is_short_circuit_bool_blk(core_out, fid, fun, te.to);
            let fe_sc = is_short_circuit_bool_blk(core_out, fid, fun, fe.to);
            let is_sc = (match fe_sc { Option::Some((_, false)) => true, _ => false }) || (match te_sc { Option::Some((_, true)) => true, _ => false });
            if !is_sc && !allow_nested_ite { return Option::None; }
            let ct = eval_core_opnd_exec(ctx, cond, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
            let (tpt, tpty) = core_edge_eval_args(ctx, te, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            let (fpt, fpty) = core_edge_eval_args(ctx, fe, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            let (mut te_env, mut fe_env) = (env.clone_env(), env.clone_env());
            let child_pure = !is_sc;
            let (tj, targs, tatys) = try_eval_pure_arm_to_join(ctx, hir, core_out, fid, fun, te.to, tpt.as_slice(), tpty.as_slice(), &mut te_env, sink, child_pure, allow_nested_ite, depth - 1u32)?;
            let (fj, fargs, fatys) = try_eval_pure_arm_to_join(ctx, hir, core_out, fid, fun, fe.to, fpt.as_slice(), fpty.as_slice(), &mut fe_env, sink, child_pure, allow_nested_ite, depth - 1u32)?;
            if tj != fj || targs.len() != fargs.len() || targs.is_empty() || tatys[0usize] != fatys[0usize] {
                return Option::None;
            }
            if is_sc {
                if !(tatys[0usize] == ctx.base.bool_ty && (fargs[0usize] == ctx.base.bool_false || targs[0usize] == ctx.base.bool_true)) {
                    return Option::None;
                }
            } else if tatys[0usize] != ctx.base.nat_ty && tatys[0usize] != ctx.base.bool_ty {
                return Option::None;
            }
            for k in 1usize..targs.len() { if targs[k] != fargs[k] { return Option::None; }
            }
            let (mv, mty) = merge_pure_branch_val(ctx, env, &te_env, &fe_env, ct, targs[0usize], tatys[0usize], fargs[0usize], fatys[0usize], is_sc)?;
            let (mut ja, mut jt) = (Vec::<TermId>::with_capacity(targs.len()), Vec::<TermId>::with_capacity(tatys.len()));
            ja.push(mv);
            jt.push(mty);
            for k in 1usize..targs.len() {
                ja.push(targs[k]);
                jt.push(tatys[k]);
            }
            try_eval_pure_arm_to_join(ctx, hir, core_out, fid, fun, tj, ja.as_slice(), jt.as_slice(), env, sink, require_pure, allow_nested_ite, depth - 1u32)
        }
        _ => Option::None,
    }
}

struct LoopShapeInfo {
    is_uncond_loop: bool,
    cond_prop: TermId,
    cond_dec: TermId,
    body_blk: u32,
    exit_blk: u32,
    cond_src_blk: u32,
    body_edge_args: Vec<Opnd<CoreDX>>,
    exit_edge_args: Vec<Opnd<CoreDX>>,
}

/// Natural loop blocks: all blocks in `dom_blks` that can reach a back-edge to `head_blk`
/// without traversing `head_blk` (plus `head_blk` itself). Excludes loop exit & post-loop blocks.
fn collect_natural_loop_blocks(fun: &FunArena<CoreDX>, head_blk: u32, dom_blks: &[u32]) -> Vec<u32> with Alloc {
    let mut nat = Vec::<u32>::new();
    nat.push(head_blk);
    let mut work = Vec::<u32>::new();
    for di in 0usize..dom_blks.len() {
        let bid = dom_blks[di];
        if bid == head_blk { continue; }
        let Option::Some(bi) = lookup_core_block_idx(fun, bid) else { continue; };
        let mut reaches = false;
        match &fun.blocks.entries[bi].1.term {
            CoreTerm::Jump(e) => if e.to == head_blk { reaches = true; },
            CoreTerm::Branch(_, te, fe) => if te.to == head_blk || fe.to == head_blk { reaches = true; },
            CoreTerm::Switch(_, cases, de) => {
                for ci in 0usize..cases.entries.len() { if cases.entries[ci].1.to == head_blk {
                    reaches = true;
                }
                }
                if de.to == head_blk { reaches = true; }
            }
            _ => {}
        }
        if reaches && region_local_idx(nat.as_slice(), bid).is_none() {
            nat.push(bid);
            work.push(bid);
        }
    }
    let mut wi: usize = 0usize;
    while wi < work.len() && wi < 4096usize decreases 4096usize - wi {
        let cur = work[wi];
        wi += 1usize;
        for di in 0usize..dom_blks.len() {
            let bid = dom_blks[di];
            if region_local_idx(nat.as_slice(), bid).is_some() { continue; }
            let Option::Some(bi) = lookup_core_block_idx(fun, bid) else { continue; };
            let mut hits = false;
            match &fun.blocks.entries[bi].1.term {
                CoreTerm::Jump(e) => if e.to == cur { hits = true; },
                CoreTerm::Branch(_, te, fe) => if te.to == cur || fe.to == cur { hits = true; },
                CoreTerm::Switch(_, cases, de) => {
                    for ci in 0usize..cases.entries.len() { if cases.entries[ci].1.to == cur {
                        hits = true;
                    }
                    }
                    if de.to == cur { hits = true; }
                }
                _ => {}
            }
            if hits {
                nat.push(bid);
                work.push(bid);
            }
        }
    }
    nat
}

fn eval_opnd_slice_exec(ctx: &mut SpecElabCtx, opnds: &[Opnd<CoreDX>], p_terms: &[TermId], p_tys: &[TermId]) -> (Vec<TermId>, Vec<TermId>) with Alloc {
    let mut ts = Vec::<TermId>::with_capacity(opnds.len());
    let mut tys = Vec::<TermId>::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        let (v, ty) = eval_core_opnd_exec(ctx, &opnds[i], p_terms, p_tys, &[], &[]);
        ts.push(v);
        tys.push(ty);
    }
    (ts, tys)
}

fn loop_region_has_early_exit(fun: &FunArena<CoreDX>, cond_src: u32, nat_blks: &[u32], is_uncond: bool) -> bool {
    for di in 0usize..nat_blks.len() {
        let bid = nat_blks[di];
        let Option::Some(bi) = lookup_core_block_idx(fun, bid) else { continue; };
        match &fun.blocks.entries[bi].1.term {
            CoreTerm::Return(_) | CoreTerm::TailCall(_, _) => return true,
            CoreTerm::Jump(e) => if region_local_idx(nat_blks, e.to).is_none() && (is_uncond || bid != cond_src) {
                return true;
            },
            CoreTerm::Branch(_, te, fe) => if (region_local_idx(nat_blks, te.to).is_none() || region_local_idx(nat_blks, fe.to).is_none()) && (is_uncond || bid != cond_src) {
                return true;
            },
            CoreTerm::Switch(_, cases, de) => {
                for ci in 0usize..cases.entries.len() {
                    if region_local_idx(nat_blks, cases.entries[ci].1.to).is_none() { return true; }
                }
                if region_local_idx(nat_blks, de.to).is_none() { return true; }
            }
            CoreTerm::Trap(_) => {}
        }
    }
    false
}

fn analyze_loop_head_exec(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, head_blk: u32, nat_blks: &[u32], hp: &[TermId], hpt: &[TermId], base_env: &CoreExecEnv, sink: &CoreExecSink) -> Result<LoopShapeInfo, SpecElabErr> with Alloc + div {
    let Option::Some(hbi) = lookup_core_block_idx(fun, head_blk) else {
        return Result::Err(core_exec_err("missing loop head"));
    };
    let hblk = &fun.blocks.entries[hbi].1;
    if !block_has_point_asserts(core_out, fid, head_blk) {
        let mut cenv = base_env.clone_env();
        let (mut rt, mut rty) = (Vec::<TermId>::with_capacity(hblk.body.len()), Vec::<TermId>::with_capacity(hblk.body.len()));
        if eval_core_block_body_exec(ctx, hir, core_out, fid, fun, head_blk, hblk, &mut cenv, hp, hpt, &mut rt, &mut rty, sink, false).is_ok() {
            if let CoreTerm::Branch(cond, te, fe) = &hblk.term {
                let (te_in, fe_in) = (region_local_idx(nat_blks, te.to).is_some(), region_local_idx(nat_blks, fe.to).is_some());
                let ct = eval_core_opnd_exec(ctx, cond, hp, hpt, rt.as_slice(), rty.as_slice()).0;
                if te_in && !fe_in {
                    let cp = match cenv.lookup_bool_true_prop(ct) {
                        Option::Some(p) => p, Option::None => ctx.mk_eq(ctx.base.bool_ty, ct, ctx.base.bool_true)
                    };
                    let Option::Some(dec) = ctx.build_decidable(cp, 16u32) else {
                        return Result::Err(core_exec_err("loop cond dec"));
                    };
                    return Result::Ok(LoopShapeInfo { is_uncond_loop: false, cond_prop: cp, cond_dec: dec, body_blk: te.to, exit_blk: fe.to, cond_src_blk: head_blk, body_edge_args: te.args.clone(), exit_edge_args: fe.args.clone() });
                }
                if te_in && fe_in {
                    let (tpt, tpty) = core_edge_eval_args(ctx, te, hp, hpt, rt.as_slice(), rty.as_slice());
                    let (fpt, fpty) = core_edge_eval_args(ctx, fe, hp, hpt, rt.as_slice(), rty.as_slice());
                    let (mut te_env, mut fe_env) = (cenv.clone_env(), cenv.clone_env());
                    if let (Option::Some((tj, ta, tat)), Option::Some((fj, fa, fat))) = (try_eval_pure_arm_to_join(ctx, hir, core_out, fid, fun, te.to, tpt.as_slice(), tpty.as_slice(), &mut te_env, sink, false, false, 16u32), try_eval_pure_arm_to_join(ctx, hir, core_out, fid, fun, fe.to, fpt.as_slice(), fpty.as_slice(), &mut fe_env, sink, false, false, 16u32)) {
                        if tj == fj && !ta.is_empty() && ta.len() == fa.len() && tat[0usize] == fat[0usize] {
                            if let Option::Some(jbi) = lookup_core_block_idx(fun, tj) {
                                let jblk = &fun.blocks.entries[jbi].1;
                                if jblk.body.is_empty() {
                                    if let CoreTerm::Branch(Opnd::Param(0u32), jte, jfe) = &jblk.term {
                                        if region_local_idx(nat_blks, jte.to).is_some() && region_local_idx(nat_blks, jfe.to).is_none() {
                                            if let Option::Some((mv, _)) = merge_pure_branch_val(ctx, &mut cenv, &te_env, &fe_env, ct, ta[0usize], tat[0usize], fa[0usize], fat[0usize], true) {
                                                let cp = match cenv.lookup_bool_true_prop(mv) {
                                                    Option::Some(p) => p, Option::None => ctx.mk_eq(ctx.base.bool_ty, mv, ctx.base.bool_true)
                                                };
                                                let Option::Some(dec) = ctx.build_decidable(cp, 16u32) else {
                                                    return Result::Err(core_exec_err("loop sc dec"));
                                                };
                                                let mut b_args = Vec::<Opnd<CoreDX>>::with_capacity(hp.len());
                                                let mut e_args = Vec::<Opnd<CoreDX>>::with_capacity(1usize + hp.len());
                                                e_args.push(Opnd::Lit(Val::Unit));
                                                for k in 0usize..hp.len() {
                                                    b_args.push(Opnd::Param(u32::truncate(k)));
                                                    e_args.push(Opnd::Param(u32::truncate(k)));
                                                }
                                                return Result::Ok(LoopShapeInfo { is_uncond_loop: false, cond_prop: cp, cond_dec: dec, body_blk: jte.to, exit_blk: jfe.to, cond_src_blk: tj, body_edge_args: b_args, exit_edge_args: e_args });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let mut exit_opt: Option<u32> = Option::None;
    for di in 0usize..nat_blks.len() {
        let Option::Some(bi) = lookup_core_block_idx(fun, nat_blks[di]) else { continue; };
        match &fun.blocks.entries[bi].1.term {
            CoreTerm::Jump(e) => if region_local_idx(nat_blks, e.to).is_none() {
                exit_opt = Option::Some(e.to);
                break;
            },
            CoreTerm::Branch(_, te, fe) => {
                if region_local_idx(nat_blks, te.to).is_none() {
                    exit_opt = Option::Some(te.to);
                    break;
                }
                if region_local_idx(nat_blks, fe.to).is_none() {
                    exit_opt = Option::Some(fe.to);
                    break;
                }
            }
            _ => {}
        }
    }
    let Option::Some(exit_blk) = exit_opt else {
        return Result::Err(core_exec_err("loop without exit"));
    };
    let mut b_args = Vec::<Opnd<CoreDX>>::with_capacity(hp.len());
    for k in 0usize..hp.len() { b_args.push(Opnd::Param(u32::truncate(k))); }
    Result::Ok(LoopShapeInfo { is_uncond_loop: true, cond_prop: ctx.base.true_ty, cond_dec: ctx.base.inst_dec_true, body_blk: head_blk, exit_blk, cond_src_blk: head_blk, body_edge_args: b_args, exit_edge_args: Vec::new() })
}

fn reduce_prod_projs_cs(ctx: &mut SpecElabCtx, t: TermId, depth: u32) -> TermId with Alloc decreases depth {
    if depth == 0u32 { return t; }
    let next = depth - 1u32;
    match ctx.arena.term_node(t) {
        TermNode::Proj { struct_name, field_idx, expr } => {
            let e2 = reduce_prod_projs_cs(ctx, expr, next);
            if ctx.helpers.prod_emitted && struct_name == ctx.helpers.prod_name {
                let (h, a) = ctx.unfold_app_head(e2);
                if h == ctx.helpers.prod_mk_0_0 && a.len() == 4usize {
                    return if field_idx == 0u32 { a[2usize] } else { a[3usize] };
                }
            }
            let (h, a) = ctx.unfold_app_head(e2);
            if let TermNode::Const { name: hnm, .. } = ctx.arena.term_node(h) {
                if let Option::Some(ik_ref) = ctx.induct_by_cic_name.get(&struct_name.index()) {
                    if let Option::Some(im) = ctx.inducts.get(ik_ref) {
                        if im.ctors.len() == 1usize && im.ctors[0usize].cic_name == hnm {
                            let idx = (im.num_params as usize) + (field_idx as usize);
                            if idx < a.len() { return a[idx]; }
                        }
                    }
                }
            }
            if e2 != expr { ctx.arena.proj(struct_name, field_idx, e2) } else { t }
        }
        TermNode::App { fun, arg } => {
            let f2 = reduce_prod_projs_cs(ctx, fun, next);
            let a2 = reduce_prod_projs_cs(ctx, arg, next);
            if f2 != fun || a2 != arg { ctx.arena.app(f2, a2) } else { t }
        }
        TermNode::ForallE { bi, dom, body } => {
            let name = ctx.arena.binder_display_name(t);
            let d2 = reduce_prod_projs_cs(ctx, dom, next);
            let b2 = reduce_prod_projs_cs(ctx, body, next);
            if d2 != dom || b2 != body { ctx.arena.forall_e(name, bi, d2, b2) } else { t }
        }
        TermNode::Lam { bi, dom, body } => {
            let name = ctx.arena.binder_display_name(t);
            let d2 = reduce_prod_projs_cs(ctx, dom, next);
            let b2 = reduce_prod_projs_cs(ctx, body, next);
            if d2 != dom || b2 != body { ctx.arena.lam(name, bi, d2, b2) } else { t }
        }
        _ => t,
    }
}

fn prove_core_post_exec(ctx: &mut SpecElabCtx, env: &mut CoreExecEnv, rv: TermId, r_fv: FVarId, post_tmpl: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    ctx.instantiate_fn_ensures_in_term(rv, &mut env.st, 24u32);
    let g = reduce_prod_projs_cs(ctx, ctx.subst_fvar(post_tmpl, r_fv, rv), 24u32);
    ctx.instantiate_fn_ensures_in_term(g, &mut env.st, 24u32);
    let g_u = ctx.unfold_abbrevs(g, 16u32);
    if g_u != g { ctx.instantiate_fn_ensures_in_term(g_u, &mut env.st, 24u32); }
    match prove_core_goal_conj(ctx, &mut env.st, g, 10u32) {
        Result::Ok(p) => Result::Ok(p),
        Result::Err(r) => Result::Err(core_proof_err(env.fn_name.as_str(), r.as_str())),
    }
}

fn clone_core_lvars(vars: &[CoreLoopVar]) -> Vec<CoreLoopVar> with Alloc {
    let mut o = Vec::<CoreLoopVar>::with_capacity(vars.len());
    for i in 0usize..vars.len() {
        o.push(CoreLoopVar { param_idx: vars[i].param_idx, fv: vars[i].fv, var_t: vars[i].var_t, ty: vars[i].ty, init: vars[i].init });
    }
    o
}

fn eval_core_loop_exec(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, head_blk: u32, init_args: &[TermId], init_tys: &[TermId], env: &mut CoreExecEnv, sink: &CoreExecSink, prove: bool, depth: u32) -> Result<CoreEvalOut, SpecElabErr> with Alloc + div decreases depth {
    if depth == 0u32 { return Result::Err(core_exec_err("loop depth")); }
    let Option::Some(hi) = lookup_core_head_idx(fun, head_blk) else {
        return Result::Err(core_exec_err("missing HeadSpec"));
    };
    let hspec: &HeadSpec = &fun.spec.heads.entries[hi].1;
    let dom_blks = collect_dominated_loop_blocks(fun, head_blk);
    let nat_blks = collect_natural_loop_blocks(fun, head_blk, dom_blks.as_slice());
    let inv_flags = compute_loop_param_invariance(core_out, fid, fun, head_blk, nat_blks.as_slice());
    let np = init_args.len();
    let (mut vars, mut hp, mut hpt) = (Vec::<CoreLoopVar>::new(), Vec::<TermId>::with_capacity(np), Vec::<TermId>::with_capacity(np));
    for pi in 0usize..np {
        if pi < inv_flags.len() && inv_flags[pi].0 {
            hp.push(init_args[pi]);
            hpt.push(init_tys[pi]);
        }
        else {
            let (fv, vt) = ctx.fresh_fvar();
            vars.push(CoreLoopVar { param_idx: pi, fv, var_t: vt, ty: init_tys[pi], init: init_args[pi] });
            hp.push(vt);
            hpt.push(init_tys[pi]);
        }
    }
    let mut lenv = env.clone_env();
    for vi in 0usize..vars.len() {
        lenv.st.vars.push(VarBind { fvar: vars[vi].fv, term: vars[vi].var_t, ty: vars[vi].ty });
    }
    let lshape = analyze_loop_head_exec(ctx, hir, core_out, fid, fun, head_blk, nat_blks.as_slice(), hp.as_slice(), hpt.as_slice(), &lenv, sink)?;

    let mut inv_parts = Vec::<TermId>::new();
    if detect_for_loop_head(fun, head_blk).is_some() && np >= 2usize {
        inv_parts.push(ctx.mk_app2(ctx.base.nat_le, init_args[0usize], hp[0usize]));
    }
    for ci in 0usize..hspec.inv.len() {
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(ip) = lower_core_spec_to_cic_exec(ctx, hir, core_out, &mut lenv, hp.as_slice(), hpt.as_slice(), &[], &[], Option::None, ctx.base.unit_ty, 1usize, &mut qb, &hspec.inv[ci].expr, true, 32u32) else {
            return Result::Err(core_exec_err("loop invariant"));
        };
        let mut icjs = Vec::<TermId>::new();
        collect_conjuncts_cs(ctx, ip, &mut icjs, 16u32);
        for ji in 0usize..icjs.len() {
            if !term_mentions_kernel_fn_cs(ctx, icjs[ji]) {
                inv_parts.push(icjs[ji]);
            }
        }
    }
    let inv_prop = fold_prop_ands_cs(ctx, inv_parts.as_slice());
    let dec_meas = match &hspec.decreases {
        Option::Some(de) => {
            let mut qb = Vec::<(u32, TermId, TermId)>::new();
            match lower_core_spec_to_cic_exec(ctx, hir, core_out, &mut lenv, hp.as_slice(), hpt.as_slice(), &[], &[], Option::None, ctx.base.unit_ty, 1usize, &mut qb, de, false, 32u32) {
                Option::Some(dm) => dm, Option::None => return Result::Err(core_exec_err("loop decreases"))
            }
        }
        Option::None => match detect_for_loop_head(fun, head_blk) {
            Option::Some(incl) => if np >= 2usize { ctx.mk_app2(ctx.base.nat_sub, if incl { ctx.mk_app2(ctx.base.nat_add, hp[1usize], ctx.arena.nat_lit(1u64)) } else {
                hp[1usize]
            },
            hp[0usize]) } else { return Result::Err(core_exec_err("loop decreases")); },
            Option::None => return Result::Err(core_exec_err("loop decreases"))
        },
    };

    let has_opt = lshape.is_uncond_loop || loop_region_has_early_exit(fun, lshape.cond_src_blk, nat_blks.as_slice(), lshape.is_uncond_loop);
    let ret_ty = sink.ret_ty();
    let (outer_r_fv, outer_post_tmpl) = match sink { CoreExecSink::Top { r_fv, post_tmpl, .. } => (*r_fv, *post_tmpl), CoreExecSink::LoopStep { outer_r_fv, outer_post_tmpl, .. } => (*outer_r_fv, *outer_post_tmpl), CoreExecSink::DivFuel { .. } => return Result::Err(core_exec_err("loop in div")) };
    ctx.ensure_prod_inductive();
    if has_opt { ctx.ensure_option_inductive(); }
    let opt_ret_ty = if has_opt { ctx.arena.app(ctx.helpers.opt_0, ret_ty) } else { ctx.base.unit_ty };
    let vars_ty = pack_core_lvar_ty(ctx, vars.as_slice());
    let state_ty = if has_opt { ctx.mk_app2(ctx.helpers.prod_0_0, opt_ret_ty, vars_ty) } else { vars_ty };
    let init_vars = pack_core_lvars_vals(ctx, &[], vars.as_slice(), true);
    let init_st = if has_opt { ctx.mk_app4(ctx.helpers.prod_mk_0_0, opt_ret_ty, vars_ty, ctx.arena.app(ctx.helpers.opt_none_0, ret_ty), init_vars) } else {
        init_vars
    };
    let raw_fuel = subst_core_lvars(ctx, dec_meas, vars.as_slice(), &[]);
    let fuel_t = if lshape.is_uncond_loop {
        ctx.mk_app2(ctx.base.nat_add, raw_fuel, ctx.arena.nat_lit(1u64))
    } else { raw_fuel };
    let (d, nat, z_t) = (BinderInfo::Default, ctx.base.nat_ty, ctx.arena.nat_lit(0u64));

    let (body_in_ts, body_in_tys) = eval_opnd_slice_exec(ctx, lshape.body_edge_args.as_slice(), hp.as_slice(), hpt.as_slice());
    let step_sink_val = CoreExecSink::LoopStep { state_ty, has_opt, opt_ret_ty, ret_ty, vars_ty, vars: clone_core_lvars(vars.as_slice()), head_blk, exit_blk: lshape.exit_blk, outer_r_fv, outer_post_tmpl, k_t: z_t, fuel_t, old_meas: dec_meas, hm_pf: ctx.base.true_intro, inv_prop, cond_prop: lshape.cond_prop, dec_meas, is_uncond_loop: lshape.is_uncond_loop };
    let mut val_env = lenv.clone_env();
    let body_step_val = eval_core_block_exec(ctx, hir, core_out, fid, fun, lshape.body_blk, body_in_ts.as_slice(), body_in_tys.as_slice(), &mut val_env, &step_sink_val, false, depth - 1u32)?.val;

    let (fs_st, st_v) = ctx.fresh_fvar();
    let u_st = unpack_core_vars(ctx, if has_opt { ctx.arena.proj(ctx.helpers.prod_name, 1u32, st_v) } else {
        st_v
    },
    vars.len());
    let none_br_v = if lshape.is_uncond_loop {
        subst_core_lvars(ctx, body_step_val, vars.as_slice(), u_st.as_slice())
    } else {
        ctx.mk_app5(ctx.base.ite_1, state_ty, subst_core_lvars(ctx, lshape.cond_prop, vars.as_slice(), u_st.as_slice()), subst_core_lvars(ctx, lshape.cond_dec, vars.as_slice(), u_st.as_slice()), subst_core_lvars(ctx, body_step_val, vars.as_slice(), u_st.as_slice()), st_v)
    };
    let step_body_v = if has_opt {
        let (fom, _) = ctx.fresh_fvar();
        let (fr_s, _) = ctx.fresh_fvar();
        ctx.mk_app5(ctx.helpers.opt_rec_1_0, ret_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ret_ty, fom, state_ty), none_br_v, ctx.mk_lam_fv(ctx.base.nm_x, d, ret_ty, fr_s, st_v), ctx.arena.proj(ctx.helpers.prod_name, 0u32, st_v))
    } else { none_br_v };
    let step_fn = ctx.mk_lam_fv(ctx.base.nm_t, d, state_ty, fs_st, step_body_v);
    let final_st = mk_core_iter_term(ctx, state_ty, init_st, step_fn, fuel_t);

    let u_fin = unpack_core_vars(ctx, if has_opt { ctx.arena.proj(ctx.helpers.prod_name, 1u32, final_st) } else {
        final_st
    },
    vars.len());
    let (mut hp_fin, mut hpt_fin) = (Vec::<TermId>::with_capacity(np), Vec::<TermId>::with_capacity(np));
    let mut vc: usize = 0usize;
    for pi in 0usize..np {
        if pi < inv_flags.len() && inv_flags[pi].0 {
            hp_fin.push(init_args[pi]);
            hpt_fin.push(init_tys[pi]);
        } else {
            hp_fin.push(u_fin[vc]);
            hpt_fin.push(vars[vc].ty);
            vc += 1usize;
        }
    }
    let (ep, ept) = eval_opnd_slice_exec(ctx, lshape.exit_edge_args.as_slice(), hp_fin.as_slice(), hpt_fin.as_slice());

    if !prove {
        let mut ex_env = env.clone_env();
        let nc_v = if lshape.is_uncond_loop {
            match ctx.default_val_of_ty(sink.result_ty(), 8u32) { Option::Some(dv) => dv, Option::None => ctx.base.unit_val }
        } else {
            eval_core_block_exec(ctx, hir, core_out, fid, fun, lshape.exit_blk, ep.as_slice(), ept.as_slice(), &mut ex_env, sink, false, depth - 1u32)?.val
        };
        let fv = if has_opt {
            let (fom, _) = ctx.fresh_fvar();
            let (fr_s, r_s) = ctx.fresh_fvar();
            ctx.mk_app5(ctx.helpers.opt_rec_1_0, ret_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ret_ty, fom, sink.result_ty()), nc_v, ctx.mk_lam_fv(ctx.base.nm_x, d, ret_ty, fr_s, r_s), ctx.arena.proj(ctx.helpers.prod_name, 0u32, final_st))
        } else { nc_v };
        return Result::Ok(CoreEvalOut { val: fv, pf: ctx.base.true_intro });
    }

    let inv_init_p = subst_core_lvars(ctx, inv_prop, vars.as_slice(), &[]);
    let inv_init_pf = {
        let mut st_b = env.st.clone_state();
        ctx.instantiate_fn_ensures_in_term(inv_init_p, &mut st_b, 16u32);
        match prove_core_goal_conj(ctx, &mut st_b, inv_init_p, 10u32) {
            Result::Ok(p) => p, Result::Err(_) => return Result::Err(core_proof_err(env.fn_name.as_str(), "loop inv_init"))
        }
    };
    let fuel_add0 = ctx.mk_app2(ctx.base.nat_add, fuel_t, z_t);
    let le0_pf = ctx.arena.app(ctx.base.nat_le_refl, fuel_t);
    let base_dec_pf = if lshape.is_uncond_loop {
        le0_pf
    } else {
        let (fh_c0, _) = ctx.fresh_fvar();
        ctx.mk_lam_fv(ctx.base.nm_h, d, subst_core_lvars(ctx, lshape.cond_prop, vars.as_slice(), &[]), fh_c0, le0_pf)
    };
    let base_pf = ctx.mk_app4(ctx.base.and_intro, inv_init_p, if lshape.is_uncond_loop {
        ctx.mk_app2(ctx.base.nat_le, fuel_add0, fuel_t)
    } else {
        ctx.mk_arrow(subst_core_lvars(ctx, lshape.cond_prop, vars.as_slice(), &[]), ctx.mk_app2(ctx.base.nat_le, fuel_add0, fuel_t))
    },
    inv_init_pf, base_dec_pf);

    let (fk, k_t) = ctx.fresh_fvar();
    let sk_t = ctx.arena.app(ctx.base.nat_succ, k_t);
    let iter_k = mk_core_iter_term(ctx, state_ty, init_st, step_fn, k_t);
    let (f_st_s, st_s) = ctx.fresh_fvar();
    let (fopt_s, opt_s) = ctx.fresh_fvar();
    let goal_step_tmpl = ctx.mk_arrow(mk_core_loop_inv_prop(ctx, has_opt, ret_ty, outer_r_fv, outer_post_tmpl, vars.as_slice(), inv_prop, lshape.cond_prop, dec_meas, k_t, fuel_t, st_s, lshape.is_uncond_loop), mk_core_loop_inv_prop(ctx, has_opt, ret_ty, outer_r_fv, outer_post_tmpl, vars.as_slice(), inv_prop, lshape.cond_prop, dec_meas, sk_t, fuel_t, ctx.arena.app(step_fn, st_s), lshape.is_uncond_loop));
    let packed_vars_s = pack_core_lvars_vals(ctx, &[], vars.as_slice(), false);
    let st_none_s = if has_opt { ctx.mk_app4(ctx.helpers.prod_mk_0_0, opt_ret_ty, vars_ty, ctx.arena.app(ctx.helpers.opt_none_0, ret_ty), packed_vars_s) } else {
        packed_vars_s
    };
    let lhs_m_s = if lshape.is_uncond_loop {
        ctx.mk_app2(ctx.base.nat_add, ctx.mk_app2(ctx.base.nat_add, dec_meas, ctx.arena.nat_lit(1u64)), k_t)
    } else { ctx.mk_app2(ctx.base.nat_add, dec_meas, k_t) };
    let dec_b_s = ctx.mk_app2(ctx.base.nat_le, lhs_m_s, fuel_t);
    let cond_p_s = if lshape.is_uncond_loop { dec_b_s } else { ctx.mk_arrow(lshape.cond_prop, dec_b_s) };
    let none_ih_ty = ctx.mk_app2(ctx.base.and_c, inv_prop, cond_p_s);
    let (f_nih, nih_t) = ctx.fresh_fvar();
    let (inv_pf_s, hm_base) = (ctx.mk_app3(ctx.base.and_left, inv_prop, cond_p_s, nih_t), ctx.mk_app3(ctx.base.and_right, inv_prop, cond_p_s, nih_t));
    let (fhc, hc) = ctx.fresh_fvar();
    let hm_in = if lshape.is_uncond_loop { hm_base } else { ctx.arena.app(hm_base, hc) };
    let mut body_env = lenv.clone_env();
    body_env.st.vars.push(VarBind { fvar: fk, term: k_t, ty: nat });
    ctx.assume_hyp(&mut body_env.st, inv_pf_s, inv_prop, 8u32);
    if !lshape.is_uncond_loop { ctx.assume_hyp(&mut body_env.st, hc, lshape.cond_prop, 8u32); }
    ctx.assume_hyp(&mut body_env.st, hm_in, dec_b_s, 4u32);
    let step_sink_pf = CoreExecSink::LoopStep { state_ty, has_opt, opt_ret_ty, ret_ty, vars_ty, vars: clone_core_lvars(vars.as_slice()), head_blk, exit_blk: lshape.exit_blk, outer_r_fv, outer_post_tmpl, k_t, fuel_t, old_meas: dec_meas, hm_pf: hm_in, inv_prop, cond_prop: lshape.cond_prop, dec_meas, is_uncond_loop: lshape.is_uncond_loop };
    let body_pf_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, lshape.body_blk, body_in_ts.as_slice(), body_in_tys.as_slice(), &mut body_env, &step_sink_pf, true, depth - 1u32)?;
    let none_step_inner = if lshape.is_uncond_loop { body_pf_out.pf } else {
        let (fhnc, hnc) = ctx.fresh_fvar();
        let (fhc2, hc2) = ctx.fresh_fvar();
        let stay_pf = ctx.mk_app4(ctx.base.and_intro, inv_prop, ctx.mk_arrow(lshape.cond_prop, ctx.mk_app2(ctx.base.nat_le, ctx.mk_app2(ctx.base.nat_add, dec_meas, sk_t), fuel_t)), inv_pf_s, ctx.mk_lam_fv(ctx.base.nm_h, d, lshape.cond_prop, fhc2, ctx.mk_app2(ctx.base.false_elim_0, ctx.mk_app2(ctx.base.nat_le, ctx.mk_app2(ctx.base.nat_add, dec_meas, sk_t), fuel_t), ctx.arena.app(hnc, hc2))));
        combine_core_ite(ctx, &step_sink_pf, lshape.cond_prop, lshape.cond_dec, fhc, hc, body_step_val, body_pf_out.pf, fhnc, hnc, st_none_s, stay_pf, true).pf
    };
    let prod_step_pf = wrap_core_prod_rec_proof(ctx, iter_k, has_opt, opt_ret_ty, fopt_s, opt_s, vars.as_slice(), vars_ty, state_ty, f_st_s, goal_step_tmpl, wrap_core_opt_proof(ctx, has_opt, opt_ret_ty, ret_ty, vars_ty, packed_vars_s, f_st_s, goal_step_tmpl, opt_s, outer_r_fv, outer_post_tmpl, ctx.mk_lam_fv(ctx.base.nm_h, d, none_ih_ty, f_nih, none_step_inner)));
    let (f_ih_k, ih_k) = ctx.fresh_fvar();
    let (fm_k, mk_t) = ctx.fresh_fvar();
    let ih_k_ty = mk_core_loop_inv_prop(ctx, has_opt, ret_ty, outer_r_fv, outer_post_tmpl, vars.as_slice(), inv_prop, lshape.cond_prop, dec_meas, k_t, fuel_t, iter_k, lshape.is_uncond_loop);
    let mot_k = ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fm_k, mk_core_loop_inv_prop(ctx, has_opt, ret_ty, outer_r_fv, outer_post_tmpl, vars.as_slice(), inv_prop, lshape.cond_prop, dec_meas, mk_t, fuel_t, mk_core_iter_term(ctx, state_ty, init_st, step_fn, mk_t), lshape.is_uncond_loop));
    let final_inv_pf = ctx.mk_app4(ctx.base.nat_rec_0, mot_k, base_pf, ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fk, ctx.mk_lam_fv(ctx.base.nm_ih, d, ih_k_ty, f_ih_k, ctx.arena.app(prod_step_pf, ih_k))), fuel_t);

    let (f_fs, fs_t) = ctx.fresh_fvar();
    let (f_fopt, fopt_t) = ctx.fresh_fvar();
    let mut ex_env = lenv.clone_env();
    let (ep_f, ep_f_tys) = eval_opnd_slice_exec(ctx, lshape.exit_edge_args.as_slice(), hp.as_slice(), hpt.as_slice());
    let lhs_m_f = if lshape.is_uncond_loop {
        ctx.mk_app2(ctx.base.nat_add, ctx.mk_app2(ctx.base.nat_add, dec_meas, ctx.arena.nat_lit(1u64)), fuel_t)
    } else { ctx.mk_app2(ctx.base.nat_add, dec_meas, fuel_t) };
    let dec_b_f = ctx.mk_app2(ctx.base.nat_le, lhs_m_f, fuel_t);
    let cond_p_f = if lshape.is_uncond_loop { dec_b_f } else { ctx.mk_arrow(lshape.cond_prop, dec_b_f) };
    let none_fin_ty = ctx.mk_app2(ctx.base.and_c, inv_prop, cond_p_f);
    let (f_fnih, fnih_t) = ctx.fresh_fvar();
    let (inv_fin_pf, h_exit_pf) = (ctx.mk_app3(ctx.base.and_left, inv_prop, cond_p_f, fnih_t), ctx.mk_app3(ctx.base.and_right, inv_prop, cond_p_f, fnih_t));
    ctx.assume_hyp(&mut ex_env.st, inv_fin_pf, inv_prop, 8u32);
    let (nc_v, nc_pf) = if lshape.is_uncond_loop {
        let dv = match ctx.default_val_of_ty(sink.result_ty(), 8u32) { Option::Some(x) => x, Option::None => ctx.base.unit_val };
        let one = ctx.arena.nat_lit(1u64);
        let dm1 = ctx.mk_app2(ctx.base.nat_add, dec_meas, one);
        let h_1f = ctx.mk_app5(ctx.base.nat_le_trans, ctx.mk_app2(ctx.base.nat_add, one, fuel_t), lhs_m_f, fuel_t, ctx.mk_app4(ctx.helpers.nat_add_le_add_right, one, dm1, ctx.mk_app2(ctx.helpers.nat_le_add_left, one, dec_meas), fuel_t), h_exit_pf);
        let (s_fuel, z_f) = (ctx.arena.app(ctx.base.nat_succ, fuel_t), ctx.mk_app2(ctx.base.nat_add, z_t, fuel_t));
        let eq_1f = ctx.mk_eq_trans(nat, ctx.mk_app2(ctx.base.nat_add, one, fuel_t), ctx.arena.app(ctx.base.nat_succ, z_f), s_fuel, ctx.mk_app2(ctx.base.nat_succ_add, z_t, fuel_t), ctx.mk_congr_arg(nat, nat, z_f, fuel_t, ctx.base.nat_succ, ctx.arena.app(ctx.base.nat_zero_add, fuel_t)));
        let (fx, x) = ctx.fresh_fvar();
        let h_sf = ctx.mk_eq_ndrec(nat, ctx.mk_app2(ctx.base.nat_add, one, fuel_t), ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fx, ctx.mk_app2(ctx.base.nat_le, x, fuel_t)), h_1f, s_fuel, eq_1f);
        (dv, ctx.mk_app2(ctx.base.false_elim_0, sink.goal_at(ctx, dv), ctx.mk_app2(ctx.base.nat_lt_irrefl, fuel_t, h_sf)))
    } else {
        assume_core_loop_exit_not_cond(ctx, &mut ex_env.st, env.fn_name.as_str(), lshape.cond_prop, dec_meas, fuel_t, inv_prop, inv_fin_pf, h_exit_pf)?;
        let out = eval_core_block_exec(ctx, hir, core_out, fid, fun, lshape.exit_blk, ep_f.as_slice(), ep_f_tys.as_slice(), &mut ex_env, sink, true, depth - 1u32)?;
        (out.val, out.pf)
    };
    let cont_val_of_st = {
        let u_s = unpack_core_vars(ctx, if has_opt { ctx.arena.proj(ctx.helpers.prod_name, 1u32, fs_t) } else {
            fs_t
        },
        vars.len());
        let nc = subst_core_lvars(ctx, nc_v, vars.as_slice(), u_s.as_slice());
        if has_opt {
            let (fom, _) = ctx.fresh_fvar();
            let (fr_s, r_s) = ctx.fresh_fvar();
            ctx.mk_app5(ctx.helpers.opt_rec_1_0, ret_ty, ctx.mk_lam_fv(ctx.base.nm_t, d, opt_ret_ty, fom, sink.result_ty()), nc, ctx.mk_lam_fv(ctx.base.nm_x, d, ret_ty, fr_s, r_s), ctx.arena.proj(ctx.helpers.prod_name, 0u32, fs_t))
        } else { nc }
    };
    let goal_fin_tmpl = ctx.mk_arrow(mk_core_loop_inv_prop(ctx, has_opt, ret_ty, outer_r_fv, outer_post_tmpl, vars.as_slice(), inv_prop, lshape.cond_prop, dec_meas, fuel_t, fuel_t, fs_t, lshape.is_uncond_loop), sink.goal_at(ctx, cont_val_of_st));
    let prod_fin_pf = wrap_core_prod_rec_proof(ctx, final_st, has_opt, opt_ret_ty, f_fopt, fopt_t, vars.as_slice(), vars_ty, state_ty, f_fs, goal_fin_tmpl, wrap_core_opt_proof(ctx, has_opt, opt_ret_ty, ret_ty, vars_ty, packed_vars_s, f_fs, goal_fin_tmpl, fopt_t, outer_r_fv, outer_post_tmpl, ctx.mk_lam_fv(ctx.base.nm_h, d, none_fin_ty, f_fnih, nc_pf)));
    Result::Ok(CoreEvalOut { val: ctx.subst_fvar(cont_val_of_st, f_fs, final_st), pf: ctx.arena.app(prod_fin_pf, final_inv_pf) })
}

fn coerce_unit_enum_lit_cs(ctx: &mut SpecElabCtx, val: TermId, expected_ty: TermId) -> TermId with Alloc {
    let Option::Some(discr) = ctx.try_nat_lit(val) else { return val; };
    if let Option::Some(ik) = lookup_induct_for_cic_ty(ctx, expected_ty) {
        if let Option::Some(im) = ctx.inducts.get(&ik) {
            let idx = discr as usize;
            if im.num_params == 0u32 && im.ctors.len() >= 2usize && idx < im.ctors.len() && im.ctors[idx].fields.is_empty() {
                return ctx.arena.const_term(im.ctors[idx].cic_name, &[]);
            }
        }
    }
    if ctx.helpers.opt_emitted && discr == 0u64 {
        let (eh, ea) = ctx.unfold_app_head(expected_ty);
        if ea.len() == 1usize {
            if let TermNode::Const { name, .. } = ctx.arena.term_node(eh) {
                if name == ctx.helpers.opt_name {
                    return ctx.arena.app(ctx.helpers.opt_none_0, ea[0usize]);
                }
            }
        }
    }
    val
}

fn eval_core_block_exec(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, blk_id: u32, p_terms: &[TermId], p_tys: &[TermId], env: &mut CoreExecEnv, sink: &CoreExecSink, prove: bool, depth: u32) -> Result<CoreEvalOut, SpecElabErr> with Alloc + div decreases depth {
    if depth == 0u32 { return Result::Err(core_exec_err("Core0 eval depth")); }
    let Option::Some(bi) = lookup_core_block_idx(fun, blk_id) else {
        return Result::Err(core_exec_err("missing block"));
    };
    let blk = &fun.blocks.entries[bi].1;
    let (mut r_terms, mut r_tys) = (Vec::<TermId>::with_capacity(blk.body.len()), Vec::<TermId>::with_capacity(blk.body.len()));
    let div_self_opt = eval_core_block_body_exec(ctx, hir, core_out, fid, fun, blk_id, blk, env, p_terms, p_tys, &mut r_terms, &mut r_tys, sink, prove)?;
    let d = BinderInfo::Default;
    match &blk.term {
        CoreTerm::Return(vals) => {
            let raw_rv = if !vals.is_empty() {
                eval_core_opnd_exec(ctx, &vals[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0
            } else { ctx.base.unit_val };
            let rv = coerce_unit_enum_lit_cs(ctx, raw_rv, sink.ret_ty());
            match sink {
                CoreExecSink::Top { r_fv, post_tmpl, .. } => Result::Ok(CoreEvalOut { val: rv, pf: if prove { prove_core_post_exec(ctx, env, rv, *r_fv, *post_tmpl)? } else {
                    ctx.base.true_intro
                }
                }),
                CoreExecSink::LoopStep {
                    has_opt, opt_ret_ty, ret_ty, vars_ty, vars, outer_r_fv, outer_post_tmpl, ..
                }
                => {
                    if !*has_opt { return Result::Err(core_exec_err("return in non-opt loop")); }
                    let pv = pack_core_lvars_vals(ctx, &[], vars.as_slice(), false);
                    let st_v = ctx.mk_app4(ctx.helpers.prod_mk_0_0, *opt_ret_ty, *vars_ty, ctx.mk_app2(ctx.helpers.opt_some_0, *ret_ty, rv), pv);
                    Result::Ok(CoreEvalOut { val: st_v, pf: if prove { prove_core_post_exec(ctx, env, rv, *outer_r_fv, *outer_post_tmpl)? } else {
                        ctx.base.true_intro
                    }
                    })
                }
                CoreExecSink::DivFuel {
                    ret_ty, ih_val_kp, ih_pf, p_fvs, req_tmpls, r_fv, r_t, post_tmpl, heq_s, ..
                }
                => {
                    let (rh, ra) = ctx.unfold_app_head(rv);
                    let (ih_h, ih_a) = ctx.unfold_app_head(*ih_val_kp);
                    let is_self_ret = (match div_self_opt { Option::Some(sc_t) => rv == sc_t, Option::None => false })
                        || (rh == ih_h && ra.len() == ih_a.len() + p_fvs.len() && (ih_a.is_empty() || (!ra.is_empty() && ra[0usize] == ih_a[0usize])));
                    if is_self_ret {
                        if !prove {
                            return Result::Ok(CoreEvalOut { val: rv, pf: ctx.base.true_intro });
                        }
                        let mut pf = *ih_pf;
                        let mut actuals = Vec::<TermId>::with_capacity(p_fvs.len());
                        let arg_off = ih_a.len();
                        for ai in arg_off..ra.len() {
                            actuals.push(ra[ai]);
                            pf = ctx.arena.app(pf, ra[ai]);
                        }
                        pf = ctx.arena.app(pf, *r_t);
                        for ri in 0usize..req_tmpls.len() {
                            let mut rg = req_tmpls[ri];
                            for pi in 0usize..p_fvs.len() {
                                if pi < actuals.len() {
                                    rg = ctx.subst_fvar(rg, p_fvs[pi], actuals[pi]);
                                }
                            }
                            let rpf = match ctx.prove_goal(&mut env.st, rg, 8u32) {
                                Result::Ok(p) => p, Result::Err(r) => return Result::Err(core_proof_err(env.fn_name.as_str(), r.as_str()))
                            };
                            pf = ctx.arena.app(pf, rpf);
                        }
                        return Result::Ok(CoreEvalOut { val: rv, pf: ctx.arena.app(pf, *heq_s) });
                    }
                    let some_v = ctx.mk_app2(ctx.helpers.opt_some_0, *ret_ty, rv);
                    if !prove {
                        return Result::Ok(CoreEvalOut { val: some_v, pf: ctx.base.true_intro });
                    }
                    let h_eq_vr = mk_opt_some_inj_cs(ctx, *ret_ty, rv, *r_t, *heq_s);
                    let mut env2 = env.clone_env();
                    ctx.assume_hyp(&mut env2.st, h_eq_vr, ctx.mk_eq(*ret_ty, rv, *r_t), 4u32);
                    let pf_v = prove_core_post_exec(ctx, &mut env2, rv, *r_fv, *post_tmpl)?;
                    Result::Ok(CoreEvalOut { val: some_v, pf: ctx.mk_eq_ndrec(*ret_ty, rv, ctx.mk_lam_fv(ctx.base.nm_x, d, *ret_ty, *r_fv, *post_tmpl), pf_v, *r_t, h_eq_vr) })
                }
            }
        }
        CoreTerm::Jump(je) => {
            let (jts, jtys) = core_edge_eval_args(ctx, je, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            if let CoreExecSink::LoopStep {
                has_opt, opt_ret_ty, ret_ty, vars_ty, vars, head_blk, exit_blk, outer_r_fv, outer_post_tmpl, k_t, fuel_t, old_meas, hm_pf, inv_prop, cond_prop, dec_meas, is_uncond_loop, ..
            }
            = sink {
                if je.to == *head_blk {
                    let mut next_vals = Vec::<TermId>::with_capacity(vars.len());
                    for vi in 0usize..vars.len() {
                        let pi = vars[vi].param_idx;
                        next_vals.push(if pi < jts.len() { jts[pi] } else { vars[vi].var_t }
                        );
                    }
                    let pv = pack_core_lvars_vals(ctx, next_vals.as_slice(), vars.as_slice(), false);
                    let st_v = if *has_opt { ctx.mk_app4(ctx.helpers.prod_mk_0_0, *opt_ret_ty, *vars_ty, ctx.arena.app(ctx.helpers.opt_none_0, *ret_ty), pv) } else {
                        pv
                    };
                    if !prove {
                        return Result::Ok(CoreEvalOut { val: st_v, pf: ctx.base.true_intro });
                    }
                    let inv_next = subst_core_lvars(ctx, *inv_prop, vars.as_slice(), next_vals.as_slice());
                    let cond_next = subst_core_lvars(ctx, *cond_prop, vars.as_slice(), next_vals.as_slice());
                    let meas_next = subst_core_lvars(ctx, *dec_meas, vars.as_slice(), next_vals.as_slice());
                    ctx.instantiate_fn_ensures_in_term(inv_next, &mut env.st, 16u32);
                    let inv_pf = match prove_core_goal_conj(ctx, &mut env.st, inv_next, 10u32) {
                        Result::Ok(p) => p,
                        Result::Err(r) => {
                            let mut m = String::from_str("loop inv_next: ");
                            m.push_str(r.as_str());
                            return Result::Err(core_proof_err(env.fn_name.as_str(), m.as_str()));
                        }
                    };
                    let hlt = match ctx.prove_goal(&mut env.st, ctx.mk_app2(ctx.base.nat_lt, meas_next, *old_meas), 8u32) {
                        Result::Ok(p) => p, Result::Err(_) => return Result::Err(core_proof_err(env.fn_name.as_str(), "decreases"))
                    };
                    let (nat, sk) = (ctx.base.nat_ty, ctx.arena.app(ctx.base.nat_succ, *k_t));
                    let (dec_pf, dec_ty) = if *is_uncond_loop {
                        let (one, mn1, om1) = (ctx.arena.nat_lit(1u64), ctx.mk_app2(ctx.base.nat_add, meas_next, ctx.arena.nat_lit(1u64)), ctx.mk_app2(ctx.base.nat_add, *old_meas, ctx.arena.nat_lit(1u64)));
                        let _ = one;
                        let h_s1 = ctx.mk_app4(ctx.helpers.nat_add_le_add_right, mn1, *old_meas, hlt, sk);
                        let h_eq_sk = ctx.mk_eq_trans(nat, ctx.mk_app2(ctx.base.nat_add, *old_meas, sk), ctx.arena.app(ctx.base.nat_succ, ctx.mk_app2(ctx.base.nat_add, *old_meas, *k_t)), ctx.mk_app2(ctx.base.nat_add, om1, *k_t), ctx.mk_app2(ctx.base.nat_add_succ, *old_meas, *k_t), ctx.mk_eq_symm(nat, ctx.mk_app2(ctx.base.nat_add, om1, *k_t), ctx.arena.app(ctx.base.nat_succ, ctx.mk_app2(ctx.base.nat_add, *old_meas, *k_t)), ctx.mk_app2(ctx.base.nat_succ_add, *old_meas, *k_t)));
                        let (fx, x) = ctx.fresh_fvar();
                        let h_le = ctx.mk_app5(ctx.base.nat_le_trans, ctx.mk_app2(ctx.base.nat_add, mn1, sk), ctx.mk_app2(ctx.base.nat_add, om1, *k_t), *fuel_t, ctx.mk_eq_ndrec(nat, ctx.mk_app2(ctx.base.nat_add, *old_meas, sk), ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fx, ctx.mk_app2(ctx.base.nat_le, ctx.mk_app2(ctx.base.nat_add, mn1, sk), x)), h_s1, ctx.mk_app2(ctx.base.nat_add, om1, *k_t), h_eq_sk), *hm_pf);
                        (h_le, ctx.mk_app2(ctx.base.nat_le, ctx.mk_app2(ctx.base.nat_add, mn1, sk), *fuel_t))
                    } else {
                        let (s_mn, om_k) = (ctx.arena.app(ctx.base.nat_succ, meas_next), ctx.mk_app2(ctx.base.nat_add, *old_meas, *k_t));
                        let (fx, x) = ctx.fresh_fvar();
                        let h_le = ctx.mk_app5(ctx.base.nat_le_trans, ctx.mk_app2(ctx.base.nat_add, meas_next, sk), om_k, *fuel_t, ctx.mk_eq_ndrec(nat, ctx.mk_app2(ctx.base.nat_add, s_mn, *k_t), ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fx, ctx.mk_app2(ctx.base.nat_le, x, om_k)), ctx.mk_app4(ctx.helpers.nat_add_le_add_right, s_mn, *old_meas, hlt, *k_t), ctx.mk_app2(ctx.base.nat_add, meas_next, sk), ctx.mk_eq_trans(nat, ctx.mk_app2(ctx.base.nat_add, s_mn, *k_t), ctx.arena.app(ctx.base.nat_succ, ctx.mk_app2(ctx.base.nat_add, meas_next, *k_t)), ctx.mk_app2(ctx.base.nat_add, meas_next, sk), ctx.mk_app2(ctx.base.nat_succ_add, meas_next, *k_t), ctx.mk_eq_symm(nat, ctx.mk_app2(ctx.base.nat_add, meas_next, sk), ctx.arena.app(ctx.base.nat_succ, ctx.mk_app2(ctx.base.nat_add, meas_next, *k_t)), ctx.mk_app2(ctx.base.nat_add_succ, meas_next, *k_t)))), *hm_pf);
                        let (fh_cn, _) = ctx.fresh_fvar();
                        (ctx.mk_lam_fv(ctx.base.nm_h, d, cond_next, fh_cn, h_le), ctx.mk_arrow(cond_next, ctx.mk_app2(ctx.base.nat_le, ctx.mk_app2(ctx.base.nat_add, meas_next, sk), *fuel_t)))
                    };
                    return Result::Ok(CoreEvalOut { val: st_v, pf: ctx.mk_app4(ctx.base.and_intro, inv_next, dec_ty, inv_pf, dec_pf) });
                }
                if je.to == *exit_blk {
                    if !*has_opt { return Result::Err(core_exec_err("break in non-opt loop")); }
                    let outer_sink = CoreExecSink::Top { ret_ty: *ret_ty, r_fv: *outer_r_fv, post_tmpl: *outer_post_tmpl };
                    let mut brk_env = env.clone_env();
                    let brk_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, *exit_blk, jts.as_slice(), jtys.as_slice(), &mut brk_env, &outer_sink, prove, depth - 1u32)?;
                    let pv = pack_core_lvars_vals(ctx, &[], vars.as_slice(), false);
                    return Result::Ok(CoreEvalOut { val: ctx.mk_app4(ctx.helpers.prod_mk_0_0, *opt_ret_ty, *vars_ty, ctx.mk_app2(ctx.helpers.opt_some_0, *ret_ty, brk_out.val), pv), pf: brk_out.pf });
                }
            }
            if lookup_core_head_idx(fun, je.to).is_some() {
                return eval_core_loop_exec(ctx, hir, core_out, fid, fun, je.to, jts.as_slice(), jtys.as_slice(), env, sink, prove, depth - 1u32);
            }
            eval_core_block_exec(ctx, hir, core_out, fid, fun, je.to, jts.as_slice(), jtys.as_slice(), env, sink, prove, depth - 1u32)
        }
        CoreTerm::Branch(cond, te, fe) => {
            let ct = eval_core_opnd_exec(ctx, cond, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
            let (tpt, tpty) = core_edge_eval_args(ctx, te, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            let (fpt, fpty) = core_edge_eval_args(ctx, fe, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            let te_sc_top = is_short_circuit_bool_blk(core_out, fid, fun, te.to);
            let fe_sc_top = is_short_circuit_bool_blk(core_out, fid, fun, fe.to);
            let is_sc_top = (match fe_sc_top { Option::Some((_, false)) => true, _ => false }) || (match te_sc_top { Option::Some((_, true)) => true, _ => false });
            let in_loop_step = match sink { CoreExecSink::LoopStep { .. } => true, _ => false };
            {
                let (mut te_env, mut fe_env) = (env.clone_env(), env.clone_env());
                let (allow_if, allow_bool, arm_lim) = if is_sc_top { (false, in_loop_step, 12u32) } else { (true, true, 6u32) };
                if let (Option::Some((tj, ta, tat)), Option::Some((fj, fa, fat))) = (
                    try_eval_pure_arm_to_join(ctx, hir, core_out, fid, fun, te.to, tpt.as_slice(), tpty.as_slice(), &mut te_env, sink, allow_if, allow_bool, arm_lim),
                    try_eval_pure_arm_to_join(ctx, hir, core_out, fid, fun, fe.to, fpt.as_slice(), fpty.as_slice(), &mut fe_env, sink, allow_if, allow_bool, arm_lim),
                ) {
                    let ok_merge = tj == fj && !ta.is_empty() && ta.len() == fa.len() && tat.len() == fat.len() && tat[0usize] == fat[0usize]
                        && if is_sc_top {
                            tat[0usize] == ctx.base.bool_ty && (fa[0usize] == ctx.base.bool_false || ta[0usize] == ctx.base.bool_true)
                        } else {
                            tat[0usize] == ctx.base.nat_ty || (in_loop_step && tat[0usize] == ctx.base.bool_ty)
                        };
                    if ok_merge {
                        let mut same = true;
                        for k in 1usize..ta.len() {
                            if ta[k] != fa[k] { same = false; break; }
                        }
                        if same {
                            let mut menv = env.clone_env();
                            if let Option::Some((mv, mty)) = merge_pure_branch_val(ctx, &mut menv, &te_env, &fe_env, ct, ta[0usize], tat[0usize], fa[0usize], fat[0usize], is_sc_top) {
                                let (mut ja, mut jt) = (Vec::<TermId>::with_capacity(ta.len()), Vec::<TermId>::with_capacity(tat.len()));
                                ja.push(mv);
                                jt.push(mty);
                                for k in 1usize..ta.len() {
                                    ja.push(ta[k]);
                                    jt.push(tat[k]);
                                }
                                return eval_core_block_exec(ctx, hir, core_out, fid, fun, tj, ja.as_slice(), jt.as_slice(), &mut menv, sink, prove, depth - 1u32);
                            }
                        }
                    }
                }
            }
            let cp_raw = match env.lookup_bool_true_prop(ct) {
                Option::Some(p) => p, Option::None => ctx.mk_eq(ctx.base.bool_ty, ct, ctx.base.bool_true)
            };
            let (cp, dec) = match ctx.build_decidable(cp_raw, 16u32) {
                Option::Some(d0) => (cp_raw, d0),
                Option::None => {
                    let mut m = String::from_str("non-decidable branch in ");
                    m.push_str(env.fn_name.as_str());
                    return Result::Err(core_exec_err(m.as_str()));
                }
            };
            let not_cp = ctx.arena.app(ctx.base.not_c, cp);
            let (fh_t, ht) = ctx.fresh_fvar();
            let (fh_f, hf) = ctx.fresh_fvar();
            let (mut t_env, mut f_env) = (env.clone_env(), env.clone_env());
            if prove {
                ctx.assume_hyp(&mut t_env.st, ht, cp, 8u32);
                ctx.assume_hyp(&mut f_env.st, hf, not_cp, 8u32);
                if let Option::Some((eh, ety, hl, hr)) = ctx.unfold_app3(cp) {
                    if ety == ctx.base.bool_ty {
                        if let TermNode::Const { name: en, .. } = ctx.arena.term_node(eh) {
                            if en == ctx.base.nm_eq {
                                if hr == ctx.base.bool_true {
                                    let h_eq_f = mk_bool_eq_false_of_not_true_cs(ctx, hl, hf);
                                    ctx.assume_hyp(&mut f_env.st, h_eq_f, ctx.mk_eq(ctx.base.bool_ty, hl, ctx.base.bool_false), 8u32);
                                } else if hr == ctx.base.bool_false {
                                    let h_eq_t = mk_bool_eq_true_of_not_false_cs(ctx, hl, hf);
                                    ctx.assume_hyp(&mut f_env.st, h_eq_t, ctx.mk_eq(ctx.base.bool_ty, hl, ctx.base.bool_true), 8u32);
                                }
                            }
                        }
                    }
                }
                let (cph, cpa) = ctx.unfold_app_head(cp);
                if let TermNode::Const { name: cpn, .. } = ctx.arena.term_node(cph) {
                    if cpn == ctx.base.nm_nat_lt && cpa.len() == 2usize {
                        let h_yx = ctx.mk_app3(ctx.helpers.nat_le_of_not_lt, cpa[0usize], cpa[1usize], hf);
                        let p_yx = ctx.mk_app2(ctx.base.nat_le, cpa[1usize], cpa[0usize]);
                        ctx.assume_hyp(&mut f_env.st, h_yx, p_yx, 8u32);
                        if let Result::Ok(h_xy) = ctx.prove_goal(&mut f_env.st, ctx.mk_app2(ctx.base.nat_le, cpa[0usize], cpa[1usize]), 3u32) {
                            let h_eq = ctx.mk_app4(ctx.helpers.nat_le_antisymm, cpa[0usize], cpa[1usize], h_xy, h_yx);
                            ctx.assume_hyp(&mut f_env.st, h_eq, ctx.mk_eq(ctx.base.nat_ty, cpa[0usize], cpa[1usize]), 4u32);
                        }
                    }
                }
                if let Option::Some(fp) = env.lookup_bool_false_prop(ct) {
                    if fp != not_cp {
                        if let Result::Ok(fpf) = ctx.prove_goal(&mut f_env.st, fp, 4u32) {
                            ctx.assume_hyp(&mut f_env.st, fpf, fp, 8u32);
                        }
                    }
                }
            }
            let t_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, te.to, tpt.as_slice(), tpty.as_slice(), &mut t_env, sink, prove, depth - 1u32)?;
            let f_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, fe.to, fpt.as_slice(), fpty.as_slice(), &mut f_env, sink, prove, depth - 1u32)?;
            Result::Ok(combine_core_ite(ctx, sink, cp, dec, fh_t, ht, t_out.val, t_out.pf, fh_f, hf, f_out.val, f_out.pf, prove))
        }
        CoreTerm::Switch(scrut, cases, de) => {
            let (st_t, st_ty) = eval_core_opnd_exec(ctx, scrut, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            let sty = sink.result_ty();
            let (sh, sa) = ctx.unfold_app_head(st_ty);
            if ctx.helpers.opt_emitted && sa.len() == 1usize {
                if let TermNode::Const { name, .. } = ctx.arena.term_node(sh) {
                    if name == ctx.helpers.opt_name {
                        let ety = sa[0usize];
                        let (mut none_e, mut some_e): (&Edge<CoreDX>, &Edge<CoreDX>) = (de, de);
                        for ci in 0usize..cases.entries.len() {
                            if cases.entries[ci].0 == 0u64 { none_e = &cases.entries[ci].1; }
                            if cases.entries[ci].0 == 1u64 { some_e = &cases.entries[ci].1; }
                        }
                        let (npt, npty) = core_edge_eval_args(ctx, none_e, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                        let (spt, spty) = core_edge_eval_args(ctx, some_e, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                        let (f_sv, sv_t) = ctx.fresh_fvar();
                        let (f_hn, hn_t) = ctx.fresh_fvar();
                        let (f_hs, hs_t) = ctx.fresh_fvar();
                        let (mut n_env, mut s_env) = (env.clone_env(), env.clone_env());
                        s_env.enum_fields.push(CoreEnumField { scrut: st_t, fidx: 1u32, val: sv_t, ty: ety });
                        s_env.st.vars.push(VarBind { fvar: f_sv, term: sv_t, ty: ety });
                        let (none_c, some_c) = (ctx.arena.app(ctx.helpers.opt_none_0, ety), ctx.mk_app2(ctx.helpers.opt_some_0, ety, sv_t));
                        if prove {
                            ctx.assume_hyp(&mut n_env.st, hn_t, ctx.mk_eq(st_ty, st_t, none_c), 4u32);
                            subst_hyps_on_branch_cs(ctx, &mut n_env.st, st_ty, st_t, none_c, hn_t);
                            ctx.assume_hyp(&mut s_env.st, hs_t, ctx.mk_eq(st_ty, st_t, some_c), 4u32);
                            subst_hyps_on_branch_cs(ctx, &mut s_env.st, st_ty, st_t, some_c, hs_t);
                        }
                        let n_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, none_e.to, npt.as_slice(), npty.as_slice(), &mut n_env, sink, prove, depth - 1u32)?;
                        let s_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, some_e.to, spt.as_slice(), spty.as_slice(), &mut s_env, sink, prove, depth - 1u32)?;
                        let (fom, _) = ctx.fresh_fvar();
                        let val = ctx.mk_app5(ctx.helpers.opt_rec_1_0, ety, ctx.mk_lam_fv(ctx.base.nm_t, d, st_ty, fom, sty), n_out.val, ctx.mk_lam_fv(ctx.base.nm_x, d, ety, f_sv, s_out.val), st_t);
                        if !prove {
                            return Result::Ok(CoreEvalOut { val, pf: ctx.base.true_intro });
                        }
                        let (fo_m, om_t) = ctx.fresh_fvar();
                        let mot_p = ctx.mk_lam_fv(ctx.base.nm_t, d, st_ty, fo_m, ctx.mk_arrow(ctx.mk_eq(st_ty, st_t, om_t), sink.goal_at(ctx, ctx.mk_app5(ctx.helpers.opt_rec_1_0, ety, ctx.mk_lam_fv(ctx.base.nm_t, d, st_ty, fom, sty), n_out.val, ctx.mk_lam_fv(ctx.base.nm_x, d, ety, f_sv, s_out.val), om_t))));
                        let rec_pf = ctx.mk_app5(ctx.helpers.opt_rec_0_0, ety, mot_p, ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.mk_eq(st_ty, st_t, none_c), f_hn, n_out.pf), ctx.mk_lam_fv(ctx.base.nm_x, d, ety, f_sv, ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.mk_eq(st_ty, st_t, some_c), f_hs, s_out.pf)), st_t);
                        return Result::Ok(CoreEvalOut { val, pf: ctx.arena.app(rec_pf, ctx.mk_eq_refl(st_ty, st_t)) });
                    }
                }
            }
            if let Option::Some(ik) = lookup_induct_for_cic_ty(ctx, st_ty) {
                let (mut rec_nm, mut nctors) = (NameId::ANONYMOUS, 0usize);
                let mut cinfo = Vec::<(NameId, Vec<TermId>, Vec<bool>)>::new();
                if let Option::Some(im) = ctx.inducts.get(&ik) {
                    rec_nm = im.rec_name;
                    nctors = im.ctors.len();
                    for ci in 0usize..nctors {
                        let (mut ftys, mut frecs) = (Vec::<TermId>::with_capacity(im.ctors[ci].fields.len()), Vec::<bool>::with_capacity(im.ctors[ci].fields.len()));
                        for fic in 0usize..im.ctors[ci].fields.len() {
                            ftys.push(im.ctors[ci].fields[fic].ty);
                            frecs.push(im.ctors[ci].fields[fic].is_rec);
                        }
                        cinfo.push((im.ctors[ci].cic_name, ftys, frecs));
                    }
                }
                if rec_nm != NameId::ANONYMOUS && nctors > 0usize {
                    let (_, ind_params) = ctx.unfold_app_head(st_ty);
                    let (mut mvals, mut mpfs, mut cfvs, mut capps, mut cheqs) = (Vec::<TermId>::with_capacity(nctors), Vec::<TermId>::with_capacity(nctors), Vec::<Vec<(FVarId, TermId, bool)>>::with_capacity(nctors), Vec::<TermId>::with_capacity(nctors), Vec::<(FVarId, TermId)>::with_capacity(nctors));
                    for ci in 0usize..nctors {
                        let mut eref: &Edge<CoreDX> = de;
                        for kai in 0usize..cases.entries.len() {
                            if cases.entries[kai].0 == (ci as u64) {
                                eref = &cases.entries[kai].1;
                                break;
                            }
                        }
                        let (ept, epty) = core_edge_eval_args(ctx, eref, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                        let mut aenv = env.clone_env();
                        let mut capp = ctx.arena.const_term(cinfo[ci].0, &[]);
                        for pi in 0usize..ind_params.len() {
                            capp = ctx.arena.app(capp, ind_params[pi]);
                        }
                        let mut fvsc = Vec::<(FVarId, TermId, bool)>::with_capacity(cinfo[ci].1.len());
                        for fic in 0usize..cinfo[ci].1.len() {
                            let (fv, ft) = ctx.fresh_fvar();
                            let fty = cinfo[ci].1[fic];
                            fvsc.push((fv, fty, cinfo[ci].2[fic]));
                            capp = ctx.arena.app(capp, ft);
                            aenv.enum_fields.push(CoreEnumField { scrut: st_t, fidx: u32::truncate(fic + 1usize), val: ft, ty: fty });
                            aenv.st.vars.push(VarBind { fvar: fv, term: ft, ty: fty });
                        }
                        let (f_heq, heq_t) = ctx.fresh_fvar();
                        if prove {
                            ctx.assume_hyp(&mut aenv.st, heq_t, ctx.mk_eq(st_ty, st_t, capp), 4u32);
                            subst_hyps_on_branch_cs(ctx, &mut aenv.st, st_ty, st_t, capp, heq_t);
                        }
                        let aout = eval_core_block_exec(ctx, hir, core_out, fid, fun, eref.to, ept.as_slice(), epty.as_slice(), &mut aenv, sink, prove, depth - 1u32)?;
                        mvals.push(aout.val);
                        mpfs.push(aout.pf);
                        cfvs.push(fvsc);
                        capps.push(capp);
                        cheqs.push((f_heq, heq_t));
                    }
                    let (fom, _) = ctx.fresh_fvar();
                    let mut vrec = ctx.arena.const_term(rec_nm, &[ctx.base.lvl_one]);
                    for pi in 0usize..ind_params.len() { vrec = ctx.arena.app(vrec, ind_params[pi]); }
                    vrec = ctx.arena.app(vrec, ctx.mk_lam_fv(ctx.base.nm_t, d, st_ty, fom, sty));
                    for ci in 0usize..nctors {
                        let mut mv = mvals[ci];
                        let fc = &cfvs[ci];
                        let mut ri = fc.len();
                        while ri > 0usize decreases ri {
                            ri -= 1usize;
                            if fc[ri].2 {
                                let (fih, _) = ctx.fresh_fvar();
                                mv = ctx.mk_lam_fv(ctx.base.nm_ih, d, sty, fih, mv);
                            }
                        }
                        let mut fi_c = fc.len();
                        while fi_c > 0usize decreases fi_c {
                            fi_c -= 1usize;
                            mv = ctx.mk_lam_fv(ctx.base.nm_x, d, fc[fi_c].1, fc[fi_c].0, mv);
                        }
                        vrec = ctx.arena.app(vrec, mv);
                    }
                    let val = ctx.arena.app(vrec, st_t);
                    if !prove {
                        return Result::Ok(CoreEvalOut { val, pf: ctx.base.true_intro });
                    }
                    let (fmp, mpt) = ctx.fresh_fvar();
                    let mut prec = ctx.arena.const_term(rec_nm, &[ctx.base.lvl_zero]);
                    for pi in 0usize..ind_params.len() { prec = ctx.arena.app(prec, ind_params[pi]); }
                    prec = ctx.arena.app(prec, ctx.mk_lam_fv(ctx.base.nm_t, d, st_ty, fmp, ctx.mk_arrow(ctx.mk_eq(st_ty, st_t, mpt), sink.goal_at(ctx, ctx.arena.app(vrec, mpt)))));
                    for ci in 0usize..nctors {
                        let mut mp = ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.mk_eq(st_ty, st_t, capps[ci]), cheqs[ci].0, mpfs[ci]);
                        let fc = &cfvs[ci];
                        let mut ri = fc.len();
                        while ri > 0usize decreases ri {
                            ri -= 1usize;
                            if fc[ri].2 {
                                let ftr = ctx.arena.fvar(fc[ri].0);
                                let (fih, _) = ctx.fresh_fvar();
                                mp = ctx.mk_lam_fv(ctx.base.nm_ih, d, ctx.mk_arrow(ctx.mk_eq(st_ty, st_t, ftr), sink.goal_at(ctx, ctx.arena.app(vrec, ftr))), fih, mp);
                            }
                        }
                        let mut fi_c = fc.len();
                        while fi_c > 0usize decreases fi_c {
                            fi_c -= 1usize;
                            mp = ctx.mk_lam_fv(ctx.base.nm_x, d, fc[fi_c].1, fc[fi_c].0, mp);
                        }
                        prec = ctx.arena.app(prec, mp);
                    }
                    return Result::Ok(CoreEvalOut { val, pf: ctx.arena.app(ctx.arena.app(prec, st_t), ctx.mk_eq_refl(st_ty, st_t)) });
                }
            }
            let (dpt, dpty) = core_edge_eval_args(ctx, de, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
            let mut def_env = env.clone_env();
            let mut ccs = Vec::<(TermId, TermId, FVarId, TermId, FVarId, TermId)>::with_capacity(cases.entries.len());
            for ci in 0usize..cases.entries.len() {
                let cv = cases.entries[ci].0;
                let (eq_p, dec) = if st_ty == ctx.base.bool_ty {
                    let bv = if cv == 0u64 { ctx.base.bool_false } else { ctx.base.bool_true };
                    (ctx.mk_eq(ctx.base.bool_ty, st_t, bv), ctx.mk_app2(ctx.base.bool_dec_eq, st_t, bv))
                } else {
                    let nv = ctx.arena.nat_lit(cv);
                    (ctx.mk_eq(ctx.base.nat_ty, st_t, nv), ctx.mk_app2(ctx.base.nat_dec_eq, st_t, nv))
                };
                let (ft, ht) = ctx.fresh_fvar();
                let (ff, hf) = ctx.fresh_fvar();
                if prove {
                    ctx.assume_hyp(&mut def_env.st, hf, ctx.arena.app(ctx.base.not_c, eq_p), 4u32);
                }
                ccs.push((eq_p, dec, ft, ht, ff, hf));
            }
            let mut cur_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, de.to, dpt.as_slice(), dpty.as_slice(), &mut def_env, sink, prove, depth - 1u32)?;
            let mut ci = cases.entries.len();
            while ci > 0usize decreases ci {
                ci -= 1usize;
                let ce = &cases.entries[ci].1;
                let (cpt, cpty) = core_edge_eval_args(ctx, ce, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                let mut c_env = env.clone_env();
                if prove {
                    for prev in 0usize..ci {
                        ctx.assume_hyp(&mut c_env.st, ccs[prev].5, ctx.arena.app(ctx.base.not_c, ccs[prev].0), 4u32);
                    }
                    ctx.assume_hyp(&mut c_env.st, ccs[ci].3, ccs[ci].0, 4u32);
                }
                let c_out = eval_core_block_exec(ctx, hir, core_out, fid, fun, ce.to, cpt.as_slice(), cpty.as_slice(), &mut c_env, sink, prove, depth - 1u32)?;
                let prev = cur_out;
                cur_out = combine_core_ite(ctx, sink, ccs[ci].0, ccs[ci].1, ccs[ci].2, ccs[ci].3, c_out.val, c_out.pf, ccs[ci].4, ccs[ci].5, prev.val, prev.pf, prove);
            }
            Result::Ok(cur_out)
        }
        CoreTerm::Trap(_) => {
            let dv = match ctx.default_val_of_ty(sink.result_ty(), 8u32) { Option::Some(x) => x, Option::None => ctx.base.unit_val };
            if !prove {
                return Result::Ok(CoreEvalOut { val: dv, pf: ctx.base.true_intro });
            }
            match ctx.prove_goal(&mut env.st, ctx.base.false_ty, 6u32) {
                Result::Ok(fpf) => Result::Ok(CoreEvalOut { val: dv, pf: ctx.mk_app2(ctx.base.false_elim_0, sink.goal_at(ctx, dv), fpf) }), Result::Err(_) => Result::Err(core_proof_err(env.fn_name.as_str(), "reachable trap"))
            }
        }
        CoreTerm::TailCall(_, _) => Result::Err(core_exec_err("TailCall")),
    }
}

fn core_fun_calls_self(fun: &FunArena<CoreDX>, fid: FunId) -> bool {
    for bi in 0usize..fun.blocks.entries.len() {
        let blk = &fun.blocks.entries[bi].1;
        for ii in 0usize..blk.body.len() {
            if let Inst::Call(Callee::Direct(cf), _) = &blk.body[ii].0 { if *cf == fid { return true; }
            }
        }
        if let CoreTerm::TailCall(Callee::Direct(cf), _) = &blk.term { if *cf == fid { return true; }
        }
    }
    false
}

fn extract_core_fn_meta(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fi: usize) -> Option<CoreFnMeta> with Alloc {
    let (fid, fun) = (core_out.prog.funs.entries[fi].0, &core_out.prog.funs.entries[fi].1);
    let mut item_opt: Option<HirItemId> = Option::None;
    for ii in 0usize..core_out.item_funs.len() {
        if core_out.item_funs[ii].1 == fid {
            item_opt = Option::Some(core_out.item_funs[ii].0);
            break;
        }
    }
    let item_id = item_opt?;
    if (item_id.index() as usize) >= hir.items.len() { return Option::None; }
    let item = &hir.items[item_id.index() as usize];
    if !item.generics.is_empty() { return Option::None; }
    for ai in 0usize..item.attrs.len() {
        let aidx = item.attrs[ai].index() as usize;
        if aidx < hir.attrs.len() {
            if let HirAttrKind::Builtin(BuiltinAttrKind::Tactic) = &hir.attrs[aidx].kind {
                return Option::None;
            }
        }
    }
    let (is_exec, has_body, parent_impl) = match &item.kind { HirItemKind::Fn { mode, body, parent_impl, .. } => (*mode == HirMode::Exec, body.is_some(), *parent_impl), _ => (false, false, Option::None) };
    if !is_exec || !has_body { return Option::None; }
    let mut self_ty_name = String::new();
    if let Option::Some(pi_id) = parent_impl {
        if (pi_id.index() as usize) < hir.items.len() {
            if let HirItemKind::Impl { trait_item, self_ty, .. } = &hir.items[pi_id.index() as usize].kind {
                if trait_item.is_some() { return Option::None; }
                if (self_ty.index() as usize) < hir.types.len() {
                    if let HirType::Adt { item: si, .. } = hir.ty(*self_ty) {
                        if (si.index() as usize) < hir.items.len() {
                            self_ty_name = last_path_seg(hir_name_to_string(&hir.items[si.index() as usize].name).as_str());
                        }
                    }
                }
            }
        }
    }
    if self_ty_name.is_empty() {
        for ii in 0usize..hir.items.len() {
            if let HirItemKind::Impl { trait_item, self_ty, members, .. } = &hir.items[ii].kind {
                for mi in 0usize..members.len() {
                    if members[mi] == item_id {
                        if trait_item.is_some() { return Option::None; }
                        if (self_ty.index() as usize) < hir.types.len() {
                            if let HirType::Adt { item: si, .. } = hir.ty(*self_ty) {
                                if (si.index() as usize) < hir.items.len() {
                                    self_ty_name = last_path_seg(hir_name_to_string(&hir.items[si.index() as usize].name).as_str());
                                }
                            }
                        }
                        break;
                    }
                }
            }
        }
    }
    if self_ty_name.is_empty() {
        for ii in 0usize..hir.impl_self_names.len() {
            if hir.impl_self_names[ii].0 == item_id {
                let sname = hir.impl_self_names[ii].1.as_str();
                if sname == "__trait__" { return Option::None; }
                self_ty_name = last_path_seg(sname);
                break;
            }
        }
    }
    let short_name = last_path_seg(hir_name_to_string(&item.name).as_str());
    let (full_name, mut def_cic_name) = if !self_ty_name.is_empty() {
        let mut s = self_ty_name.clone();
        s.push_str("::");
        s.push_str(short_name.as_str());
        let st_nm = ctx.unit_child_name(self_ty_name.as_str());
        (s, ctx.arena.name_str(st_nm, short_name.as_str()))
    } else {
        let mut collided = false;
        for pi in 0usize..fi {
            let pfid = core_out.prog.funs.entries[pi].0;
            for pii in 0usize..core_out.item_funs.len() {
                if core_out.item_funs[pii].1 == pfid {
                    let pid = core_out.item_funs[pii].0;
                    if (pid.index() as usize) < hir.items.len() {
                        let mut p_has_self = false;
                        for sii in 0usize..hir.impl_self_names.len() {
                            if hir.impl_self_names[sii].0 == pid {
                                p_has_self = true;
                                break;
                            }
                        }
                        if !p_has_self && last_path_seg(hir_name_to_string(&hir.items[pid.index() as usize].name).as_str()) == short_name {
                            collided = true;
                        }
                    }
                    break;
                }
            }
            if collided { break; }
        }
        if collided {
            let mut uniq = short_name.clone();
            uniq.push_str("__f");
            push_u64_dec_cs(&mut uniq, fid.raw() as u64);
            (uniq.clone(), ctx.unit_child_name(uniq.as_str()))
        } else { (short_name.clone(), ctx.unit_child_name(short_name.as_str())) }
    };
    let is_div_self_rec = fun.spec.contract.rows.has_div && core_fun_calls_self(fun, fid);
    Option::Some(CoreFnMeta { fi, fid, item_id, full_name, short_name, def_cic_name, has_ensures: !fun.spec.contract.post.is_empty(), is_div_self_rec })
}

fn build_core_fn_params(ctx: &mut SpecElabCtx, hir: &HirArena, fun: &FunArena<CoreDX>, item_id: HirItemId) -> (Vec<CoreParamSpec>, TermId, usize) with Alloc + div {
    let (mut pspecs, mut ret_ty, mut ret_parts_cnt) = (Vec::<CoreParamSpec>::new(), ctx.base.unit_ty, 1usize);
    let entry_blk_idx = lookup_core_block_idx(fun, fun.entry);
    if let HirItemKind::Fn { params, ret_parts, ret_ty: hrt, .. } = &hir.items[item_id.index() as usize].kind {
        let mut core_pi: usize = 0usize;
        for pi in 0usize..params.len() {
            let lid = params[pi];
            if (lid.index() as usize) < hir.locals.len() {
                let loc = hir.local(lid);
                let is_ghost = loc.mode == HirMode::Ghost && !hir.is_ty_linear(loc.ty);
                let mut pty = hir_ty_to_cic_ty_cs(ctx, hir, loc.ty, 24u32);
                if !is_ghost {
                    if let Option::Some(eb) = entry_blk_idx {
                        let eparams = &fun.blocks.entries[eb].1.params;
                        if core_pi < eparams.len() && pty == ctx.base.nat_ty {
                            let cty = core_ty_to_cic_ty_fallback(ctx, fun, eparams[core_pi]);
                            if cty != ctx.base.nat_ty { pty = cty; }
                        }
                    }
                    core_pi += 1usize;
                }
                let ps = hir_name_to_string(&loc.name);
                let nm = ctx.arena.intern_name(&Name::str1(if ps.is_empty() { "x" } else { ps.as_str() }
                ));
                let (fv, ft) = ctx.fresh_fvar();
                pspecs.push(CoreParamSpec { name_id: nm, fv, term: ft, ty: pty, is_ghost });
            }
        }
        if ret_parts.len() > 1usize {
            ret_parts_cnt = ret_parts.len();
            ctx.ensure_prod_inductive();
            let mut acc = hir_ty_to_cic_ty_cs(ctx, hir, ret_parts[ret_parts.len() - 1usize].ty, 24u32);
            let mut ri = ret_parts.len() - 1usize;
            while ri > 0usize decreases ri {
                ri -= 1usize;
                let lt = hir_ty_to_cic_ty_cs(ctx, hir, ret_parts[ri].ty, 24u32);
                acc = ctx.mk_app2(ctx.helpers.prod_0_0, lt, acc);
            }
            ret_ty = acc;
        } else {
            ret_ty = hir_ty_to_cic_ty_cs(ctx, hir, *hrt, 24u32);
            if ret_ty == ctx.base.nat_ty {
                for bi in 0usize..fun.blocks.entries.len() {
                    let blk = &fun.blocks.entries[bi].1;
                    if let Term::Return(rargs) = &blk.term {
                        if rargs.len() == 1usize {
                            let rty_ix = match &rargs[0usize] {
                                Opnd::Param(pi) => if (*pi as usize) < blk.params.len() { Option::Some(blk.params[*pi as usize]) } else {
                                    Option::None
                                },
                                Opnd::Res(ri) => {
                                    let mut found = Option::<TyIx>::None;
                                    let mut cur: u32 = 0u32;
                                    for ii in 0usize..blk.body.len() {
                                        let ot = &blk.body[ii].1;
                                        for oi in 0usize..ot.len() {
                                            if cur == *ri {
                                                found = Option::Some(ot[oi]);
                                                break;
                                            }
                                            cur += 1u32;
                                        }
                                        if found.is_some() { break; }
                                    }
                                    found
                                }
                                _ => Option::None,
                            };
                            if let Option::Some(tix) = rty_ix {
                                let cty = core_ty_to_cic_ty_fallback(ctx, fun, tix);
                                if cty != ctx.base.nat_ty {
                                    ret_ty = cty;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (pspecs, ret_ty, ret_parts_cnt)
}

fn term_mentions_kernel_fn_cs(ctx: &SpecElabCtx, t: TermId) -> bool {
    for ki in 0usize..ctx.kernel_fn_fvars.len() {
        if ctx.term_contains_fvar(t, ctx.kernel_fn_fvars[ki].fvar) { return true; }
    }
    false
}

fn elaborate_core_div_fuel_fn(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, meta: &CoreFnMeta) -> Result<NameId, SpecElabErr> with Alloc + div {
    ctx.ensure_foundational_helpers();
    ctx.ensure_list_helpers();
    ctx.ensure_option_inductive();
    let fun = &core_out.prog.funs.entries[meta.fi].1;
    let (pspecs, ret_ty, ret_parts_cnt) = build_core_fn_params(ctx, hir, fun, meta.item_id);
    let (d, nat) = (BinderInfo::Default, ctx.base.nat_ty);
    let (opt_ty, none_v) = (ctx.arena.app(ctx.helpers.opt_0, ret_ty), ctx.arena.app(ctx.helpers.opt_none_0, ret_ty));
    let (mut fn_ty, mut z_lam) = (opt_ty, none_v);
    let mut pi = pspecs.len();
    while pi > 0usize decreases pi {
        pi -= 1usize;
        fn_ty = ctx.mk_forall_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, fn_ty);
        z_lam = ctx.mk_lam_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, z_lam);
    }
    let (ff0, fuel0) = ctx.fresh_fvar();
    let full_def_ty = ctx.mk_forall_fv(ctx.base.nm_x, d, nat, ff0, fn_ty);
    let (mut epts, mut eptys, mut gpts, mut gptys, mut p_fvs) = (Vec::<TermId>::new(), Vec::<TermId>::new(), Vec::<TermId>::new(), Vec::<TermId>::new(), Vec::<FVarId>::with_capacity(pspecs.len()));
    for i in 0usize..pspecs.len() {
        p_fvs.push(pspecs[i].fv);
        if pspecs[i].is_ghost {
            gpts.push(pspecs[i].term);
            gptys.push(pspecs[i].ty);
        } else {
            epts.push(pspecs[i].term);
            eptys.push(pspecs[i].ty);
        }
    }
    let (fk_d, _) = ctx.fresh_fvar();
    let (fih_d, ih_d) = ctx.fresh_fvar();
    let mut venv = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: gpts.clone(), ghost_param_tys: gptys.clone(), entry_params: epts.clone(), fn_name: meta.full_name.clone() };
    let vsink = CoreExecSink::DivFuel { self_fid: meta.fid, ret_ty, opt_ty, ih_val_kp: ih_d, ih_pf: ctx.base.true_intro, p_fvs: p_fvs.clone(), req_tmpls: Vec::new(), r_fv: ctx.fresh_fvar().0, r_t: ctx.base.unit_val, post_tmpl: ctx.base.true_ty, heq_s: ctx.base.true_intro };
    let mut sbv = eval_core_block_exec(ctx, hir, core_out, meta.fid, fun, fun.entry, epts.as_slice(), eptys.as_slice(), &mut venv, &vsink, false, 48u32)?.val;
    let mut pis = pspecs.len();
    while pis > 0usize decreases pis {
        pis -= 1usize;
        sbv = ctx.mk_lam_fv(pspecs[pis].name_id, d, pspecs[pis].ty, pspecs[pis].fv, sbv);
    }
    let (fm_v, _) = ctx.fresh_fvar();
    let def_val = ctx.mk_lam_fv(ctx.base.nm_x, d, nat, ff0, ctx.mk_app4(ctx.base.nat_rec_1, ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fm_v, fn_ty), z_lam, ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fk_d, ctx.mk_lam_fv(ctx.base.nm_ih, d, fn_ty, fih_d, sbv)), fuel0));
    let dk = ctx.next_core_def_key;
    ctx.next_core_def_key += 1u32;
    ctx.record_def(meta.def_cic_name, Vec::new(), full_def_ty, def_val, DefHints::Regular(1u32));
    let _ = ctx.def_ret_by_cic.insert(meta.def_cic_name.index(), opt_ty);
    let mut aptys = Vec::<TermId>::with_capacity(1usize + pspecs.len());
    aptys.push(nat);
    for i in 0usize..pspecs.len() { aptys.push(pspecs[i].ty); }
    let _ = ctx.defs.insert(dk, DefMeta { cic_name: meta.def_cic_name, param_tys: aptys, ret_ty: opt_ty, ty: full_def_ty, val: def_val, is_rec: true });
    let _ = ctx.def_by_path.insert(meta.full_name.clone(), meta.def_cic_name);
    if meta.full_name == meta.short_name && !ctx.def_by_path.contains_key(&meta.short_name) {
        let _ = ctx.def_by_path.insert(meta.short_name.clone(), meta.def_cic_name);
    }
    if !meta.has_ensures { return Result::Ok(meta.def_cic_name); }

    let (r_fv, r_t) = ctx.fresh_fvar();
    let mut p_env = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: gpts, ghost_param_tys: gptys, entry_params: epts.clone(), fn_name: meta.full_name.clone() };
    for i in 0usize..pspecs.len() {
        p_env.st.vars.push(VarBind { fvar: pspecs[i].fv, term: pspecs[i].term, ty: pspecs[i].ty });
    }
    p_env.st.vars.push(VarBind { fvar: r_fv, term: r_t, ty: ret_ty });
    let (mut req_tmpls, mut ens_parts) = (Vec::<TermId>::new(), Vec::<TermId>::new());
    for ci in 0usize..fun.spec.contract.pre.len() {
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(rp) = lower_core_spec_to_cic_exec(ctx, hir, core_out, &mut p_env, epts.as_slice(), eptys.as_slice(), &[], &[], Option::None, ret_ty, ret_parts_cnt, &mut qb, &fun.spec.contract.pre[ci].expr, true, 32u32) else {
            return Result::Err(core_exec_err("div pre"));
        };
        req_tmpls.push(rp);
    }
    for ci in 0usize..fun.spec.contract.post.len() {
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(ep) = lower_core_spec_to_cic_exec(ctx, hir, core_out, &mut p_env, epts.as_slice(), eptys.as_slice(), &[], &[], Option::Some(r_t), ret_ty, ret_parts_cnt, &mut qb, &fun.spec.contract.post[ci].expr, true, 32u32) else {
            return Result::Err(core_exec_err("div post"));
        };
        ens_parts.push(ep);
    }
    let post_tmpl = fold_prop_ands_cs(ctx, ens_parts.as_slice());
    let (ff_m, fuel_m) = ctx.fresh_fvar();
    let mut call_af = ctx.arena.app(ctx.arena.const_term(meta.def_cic_name, &[]), fuel_m);
    for i in 0usize..pspecs.len() { call_af = ctx.arena.app(call_af, pspecs[i].term); }
    let some_r = ctx.mk_app2(ctx.helpers.opt_some_0, ret_ty, r_t);
    let mut prop_af = ctx.mk_arrow(ctx.mk_eq(opt_ty, call_af, some_r), post_tmpl);
    let mut ri = req_tmpls.len();
    while ri > 0usize decreases ri {
        ri -= 1usize;
        prop_af = ctx.mk_arrow(req_tmpls[ri], prop_af);
    }
    prop_af = ctx.mk_forall_fv(ctx.base.nm_y, d, ret_ty, r_fv, prop_af);
    let mut pim = pspecs.len();
    while pim > 0usize decreases pim {
        pim -= 1usize;
        prop_af = ctx.mk_forall_fv(pspecs[pim].name_id, d, pspecs[pim].ty, pspecs[pim].fv, prop_af);
    }
    let (mot_p, thm_ty) = (ctx.mk_lam_fv(ctx.base.nm_x, d, nat, ff_m, prop_af), ctx.mk_forall_fv(ctx.base.nm_x, d, nat, ff_m, prop_af));
    let (fheq_z, heq_z) = ctx.fresh_fvar();
    let mut z_pf = ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.mk_eq(opt_ty, ctx.subst_fvar(call_af, ff_m, ctx.arena.nat_lit(0u64)), some_r), fheq_z, mk_opt_none_eq_some_contra_cs(ctx, ret_ty, r_t, heq_z, post_tmpl));
    let mut riz = req_tmpls.len();
    while riz > 0usize decreases riz {
        riz -= 1usize;
        let (fhr, _) = ctx.fresh_fvar();
        z_pf = ctx.mk_lam_fv(ctx.base.nm_h, d, req_tmpls[riz], fhr, z_pf);
    }
    z_pf = ctx.mk_lam_fv(ctx.base.nm_y, d, ret_ty, r_fv, z_pf);
    let mut piz = pspecs.len();
    while piz > 0usize decreases piz {
        piz -= 1usize;
        z_pf = ctx.mk_lam_fv(pspecs[piz].name_id, d, pspecs[piz].ty, pspecs[piz].fv, z_pf);
    }
    let (fkp, kp_t) = ctx.fresh_fvar();
    let skp_t = ctx.arena.app(ctx.base.nat_succ, kp_t);
    let (fih_p, ih_pf) = ctx.fresh_fvar();
    let mut req_fvs = Vec::<FVarId>::with_capacity(req_tmpls.len());
    for rs in 0usize..req_tmpls.len() {
        let (fhr, hrt) = ctx.fresh_fvar();
        req_fvs.push(fhr);
        ctx.assume_hyp(&mut p_env.st, hrt, req_tmpls[rs], 8u32);
    }
    let (fheq_s, heq_s) = ctx.fresh_fvar();
    let mut rc = Vec::<TermId>::with_capacity(req_tmpls.len());
    for i in 0usize..req_tmpls.len() { rc.push(req_tmpls[i]); }
    let pf_sink = CoreExecSink::DivFuel { self_fid: meta.fid, ret_ty, opt_ty, ih_val_kp: ctx.arena.app(ctx.arena.const_term(meta.def_cic_name, &[]), kp_t), ih_pf, p_fvs, req_tmpls: rc, r_fv, r_t, post_tmpl, heq_s };
    let mut sbp = eval_core_block_exec(ctx, hir, core_out, meta.fid, fun, fun.entry, epts.as_slice(), eptys.as_slice(), &mut p_env, &pf_sink, true, 48u32)?.pf;
    sbp = ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.mk_eq(opt_ty, ctx.subst_fvar(call_af, ff_m, skp_t), some_r), fheq_s, sbp);
    let mut ris2 = req_tmpls.len();
    while ris2 > 0usize decreases ris2 {
        ris2 -= 1usize;
        sbp = ctx.mk_lam_fv(ctx.base.nm_h, d, req_tmpls[ris2], req_fvs[ris2], sbp);
    }
    sbp = ctx.mk_lam_fv(ctx.base.nm_y, d, ret_ty, r_fv, sbp);
    let mut pis2 = pspecs.len();
    while pis2 > 0usize decreases pis2 {
        pis2 -= 1usize;
        sbp = ctx.mk_lam_fv(pspecs[pis2].name_id, d, pspecs[pis2].ty, pspecs[pis2].fv, sbp);
    }
    let full_pf = ctx.mk_lam_fv(ctx.base.nm_x, d, nat, ff_m, ctx.mk_app4(ctx.base.nat_rec_0, mot_p, z_pf, ctx.mk_lam_fv(ctx.base.nm_x, d, nat, fkp, ctx.mk_lam_fv(ctx.base.nm_ih, d, ctx.subst_fvar(prop_af, ff_m, kp_t), fih_p, sbp)), fuel_m));
    let mut ts = meta.short_name.clone();
    ts.push_str("_div_fuel_post");
    let tnm = ctx.unit_child_name(ts.as_str());
    ctx.record_thm(tnm, Vec::new(), thm_ty, full_pf, false);
    Result::Ok(meta.def_cic_name)
}

fn elaborate_core_fun_by_idx(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fi: usize) -> Result<NameId, SpecElabErr> with Alloc + div {
    let Option::Some(meta) = extract_core_fn_meta(ctx, hir, core_out, fi) else {
        return Result::Err(core_exec_err("not elaboratable Core0 exec fn"));
    };
    if ctx.def_by_cic_name.contains_key(&meta.def_cic_name.index()) {
        return Result::Ok(meta.def_cic_name);
    }
    let prog_key = meta.item_id.index();
    if ctx.in_progress_items.contains_key(&prog_key) {
        return Result::Err(core_exec_err("unsupported non-div recursive/mutually-recursive executable fn"));
    }
    let _ = ctx.in_progress_items.insert(prog_key, true);
    let res = elaborate_core_fun_by_idx_inner(ctx, hir, core_out, fi, &meta);
    let _ = ctx.in_progress_items.remove(&prog_key);
    res
}

fn elaborate_core_fun_by_idx_inner(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fi: usize, meta: &CoreFnMeta) -> Result<NameId, SpecElabErr> with Alloc + div {
    if meta.is_div_self_rec { return elaborate_core_div_fuel_fn(ctx, hir, core_out, meta); }
    ctx.ensure_foundational_helpers();
    ctx.ensure_list_helpers();
    let fun = &core_out.prog.funs.entries[fi].1;
    let (pspecs, ret_ty, ret_parts_cnt) = build_core_fn_params(ctx, hir, fun, meta.item_id);
    let d = BinderInfo::Default;
    if !meta.has_ensures {
        let (mut epts, mut eptys, mut gpts, mut gptys) = (Vec::<TermId>::new(), Vec::<TermId>::new(), Vec::<TermId>::new(), Vec::<TermId>::new());
        for i in 0usize..pspecs.len() {
            if pspecs[i].is_ghost {
                gpts.push(pspecs[i].term);
                gptys.push(pspecs[i].ty);
            } else {
                epts.push(pspecs[i].term);
                eptys.push(pspecs[i].ty);
            }
        }
        let mut venv = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: gpts, ghost_param_tys: gptys, entry_params: epts.clone(), fn_name: meta.full_name.clone() };
        for i in 0usize..pspecs.len() {
            venv.st.vars.push(VarBind { fvar: pspecs[i].fv, term: pspecs[i].term, ty: pspecs[i].ty });
        }
        let vsink = CoreExecSink::Top { ret_ty, r_fv: ctx.fresh_fvar().0, post_tmpl: ctx.base.true_ty };
        let mut def_val = eval_core_block_exec(ctx, hir, core_out, meta.fid, fun, fun.entry, epts.as_slice(), eptys.as_slice(), &mut venv, &vsink, false, 64u32)?.val;
        let mut def_ty = ret_ty;
        let mut pi = pspecs.len();
        while pi > 0usize decreases pi {
            pi -= 1usize;
            def_ty = ctx.mk_forall_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_ty);
            def_val = ctx.mk_lam_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_val);
        }
        let dk = ctx.next_core_def_key;
        ctx.next_core_def_key += 1u32;
        let def_hint = if !fun.spec.heads.entries.is_empty() { DefHints::Regular(1u32) } else { DefHints::Abbrev };
        ctx.record_def(meta.def_cic_name, Vec::new(), def_ty, def_val, def_hint);
        let _ = ctx.def_ret_by_cic.insert(meta.def_cic_name.index(), ret_ty);
        let mut ptys = Vec::<TermId>::with_capacity(pspecs.len());
        for i in 0usize..pspecs.len() { ptys.push(pspecs[i].ty); }
        let _ = ctx.defs.insert(dk, DefMeta { cic_name: meta.def_cic_name, param_tys: ptys, ret_ty, ty: def_ty, val: def_val, is_rec: false });
        let _ = ctx.def_by_path.insert(meta.full_name.clone(), meta.def_cic_name);
        if !ctx.def_by_path.contains_key(&meta.short_name) {
            let _ = ctx.def_by_path.insert(meta.short_name.clone(), meta.def_cic_name);
        }
        return Result::Ok(meta.def_cic_name);
    }

    // Single-pass functional model + ensures proof: `def_val` and `pf` come from the SAME `CoreEvalOut`,
    // guaranteeing definitional agreement (`pf : post[r := def_val]`) by construction and doubling speed!
    let mut pf_env = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: Vec::new(), ghost_param_tys: Vec::new(), entry_params: Vec::new(), fn_name: meta.full_name.clone() };
    let (mut pbinds, mut pf_epts, mut pf_eptys) = (Vec::<(NameId, FVarId, TermId)>::with_capacity(pspecs.len()), Vec::<TermId>::new(), Vec::<TermId>::new());
    let mut fn_call = ctx.arena.const_term(meta.def_cic_name, &[]);
    for i in 0usize..pspecs.len() {
        let (fv, ft) = (pspecs[i].fv, pspecs[i].term);
        pbinds.push((pspecs[i].name_id, fv, pspecs[i].ty));
        pf_env.st.vars.push(VarBind { fvar: fv, term: ft, ty: pspecs[i].ty });
        fn_call = ctx.arena.app(fn_call, ft);
        if pspecs[i].is_ghost {
            pf_env.ghost_params.push(ft);
            pf_env.ghost_param_tys.push(pspecs[i].ty);
        }
        else {
            pf_epts.push(ft);
            pf_eptys.push(pspecs[i].ty);
            pf_env.entry_params.push(ft);
        }
    }
    let (r_fv, r_t) = ctx.fresh_fvar();
    pf_env.st.vars.push(VarBind { fvar: r_fv, term: r_t, ty: ret_ty });
    let mut req_binds = Vec::<(FVarId, TermId)>::new();
    for ci in 0usize..fun.spec.contract.pre.len() {
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(rp) = lower_core_spec_to_cic_exec(ctx, hir, core_out, &mut pf_env, pf_epts.as_slice(), pf_eptys.as_slice(), &[], &[], Option::None, ret_ty, ret_parts_cnt, &mut qb, &fun.spec.contract.pre[ci].expr, true, 32u32) else {
            let mut m = String::from_str("unexpressible requires in ");
            m.push_str(meta.full_name.as_str());
            return Result::Err(SpecElabErr::UnsupportedExpr(m));
        };
        let (fh, ht) = ctx.fresh_fvar();
        req_binds.push((fh, rp));
        ctx.assume_hyp(&mut pf_env.st, ht, rp, 8u32);
    }
    let mut ep = Vec::<TermId>::new();
    for ci in 0usize..fun.spec.contract.post.len() {
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(pt) = lower_core_spec_to_cic_exec(ctx, hir, core_out, &mut pf_env, pf_epts.as_slice(), pf_eptys.as_slice(), &[], &[], Option::Some(r_t), ret_ty, ret_parts_cnt, &mut qb, &fun.spec.contract.post[ci].expr, true, 32u32) else {
            let mut m = String::from_str("unexpressible ensures in ");
            m.push_str(meta.full_name.as_str());
            return Result::Err(SpecElabErr::UnsupportedExpr(m));
        };
        ep.push(pt);
    }
    let raw_post = fold_prop_ands_cs(ctx, ep.as_slice());
    let (mut post_tmpl, mut has_local_parts, mut has_kernel_parts, mut kernel_tmpl) = (ctx.base.true_ty, true, false, ctx.base.true_ty);
    if !term_mentions_kernel_fn_cs(ctx, raw_post) {
        post_tmpl = ctx.replace_subterm(raw_post, fn_call, r_t, 32u32);
    }
    else {
        let (mut lparts, mut kparts) = (Vec::<TermId>::new(), Vec::<TermId>::new());
        for ei in 0usize..ep.len() {
            let mut cjs = Vec::<TermId>::new();
            collect_conjuncts_cs(ctx, ep[ei], &mut cjs, 16u32);
            for cj in 0usize..cjs.len() {
                if term_mentions_kernel_fn_cs(ctx, cjs[cj]) {
                    kparts.push(cjs[cj]);
                } else { lparts.push(cjs[cj]); }
            }
        }
        post_tmpl = ctx.replace_subterm(fold_prop_ands_cs(ctx, lparts.as_slice()), fn_call, r_t, 32u32);
        has_local_parts = !lparts.is_empty();
        has_kernel_parts = !kparts.is_empty();
        kernel_tmpl = ctx.replace_subterm(fold_prop_ands_cs(ctx, kparts.as_slice()), fn_call, r_t, 32u32);
    }
    let pf_sink = CoreExecSink::Top { ret_ty, r_fv, post_tmpl };
    let pf_out = eval_core_block_exec(ctx, hir, core_out, meta.fid, fun, fun.entry, pf_epts.as_slice(), pf_eptys.as_slice(), &mut pf_env, &pf_sink, true, 64u32)?;
    let (mut def_val, mut def_ty) = (pf_out.val, ret_ty);
    let mut pi = pspecs.len();
    while pi > 0usize decreases pi {
        pi -= 1usize;
        def_ty = ctx.mk_forall_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_ty);
        def_val = ctx.mk_lam_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_val);
    }
    let dk = ctx.next_core_def_key;
    ctx.next_core_def_key += 1u32;
    let mut is_regular = !fun.spec.heads.entries.is_empty();
    if !is_regular && !ep.is_empty() {
        if (meta.item_id.index() as usize) < hir.items.len() {
            if let HirItemKind::Fn { open_scope, .. } = &hir.item(meta.item_id).kind {
                if *open_scope == crate::front::hir::OpenScope::Closed {
                    is_regular = true;
                }
            }
        }
    }
    if !is_regular && !ep.is_empty() {
        for bi in 0usize..fun.blocks.entries.len() {
            let blk = &fun.blocks.entries[bi].1;
            for ii in 0usize..blk.body.len() {
                if let Inst::Call(Callee::Direct(cf), _) = &blk.body[ii].0 {
                    if let Option::Some(cfi) = lookup_core_fun_idx(core_out, *cf) {
                        if !core_out.prog.funs.entries[cfi].1.spec.heads.entries.is_empty() {
                            is_regular = true;
                            break;
                        }
                    }
                }
            }
            if is_regular { break; }
        }
    }
    let def_hint = if is_regular { DefHints::Regular(1u32) } else { DefHints::Abbrev };
    ctx.record_def(meta.def_cic_name, Vec::new(), def_ty, def_val, def_hint);
    let _ = ctx.def_ret_by_cic.insert(meta.def_cic_name.index(), ret_ty);
    let mut ptys = Vec::<TermId>::with_capacity(pspecs.len());
    for i in 0usize..pspecs.len() { ptys.push(pspecs[i].ty); }
    let _ = ctx.defs.insert(dk, DefMeta { cic_name: meta.def_cic_name, param_tys: ptys, ret_ty, ty: def_ty, val: def_val, is_rec: false });
    let _ = ctx.def_by_path.insert(meta.full_name.clone(), meta.def_cic_name);
    if meta.full_name == meta.short_name && !ctx.def_by_path.contains_key(&meta.short_name) {
        let _ = ctx.def_by_path.insert(meta.short_name.clone(), meta.def_cic_name);
    }
    if ep.is_empty() { return Result::Ok(meta.def_cic_name); }
    let mut pf = pf_out.pf;
    let mut full_ty = ctx.subst_fvar(post_tmpl, r_fv, fn_call);
    if has_kernel_parts {
        let kg = ctx.subst_fvar(kernel_tmpl, r_fv, fn_call);
        let (fh_k, h_k) = ctx.fresh_fvar();
        if has_local_parts {
            pf = ctx.mk_app4(ctx.base.and_intro, full_ty, kg, pf, h_k);
            full_ty = ctx.mk_app2(ctx.base.and_c, full_ty, kg);
        }
        else {
            let (fu, _) = ctx.fresh_fvar();
            pf = ctx.arena.app(ctx.mk_lam_fv(ctx.base.nm_h, d, ctx.base.true_ty, fu, h_k), pf);
            full_ty = kg;
        }
        full_ty = ctx.mk_forall_fv(ctx.base.nm_h, d, kg, fh_k, full_ty);
        pf = ctx.mk_lam_fv(ctx.base.nm_h, d, kg, fh_k, pf);
    }
    let mut ri2 = req_binds.len();
    while ri2 > 0usize decreases ri2 {
        ri2 -= 1usize;
        full_ty = ctx.mk_forall_fv(ctx.base.nm_h, d, req_binds[ri2].1, req_binds[ri2].0, full_ty);
        pf = ctx.mk_lam_fv(ctx.base.nm_h, d, req_binds[ri2].1, req_binds[ri2].0, pf);
    }
    let mut pi2 = pbinds.len();
    while pi2 > 0usize decreases pi2 {
        pi2 -= 1usize;
        full_ty = ctx.mk_forall_fv(pbinds[pi2].0, d, pbinds[pi2].2, pbinds[pi2].1, full_ty);
        pf = ctx.mk_lam_fv(pbinds[pi2].0, d, pbinds[pi2].2, pbinds[pi2].1, pf);
    }
    if has_kernel_parts {
        let mut ki = ctx.kernel_fn_fvars.len();
        while ki > 0usize decreases ki {
            ki -= 1usize;
            if ctx.term_contains_fvar(full_ty, ctx.kernel_fn_fvars[ki].fvar) {
                let knm = ctx.arena.name_str(NameId::ANONYMOUS, ctx.kernel_fn_fvars[ki].name.as_str());
                full_ty = ctx.mk_forall_fv(knm, d, ctx.kernel_fn_fvars[ki].fn_ty, ctx.kernel_fn_fvars[ki].fvar, full_ty);
                pf = ctx.mk_lam_fv(knm, d, ctx.kernel_fn_fvars[ki].fn_ty, ctx.kernel_fn_fvars[ki].fvar, pf);
            }
        }
    }
    let ens_nm = ctx.arena.name_str(meta.def_cic_name, "ensures");
    ctx.record_thm(ens_nm, Vec::new(), full_ty, pf, false);
    if !has_kernel_parts {
        ctx.register_fn_ensures(FnEnsuresMeta { fn_cic: meta.def_cic_name, thm_name: ens_nm, thm_ty: full_ty, param_count: pbinds.len(), req_count: req_binds.len() });
    }
    Result::Ok(meta.def_cic_name)
}

/// Pass 2b (Pure-Core₀): Elaborates and strictly proves `ensures` for every monomorphic executable
/// `Core₀` function in `core_out.prog.funs` (ZERO `AstArena` reading!).
pub fn elaborate_core_exec_ensures_funs(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput) -> Result<(), SpecElabErr> with Alloc + div {
    for fi in 0usize..core_out.prog.funs.entries.len() {
        if let Option::Some(meta) = extract_core_fn_meta(ctx, hir, core_out, fi) {
            if meta.has_ensures { let _ = elaborate_core_fun_by_idx(ctx, hir, core_out, fi)?; }
        }
    }
    Result::Ok(())
}

/// On-demand Pure-Core₀ elaboration of a single executable function referenced by a `law` or `ghost fn`.
pub fn elaborate_core_exec_fn_by_name(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, full_name: &str, short_name: &str) -> Result<NameId, SpecElabErr> with Alloc + div {
    let (fn_s, sn_s) = (String::from_str(full_name), String::from_str(short_name));
    if let Option::Some(n) = ctx.def_by_path.get(&fn_s) { return Result::Ok(*n); }
    if let Option::Some(n) = ctx.def_by_path.get(&sn_s) { return Result::Ok(*n); }
    for fi in 0usize..core_out.prog.funs.entries.len() {
        if let Option::Some(meta) = extract_core_fn_meta(ctx, hir, core_out, fi) {
            if meta.full_name.as_str() == full_name || meta.short_name.as_str() == short_name {
                return elaborate_core_fun_by_idx(ctx, hir, core_out, fi);
            }
        }
    }
    let mut msg = String::from_str("executable fn not found in Core0: ");
    msg.push_str(full_name);
    Result::Err(SpecElabErr::UnsupportedExpr(msg))
}
