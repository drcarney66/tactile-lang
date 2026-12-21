//! Unified Pure-Core₀ Machine-Safety Verifier, Per-Site `NoTrap` `DeclHash` Producer, & Concrete
//! Core₀ Refuter (`compiler/model/core_safety.tl`).
//!
//! Single-machine `Core₀` verification:
//! - ZERO surface-AST readers (`AstArena` / `ExprKind` / `StmtKind`) and ZERO HIR expression walkers.
//! - Uses `compiler::model::shape::shape_function`, `compiler::model::dom::build_dom_tree` and
//!   `compiler::model::slice` directly over
//!   `FunArena<CoreDX>` from `elaborate_crate_to_core0`.
//! - Every safety proof emits a real closed CIC theorem into `SpecElabCtx` and records a unique
//!   per-`(FunId, SiteId)` `DeclHash` so `compiler::lower::notrap` removes a runtime trap check
//!   ONLY where that exact `(FunId, SiteId)` has a kernel-admitted `NoTrap` citation.

use crate::dom::build_dom_tree;
use crate::lean_contract::lean_const;
use crate::proof_diag::NO_OFFSET;
use crate::shape::{FunModelShape, RegionShape, shape_function};
use crate::slice::{
    ConjunctVarDeps, RegionVarTable, VarRef, collect_term_var_mask, slice_obligation_site,
};
use crate::spec_elab::{
    CtorFieldMeta, CtorMeta, DefMeta, FnEnsuresMeta, ProofState, SpecElabCtx, SpecElabErr,
    VarBind, KernelFnMeta,
};
use compiler::elab::core_build::{
    CORE_DEF_FORALL_EXT_BASE, CORE_GHOST_SNAPSHOT_BASE, CORE_QUANT_EXT_BASE,
    CoreElabOutput, CoreGhostCallArg, CoreMakeMeta, CorePointAssert, CoreQuantMeta, core_spec_assumable,
    core_spec_defined, core_spec_exactness, format_item_path_core, fun_id_for_hir_item,
    ty_enum_type_list, ty_is_type_list, ty_is_union_slot,
};
use compiler::elab::kernel_contract::{analyze_kernel_obligations, build_taint, mentions_taint};
use compiler::front::hir::{
    BuiltinAttrKind, ClauseKind, HirArena, HirAttrKind, HirItemId, HirItemKind, HirMode, HirTyId,
    HirType, IntKind,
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
use std::mem::replace;
use std::tools::blake3::Hasher as Blake3Hasher;
use compiler::model::model_proofs::{LinkedModel, MutModel, assert_marker};
use compiler::model::spec_range::guard_binder;
use term::arena::{BinderInfo, FVarId, NatLitData, TermArena, TermId, TermNode};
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
    /// Declarations whose `ensures` was assumed without proof (externs and the std base).
    pub trusted_contracts: usize,
    /// The first refusal, when the walk was asked to keep going past refusals.
    pub refusal: String,
    /// Its `SpecElabErr::notes`.
    pub refusal_notes: String,
}

impl Drop for CoreSafetyReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreSafetyReport { site_notrap_hashes, funs_checked: _, sites_proved: _, trusted_contracts: _, refusal, refusal_notes } = self;
        let _ = (site_notrap_hashes, refusal, refusal_notes);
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

/// Whether `name`, a spec call HIR did not bind to this crate, is `item` (`Owner::member`) of
/// `std` or `lang`: by a path into them, written bare, or `crate::Owner::member` (an imported
/// enum's constructors are named so). For the last two `pcc_cli` refuses a unit whose `use`s may
/// give `Owner` another meaning. A suffix match took `MySeq::empty` for `Seq::empty`.
fn names_std_item(name: &str, item: &str) -> bool with Alloc {
    if name == item { return true; }
    let mut local = String::from_str("crate::");
    local.push_str(item);
    if name == local.as_str() { return true; }
    if !(name.starts_with("std::") || name.starts_with("lang::")) { return false; }
    let mut tail = String::from_str("::");
    tail.push_str(item);
    name.ends_with(tail.as_str())
}

pub(crate) fn last_path_seg(s: &str) -> String with Alloc {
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
            SpecOp::WordOp(CoreOp::Not(w)) => {
                if args.len() < 1usize { return (CVal::Unknown, false); }
                let (v, wf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if wf { return (CVal::Unknown, true); }
                match v.as_u64() {
                    Option::Some(u) => (CVal::UInt((u ^ 0xffff_ffff_ffff_ffffu64) & width_max_u64(*w)), false),
                    Option::None => (CVal::Unknown, false),
                }
            }
            // A checked value that does not fit is where the machine would have trapped.
            SpecOp::WordOp(CoreOp::Narrow(Sg::U, _, Sg::U, w)) => {
                if args.len() < 1usize { return (CVal::Unknown, false); }
                let (v, wf) = eval_core_expr_concrete(&args[0usize], params, ret_val, ghost_f1, check_wf, next);
                if wf { return (CVal::Unknown, true); }
                match v.as_u64() {
                    Option::Some(u) => if u > width_max_u64(*w) {
                        (CVal::Unknown, check_wf)
                    } else {
                        (v, false)
                    },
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
            SpecOp::WordOp(CoreOp::Narrow(_, _, _, _)) => {
                if args.len() >= 1usize {
                    format_core_expr_with_names(core_out, fid, entry_blk, &args[0usize], out, next);
                }
            }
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
                    CoreOp::Not(w) => {
                        if args.len() >= 1usize {
                            if let Option::Some(u) = eval_opnd_cval(&args[0usize], cur_params.as_slice(), bres.as_slice()).as_u64() {
                                val = CVal::UInt((u ^ 0xffff_ffff_ffff_ffffu64) & width_max_u64(w));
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
            CoreTerm::Switch(scrut, cases, de) => {
                let sv = eval_opnd_cval(scrut, cur_params.as_slice(), bres.as_slice());
                let key = match sv.as_bool() {
                    Option::Some(b) => if b { 1u64 } else { 0u64 },
                    Option::None => match sv.as_u64() {
                        Option::Some(k) => k,
                        Option::None => return (0u8, Option::None),
                    },
                };
                let mut chosen = de;
                for ci in 0usize..cases.entries.len() {
                    if cases.entries[ci].0 == key { chosen = &cases.entries[ci].1; }
                }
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
///    `shl_limbs.overflow`), unless `allow_traps` treats every function as `trap`.
/// 3. Concrete `ensures` counterexamples (including erased `ghost` struct fields via
///    `core_out.ghost_field_exprs`, e.g. `bad_countdown_div.ensures`).
pub fn refute_core_prog(core_out: &CoreElabOutput, allow_traps: bool) -> Vec<CoreRefutation> with Alloc {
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
            if !allow_traps && !fun.spec.contract.rows.has_trap && trap_code > 0u8 {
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

            // 3. Evaluate `fun.spec.contract.post` (`ensures`) on concrete return values! `ensures`
            // reads the exit value of a `&mut` parameter, which this execution does not compute.
            if walk_mut_params(core_out, fid).len() > 0usize { continue; }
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
    /// `true_prop <-> val` (and `false_prop <-> !val`). Facts reconstructed at joins are only
    /// consequences of `val`, so they are never used as goals or under a negation.
    exact: bool,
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
    CoreBoolProp { val_term, has_true: ht, true_prop: tp, has_false: hf, false_prop: fp, exact: true }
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
    /// `Nat → List Nat`: the elements of a `Vec` value, named by a `push` or a specification.
    sym_contents_fn: Option<TermId>,
    /// Set while an extern contract is lowered: it keeps the handle-only reading of `view()`.
    contents_off: bool,
    /// Values of erased `let` snapshots (`CORE_GHOST_SNAPSHOT_BASE + n`) bound on this path.
    snaps: Vec<(u32, TermId)>,
    /// Aggregate terms built by specification lowering and their slot counts.
    makes: Vec<(TermId, u32)>,
    /// Values read from union payload slots, which have no one type.
    union_values: Vec<TermId>,
}

impl Drop for CoreEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreEnv { st, binds, elem_bounds, fields, bool_props, arr_lens, arr_elems, len_roots, const_eqs, sym_len_fn: _, sym_contents_fn: _, contents_off: _, snaps, makes, union_values } = self;
        let _ = (st, binds, elem_bounds, fields, bool_props, arr_lens, arr_elems, len_roots, const_eqs, snaps, makes, union_values);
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
            sym_contents_fn: Option::None,
            contents_off: false,
            snaps: Vec::new(),
            makes: Vec::new(),
            union_values: Vec::new(),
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
        let mut sns = Vec::<(u32, TermId)>::with_capacity(self.snaps.len());
        for i in 0usize..self.snaps.len() { sns.push(self.snaps[i]); }
        let mut mks = Vec::<(TermId, u32)>::with_capacity(self.makes.len());
        for i in 0usize..self.makes.len() { mks.push(self.makes[i]); }
        let mut uvs = Vec::<TermId>::with_capacity(self.union_values.len());
        for i in 0usize..self.union_values.len() { uvs.push(self.union_values[i]); }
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
            sym_contents_fn: self.sym_contents_fn,
            contents_off: self.contents_off,
            snaps: sns,
            makes: mks,
            union_values: uvs,
        }
    }

    /// The facts of type `ty` about `t`, a term of kind `kind`.
    fn assume_type_facts(&mut self, ctx: &mut SpecElabCtx, fun: &FunArena<CoreDX>, t: TermId, kind: u32, ty: TyIx) with Alloc + div {
        match fun.spec.types.get(ty.index() as usize) {
            Option::Some(TyShape::Word(w)) => if kind == CS_NAT { self.assume_word_range(ctx, t, *w); },
            Option::Some(TyShape::Slice(el)) => if kind == CS_LIST {
                self.assume_list_meta(ctx, t, core_ty_word(fun, *el), Option::None);
            },
            Option::Some(TyShape::Arr(el, n)) => if kind == CS_LIST {
                self.assume_list_meta(ctx, t, core_ty_word(fun, *el), Option::Some(*n));
            },
            _ => {}
        }
    }

    fn is_union_value(&self, t: TermId) -> bool {
        for i in 0usize..self.union_values.len() {
            if self.union_values[i] == t { return true; }
        }
        false
    }

    /// An unknown for union slot `i` of `ty`, of the kind of the slot's own type and with no facts.
    fn fresh_union_value(&mut self, ctx: &mut SpecElabCtx, fun: &FunArena<CoreDX>, ty: TyIx, i: u32) -> TermId with Alloc + div {
        let slot = match fun.spec.types.get(ty.index() as usize) {
            Option::Some(TyShape::Agg(fs)) => match fs.get(i as usize) {
                Option::Some(f) => *f,
                Option::None => ty,
            },
            _ => ty,
        };
        let kind = core_ty_kind(fun, slot);
        let vty = if kind == CS_LIST {
            ctx.ensure_list_helpers();
            ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty)
        } else if kind == CS_BOOL {
            ctx.base.bool_ty
        } else {
            ctx.base.nat_ty
        };
        let v = self.fresh_var(ctx, vty);
        self.union_values.push(v);
        v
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
        let (h, _) = ctx.unfold_app_head(t);
        h == ctx.helpers.list_snoc_def || self.is_contents_head(h)
    }

    fn is_contents_head(&self, h: TermId) -> bool {
        match self.sym_contents_fn {
            Option::Some(f) => h == f,
            Option::None => false,
        }
    }

    /// The elements of the `Vec` value `value`: an unknown list, one per value. A mutation makes a
    /// new handle, so what is known about a list stays with the value it was said of.
    fn contents_term(&mut self, ctx: &mut SpecElabCtx, value: TermId) -> TermId with Alloc {
        let f = match self.sym_contents_fn {
            Option::Some(f) => f,
            Option::None => {
                ctx.ensure_list_helpers();
                let fn_ty = ctx.mk_arrow(ctx.base.nat_ty, ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty));
                let f = self.fresh_var(ctx, fn_ty);
                self.sym_contents_fn = Option::Some(f);
                f
            }
        };
        ctx.arena.app(f, value)
    }

    /// Whether `t` reads an element of some value's contents.
    fn is_contents_elem(&self, ctx: &mut SpecElabCtx, t: TermId) -> bool with Alloc {
        let (h, a) = ctx.unfold_app_head(t);
        if h != ctx.helpers.list_get_def || a.len() != 4usize { return false; }
        let (lh, _) = ctx.unfold_app_head(a[1usize]);
        self.is_contents_head(lh)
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

    /// Assumes `new_t` holds the elements of `old_t` and then `x`: what `Vec::push(x)` does. Only
    /// for elements that are `Nat` here (words and aggregate handles).
    fn assume_push_contents(&mut self, ctx: &mut SpecElabCtx, tf: &FunArena<CoreDX>, new_t: TermId, old_t: TermId, x: TermId, x_ty: TyIx) with Alloc + div {
        if cs_term_kind(ctx, self, x) != CS_NAT { return; }
        let old_l = self.list_len_term(ctx, old_t);
        let new_l = self.list_len_term(ctx, new_t);
        let new_c = self.contents_term(ctx, new_t);
        let old_c = self.contents_term(ctx, old_t);
        let lt = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
        let snoc = ctx.mk_app3(ctx.helpers.list_snoc_def, ctx.base.nat_ty, old_c, x);
        let _ = self.assume_prop(ctx, ctx.mk_eq(lt, new_c, snoc));
        // `x` is element `len(old)`, also named `len(new) - 1` as a specification writes it (in
        // `Nat`, or wrapping in 64 bits). Stated as `==` is lowered, so a goal matches it.
        let one = ctx.arena.nat_lit(1u64);
        let m = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(64u64));
        let wrapped = ctx.mk_wrap_sub(new_l, one, m);
        let last = ctx.mk_app2(ctx.base.nat_sub, new_l, one);
        let at = Vec::from([old_l, wrapped, last]);
        let xty: Option<TyIx> = if ctx.try_nat_lit(x).is_some() { Option::None } else { Option::Some(x_ty) };
        for i in 0usize..at.len() {
            let e = ctx.mk_app4(ctx.helpers.list_get_def, ctx.base.nat_ty, new_c, at[i], ctx.arena.nat_lit(0u64));
            let qb = Vec::<(u32, TermId, TermId)>::new();
            if let Option::Some(p) = cs_eq_terms(ctx, tf, self, &qb, e, Option::None, x, xty, 8u32) {
                let _ = self.assume_prop(ctx, p);
            }
        }
    }

    /// Assumes `len(new_t) == len(old_t) + 1`: `new_t` is `old_t` after a `Vec::push`.
    fn assume_push_len(&mut self, ctx: &mut SpecElabCtx, new_t: TermId, old_t: TermId) with Alloc + div {
        let old_l = self.list_len_term(ctx, old_t);
        let new_l = self.list_len_term(ctx, new_t);
        let succ = ctx.mk_app2(ctx.base.nat_add, old_l, ctx.arena.nat_lit(1u64));
        let _ = self.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, new_l, succ));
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
            let listed = ty_enum_type_list(fun.spec.types.as_slice(), ty).is_some();
            let nf = if listed { fs.len() - 1usize } else { fs.len() };
            if nf <= 8usize {
                for fi in 0usize..nf {
                    if ty_is_union_slot(fun.spec.types.as_slice(), ty, fi) { continue; }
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
        let slot = match fun.spec.types.get(base_ty.index() as usize) {
            Option::Some(TyShape::Agg(fs)) => match fs.get(fidx as usize) {
                Option::Some(ft) => *ft,
                Option::None => out_ty,
            },
            _ => out_ty,
        };
        // A payload slot shared by enum variants of different types has one variant's type (or is
        // typed `u64`); the reader knows its variant, so its range and kind come from `out_ty`.
        let union = ty_is_union_slot(fun.spec.types.as_slice(), base_ty, fidx as usize);
        let shared = union || (slot != out_ty && core_ty_word(fun, slot) == Option::Some(W::W64));
        let narrow: Option<W> = if shared { core_ty_word(fun, out_ty) } else { Option::None };
        let as_bool = shared && match fun.spec.types.get(out_ty.index() as usize) {
            Option::Some(TyShape::Bool) => true,
            _ => false,
        };
        if let Option::Some((vt, _)) = self.lookup_field(base_t, fidx) {
            let kind = cs_term_kind(ctx, self, vt);
            // Another variant's value in a union slot may be a term of another kind.
            let fits = if union {
                let want = core_ty_kind(fun, out_ty);
                if want == CS_NAT { kind != CS_LIST && kind != CS_BOOL } else { kind == want }
            } else {
                !as_bool || kind == CS_BOOL
            };
            if fits {
                if let Option::Some(w) = narrow {
                    if kind == CS_NAT { self.assume_word_range(ctx, vt, w); }
                }
                // A specification may have seen this value first, with no type: the reader has one.
                if self.is_union_value(vt) { self.assume_type_facts(ctx, fun, vt, kind, out_ty); }
                return vt;
            }
        }
        let fty = if narrow.is_some() || as_bool || union { out_ty } else { slot };
        let ft = self.fresh_for_core_ty(ctx, fun, fty);
        self.fields.push(CoreFieldVal { base_term: base_t, field_idx: fidx, val_term: ft, val_ty: fty });
        ft
    }
}

/// The kind of term `fresh_for_core_ty` makes for a value of type `ty`.
fn core_ty_kind(fun: &FunArena<CoreDX>, ty: TyIx) -> u32 {
    match fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Slice(_)) | Option::Some(TyShape::Arr(_, _)) => CS_LIST,
        Option::Some(TyShape::Bool) => CS_BOOL,
        _ => CS_NAT,
    }
}

/// The type a spec read of field `i` of `ty` may assume: none for a union slot, unless the slot's
/// own type is `u64`, which says nothing more than that a word is there.
fn cs_field_ty(tf: &FunArena<CoreDX>, ty: Option<TyIx>, i: u32) -> Option<TyIx> {
    let Option::Some(x) = ty else { return Option::None; };
    let types = tf.spec.types.as_slice();
    match tf.spec.types.get(x.index() as usize) {
        Option::Some(TyShape::Agg(fs)) => match fs.get(i as usize) {
            Option::Some(f) => {
                if ty_is_type_list(types, *f)
                    || (ty_is_union_slot(types, x, i as usize) && core_ty_word(tf, *f) != Option::Some(W::W64))
                {
                    Option::None
                } else {
                    Option::Some(*f)
                }
            }
            Option::None => Option::None,
        },
        _ => Option::None,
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
            Option::Some(ctx.mk_wrap_sub(a, b, m))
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

// ---- Specification lowering over Core₀ -------------------------------------------------------------
//
// Specification values: words, chars, pointers and aggregate handles are `Nat`, `bool` is `Bool`,
// arrays and slices are `List Nat`. An expression with no faithful encoding lowers to `None`:
// obligations then fail closed and assumptions are dropped.

const CS_NAT: u32 = 0u32;
const CS_BOOL: u32 = 1u32;
const CS_LIST: u32 = 2u32;
const CS_UNIT: u32 = 3u32;
const CS_PROP: u32 = 4u32;
const CS_OTHER: u32 = 5u32;

/// What the operands of a `CoreExpr` stand for at one program point, with their types in the type
/// table of the function the expression belongs to.
struct CsVals {
    p: Vec<TermId>,
    p_tys: Vec<TyIx>,
    old: Vec<TermId>,
    old_tys: Vec<TyIx>,
    gh: Vec<TermId>,
    result: Vec<TermId>,
    result_tys: Vec<TyIx>,
    res: Vec<TermId>,
    res_tys: Vec<TyIx>,
}

impl Drop for CsVals {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CsVals { p, p_tys, old, old_tys, gh, result, result_tys, res, res_tys } = self;
        let _ = (p, p_tys, old, old_tys, gh, result, result_tys, res, res_tys);
    }
}

impl CsVals {
    fn new() -> CsVals {
        CsVals {
            p: Vec::new(),
            p_tys: Vec::new(),
            old: Vec::new(),
            old_tys: Vec::new(),
            gh: Vec::new(),
            result: Vec::new(),
            result_tys: Vec::new(),
            res: Vec::new(),
            res_tys: Vec::new(),
        }
    }
}

fn cs_copy_terms(src: &[TermId]) -> Vec<TermId> with Alloc {
    let mut v = Vec::<TermId>::with_capacity(src.len());
    for i in 0usize..src.len() { v.push(src[i]); }
    v
}

fn cs_copy_tys(src: &[TyIx]) -> Vec<TyIx> with Alloc {
    let mut v = Vec::<TyIx>::with_capacity(src.len());
    for i in 0usize..src.len() { v.push(src[i]); }
    v
}

fn cs_type_kind(ctx: &SpecElabCtx, ty: TermId) -> u32 with Alloc {
    if ty == ctx.base.nat_ty { return CS_NAT; }
    if ty == ctx.base.bool_ty { return CS_BOOL; }
    if ty == ctx.base.unit_ty { return CS_UNIT; }
    if ty == ctx.base.prop_ty { return CS_PROP; }
    let (h, a) = ctx.unfold_app_head(ty);
    if h == ctx.base.list_0 && a.len() == 1usize { return CS_LIST; }
    CS_OTHER
}

fn cs_term_kind(ctx: &mut SpecElabCtx, env: &CoreEnv, t: TermId) -> u32 with Alloc {
    if t == ctx.base.bool_true || t == ctx.base.bool_false { return CS_BOOL; }
    if t == ctx.base.unit_val { return CS_UNIT; }
    if ctx.try_nat_lit(t).is_some() { return CS_NAT; }
    if let TermNode::FVar(fv) = ctx.arena.term_node(t) {
        let mut i = env.binds.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if env.binds[i].fv == fv { return cs_type_kind(ctx, env.binds[i].ty); }
        }
        let mut j = env.st.vars.len();
        while j > 0usize decreases j {
            j -= 1usize;
            if env.st.vars[j].fvar == fv { return cs_type_kind(ctx, env.st.vars[j].ty); }
        }
        return CS_OTHER;
    }
    let (h, a) = ctx.unfold_app_head(t);
    if h == ctx.base.nat_add || h == ctx.base.nat_sub || h == ctx.base.nat_mul || h == ctx.base.nat_div
        || h == ctx.base.nat_mod || h == ctx.base.nat_pow || h == ctx.base.nat_succ
    {
        return CS_NAT;
    }
    if h == ctx.base.nat_ble || h == ctx.base.nat_beq || h == ctx.base.bool_and || h == ctx.base.bool_or
        || h == ctx.base.bool_not || h == ctx.base.decidable_decide
    {
        return CS_BOOL;
    }
    if h == ctx.helpers.list_len_def { return CS_NAT; }
    if (h == ctx.helpers.list_get_def || h == ctx.base.ite_1) && a.len() >= 1usize {
        return cs_type_kind(ctx, a[0usize]);
    }
    if h == ctx.base.list_nil_0 || h == ctx.base.list_cons_0 || h == ctx.base.list_append_0 || h == ctx.helpers.list_snoc_def {
        return CS_LIST;
    }
    if let TermNode::Const { name, .. } = ctx.arena.term_node(h) {
        if let Option::Some(rt) = ctx.def_ret_by_cic.get(&name.index()) {
            let rty = *rt;
            return cs_type_kind(ctx, rty);
        }
        return CS_OTHER;
    }
    if env.is_contents_head(h) { return CS_LIST; }
    // Only the symbolic length and contents functions are applied as variables.
    if let TermNode::FVar(_) = ctx.arena.term_node(h) { return CS_NAT; }
    CS_OTHER
}

/// Type of spec expression `e` in `tf`, when it names a typed value.
fn cs_expr_ty(tf: &FunArena<CoreDX>, vals: &CsVals, e: &CoreExpr, fuel: u32) -> Option<TyIx>
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    match e {
        CoreExpr::Val(CoreOpnd::Param(k)) => {
            let ki = *k as usize;
            if ki < vals.p_tys.len() { Option::Some(vals.p_tys[ki]) } else { Option::None }
        }
        CoreExpr::Val(CoreOpnd::Res(r)) => {
            let ri = *r as usize;
            if ri < vals.res_tys.len() { Option::Some(vals.res_tys[ri]) } else { Option::None }
        }
        CoreExpr::Old(k) => {
            let ki = *k as usize;
            if ki < vals.old_tys.len() { Option::Some(vals.old_tys[ki]) } else { Option::None }
        }
        CoreExpr::Result(k) => {
            let ki = *k as usize;
            if ki < vals.result_tys.len() { Option::Some(vals.result_tys[ki]) } else { Option::None }
        }
        CoreExpr::Op(op, args) => match op {
            SpecOp::WordOp(CoreOp::Get(i)) => {
                if args.len() < 1usize { return Option::None; }
                let Option::Some(bt) = cs_expr_ty(tf, vals, &args[0usize], next) else { return Option::None; };
                cs_field_ty(tf, Option::Some(bt), *i)
            }
            SpecOp::WordOp(CoreOp::Index) => {
                if args.len() < 1usize { return Option::None; }
                let Option::Some(at) = cs_expr_ty(tf, vals, &args[0usize], next) else { return Option::None; };
                match tf.spec.types.get(at.index() as usize) {
                    Option::Some(TyShape::Arr(el, _)) => Option::Some(*el),
                    Option::Some(TyShape::Slice(el)) => Option::Some(*el),
                    _ => Option::None,
                }
            }
            SpecOp::WordOp(CoreOp::Select) => {
                if args.len() < 3usize { return Option::None; }
                match cs_expr_ty(tf, vals, &args[1usize], next) {
                    Option::Some(t) => Option::Some(t),
                    Option::None => cs_expr_ty(tf, vals, &args[2usize], next),
                }
            }
            _ => Option::None,
        },
        _ => Option::None,
    }
}

/// Term of spec slot `k`: parameter (`< 1000`), ghost parameter (`1000 + g`), quantifier binder
/// (`2000..3000`), or ghost snapshot (`>= 3000`).
fn cs_slot(env: &CoreEnv, vals: &CsVals, qb: &Vec<(u32, TermId, TermId)>, k: u32) -> Option<TermId> {
    if k >= CORE_GHOST_SNAPSHOT_BASE {
        let mut i = env.snaps.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if env.snaps[i].0 == k { return Option::Some(env.snaps[i].1); }
        }
        return Option::None;
    }
    if k >= 2000u32 {
        let mut i = qb.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if qb[i].0 == k { return Option::Some(qb[i].1); }
        }
        return Option::None;
    }
    if k >= 1000u32 {
        let g = (k - 1000u32) as usize;
        if g < vals.gh.len() { return Option::Some(vals.gh[g]); }
        return Option::None;
    }
    let ki = k as usize;
    if ki < vals.p.len() { Option::Some(vals.p[ki]) } else { Option::None }
}

fn cs_mentions_binder(ctx: &SpecElabCtx, qb: &Vec<(u32, TermId, TermId)>, t: TermId) -> bool {
    for i in 0usize..qb.len() {
        if let TermNode::FVar(fv) = ctx.arena.term_node(qb[i].1) {
            if ctx.term_contains_fvar(t, fv) { return true; }
        }
    }
    false
}

fn cs_make_slots(env: &CoreEnv, t: TermId) -> Option<u32> {
    let mut i = env.makes.len();
    while i > 0usize decreases i {
        i -= 1usize;
        if env.makes[i].0 == t { return Option::Some(env.makes[i].1); }
    }
    Option::None
}

/// A fresh aggregate whose fields are `parts`: the value of a tuple, struct, or variant literal.
/// A literal depending on a quantifier binder has no encoding (the handle would be a constant).
fn cs_make(
    ctx: &mut SpecElabCtx,
    env: &mut CoreEnv,
    qb: &Vec<(u32, TermId, TermId)>,
    parts: &Vec<(TermId, TyIx)>,
) -> Option<TermId> with Alloc + div {
    for i in 0usize..parts.len() {
        if cs_mentions_binder(ctx, qb, parts[i].0) { return Option::None; }
    }
    let t = env.fresh_var(ctx, ctx.base.nat_ty);
    for i in 0usize..parts.len() {
        env.fields.push(CoreFieldVal { base_term: t, field_idx: u32::truncate(i), val_term: parts[i].0, val_ty: parts[i].1 });
    }
    env.makes.push((t, u32::truncate(parts.len())));
    Option::Some(t)
}

/// Whether `e` is a one-word handle, as a `Vec` value is in Core₀.
fn cs_is_handle(tf: &FunArena<CoreDX>, vals: &CsVals, e: &CoreExpr) -> bool with Alloc + div {
    let Option::Some(t) = cs_expr_ty(tf, vals, e, 32u32) else { return false; };
    match tf.spec.types.get(t.index() as usize) {
        Option::Some(TyShape::Word(W::W64)) => true,
        _ => false,
    }
}

fn cs_is_agg(ctx: &SpecElabCtx, tf: &FunArena<CoreDX>, env: &CoreEnv, t: TermId, ty: Option<TyIx>) -> bool {
    if t == ctx.base.unit_val || t == ctx.base.bool_true || t == ctx.base.bool_false { return false; }
    if ctx.try_nat_lit(t).is_some() { return false; }
    if cs_make_slots(env, t).is_some() { return true; }
    if let Option::Some(x) = ty {
        if let Option::Some(TyShape::Agg(_)) = tf.spec.types.get(x.index() as usize) { return true; }
    }
    false
}

/// Field `i` of aggregate `t` (of type `ty` in `tf`) and the field's type. Types recorded with a
/// field may come from another function's table, so the type is always derived from `ty`.
fn cs_field(
    ctx: &mut SpecElabCtx,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    qb: &Vec<(u32, TermId, TermId)>,
    t: TermId,
    ty: Option<TyIx>,
    i: u32,
) -> Option<(TermId, Option<TyIx>)> with Alloc + div {
    let union = match ty {
        Option::Some(x) => ty_is_union_slot(tf.spec.types.as_slice(), x, i as usize),
        Option::None => false,
    };
    if let Option::Some((ft, _)) = env.lookup_field(t, i) {
        if union { env.union_values.push(ft); }
        return Option::Some((ft, cs_field_ty(tf, ty, i)));
    }
    // A lazily created field of a binder-dependent value would be a constant.
    if cs_mentions_binder(ctx, qb, t) { return Option::None; }
    // An element read out of a value's contents or a union slot has no core type. Its field is an
    // unknown of its own, memoized so that every reading of it agrees.
    if ty.is_none() && (env.is_contents_elem(ctx, t) || env.is_union_value(t)) {
        let v = env.fresh_var(ctx, ctx.base.nat_ty);
        env.fields.push(CoreFieldVal { base_term: t, field_idx: i, val_term: v, val_ty: TyIx::new(0u32) });
        if env.is_union_value(t) { env.union_values.push(v); }
        return Option::Some((v, Option::None));
    }
    let Option::Some(x) = ty else { return Option::None; };
    if union && cs_field_ty(tf, ty, i).is_none() {
        let v = env.fresh_union_value(ctx, tf, x, i);
        env.fields.push(CoreFieldVal { base_term: t, field_idx: i, val_term: v, val_ty: TyIx::new(0u32) });
        return Option::Some((v, Option::None));
    }
    let Option::Some(fty) = cs_field_ty(tf, ty, i) else {
        // A struct declared in another file has no layout here: every reading of one field of
        // one of its values is one unknown, as an executable read is.
        match tf.spec.types.get(x.index() as usize) {
            Option::Some(TyShape::Unit) | Option::Some(TyShape::Word(_)) => {}
            _ => return Option::None,
        }
        let TermNode::FVar(_) = ctx.arena.term_node(t) else { return Option::None; };
        let v = env.fresh_var(ctx, ctx.base.nat_ty);
        env.fields.push(CoreFieldVal { base_term: t, field_idx: i, val_term: v, val_ty: TyIx::new(0u32) });
        if env.is_union_value(t) { env.union_values.push(v); }
        return Option::Some((v, Option::None));
    };
    let ft = env.get_or_fresh_field(ctx, tf, t, x, i, fty);
    if union { env.union_values.push(ft); }
    Option::Some((ft, Option::Some(fty)))
}

/// `a == b` as a proposition: field-wise for aggregates (discriminant and the slots of the literal
/// side), otherwise CIC equality at the common kind.
fn cs_eq_terms(
    ctx: &mut SpecElabCtx,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    qb: &Vec<(u32, TermId, TermId)>,
    a: TermId,
    aty: Option<TyIx>,
    b: TermId,
    bty: Option<TyIx>,
    depth: u32,
) -> Option<TermId> with Alloc + div
    decreases depth
{
    if depth == 0u32 { return Option::None; }
    // An element read out of a value's contents or a union slot has no core type: compare it at the
    // other side's.
    let aty = if aty.is_none() && (env.is_contents_elem(ctx, a) || env.is_union_value(a)) { bty } else { aty };
    let bty = if bty.is_none() && (env.is_contents_elem(ctx, b) || env.is_union_value(b)) { aty } else { bty };
    let ka = cs_term_kind(ctx, env, a);
    if a == b {
        if ka == CS_NAT { return Option::Some(ctx.mk_eq(ctx.base.nat_ty, a, a)); }
        if ka == CS_BOOL { return Option::Some(ctx.mk_eq(ctx.base.bool_ty, a, a)); }
    }
    if cs_is_agg(ctx, tf, env, a, aty) || cs_is_agg(ctx, tf, env, b, bty) {
        let n: u32 = match (cs_make_slots(env, a), cs_make_slots(env, b)) {
            (Option::Some(x), Option::Some(y)) => if x < y { x } else { y },
            (Option::Some(x), Option::None) => x,
            (Option::None, Option::Some(y)) => y,
            (Option::None, Option::None) => {
                let t = match aty { Option::Some(x) => Option::Some(x), Option::None => bty };
                let Option::Some(x) = t else { return Option::None; };
                match tf.spec.types.get(x.index() as usize) {
                    Option::Some(TyShape::Agg(fs)) => {
                        let listed = ty_enum_type_list(tf.spec.types.as_slice(), x).is_some();
                        u32::truncate(if listed { fs.len() - 1usize } else { fs.len() })
                    }
                    _ => return Option::None,
                }
            }
        };
        let mut acc: Option<TermId> = Option::None;
        for i in 0u32..n {
            let Option::Some((af, afty)) = cs_field(ctx, tf, env, qb, a, aty, i) else { return Option::None; };
            let Option::Some((bf, bfty)) = cs_field(ctx, tf, env, qb, b, bty, i) else { return Option::None; };
            let Option::Some(p) = cs_eq_terms(ctx, tf, env, qb, af, afty, bf, bfty, depth - 1u32) else { return Option::None; };
            acc = match acc {
                Option::None => Option::Some(p),
                Option::Some(q) => Option::Some(ctx.mk_app2(ctx.base.and_c, q, p)),
            };
        }
        return match acc {
            Option::Some(p) => Option::Some(p),
            Option::None => Option::Some(ctx.base.true_ty),
        };
    }
    let kb = cs_term_kind(ctx, env, b);
    // A `Vec` value compared with a list stands for its contents.
    let (a, ka) = if !env.contents_off && ka == CS_NAT && kb == CS_LIST && ctx.try_nat_lit(a).is_none() {
        (env.contents_term(ctx, a), CS_LIST)
    } else {
        (a, ka)
    };
    let (b, kb) = if !env.contents_off && kb == CS_NAT && ka == CS_LIST && ctx.try_nat_lit(b).is_none() {
        (env.contents_term(ctx, b), CS_LIST)
    } else {
        (b, kb)
    };
    if ka != kb { return Option::None; }
    if ka == CS_NAT { return Option::Some(ctx.mk_eq(ctx.base.nat_ty, a, b)); }
    if ka == CS_BOOL { return Option::Some(ctx.mk_eq(ctx.base.bool_ty, a, b)); }
    if ka == CS_UNIT { return Option::Some(ctx.base.true_ty); }
    if ka == CS_LIST {
        ctx.ensure_list_helpers();
        let lt = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
        return Option::Some(ctx.mk_eq(lt, a, b));
    }
    Option::None
}

/// A `bool` (or `Prop`) valued term as a proposition: its defining comparison when known exactly.
fn cs_bool_prop(ctx: &mut SpecElabCtx, env: &CoreEnv, t: TermId) -> Option<TermId> with Alloc {
    if t == ctx.base.bool_true { return Option::Some(ctx.base.true_ty); }
    if t == ctx.base.bool_false { return Option::Some(ctx.base.false_ty); }
    if let Option::Some(bp) = env.lookup_bool_prop(t) {
        if bp.exact && bp.has_true { return Option::Some(bp.true_prop); }
    }
    let k = cs_term_kind(ctx, env, t);
    if k == CS_BOOL { return Option::Some(ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true)); }
    if k == CS_PROP { return Option::Some(t); }
    Option::None
}

/// Value of specification expression `e` as a CIC term.
fn cs_val(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    e: &CoreExpr,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    match e {
        CoreExpr::Val(o) => match o {
            CoreOpnd::Lit(v) => match v {
                Val::Word(_, n) => Option::Some(ctx.arena.nat_lit(*n)),
                Val::Ptr(n) => Option::Some(ctx.arena.nat_lit(*n)),
                Val::Bool(b) => Option::Some(if *b { ctx.base.bool_true } else { ctx.base.bool_false }),
                Val::Unit => Option::Some(ctx.base.unit_val),
                _ => Option::None,
            },
            CoreOpnd::Param(k) => cs_slot(env, vals, qb, *k),
            CoreOpnd::Res(r) => {
                let ri = *r as usize;
                if ri < vals.res.len() { Option::Some(vals.res[ri]) } else { Option::None }
            }
        },
        CoreExpr::Old(k) => {
            let ks = *k;
            if ks >= 1000u32 && ks < 2000u32 {
                cs_slot(env, vals, qb, ks)
            } else if (ks as usize) < vals.old.len() {
                Option::Some(vals.old[ks as usize])
            } else {
                Option::None
            }
        }
        CoreExpr::Result(k) => {
            let ki = *k as usize;
            if ki < vals.result.len() { Option::Some(vals.result[ki]) } else { Option::None }
        }
        CoreExpr::Call(ext, args) => cs_call(ctx, hir, core_out, tf, env, vals, qb, ext.raw(), args, xt, next),
        CoreExpr::Op(op, args) => cs_op_val(ctx, hir, core_out, tf, env, vals, qb, *op, args, xt, next),
    }
}

fn cs_val_of_kind(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    e: &CoreExpr,
    kind: u32,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let v = cs_val(ctx, hir, core_out, tf, env, vals, qb, e, xt, fuel - 1u32)?;
    if cs_term_kind(ctx, env, v) != kind { return Option::None; }
    Option::Some(v)
}

/// `a == b` over specification expressions.
fn cs_eq_exprs(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    a: &CoreExpr,
    b: &CoreExpr,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    let at = cs_val(ctx, hir, core_out, tf, env, vals, qb, a, xt, next)?;
    let bt = cs_val(ctx, hir, core_out, tf, env, vals, qb, b, xt, next)?;
    let aty = cs_expr_ty(tf, vals, a, 32u32);
    let bty = cs_expr_ty(tf, vals, b, 32u32);
    cs_eq_terms(ctx, tf, env, qb, at, aty, bt, bty, 8u32)
}

fn cs_op_val(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    op: SpecOp,
    args: &Vec<CoreExpr>,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    match op {
        SpecOp::And | SpecOp::Or | SpecOp::Implies | SpecOp::Iff => {
            if args.len() < 2usize { return Option::None; }
            let a = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_BOOL, xt, next)?;
            let b = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_BOOL, xt, next)?;
            match op {
                SpecOp::And => Option::Some(ctx.mk_app2(ctx.base.bool_and, a, b)),
                SpecOp::Or => Option::Some(ctx.mk_app2(ctx.base.bool_or, a, b)),
                SpecOp::Implies => Option::Some(ctx.mk_app2(ctx.base.bool_or, ctx.arena.app(ctx.base.bool_not, a), b)),
                _ => {
                    let na = ctx.arena.app(ctx.base.bool_not, a);
                    let nb = ctx.arena.app(ctx.base.bool_not, b);
                    let both = ctx.mk_app2(ctx.base.bool_and, a, b);
                    Option::Some(ctx.mk_app2(ctx.base.bool_or, both, ctx.mk_app2(ctx.base.bool_and, na, nb)))
                }
            }
        }
        SpecOp::Not => {
            if args.len() < 1usize { return Option::None; }
            let a = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_BOOL, xt, next)?;
            Option::Some(ctx.arena.app(ctx.base.bool_not, a))
        }
        SpecOp::Eq | SpecOp::Ne => {
            if args.len() < 2usize { return Option::None; }
            let v = cs_bool_eq_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], &args[1usize], xt, next)?;
            Option::Some(if op == SpecOp::Eq { v } else { ctx.arena.app(ctx.base.bool_not, v) })
        }
        SpecOp::Lt | SpecOp::Le => {
            if args.len() < 2usize { return Option::None; }
            let a = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
            let b = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_NAT, xt, next)?;
            apply_core_bin_spec_op(ctx, op, a, b, false)
        }
        SpecOp::WordOp(CoreOp::Cmp(rel, Sg::U, _)) => {
            if args.len() < 2usize { return Option::None; }
            match rel {
                CmpRel::Lt | CmpRel::Le => {
                    let a = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
                    let b = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_NAT, xt, next)?;
                    let sop = if rel == CmpRel::Lt { SpecOp::Lt } else { SpecOp::Le };
                    apply_core_bin_spec_op(ctx, sop, a, b, false)
                }
                CmpRel::Eq => cs_bool_eq_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], &args[1usize], xt, next),
                CmpRel::Ne => {
                    let v = cs_bool_eq_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], &args[1usize], xt, next)?;
                    Option::Some(ctx.arena.app(ctx.base.bool_not, v))
                }
            }
        }
        SpecOp::IntAdd | SpecOp::IntSub | SpecOp::IntMul | SpecOp::IntTDiv | SpecOp::IntTMod | SpecOp::IntEDiv
        | SpecOp::IntEMod | SpecOp::WordOp(CoreOp::Wrap(_, _, _)) => {
            if args.len() < 2usize { return Option::None; }
            let a = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
            let b = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_NAT, xt, next)?;
            apply_core_bin_spec_op(ctx, op, a, b, false)
        }
        SpecOp::WordOp(CoreOp::Len) => {
            if args.len() < 1usize { return Option::None; }
            let bt = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
            let k = cs_term_kind(ctx, env, bt);
            if k == CS_BOOL || k == CS_PROP { return Option::None; }
            Option::Some(env.list_len_term(ctx, bt))
        }
        SpecOp::WordOp(CoreOp::Index) => {
            if args.len() < 2usize { return Option::None; }
            let mut bt = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
            let kind = cs_term_kind(ctx, env, bt);
            // An element of a `Vec` value is read from its contents.
            if kind == CS_NAT && !env.contents_off && cs_is_handle(tf, vals, &args[0usize]) {
                bt = env.contents_term(ctx, bt);
            } else if kind != CS_LIST {
                return Option::None;
            }
            let it = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_NAT, xt, next)?;
            // An element the walk knows (an array or string literal), at a literal index.
            if let Option::Some(k) = ctx.try_nat_lit(it) {
                let mut i = env.arr_elems.len();
                while i > 0usize decreases i {
                    i -= 1usize;
                    if env.arr_elems[i].0 == bt && env.arr_elems[i].1 == k { return Option::Some(env.arr_elems[i].2); }
                }
            }
            ctx.ensure_list_helpers();
            Option::Some(ctx.mk_app4(ctx.helpers.list_get_def, ctx.base.nat_ty, bt, it, ctx.arena.nat_lit(0u64)))
        }
        SpecOp::WordOp(CoreOp::Get(i)) => {
            if args.len() < 1usize { return Option::None; }
            let bt = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
            let bty = cs_expr_ty(tf, vals, &args[0usize], 32u32);
            match cs_field(ctx, tf, env, qb, bt, bty, i) {
                Option::Some((ft, _)) => Option::Some(ft),
                Option::None => Option::None,
            }
        }
        SpecOp::WordOp(CoreOp::Tag) => {
            if args.len() < 1usize { return Option::None; }
            let bt = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
            let bty = cs_expr_ty(tf, vals, &args[0usize], 32u32);
            match cs_field(ctx, tf, env, qb, bt, bty, 0u32) {
                Option::Some((ft, _)) => Option::Some(ft),
                Option::None => Option::None,
            }
        }
        SpecOp::WordOp(CoreOp::Not(w)) => {
            if args.len() < 1usize { return Option::None; }
            let av = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
            Option::Some(core_not_cic(ctx, av, w))
        }
        SpecOp::WordOp(CoreOp::Widen(sg, fw, tw)) => {
            if args.len() < 1usize { return Option::None; }
            let av = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
            Option::Some(eval_widen_cic(ctx, sg, fw, tw, av))
        }
        SpecOp::WordOp(CoreOp::Trunc(_, tw, _)) => {
            if args.len() < 1usize { return Option::None; }
            let av = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
            Option::Some(core_trunc_cic(ctx, av, tw))
        }
        // Checked narrowing keeps the value; `core_spec_defined` demands that it fits.
        SpecOp::WordOp(CoreOp::Narrow(_, _, Sg::U, _)) => {
            if args.len() < 1usize { return Option::None; }
            cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)
        }
        SpecOp::WordOp(CoreOp::Select) => {
            if args.len() < 3usize { return Option::None; }
            let cp = cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
            let tv = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], xt, next)?;
            let ev = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[2usize], xt, next)?;
            let k = cs_term_kind(ctx, env, tv);
            if k != cs_term_kind(ctx, env, ev) { return Option::None; }
            let ty = if k == CS_NAT {
                ctx.base.nat_ty
            } else if k == CS_BOOL {
                ctx.base.bool_ty
            } else if k == CS_LIST {
                ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty)
            } else {
                return Option::None;
            };
            let dec = ctx.build_decidable(cp, 16u32)?;
            Option::Some(ctx.mk_app5(ctx.base.ite_1, ty, cp, dec, tv, ev))
        }
        SpecOp::WordOp(CoreOp::Make(_, _)) => {
            if args.len() == 0usize { return Option::Some(ctx.base.unit_val); }
            if args.len() == 1usize {
                return cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next);
            }
            let mut parts = Vec::<(TermId, TyIx)>::with_capacity(args.len());
            for i in 0usize..args.len() {
                let v = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[i], xt, next)?;
                let vty = match cs_expr_ty(tf, vals, &args[i], 32u32) {
                    Option::Some(t) => t,
                    Option::None => TyIx::new(4294967295u32),
                };
                parts.push((v, vty));
            }
            cs_make(ctx, env, qb, &parts)
        }
        _ => Option::None,
    }
}

/// `a == b` as a `Bool` term.
fn cs_bool_eq_val(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    a: &CoreExpr,
    b: &CoreExpr,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    let at = cs_val(ctx, hir, core_out, tf, env, vals, qb, a, xt, next)?;
    let bt = cs_val(ctx, hir, core_out, tf, env, vals, qb, b, xt, next)?;
    let aty = cs_expr_ty(tf, vals, a, 32u32);
    let bty = cs_expr_ty(tf, vals, b, 32u32);
    if !cs_is_agg(ctx, tf, env, at, aty) && !cs_is_agg(ctx, tf, env, bt, bty) {
        let ka = cs_term_kind(ctx, env, at);
        let kb = cs_term_kind(ctx, env, bt);
        if ka == CS_NAT && kb == CS_NAT { return Option::Some(ctx.mk_app2(ctx.base.nat_beq, at, bt)); }
        if ka == CS_BOOL && kb == CS_BOOL {
            let na = ctx.arena.app(ctx.base.bool_not, at);
            let nb = ctx.arena.app(ctx.base.bool_not, bt);
            let both = ctx.mk_app2(ctx.base.bool_and, at, bt);
            return Option::Some(ctx.mk_app2(ctx.base.bool_or, both, ctx.mk_app2(ctx.base.bool_and, na, nb)));
        }
    }
    let p = cs_eq_terms(ctx, tf, env, qb, at, aty, bt, bty, 8u32)?;
    let dec = ctx.build_decidable(p, 16u32)?;
    Option::Some(ctx.mk_app2(ctx.base.decidable_decide, p, dec))
}

/// Whether `raw` names a `#[kernel]` specification of this crate.
fn is_kernel_spec_cs(hir: &HirArena, raw: u64) -> bool with Alloc + div {
    for ki in 0usize..hir.kernel_items.len() {
        let id = hir.kernel_items[ki].0;
        if (id.index() as usize) < hir.items.len() && fun_id_for_hir_item(hir, id).raw() == raw { return true; }
    }
    false
}

/// Whether `e` applies a `#[kernel]` specification. Such a conjunct that a certificate states is
/// the certificate's to prove (`driver/cert_check`): the walk neither proves nor assumes it.
fn core_calls_kernel_spec(hir: &HirArena, e: &CoreExpr, fuel: u32) -> bool with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return false; }
    match e {
        CoreExpr::Call(ext, args) => {
            if is_kernel_spec_cs(hir, ext.raw()) { return true; }
            for i in 0usize..args.len() {
                if core_calls_kernel_spec(hir, &args[i], fuel - 1u32) { return true; }
            }
            false
        }
        CoreExpr::Op(_, args) => {
            for i in 0usize..args.len() {
                if core_calls_kernel_spec(hir, &args[i], fuel - 1u32) { return true; }
            }
            false
        }
        _ => false,
    }
}

/// Whether the certificate states the contract of `fid`.
fn is_cert_fun_cs(hir: &HirArena, core_out: &CoreElabOutput, fid: FunId) -> bool with Alloc + div {
    for i in 0usize..core_out.item_funs.len() {
        if core_out.item_funs[i].1 == fid { return is_cert_target_cs(hir, core_out.item_funs[i].0); }
    }
    false
}

/// Applies the definition `dn` to the values of `args`.
fn cs_apply(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    dn: NameId,
    args: &Vec<CoreExpr>,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let mut cur = ctx.arena.const_term(dn, &[]);
    let mut def = match ctx.def_by_cic_name.get(&dn.index()) { Option::Some(v) => Option::Some(*v), Option::None => Option::None };
    for ai in 0usize..args.len() {
        let at = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[ai], xt, fuel - 1u32)?;
        // This walk holds a `Vec` as its length, which a parameter of elements cannot take.
        if let Option::Some(v) = def {
            def = Option::None;
            if let TermNode::Lam { dom, body, .. } = ctx.arena.term_node(v) {
                if cs_type_kind(ctx, dom) == CS_LIST && cs_term_kind(ctx, env, at) != CS_LIST { return Option::None; }
                def = Option::Some(body);
            }
        }
        cur = ctx.arena.app(cur, at);
    }
    Option::Some(cur)
}

fn cs_call(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    raw: u64,
    args: &Vec<CoreExpr>,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    // Quantifiers are propositions only.
    let n_quants = core_out.quant_metas.len() as u64;
    if (raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE < n_quants)
        || (raw >= CORE_DEF_FORALL_EXT_BASE && raw - CORE_DEF_FORALL_EXT_BASE < n_quants)
    {
        return Option::None;
    }
    // `#[kernel]` specifications are interpreted by the functional-model pass only.
    if is_kernel_spec_cs(hir, raw) { return Option::None; }
    // A reference HIR resolved to this crate binds to exactly that definition.
    if let Option::Some(id) = local_ref_item_cs(ctx, hir, raw) {
        let dn = local_def_cs(ctx, hir, core_out, id)?;
        return cs_apply(ctx, hir, core_out, tf, env, vals, qb, dn, args, xt, next);
    }
    let ext_name = resolve_ext_spec_name(core_out, raw);
    if ext_name.is_empty() { return Option::None; }
    if names_std_item(ext_name.as_str(), "Seq::empty") && args.len() == 0usize {
        ctx.ensure_list_helpers();
        return Option::Some(ctx.arena.app(ctx.base.list_nil_0, ctx.base.nat_ty));
    }
    if names_std_item(ext_name.as_str(), "Seq::singleton") && args.len() == 1usize {
        ctx.ensure_list_helpers();
        let v = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
        let nil = ctx.arena.app(ctx.base.list_nil_0, ctx.base.nat_ty);
        return Option::Some(ctx.mk_app3(ctx.base.list_cons_0, ctx.base.nat_ty, v, nil));
    }
    if (names_std_item(ext_name.as_str(), "Seq::push") || ext_name.as_str() == "push") && args.len() == 2usize {
        ctx.ensure_list_helpers();
        let s = cs_val(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
        let kind = cs_term_kind(ctx, env, s);
        // A `Vec` value's `view().push(x)` appends to its contents. A `push` of the crate's own
        // may mean something else, so it is not read this way.
        let (free_p, method_p) = count_local_named_cs(hir, "push");
        let of_vec = kind == CS_NAT && !env.contents_off && free_p + method_p == 0usize && cs_is_handle(tf, vals, &args[0usize]);
        if kind == CS_LIST || of_vec {
            let v = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_NAT, xt, next)?;
            let l = if of_vec { env.contents_term(ctx, s) } else { s };
            return Option::Some(ctx.mk_app3(ctx.helpers.list_snoc_def, ctx.base.nat_ty, l, v));
        }
        if names_std_item(ext_name.as_str(), "Seq::push") { return Option::None; }
    }
    if names_std_item(ext_name.as_str(), "Seq::append") && args.len() == 2usize {
        ctx.ensure_list_helpers();
        let a = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_LIST, xt, next)?;
        let b = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_LIST, xt, next)?;
        return Option::Some(ctx.mk_app3(ctx.base.list_append_0, ctx.base.nat_ty, a, b));
    }
    // Anything HIR did not resolve to this crate never binds to one of its definitions by name.
    let (free_n, method_n) = count_local_named_cs(hir, last_path_seg(ext_name.as_str()).as_str());
    if free_n + method_n > 0usize || hir.is_foreign_name(raw) { return Option::None; }
    let cand = ctx.unit_child_name(ext_name.as_str());
    if !ctx.def_by_cic_name.contains_key(&cand.index()) || ctx.ambiguous_defs.contains_key(&cand.index()) {
        return Option::None;
    }
    cs_apply(ctx, hir, core_out, tf, env, vals, qb, cand, args, xt, next)
}

/// Type of a quantifier binder ranging over a scalar (range guards are part of the body).
fn cs_binder_ty(ctx: &SpecElabCtx, hir: &HirArena, t: HirTyId, fuel: u32) -> Option<TermId>
    decreases fuel
{
    if fuel == 0u32 || (t.index() as usize) >= hir.types.len() { return Option::None; }
    match hir.ty(t) {
        HirType::Int(IntKind::Int) => Option::None,
        HirType::Int(_) | HirType::Char => Option::Some(ctx.base.nat_ty),
        HirType::Bool => Option::Some(ctx.base.bool_ty),
        HirType::Ref { inner, .. } => cs_binder_ty(ctx, hir, *inner, fuel - 1u32),
        _ => Option::None,
    }
}

fn cs_drop_binder_vars(env: &mut CoreEnv, fvs: &Vec<(FVarId, TermId)>) with Alloc {
    let mut kept = Vec::<VarBind>::with_capacity(env.st.vars.len());
    for i in 0usize..env.st.vars.len() {
        let v = env.st.vars[i].copy();
        let mut is_binder = false;
        for j in 0usize..fvs.len() {
            if fvs[j].0 == v.fvar { is_binder = true; break; }
        }
        if !is_binder { kept.push(v); }
    }
    env.st.vars = kept;
}

fn cs_quant(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    qid: u32,
    is_def: bool,
    args: &Vec<CoreExpr>,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 || args.len() < 1usize { return Option::None; }
    let mut qidx_opt: Option<usize> = Option::None;
    for qi in 0usize..core_out.quant_metas.len() {
        if core_out.quant_metas[qi].q_id == qid { qidx_opt = Option::Some(qi); break; }
    }
    let Option::Some(qidx) = qidx_opt else { return Option::None; };
    // Definedness of a quantified body is required for every value of the binders.
    let is_forall = is_def || core_out.quant_metas[qidx].is_forall;
    let nb = core_out.quant_metas[qidx].binder_slots.len();
    let mut fvs = Vec::<(FVarId, TermId)>::with_capacity(nb);
    let qmark = qb.len();
    let mut typed = true;
    for bi in 0usize..nb {
        let hty = core_out.quant_metas[qidx].binder_tys[bi];
        let bty_opt = if xt {
            // An unmapped ADT falls back to `Nat`, which would over-quantify an assumption.
            let t = hir_ty_to_cic_ty_cs(ctx, hir, hty, 24u32);
            if t == ctx.base.nat_ty && cs_binder_ty(ctx, hir, hty, 8u32).is_none() { Option::None } else { Option::Some(t) }
        } else {
            cs_binder_ty(ctx, hir, hty, 8u32)
        };
        let Option::Some(bty) = bty_opt else { typed = false; break; };
        let (fv, ft) = ctx.fresh_fvar();
        fvs.push((fv, bty));
        qb.push((core_out.quant_metas[qidx].binder_slots[bi], ft, bty));
        env.st.vars.push(VarBind { fvar: fv, term: ft, ty: bty });
    }
    let body = if typed {
        cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, fuel - 1u32)
    } else {
        Option::None
    };
    while qb.len() > qmark { let _ = qb.pop(); }
    cs_drop_binder_vars(env, &fvs);
    let mut cur = body?;
    let mut bi = fvs.len();
    while bi > 0usize decreases bi {
        bi -= 1usize;
        let (fv, bty) = fvs[bi];
        let tid = core_out.quant_metas[qidx].binder_tys[bi];
        cur = match guard_binder(ctx, hir, tid, bty, fv, is_forall, cur) {
            Result::Ok(g) => g,
            Result::Err(_) => return Option::None,
        };
        cur = if is_forall {
            ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, bty, fv, cur)
        } else {
            let lam = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, bty, fv, cur);
            ctx.mk_app2(ctx.base.exists_1, bty, lam)
        };
    }
    Option::Some(cur)
}

/// `e` as a CIC proposition.
fn cs_prop(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    qb: &mut Vec<(u32, TermId, TermId)>,
    e: &CoreExpr,
    xt: bool,
    fuel: u32,
) -> Option<TermId> with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    if let CoreExpr::Call(ext, args) = e {
        let raw = ext.raw();
        if raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE < (core_out.quant_metas.len() as u64) {
            return cs_quant(ctx, hir, core_out, tf, env, vals, qb, u32::truncate(raw - CORE_QUANT_EXT_BASE), false, args, xt, next);
        }
        if raw >= CORE_DEF_FORALL_EXT_BASE && raw - CORE_DEF_FORALL_EXT_BASE < (core_out.quant_metas.len() as u64) {
            return cs_quant(ctx, hir, core_out, tf, env, vals, qb, u32::truncate(raw - CORE_DEF_FORALL_EXT_BASE), true, args, xt, next);
        }
    }
    if let CoreExpr::Op(op, args) = e {
        match *op {
            SpecOp::And | SpecOp::Or | SpecOp::Implies | SpecOp::Iff => {
                if args.len() < 2usize { return Option::None; }
                let a = cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
                let b = cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], xt, next)?;
                return Option::Some(match *op {
                    SpecOp::And => ctx.mk_app2(ctx.base.and_c, a, b),
                    SpecOp::Or => ctx.mk_app2(ctx.base.or_c, a, b),
                    SpecOp::Implies => ctx.mk_arrow(a, b),
                    _ => ctx.mk_app2(ctx.base.iff_c, a, b),
                });
            }
            SpecOp::Not => {
                if args.len() < 1usize { return Option::None; }
                let a = cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
                return Option::Some(ctx.arena.app(ctx.base.not_c, a));
            }
            SpecOp::Eq | SpecOp::Ne => {
                if args.len() < 2usize { return Option::None; }
                let p = cs_eq_exprs(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], &args[1usize], xt, next)?;
                return Option::Some(if *op == SpecOp::Eq { p } else { ctx.arena.app(ctx.base.not_c, p) });
            }
            SpecOp::Lt | SpecOp::Le | SpecOp::WordOp(CoreOp::Cmp(CmpRel::Lt, Sg::U, _))
            | SpecOp::WordOp(CoreOp::Cmp(CmpRel::Le, Sg::U, _)) => {
                if args.len() < 2usize { return Option::None; }
                let a = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], CS_NAT, xt, next)?;
                let b = cs_val_of_kind(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], CS_NAT, xt, next)?;
                let is_lt = match *op {
                    SpecOp::Lt | SpecOp::WordOp(CoreOp::Cmp(CmpRel::Lt, _, _)) => true,
                    _ => false,
                };
                return Option::Some(ctx.mk_app2(if is_lt { ctx.base.nat_lt } else { ctx.base.nat_le }, a, b));
            }
            SpecOp::WordOp(CoreOp::Cmp(CmpRel::Eq, Sg::U, _)) | SpecOp::WordOp(CoreOp::Cmp(CmpRel::Ne, Sg::U, _)) => {
                if args.len() < 2usize { return Option::None; }
                let p = cs_eq_exprs(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], &args[1usize], xt, next)?;
                return Option::Some(match *op {
                    SpecOp::WordOp(CoreOp::Cmp(CmpRel::Eq, _, _)) => p,
                    _ => ctx.arena.app(ctx.base.not_c, p),
                });
            }
            SpecOp::WordOp(CoreOp::Select) => {
                if args.len() < 3usize { return Option::None; }
                let c = cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[0usize], xt, next)?;
                let t = cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[1usize], xt, next)?;
                let f = cs_prop(ctx, hir, core_out, tf, env, vals, qb, &args[2usize], xt, next)?;
                let then_p = ctx.mk_arrow(c, t);
                let else_p = ctx.mk_arrow(ctx.arena.app(ctx.base.not_c, c), f);
                return Option::Some(ctx.mk_app2(ctx.base.and_c, then_p, else_p));
            }
            _ => {}
        }
    }
    let v = cs_val(ctx, hir, core_out, tf, env, vals, qb, e, xt, next)?;
    cs_bool_prop(ctx, env, v)
}

/// Assumes every conjunct of `e` that has a faithful encoding (dropping one only loses a fact).
fn cs_assume(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    e: &CoreExpr,
    xt: bool,
    fuel: u32,
) with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return; }
    if let CoreExpr::Op(SpecOp::And, args) = e {
        if args.len() >= 2usize {
            cs_assume(ctx, hir, core_out, tf, env, vals, &args[0usize], xt, fuel - 1u32);
            cs_assume(ctx, hir, core_out, tf, env, vals, &args[1usize], xt, fuel - 1u32);
            return;
        }
    }
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let Option::Some(p) = cs_prop(ctx, hir, core_out, tf, env, vals, &mut qb, e, xt, 64u32) else { return; };
    let mut parts = Vec::<TermId>::new();
    collect_conjuncts_cs(ctx, p, &mut parts, 32u32);
    for i in 0usize..parts.len() {
        let _ = env.assume_prop(ctx, parts[i]);
    }
    // Equal aggregate values also have equal handles.
    if let CoreExpr::Op(SpecOp::Eq, args) = e {
        if args.len() >= 2usize {
            let a_opt = cs_val(ctx, hir, core_out, tf, env, vals, &mut qb, &args[0usize], xt, 64u32);
            let b_opt = cs_val(ctx, hir, core_out, tf, env, vals, &mut qb, &args[1usize], xt, 64u32);
            if let (Option::Some(a), Option::Some(b)) = (a_opt, b_opt) {
                if a != b && cs_make_slots(env, a).is_none() && cs_make_slots(env, b).is_none() {
                    let aty = cs_expr_ty(tf, vals, &args[0usize], 32u32);
                    let bty = cs_expr_ty(tf, vals, &args[1usize], 32u32);
                    if (cs_is_agg(ctx, tf, env, a, aty) || cs_is_agg(ctx, tf, env, b, bty))
                        && cs_term_kind(ctx, env, a) == CS_NAT && cs_term_kind(ctx, env, b) == CS_NAT
                    {
                        let _ = env.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, a, b));
                    }
                }
            }
        }
    }
}

/// `!a` on a `w`-bit word: the mask less `a`.
fn core_not_cic(ctx: &mut SpecElabCtx, a: TermId, w: W) -> TermId with Alloc {
    let max = width_max_u64(w);
    match ctx.try_nat_lit(a) {
        Option::Some(v) if v <= max => ctx.arena.nat_lit(max - v),
        _ => ctx.mk_app2(ctx.base.nat_sub, ctx.arena.nat_lit(max), a),
    }
}

/// The low `w` bits of `a`.
fn core_trunc_cic(ctx: &mut SpecElabCtx, a: TermId, w: W) -> TermId with Alloc {
    let bits = width_bits_u64(w);
    let m = if bits < 64u64 { ctx.arena.nat_lit(1u64 << u32::truncate(bits)) } else {
        ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(64u64))
    };
    ctx.mk_app2(ctx.base.nat_mod, a, m)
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
            // A repeated attempt answers from the failure cache; report the failure itself.
            let detail = if reason.as_str() == "cached failed proof goal" { String::from_str("unable to synthesize genuine CIC proof term for goal") } else { reason };
            return Result::Err(SpecElabErr::ProofFailed { law_name: nm, detail, notes: String::new() });
        }
    };
    let (full_ty, full_pf) = close_env_binds_cs(ctx, env, goal, pf);
    let mut stem = String::from_str("_safe_");
    stem.push_str(kind_tag);
    let thm_nid = fresh_core_thm_name(ctx, fn_name, stem.as_str(), site_seq);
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

/// `{fn_name}{stem}_{n}` for the first `n >= *seq` that names no declaration yet: `record_thm`
/// drops a duplicate name, which would leave a citation without a kernel-checked theorem.
fn fresh_core_thm_name(ctx: &mut SpecElabCtx, fn_name: &str, stem: &str, seq: &mut u64) -> NameId with Alloc + div {
    loop {
        let mut s = String::from_str(fn_name);
        s.push_str(stem);
        s.push('_');
        push_u64_dec_cs(&mut s, *seq);
        *seq += 1u64;
        let nid = ctx.unit_child_name(s.as_str());
        if !ctx.emitted_names.contains_key(&nid.index()) && !ctx.def_by_cic_name.contains_key(&nid.index()) {
            return nid;
        }
    }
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
            let thm_nid = fresh_core_thm_name(ctx, fn_name, "_unreachable", site_seq);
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
/// `Some(inclusive)` when `head_blk` compares its parameter 0 with its parameter 1, unsigned. A
/// recorded `for` head compares in the width of its range, so `any_width` is for those alone.
fn detect_for_loop_head(fun: &FunArena<CoreDX>, head_blk: u32, any_width: bool) -> Option<bool> {
    let Option::Some(bi) = lookup_core_block_idx(fun, head_blk) else { return Option::None; };
    let blk = &fun.blocks.entries[bi].1;
    if blk.params.len() < 2usize || blk.body.len() != 1usize {
        return Option::None;
    }
    if let Inst::Op(t, args) = &blk.body[0usize].0 {
        if args.len() == 2usize && args[0usize] == Opnd::Param(0u32) && args[1usize] == Opnd::Param(1u32) {
            if let CoreOp::Cmp(rel, Sg::U, w) = t.op {
                if any_width || w == W::W64 {
                    if rel == CmpRel::Lt { return Option::Some(false); }
                    if rel == CmpRel::Le { return Option::Some(true); }
                }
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


// ---- Proof-obligation walker --------------------------------------------------------------------
//
// Walks every block of a `Core₀` function in reverse postorder, so every forward predecessor of a
// block is processed before it. Loop heads assume the invariants proven on entry and check them
// (and the termination measure) on every back edge. Join facts come from the immediate dominator
// plus facts every incoming edge establishes.

/// Which obligations one walk of a function discharges.
#[derive(Copy, Eq)]
struct WalkOpts {
    /// Prove the safety obligation of every checked operation and that no trap is reachable.
    sites: bool,
    /// Record `NoTrap` citations, which let the back end drop runtime checks.
    cite: bool,
    /// Prove `ensures` clauses the functional model did not prove.
    posts: bool,
    /// Prove accesses that have no runtime check (`get_unchecked`, sub-slices).
    unchecked: bool,
    /// Calls to `with trap` callees must establish their `ok_if`.
    callee_ok_if: bool,
    /// Assume the function's `ok_if` at entry.
    assume_ok_if: bool,
    /// Every callee counts as `with trap` for `callee_ok_if`: none is proven free of traps.
    callee_may_trap: bool,
}


/// Call graph components over direct calls and function references.
struct WalkProg {
    scc: Vec<usize>,
    recursive: Vec<bool>,
}

impl Drop for WalkProg {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WalkProg { scc, recursive } = self;
        let _ = (scc, recursive);
    }
}

fn walk_call_targets(core_out: &CoreElabOutput, fi: usize) -> Vec<usize> with Alloc {
    let fun = &core_out.prog.funs.entries[fi].1;
    let mut out = Vec::<usize>::new();
    for bi in 0usize..fun.blocks.entries.len() {
        let blk = &fun.blocks.entries[bi].1;
        for ii in 0usize..blk.body.len() {
            let target: Option<FunId> = match &blk.body[ii].0 {
                Inst::Call(Callee::Direct(g), _) => Option::Some(*g),
                Inst::Op(t, _) => match t.op {
                    CoreOp::FnRef(g) => Option::Some(g),
                    _ => Option::None,
                },
                _ => Option::None,
            };
            if let Option::Some(g) = target {
                if let Option::Some(gi) = lookup_core_fun_idx(core_out, g) {
                    out.push(gi);
                }
            }
        }
    }
    out
}

/// Checks the calls between the programs of a `--file` run: a recursion through them is refused
/// unless `div`, as no walk checks that it ends. Notes in each program the functions of the
/// others it calls that write through `&mut`, which have no model.
pub fn link_core_programs(cores: &mut Vec<CoreElabOutput>) -> String with Alloc + div {
    let mut base = Vec::<usize>::new();
    let mut owner = Vec::<usize>::new();
    for p in 0usize..cores.len() {
        base.push(owner.len());
        for _ in 0usize..cores[p].prog.funs.entries.len() { owner.push(p); }
    }
    let n = owner.len();
    let mut succ = Vec::<Vec<usize>>::with_capacity(n);
    let mut misreads = Vec::<bool>::with_capacity(n);
    let mut cross = Vec::<(usize, usize)>::new();
    for u in 0usize..n {
        let p = owner[u];
        let fi = u - base[p];
        misreads.push(walk_mut_params(&cores[p], cores[p].prog.funs.entries[fi].0).len() > 0usize);
        let mut out = walk_call_targets(&cores[p], fi);
        for i in 0usize..out.len() { out[i] = base[p] + out[i]; }
        let fun = &cores[p].prog.funs.entries[fi].1;
        for bi in 0usize..fun.blocks.entries.len() {
            let blk = &fun.blocks.entries[bi].1;
            for ii in 0usize..blk.body.len() {
                let Inst::Call(Callee::Direct(g), _) = &blk.body[ii].0 else { continue; };
                if lookup_core_fun_idx(&cores[p], *g).is_some() { continue; }
                for q in 0usize..cores.len() {
                    if let Option::Some(gi) = lookup_core_fun_idx(&cores[q], *g) {
                        out.push(base[q] + gi);
                        cross.push((u, base[q] + gi));
                        break;
                    }
                }
            }
        }
        succ.push(out);
    }
    for c in 0usize..cross.len() {
        let (u, v) = cross[c];
        let p = owner[u];
        if cores[p].prog.funs.entries[u - base[p]].1.spec.contract.rows.has_div { continue; }
        let mut seen = Vec::<bool>::with_capacity(n);
        for _ in 0usize..n { seen.push(false); }
        let mut work = Vec::<usize>::new();
        work.push(v);
        seen[v] = true;
        while work.len() > 0usize {
            let Option::Some(w) = work.pop() else { break; };
            if w == u {
                let mut why = String::from_str("a recursion through calls between files is not checked to end: `");
                why.push_str(short_fn_name_from_core(&cores[p], cores[p].prog.funs.entries[u - base[p]].0, u - base[p]).as_str());
                why.push('`');
                return why;
            }
            for i in 0usize..succ[w].len() {
                let x = succ[w][i];
                if !seen[x] { seen[x] = true; work.push(x); }
            }
        }
    }
    loop {
        let mut changed = false;
        for u in 0usize..n {
            if misreads[u] { continue; }
            for i in 0usize..succ[u].len() {
                if misreads[succ[u][i]] { misreads[u] = true; changed = true; break; }
            }
        }
        if !changed { break; }
    }
    for c in 0usize..cross.len() {
        let (u, v) = cross[c];
        if !misreads[v] { continue; }
        let q = owner[v];
        let raw = cores[q].prog.funs.entries[v - base[q]].0.raw();
        cores[owner[u]].linked_misreads.push(raw);
    }
    String::new()
}

/// Iterative Tarjan strongly connected components.
fn walk_scc(core_out: &CoreElabOutput) -> WalkProg with Alloc + div {
    let n = core_out.prog.funs.entries.len();
    let mut succ = Vec::<Vec<usize>>::with_capacity(n);
    for fi in 0usize..n { succ.push(walk_call_targets(core_out, fi)); }
    let unset: usize = 18446744073709551615usize;
    let mut index = Vec::<usize>::with_capacity(n);
    let mut low = Vec::<usize>::with_capacity(n);
    let mut on_stack = Vec::<bool>::with_capacity(n);
    let mut scc = Vec::<usize>::with_capacity(n);
    let mut recursive = Vec::<bool>::with_capacity(n);
    for _ in 0usize..n {
        index.push(unset);
        low.push(0usize);
        on_stack.push(false);
        scc.push(unset);
        recursive.push(false);
    }
    let mut next_index: usize = 0usize;
    let mut ncomp: usize = 0usize;
    let mut stack = Vec::<usize>::new();
    let mut work = Vec::<(usize, usize)>::new();
    for root in 0usize..n {
        if index[root] != unset { continue; }
        work.push((root, 0usize));
        while work.len() > 0usize {
            let Option::Some(frame) = work.pop() else { break; };
            let (v, ei) = frame;
            if ei == 0usize {
                index[v] = next_index;
                low[v] = next_index;
                next_index += 1usize;
                stack.push(v);
                on_stack[v] = true;
            }
            if ei < succ[v].len() {
                let w = succ[v][ei];
                work.push((v, ei + 1usize));
                if index[w] == unset {
                    work.push((w, 0usize));
                } else if on_stack[w] && index[w] < low[v] {
                    low[v] = index[w];
                }
                continue;
            }
            if low[v] == index[v] {
                let mut members = Vec::<usize>::new();
                while stack.len() > 0usize {
                    let Option::Some(w) = stack.pop() else { break; };
                    on_stack[w] = false;
                    scc[w] = ncomp;
                    members.push(w);
                    if w == v { break; }
                }
                let mut rec = members.len() > 1usize;
                for si in 0usize..succ[v].len() {
                    if succ[v][si] == v { rec = true; }
                }
                if rec {
                    for mi in 0usize..members.len() { recursive[members[mi]] = true; }
                }
                ncomp += 1usize;
            }
            if work.len() > 0usize {
                let (p, _) = work[work.len() - 1usize];
                if low[v] < low[p] { low[p] = low[v]; }
            }
        }
    }
    WalkProg { scc, recursive }
}

/// Control-flow facts of one function: reverse postorder, immediate dominators and back edges, all
/// over dense block indices.
struct WalkCfg {
    succ: Vec<Vec<usize>>,
    rpo: Vec<usize>,
    idom: Vec<usize>,
    back: Vec<(usize, usize)>,
}

impl Drop for WalkCfg {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WalkCfg { succ, rpo, idom, back } = self;
        let _ = (succ, rpo, idom, back);
    }
}

impl WalkCfg {
    fn is_back(&self, from: usize, to: usize) -> bool {
        for i in 0usize..self.back.len() {
            if self.back[i].0 == from && self.back[i].1 == to { return true; }
        }
        false
    }

    fn is_latched(&self, head: usize) -> bool {
        for i in 0usize..self.back.len() {
            if self.back[i].1 == head { return true; }
        }
        false
    }
}

fn walk_successors(fun: &FunArena<CoreDX>, bi: usize) -> Vec<usize> with Alloc {
    let mut out = Vec::<usize>::new();
    let blk = &fun.blocks.entries[bi].1;
    let mut targets = Vec::<u32>::new();
    match &blk.term {
        CoreTerm::Jump(e) => targets.push(e.to),
        CoreTerm::Branch(_, te, fe) => {
            targets.push(te.to);
            targets.push(fe.to);
        }
        CoreTerm::Switch(_, cases, de) => {
            for ci in 0usize..cases.entries.len() { targets.push(cases.entries[ci].1.to); }
            targets.push(de.to);
        }
        _ => {}
    }
    for i in 0usize..targets.len() {
        if let Option::Some(t) = lookup_core_block_idx(fun, targets[i]) { out.push(t); }
    }
    out
}

/// `None` for an irreducible graph (a cycle entered other than through its head).
fn walk_cfg(fun: &FunArena<CoreDX>, ebi: usize) -> Option<WalkCfg> with Alloc + div {
    let n = fun.blocks.entries.len();
    let mut succ = Vec::<Vec<usize>>::with_capacity(n);
    for bi in 0usize..n { succ.push(walk_successors(fun, bi)); }
    let mut color = Vec::<u8>::with_capacity(n);
    for _ in 0usize..n { color.push(0u8); }
    let mut post = Vec::<usize>::with_capacity(n);
    let mut back = Vec::<(usize, usize)>::new();
    let mut work = Vec::<(usize, usize)>::new();
    work.push((ebi, 0usize));
    color[ebi] = 1u8;
    while work.len() > 0usize {
        let Option::Some(frame) = work.pop() else { break; };
        let (v, ei) = frame;
        if ei < succ[v].len() {
            let w = succ[v][ei];
            work.push((v, ei + 1usize));
            if color[w] == 0u8 {
                color[w] = 1u8;
                work.push((w, 0usize));
            } else if color[w] == 1u8 {
                back.push((v, w));
            }
            continue;
        }
        color[v] = 2u8;
        post.push(v);
    }
    let mut rpo = Vec::<usize>::with_capacity(post.len());
    let mut i = post.len();
    while i > 0usize decreases i {
        i -= 1usize;
        rpo.push(post[i]);
    }
    let unset: usize = 18446744073709551615usize;
    let mut pos = Vec::<usize>::with_capacity(n);
    let mut idom = Vec::<usize>::with_capacity(n);
    for _ in 0usize..n {
        pos.push(unset);
        idom.push(unset);
    }
    for k in 0usize..rpo.len() { pos[rpo[k]] = k; }
    // Dominators of the forward DAG; they are those of the whole graph when it is reducible.
    let mut ids = Vec::<u32>::with_capacity(rpo.len());
    let mut forward = Vec::<(u32, u32)>::new();
    for k in 0usize..rpo.len() {
        let v = rpo[k];
        ids.push(fun.blocks.entries[v].0);
        for si in 0usize..succ[v].len() {
            let w = succ[v][si];
            if pos[w] > k {
                forward.push((fun.blocks.entries[v].0, fun.blocks.entries[w].0));
            }
        }
    }
    let region = RegionShape {
        region_id: 0u32,
        entry_block: fun.blocks.entries[ebi].0,
        loop_sig: Option::None,
        rpo_blocks: ids,
        placements: Vec::new(),
        dag_edges: forward,
        cut_calls: Vec::new(),
    };
    let tree = handle {
        build_dom_tree(&region)
    } with {
        Steps::tick(_n) => { resume }
    };
    idom[ebi] = ebi;
    for k in 1usize..rpo.len() {
        let Option::Some(p) = tree.idom(u32::truncate(k)) else { return Option::None; };
        idom[rpo[k]] = rpo[p as usize];
    }
    // Reducible iff every retreating edge's target dominates its source.
    for bk in 0usize..back.len() {
        let (src, dst) = back[bk];
        if !tree.dominates(u32::truncate(pos[dst]), u32::truncate(pos[src])) {
            return Option::None;
        }
    }
    Option::Some(WalkCfg { succ, rpo, idom, back })
}

/// Is `target` reachable from `from` without expanding `stop1` or `stop2`?
fn walk_reaches(cfg: &WalkCfg, from: usize, target: usize, stop1: usize, stop2: usize) -> bool with Alloc {
    let n = cfg.succ.len();
    let mut seen = Vec::<bool>::with_capacity(n);
    for _ in 0usize..n { seen.push(false); }
    let mut stack = Vec::<usize>::new();
    if from == stop1 || from == stop2 { return false; }
    stack.push(from);
    seen[from] = true;
    for _step in 0usize..(n + 1usize) * 4usize {
        let Option::Some(v) = stack.pop() else { break; };
        if v == target { return true; }
        for si in 0usize..cfg.succ[v].len() {
            let w = cfg.succ[v][si];
            if w == stop1 || w == stop2 || seen[w] { continue; }
            seen[w] = true;
            stack.push(w);
        }
    }
    false
}

/// One incoming edge of a block.
struct WalkArrival {
    src: usize,
    env: CoreEnv,
    args: Vec<TermId>,
    path: Vec<TermId>,
}

impl Drop for WalkArrival {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WalkArrival { src: _, env, args, path } = self;
        let _ = (env, args, path);
    }
}

/// What a back edge to a loop head must re-establish.
struct WalkHead {
    params: Vec<TermId>,
    claims: Vec<(bool, bool)>,
    /// Invariant conjuncts to preserve (none when the functional model proved the loop).
    invs: Vec<CoreExpr>,
    measure: Vec<TermId>,
    dec: Option<CoreExpr>,
    /// Counter width of an inclusive range `for` whose counter cannot wrap.
    range_incl: Option<W>,
}

impl Drop for WalkHead {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WalkHead { params, claims, invs, measure, dec, range_incl: _ } = self;
        let _ = (params, claims, invs, measure, dec);
    }
}

/// Per-function walk state.
struct WalkFn {
    fi: usize,
    fid: FunId,
    name: String,
    seq: u64,
    hashes: Vec<(FunId, u32, DeclHash)>,
    opts: WalkOpts,
    has_div: bool,
    entry_p: Vec<TermId>,
    entry_tys: Vec<TyIx>,
    gh: Vec<TermId>,
    measure: Vec<TermId>,
    mut_params: Vec<usize>,
    ret_parts: usize,
    prove_post: bool,
    /// Declarations whose `ensures` was assumed without proof (externs and the std base).
    trusted: Vec<u64>,
    /// Loop claims `(head, param, length too)` that failed on a back edge.
    disabled: Vec<(usize, usize, bool)>,
    /// Lowering dropped part of the body: the function is refused and walked only for citations.
    refused: bool,
    /// `(site id, byte offset in the source)`, for failure messages.
    site_offs: Vec<(u32, u32)>,
}

impl Drop for WalkFn {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WalkFn {
            fi: _, fid: _, name, seq: _, hashes, opts: _, has_div: _, entry_p, entry_tys, gh, measure,
            mut_params, ret_parts: _, prove_post: _, trusted, disabled, refused: _, site_offs,
        } = self;
        let _ = (name, hashes, entry_p, entry_tys, gh, measure, mut_params, trusted, disabled, site_offs);
    }
}

// ---- Walker proof steps --------------------------------------------------------------------------

fn walk_err(name: &str, what: &str) -> SpecElabErr with Alloc {
    SpecElabErr::ProofFailed { law_name: String::from_str(name), detail: String::from_str(what), notes: String::new() }
}

/// The byte offset in a `line:col` comment of lowering, whose `col` is the offset.
fn comment_offset(c: &str) -> u32 with div {
    let bs = c.as_bytes();
    let mut after = false;
    let mut v: u32 = 0u32;
    for i in 0usize..bs.len() {
        if bs[i] == b':' {
            after = true;
        } else if after && bs[i] >= b'0' && bs[i] <= b'9' && v < 400000000u32 {
            v = v * 10u32 + ((bs[i] - b'0') as u32);
        }
    }
    if after { v } else { NO_OFFSET }
}

/// Where each `@site` of function `fi` is in the source.
fn site_offsets_cs(core_out: &CoreElabOutput, fi: usize) -> Vec<(u32, u32)> with Alloc + div {
    let mut out = Vec::<(u32, u32)>::new();
    let fid = core_out.prog.funs.entries[fi].0;
    let fun = &core_out.prog.funs.entries[fi].1;
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 != fid { continue; }
        let cn = &core_out.names.entries[ni].1;
        for si in 0usize..fun.sites.entries.len() {
            let pt = fun.sites.entries[si].1;
            for bi in 0usize..cn.blocks.entries.len() {
                if cn.blocks.entries[bi].0 != pt.blk { continue; }
                let comments = &cn.blocks.entries[bi].1.inst_comments;
                for ci in 0usize..comments.entries.len() {
                    if comments.entries[ci].0 == pt.at {
                        out.push((fun.sites.entries[si].0, comment_offset(comments.entries[ci].1.as_str())));
                    }
                }
            }
        }
    }
    out
}

/// The byte offset of the source item of `fid`.
fn fn_offset_cs(hir: &HirArena, core_out: &CoreElabOutput, fid: FunId) -> u32 with div {
    for i in 0usize..core_out.item_funs.len() {
        if core_out.item_funs[i].1 == fid {
            let ix = core_out.item_funs[i].0.index() as usize;
            if ix < hir.items.len() { return hir.items[ix].span.col; }
        }
    }
    NO_OFFSET
}

/// `e` of the `assert` at `at`, told with its line.
fn assert_told_cs(ctx: &SpecElabCtx, e: SpecElabErr, owner: &str, at: u32, what: &str) -> SpecElabErr
    with Alloc + div
{
    if let SpecElabErr::ProofFailed { law_name, detail, notes } = &e {
        let mut all = notes.clone();
        all.push_str("  note: ");
        let place = ctx.diag.place(owner, at);
        all.push_str(place.as_str());
        all.push_str(": ");
        all.push_str(what);
        all.push_str("\n");
        return SpecElabErr::ProofFailed { law_name: law_name.clone(), detail: detail.clone(), notes: all };
    }
    e
}

/// The failure `e` of function `owner`, told with where the function is and what was noted while
/// proving it: unproved `assert`s and dropped lemma calls, then the failing goal. A failure that
/// already names its function came from a callee: `owner` is then the one that needed it.
fn told_cs(ctx: &SpecElabCtx, e: SpecElabErr, owner: &str, at: u32) -> SpecElabErr with Alloc + div {
    if let SpecElabErr::ProofFailed { law_name, detail, notes } = &e {
        let from_callee = notes.as_str().starts_with("  in ");
        let mut all = String::new();
        if from_callee { all.push_str(notes.as_str()); }
        all.push_str(if from_callee { "  needed by " } else { "  in " });
        let place = ctx.diag.place(owner, at);
        all.push_str(place.as_str());
        all.push_str("\n");
        let more = ctx.diag.report(owner);
        all.push_str(more.as_str());
        if !from_callee { all.push_str(notes.as_str()); }
        return SpecElabErr::ProofFailed { law_name: law_name.clone(), detail: detail.clone(), notes: all };
    }
    e
}

/// `e` of an obligation at `at`, told with the goal that was not proved.
fn with_goal_cs(ctx: &SpecElabCtx, e: SpecElabErr, owner: &str, at: u32, what: &str, goal: TermId) -> SpecElabErr
    with Alloc + div
{
    if let SpecElabErr::ProofFailed { law_name, detail, notes } = &e {
        let mut all = notes.clone();
        all.push_str("  failed: ");
        if at == NO_OFFSET {
            all.push_str("`");
            all.push_str(owner);
            all.push_str("`");
        } else {
            let place = ctx.diag.place(owner, at);
            all.push_str(place.as_str());
        }
        all.push_str(": ");
        all.push_str(what);
        all.push_str("\n    goal: ");
        let g = ctx.goal_text(goal);
        all.push_str(g.as_str());
        all.push_str("\n");
        return SpecElabErr::ProofFailed { law_name: law_name.clone(), detail: detail.clone(), notes: all };
    }
    e
}

/// Records a proof found outside `prove_and_emit_core_site`, so every kernel checks it.
fn walk_record(ctx: &mut SpecElabCtx, wf: &mut WalkFn, env: &CoreEnv, stem: &str, goal: TermId, pf: TermId)
    with Alloc + div
{
    let (ty, full_pf) = close_env_binds_cs(ctx, env, goal, pf);
    let name = wf.name.clone();
    let nid = fresh_core_thm_name(ctx, name.as_str(), stem, &mut wf.seq);
    ctx.record_thm(nid, Vec::new(), ty, full_pf, false);
}

/// A shallow proof attempt used to strengthen facts; never an obligation.
fn walk_quick_prove(ctx: &mut SpecElabCtx, wf: &mut WalkFn, env: &mut CoreEnv, goal: TermId) -> bool
    with Alloc + div
{
    match ctx.prove_goal(&mut env.st, goal, 3u32) {
        Result::Ok(pf) => {
            walk_record(ctx, wf, env, "_safe_join", goal, pf);
            true
        }
        Result::Err(_) => false,
    }
}

/// Is `goal` provable here? A proof is recorded; failure is not an error.
fn walk_try_prove(ctx: &mut SpecElabCtx, wf: &mut WalkFn, env: &mut CoreEnv, tag: &str, goal: TermId) -> bool
    with Alloc + div
{
    let name = wf.name.clone();
    let r = prove_and_emit_core_site(ctx, wf.fid, name.as_str(), tag, Option::None, &mut wf.seq, env, goal, &mut wf.hashes);
    r.is_ok()
}

/// Discharges the safety obligation of a checked operation, citing it when this walk cites.
fn walk_site(
    ctx: &mut SpecElabCtx,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    sid: Option<u32>,
    tag: &str,
    goal: TermId,
) -> Result<(), SpecElabErr> with Alloc + div {
    let name = wf.name.clone();
    let cite: Option<u32> = if wf.opts.cite { sid } else { Option::None };
    let res = prove_and_emit_core_site(ctx, wf.fid, name.as_str(), tag, cite, &mut wf.seq, env, goal, &mut wf.hashes);
    if let Result::Err(e) = res {
        let mut at = NO_OFFSET;
        if let Option::Some(s) = sid {
            for i in 0usize..wf.site_offs.len() {
                if wf.site_offs[i].0 == s { at = wf.site_offs[i].1; }
            }
        }
        return Result::Err(with_goal_cs(ctx, e, name.as_str(), at, "safety obligation not proved", goal));
    }
    Result::Ok(())
}

/// Proves every conjunct of `p` here; a proven conjunct is available to the next.
fn walk_prove_term(
    ctx: &mut SpecElabCtx,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    tag: &str,
    p: TermId,
) -> Result<(), SpecElabErr> with Alloc + div {
    let mut parts = Vec::<TermId>::new();
    collect_conjuncts_cs(ctx, p, &mut parts, 32u32);
    let name = wf.name.clone();
    for i in 0usize..parts.len() {
        ctx.instantiate_fn_ensures_in_term(parts[i], &mut env.st, 16u32);
        if let Result::Err(_) = prove_and_emit_core_site(ctx, wf.fid, name.as_str(), tag, Option::None, &mut wf.seq, env, parts[i], &mut wf.hashes) {
            walk_instantiate_unfolded(ctx, parts[i], &mut env.st, 4u32);
            let again = prove_and_emit_core_site(ctx, wf.fid, name.as_str(), tag, Option::None, &mut wf.seq, env, parts[i], &mut wf.hashes);
            if let Result::Err(e) = again {
                let mut what = String::from_str("`");
                what.push_str(tag);
                what.push_str("` obligation not proved");
                return Result::Err(with_goal_cs(ctx, e, name.as_str(), NO_OFFSET, what.as_str(), parts[i]));
            }
        }
        let _ = env.assume_prop(ctx, parts[i]);
    }
    Result::Ok(())
}

/// `ensures` of calls that appear only once the non-recursive `open ghost fn`s in `t` are unfolded.
fn walk_instantiate_unfolded(ctx: &mut SpecElabCtx, t: TermId, st: &mut ProofState, depth: u32) with Alloc + div
    decreases depth
{
    if depth == 0u32 { return; }
    let (head, args) = ctx.unfold_app_head(t);
    for i in 0usize..args.len() {
        walk_instantiate_unfolded(ctx, args[i], st, depth - 1u32);
    }
    let TermNode::Const { name, .. } = ctx.arena.term_node(head) else { return; };
    let mut body = head;
    for i in 0usize..ctx.decls.len() {
        if let crate::spec_elab::SpecDecl::Def { name: n, val, hints: DefHints::Abbrev, .. } = &ctx.decls[i] {
            if *n == name { body = *val; break; }
        }
    }
    if body == head { return; }
    for i in 0usize..args.len() {
        let TermNode::Lam { body: b, .. } = ctx.arena.term_node(body) else { return; };
        let Result::Ok(next) = instantiate1(&mut ctx.arena, b, args[i]) else { return; };
        body = next;
    }
    let before = st.hyps.len();
    ctx.instantiate_fn_ensures_in_term(body, st, 16u32);
    let added = st.hyps.len();
    for i in before..added {
        let (prop, pf) = (st.hyps[i].prop_term, st.hyps[i].proof_term);
        // The same fact stated over the folded call (definitionally equal to it).
        let folded = ctx.replace_subterm(prop, body, t, 16u32);
        if folded != prop { ctx.assume_hyp(st, pf, folded, 4u32); }
    }
    walk_instantiate_unfolded(ctx, body, st, depth - 1u32);
}

/// Proves clause `e` here, conjunct by conjunct.
fn walk_prove(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    e: &CoreExpr,
    tag: &str,
    what: &str,
    fuel: u32,
) -> Result<(), SpecElabErr> with Alloc + div
    decreases fuel
{
    if fuel > 0u32 {
        if let CoreExpr::Op(SpecOp::And, args) = e {
            if args.len() >= 2usize {
                walk_prove(ctx, hir, core_out, tf, wf, env, vals, &args[0usize], tag, what, fuel - 1u32)?;
                return walk_prove(ctx, hir, core_out, tf, wf, env, vals, &args[1usize], tag, what, fuel - 1u32);
            }
        }
    }
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let Option::Some(p) = cs_prop(ctx, hir, core_out, tf, env, vals, &mut qb, e, false, 64u32) else {
        let mut msg = String::from_str(what);
        msg.push_str(" cannot be expressed in the Core0 safety fragment");
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), msg.as_str()));
    };
    walk_prove_term(ctx, wf, env, tag, p)?;
    walk_prove_defined(ctx, hir, core_out, tf, wf, env, vals, e, tag, what)
}

/// Proves here the condition under which the translation of clause `e` is exact
/// (`core_spec_defined`), after `e` itself.
fn walk_prove_defined(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    e: &CoreExpr,
    tag: &str,
    what: &str,
) -> Result<(), SpecElabErr> with Alloc + div {
    let Option::Some(d) = core_spec_defined(e, 64u32) else { return Result::Ok(()); };
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let Option::Some(dt) = cs_prop(ctx, hir, core_out, tf, env, vals, &mut qb, &d, false, 64u32) else {
        let mut msg = String::from_str("the definedness of ");
        msg.push_str(what);
        msg.push_str(" cannot be expressed in the Core0 safety fragment");
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), msg.as_str()));
    };
    walk_prove_term(ctx, wf, env, tag, dt)
}

/// The value of `e`, if it can be expressed and is provably defined here.
fn walk_value(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    e: &CoreExpr,
) -> Option<TermId> with Alloc + div {
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let v = cs_val(ctx, hir, core_out, tf, env, vals, &mut qb, e, false, 64u32)?;
    if let Option::Some(d) = core_spec_defined(e, 64u32) {
        let mut qd = Vec::<(u32, TermId, TermId)>::new();
        let dt = cs_prop(ctx, hir, core_out, tf, env, vals, &mut qd, &d, false, 64u32)?;
        if !walk_try_prove(ctx, wf, env, "defined", dt) { return Option::None; }
    }
    Option::Some(v)
}

/// Assumes a `requires` or `ok_if` clause that each caller proves with its definedness. Where its
/// definedness would say more than the machine does (`core_spec_assumable`), only what truth implies
/// is assumed, and the clause itself only where its translation is provably exact here.
fn walk_assume_proved(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    e: &CoreExpr,
) with Alloc + div {
    let Option::Some(weak) = core_spec_assumable(e, &core_out.quant_metas, 64u32) else {
        cs_assume(ctx, hir, core_out, tf, env, vals, e, true, 32u32);
        if let Option::Some(d) = core_spec_defined(e, 64u32) {
            cs_assume(ctx, hir, core_out, tf, env, vals, &d, true, 32u32);
        }
        return;
    };
    cs_assume(ctx, hir, core_out, tf, env, vals, &weak, true, 32u32);
    let Option::Some(x) = core_spec_exactness(e, 64u32) else { return; };
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let Option::Some(xt) = cs_prop(ctx, hir, core_out, tf, env, vals, &mut qb, &x, false, 64u32) else { return; };
    if walk_try_prove(ctx, wf, env, "defined", xt) {
        cs_assume(ctx, hir, core_out, tf, env, vals, e, true, 32u32);
    }
}

/// Assumes a clause nothing proves (an `extern` or `std` `ensures`), each conjunct only where it is
/// defined.
fn walk_assume_trusted(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    e: &CoreExpr,
    fuel: u32,
) with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return; }
    if let CoreExpr::Op(SpecOp::And, args) = e {
        if args.len() >= 2usize {
            walk_assume_trusted(ctx, hir, core_out, tf, wf, env, vals, &args[0usize], fuel - 1u32);
            walk_assume_trusted(ctx, hir, core_out, tf, wf, env, vals, &args[1usize], fuel - 1u32);
            return;
        }
    }
    let Option::Some(d) = core_spec_defined(e, 64u32) else {
        cs_assume(ctx, hir, core_out, tf, env, vals, e, true, 32u32);
        return;
    };
    let mut qd = Vec::<(u32, TermId, TermId)>::new();
    let Option::Some(dt) = cs_prop(ctx, hir, core_out, tf, env, vals, &mut qd, &d, false, 64u32) else { return; };
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let Option::Some(p) = cs_prop(ctx, hir, core_out, tf, env, vals, &mut qb, e, true, 64u32) else { return; };
    if walk_try_prove(ctx, wf, env, "defined", dt) {
        let mut parts = Vec::<TermId>::new();
        collect_conjuncts_cs(ctx, p, &mut parts, 32u32);
        for i in 0usize..parts.len() { let _ = env.assume_prop(ctx, parts[i]); }
    } else {
        let _ = env.assume_prop(ctx, ctx.mk_arrow(dt, p));
    }
}

/// Splits a clause at its top-level `&&`.
fn walk_conjuncts(e: &CoreExpr, out: &mut Vec<CoreExpr>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel > 0u32 {
        if let CoreExpr::Op(SpecOp::And, args) = e {
            if args.len() >= 2usize {
                walk_conjuncts(&args[0usize], out, fuel - 1u32);
                walk_conjuncts(&args[1usize], out, fuel - 1u32);
                return;
            }
        }
    }
    out.push(e.clone());
}

fn walk_opnd(
    ctx: &mut SpecElabCtx,
    name: &str,
    o: &Opnd<CoreDX>,
    params: &Vec<TermId>,
    results: &Vec<TermId>,
) -> Result<TermId, SpecElabErr> with Alloc {
    match o {
        Opnd::Param(k) => {
            let ki = *k as usize;
            if ki < params.len() { return Result::Ok(params[ki]); }
        }
        Opnd::Res(r) => {
            let ri = *r as usize;
            if ri < results.len() { return Result::Ok(results[ri]); }
        }
        Opnd::Lit(v) => {
            let t = match v {
                Val::Word(_, n) => ctx.arena.nat_lit(*n),
                Val::Ptr(n) => ctx.arena.nat_lit(*n),
                Val::Bool(b) => if *b { ctx.base.bool_true } else { ctx.base.bool_false },
                _ => ctx.base.unit_val,
            };
            return Result::Ok(t);
        }
    }
    Result::Err(walk_err(name, "operand out of range"))
}

/// Spec operand values at a point of the walk: `params` of the current block, `results` so far.
fn walk_vals(
    wf: &WalkFn,
    p_tys: &[TyIx],
    params: &[TermId],
    results: &[TermId],
    res_tys: &[TyIx],
) -> CsVals with Alloc {
    CsVals {
        p: cs_copy_terms(params),
        p_tys: cs_copy_tys(p_tys),
        old: cs_copy_terms(wf.entry_p.as_slice()),
        old_tys: cs_copy_tys(wf.entry_tys.as_slice()),
        gh: cs_copy_terms(wf.gh.as_slice()),
        result: Vec::new(),
        result_tys: Vec::new(),
        res: cs_copy_terms(results),
        res_tys: cs_copy_tys(res_tys),
    }
}

/// Spec operand values for a callee contract instantiated with `args`.
fn walk_callee_vals(args: &[TermId], tys: &[TyIx], gh: &[TermId]) -> CsVals with Alloc {
    CsVals {
        p: cs_copy_terms(args),
        p_tys: cs_copy_tys(tys),
        old: cs_copy_terms(args),
        old_tys: cs_copy_tys(tys),
        gh: cs_copy_terms(gh),
        result: Vec::new(),
        result_tys: Vec::new(),
        res: Vec::new(),
        res_tys: Vec::new(),
    }
}

fn walk_contains(v: &Vec<TermId>, t: TermId) -> bool {
    for i in 0usize..v.len() {
        if v[i] == t { return true; }
    }
    false
}

/// What is known about `Bool` value `t` on each side.
fn walk_bool_prop(ctx: &mut SpecElabCtx, env: &CoreEnv, t: TermId) -> CoreBoolProp with Alloc {
    if t == ctx.base.bool_true {
        return mk_core_bool_prop(t, Option::Some(ctx.base.true_ty), Option::Some(ctx.base.false_ty));
    }
    if t == ctx.base.bool_false {
        return mk_core_bool_prop(t, Option::Some(ctx.base.false_ty), Option::Some(ctx.base.true_ty));
    }
    if let Option::Some(bp) = env.lookup_bool_prop(t) { return bp; }
    if cs_term_kind(ctx, env, t) != CS_BOOL { return mk_core_bool_prop(t, Option::None, Option::None); }
    let tp = ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true);
    let fp = ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_false);
    mk_core_bool_prop(t, Option::Some(tp), Option::Some(fp))
}

/// Assumes every conjunct of branch fact `p` and records it as a path fact.
fn walk_assume_path(ctx: &mut SpecElabCtx, env: &mut CoreEnv, p: TermId, path: &mut Vec<TermId>)
    with Alloc + div
{
    let mut parts = Vec::<TermId>::new();
    collect_conjuncts_cs(ctx, p, &mut parts, 32u32);
    for i in 0usize..parts.len() {
        let _ = env.assume_prop(ctx, parts[i]);
        path.push(parts[i]);
    }
}

// ---- Walker: Core operations ----------------------------------------------------------------------

/// The obligation of a runtime-checked operation: proven (and cited) where this walk proves
/// safety, otherwise what the kept check guarantees.
fn walk_check(
    ctx: &mut SpecElabCtx,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    sid: Option<u32>,
    tag: &str,
    goal: TermId,
) -> Result<(), SpecElabErr> with Alloc + div {
    if wf.opts.sites {
        walk_site(ctx, wf, env, sid, tag, goal)
    } else {
        let _ = env.assume_prop(ctx, goal);
        Result::Ok(())
    }
}

/// A container access; `unchecked` accesses have no runtime check to rely on.
fn walk_access(
    ctx: &mut SpecElabCtx,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    sid: Option<u32>,
    tag: &str,
    goal: TermId,
    unchecked: bool,
) -> Result<(), SpecElabErr> with Alloc + div {
    if !unchecked { return walk_check(ctx, wf, env, sid, tag, goal); }
    if wf.opts.unchecked { return walk_prove_term(ctx, wf, env, tag, goal); }
    Result::Ok(())
}

fn walk_elem(
    ctx: &mut SpecElabCtx,
    env: &mut CoreEnv,
    fun: &FunArena<CoreDX>,
    bt: TermId,
    it: TermId,
    out_ty: TyIx,
) -> TermId with Alloc + div {
    if !env.is_list_term(ctx, bt) { return env.fresh_for_core_ty(ctx, fun, out_ty); }
    if let Option::Some(k) = ctx.try_nat_lit(it) {
        let mut i = env.arr_elems.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if env.arr_elems[i].0 == bt && env.arr_elems[i].1 == k { return env.arr_elems[i].2; }
        }
    }
    // `List Nat` elements are words or aggregate handles.
    let is_nat = match fun.spec.types.get(out_ty.index() as usize) {
        Option::Some(TyShape::Word(_)) | Option::Some(TyShape::Agg(_)) => true,
        _ => false,
    };
    if !is_nat { return env.fresh_for_core_ty(ctx, fun, out_ty); }
    ctx.ensure_list_helpers();
    let elem = ctx.mk_app4(ctx.helpers.list_get_def, ctx.base.nat_ty, bt, it, ctx.arena.nat_lit(0u64));
    for i in 0usize..env.elem_bounds.len() {
        if env.elem_bounds[i].list_term == bt {
            let pf = ctx.arena.app(env.elem_bounds[i].h_elem_term, it);
            let prop = ctx.mk_app2(ctx.base.nat_le, elem, ctx.arena.nat_lit(env.elem_bounds[i].max_val));
            ctx.assume_hyp(&mut env.st, pf, prop, 4u32);
            return elem;
        }
    }
    if let Option::Some(w) = core_ty_word(fun, out_ty) { env.assume_word_range(ctx, elem, w); }
    elem
}

/// A comparison as a `Bool` term, with the exact proposition of each branch.
fn walk_cmp(ctx: &mut SpecElabCtx, env: &mut CoreEnv, rel: CmpRel, sg: Sg, x: TermId, y: TermId) -> TermId
    with Alloc + div
{
    let kx = cs_term_kind(ctx, env, x);
    let ky = cs_term_kind(ctx, env, y);
    if kx == CS_BOOL && ky == CS_BOOL && (rel == CmpRel::Eq || rel == CmpRel::Ne) {
        let p = ctx.mk_eq(ctx.base.bool_ty, x, y);
        let Option::Some(dec) = ctx.build_decidable(p, 16u32) else { return env.fresh_var(ctx, ctx.base.bool_ty); };
        let same = ctx.mk_app2(ctx.base.decidable_decide, p, dec);
        let np = ctx.arena.app(ctx.base.not_c, p);
        if rel == CmpRel::Eq {
            env.bool_props.push(mk_core_bool_prop(same, Option::Some(p), Option::Some(np)));
            return same;
        }
        let differ = ctx.arena.app(ctx.base.bool_not, same);
        env.bool_props.push(mk_core_bool_prop(differ, Option::Some(np), Option::Some(p)));
        return differ;
    }
    let ordered = rel == CmpRel::Lt || rel == CmpRel::Le;
    if kx != CS_NAT || ky != CS_NAT || (sg == Sg::S && ordered) { return env.fresh_var(ctx, ctx.base.bool_ty); }
    let (t, tp, fp) = match rel {
        CmpRel::Lt => (
            ctx.mk_app2(ctx.base.nat_ble, ctx.arena.app(ctx.base.nat_succ, x), y),
            ctx.mk_app2(ctx.base.nat_lt, x, y),
            ctx.mk_app2(ctx.base.nat_le, y, x),
        ),
        CmpRel::Le => (
            ctx.mk_app2(ctx.base.nat_ble, x, y),
            ctx.mk_app2(ctx.base.nat_le, x, y),
            ctx.mk_app2(ctx.base.nat_lt, y, x),
        ),
        CmpRel::Eq => {
            let e = ctx.mk_eq(ctx.base.nat_ty, x, y);
            (ctx.mk_app2(ctx.base.nat_beq, x, y), e, ctx.arena.app(ctx.base.not_c, e))
        }
        CmpRel::Ne => {
            let e = ctx.mk_eq(ctx.base.nat_ty, x, y);
            let b = ctx.arena.app(ctx.base.bool_not, ctx.mk_app2(ctx.base.nat_beq, x, y));
            (b, ctx.arena.app(ctx.base.not_c, e), e)
        }
    };
    env.bool_props.push(mk_core_bool_prop(t, Option::Some(tp), Option::Some(fp)));
    t
}

/// An aggregate result: a new handle whose fields are recorded or created on demand.
fn walk_fresh_value(ctx: &mut SpecElabCtx, env: &mut CoreEnv, fun: &FunArena<CoreDX>, ty: TyIx) -> TermId
    with Alloc + div
{
    match fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Agg(_)) => env.fresh_var(ctx, ctx.base.nat_ty),
        _ => env.fresh_for_core_ty(ctx, fun, ty),
    }
}

/// The literal value of `t`, if it normalizes to one.
fn walk_lit(ctx: &mut SpecElabCtx, t: TermId) -> Option<u64> with Alloc + div {
    let n = ctx.normalize_term(t, 6u32);
    ctx.try_nat_lit(n)
}

fn walk_op(
    ctx: &mut SpecElabCtx,
    core_out: &CoreElabOutput,
    prog: &WalkProg,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    blk: &Block<CoreDX>,
    env: &mut CoreEnv,
    op: CoreOp,
    opnds: &Vec<Opnd<CoreDX>>,
    a: &Vec<TermId>,
    out_ty: TyIx,
    sid: Option<u32>,
    incl_step: bool,
) -> Result<TermId, SpecElabErr> with Alloc + div {
    let need: usize = match op {
        CoreOp::Chk(_, _, _) | CoreOp::Wrap(_, _, _) | CoreOp::Cmp(_, _, _) | CoreOp::Index | CoreOp::IndexU(_)
        | CoreOp::SetField(_) => 2usize,
        CoreOp::Update | CoreOp::UpdateU(_) | CoreOp::SubSlice | CoreOp::Select => 3usize,
        CoreOp::Narrow(_, _, _, _) | CoreOp::Widen(_, _, _) | CoreOp::Trunc(_, _, _) | CoreOp::BNot | CoreOp::Not(_) | CoreOp::Len
        | CoreOp::Tag | CoreOp::Get(_) | CoreOp::Take(_) | CoreOp::ArrSplat(_) => 1usize,
        _ => 0usize,
    };
    if a.len() < need {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "malformed Core0 operation"));
    }
    let res: TermId = match op {
        CoreOp::Chk(bin, sg, w) => {
            if sg == Sg::S {
                if wf.opts.sites {
                    let name = wf.name.clone();
                    return Result::Err(walk_err(name.as_str(), "signed checked arithmetic is not modelled"));
                }
                return Result::Ok(env.fresh_for_core_ty(ctx, fun, out_ty));
            }
            let x = a[0usize];
            let y = a[1usize];
            let mx = width_max_u64(w);
            match bin {
                Bin::Add => {
                    let sum = ctx.mk_app2(ctx.base.nat_add, x, y);
                    let goal = ctx.mk_app2(ctx.base.nat_le, sum, ctx.arena.nat_lit(mx));
                    walk_check(ctx, wf, env, sid, "add", goal)?;
                    sum
                }
                Bin::Sub => {
                    let goal = ctx.mk_app2(ctx.base.nat_le, y, x);
                    walk_check(ctx, wf, env, sid, "sub", goal)?;
                    ctx.mk_app2(ctx.base.nat_sub, x, y)
                }
                Bin::Mul => {
                    let prod = ctx.mk_app2(ctx.base.nat_mul, x, y);
                    let goal = ctx.mk_app2(ctx.base.nat_le, prod, ctx.arena.nat_lit(mx));
                    walk_check(ctx, wf, env, sid, "mul", goal)?;
                    prod
                }
                Bin::Div | Bin::Rem => {
                    let goal = ctx.mk_app2(ctx.base.nat_lt, ctx.arena.nat_lit(0u64), y);
                    walk_check(ctx, wf, env, sid, "div0", goal)?;
                    if bin == Bin::Div { ctx.mk_app2(ctx.base.nat_div, x, y) } else { ctx.mk_app2(ctx.base.nat_mod, x, y) }
                }
                Bin::Shl | Bin::Shr => {
                    let goal = ctx.mk_app2(ctx.base.nat_lt, y, ctx.arena.nat_lit(width_bits_u64(w)));
                    walk_check(ctx, wf, env, sid, "shift", goal)?;
                    let mut exact: Option<TermId> = Option::None;
                    if let Option::Some(sh) = walk_lit(ctx, y) {
                        if sh < 64u64 {
                            let pow2 = ctx.arena.nat_lit(1u64 << u32::truncate(sh));
                            if bin == Bin::Shr {
                                let d = ctx.mk_app2(ctx.base.nat_div, x, pow2);
                                let nd = ctx.normalize_term(d, 4u32);
                                exact = Option::Some(if ctx.try_nat_lit(nd).is_some() { nd } else { d });
                            } else {
                                let m = ctx.mk_app2(ctx.base.nat_mul, x, pow2);
                                let nm = ctx.normalize_term(m, 4u32);
                                let cand = if ctx.try_nat_lit(nm).is_some() { nm } else { m };
                                let fits = ctx.mk_app2(ctx.base.nat_le, cand, ctx.arena.nat_lit(mx));
                                if walk_try_prove(ctx, wf, env, "shl_fits", fits) { exact = Option::Some(cand); }
                            }
                        }
                    }
                    match exact {
                        Option::Some(t) => t,
                        Option::None => env.fresh_for_core_ty(ctx, fun, out_ty),
                    }
                }
                _ => env.fresh_for_core_ty(ctx, fun, out_ty),
            }
        }
        CoreOp::Wrap(bin, w, pk) => {
            let x = a[0usize];
            let y = a[1usize];
            // The step of an inclusive range whose bound was proven below the maximum.
            if incl_step && bin == Bin::Add { return Result::Ok(ctx.mk_app2(ctx.base.nat_add, x, y)); }
            let lit = walk_lit(ctx, y);
            let mut exact: Option<TermId> = Option::None;
            if let Option::Some(k) = lit {
                if bin == Bin::And {
                    if k < 0xffff_ffff_ffff_ffffu64 && ((k + 1u64) & k) == 0u64 {
                        let r = ctx.mk_app2(ctx.base.nat_mod, x, ctx.arena.nat_lit(k + 1u64));
                        let le_mask = ctx.mk_app2(ctx.base.nat_le, r, ctx.arena.nat_lit(k));
                        if let Result::Ok(pf) = ctx.prove_goal(&mut env.st, le_mask, 4u32) {
                            ctx.assume_hyp(&mut env.st, pf, le_mask, 4u32);
                        }
                        exact = Option::Some(r);
                    }
                } else if !pk.is_signed() {
                    if bin == Bin::Shr && k < 64u64 {
                        let pow2 = ctx.arena.nat_lit(1u64 << u32::truncate(k));
                        exact = Option::Some(ctx.mk_app2(ctx.base.nat_div, x, pow2));
                    } else if bin == Bin::Div && k > 0u64 {
                        exact = Option::Some(ctx.mk_app2(ctx.base.nat_div, x, y));
                    } else if bin == Bin::Rem && k > 0u64 {
                        exact = Option::Some(ctx.mk_app2(ctx.base.nat_mod, x, y));
                    }
                }
            }
            // Unsigned arithmetic that provably does not wrap has the machine's exact result.
            if exact.is_none() && !pk.is_signed() {
                let mx = ctx.arena.nat_lit(width_max_u64(w));
                let fits = match bin {
                    Bin::Add => {
                        let s = ctx.mk_app2(ctx.base.nat_add, x, y);
                        Option::Some((s, ctx.mk_app2(ctx.base.nat_le, s, mx)))
                    }
                    Bin::Sub => Option::Some((ctx.mk_app2(ctx.base.nat_sub, x, y), ctx.mk_app2(ctx.base.nat_le, y, x))),
                    Bin::Mul => {
                        let p = ctx.mk_app2(ctx.base.nat_mul, x, y);
                        Option::Some((p, ctx.mk_app2(ctx.base.nat_le, p, mx)))
                    }
                    _ => Option::None,
                };
                if let Option::Some((t, goal)) = fits {
                    if walk_try_prove(ctx, wf, env, "no_wrap", goal) { exact = Option::Some(t); }
                }
            }
            match exact {
                Option::Some(t) => t,
                Option::None => {
                    let r = env.fresh_var(ctx, ctx.base.nat_ty);
                    env.assume_word_range(ctx, r, w);
                    r
                }
            }
        }
        CoreOp::Narrow(sg_f, _, sg_t, w_t) => {
            if sg_f == Sg::S || sg_t == Sg::S {
                if wf.opts.sites {
                    let name = wf.name.clone();
                    return Result::Err(walk_err(name.as_str(), "signed narrowing is not modelled"));
                }
                return Result::Ok(env.fresh_for_core_ty(ctx, fun, out_ty));
            }
            let v = a[0usize];
            let goal = ctx.mk_app2(ctx.base.nat_le, v, ctx.arena.nat_lit(width_max_u64(w_t)));
            walk_check(ctx, wf, env, sid, "narrow", goal)?;
            v
        }
        CoreOp::Not(w) => {
            let r = core_not_cic(ctx, a[0usize], w);
            env.assume_word_range(ctx, r, w);
            r
        }
        CoreOp::Widen(sg, w_f, w_t) => {
            let v = a[0usize];
            if sg == Sg::U {
                env.assume_word_range(ctx, v, w_f);
                v
            } else {
                eval_widen_cic(ctx, sg, w_f, w_t, v)
            }
        }
        CoreOp::Trunc(_, w_t, _) => {
            let v = a[0usize];
            let fits = ctx.mk_app2(ctx.base.nat_le, v, ctx.arena.nat_lit(width_max_u64(w_t)));
            if walk_try_prove(ctx, wf, env, "trunc_fits", fits) {
                v
            } else {
                let r = env.fresh_var(ctx, ctx.base.nat_ty);
                env.assume_word_range(ctx, r, w_t);
                r
            }
        }
        CoreOp::Cmp(rel, sg, _) => walk_cmp(ctx, env, rel, sg, a[0usize], a[1usize]),
        CoreOp::BNot => {
            let x = a[0usize];
            if x == ctx.base.bool_true {
                ctx.base.bool_false
            } else if x == ctx.base.bool_false {
                ctx.base.bool_true
            } else if cs_term_kind(ctx, env, x) != CS_BOOL {
                env.fresh_var(ctx, ctx.base.bool_ty)
            } else {
                let t = ctx.arena.app(ctx.base.bool_not, x);
                if let Option::Some(bp) = env.lookup_bool_prop(x) {
                    let mut np = mk_core_bool_prop(t, bp.false_opt(), bp.true_opt());
                    np.exact = bp.exact;
                    env.bool_props.push(np);
                }
                t
            }
        }
        CoreOp::Len => {
            let r = env.list_len_term(ctx, a[0usize]);
            env.assume_word_range(ctx, r, W::W64);
            r
        }
        CoreOp::Index | CoreOp::IndexU(_) => {
            let unchecked = match op { CoreOp::IndexU(_) => true, _ => false };
            let len_t = env.list_len_term(ctx, a[0usize]);
            let goal = ctx.mk_app2(ctx.base.nat_lt, a[1usize], len_t);
            walk_access(ctx, wf, env, sid, "bounds", goal, unchecked)?;
            walk_elem(ctx, env, fun, a[0usize], a[1usize], out_ty)
        }
        CoreOp::Update | CoreOp::UpdateU(_) => {
            let unchecked = match op { CoreOp::UpdateU(_) => true, _ => false };
            let len_t = env.list_len_term(ctx, a[0usize]);
            let goal = ctx.mk_app2(ctx.base.nat_lt, a[1usize], len_t);
            walk_access(ctx, wf, env, sid, "bounds", goal, unchecked)?;
            let r = env.fresh_for_core_ty(ctx, fun, out_ty);
            // Recorded with its root, so a join or back edge after several writes keeps the length.
            env.assume_same_len(ctx, r, a[0usize]);
            r
        }
        CoreOp::SubSlice => {
            let len_t = env.list_len_term(ctx, a[0usize]);
            let lo = a[1usize];
            let hi = a[2usize];
            let g1 = ctx.mk_app2(ctx.base.nat_le, lo, hi);
            let g2 = ctx.mk_app2(ctx.base.nat_le, hi, len_t);
            let goal = ctx.mk_app2(ctx.base.and_c, g1, g2);
            walk_access(ctx, wf, env, sid, "subslice", goal, true)?;
            let r = env.fresh_for_core_ty(ctx, fun, out_ty);
            if wf.opts.unchecked {
                let new_len = env.list_len_term(ctx, r);
                let _ = env.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, new_len, ctx.mk_app2(ctx.base.nat_sub, hi, lo)));
            }
            r
        }
        CoreOp::ArrSplat(n) => {
            ctx.ensure_list_helpers();
            let list_ty = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
            let r = env.fresh_var(ctx, list_ty);
            let ew = match fun.spec.types.get(out_ty.index() as usize) {
                Option::Some(TyShape::Arr(el, _)) => core_ty_word(fun, *el),
                _ => Option::None,
            };
            env.assume_list_meta(ctx, r, ew, Option::Some(n as u64));
            let cnt = n as u64;
            if cnt <= 16u64 {
                for k in 0u64..cnt { env.arr_elems.push((r, k, a[0usize])); }
            }
            r
        }
        CoreOp::Make(cty, discr) => match fun.spec.types.get(cty.index() as usize) {
            Option::Some(TyShape::Arr(el, arr_n)) => {
                ctx.ensure_list_helpers();
                let list_ty = ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty);
                let r = env.fresh_var(ctx, list_ty);
                let cnt = if *arr_n > 0u64 { *arr_n } else { a.len() as u64 };
                env.assume_list_meta(ctx, r, core_ty_word(fun, *el), Option::Some(cnt));
                for i in 0usize..a.len() { env.arr_elems.push((r, i as u64, a[i])); }
                r
            }
            _ => {
                let r = walk_fresh_value(ctx, env, fun, out_ty);
                for i in 0usize..a.len() {
                    let vty = match cs_field_ty(fun, Option::Some(cty), u32::truncate(i)) {
                        Option::Some(t) => t,
                        Option::None => core_opnd_ty(blk, &opnds[i]),
                    };
                    env.fields.push(CoreFieldVal { base_term: r, field_idx: u32::truncate(i), val_term: a[i], val_ty: vty });
                }
                let mut slots = u32::truncate(a.len());
                if a.len() == 0usize && discr > 0u64 {
                    env.fields.push(CoreFieldVal {
                        base_term: r,
                        field_idx: 0u32,
                        val_term: ctx.arena.nat_lit(discr),
                        val_ty: TyIx::new(0u32),
                    });
                    slots = 1u32;
                }
                env.makes.push((r, slots));
                r
            }
        },
        CoreOp::Tag => env.get_or_fresh_field(ctx, fun, a[0usize], core_opnd_ty(blk, &opnds[0usize]), 0u32, out_ty),
        CoreOp::Get(fidx) | CoreOp::Take(fidx) => {
            env.get_or_fresh_field(ctx, fun, a[0usize], core_opnd_ty(blk, &opnds[0usize]), fidx, out_ty)
        }
        CoreOp::SetField(fidx) => {
            let base = a[0usize];
            let base_ty = core_opnd_ty(blk, &opnds[0usize]);
            // Create the untouched fields on the source first, so both values share them.
            if let Option::Some(TyShape::Agg(fs)) = fun.spec.types.get(base_ty.index() as usize) {
                if fs.len() <= 16usize {
                    for i in 0usize..fs.len() {
                        if u32::truncate(i) == fidx { continue; }
                        if ty_is_union_slot(fun.spec.types.as_slice(), base_ty, i) {
                            if env.lookup_field(base, u32::truncate(i)).is_none() {
                                let v = env.fresh_union_value(ctx, fun, base_ty, u32::truncate(i));
                                env.fields.push(CoreFieldVal { base_term: base, field_idx: u32::truncate(i), val_term: v, val_ty: TyIx::new(0u32) });
                            }
                            continue;
                        }
                        let Option::Some(fty) = cs_field_ty(fun, Option::Some(base_ty), u32::truncate(i)) else { continue; };
                        let _ = env.get_or_fresh_field(ctx, fun, base, base_ty, u32::truncate(i), fty);
                    }
                }
            }
            let r = walk_fresh_value(ctx, env, fun, out_ty);
            let n = env.fields.len();
            for i in 0usize..n {
                let fv = env.fields[i];
                if fv.base_term == base && fv.field_idx != fidx {
                    env.fields.push(CoreFieldVal { base_term: r, field_idx: fv.field_idx, val_term: fv.val_term, val_ty: fv.val_ty });
                }
            }
            env.fields.push(CoreFieldVal {
                base_term: r,
                field_idx: fidx,
                val_term: a[1usize],
                val_ty: core_opnd_ty(blk, &opnds[1usize]),
            });
            if let Option::Some(k) = cs_make_slots(env, base) { env.makes.push((r, k)); }
            r
        }
        CoreOp::Select => {
            let c = a[0usize];
            let t = a[1usize];
            let e = a[2usize];
            // A literal condition marks a havoc.
            if let Opnd::Lit(_) = &opnds[0usize] { return Result::Ok(env.fresh_for_core_ty(ctx, fun, out_ty)); }
            if t == e { return Result::Ok(t); }
            let k = cs_term_kind(ctx, env, t);
            let mut built: Option<TermId> = Option::None;
            if k == cs_term_kind(ctx, env, e) && (k == CS_NAT || k == CS_BOOL || k == CS_LIST) {
                let cp: Option<TermId> = match env.lookup_bool_prop(c) {
                    Option::Some(bp) => if bp.exact { bp.true_opt() } else { Option::None },
                    Option::None => Option::None,
                };
                if let Option::Some(p) = cp {
                    if let Option::Some(dec) = ctx.build_decidable(p, 16u32) {
                        let ty = if k == CS_NAT {
                            ctx.base.nat_ty
                        } else if k == CS_BOOL {
                            ctx.base.bool_ty
                        } else {
                            ctx.arena.app(ctx.base.list_0, ctx.base.nat_ty)
                        };
                        let r = ctx.mk_app5(ctx.base.ite_1, ty, p, dec, t, e);
                        if let Option::Some(ow) = core_ty_word(fun, out_ty) { env.assume_word_range(ctx, r, ow); }
                        built = Option::Some(r);
                    }
                }
            }
            match built {
                Option::Some(r) => r,
                Option::None => env.fresh_for_core_ty(ctx, fun, out_ty),
            }
        }
        CoreOp::FnRef(g) => {
            // Indirect calls cannot establish `requires` or termination of their target.
            let mut has_req = false;
            if let Option::Some(gi) = lookup_core_fun_idx(core_out, g) {
                let gfun = &core_out.prog.funs.entries[gi].1;
                if gfun.spec.contract.pre.len() > 0usize { has_req = true; }
                let recursive = prog.recursive[gi] && prog.scc[gi] == prog.scc[wf.fi];
                if !wf.has_div && (gfun.spec.contract.rows.has_div || recursive) {
                    let name = wf.name.clone();
                    return Result::Err(walk_err(name.as_str(), "a `div` or recursive function used as a value in a non-`div` function"));
                }
            }
            for i in 0usize..core_out.prog.externs.entries.len() {
                if core_out.prog.externs.entries[i].0.raw() == g.raw()
                    && core_out.prog.externs.entries[i].1.contract.pre.len() > 0usize
                {
                    has_req = true;
                }
            }
            if has_req {
                let name = wf.name.clone();
                return Result::Err(walk_err(name.as_str(), "a function with `requires` cannot be used as a value"));
            }
            env.fresh_for_core_ty(ctx, fun, out_ty)
        }
        _ => env.fresh_for_core_ty(ctx, fun, out_ty),
    };
    Result::Ok(res)
}

// ---- Walker: calls --------------------------------------------------------------------------------

fn walk_item_of(core_out: &CoreElabOutput, fid: FunId) -> Option<HirItemId> {
    for i in 0usize..core_out.item_funs.len() {
        if core_out.item_funs[i].1 == fid { return Option::Some(core_out.item_funs[i].0); }
    }
    Option::None
}

fn walk_ret_parts(hir: &HirArena, core_out: &CoreElabOutput, fid: FunId) -> usize {
    let Option::Some(item) = walk_item_of(core_out, fid) else { return 1usize; };
    match &hir.item(item).kind {
        HirItemKind::Fn { ret_parts, .. } => ret_parts.len(),
        _ => 1usize,
    }
}

fn walk_ret_ty(core_out: &CoreElabOutput, fid: FunId) -> Option<TyIx> {
    for i in 0usize..core_out.fn_ret_meta.len() {
        if core_out.fn_ret_meta[i].0 == fid { return Option::Some(core_out.fn_ret_meta[i].2); }
    }
    Option::None
}

fn walk_mut_params(core_out: &CoreElabOutput, fid: FunId) -> Vec<usize> with Alloc {
    let mut out = Vec::<usize>::new();
    for i in 0usize..core_out.fn_mut_params.len() {
        if core_out.fn_mut_params[i].0 != fid { continue; }
        for j in 0usize..core_out.fn_mut_params[i].1.len() { out.push(core_out.fn_mut_params[i].1[j]); }
        break;
    }
    out
}

/// Source parameter indices of the erased ghost parameters of `fid`, in ghost slot order.
fn walk_ghost_srcs(core_out: &CoreElabOutput, fid: FunId) -> Vec<usize> with Alloc {
    let mut out = Vec::<usize>::new();
    for i in 0usize..core_out.fn_ghost_params.len() {
        if core_out.fn_ghost_params[i].0 != fid { continue; }
        for j in 0usize..core_out.fn_ghost_params[i].1.len() { out.push(core_out.fn_ghost_params[i].1[j]); }
        break;
    }
    out
}

/// An arbitrary value for source parameter `src` of `fid`.
fn walk_ghost_fresh(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    fid: FunId,
    src: usize,
    env: &mut CoreEnv,
) -> TermId with Alloc + div {
    let mut ty = ctx.base.nat_ty;
    if let Option::Some(item) = walk_item_of(core_out, fid) {
        if let HirItemKind::Fn { params, .. } = &hir.item(item).kind {
            if src < params.len() {
                ty = hir_ty_to_cic_ty_cs(ctx, hir, hir.local(params[src]).ty, 24u32);
            }
        }
    }
    env.fresh_var(ctx, ty)
}

fn walk_ghost_params(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    fid: FunId,
    env: &mut CoreEnv,
) -> Vec<TermId> with Alloc + div {
    let srcs = walk_ghost_srcs(core_out, fid);
    let mut out = Vec::<TermId>::with_capacity(srcs.len());
    for i in 0usize..srcs.len() { out.push(walk_ghost_fresh(ctx, hir, core_out, fid, srcs[i], env)); }
    out
}

/// Ghost arguments of the call at `pt` to `g` of program `(ghir, gcore)`; an unwritten or
/// unexpressible one is arbitrary.
fn walk_call_ghosts(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    pt: Pt,
    ghir: &HirArena,
    gcore: &CoreElabOutput,
    g: FunId,
) -> Vec<TermId> with Alloc + div {
    let srcs = walk_ghost_srcs(gcore, g);
    let mut out = Vec::<TermId>::with_capacity(srcs.len());
    for i in 0usize..srcs.len() {
        let mut v: Option<TermId> = Option::None;
        for k in 0usize..core_out.ghost_call_args.len() {
            let ga = &core_out.ghost_call_args[k];
            if ga.fid == wf.fid && ga.pt == pt && ga.arg_idx == srcs[i] {
                v = walk_value(ctx, hir, core_out, fun, wf, env, vals, &ga.expr);
                break;
            }
        }
        match v {
            Option::Some(t) => out.push(t),
            Option::None => out.push(walk_ghost_fresh(ctx, ghir, gcore, g, srcs[i], env)),
        }
    }
    out
}

/// Appends the `Nat` components of a `decreases` expression (tuples are lexicographic).
fn walk_measure_part(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    e: &CoreExpr,
    out: &mut Vec<TermId>,
    fuel: u32,
) -> bool with Alloc + div
    decreases fuel
{
    if fuel == 0u32 { return false; }
    if let CoreExpr::Op(SpecOp::WordOp(CoreOp::Make(_, _)), args) = e {
        if args.len() >= 2usize {
            for i in 0usize..args.len() {
                if !walk_measure_part(ctx, hir, core_out, tf, wf, env, vals, &args[i], out, fuel - 1u32) { return false; }
            }
            return true;
        }
    }
    // A measure need not be defined as machine arithmetic is: any `Nat` function of the state that
    // strictly decreases proves termination.
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let Option::Some(v) = cs_val(ctx, hir, core_out, tf, env, vals, &mut qb, e, false, 64u32) else { return false; };
    if cs_term_kind(ctx, env, v) != CS_NAT { return false; }
    out.push(v);
    true
}

/// The `decreases` components of `measure`, or `None` if one is not a `Nat` expression.
fn walk_measure(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    measure: &Vec<CoreExpr>,
) -> Option<Vec<TermId>> with Alloc + div {
    let mut out = Vec::<TermId>::new();
    for i in 0usize..measure.len() {
        if !walk_measure_part(ctx, hir, core_out, tf, wf, env, vals, &measure[i], &mut out, 8u32) { return Option::None; }
    }
    if out.len() == 0usize { return Option::None; }
    Option::Some(out)
}

/// The function-level `decreases` of `fid` over `vals`.
fn walk_fn_measure(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    fid: FunId,
) -> Option<Vec<TermId>> with Alloc + div {
    for i in 0usize..core_out.fn_decreases.len() {
        if core_out.fn_decreases[i].0 == fid {
            return walk_measure(ctx, hir, core_out, tf, wf, env, vals, &core_out.fn_decreases[i].1);
        }
    }
    Option::None
}

/// Proves `new` lexicographically below `old`.
fn walk_decrease(
    ctx: &mut SpecElabCtx,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    new: &Vec<TermId>,
    old: &Vec<TermId>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let n = new.len();
    if n == 0usize || n != old.len() {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "`decreases` measures do not match"));
    }
    let last = n - 1usize;
    for i in 0usize..last {
        walk_assume_below(ctx, env, new[i], old[i]);
        let lt = ctx.mk_app2(ctx.base.nat_lt, new[i], old[i]);
        if walk_try_prove(ctx, wf, env, "decreases", lt) { return Result::Ok(()); }
        let le = ctx.mk_app2(ctx.base.nat_le, new[i], old[i]);
        walk_prove_term(ctx, wf, env, "decreases", le)?;
    }
    walk_assume_below(ctx, env, new[last], old[last]);
    let lt = ctx.mk_app2(ctx.base.nat_lt, new[last], old[last]);
    walk_prove_term(ctx, wf, env, "decreases", lt)
}

/// Assumes `new < old` when the lemma for its shape proves it (see `walk_below_lemma`).
fn walk_assume_below(ctx: &mut SpecElabCtx, env: &mut CoreEnv, new: TermId, old: TermId) with Alloc + div {
    if let Option::Some(pf) = walk_below_lemma(ctx, &mut env.st, new, old) {
        let lt = ctx.mk_app2(ctx.base.nat_lt, new, old);
        ctx.assume_hyp(&mut env.st, pf, lt, 4u32);
    }
}

/// A proof of `prop` from the facts of `st`, if the search finds one.
fn walk_fact(ctx: &mut SpecElabCtx, st: &mut ProofState, prop: TermId) -> Option<TermId> with Alloc + div {
    match ctx.prove_goal(st, prop, 8u32) {
        Result::Ok(p) => Option::Some(p),
        Result::Err(_) => Option::None,
    }
}

/// A proof of `new < old` for the two loop measures the search cannot do alone: a quotient
/// `a / k < a` (`0 < a`, `1 < k`), and a difference `a2 - b2 < a - b` whose bounds move towards
/// each other (`a2 <= a`, `b < b2`, `b2 <= a2`). The premises are proved from `st`.
fn walk_below_lemma(ctx: &mut SpecElabCtx, st: &mut ProofState, new: TermId, old: TermId) -> Option<TermId>
    with Alloc + div
{
    let (nh, na) = ctx.unfold_app_head(new);
    if na.len() != 2usize { return Option::None; }
    let TermNode::Const { name, .. } = ctx.arena.term_node(nh) else { return Option::None; };
    let (a2, b2) = (na[0usize], na[1usize]);
    let (le, lt, add) = (ctx.base.nat_le, ctx.base.nat_lt, ctx.base.nat_add);
    if name == ctx.base.nm_nat_div && ctx.is_def_eq(a2, old) {
        let (zero, one) = (ctx.arena.nat_lit(0u64), ctx.arena.nat_lit(1u64));
        let pos = ctx.mk_app2(lt, zero, a2);
        let h_pos = walk_fact(ctx, st, pos)?;
        let big = ctx.mk_app2(lt, one, b2);
        let h_big = walk_fact(ctx, st, big)?;
        let lemma_name = ctx.arena.intern_name(&Name::str2("Nat", "div_lt_self"));
        let lemma = ctx.arena.const_term(lemma_name, &[]);
        return Option::Some(ctx.mk_app4(lemma, a2, b2, h_pos, h_big));
    }
    if name != ctx.base.nm_nat_sub { return Option::None; }
    let (oh, oa) = ctx.unfold_app_head(old);
    if oa.len() != 2usize { return Option::None; }
    let TermNode::Const { name: old_name, .. } = ctx.arena.term_node(oh) else { return Option::None; };
    if old_name != ctx.base.nm_nat_sub { return Option::None; }
    let (a, b) = (oa[0usize], oa[1usize]);
    let p1 = ctx.mk_app2(le, a2, a);
    let h_a = walk_fact(ctx, st, p1)?;
    let p2 = ctx.mk_app2(lt, b, b2);
    let h_b = walk_fact(ctx, st, p2)?;
    let p3 = ctx.mk_app2(le, b2, a2);
    let h_in = walk_fact(ctx, st, p3)?;
    // `b < a`, so `(a - b) + b = a`; `(a2 - b2) + b2 = a2`.
    let b_lt_a2 = ctx.mk_app5(ctx.base.nat_lt_of_lt_of_le, b, b2, a2, h_b, h_in);
    let b_lt_a = ctx.mk_app5(ctx.base.nat_lt_of_lt_of_le, b, a2, a, b_lt_a2, h_a);
    let b_le_a = ctx.mk_app3(ctx.base.nat_le_of_succ_le, b, a, b_lt_a);
    let e_new = ctx.mk_app3(ctx.base.nat_sub_add_cancel, a2, b2, h_in);
    let e_old = ctx.mk_app3(ctx.base.nat_sub_add_cancel, a, b, b_le_a);
    let d2 = ctx.mk_app2(ctx.base.nat_sub, a2, b2);
    let d = ctx.mk_app2(ctx.base.nat_sub, a, b);
    let nat = ctx.base.nat_ty;
    let (sum_new, sum_old) = (ctx.mk_app2(add, d2, b2), ctx.mk_app2(add, d, b));
    // `(a2 - b2) + b2 <= (a - b) + b`, by rewriting `a2 <= a` along the two cancellations.
    let (fx, x) = ctx.fresh_fvar();
    let le_x_a = ctx.mk_app2(le, x, a);
    let m1 = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fx, le_x_a);
    let back_new = ctx.mk_eq_symm(nat, sum_new, a2, e_new);
    let t1 = ctx.mk_eq_ndrec(nat, a2, m1, h_a, sum_new, back_new);
    let (fy, y) = ctx.fresh_fvar();
    let le_new_y = ctx.mk_app2(le, sum_new, y);
    let m2 = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fy, le_new_y);
    let back_old = ctx.mk_eq_symm(nat, sum_old, a, e_old);
    let t2 = ctx.mk_eq_ndrec(nat, a, m2, t1, sum_old, back_old);
    // `(a2 - b2) + b < (a2 - b2) + b2 <= (a - b) + b`.
    let sb = ctx.arena.app(ctx.base.nat_succ, b);
    let s1 = ctx.mk_app4(ctx.base.nat_add_le_add_left, sb, b2, h_b, d2);
    let d2_b = ctx.mk_app2(add, d2, b);
    let s2 = ctx.mk_app5(ctx.base.nat_lt_of_lt_of_le, d2_b, sum_new, sum_old, s1, t2);
    Option::Some(ctx.mk_app4(ctx.helpers.nat_lt_of_add_lt_add_right, d2, d, b, s2))
}

/// Binds `result`, or its parts for a multi-value return.
fn walk_results(
    ctx: &mut SpecElabCtx,
    env: &mut CoreEnv,
    tf: &FunArena<CoreDX>,
    ret: TermId,
    rty: Option<TyIx>,
    parts: usize,
    result: &mut Vec<TermId>,
    result_tys: &mut Vec<TyIx>,
) with Alloc + div {
    let untyped = TyIx::new(4294967295u32);
    if parts <= 1usize {
        result.push(ret);
        result_tys.push(match rty { Option::Some(t) => t, Option::None => untyped });
        return;
    }
    let qb = Vec::<(u32, TermId, TermId)>::new();
    for k in 0usize..parts {
        match cs_field(ctx, tf, env, &qb, ret, rty, u32::truncate(k)) {
            Option::Some((f, fty)) => {
                result.push(f);
                result_tys.push(match fty { Option::Some(t) => t, Option::None => untyped });
            }
            Option::None => {
                // An unconstrained value: facts about it are vacuous and goals unprovable.
                result.push(env.fresh_var(ctx, ctx.base.nat_ty));
                result_tys.push(untyped);
            }
        }
    }
}

/// Counts a declaration whose `ensures` is assumed without proof, once.
fn walk_trust(wf: &mut WalkFn, raw: u64) with Alloc {
    for i in 0usize..wf.trusted.len() {
        if wf.trusted[i] == raw { return; }
    }
    wf.trusted.push(raw);
}

/// Does `e` read an entry value `old(x)`?
fn walk_mentions_old(e: &CoreExpr, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 { return true; }
    match e {
        CoreExpr::Old(_) => true,
        CoreExpr::Val(_) | CoreExpr::Result(_) => false,
        CoreExpr::Op(_, args) | CoreExpr::Call(_, args) => {
            for i in 0usize..args.len() {
                if walk_mentions_old(&args[i], fuel - 1u32) { return true; }
            }
            false
        }
    }
}

/// Does `e` read the post-call value of a `&mut` argument, which the caller does not know here?
fn walk_mentions_mut(e: &CoreExpr, muts: &Vec<usize>, tf: &FunArena<CoreDX>, a_tys: &Vec<TyIx>, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 { return true; }
    let next = fuel - 1u32;
    match e {
        CoreExpr::Val(CoreOpnd::Param(k)) => {
            for i in 0usize..muts.len() {
                if muts[i] == *k as usize { return true; }
            }
            false
        }
        CoreExpr::Val(_) | CoreExpr::Old(_) | CoreExpr::Result(_) => false,
        CoreExpr::Op(op, args) => {
            // Slice and array lengths are fixed.
            if let SpecOp::WordOp(CoreOp::Len) = op {
                if args.len() == 1usize {
                    if let CoreExpr::Val(CoreOpnd::Param(k)) = &args[0usize] {
                        let ki = *k as usize;
                        if ki < a_tys.len() {
                            match tf.spec.types.get(a_tys[ki].index() as usize) {
                                Option::Some(TyShape::Slice(_)) | Option::Some(TyShape::Arr(_, _)) => return false,
                                _ => {}
                            }
                        }
                    }
                }
            }
            for i in 0usize..args.len() {
                if walk_mentions_mut(&args[i], muts, tf, a_tys, next) { return true; }
            }
            false
        }
        CoreExpr::Call(_, args) => {
            for i in 0usize..args.len() {
                if walk_mentions_mut(&args[i], muts, tf, a_tys, next) { return true; }
            }
            false
        }
    }
}

/// A call to a function outside this program: an extern or body-less function of this unit
/// has its `requires` proven here and, for an extern, its `ensures` assumed as a trusted
/// declaration counted in the report. A callee of another crate with no declaration here has
/// nothing checked and nothing assumed.
fn walk_extern_contract(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    pt: Pt,
    raw: u64,
    assume_post: bool,
    a: &Vec<TermId>,
    a_tys: &Vec<TyIx>,
    outs: &Vec<TermId>,
    out_tys: &Vec<TyIx>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let no_ghosts = Vec::<TermId>::new();
    let mut pv = walk_callee_vals(a.as_slice(), a_tys.as_slice(), no_ghosts.as_slice());
    if outs.len() > 0usize && out_tys.len() > 0usize {
        pv.result.push(outs[0usize]);
        pv.result_tys.push(out_tys[0usize]);
    }
    for i in 0usize..core_out.prog.externs.entries.len() {
        if core_out.prog.externs.entries[i].0.raw() != raw { continue; }
        let esig = &core_out.prog.externs.entries[i].1;
        let cv = walk_callee_vals(a.as_slice(), a_tys.as_slice(), no_ghosts.as_slice());
        // Extern contracts are not checked here: a `view()` in one stays a handle, not contents.
        // An error below aborts the walk, so the flag needs no reset on those paths.
        let contents_were_off = env.contents_off;
        env.contents_off = true;
        for ci in 0usize..esig.contract.pre.len() {
            walk_prove(ctx, hir, core_out, fun, wf, env, &cv, &esig.contract.pre[ci].expr, "pre", "extern `requires`", 32u32)?;
        }
        if assume_post && esig.contract.post.len() > 0usize {
            walk_trust(wf, raw);
            let muts = walk_mut_params(core_out, FunId::from_raw(raw));
            for ci in 0usize..esig.contract.post.len() {
                let mut parts = Vec::<CoreExpr>::new();
                walk_conjuncts(&esig.contract.post[ci].expr, &mut parts, 32u32);
                for j in 0usize..parts.len() {
                    // `pv` has only the pre-call arguments, for `x` as for `old(x)`, and `muts`
                    // names no `&mut` parameter of an extern: a clause relating the two would
                    // be assumed about one value.
                    if !walk_mentions_old(&parts[j], 32u32) && !walk_mentions_mut(&parts[j], &muts, fun, a_tys, 32u32) {
                        walk_assume_trusted(ctx, hir, core_out, fun, wf, env, &pv, &parts[j], 32u32);
                    }
                }
            }
        }
        env.contents_off = contents_were_off;
        return Result::Ok(());
    }
    Result::Ok(())
}

/// A call to a function of this program, or of another program of the run (`linked`): its
/// `requires` is proven here, its `ensures` proven when it is walked, and recursion in a non-`div`
/// function must decrease (`link_core_programs` refuses it across programs).
fn walk_direct(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    prog: &WalkProg,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    pt: Pt,
    ghir: &HirArena,
    gcore: &CoreElabOutput,
    linked: bool,
    gi: usize,
    g: FunId,
    a: &Vec<TermId>,
    outs: &Vec<TermId>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let gfun = &gcore.prog.funs.entries[gi].1;
    let Option::Some(gebi) = lookup_core_block_idx(gfun, gfun.entry) else {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "callee has no entry block"));
    };
    let g_tys = cs_copy_tys(gfun.blocks.entries[gebi].1.params.as_slice());
    if a.len() != g_tys.len() {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "call arity mismatch"));
    }
    if !wf.has_div && gfun.spec.contract.rows.has_div {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "call to a `div` function from a non-`div` function"));
    }
    let gh = walk_call_ghosts(ctx, hir, core_out, wf, fun, env, vals, pt, ghir, gcore, g);
    let cv = walk_callee_vals(a.as_slice(), g_tys.as_slice(), gh.as_slice());
    let gname = short_fn_name_from_core(gcore, g, gi);
    // The model may have proved them all here, over values this walk cannot express.
    let modelled = ctx.model_proofs.has_assert(wf.fid.raw(), call_pre_key(pt));
    for ci in 0usize..gfun.spec.contract.pre.len() {
        let mut what = String::from_str("callee `requires` of `");
        what.push_str(gname.as_str());
        what.push('`');
        if let Result::Err(e) = walk_prove(ctx, ghir, gcore, gfun, wf, env, &cv, &gfun.spec.contract.pre[ci].expr, "pre", what.as_str(), 32u32) {
            if !modelled { return Result::Err(e); }
        }
    }
    if wf.opts.callee_ok_if && (wf.opts.callee_may_trap || gfun.spec.contract.rows.has_trap) {
        if gfun.spec.contract.ok_if.len() == 0usize {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "call to a `trap` function without `ok_if`"));
        }
        for ci in 0usize..gfun.spec.contract.ok_if.len() {
            walk_prove(ctx, ghir, gcore, gfun, wf, env, &cv, &gfun.spec.contract.ok_if[ci].expr, "ok_if", "callee `ok_if`", 32u32)?;
        }
    }
    if !linked && !wf.has_div && prog.recursive[gi] && prog.scc[gi] == prog.scc[wf.fi] {
        let m = walk_fn_measure(ctx, hir, core_out, gfun, wf, env, &cv, g);
        let Option::Some(m) = m else {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "recursive call without a usable `decreases`"));
        };
        let old = cs_copy_terms(wf.measure.as_slice());
        walk_decrease(ctx, wf, env, &m, &old)?;
    }
    let npost = gfun.spec.contract.post.len();
    if npost == 0usize { return Result::Ok(()); }
    let muts = walk_mut_params(gcore, g);
    let mut pp = cs_copy_terms(a.as_slice());
    for mi in 0usize..muts.len() {
        if muts[mi] >= pp.len() || 1usize + mi >= outs.len() { return Result::Ok(()); }
        pp[muts[mi]] = outs[1usize + mi];
    }
    let mut result = Vec::<TermId>::new();
    let mut result_tys = Vec::<TyIx>::new();
    if outs.len() > 0usize {
        let parts = walk_ret_parts(ghir, gcore, g);
        walk_results(ctx, env, gfun, outs[0usize], walk_ret_ty(gcore, g), parts, &mut result, &mut result_tys);
    }
    let pv = CsVals {
        p: pp,
        p_tys: cs_copy_tys(g_tys.as_slice()),
        old: cs_copy_terms(a.as_slice()),
        old_tys: cs_copy_tys(g_tys.as_slice()),
        gh: cs_copy_terms(gh.as_slice()),
        result,
        result_tys,
        res: Vec::new(),
        res_tys: Vec::new(),
    };
    for ci in 0usize..npost {
        cs_assume(ctx, ghir, gcore, gfun, env, &pv, &gfun.spec.contract.post[ci].expr, true, 32u32);
    }
    Result::Ok(())
}

/// The other program of the run that defines `g`: a call linked to it.
fn walk_peer_fun(peer_hirs: &[HirArena], peer_cores: &[CoreElabOutput], g: FunId) -> Option<(usize, usize)> {
    for q in 0usize..peer_cores.len() {
        if q >= peer_hirs.len() { break; }
        if let Option::Some(gi) = lookup_core_fun_idx(&peer_cores[q], g) { return Option::Some((q, gi)); }
    }
    Option::None
}

fn walk_call(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    peer_hirs: &[HirArena],
    peer_cores: &[CoreElabOutput],
    prog: &WalkProg,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    pt: Pt,
    callee: Callee,
    a: &Vec<TermId>,
    a_tys: &Vec<TyIx>,
    out_tys: &Vec<TyIx>,
) -> Result<Vec<TermId>, SpecElabErr> with Alloc + div {
    let mut outs = Vec::<TermId>::with_capacity(out_tys.len());
    for i in 0usize..out_tys.len() { outs.push(env.fresh_for_core_ty(ctx, fun, out_tys[i])); }
    match callee {
        Callee::Direct(g) => {
            if let Option::Some(gi) = lookup_core_fun_idx(core_out, g) {
                walk_direct(ctx, hir, core_out, prog, wf, fun, env, vals, pt, hir, core_out, false, gi, g, a, &outs)?;
            } else if let Option::Some((q, gi)) = walk_peer_fun(peer_hirs, peer_cores, g) {
                walk_direct(ctx, hir, core_out, prog, wf, fun, env, vals, pt, &peer_hirs[q], &peer_cores[q], true, gi, g, a, &outs)?;
            } else {
                // Cross-crate calls and body-less trait methods, whose implementations are not
                // checked against the declared `ensures`.
                walk_extern_contract(ctx, hir, core_out, wf, fun, env, pt, g.raw(), false, a, a_tys, &outs, out_tys)?;
            }
        }
        Callee::Extern(e) => {
            walk_extern_contract(ctx, hir, core_out, wf, fun, env, pt, e.raw(), true, a, a_tys, &outs, out_tys)?;
        }
    }
    Result::Ok(outs)
}

// ---- Walker: program points and block bodies -------------------------------------------------------

/// Did the functional model prove the `assert` at `pt`?
/// Assumes the theorems named by the `by` hints of an `assert`.
fn walk_assert_hints(ctx: &mut SpecElabCtx, names: &Vec<String>, st: &mut ProofState) with Alloc + div {
    for ui in 0usize..names.len() {
        let hint = last_path_seg(names[ui].as_str());
        for di in 0usize..ctx.decls.len() {
            if let crate::spec_elab::SpecDecl::Thm { name, ty, .. } = &ctx.decls[di] {
                let tnm = *name;
                let tty = *ty;
                let mat = ctx.arena.names().materialize(tnm);
                let lstr = hir_name_to_string(&mat);
                if last_path_seg(lstr.as_str()) == hint {
                    let lpf = ctx.arena.const_term(tnm, &[]);
                    ctx.assume_hyp(st, lpf, tty, 4u32);
                }
            }
        }
    }
}

/// Every obligation attached to program point `pt`, evaluated before the instruction there.
fn walk_point(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    call_args: &Vec<TermId>,
    call_tys: &Vec<TyIx>,
    pt: Pt,
) -> Result<(), SpecElabErr> with Alloc + div {
    for i in 0usize..core_out.ghost_defs.len() {
        let gd = &core_out.ghost_defs[i];
        if gd.fid != wf.fid || gd.pt != pt { continue; }
        // An unexpressible snapshot stays unbound, so clauses reading it fail to lower.
        if let Option::Some(v) = walk_value(ctx, hir, core_out, fun, wf, env, vals, &gd.expr) {
            env.snaps.push((gd.slot, v));
        }
    }
    // What the calls in ghost code owe comes before the `assert`s here, which may state what those
    // calls make. The model may have proved it, over values and lemma facts this walk cannot
    // express; its proofs at a loop head are not trusted to be inductive.
    let inner = lookup_core_head_idx(fun, pt.blk).is_none();
    for i in 0usize..core_out.point_pres.len() {
        if core_out.point_pres[i].0 != wf.fid || core_out.point_pres[i].1 != pt { continue; }
        let modelled = inner && ctx.model_proofs.has_assert(wf.fid.raw(), point_pre_key(i));
        if let Result::Err(e) = walk_prove(ctx, hir, core_out, fun, wf, env, vals, &core_out.point_pres[i].2, "call_pre", "the `requires` of a call in ghost code", 32u32) {
            if !modelled { return Result::Err(e); }
        }
    }
    for i in 0usize..core_out.lemma_pres.len() {
        if core_out.lemma_pres[i].0 != wf.fid || core_out.lemma_pres[i].1 != pt { continue; }
        let modelled = inner && ctx.model_proofs.has_assert(wf.fid.raw(), lemma_pre_key(i));
        if let Result::Err(e) = walk_prove(ctx, hir, core_out, fun, wf, env, vals, &core_out.lemma_pres[i].3, "call_pre", "the `requires` of a lemma call", 32u32) {
            if !modelled { return Result::Err(e); }
        }
    }
    for i in 0usize..core_out.point_asserts.len() {
        let pa = &core_out.point_asserts[i];
        if pa.fid != wf.fid || pa.pt != pt || pa.is_lemma { continue; }
        // The model's proof of this `assert` may already be part of its recorded theorem.
        let modelled = ctx.model_proofs.has_assert(wf.fid.raw(), i);
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(p) = cs_prop(ctx, hir, core_out, fun, env, vals, &mut qb, &pa.expr, false, 64u32) else {
            if modelled || wf.refused { continue; }
            let name = wf.name.clone();
            let e = walk_err(name.as_str(), "`assert` cannot be expressed in the Core0 safety fragment");
            return Result::Err(assert_told_cs(ctx, e, name.as_str(), pa.src_at, "the walk cannot express this `assert`, and the function model has no proof of it"));
        };
        let mut tenv = env.clone_env();
        walk_assert_hints(ctx, &pa.unfold_names, &mut tenv.st);
        if let Result::Err(e) = walk_prove_term(ctx, wf, &mut tenv, "assert", p) {
            // Nothing is assumed here that this walk did not prove.
            if modelled || wf.refused { continue; }
            let name = wf.name.clone();
            return Result::Err(assert_told_cs(ctx, e, name.as_str(), pa.src_at, "this `assert` was not proved"));
        }
        if let Result::Err(e) = walk_prove_defined(ctx, hir, core_out, fun, wf, &mut tenv, vals, &pa.expr, "assert", "`assert`") {
            if modelled || wf.refused { continue; }
            let name = wf.name.clone();
            return Result::Err(assert_told_cs(ctx, e, name.as_str(), pa.src_at, "the definedness of this `assert` was not proved"));
        }
        let mut parts = Vec::<TermId>::new();
        collect_conjuncts_cs(ctx, p, &mut parts, 32u32);
        for k in 0usize..parts.len() { let _ = env.assume_prop(ctx, parts[k]); }
    }
    for i in 0usize..core_out.make_invariants.len() {
        if core_out.make_invariants[i].0 != wf.fid || core_out.make_invariants[i].1 != pt { continue; }
        walk_prove(ctx, hir, core_out, fun, wf, env, vals, &core_out.make_invariants[i].2, "inv_make", "struct invariant", 32u32)?;
    }
    Result::Ok(())
}

/// Erased ghost fields of the aggregate `r` built at `pt`.
fn walk_ghost_fields(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    vals: &CsVals,
    pt: Pt,
    r: TermId,
) with Alloc + div {
    for i in 0usize..core_out.ghost_field_exprs.len() {
        if core_out.ghost_field_exprs[i].0 != wf.fid || core_out.ghost_field_exprs[i].1 != pt { continue; }
        let fidx = u32::truncate(core_out.ghost_field_exprs[i].2);
        let e = &core_out.ghost_field_exprs[i].3;
        let v = match walk_value(ctx, hir, core_out, fun, wf, env, vals, e) {
            Option::Some(v) => v,
            Option::None => env.fresh_var(ctx, ctx.base.nat_ty),
        };
        let vty = match cs_expr_ty(fun, vals, e, 32u32) {
            Option::Some(t) => t,
            Option::None => TyIx::new(4294967295u32),
        };
        env.fields.push(CoreFieldVal { base_term: r, field_idx: fidx, val_term: v, val_ty: vty });
        let slots = match cs_make_slots(env, r) { Option::Some(n) => n, Option::None => 0u32 };
        env.makes.push((r, if fidx + 1u32 > slots { fidx + 1u32 } else { slots }));
    }
}

/// Is instruction `ii` of block `bi` the counter increment of an inclusive range `for` whose bound
/// is proven below the maximum?
fn walk_is_incl_step(fun: &FunArena<CoreDX>, bi: usize, ii: usize, heads: &Vec<Option<WalkHead>>) -> bool {
    let blk = &fun.blocks.entries[bi].1;
    if ii + 1usize != blk.body.len() { return false; }
    let CoreTerm::Jump(edge) = &blk.term else { return false; };
    let Option::Some(tbi) = lookup_core_block_idx(fun, edge.to) else { return false; };
    let Option::Some(head) = &heads[tbi] else { return false; };
    if head.range_incl.is_none() { return false; }
    let mut slot: usize = 0usize;
    for k in 0usize..ii { slot += blk.body[k].1.len(); }
    if edge.args.len() < 1usize { return false; }
    let Opnd::Res(r) = &edge.args[0usize] else { return false; };
    if *r as usize != slot { return false; }
    let Inst::Op(tagged, args) = &blk.body[ii].0 else { return false; };
    if args.len() != 2usize { return false; }
    let counter = match &args[0usize] { Opnd::Param(k) => *k == 0u32, _ => false };
    let one = match &args[1usize] { Opnd::Lit(Val::Word(_, n)) => *n == 1u64, _ => false };
    let add = match tagged.op { CoreOp::Wrap(Bin::Add, _, _) => true, _ => false };
    counter && one && add
}

/// Executes the instructions of block `bi`, returning its result slots and their types.
fn walk_body(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    peer_hirs: &[HirArena],
    peer_cores: &[CoreElabOutput],
    prog: &WalkProg,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    bi: usize,
    env: &mut CoreEnv,
    params: &Vec<TermId>,
    heads: &Vec<Option<WalkHead>>,
    results: &mut Vec<TermId>,
    res_tys: &mut Vec<TyIx>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let blk_id = fun.blocks.entries[bi].0;
    let blk = &fun.blocks.entries[bi].1;
    let nb = blk.body.len();
    for ii in 0usize..nb + 1usize {
        let pt = Pt::new(blk_id, u32::truncate(ii));
        let mut call_args = Vec::<TermId>::new();
        let mut call_tys = Vec::<TyIx>::new();
        if ii < nb {
            if let Inst::Call(_, args) = &blk.body[ii].0 {
                for k in 0usize..args.len() {
                    let name = wf.name.clone();
                    call_args.push(walk_opnd(ctx, name.as_str(), &args[k], params, results)?);
                    call_tys.push(core_opnd_ty(blk, &args[k]));
                }
            }
        }
        let vals = walk_vals(wf, blk.params.as_slice(), params.as_slice(), results.as_slice(), res_tys.as_slice());
        walk_point(ctx, hir, core_out, wf, fun, env, &vals, &call_args, &call_tys, pt)?;
        if ii == nb { break; }
        let out_tys = &blk.body[ii].1;
        let n_outs = out_tys.len();
        // The write-back of a `&mut` borrow: an unknown new value.
        if let Option::Some(keeps_len) = lookup_mut_havoc(core_out, wf.fid, pt) {
            if n_outs >= 1usize {
                let r = env.fresh_for_core_ty(ctx, fun, out_tys[0usize]);
                if keeps_len {
                    if let Inst::Op(_, args) = &blk.body[ii].0 {
                        if args.len() >= 2usize {
                            let name = wf.name.clone();
                            let old = walk_opnd(ctx, name.as_str(), &args[1usize], params, results)?;
                            env.assume_same_len(ctx, r, old);
                        }
                    }
                } else if ii > 0usize {
                    if let Inst::Call(Callee::Extern(eid), cargs) = &blk.body[ii - 1usize].0 {
                        let epath = lookup_extern_path(core_out, wf.fid, eid.raw());
                        if epath.as_str() == "std::alloc::vec::Vec::push" && cargs.len() == 2usize {
                            let name = wf.name.clone();
                            let old = walk_opnd(ctx, name.as_str(), &cargs[0usize], params, results)?;
                            // As in the model: `r` is longer only if it is the receiver.
                            if let Inst::Op(_, hargs) = &blk.body[ii].0 {
                                if hargs.len() == 3usize && walk_opnd(ctx, name.as_str(), &hargs[1usize], params, results)? == old {
                                    env.assume_push_len(ctx, r, old);
                                    let x = walk_opnd(ctx, name.as_str(), &cargs[1usize], params, results)?;
                                    env.assume_push_contents(ctx, fun, r, old, x, core_opnd_ty(blk, &cargs[1usize]));
                                }
                            }
                        }
                    }
                }
                results.push(r);
                res_tys.push(out_tys[0usize]);
                for oi in 1usize..n_outs {
                    results.push(env.fresh_for_core_ty(ctx, fun, out_tys[oi]));
                    res_tys.push(out_tys[oi]);
                }
            }
            continue;
        }
        match &blk.body[ii].0 {
            Inst::Op(tagged, opnds) => {
                let mut a = Vec::<TermId>::with_capacity(opnds.len());
                for k in 0usize..opnds.len() {
                    let name = wf.name.clone();
                    a.push(walk_opnd(ctx, name.as_str(), &opnds[k], params, results)?);
                }
                let sid = lookup_site_id_at(fun, pt);
                let incl = walk_is_incl_step(fun, bi, ii, heads);
                let out_ty = if n_outs > 0usize { out_tys[0usize] } else { TyIx::new(0u32) };
                let r = walk_op(ctx, core_out, prog, wf, fun, blk, env, tagged.op, opnds, &a, out_ty, sid, incl)?;
                if n_outs >= 1usize {
                    if let CoreOp::Make(_, _) = tagged.op {
                        walk_ghost_fields(ctx, hir, core_out, wf, fun, env, &vals, pt, r);
                    }
                    results.push(r);
                    res_tys.push(out_ty);
                    for oi in 1usize..n_outs {
                        results.push(env.fresh_for_core_ty(ctx, fun, out_tys[oi]));
                        res_tys.push(out_tys[oi]);
                    }
                }
            }
            Inst::Call(callee, opnds) => {
                let mut a = Vec::<TermId>::with_capacity(opnds.len());
                let mut a_tys = Vec::<TyIx>::with_capacity(opnds.len());
                for k in 0usize..opnds.len() {
                    let name = wf.name.clone();
                    a.push(walk_opnd(ctx, name.as_str(), &opnds[k], params, results)?);
                    a_tys.push(core_opnd_ty(blk, &opnds[k]));
                }
                let outs = walk_call(ctx, hir, core_out, peer_hirs, peer_cores, prog, wf, fun, env, &vals, pt, *callee, &a, &a_tys, out_tys)?;
                for oi in 0usize..n_outs {
                    results.push(outs[oi]);
                    res_tys.push(out_tys[oi]);
                }
            }
            Inst::CallInd(_, _) => {
                for oi in 0usize..n_outs {
                    results.push(env.fresh_for_core_ty(ctx, fun, out_tys[oi]));
                    res_tys.push(out_tys[oi]);
                }
            }
        }
    }
    Result::Ok(())
}

// ---- Walker: joins and loop heads -----------------------------------------------------------------

/// Which side of the dominator's branch reaches `join` through predecessor `src`: 1 true, 2 false,
/// 0 both or unknown.
fn walk_side(fun: &FunArena<CoreDX>, cfg: &WalkCfg, dom: usize, join: usize, src: usize) -> u8 with Alloc {
    let CoreTerm::Branch(_, te, fe) = &fun.blocks.entries[dom].1.term else { return 0u8; };
    let Option::Some(t) = lookup_core_block_idx(fun, te.to) else { return 0u8; };
    let Option::Some(f) = lookup_core_block_idx(fun, fe.to) else { return 0u8; };
    if src == dom {
        return if t == join && f != join { 1u8 } else if f == join && t != join { 2u8 } else { 0u8 };
    }
    let from_t = t != join && walk_reaches(cfg, t, src, dom, join);
    let from_f = f != join && walk_reaches(cfg, f, src, dom, join);
    if from_t && !from_f { 1u8 } else if from_f && !from_t { 2u8 } else { 0u8 }
}

fn walk_in_binds(env: &CoreEnv, p: TermId) -> bool {
    for i in 0usize..env.binds.len() {
        if env.binds[i].ty == p { return true; }
    }
    false
}

fn walk_conj(ctx: &mut SpecElabCtx, parts: &Vec<TermId>) -> Option<TermId> with Alloc {
    let mut acc: Option<TermId> = Option::None;
    for i in 0usize..parts.len() {
        acc = match acc {
            Option::None => Option::Some(parts[i]),
            Option::Some(q) => Option::Some(ctx.mk_app2(ctx.base.and_c, q, parts[i])),
        };
    }
    acc
}

/// Reconstructs `&&` / `||` where one edge passes a literal: `hv` is exactly the dominator's
/// condition combined with the other edge's value, when every part survives the join.
fn walk_join_bool(
    ctx: &mut SpecElabCtx,
    fun: &FunArena<CoreDX>,
    cfg: &WalkCfg,
    menv: &mut CoreEnv,
    arrs: &mut Vec<WalkArrival>,
    bi: usize,
    dom: usize,
    cond: TermId,
    pi: usize,
    hv: TermId,
) with Alloc + div {
    let a0 = arrs[0usize].args[pi];
    let a1 = arrs[1usize].args[pi];
    let (lit_i, is_and): (usize, bool) = if a0 == ctx.base.bool_false {
        (0usize, true)
    } else if a1 == ctx.base.bool_false {
        (1usize, true)
    } else if a0 == ctx.base.bool_true {
        (0usize, false)
    } else if a1 == ctx.base.bool_true {
        (1usize, false)
    } else {
        return;
    };
    let oi = 1usize - lit_i;
    let side = walk_side(fun, cfg, dom, bi, arrs[oi].src);
    let lit_side = walk_side(fun, cfg, dom, bi, arrs[lit_i].src);
    if side == 0u8 || lit_side == 0u8 || side == lit_side { return; }
    let c = walk_bool_prop(ctx, menv, cond);
    let g_opt = if side == 1u8 { c.true_opt() } else { c.false_opt() };
    let Option::Some(g) = g_opt else { return; };
    let arg = arrs[oi].args[pi];
    let b = walk_bool_prop(ctx, &arrs[oi].env, arg);
    let bs_opt = if is_and { b.true_opt() } else { b.false_opt() };
    let mut conj = Vec::<TermId>::new();
    push_unique_conjuncts_cs(ctx, g, &mut conj);
    for i in 0usize..arrs[oi].path.len() {
        let p = arrs[oi].path[i];
        if walk_contains(&arrs[lit_i].path, p) { continue; }
        if term_fvars_in_binds(ctx, p, menv.binds.as_slice(), 64u32) { push_unique_conjuncts_cs(ctx, p, &mut conj); }
    }
    let mut bs_ok = false;
    if let Option::Some(bs) = bs_opt {
        if term_fvars_in_binds(ctx, bs, menv.binds.as_slice(), 64u32) {
            push_unique_conjuncts_cs(ctx, bs, &mut conj);
            bs_ok = true;
        }
    }
    let exact = bs_ok && c.exact && b.exact;
    let Option::Some(all) = walk_conj(ctx, &conj) else { return; };
    let other: Option<TermId> = if exact {
        let Option::Some(bs) = bs_opt else { return; };
        let core = ctx.mk_app2(ctx.base.and_c, g, bs);
        Option::Some(ctx.arena.app(ctx.base.not_c, core))
    } else {
        Option::None
    };
    let mut bp = if is_and {
        mk_core_bool_prop(hv, Option::Some(all), other)
    } else {
        mk_core_bool_prop(hv, other, Option::Some(all))
    };
    bp.exact = exact;
    menv.bool_props.push(bp);
}

/// Bounds a joined word by its literal inputs, or by a common upper bound both edges prove.
fn walk_join_word(
    ctx: &mut SpecElabCtx,
    wf: &mut WalkFn,
    menv: &mut CoreEnv,
    arrs: &mut Vec<WalkArrival>,
    pi: usize,
    hv: TermId,
) with Alloc + div {
    let mut all_lits = true;
    let mut lo: u64 = 18446744073709551615u64;
    let mut hi: u64 = 0u64;
    for ai in 0usize..arrs.len() {
        match walk_lit(ctx, arrs[ai].args[pi]) {
            Option::Some(v) => {
                if v < lo { lo = v; }
                if v > hi { hi = v; }
            }
            Option::None => {
                all_lits = false;
                break;
            }
        }
    }
    if all_lits && lo <= hi {
        if lo > 0u64 { let _ = menv.assume_prop(ctx, ctx.mk_app2(ctx.base.nat_le, ctx.arena.nat_lit(lo), hv)); }
        let _ = menv.assume_prop(ctx, ctx.mk_app2(ctx.base.nat_le, hv, ctx.arena.nat_lit(hi)));
        return;
    }
    if arrs.len() != 2usize { return; }
    let a0 = arrs[0usize].args[pi];
    let a1 = arrs[1usize].args[pi];
    let mut cands = Vec::<TermId>::new();
    cands.push(a0);
    cands.push(a1);
    // For `x + k`, the tightest literal bound on `x` shifted by `k`.
    for side in 0usize..2usize {
        let t = if side == 0usize { a0 } else { a1 };
        let (h, args) = ctx.unfold_app_head(t);
        if h != ctx.base.nat_add || args.len() != 2usize { continue; }
        let Option::Some(k) = ctx.try_nat_lit(args[1usize]) else { continue; };
        let base_x = args[0usize];
        let mut best: Option<u64> = Option::None;
        for hi_i in 0usize..menv.st.hyps.len() {
            let (hh, ha) = ctx.unfold_app_head(menv.st.hyps[hi_i].prop_term);
            let TermNode::Const { name, .. } = ctx.arena.term_node(hh) else { continue; };
            if name != ctx.base.nm_nat_le || ha.len() != 2usize || ha[0usize] != base_x { continue; }
            let Option::Some(c) = ctx.try_nat_lit(ha[1usize]) else { continue; };
            best = match best {
                Option::None => Option::Some(c),
                Option::Some(p) => Option::Some(if c < p { c } else { p }),
            };
        }
        if let Option::Some(c) = best {
            if c <= 18446744073709551615u64 - k { cands.push(ctx.arena.nat_lit(c + k)); }
        }
    }
    for ci in 0usize..cands.len() {
        let ub = cands[ci];
        if !term_fvars_in_binds(ctx, ub, menv.binds.as_slice(), 64u32) { continue; }
        let g0 = ctx.mk_app2(ctx.base.nat_le, a0, ub);
        let g1 = ctx.mk_app2(ctx.base.nat_le, a1, ub);
        if walk_quick_prove(ctx, wf, &mut arrs[0usize].env, g0) && walk_quick_prove(ctx, wf, &mut arrs[1usize].env, g1) {
            let _ = menv.assume_prop(ctx, ctx.mk_app2(ctx.base.nat_le, hv, ub));
        }
    }
}

/// Keeps a container length every incoming value shares.
fn walk_join_len(ctx: &mut SpecElabCtx, menv: &mut CoreEnv, arrs: &mut Vec<WalkArrival>, pi: usize, hv: TermId)
    with Alloc + div
{
    let a0 = arrs[0usize].args[pi];
    let Option::Some((root, _)) = arrs[0usize].env.lookup_len_root(a0) else { return; };
    if !term_fvars_in_binds(ctx, root, menv.binds.as_slice(), 64u32) { return; }
    for ai in 1usize..arrs.len() {
        let a = arrs[ai].args[pi];
        let same = match arrs[ai].env.lookup_len_root(a) {
            Option::Some((r, _)) => r == root,
            Option::None => {
                let len = arrs[ai].env.list_len_term(ctx, a);
                len == root
            }
        };
        if !same { return; }
    }
    let new_len = menv.list_len_term(ctx, hv);
    let h = menv.assume_prop(ctx, ctx.mk_eq(ctx.base.nat_ty, new_len, root));
    menv.len_roots.push((hv, root, h));
}

/// Lets failure messages call the value of parameter `pi` of block `blk` by its source name. A
/// join or loop parameter may only have the lowering's `pN`, which names nothing in the source.
fn is_lowering_name_cs(s: &str) -> bool {
    let bs = s.as_bytes();
    if bs.len() < 2usize || bs[0usize] != b'p' { return false; }
    for i in 1usize..bs.len() {
        if bs[i] < b'0' || bs[i] > b'9' { return false; }
    }
    true
}

/// Names `v`, the value of parameter `pi` of block `blk`, unless the name is the lowering's own.
fn name_param_cs(
    ctx: &mut SpecElabCtx, core_out: &CoreElabOutput, fid: FunId, blk: u32, pi: usize, v: TermId, entry: bool,
)
    with Alloc
{
    if let TermNode::FVar(fv) = ctx.arena.term_node(v) {
        let mut shown = String::new();
        core_entry_param_name(core_out, fid, blk, u32::truncate(pi), &mut shown);
        if !shown.is_empty() && (entry || !is_lowering_name_cs(shown.as_str())) { ctx.diag.name_fvar(fv, shown.as_str()); }
    }
}

/// The state entering block `bi` from its forward predecessors, built on the dominator's exit state
/// so that only facts true on every path remain.
fn walk_merge(
    ctx: &mut SpecElabCtx,
    wf: &mut WalkFn,
    core_out: &CoreElabOutput,
    fun: &FunArena<CoreDX>,
    cfg: &WalkCfg,
    bi: usize,
    arrs: &mut Vec<WalkArrival>,
    exits: &Vec<Option<CoreEnv>>,
    conds: &Vec<Option<TermId>>,
    path: &mut Vec<TermId>,
    params: &mut Vec<TermId>,
) -> Result<CoreEnv, SpecElabErr> with Alloc + div {
    if arrs.len() == 1usize {
        for i in 0usize..arrs[0usize].args.len() { params.push(arrs[0usize].args[i]); }
        for i in 0usize..arrs[0usize].path.len() { path.push(arrs[0usize].path[i]); }
        return Result::Ok(arrs[0usize].env.clone_env());
    }
    let dom = cfg.idom[bi];
    let mut menv = match &exits[dom] {
        Option::Some(e) => e.clone_env(),
        Option::None => {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "join reached before its dominator"));
        }
    };
    let ptys = fun.blocks.entries[bi].1.params.as_slice();
    for pi in 0usize..ptys.len() {
        let mut every = true;
        for ai in 0usize..arrs.len() {
            if pi >= arrs[ai].args.len() { every = false; }
        }
        if !every {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "edge arity mismatch"));
        }
        let first = arrs[0usize].args[pi];
        let mut same = true;
        for ai in 1usize..arrs.len() {
            if arrs[ai].args[pi] != first { same = false; }
        }
        if same && term_fvars_in_binds(ctx, first, menv.binds.as_slice(), 64u32) {
            params.push(first);
            continue;
        }
        let hv = menv.fresh_for_core_ty(ctx, fun, ptys[pi]);
        name_param_cs(ctx, core_out, wf.fid, fun.blocks.entries[bi].0, pi, hv, false);
        match fun.spec.types.get(ptys[pi].index() as usize) {
            Option::Some(TyShape::Bool) => {
                if arrs.len() == 2usize {
                    if let Option::Some(c) = conds[dom] {
                        walk_join_bool(ctx, fun, cfg, &mut menv, arrs, bi, dom, c, pi, hv);
                    }
                }
            }
            Option::Some(TyShape::Word(_)) => walk_join_word(ctx, wf, &mut menv, arrs, pi, hv),
            _ => {}
        }
        walk_join_len(ctx, &mut menv, arrs, pi, hv);
        params.push(hv);
    }
    // Branch facts every incoming edge established.
    for i in 0usize..arrs[0usize].path.len() {
        let p = arrs[0usize].path[i];
        let mut everywhere = true;
        for ai in 1usize..arrs.len() {
            if !walk_contains(&arrs[ai].path, p) { everywhere = false; }
        }
        if !everywhere || !term_fvars_in_binds(ctx, p, menv.binds.as_slice(), 64u32) { continue; }
        if !walk_in_binds(&menv, p) { let _ = menv.assume_prop(ctx, p); }
        path.push(p);
    }
    Result::Ok(menv)
}

/// The arbitrary-iteration state at a loop head: invariants are proven on entry, then assumed.
fn walk_head(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    cfg: &WalkCfg,
    bi: usize,
    arrs: &mut Vec<WalkArrival>,
    exits: &Vec<Option<CoreEnv>>,
    conds: &Vec<Option<TermId>>,
    path: &mut Vec<TermId>,
    params: &mut Vec<TermId>,
    heads: &mut Vec<Option<WalkHead>>,
) -> Result<CoreEnv, SpecElabErr> with Alloc + div {
    let blk_id = fun.blocks.entries[bi].0;
    let blk_tys = cs_copy_tys(fun.blocks.entries[bi].1.params.as_slice());
    let model = ctx.model_proofs.has_loop(wf.fid.raw(), blk_id);
    let spec_idx = lookup_core_head_idx(fun, blk_id);
    let mut invs = Vec::<CoreExpr>::new();
    if let Option::Some(h) = spec_idx {
        let hs: &HeadSpec = &fun.spec.heads.entries[h].1;
        if hs.framed.len() > 0usize {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "`frame` clauses are not verified"));
        }
        for c in 0usize..hs.inv.len() {
            let mut parts = Vec::<CoreExpr>::new();
            walk_conjuncts(&hs.inv[c].expr, &mut parts, 32u32);
            for j in 0usize..parts.len() {
                if core_calls_kernel_spec(hir, &parts[j], 64u32) && is_certified_invariant_cs(hir, &hs.inv[c]) { continue; }
                invs.push(parts[j].clone());
            }
        }
    }
    let mut proven = Vec::<bool>::with_capacity(invs.len());
    for _ in 0usize..invs.len() { proven.push(true); }
    let no_results = Vec::<TermId>::new();
    let no_tys = Vec::<TyIx>::new();
    for k in 0usize..invs.len() {
        for ai in 0usize..arrs.len() {
            let vals = walk_vals(wf, blk_tys.as_slice(), arrs[ai].args.as_slice(), no_results.as_slice(), no_tys.as_slice());
            if let Result::Err(e) = walk_prove(ctx, hir, core_out, fun, wf, &mut arrs[ai].env, &vals, &invs[k], "inv_init", "loop invariant", 32u32) {
                if !model { return Result::Err(e); }
                proven[k] = false;
            }
        }
    }
    let mut entry = Vec::<TermId>::new();
    let mut env = walk_merge(ctx, wf, core_out, fun, cfg, bi, arrs, exits, conds, path, &mut entry)?;
    let region = collect_dominated_loop_blocks(fun, blk_id);
    let flags = compute_loop_param_invariance(core_out, wf.fid, fun, blk_id, region.as_slice());
    let mut incl: Option<bool> = Option::None;
    for i in 0usize..core_out.range_for_heads.len() {
        if core_out.range_for_heads[i].0 == wf.fid && core_out.range_for_heads[i].1 == blk_id {
            incl = detect_for_loop_head(fun, blk_id, true);
        }
    }
    let incl_counter = match incl { Option::Some(b) => b, Option::None => false };
    let mut claims = Vec::<(bool, bool)>::with_capacity(blk_tys.len());
    for pi in 0usize..blk_tys.len() {
        let (mut is_inv, mut keeps) = if pi < flags.len() { flags[pi] } else { (false, false) };
        for d in 0usize..wf.disabled.len() {
            if wf.disabled[d].0 == bi && wf.disabled[d].1 == pi {
                is_inv = false;
                if wf.disabled[d].2 { keeps = false; }
            }
        }
        if pi >= entry.len() || (incl_counter && pi == 0usize) {
            is_inv = false;
            keeps = false;
        }
        claims.push((is_inv, keeps));
    }
    for pi in 0usize..blk_tys.len() {
        if incl_counter && pi == 0usize {
            // The counter steps past the source range, so it only has the machine-word bound.
            let v = env.fresh_var(ctx, ctx.base.nat_ty);
            env.assume_word_range(ctx, v, W::W64);
            params.push(v);
            continue;
        }
        let (is_inv, keeps) = claims[pi];
        if is_inv {
            params.push(entry[pi]);
        } else {
            let v = env.fresh_for_core_ty(ctx, fun, blk_tys[pi]);
            name_param_cs(ctx, core_out, wf.fid, blk_id, pi, v, false);
            if keeps { env.assume_same_len(ctx, v, entry[pi]); }
            params.push(v);
        }
    }
    let mut range_incl: Option<W> = Option::None;
    if let Option::Some(inclusive) = incl {
        if entry.len() >= 2usize && params.len() >= 2usize {
            let lower = ctx.mk_app2(ctx.base.nat_le, entry[0usize], params[0usize]);
            if !inclusive {
                let _ = env.assume_prop(ctx, lower);
            } else {
                let w = match core_ty_word(fun, blk_tys[1usize]) { Option::Some(w) => w, Option::None => W::W64 };
                let mut bounded = w != W::W64;
                if !bounded {
                    let below = ctx.mk_app2(ctx.base.nat_lt, params[1usize], ctx.arena.nat_lit(18446744073709551615u64));
                    bounded = walk_try_prove(ctx, wf, &mut env, "range_hi", below);
                }
                if bounded {
                    range_incl = Option::Some(w);
                    let _ = env.assume_prop(ctx, lower);
                } else if !wf.has_div {
                    let name = wf.name.clone();
                    return Result::Err(walk_err(name.as_str(), "`..=` up to `u64::MAX` may not terminate in a non-`div` function"));
                }
            }
        }
    }
    let vals = walk_vals(wf, blk_tys.as_slice(), params.as_slice(), no_results.as_slice(), no_tys.as_slice());
    for k in 0usize..invs.len() {
        if proven[k] { cs_assume(ctx, hir, core_out, fun, &mut env, &vals, &invs[k], true, 32u32); }
    }
    let mut measure = Vec::<TermId>::new();
    let mut dec: Option<CoreExpr> = Option::None;
    if let Option::Some(h) = spec_idx {
        if let Option::Some(d) = &fun.spec.heads.entries[h].1.decreases {
            let mut m = Vec::<CoreExpr>::new();
            m.push(d.clone());
            match walk_measure(ctx, hir, core_out, fun, wf, &mut env, &vals, &m) {
                Option::Some(t) => {
                    measure = t;
                    dec = Option::Some(d.clone());
                }
                Option::None => {
                    let name = wf.name.clone();
                    return Result::Err(walk_err(name.as_str(), "loop `decreases` cannot be expressed in the Core0 safety fragment"));
                }
            }
        }
    }
    if dec.is_none() && incl.is_none() && !wf.has_div && cfg.is_latched(bi) {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "loop without `decreases` in a non-`div` function"));
    }
    // A modelled loop's theorem proves its invariants and that its measure decreases.
    if model {
        invs = Vec::new();
        dec = Option::None;
    }
    let mut hp = Vec::<TermId>::with_capacity(params.len());
    for i in 0usize..params.len() { hp.push(params[i]); }
    heads[bi] = Option::Some(WalkHead { params: hp, claims, invs, measure, dec, range_incl });
    Result::Ok(env)
}

/// A back edge: the loop claims, invariants and termination measure must hold again. `Ok(true)`
/// asks for a new walk without a claim that failed.
fn walk_back(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    hbi: usize,
    head: &WalkHead,
    env: &mut CoreEnv,
    args: &Vec<TermId>,
) -> Result<bool, SpecElabErr> with Alloc + div {
    let blk_tys = cs_copy_tys(fun.blocks.entries[hbi].1.params.as_slice());
    let mut restart = false;
    for pi in 0usize..head.claims.len() {
        let (is_inv, keeps) = head.claims[pi];
        if is_inv {
            if pi >= args.len() || args[pi] != head.params[pi] {
                wf.disabled.push((hbi, pi, false));
                restart = true;
            }
        } else if keeps {
            let mut holds = pi < args.len();
            if holds {
                let old_len = env.list_len_term(ctx, head.params[pi]);
                let new_len = env.list_len_term(ctx, args[pi]);
                if old_len != new_len {
                    let eq = ctx.mk_eq(ctx.base.nat_ty, new_len, old_len);
                    holds = walk_try_prove(ctx, wf, env, "inv_len", eq);
                }
            }
            if !holds {
                wf.disabled.push((hbi, pi, true));
                restart = true;
            }
        }
    }
    if restart { return Result::Ok(true); }
    let no_results = Vec::<TermId>::new();
    let no_tys = Vec::<TyIx>::new();
    let vals = walk_vals(wf, blk_tys.as_slice(), args.as_slice(), no_results.as_slice(), no_tys.as_slice());
    for k in 0usize..head.invs.len() {
        walk_prove(ctx, hir, core_out, fun, wf, env, &vals, &head.invs[k], "inv_pres", "loop invariant preservation", 32u32)?;
    }
    if let Option::Some(d) = &head.dec {
        let mut m = Vec::<CoreExpr>::new();
        m.push(d.clone());
        let Option::Some(new) = walk_measure(ctx, hir, core_out, fun, wf, env, &vals, &m) else {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "loop `decreases` cannot be expressed in the Core0 safety fragment"));
        };
        walk_decrease(ctx, wf, env, &new, &head.measure)?;
    }
    Result::Ok(false)
}

// ---- Walker: functions and programs ----------------------------------------------------------------

/// Sends the state along one edge; a back edge is checked against its loop head.
fn walk_edge(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    cfg: &WalkCfg,
    bi: usize,
    edge: &Edge<CoreDX>,
    mut env: CoreEnv,
    path: Vec<TermId>,
    params: &Vec<TermId>,
    results: &Vec<TermId>,
    arrivals: &mut Vec<Vec<WalkArrival>>,
    heads: &Vec<Option<WalkHead>>,
) -> Result<bool, SpecElabErr> with Alloc + div {
    let mut args = Vec::<TermId>::with_capacity(edge.args.len());
    for i in 0usize..edge.args.len() {
        let name = wf.name.clone();
        args.push(walk_opnd(ctx, name.as_str(), &edge.args[i], params, results)?);
    }
    let Option::Some(tbi) = lookup_core_block_idx(fun, edge.to) else {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "jump to a missing block"));
    };
    if cfg.is_back(bi, tbi) {
        let Option::Some(head) = &heads[tbi] else {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "back edge to an unvisited loop head"));
        };
        return walk_back(ctx, hir, core_out, wf, fun, tbi, head, &mut env, &args);
    }
    arrivals[tbi].push(WalkArrival { src: bi, env, args, path });
    Result::Ok(false)
}

fn walk_has_return_pres(core_out: &CoreElabOutput, fid: FunId) -> bool {
    for i in 0usize..core_out.return_pres.len() {
        if core_out.return_pres[i].0 == fid { return true; }
    }
    false
}

/// What the calls in `requires` number `clause` (or, past the last one, in the other entry
/// clauses) owe.
fn walk_entry_pres(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    tf: &FunArena<CoreDX>,
    wf: &mut WalkFn,
    env: &mut CoreEnv,
    vals: &CsVals,
    clause: usize,
) -> Result<(), SpecElabErr> with Alloc + div {
    for i in 0usize..core_out.entry_pres.len() {
        if core_out.entry_pres[i].0 != wf.fid || core_out.entry_pres[i].1 != clause { continue; }
        walk_prove(ctx, hir, core_out, tf, wf, env, vals, &core_out.entry_pres[i].2, "call_pre", "the `requires` of a call in a clause", 32u32)?;
    }
    Result::Ok(())
}

/// The postconditions at a `return`.
fn walk_return(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    wf: &mut WalkFn,
    fun: &FunArena<CoreDX>,
    env: &mut CoreEnv,
    rv: &Vec<TermId>,
) -> Result<(), SpecElabErr> with Alloc + div {
    if rv.len() != 1usize + wf.mut_params.len() {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "cannot relate `&mut` results to `ensures`"));
    }
    // `p` reads the final values of `&mut` parameters, `old` the entry values.
    let mut p = cs_copy_terms(wf.entry_p.as_slice());
    for i in 0usize..wf.mut_params.len() {
        let k = wf.mut_params[i];
        if k >= p.len() {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "cannot relate `&mut` results to `ensures`"));
        }
        p[k] = rv[1usize + i];
    }
    let mut result = Vec::<TermId>::new();
    let mut result_tys = Vec::<TyIx>::new();
    walk_results(ctx, env, fun, rv[0usize], walk_ret_ty(core_out, wf.fid), wf.ret_parts, &mut result, &mut result_tys);
    let pv = CsVals {
        p,
        p_tys: cs_copy_tys(wf.entry_tys.as_slice()),
        old: cs_copy_terms(wf.entry_p.as_slice()),
        old_tys: cs_copy_tys(wf.entry_tys.as_slice()),
        gh: cs_copy_terms(wf.gh.as_slice()),
        result,
        result_tys,
        res: Vec::new(),
        res_tys: Vec::new(),
    };
    for i in 0usize..core_out.return_pres.len() {
        if core_out.return_pres[i].0 != wf.fid { continue; }
        walk_prove(ctx, hir, core_out, fun, wf, env, &pv, &core_out.return_pres[i].1, "call_pre", "the `requires` of a call in `ensures`", 32u32)?;
    }
    if !wf.prove_post { return Result::Ok(()); }
    for i in 0usize..fun.spec.contract.post.len() {
        let mut parts = Vec::<CoreExpr>::new();
        walk_conjuncts(&fun.spec.contract.post[i].expr, &mut parts, 32u32);
        for j in 0usize..parts.len() {
            if core_calls_kernel_spec(hir, &parts[j], 64u32) && is_cert_fun_cs(hir, core_out, wf.fid) { continue; }
            walk_prove(ctx, hir, core_out, fun, wf, env, &pv, &parts[j], "post", "`ensures`", 32u32)?;
        }
    }
    Result::Ok(())
}

/// One walk of a function. `Ok(true)` asks for another walk with fewer loop claims.
fn walk_fun(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    peer_hirs: &[HirArena],
    peer_cores: &[CoreElabOutput],
    prog: &WalkProg,
    wf: &mut WalkFn,
) -> Result<bool, SpecElabErr> with Alloc + div {
    let fid = wf.fid;
    let fun = &core_out.prog.funs.entries[wf.fi].1;
    let item = walk_item_of(core_out, fid);
    let fun_nm = Name::str1(wf.name.as_str());
    let shape_res = handle {
        shape_function(hir, fid, fun_nm, item, fun)
    } with {
        Steps::tick(_n) => { resume }
    };
    let Result::Ok(_shape) = shape_res else {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "shape_function rejected Core0 CFG"));
    };
    let Option::Some(ebi) = lookup_core_block_idx(fun, fun.entry) else {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "function without an entry block"));
    };
    let Option::Some(cfg) = walk_cfg(fun, ebi) else {
        let name = wf.name.clone();
        return Result::Err(walk_err(name.as_str(), "irreducible control flow is not verified"));
    };

    // Entry state: parameters in range, `requires` assumed.
    let tys = cs_copy_tys(fun.blocks.entries[ebi].1.params.as_slice());
    let mut env = CoreEnv::new();
    let _ = env.ensure_sym_len_fn(ctx);
    let mut entry_p = Vec::<TermId>::with_capacity(tys.len());
    for i in 0usize..tys.len() { entry_p.push(env.fresh_for_core_ty(ctx, fun, tys[i])); }
    for i in 0usize..entry_p.len() { name_param_cs(ctx, core_out, fid, fun.entry, i, entry_p[i], true); }
    wf.entry_p = cs_copy_terms(entry_p.as_slice());
    wf.entry_tys = cs_copy_tys(tys.as_slice());
    wf.gh = walk_ghost_params(ctx, hir, core_out, fid, &mut env);
    let no_results = Vec::<TermId>::new();
    let no_tys = Vec::<TyIx>::new();
    let vals = walk_vals(wf, tys.as_slice(), entry_p.as_slice(), no_results.as_slice(), no_tys.as_slice());
    // Nothing calls the entry point to prove its `requires`, so they are proven here from nothing.
    if walk_is_entry(core_out, fid) {
        for i in 0usize..fun.spec.contract.pre.len() {
            walk_prove(ctx, hir, core_out, fun, wf, &mut env, &vals, &fun.spec.contract.pre[i].expr, "pre", "the `requires` of `main`", 32u32)?;
        }
    }
    for i in 0usize..fun.spec.contract.pre.len() {
        walk_entry_pres(ctx, hir, core_out, fun, wf, &mut env, &vals, i)?;
        walk_assume_proved(ctx, hir, core_out, fun, wf, &mut env, &vals, &fun.spec.contract.pre[i].expr);
    }
    walk_entry_pres(ctx, hir, core_out, fun, wf, &mut env, &vals, 0xffff_ffff_ffff_ffffusize)?;
    if wf.opts.assume_ok_if {
        for i in 0usize..fun.spec.contract.ok_if.len() {
            walk_assume_proved(ctx, hir, core_out, fun, wf, &mut env, &vals, &fun.spec.contract.ok_if[i].expr);
        }
    }
    wf.mut_params = walk_mut_params(core_out, fid);
    wf.ret_parts = walk_ret_parts(hir, core_out, fid);
    wf.prove_post = wf.opts.posts && fun.spec.contract.post.len() > 0usize && !ctx.model_proofs.has_post(fid.raw());
    if !wf.has_div && prog.recursive[wf.fi] {
        let Option::Some(m) = walk_fn_measure(ctx, hir, core_out, fun, wf, &mut env, &vals, fid) else {
            let name = wf.name.clone();
            return Result::Err(walk_err(name.as_str(), "recursive function without a usable `decreases` in a non-`div` function"));
        };
        wf.measure = m;
    }

    let n = fun.blocks.entries.len();
    let mut arrivals = Vec::<Vec<WalkArrival>>::with_capacity(n);
    let mut exits = Vec::<Option<CoreEnv>>::with_capacity(n);
    let mut conds = Vec::<Option<TermId>>::with_capacity(n);
    let mut heads = Vec::<Option<WalkHead>>::with_capacity(n);
    for _ in 0usize..n {
        arrivals.push(Vec::new());
        exits.push(Option::None);
        conds.push(Option::None);
        heads.push(Option::None);
    }
    arrivals[ebi].push(WalkArrival { src: ebi, env, args: entry_p, path: Vec::new() });

    for ri in 0usize..cfg.rpo.len() {
        let bi = cfg.rpo[ri];
        let blk_id = fun.blocks.entries[bi].0;
        let is_head = cfg.is_latched(bi) || lookup_core_head_idx(fun, blk_id).is_some();
        // A block that only returns is checked along each incoming edge: merging would forget facts.
        // It has no instruction, so no runtime check is elided on the strength of one edge.
        let split = !is_head && walk_only_returns(fun, bi);
        let mut todo = replace(&mut arrivals[bi], Vec::new());
        while todo.len() > 0usize decreases todo.len() {
            let mut arrs = if split {
                let Option::Some(one) = todo.pop() else { break; };
                let mut v = Vec::<WalkArrival>::with_capacity(1usize);
                v.push(one);
                v
            } else {
                replace(&mut todo, Vec::new())
            };
            let mut path = Vec::<TermId>::new();
            let mut params = Vec::<TermId>::new();
            let mut benv = if is_head {
                walk_head(ctx, hir, core_out, wf, fun, &cfg, bi, &mut arrs, &exits, &conds, &mut path, &mut params, &mut heads)?
            } else {
                walk_merge(ctx, wf, core_out, fun, &cfg, bi, &mut arrs, &exits, &conds, &mut path, &mut params)?
            };
            let name = wf.name.clone();
            if prune_if_contradictory(ctx, name.as_str(), &mut wf.seq, &mut benv) { continue; }
            let mut results = Vec::<TermId>::new();
            let mut res_tys = Vec::<TyIx>::new();
            walk_body(ctx, hir, core_out, peer_hirs, peer_cores, prog, wf, fun, bi, &mut benv, &params, &heads, &mut results, &mut res_tys)?;
            exits[bi] = Option::Some(benv.clone_env());

            match &fun.blocks.entries[bi].1.term {
                CoreTerm::Jump(e) => {
                    if walk_edge(ctx, hir, core_out, wf, fun, &cfg, bi, e, benv, path, &params, &results, &mut arrivals, &heads)? {
                        return Result::Ok(true);
                    }
                }
                CoreTerm::Branch(cond, te, fe) => {
                    let ct = walk_opnd(ctx, name.as_str(), cond, &params, &results)?;
                    conds[bi] = Option::Some(ct);
                    if ct == ctx.base.bool_true {
                        if walk_edge(ctx, hir, core_out, wf, fun, &cfg, bi, te, benv, path, &params, &results, &mut arrivals, &heads)? {
                            return Result::Ok(true);
                        }
                    } else if ct == ctx.base.bool_false {
                        if walk_edge(ctx, hir, core_out, wf, fun, &cfg, bi, fe, benv, path, &params, &results, &mut arrivals, &heads)? {
                            return Result::Ok(true);
                        }
                    } else {
                        let bp = walk_bool_prop(ctx, &benv, ct);
                        let mut t_env = benv.clone_env();
                        let mut f_env = benv;
                        let mut t_path = cs_copy_terms(path.as_slice());
                        let mut f_path = path;
                        if let Option::Some(tp) = bp.true_opt() { walk_assume_path(ctx, &mut t_env, tp, &mut t_path); }
                        if let Option::Some(fp) = bp.false_opt() { walk_assume_path(ctx, &mut f_env, fp, &mut f_path); }
                        // Inside an inclusive range `for`, the counter is within its source width.
                        if let Option::Some(head) = &heads[bi] {
                            if let Option::Some(w) = head.range_incl {
                                if params.len() > 0usize { t_env.assume_word_range(ctx, params[0usize], w); }
                            }
                        }
                        if !prune_if_contradictory(ctx, name.as_str(), &mut wf.seq, &mut t_env) {
                            if walk_edge(ctx, hir, core_out, wf, fun, &cfg, bi, te, t_env, t_path, &params, &results, &mut arrivals, &heads)? {
                                return Result::Ok(true);
                            }
                        }
                        if !prune_if_contradictory(ctx, name.as_str(), &mut wf.seq, &mut f_env) {
                            if walk_edge(ctx, hir, core_out, wf, fun, &cfg, bi, fe, f_env, f_path, &params, &results, &mut arrivals, &heads)? {
                                return Result::Ok(true);
                            }
                        }
                    }
                }
                CoreTerm::Switch(scrut, cases, de) => {
                    let st = walk_opnd(ctx, name.as_str(), scrut, &params, &results)?;
                    let is_bool = cs_term_kind(ctx, &benv, st) == CS_BOOL;
                    let mut def_env = benv.clone_env();
                    let mut def_path = cs_copy_terms(path.as_slice());
                    for ci in 0usize..cases.entries.len() {
                        let cval = cases.entries[ci].0;
                        let eq = if is_bool && cval < 2u64 {
                            let b = if cval == 0u64 { ctx.base.bool_false } else { ctx.base.bool_true };
                            ctx.mk_eq(ctx.base.bool_ty, st, b)
                        } else {
                            ctx.mk_eq(ctx.base.nat_ty, st, ctx.arena.nat_lit(cval))
                        };
                        let mut c_env = benv.clone_env();
                        let mut c_path = cs_copy_terms(path.as_slice());
                        walk_assume_path(ctx, &mut c_env, eq, &mut c_path);
                        if !prune_if_contradictory(ctx, name.as_str(), &mut wf.seq, &mut c_env) {
                            if walk_edge(ctx, hir, core_out, wf, fun, &cfg, bi, &cases.entries[ci].1, c_env, c_path, &params, &results, &mut arrivals, &heads)? {
                                return Result::Ok(true);
                            }
                        }
                        let ne = ctx.arena.app(ctx.base.not_c, eq);
                        let _ = def_env.assume_prop(ctx, ne);
                        def_path.push(ne);
                    }
                    if !prune_if_contradictory(ctx, name.as_str(), &mut wf.seq, &mut def_env) {
                        if walk_edge(ctx, hir, core_out, wf, fun, &cfg, bi, de, def_env, def_path, &params, &results, &mut arrivals, &heads)? {
                            return Result::Ok(true);
                        }
                    }
                }
                CoreTerm::Return(rvs) => {
                    if wf.prove_post || walk_has_return_pres(core_out, wf.fid) {
                        let mut rv = Vec::<TermId>::with_capacity(rvs.len());
                        for i in 0usize..rvs.len() { rv.push(walk_opnd(ctx, name.as_str(), &rvs[i], &params, &results)?); }
                        walk_return(ctx, hir, core_out, wf, fun, &mut benv, &rv)?;
                    }
                }
                CoreTerm::Trap(tc) => {
                    if wf.opts.sites {
                        if tc.kind != TrapKind::Unreachable {
                            return Result::Err(walk_err(name.as_str(), "explicit trap in a function without `with trap`"));
                        }
                        walk_site(ctx, wf, &mut benv, Option::Some(tc.site), "unreachable", ctx.base.false_ty)?;
                    }
                }
                CoreTerm::TailCall(_, _) => {
                    return Result::Err(walk_err(name.as_str(), "tail calls are not verified"));
                }
            }
        }
    }
    Result::Ok(false)
}

fn walk_only_returns(fun: &FunArena<CoreDX>, bi: usize) -> bool {
    let blk = &fun.blocks.entries[bi].1;
    blk.body.len() == 0usize && match &blk.term { CoreTerm::Return(_) => true, _ => false }
}

/// `walk_function_run`, a refusal told with the function's line and what was noted about it.
fn walk_function(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    peer_hirs: &[HirArena],
    peer_cores: &[CoreElabOutput],
    prog: &WalkProg,
    fi: usize,
    opts: WalkOpts,
    hashes: &mut Vec<(FunId, u32, DeclHash)>,
    trusted: &mut Vec<u64>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let res = walk_function_run(ctx, hir, core_out, peer_hirs, peer_cores, prog, fi, opts, hashes, trusted);
    if let Result::Err(e) = res {
        let fid = core_out.prog.funs.entries[fi].0;
        let name = short_fn_name_from_core(core_out, fid, fi);
        // Only the model applies lemma calls, and some functions get none.
        if core_out.prog.funs.entries[fi].1.spec.contract.post.is_empty() || (model_misreads_cs(core_out, fid) && !ctx.model_proofs.has_post(fid.raw())) {
            for i in 0usize..core_out.point_asserts.len() {
                let pa = &core_out.point_asserts[i];
                if pa.fid != fid || !pa.is_lemma { continue; }
                let CoreExpr::Call(ext, _) = &pa.expr else { continue; };
                let callee = callee_name_cs(hir, core_out, ext.raw());
                ctx.note_dropped(name.as_str(), pa.src_at, callee.as_str(), "only the function model applies lemma calls, and this function has none (no `ensures`, or a write through `&mut`)", 0usize);
            }
        }
        return Result::Err(told_cs(ctx, e, name.as_str(), fn_offset_cs(hir, core_out, fid)));
    }
    Result::Ok(())
}

/// Verifies one function, dropping loop claims a back edge refutes until the walk is stable.
fn walk_function_run(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    peer_hirs: &[HirArena],
    peer_cores: &[CoreElabOutput],
    prog: &WalkProg,
    fi: usize,
    opts: WalkOpts,
    hashes: &mut Vec<(FunId, u32, DeclHash)>,
    trusted: &mut Vec<u64>,
) -> Result<(), SpecElabErr> with Alloc + div {
    let fid = core_out.prog.funs.entries[fi].0;
    let has_div = core_out.prog.funs.entries[fi].1.spec.contract.rows.has_div;
    let name = short_fn_name_from_core(core_out, fid, fi);
    // What lowering dropped from the body refuses the function. It is still walked for its
    // citations; the refusal is reported whatever else the walk finds.
    let mut dropped = String::new();
    for i in 0usize..core_out.unverified_sites.len() {
        if core_out.unverified_sites[i].0 == fid {
            dropped = String::from_str(core_out.unverified_sites[i].1.as_str());
            break;
        }
    }
    let mut disabled = Vec::<(usize, usize, bool)>::new();
    let mut seq: u64 = 0u64;
    for _attempt in 0usize..64usize {
        let before = ctx.safety_obs_proved;
        let mut kept = Vec::<(usize, usize, bool)>::with_capacity(disabled.len());
        for i in 0usize..disabled.len() { kept.push(disabled[i]); }
        let mut wf = WalkFn {
            fi,
            fid,
            name: name.clone(),
            seq,
            hashes: Vec::new(),
            opts,
            has_div,
            entry_p: Vec::new(),
            entry_tys: Vec::new(),
            gh: Vec::new(),
            measure: Vec::new(),
            mut_params: Vec::new(),
            ret_parts: 1usize,
            prove_post: false,
            trusted: Vec::new(),
            disabled: kept,
            refused: !dropped.is_empty(),
            site_offs: site_offsets_cs(core_out, fi),
        };
        let again = match walk_fun(ctx, hir, core_out, peer_hirs, peer_cores, prog, &mut wf) {
            Result::Ok(a) => a,
            Result::Err(e) => {
                if !dropped.is_empty() { return Result::Err(walk_err(name.as_str(), dropped.as_str())); }
                return Result::Err(e);
            }
        };
        seq = wf.seq;
        if !again {
            for i in 0usize..wf.hashes.len() {
                let mut known = false;
                for j in 0usize..hashes.len() {
                    if hashes[j].0 == wf.hashes[i].0 && hashes[j].1 == wf.hashes[i].1 { known = true; }
                }
                if !known { hashes.push(wf.hashes[i]); }
            }
            for i in 0usize..wf.trusted.len() {
                let mut known = false;
                for j in 0usize..trusted.len() {
                    if trusted[j] == wf.trusted[i] { known = true; }
                }
                if !known { trusted.push(wf.trusted[i]); }
            }
            if !dropped.is_empty() { return Result::Err(walk_err(name.as_str(), dropped.as_str())); }
            return Result::Ok(());
        }
        disabled = Vec::with_capacity(wf.disabled.len());
        for i in 0usize..wf.disabled.len() { disabled.push(wf.disabled[i]); }
        ctx.safety_obs_proved = before;
    }
    Result::Err(walk_err(name.as_str(), "loop invariants did not stabilize"))
}

fn walk_opts_full() -> WalkOpts {
    WalkOpts { sites: true, cite: true, posts: true, unchecked: true, callee_ok_if: true, assume_ok_if: false, callee_may_trap: false }
}

/// `with trap` functions keep their runtime checks; contracts and unchecked accesses are proven.
fn walk_opts_checked() -> WalkOpts {
    WalkOpts { sites: false, cite: false, posts: true, unchecked: true, callee_ok_if: false, assume_ok_if: false, callee_may_trap: false }
}

/// Under `ok_if`, a `with trap` function must not trap.
fn walk_opts_strict(callee_may_trap: bool) -> WalkOpts {
    WalkOpts { sites: true, cite: false, posts: false, unchecked: true, callee_ok_if: true, assume_ok_if: true, callee_may_trap }
}

/// Constructs reported against something no walk reaches (a constant) fail the whole crate.
fn check_orphan_sites(core_out: &CoreElabOutput) -> Result<(), SpecElabErr> with Alloc + div {
    for i in 0usize..core_out.unverified_sites.len() {
        let fid = core_out.unverified_sites[i].0;
        let mut walked = false;
        for fi in 0usize..core_out.prog.funs.entries.len() {
            if core_out.prog.funs.entries[fi].0 == fid { walked = true; break; }
        }
        if !walked { return Result::Err(walk_err("constant", core_out.unverified_sites[i].1.as_str())); }
    }
    Result::Ok(())
}

/// Verifies every executable function of `core_out`: contracts and unchecked accesses of all of
/// them, and trap freedom of every function without `with trap` (and of `with trap` functions under
/// their `ok_if`). With `allow_traps` every function is walked as `with trap`. Calls linked into
/// another unit are found in `peer_hirs` and `peer_cores`. Returns the `NoTrap` citations and the
/// number of trusted declarations. With `keep_going` a refusal is kept in the report and the other
/// functions are still walked, so that a certificate can be checked against their citations.
pub fn prove_core_prog_safety(
    ctx: &mut SpecElabCtx,
    hir: &HirArena,
    core_out: &CoreElabOutput,
    peer_hirs: &[HirArena],
    peer_cores: &[CoreElabOutput],
    allow_traps: bool,
    keep_going: bool,
) -> Result<CoreSafetyReport, SpecElabErr> with Alloc + div {
    ctx.ensure_foundational_helpers();
    check_orphan_sites(core_out)?;
    let prog = walk_scc(core_out);
    let mut site_hashes = Vec::<(FunId, u32, DeclHash)>::new();
    let mut trusted = Vec::<u64>::new();
    let before = ctx.safety_obs_proved;
    let mut funs_checked: usize = 0usize;
    let mut refusal = String::new();
    let mut refusal_notes = String::new();
    let nfuns = core_out.prog.funs.entries.len();
    for fi in 0usize..nfuns {
        let has_trap = core_out.prog.funs.entries[fi].1.spec.contract.rows.has_trap;
        if !has_trap { funs_checked += 1usize; }
        let res = if has_trap || allow_traps {
            let checked = walk_function(ctx, hir, core_out, peer_hirs, peer_cores, &prog, fi, walk_opts_checked(), &mut site_hashes, &mut trusted);
            if checked.is_ok() && core_out.prog.funs.entries[fi].1.spec.contract.ok_if.len() > 0usize {
                walk_function(ctx, hir, core_out, peer_hirs, peer_cores, &prog, fi, walk_opts_strict(allow_traps), &mut site_hashes, &mut trusted)
            } else {
                checked
            }
        } else {
            walk_function(ctx, hir, core_out, peer_hirs, peer_cores, &prog, fi, walk_opts_full(), &mut site_hashes, &mut trusted)
        };
        if let Result::Err(e) = res {
            if !keep_going { return Result::Err(e); }
            if refusal.is_empty() {
                refusal = e.message();
                refusal_notes = e.notes();
            }
        }
    }
    Result::Ok(CoreSafetyReport {
        site_notrap_hashes: site_hashes,
        funs_checked,
        sites_proved: ctx.safety_obs_proved.saturating_sub(before),
        trusted_contracts: trusted.len(),
        refusal,
        refusal_notes,
    })
}

/// Whether `fid` is the function `_start` calls (see `pcc_has_main`).
fn walk_is_entry(core_out: &CoreElabOutput, fid: FunId) -> bool {
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 != fid { continue; }
        if let Option::Some(h) = &core_out.names.entries[ni].1.fn_header {
            if h.as_str() == "main" || h.as_str() == "crate::main" { return true; }
        }
    }
    false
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

fn tell_refusal(m: &mut String, env: &CoreExecEnv) with Alloc + div {
    if env.refusal.len() > 0usize {
        m.push_str(": the range of a bound variable cannot be stated: ");
        m.push_str(env.refusal.as_str());
    }
}

struct CoreExecEnv {
    st: ProofState,
    bool_props: Vec<CoreBoolProp>,
    enum_fields: Vec<CoreEnumField>,
    ghost_params: Vec<TermId>,
    ghost_param_tys: Vec<TermId>,
    entry_params: Vec<TermId>,
    fn_name: String,
    /// Why a quantifier's range could not be stated, told with the clause it made unexpressible.
    refusal: String,
    /// In the model of a function with `&mut` parameters, the types of what it returns (see
    /// `MutModel`) and the function's own return type; `out_tys` is empty in any other.
    out_tys: Vec<TermId>,
    out_ret: TermId,
}
impl Drop for CoreExecEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CoreExecEnv { st, bool_props, enum_fields, ghost_params, ghost_param_tys, entry_params, fn_name, out_tys, out_ret, refusal } = self;
        let _ = (st, bool_props, enum_fields, ghost_params, ghost_param_tys, entry_params, fn_name, out_tys, out_ret, refusal);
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
            st: self.st.clone_state(), bool_props: bp, enum_fields: ef, ghost_params: self.ghost_params.clone(), ghost_param_tys: self.ghost_param_tys.clone(), entry_params: self.entry_params.clone(), fn_name: self.fn_name.clone(), out_tys: self.out_tys.clone(), out_ret: self.out_ret, refusal: String::new()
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
    SpecElabErr::ProofFailed { law_name: String::from_str(l), detail: String::from_str(m), notes: String::new() }
}
/// `core_proof_err` told with the goal that was not proved.
fn model_err_cs(ctx: &SpecElabCtx, l: &str, m: &str, what: &str, goal: TermId) -> SpecElabErr with Alloc + div {
    with_goal_cs(ctx, core_proof_err(l, m), l, NO_OFFSET, what, goal)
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

fn subst_hyps_on_branch_cs(ctx: &mut SpecElabCtx, st: &mut ProofState, scrut_ty: TermId, scrut_t: TermId, rhs_val: TermId, h_eq: TermId) with Alloc + div {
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

pub(crate) fn hir_name_to_string(n: &Name) -> String with Alloc {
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
pub(crate) fn classify_ext_enum_shape(hir: &HirArena, item_id: HirItemId) -> u8 {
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

pub(crate) fn hir_item_has_prim_attr(hir: &HirArena, item_id: HirItemId) -> bool {
    if (item_id.index() as usize) >= hir.items.len() { return false; }
    let attrs = &hir.items[item_id.index() as usize].attrs;
    for i in 0usize..attrs.len() {
        let aidx = attrs[i].index() as usize;
        if aidx < hir.attrs.len() {
            match &hir.attrs[aidx].kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::Prim, .. } | HirAttrKind::Builtin { kind: BuiltinAttrKind::Lang, .. } => return true, _ => {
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

fn lookup_def_cic_by_ext_name(ctx: &mut SpecElabCtx, ext_name: &str) -> Option<NameId> with Alloc {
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

/// The scrutinee and key of the tag test `tag(s) == k` or `tag(s) != k` (`op`) of a spec `match`.
fn spec_tag_test(cond: &CoreExpr, op: SpecOp) -> Option<(CoreExpr, u64)> with Alloc {
    if let CoreExpr::Op(o, cargs) = cond {
        if *o == op && cargs.len() == 2usize {
            if let (CoreExpr::Op(SpecOp::WordOp(CoreOp::Get(0u32)), gargs), CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, k)))) = (&cargs[0usize], &cargs[1usize]) {
                if gargs.len() == 1usize {
                    return Option::Some((gargs[0usize].clone(), *k));
                }
            }
        }
    }
    Option::None
}

/// Appends the `tag(scrut) == k ==> body` arms of an `And` chain, in order, keys distinct.
fn spec_keyed_arms(expr: &CoreExpr, scrut: &CoreExpr, out: &mut Vec<(Option<u64>, CoreExpr)>, fuel: u32) -> bool with Alloc + div decreases fuel {
    if fuel == 0u32 { return false; }
    if let CoreExpr::Op(SpecOp::And, args) = expr {
        return args.len() == 2usize && spec_keyed_arms(&args[0usize], scrut, out, fuel - 1u32) && spec_keyed_arms(&args[1usize], scrut, out, fuel - 1u32);
    }
    if let CoreExpr::Op(SpecOp::Implies, args) = expr {
        if args.len() == 2usize {
            if let Option::Some((s, k)) = spec_tag_test(&args[0usize], SpecOp::Eq) {
                if s != *scrut { return false; }
                for i in 0usize..out.len() {
                    if out[i].0 == Option::Some(k) { return false; }
                }
                out.push((Option::Some(k), args[1usize].clone()));
                return true;
            }
        }
    }
    false
}

/// The scrutinee and arms of exactly the `And` chain core_build makes of a spec `match` with two
/// or more arms (`spec_match_modelled`): each arm but the last is `tag(s) == k ==> body`, the last
/// is `tag(s) != k1 ==> ... ==> tag(s) != kn ==> body` over those keys in order, and every test
/// reads the same `s`. The last arm's key is `Option::None`: it takes every other constructor.
/// `Option::None` for any other conjunction, two conjoined matches among them.
fn spec_match_arms(expr: &CoreExpr) -> Option<(CoreExpr, Vec<(Option<u64>, CoreExpr)>)> with Alloc + div {
    let CoreExpr::Op(SpecOp::And, top) = expr else { return Option::None; };
    if top.len() != 2usize { return Option::None; }
    let CoreExpr::Op(SpecOp::Implies, last) = &top[1usize] else { return Option::None; };
    if last.len() != 2usize { return Option::None; }
    let Option::Some((scrut, _)) = spec_tag_test(&last[0usize], SpecOp::Ne) else { return Option::None; };
    let mut arms = Vec::<(Option<u64>, CoreExpr)>::new();
    if !spec_keyed_arms(&top[0usize], &scrut, &mut arms, 64u32) { return Option::None; }
    let mut body = &top[1usize];
    for i in 0usize..arms.len() {
        let CoreExpr::Op(SpecOp::Implies, ia) = body else { return Option::None; };
        if ia.len() != 2usize { return Option::None; }
        let Option::Some((s, k)) = spec_tag_test(&ia[0usize], SpecOp::Ne) else { return Option::None; };
        if s != scrut || arms[i].0 != Option::Some(k) { return Option::None; }
        body = &ia[1usize];
    }
    arms.push((Option::None, body.clone()));
    Option::Some((scrut, arms))
}

/// The arm a value of constructor `ctor` takes; `arms` ends with the arm for every other one.
fn spec_arm_of(arms: &[(Option<u64>, CoreExpr)], ctor: u64) -> usize {
    for ai in 0usize..arms.len() {
        if arms[ai].0 == Option::Some(ctor) { return ai; }
    }
    arms.len() - 1usize
}

/// The CIC variable for the `#[kernel]` spec identified by `raw` (its `FunId`), created on first
/// use; `Option::None` when `raw` is not a kernel spec of this crate.
fn kernel_spec_fvar_cs(ctx: &mut SpecElabCtx, hir: &HirArena, raw: u64) -> Option<TermId> with Alloc + div {
    // A `contract` binding denotes the Lean constant itself.
    for li in 0usize..hir.lean_items.len() {
        let id = hir.lean_items[li].0;
        if (id.index() as usize) < hir.items.len() && fun_id_for_hir_item(hir, id).raw() == raw {
            return Option::Some(lean_const(ctx, hir.lean_items[li].1.as_str()));
        }
    }
    for ki in 0usize..hir.kernel_items.len() {
        let id = hir.kernel_items[ki].0;
        if (id.index() as usize) >= hir.items.len() || fun_id_for_hir_item(hir, id).raw() != raw { continue; }
        for mi in 0usize..ctx.kernel_fn_fvars.len() {
            if ctx.kernel_fn_fvars[mi].ext_raw == raw { return Option::Some(ctx.kernel_fn_fvars[mi].fvar_term); }
        }
        let HirItemKind::Fn { params, ret_parts, ret_ty: hrt, .. } = &hir.items[id.index() as usize].kind else {
            return Option::None;
        };
        let rt_id = if ret_parts.len() == 1usize { ret_parts[0usize].ty } else { *hrt };
        let ret_ty = hir_ty_to_cic_ty_cs(ctx, hir, rt_id, 24u32);
        let mut fn_ty = ret_ty;
        let mut pi = params.len();
        while pi > 0usize decreases pi {
            pi -= 1usize;
            let lid = params[pi];
            if (lid.index() as usize) >= hir.locals.len() { return Option::None; }
            let pty = hir_ty_to_cic_ty_cs(ctx, hir, hir.local(lid).ty, 24u32);
            fn_ty = ctx.mk_arrow(pty, fn_ty);
        }
        let (fv, ft) = ctx.fresh_fvar();
        let name = format_item_path_core(hir, id);
        ctx.kernel_fn_fvars.push(KernelFnMeta { name, ext_raw: raw, fvar: fv, fvar_term: ft, fn_ty, ret_ty });
        return Option::Some(ft);
    }
    Option::None
}

/// The function or constant of this crate that HIR resolved a reference to (`raw` is its `FunId`);
/// `Option::None` for references HIR left unresolved or took from another crate.
fn local_ref_item_cs(ctx: &mut SpecElabCtx, hir: &HirArena, raw: u64) -> Option<HirItemId> with Alloc + div {
    let h = hir.crate_source_hash.as_bytes();
    let mut marker: u64 = 0u64;
    for i in 0usize..8usize { marker = (marker << 8u32) | (h[i] as u64); }
    let mut seen = false;
    for i in 0usize..ctx.local_refs_crates.len() {
        if ctx.local_refs_crates[i] == marker { seen = true; }
    }
    if !seen {
        ctx.local_refs_crates.push(marker);
        for i in 0usize..hir.items.len() {
            let it = &hir.items[i];
            // Extern stubs stand for other crates.
            if it.parent_mod.0 == u32::MAX { continue; }
            match &it.kind {
                HirItemKind::Fn { .. } | HirItemKind::Const { .. } => {
                    let _ = ctx.local_refs.insert(fun_id_for_hir_item(hir, it.id).raw(), u32::truncate(i));
                }
                _ => {}
            }
        }
    }
    let Option::Some(i) = ctx.local_refs.get(&raw) else { return Option::None; };
    let i = *i as usize;
    if i >= hir.items.len() || fun_id_for_hir_item(hir, hir.items[i].id).raw() != raw { return Option::None; }
    Option::Some(hir.items[i].id)
}

/// The impl self type of method `id` (`__trait__` in a trait impl); `Option::None` for free items.
fn impl_key_cs(hir: &HirArena, id: HirItemId) -> Option<String> with Alloc {
    for i in 0usize..hir.impl_self_names.len() {
        if hir.impl_self_names[i].0 == id { return Option::Some(hir.impl_self_names[i].1.clone()); }
    }
    Option::None
}

fn item_bare_name_cs(hir: &HirArena, i: usize) -> String with Alloc {
    last_path_seg(hir_name_to_string(&hir.items[i].name).as_str())
}

/// This crate's functions and constants named `name`, in any mode: `(free, methods)`.
fn count_local_named_cs(hir: &HirArena, name: &str) -> (usize, usize) with Alloc {
    let (mut free, mut methods) = (0usize, 0usize);
    for i in 0usize..hir.items.len() {
        let it = &hir.items[i];
        if it.parent_mod.0 == u32::MAX { continue; }
        match &it.kind {
            HirItemKind::Fn { .. } | HirItemKind::Const { .. } => {}
            _ => continue,
        }
        if item_bare_name_cs(hir, i).as_str() != name { continue; }
        if impl_key_cs(hir, it.id).is_some() { methods += 1usize; } else { free += 1usize; }
    }
    (free, methods)
}

/// Methods `key::name` of this crate, and types named `key`.
fn count_local_method_cs(hir: &HirArena, key: &str, name: &str) -> (usize, usize) with Alloc {
    let (mut methods, mut types) = (0usize, 0usize);
    for i in 0usize..hir.impl_self_names.len() {
        let id = hir.impl_self_names[i].0.index() as usize;
        if hir.impl_self_names[i].1.as_str() == key && id < hir.items.len()
            && item_bare_name_cs(hir, id).as_str() == name {
            methods += 1usize;
        }
    }
    for i in 0usize..hir.items.len() {
        match &hir.items[i].kind {
            HirItemKind::Struct { .. } | HirItemKind::Enum { .. } => {
                if hir_name_to_string(&hir.items[i].name).as_str() == key { types += 1usize; }
            }
            _ => {}
        }
    }
    (methods, types)
}

/// The definition of local function or constant `id`, or `Option::None` when no definition is
/// provably that item. An executable function is elaborated from its own Core₀. Ghost functions
/// and constants are elaborated by the law side, which indexes root-module items only and names
/// them by bare name (`Type.name` for methods), so the name must identify `id`.
/// Whether `id` is an executable function that may trap or has a `requires`. Its model has a value
/// at every argument, so a contract that calls it would say something the machine does not.
fn exec_fn_is_partial_cs(hir: &HirArena, id: HirItemId) -> bool {
    let i = id.index() as usize;
    if i >= hir.items.len() { return false; }
    let HirItemKind::Fn { mode, row, clauses, .. } = &hir.items[i].kind else { return false; };
    match mode { HirMode::Exec => {} _ => return false }
    if (row.index() as usize) < hir.rows.len() {
        let atoms = &hir.row(*row).atoms;
        for a in 0usize..atoms.len() {
            if let compiler::front::hir::EffectAtom::Trap = atoms[a] { return true; }
        }
    }
    for c in 0usize..clauses.len() {
        let ci = clauses[c].index() as usize;
        if ci < hir.clauses.len() {
            if let ClauseKind::Requires = hir.clauses[ci].kind { return true; }
        }
    }
    false
}

fn local_def_cs(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, id: HirItemId) -> Option<NameId> with Alloc + div {
    if exec_fn_is_partial_cs(hir, id) { return Option::None; }
    for ii in 0usize..core_out.item_funs.len() {
        if core_out.item_funs[ii].0 != id { continue; }
        let Option::Some(fi) = lookup_core_fun_idx(core_out, core_out.item_funs[ii].1) else { return Option::None; };
        // A spec calls a function of its values: the model of a `&mut` parameter is not one.
        if walk_mut_params(core_out, core_out.item_funs[ii].1).len() > 0usize { return Option::None; }
        return match elaborate_core_fun_by_idx(ctx, hir, core_out, fi) {
            Result::Ok(n) => Option::Some(n),
            Result::Err(_) => Option::None,
        };
    }
    let i = id.index() as usize;
    if i >= hir.items.len() || hir.items[i].parent_mod.0 != 0u32 { return Option::None; }
    let name = item_bare_name_cs(hir, i);
    let cic = match impl_key_cs(hir, id) {
        Option::Some(key) => {
            let (methods, types) = count_local_method_cs(hir, key.as_str(), name.as_str());
            if key.as_str() == "__trait__" || methods != 1usize || types > 1usize { return Option::None; }
            let ty_nm = ctx.unit_child_name(key.as_str());
            ctx.arena.name_str(ty_nm, name.as_str())
        }
        Option::None => {
            let (free, _) = count_local_named_cs(hir, name.as_str());
            if free != 1usize { return Option::None; }
            ctx.unit_child_name(name.as_str())
        }
    };
    // An indexed family's type former is its name; it has no definition of its own.
    let spec_item = match &hir.items[i].kind {
        HirItemKind::Fn { mode: HirMode::Exec, .. } => false,
        HirItemKind::Fn { .. } => true,
        _ => false,
    };
    let family = spec_item && impl_key_cs(hir, id).is_none() && ctx.families.contains_key(&cic.index());
    if !(family || ctx.def_by_cic_name.contains_key(&cic.index())) || ctx.ambiguous_defs.contains_key(&cic.index()) {
        return Option::None;
    }
    Option::Some(cic)
}

/// Whether the certificate states the contract of function `id` (see `kernel_contract`).
fn is_cert_target_cs(hir: &HirArena, id: HirItemId) -> bool with Alloc + div {
    let obls = analyze_kernel_obligations(hir);
    for i in 0usize..obls.targets.len() {
        if obls.targets[i].item == id { return true; }
    }
    false
}

/// Whether the certificate analysis counts the loop invariant `clause` as a kernel-spec clause.
fn is_certified_invariant_cs(hir: &HirArena, clause: &Clause) -> bool with Alloc + div {
    let taint = build_taint(hir);
    let mut found = false;
    for c in 0usize..hir.clauses.len() {
        let hc = &hir.clauses[c];
        let invariant = match &hc.kind { ClauseKind::Invariant => true, _ => false };
        if !invariant || hc.span.col != clause.span.lo || hc.span.col.wrapping_add(hc.span.len) != clause.span.hi { continue; }
        if !mentions_taint(hir, &taint, hc.expr, true) { return false; }
        found = true;
    }
    found
}

/// Applies the CIC constant `dn` to the lowered `args`.
fn apply_def_cs(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId],
    ret_term: Option<TermId>, ret_ty: TermId, ret_parts_cnt: usize,
    q_binds: &mut Vec<(u32, TermId, TermId)>, args: &Vec<CoreExpr>, dn: NameId, expect_prop: bool, fuel: u32,
) -> Option<TermId> with Alloc + div decreases fuel {
    if fuel == 0u32 { return Option::None; }
    let mut cur = ctx.arena.const_term(dn, &[]);
    for ai in 0usize..args.len() {
        let at = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[ai], false, fuel - 1u32)?;
        cur = ctx.arena.app(cur, at);
    }
    let rt = match ctx.def_ret_by_cic.get(&dn.index()) { Option::Some(t) => *t, Option::None => ctx.base.nat_ty };
    Option::Some(if expect_prop && rt == ctx.base.bool_ty { ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true) } else { cur })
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
            let n_quants = core_out.quant_metas.len() as u64;
            let is_def = raw >= CORE_DEF_FORALL_EXT_BASE && raw - CORE_DEF_FORALL_EXT_BASE < n_quants;
            if is_def || (raw >= CORE_QUANT_EXT_BASE && raw - CORE_QUANT_EXT_BASE < n_quants) {
                let qid = u32::truncate(raw - if is_def { CORE_DEF_FORALL_EXT_BASE } else { CORE_QUANT_EXT_BASE });
                let mut q_idx_opt: Option<usize> = Option::None;
                for qi in 0usize..core_out.quant_metas.len() {
                    if core_out.quant_metas[qi].q_id == qid {
                        q_idx_opt = Option::Some(qi);
                        break;
                    }
                }
                let Option::Some(qidx) = q_idx_opt else { return Option::None; };
                if args.is_empty() { return Option::None; }
                // Definedness of a quantified body is required for every value of the binders.
                let is_forall = is_def || core_out.quant_metas[qidx].is_forall;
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
                let body_opt = if is_def {
                    lower_core_def_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], next)
                } else {
                    lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], true, next)
                };
                while q_binds.len() > mark { let _ = q_binds.pop(); }
                while env.st.vars.len() > st_mark { let _ = env.st.vars.pop(); }
                let Option::Some(mut cur) = body_opt else { return Option::None; };
                let mut bi2 = nb;
                while bi2 > 0usize decreases bi2 {
                    bi2 -= 1usize;
                    let (fv, bty) = fvs[bi2];
                    let tid = core_out.quant_metas[qidx].binder_tys[bi2];
                    cur = match guard_binder(ctx, hir, tid, bty, fv, is_forall, cur) {
                        Result::Ok(g) => g,
                        Result::Err(why) => {
                            env.refusal = why;
                            return Option::None;
                        }
                    };
                    cur = if is_forall { ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, bty, fv, cur) } else {
                        ctx.mk_app2(ctx.base.exists_1, bty, ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, bty, fv, cur))
                    };
                }
                return Option::Some(cur);
            }
            if let Option::Some(kfv) = kernel_spec_fvar_cs(ctx, hir, raw) {
                let mut cur = kfv;
                for ai in 0usize..args.len() {
                    let at = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[ai], false, next)?;
                    cur = ctx.arena.app(cur, at);
                }
                return Option::Some(cur);
            }
            // A reference HIR resolved to this crate binds to exactly that definition.
            if let Option::Some(id) = local_ref_item_cs(ctx, hir, raw) {
                let dn = local_def_cs(ctx, hir, core_out, id)?;
                return apply_def_cs(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, args, dn, expect_prop, fuel);
            }
            let ext_name = resolve_ext_spec_name(core_out, raw);
            if ext_name.is_empty() { return Option::None; }
            let short = last_path_seg(ext_name.as_str());
            // Qualified standard algebraic/sequence ops (NEVER bare short names!).
            if names_std_item(ext_name.as_str(), "Seq::empty") && args.is_empty() {
                ctx.ensure_list_helpers();
                return Option::Some(ctx.arena.app(ctx.base.list_nil_0, ctx.base.nat_ty));
            }
            if names_std_item(ext_name.as_str(), "Seq::singleton") && args.len() == 1usize {
                ctx.ensure_list_helpers();
                let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let vt = infer_exec_cic_ty(ctx, env, v);
                return Option::Some(ctx.mk_app3(ctx.base.list_cons_0, vt, v, ctx.arena.app(ctx.base.list_nil_0, vt)));
            }
            if (names_std_item(ext_name.as_str(), "Seq::push") || ext_name.as_str() == "push") && args.len() == 2usize {
                ctx.ensure_list_helpers();
                let s = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                if ext_name.as_str() != "push" || { let seen = infer_exec_cic_ty(ctx, env, s); list_elem_ty_cs(ctx, seen).is_some() } {
                    let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                    let seen = infer_exec_cic_ty(ctx, env, s);
                    let ety = match list_elem_ty_cs(ctx, seen) { Option::Some(e) => e, Option::None => infer_exec_cic_ty(ctx, env, v) };
                    return Option::Some(ctx.mk_app3(ctx.helpers.list_snoc_def, ety, s, v));
                }
            }
            if names_std_item(ext_name.as_str(), "Seq::append") && args.len() == 2usize {
                ctx.ensure_list_helpers();
                let a = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let b = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                let seen = infer_exec_cic_ty(ctx, env, a);
                let ety = match list_elem_ty_cs(ctx, seen) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
                return Option::Some(ctx.mk_app3(ctx.base.list_append_0, ety, a, b));
            }
            if names_std_item(ext_name.as_str(), "Option::Some") && args.len() == 1usize {
                ctx.ensure_option_inductive();
                let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                return Option::Some(ctx.mk_app2(ctx.helpers.opt_some_0, infer_exec_cic_ty(ctx, env, v), v));
            }
            if names_std_item(ext_name.as_str(), "Option::None") && args.is_empty() {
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
            if names_std_item(ext_name.as_str(), "Ordering::Less") || names_std_item(ext_name.as_str(), "Ordering::Equal") || names_std_item(ext_name.as_str(), "Ordering::Greater") {
                let onm = ctx.ensure_ordering_inductive();
                return Option::Some(ctx.arena.const_term(ctx.arena.name_str(onm, short.as_str()), &[]));
            }
            // Anything HIR did not resolve to this crate never binds to one of its definitions by name.
            let (free_n, method_n) = count_local_named_cs(hir, short.as_str());
            let dn_opt = if free_n + method_n > 0usize || hir.is_foreign_name(raw) {
                Option::None
            } else {
                match lookup_def_cic_by_ext_name(ctx, ext_name.as_str()) {
                    Option::Some(dn) => Option::Some(dn),
                    Option::None => match elaborate_core_exec_fn_by_name(ctx, hir, core_out, ext_name.as_str()) { Result::Ok(dn) => Option::Some(dn), Result::Err(_) => Option::None },
                }
            };
            if let Option::Some(dn) = dn_opt {
                return apply_def_cs(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, args, dn, expect_prop, fuel);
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
                    if let Option::Some((scrut_e, arms)) = spec_match_arms(expr) {
                        let st_t = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &scrut_e, false, next)?;
                        let sty = infer_exec_cic_ty(ctx, env, st_t);
                        let (sh, sa) = ctx.unfold_app_head(sty);
                        if ctx.helpers.opt_emitted && sa.len() == 1usize {
                            if let TermNode::Const { name, .. } = ctx.arena.term_node(sh) {
                                if name == ctx.helpers.opt_name {
                                    let ety = sa[0usize];
                                    let none_p = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &arms[spec_arm_of(arms.as_slice(), 0u64)].1, true, next)?;
                                    let (fv_s, s_t) = ctx.fresh_fvar();
                                    let (em, vm) = (env.enum_fields.len(), env.st.vars.len());
                                    env.enum_fields.push(CoreEnumField { scrut: st_t, fidx: 1u32, val: s_t, ty: ety });
                                    env.st.vars.push(VarBind { fvar: fv_s, term: s_t, ty: ety });
                                    let some_opt = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &arms[spec_arm_of(arms.as_slice(), 1u64)].1, true, next);
                                    while env.enum_fields.len() > em { let _ = env.enum_fields.pop(); }
                                    while env.st.vars.len() > vm { let _ = env.st.vars.pop(); }
                                    let some_p = some_opt?;
                                    let (fom, _) = ctx.fresh_fvar();
                                    return Option::Some(ctx.mk_app5(ctx.helpers.opt_rec_1_0, ety, ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, sty, fom, ctx.base.prop_ty), none_p, ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, ety, fv_s, some_p), st_t));
                                }
                            }
                        }
                        // A tag test on a type with one constructor or none is a struct field test
                        // the source wrote; the conjunction below means it as written.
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
                                    // Exactly one arm applies; one that cannot be stated fails the clause.
                                    let arm_opt = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &arms[spec_arm_of(arms.as_slice(), ci as u64)].1, true, next);
                                    while env.enum_fields.len() > em { let _ = env.enum_fields.pop(); }
                                    while env.st.vars.len() > vm { let _ = env.st.vars.pop(); }
                                    let mut arm_p = arm_opt?;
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
                let seen = infer_exec_cic_ty(ctx, env, bt);
                let ety = match list_elem_ty_cs(ctx, seen) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
                Option::Some(ctx.mk_app2(ctx.helpers.list_len_def, ety, bt))
            }
            SpecOp::WordOp(CoreOp::Index) => {
                if args.len() < 2usize { return Option::None; }
                let bt = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                let it = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], false, next)?;
                ctx.ensure_list_helpers();
                let seen = infer_exec_cic_ty(ctx, env, bt);
                let ety = match list_elem_ty_cs(ctx, seen) { Option::Some(e) => e, Option::None => ctx.base.nat_ty };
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
            SpecOp::WordOp(CoreOp::Not(w)) => {
                if args.is_empty() { return Option::None; }
                let av = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                Option::Some(core_not_cic(ctx, av, *w))
            }
            SpecOp::WordOp(CoreOp::Widen(sg, fw, tw)) => {
                if args.is_empty() { return Option::None; }
                let av = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                Option::Some(eval_widen_cic(ctx, *sg, *fw, *tw, av))
            }
            SpecOp::WordOp(CoreOp::Trunc(_, tw, _)) => {
                if args.is_empty() { return Option::None; }
                let av = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)?;
                Option::Some(core_trunc_cic(ctx, av, *tw))
            }
            // Checked narrowing keeps the value; `core_spec_defined` demands that it fits.
            SpecOp::WordOp(CoreOp::Narrow(_, _, Sg::U, _)) => {
                if args.is_empty() { return Option::None; }
                lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], false, next)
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

/// Lowers a `core_spec_defined` condition with `lower_core_spec_to_cic_exec`. Connectives are
/// built directly: the match-arm reconstruction of `And` would drop conjuncts of a condition.
fn lower_core_def_to_cic_exec(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId],
    ret_term: Option<TermId>, ret_ty: TermId, ret_parts_cnt: usize,
    q_binds: &mut Vec<(u32, TermId, TermId)>, d: &CoreExpr, fuel: u32,
) -> Option<TermId> with Alloc + div decreases fuel {
    if fuel == 0u32 { return Option::None; }
    let next = fuel - 1u32;
    if let CoreExpr::Op(op, args) = d {
        if args.len() == 2usize && (*op == SpecOp::And || *op == SpecOp::Implies) {
            let a = if *op == SpecOp::And {
                lower_core_def_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], next)?
            } else {
                lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[0usize], true, next)?
            };
            let b = lower_core_def_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, &args[1usize], next)?;
            return Option::Some(if *op == SpecOp::And { ctx.mk_app2(ctx.base.and_c, a, b) } else { ctx.mk_arrow(a, b) });
        }
    }
    lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, q_binds, d, true, next)
}

/// The conjunction of `facts[lo..hi]`, balanced, so that a few levels of decomposition reach every
/// fact.
fn conj_range(ctx: &mut SpecElabCtx, facts: &[TermId], lo: usize, hi: usize) -> TermId with Alloc + div {
    if hi - lo <= 1usize { return facts[lo]; }
    let mid = lo + (hi - lo) / 2usize;
    let a = conj_range(ctx, facts, lo, mid);
    let b = conj_range(ctx, facts, mid, hi);
    ctx.mk_app2(ctx.base.and_c, a, b)
}

/// The range facts of the words among `terms`, the values a block with parameter types `tys`
/// binds, as one conjunction: every value the machine holds is in its type.
fn value_ranges(ctx: &mut SpecElabCtx, fun: &FunArena<CoreDX>, tys: &[TyIx], terms: &[TermId], term_tys: &[TermId]) -> Option<TermId> with Alloc + div {
    let mut facts = Vec::<TermId>::new();
    for i in 0usize..terms.len() {
        if i >= tys.len() || i >= term_tys.len() || term_tys[i] != ctx.base.nat_ty {
            continue;
        }
        if let Option::Some(TyShape::Word(w)) = fun.spec.types.get(tys[i].index() as usize) {
            let max = ctx.arena.nat_lit(width_max_u64(*w));
            facts.push(ctx.mk_app2(ctx.base.nat_le, terms[i], max));
        }
    }
    if facts.is_empty() { return Option::None; }
    Option::Some(conj_range(ctx, facts.as_slice(), 0usize, facts.len()))
}

/// Whether a `requires` of `fun` may not be assumed whole (`core_spec_assumable`). The model then
/// records no theorem, so the walk, which assumes only what truth implies, proves the post.
fn requires_weakened(core_out: &CoreElabOutput, fun: &FunArena<CoreDX>) -> bool with Alloc + div {
    for ci in 0usize..fun.spec.contract.pre.len() {
        if core_spec_assumable(&fun.spec.contract.pre[ci].expr, &core_out.quant_metas, 64u32).is_some() {
            return true;
        }
    }
    false
}

/// A clause and, apart from it, the condition under which its translation is exact
/// (`core_spec_defined`).
fn lower_core_clause_parts_exec(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId],
    ret_term: Option<TermId>, ret_ty: TermId, ret_parts_cnt: usize, expr: &CoreExpr,
) -> Option<(TermId, Option<TermId>)> with Alloc + div {
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let p = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, &mut qb, expr, true, 32u32)?;
    let Option::Some(d) = core_spec_defined(expr, 64u32) else { return Option::Some((p, Option::None)); };
    let mut qb_d = Vec::<(u32, TermId, TermId)>::new();
    let dt = lower_core_def_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, &mut qb_d, &d, 64u32)?;
    Option::Some((p, Option::Some(dt)))
}

/// A clause that has to be proved: the clause and the condition under which its translation is
/// exact (`core_spec_defined`).
fn lower_core_clause_to_cic_exec(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId],
    ret_term: Option<TermId>, ret_ty: TermId, ret_parts_cnt: usize, expr: &CoreExpr,
) -> Option<TermId> with Alloc + div {
    let (p, d) = lower_core_clause_parts_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, ret_term, ret_ty, ret_parts_cnt, expr)?;
    match d {
        Option::Some(dt) => Option::Some(ctx.mk_app2(ctx.base.and_c, p, dt)),
        Option::None => Option::Some(p),
    }
}

/// An `ensures` clause to be proved at the exits: its definedness is due where the clause holds
/// and the parameters are in their machine types (`ranges`), facts the exit does not record.
fn lower_core_post_to_cic_exec(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_t: TermId, ret_ty: TermId, ret_parts_cnt: usize,
    ranges: Option<TermId>, expr: &CoreExpr,
) -> Option<TermId> with Alloc + div {
    let (p, d) = lower_core_clause_parts_exec(ctx, hir, core_out, env, p_terms, p_tys, &[], &[], Option::Some(r_t), ret_ty, ret_parts_cnt, expr)?;
    let Option::Some(mut g) = d else { return Option::Some(p); };
    if let Option::Some(r) = ranges { g = ctx.mk_arrow(r, g); }
    let guarded = ctx.mk_arrow(p, g);
    Option::Some(ctx.mk_app2(ctx.base.and_c, p, guarded))
}

/// The value of a ghost field or call argument, provided it is defined here.
fn lower_core_value_exec(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId], expr: &CoreExpr,
) -> Option<TermId> with Alloc + div {
    let mut qb = Vec::<(u32, TermId, TermId)>::new();
    let v = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, Option::None, ctx.base.unit_ty, 1usize, &mut qb, expr, false, 32u32)?;
    if let Option::Some(d) = core_spec_defined(expr, 64u32) {
        let mut qb_d = Vec::<(u32, TermId, TermId)>::new();
        let dt = lower_core_def_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, Option::None, ctx.base.unit_ty, 1usize, &mut qb_d, &d, 64u32)?;
        if prove_core_goal_conj(ctx, &mut env.st, dt, 6u32).is_err() {
            return Option::None;
        }
    }
    Option::Some(v)
}

fn assume_core_loop_exit_not_cond(ctx: &mut SpecElabCtx, st: &mut ProofState, law_nm: &str, cond_prop: TermId, dec_meas: TermId, fuel_t: TermId, inv_prop: TermId, inv_fin_pf: TermId, h_exit_pf: TermId) -> Result<(), SpecElabErr> with Alloc + div {
    let (nat, d, zero, one) = (ctx.base.nat_ty, BinderInfo::Default, ctx.arena.nat_lit(0u64), ctx.arena.nat_lit(1u64));
    let (fhc_ex, hc_ex) = ctx.fresh_fvar();
    let (fx_l, x_l) = ctx.fresh_fvar();
    let hpos = {
        let mut snc = st.clone_state();
        ctx.assume_hyp(&mut snc, hc_ex, cond_prop, 8u32);
        match ctx.prove_goal(&mut snc, ctx.mk_app2(ctx.base.nat_lt, zero, dec_meas), 8u32) {
            Result::Ok(p) => p, Result::Err(_) => { let shown = ctx.mk_app2(ctx.base.nat_lt, zero, dec_meas); return Result::Err(model_err_cs(ctx, law_nm, "measure > 0", "loop measure not proved positive", shown)) }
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

/// The `ModelProofs` key of the preconditions of the call at `pt`, apart from `assert` indices.
fn call_pre_key(pt: Pt) -> usize {
    (1usize << 48) + (pt.blk as usize) * (1usize << 24) + (pt.at as usize)
}

/// The key of the model's proof of `lemma_pres` entry `i`.
fn lemma_pre_key(i: usize) -> usize {
    (1usize << 50) + i
}

/// The key of the model's proof of `point_pres` entry `i`.
fn point_pre_key(i: usize) -> usize {
    (1usize << 51) + i
}

/// The conjuncts of `e`, each under the guards of `e`: a precondition may have more than the
/// lowering and the prover split.
fn split_pre(e: &CoreExpr, out: &mut Vec<CoreExpr>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel > 0u32 {
        if let CoreExpr::Op(SpecOp::And, args) = e {
            if args.len() >= 2usize {
                for i in 0usize..args.len() { split_pre(&args[i], out, fuel - 1u32); }
                return;
            }
        }
        if let CoreExpr::Op(SpecOp::Implies, args) = e {
            if args.len() == 2usize {
                let mut inner = Vec::<CoreExpr>::new();
                split_pre(&args[1usize], &mut inner, fuel - 1u32);
                for i in 0usize..inner.len() {
                    out.push(CoreExpr::Op(SpecOp::Implies, Vec::from([args[0usize].clone(), inner[i].clone()])));
                }
                return;
            }
        }
    }
    out.push(e.clone());
}

/// Proves the precondition `e` in the model at this point, pending it under `key`.
fn model_pre(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, key: usize, e: &CoreExpr, env: &mut CoreExecEnv, p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId], lets: &mut Vec<(u64, TermId, TermId)>) with Alloc + div {
    let mut parts = Vec::<CoreExpr>::new();
    split_pre(e, &mut parts, 64u32);
    // Each conjunct may use the ones before it; the model's own facts are left as they were.
    let mut st_acc = env.st.clone_state();
    for k in 0usize..parts.len() {
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(mut goal) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, Option::None, ctx.base.unit_ty, 1usize, &mut qb, &parts[k], true, 256u32) else {
            ctx.model_proofs.fail_assert(fid.raw(), key);
            return;
        };
        if let Option::Some(d) = core_spec_defined(&parts[k], 256u32) {
            let mut qb_d = Vec::<(u32, TermId, TermId)>::new();
            let Option::Some(dt) = lower_core_def_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, Option::None, ctx.base.unit_ty, 1usize, &mut qb_d, &d, 256u32) else {
                ctx.model_proofs.fail_assert(fid.raw(), key);
                return;
            };
            goal = ctx.mk_app2(ctx.base.and_c, goal, dt);
        }
        ctx.instantiate_fn_ensures_in_term(goal, &mut st_acc, 16u32);
        let mut st_try = st_acc.clone_state();
        let mut res = prove_core_goal_conj(ctx, &mut st_try, goal, 10u32);
        if res.is_err() {
            walk_instantiate_unfolded(ctx, goal, &mut st_try, 4u32);
            res = prove_core_goal_conj(ctx, &mut st_try, goal, 10u32);
        }
        let Result::Ok(pf) = res else {
            ctx.model_proofs.fail_assert(fid.raw(), key);
            return;
        };
        ctx.assume_hyp(&mut st_acc, pf, goal, 6u32);
        let marker = ctx.model_proofs.pend_assert(fid.raw(), key);
        lets.push((marker, goal, pf));
    }
}

/// Records what the lemma call `call_id` at `pt` owes as proved by the model: by the proofs of
/// every hypothesis of the lemma's theorem (`hyps`, if the call applied it), else by proving the
/// precondition itself. Either way it is kernel-checked like the `assert`s of
/// `run_point_asserts_at`, so the safety walk need not express it.
fn model_lemma_pres(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, pt: Pt, call_id: u32, call: &CoreExpr, hyps: &Option<Vec<(TermId, TermId)>>, env: &mut CoreExecEnv, p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId], lets: &mut Vec<(u64, TermId, TermId)>) with Alloc + div {
    let reqs = match call {
        CoreExpr::Call(ext, _) => law_requires_cs(hir, ext.raw()),
        _ => 0usize,
    };
    for i in 0usize..core_out.lemma_pres.len() {
        if core_out.lemma_pres[i].0 != fid || core_out.lemma_pres[i].1 != pt || core_out.lemma_pres[i].2 != call_id { continue; }
        let key = lemma_pre_key(i);
        if let Option::Some(hs) = hyps {
            if reqs > 0usize && hs.len() >= reqs {
                for k in 0usize..hs.len() {
                    let marker = ctx.model_proofs.pend_assert(fid.raw(), key);
                    lets.push((marker, hs[k].0, hs[k].1));
                }
                continue;
            }
        }
        model_pre(ctx, hir, core_out, fid, key, &core_out.lemma_pres[i].3, env, p_terms, p_tys, r_terms, r_tys, lets);
    }
}

/// Proves each precondition of the callee whose model `call_t` applies, as the walk may be unable
/// to express them (a `Vec`'s elements): recorded like the `assert`s of `run_point_asserts_at`.
fn model_call_pres(ctx: &mut SpecElabCtx, env: &CoreExecEnv, fid: FunId, pt: Pt, call_t: TermId, lets: &mut Vec<(u64, TermId, TermId)>) with Alloc + div {
    let (head, args) = ctx.unfold_app_head(call_t);
    let TermNode::Const { name, .. } = ctx.arena.term_node(head) else { return; };
    let Option::Some(ei_ref) = ctx.fn_ensures_by_cic.get(&name.index()) else { return; };
    let ei = *ei_ref;
    let n = ctx.fn_ensures[ei].param_count;
    let reqs = ctx.fn_ensures[ei].req_count;
    if args.len() != n || reqs == 0usize { return; }
    let key = call_pre_key(pt);
    let mut cur_ty = ctx.fn_ensures[ei].thm_ty;
    for i in 0usize..(n + reqs) {
        let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) else {
            ctx.model_proofs.fail_assert(fid.raw(), key);
            return;
        };
        let arg = if i < n { args[i] } else {
            let mut st_try = env.st.clone_state();
            ctx.instantiate_fn_ensures_in_term(dom, &mut st_try, 16u32);
            let mut res = prove_core_goal_conj(ctx, &mut st_try, dom, 6u32);
            if res.is_err() {
                walk_instantiate_unfolded(ctx, dom, &mut st_try, 4u32);
                res = prove_core_goal_conj(ctx, &mut st_try, dom, 6u32);
            }
            let Result::Ok(pf) = res else {
                ctx.model_proofs.fail_assert(fid.raw(), key);
                return;
            };
            let marker = ctx.model_proofs.pend_assert(fid.raw(), key);
            lets.push((marker, dom, pf));
            pf
        };
        let Result::Ok(next) = instantiate1(&mut ctx.arena, body, arg) else {
            ctx.model_proofs.fail_assert(fid.raw(), key);
            return;
        };
        cur_ty = next;
    }
}

/// The number of `requires` clauses of the `law` that `raw` names.
fn law_requires_cs(hir: &HirArena, raw: u64) -> usize with Alloc {
    for i in 0usize..hir.items.len() {
        let it = &hir.items[i];
        if it.parent_mod.0 == u32::MAX || fun_id_for_hir_item(hir, it.id).raw() != raw { continue; }
        let HirItemKind::Law { clauses, .. } = &it.kind else { continue; };
        let mut n = 0usize;
        for c in 0usize..clauses.len() {
            let cid = clauses[c];
            if (cid.index() as usize) < hir.clauses.len() && hir.clause(cid).kind == ClauseKind::Requires { n += 1usize; }
        }
        return n;
    }
    0usize
}

/// The free, non-generic `law` of this crate that `raw` names: the one law item with its bare name.
fn law_item_cs(hir: &HirArena, raw: u64) -> Option<String> with Alloc {
    let mut found: Option<usize> = Option::None;
    for i in 0usize..hir.items.len() {
        let it = &hir.items[i];
        if it.parent_mod.0 == u32::MAX || fun_id_for_hir_item(hir, it.id).raw() != raw { continue; }
        match &it.kind {
            HirItemKind::Law { is_trait_member: false, .. } => {}
            _ => return Option::None,
        }
        if impl_key_cs(hir, it.id).is_some() { return Option::None; }
        found = Option::Some(i);
    }
    let Option::Some(i) = found else { return Option::None; };
    let name = item_bare_name_cs(hir, i);
    // The theorem is found by this name, so it must not be shared.
    for j in 0usize..hir.items.len() {
        if j == i || hir.items[j].parent_mod.0 == u32::MAX { continue; }
        if let HirItemKind::Law { .. } = &hir.items[j].kind {
            if item_bare_name_cs(hir, j) == name { return Option::None; }
        }
    }
    Option::Some(name)
}

/// Does `e` read a `let ghost` snapshot of a value built in the body? Only the walk binds those.
fn reads_snapshot_cs(e: &CoreExpr, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 { return false; }
    match e {
        CoreExpr::Val(CoreOpnd::Param(k)) => *k >= CORE_GHOST_SNAPSHOT_BASE,
        CoreExpr::Op(_, args) | CoreExpr::Call(_, args) => {
            for i in 0usize..args.len() {
                if reads_snapshot_cs(&args[i], fuel - 1u32) { return true; }
            }
            false
        }
        _ => false,
    }
}

/// The source name of the item `raw` names, for messages.
fn callee_name_cs(hir: &HirArena, core_out: &CoreElabOutput, raw: u64) -> String with Alloc {
    for i in 0usize..core_out.spec_ext_names.len() {
        if core_out.spec_ext_names[i].0 != raw { continue; }
        let full = core_out.spec_ext_names[i].1.as_str();
        let bs = full.as_bytes();
        let start: usize = if full.starts_with("crate::") { 7usize } else { 0usize };
        let mut out = String::new();
        for j in start..bs.len() { out.push(bs[j] as char); }
        return out;
    }
    for i in 0usize..hir.items.len() {
        let it = &hir.items[i];
        if it.parent_mod.0 != u32::MAX && fun_id_for_hir_item(hir, it.id).raw() == raw {
            return item_bare_name_cs(hir, i);
        }
    }
    String::from_str("?")
}

/// A `law` call in the `by` block of an `assert`: the law's theorem at these arguments, with each
/// hypothesis proved here, becomes a fact of the model. The proof term is checked by the kernels
/// like the rest; a call that cannot be instantiated adds nothing, and is noted.
fn assume_lemma_call(
    ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, env: &mut CoreExecEnv,
    p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId], e: &CoreExpr, src_at: u32,
) -> Option<Vec<(TermId, TermId)>> with Alloc + div {
    let owner = env.fn_name.clone();
    let CoreExpr::Call(ext, args) = e else {
        ctx.note_dropped(owner.as_str(), src_at, "?", "it is not a direct call of a `law`", 0usize);
        return Option::None;
    };
    let Option::Some(callee) = law_item_cs(hir, ext.raw()) else {
        let name = callee_name_cs(hir, core_out, ext.raw());
        ctx.note_dropped(owner.as_str(), src_at, name.as_str(), "it is not a free, non-generic `law` with a name of its own", 0usize);
        return Option::None;
    };
    let thm = ctx.unit_child_name(callee.as_str());
    let mut stated: Option<TermId> = Option::None;
    for di in 0usize..ctx.decls.len() {
        if let crate::spec_elab::SpecDecl::Thm { name, ty, .. } = &ctx.decls[di] {
            if *name == thm { stated = Option::Some(*ty); break; }
        }
    }
    let Option::Some(mut cur_ty) = stated else {
        ctx.note_dropped(owner.as_str(), src_at, callee.as_str(), "no theorem of it exists yet (only a `contract` law is proved before the functions)", 0usize);
        return Option::None;
    };
    let mut cur_pf = ctx.arena.const_term(thm, &[]);
    for ai in 0usize..args.len() {
        let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) else {
            ctx.note_dropped(owner.as_str(), src_at, callee.as_str(), "is one more than its theorem takes", ai + 1usize);
            return Option::None;
        };
        if let TermNode::Sort(_) = ctx.arena.term_node(dom) {
            ctx.note_dropped(owner.as_str(), src_at, callee.as_str(), "would be a type: generic laws are not applied", ai + 1usize);
            return Option::None;
        }
        let mut qb = Vec::<(u32, TermId, TermId)>::new();
        let Option::Some(at) = lower_core_spec_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, Option::None, ctx.base.unit_ty, 1usize, &mut qb, &args[ai], false, 32u32) else {
            let why = if reads_snapshot_cs(&args[ai], 32u32) {
                "reads a `let ghost` of a value built in the body, which the function model does not bind"
            } else {
                "cannot be expressed in the function model"
            };
            ctx.note_dropped(owner.as_str(), src_at, callee.as_str(), why, ai + 1usize);
            return Option::None;
        };
        let Result::Ok(next) = instantiate1(&mut ctx.arena, body, at) else {
            ctx.note_dropped(owner.as_str(), src_at, callee.as_str(), "cannot be substituted into its theorem", ai + 1usize);
            return Option::None;
        };
        cur_pf = ctx.arena.app(cur_pf, at);
        cur_ty = next;
    }
    // The hypotheses are the leading non-dependent arrows; one that is not proved here stays in
    // the fact as its antecedent.
    let mut hyps = Vec::<(TermId, TermId)>::new();
    let mut all = true;
    for _ in 0usize..64usize {
        let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) else { break; };
        if ctx.arena.loose_bvar_bound(body) != 0u32 { break; }
        let mut st_try = env.st.clone_state();
        ctx.instantiate_fn_ensures_in_term(dom, &mut st_try, 16u32);
        let Result::Ok(pf) = prove_core_goal_conj(ctx, &mut st_try, dom, 10u32) else {
            let mut what = String::from_str("lemma call `");
            what.push_str(callee.as_str());
            what.push_str("`: hypothesis not proved, so its conclusion is known only under it");
            ctx.note_goal(owner.as_str(), src_at, what.as_str(), dom);
            all = false;
            break;
        };
        hyps.push((dom, pf));
        cur_pf = ctx.arena.app(cur_pf, pf);
        cur_ty = body;
    }
    ctx.assume_hyp(&mut env.st, cur_pf, cur_ty, 6u32);
    if all { Option::Some(hyps) } else { Option::None }
}

fn run_point_asserts_at(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, pt: Pt, env: &mut CoreExecEnv, p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId], prove: bool, lets: &mut Vec<(u64, TermId, TermId)>) with Alloc + div {
    if !prove { return; }
    for pai in 0usize..core_out.point_asserts.len() {
        let pa = &core_out.point_asserts[pai];
        if pa.fid != fid || pa.pt != pt { continue; }
        if pa.is_lemma {
            let hyps = assume_lemma_call(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, &pa.expr, pa.src_at);
            model_lemma_pres(ctx, hir, core_out, fid, pt, pa.call_id, &pa.expr, &hyps, env, p_terms, p_tys, r_terms, r_tys, lets);
            continue;
        }
        let mut proven = false;
        let mut goal: Option<TermId> = Option::None;
        if let Option::Some(prop_t) = lower_core_clause_to_cic_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms, r_tys, Option::None, ctx.base.unit_ty, 1usize, &pa.expr) {
            goal = Option::Some(prop_t);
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
                let mut res = prove_core_goal_conj(ctx, &mut st_try, prop_t, 6u32);
                if res.is_err() {
                    walk_instantiate_unfolded(ctx, prop_t, &mut st_try, 4u32);
                    res = prove_core_goal_conj(ctx, &mut st_try, prop_t, 6u32);
                }
                if let Result::Ok(pf) = res {
                    ctx.assume_hyp(&mut env.st, pf, prop_t, 6u32);
                    let marker = ctx.model_proofs.pend_assert(fid.raw(), pai);
                    lets.push((marker, prop_t, pf));
                    proven = true;
                }
            }
        }
        if !proven && !pa.is_lemma {
            ctx.model_proofs.fail_assert(fid.raw(), pai);
            let owner = env.fn_name.clone();
            match goal {
                Option::Some(g) => ctx.note_goal(owner.as_str(), pa.src_at, "`assert` not proved by the function model", g),
                Option::None => ctx.diag.note(owner.as_str(), pa.src_at, String::from_str(if reads_snapshot_cs(&pa.expr, 32u32) {
                    "the function model cannot express this `assert`: it reads a `let ghost` of a value built in the body"
                } else {
                    "the function model cannot express this `assert`"
                })),
            }
        }
    }
    for i in 0usize..core_out.point_pres.len() {
        if core_out.point_pres[i].0 != fid || core_out.point_pres[i].1 != pt { continue; }
        model_pre(ctx, hir, core_out, fid, point_pre_key(i), &core_out.point_pres[i].2, env, p_terms, p_tys, r_terms, r_tys, lets);
    }
}

/// `a << k` loses no bits when `a` was widened or truncated from a type at least `k` bits narrower
/// than the shifted one (its value is bounded by its source type on every non-trapping path).
fn typed_shl_fits(a: &Opnd<CoreDX>, k: Option<u64>, res_bits: &[(u32, u64)], width: u64) -> bool {
    if let (Opnd::Res(r), Option::Some(k)) = (a, k) {
        for i in 0usize..res_bits.len() {
            if res_bits[i].0 == *r {
                return res_bits[i].1 <= width && k <= width - res_bits[i].1;
            }
        }
    }
    false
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
    // Unit-typed operands are values the model does not represent (string literals, unlowered
    // constants); they would all compare equal.
    if ta == ctx.base.unit_ty || tb == ctx.base.unit_ty { return Option::None; }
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
    lets: &mut Vec<(u64, TermId, TermId)>,
) -> Result<Option<TermId>, SpecElabErr> with Alloc + div {
    // Results whose value is bounded by a narrower source type: (result index, bits).
    let mut res_bits = Vec::<(u32, u64)>::new();
    let mut div_self_res_opt: Option<TermId> = Option::None;
    for ii in 0usize..blk.body.len() {
        let pt = Pt::new(blk_id, u32::truncate(ii));
        run_point_asserts_at(ctx, hir, core_out, fid, pt, env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), prove, lets);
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
                        // The result replaces what the havoc forgets, which must be the receiver:
                        // after `v[0].push(x)` it is all of `v`.
                        let mut own = false;
                        if let Inst::Op(_, hargs) = &blk.body[ii].0 {
                            own = hargs.len() == 3usize && eval_core_opnd_exec(ctx, &hargs[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0 == old_v;
                        }
                        if let (true, Option::Some(mut ety)) = (own, list_elem_ty_cs(ctx, old_ty)) {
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
                CoreOp::Chk(bin, sg, w) => {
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
                        // A checked shift only traps on the amount; bits above the width are lost.
                        Bin::Shl => {
                            let exact = ctx.mk_app2(ctx.base.nat_mul, a, ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b));
                            let fits = ctx.mk_app2(ctx.base.nat_le, exact, ctx.arena.nat_lit(width_max_u64(w)));
                            if typed_shl_fits(&args[0usize], ctx.try_nat_lit(b), res_bits.as_slice(), width_bits_u64(w)) || ctx.prove_goal(&mut env.st, fits, 4u32).is_ok() { exact } else { core_trunc_cic(ctx, exact, w) }
                        }
                        Bin::Shr => ctx.mk_app2(ctx.base.nat_div, a, ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), b)),
                        _ => return Result::Err(core_exec_err("unsupported chk binop")),
                    };
                }
                CoreOp::Wrap(bin, w, pk) => {
                    if args.len() < 2usize { return Result::Err(core_exec_err("wrap arity")); }
                    // `>>` on a signed word copies the sign bit, which `Nat` division does not.
                    if bin == Bin::Shr && pk.is_signed() { return Result::Err(core_exec_err("signed wrapping_shr")); }
                    let (a, _) = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    let (b, _) = eval_core_opnd_exec(ctx, &args[1usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice());
                    t0 = ctx.base.nat_ty;
                    let m = ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(width_bits_u64(w)));
                    v0 = match bin {
                        Bin::Add => ctx.mk_app2(ctx.base.nat_mod, ctx.mk_app2(ctx.base.nat_add, a, b), m),
                        Bin::Sub => ctx.mk_wrap_sub(a, b, m),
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
                CoreOp::Not(w) => {
                    if args.is_empty() { return Result::Err(core_exec_err("not arity")); }
                    let a = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                    v0 = core_not_cic(ctx, a, w);
                    t0 = ctx.base.nat_ty;
                    res_bits.push((u32::truncate(r_terms.len()), width_bits_u64(w)));
                }
                CoreOp::Widen(sg, fw, tw) => {
                    if args.is_empty() { return Result::Err(core_exec_err("widen arity")); }
                    let av = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                    v0 = eval_widen_cic(ctx, sg, fw, tw, av);
                    t0 = ctx.base.nat_ty;
                    if sg != Sg::S { res_bits.push((u32::truncate(r_terms.len()), width_bits_u64(fw))); }
                }
                CoreOp::Trunc(_, to_w, _) => {
                    if args.is_empty() { return Result::Err(core_exec_err("cast arity")); }
                    let a = eval_core_opnd_exec(ctx, &args[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                    v0 = core_trunc_cic(ctx, a, to_w);
                    t0 = ctx.base.nat_ty;
                    res_bits.push((u32::truncate(r_terms.len()), width_bits_u64(to_w)));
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
                                // Arguments are in slot order, one per constructor field (after the
                                // discriminant of an enum); an erased field's value is its ghost one.
                                let off: usize = if is_enum { 1usize } else { 0usize };
                                for fi_f in 0usize..nf {
                                    let ac = fi_f + off;
                                    let mut gfi: Option<usize> = Option::None;
                                    for gi in 0usize..core_out.ghost_field_exprs.len() {
                                        if core_out.ghost_field_exprs[gi].0 == fid && core_out.ghost_field_exprs[gi].1 == pt && core_out.ghost_field_exprs[gi].2 == ac {
                                            gfi = Option::Some(gi);
                                            break;
                                        }
                                    }
                                    if let Option::Some(gi) = gfi {
                                        let Option::Some(gv) = lower_core_value_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), &core_out.ghost_field_exprs[gi].3) else {
                                            return Result::Err(core_exec_err("ghost field value is unexpressible or may trap"));
                                        };
                                        cur = ctx.arena.app(cur, gv);
                                    } else if ac < args.len() {
                                        cur = ctx.arena.app(cur, eval_core_opnd_exec(ctx, &args[ac], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0);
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
                                        let fn_ret = if env.out_tys.is_empty() { sink.ret_ty() } else { env.out_ret };
                                        let (_, sa) = ctx.unfold_app_head(fn_ret);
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
                    // A callee with `&mut` parameters returns their final values after its result.
                    let n_muts = walk_mut_params(core_out, *callee_fid).len();
                    if n_muts > 0usize && n_outs != 1usize + n_muts {
                        return Result::Err(core_exec_err("unsupported &mut call in functional model"));
                    }
                    let is_div_self = match sink { CoreExecSink::DivFuel { self_fid, .. } => *callee_fid == *self_fid, _ => false };
                    let (head_t, ret_t) = if is_div_self {
                        match sink {
                            CoreExecSink::DivFuel { ih_val_kp, opt_ty, .. } => (*ih_val_kp, *opt_ty), _ => (ctx.base.unit_val, ctx.base.unit_ty)
                        }
                    } else {
                        if let CoreExecSink::DivFuel { .. } = sink {
                            return Result::Err(core_exec_err("cross-fn call inside div-fuel fn"));
                        }
                        let ccic = match lookup_core_fun_idx(core_out, *callee_fid) {
                            Option::Some(cfi) => elaborate_core_fun_by_idx(ctx, hir, core_out, cfi)?,
                            Option::None => {
                                let Option::Some(li) = linked_model_cs(ctx, *callee_fid) else {
                                    return Result::Err(core_exec_err("missing direct callee"));
                                };
                                ctx.model_proofs.linked[li].cic
                            }
                        };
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
                    // A linked callee's parameters are recorded with its model: its items are
                    // in another program.
                    let linked = linked_model_cs(ctx, *callee_fid);
                    let total_args = match linked {
                        Option::Some(li) => ctx.model_proofs.linked[li].params.len(),
                        Option::None => count_callee_hir_params(hir, core_out, *callee_fid, cargs.len()),
                    };
                    let mut rc: usize = 0usize;
                    for sai in 0usize..total_args {
                        if let Option::Some(gci) = lookup_ghost_call_arg_cs(core_out, fid, pt, sai) {
                            let Option::Some(gv) = lower_core_value_exec(ctx, hir, core_out, env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), &core_out.ghost_call_args[gci].expr) else {
                                return Result::Err(core_exec_err("ghost argument is unexpressible or may trap"));
                            };
                            call_t = ctx.arena.app(call_t, gv);
                        } else if rc < cargs.len() {
                            let mut av = eval_core_opnd_exec(ctx, &cargs[rc], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0;
                            let mut exp: Option<TermId> = match linked {
                                Option::Some(li) if sai < ctx.model_proofs.linked[li].params.len() =>
                                    Option::Some(ctx.model_proofs.linked[li].params[sai]),
                                _ => Option::None,
                            };
                            if let (Option::None, Option::Some(ciid)) = (linked, callee_iid_opt) {
                                if (ciid.index() as usize) < hir.items.len() {
                                    if let HirItemKind::Fn { params: cparams, .. } = &hir.items[ciid.index() as usize].kind {
                                        if sai < cparams.len() && (cparams[sai].index() as usize) < hir.locals.len() {
                                            exp = Option::Some(hir_ty_to_cic_ty_cs(ctx, hir, hir.locals[cparams[sai].index() as usize].ty, 16u32));
                                        }
                                    }
                                }
                            }
                            if let Option::Some(exp_ty) = exp {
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
                            call_t = ctx.arena.app(call_t, av);
                            rc += 1usize;
                        }
                    }
                    v0 = call_t;
                    t0 = ret_t;
                    if is_div_self {
                        div_self_res_opt = Option::Some(call_t);
                    } else if prove { model_call_pres(ctx, env, fid, pt, call_t, lets); ctx.instantiate_fn_ensures_in_term(v0, &mut env.st, 16u32); }
                    if n_muts > 0usize {
                        if is_div_self || !push_mut_outs_cs(ctx, call_t, n_muts, r_terms, r_tys) {
                            return Result::Err(core_exec_err("unsupported &mut call in functional model"));
                        }
                        continue;
                    }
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
                        && { let seen = eval_core_opnd_exec(ctx, &cargs[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).1; list_elem_ty_cs(ctx, seen).is_some() }
                    {
                        v0 = ctx.base.unit_val;
                        t0 = ctx.base.unit_ty;
                    } else if let Option::Some(dn) = if hir.file_scoped { Option::None } else {
                        let mut q_opt: Option<NameId> = Option::None;
                        // HIR did not bind this call to this crate (the code calls what `eps` names), so it
                        // must not be modelled as one of this crate's definitions that shares its name.
                        let (ext_free, ext_methods) = count_local_named_cs(hir, last_path_seg(eps).as_str());
                        let local_name = ext_free + ext_methods > 0usize;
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
                            Option::Some(d) if !local_name => Option::Some(d),
                            _ => if local_name { Option::None } else { lookup_def_cic_by_ext_name(ctx, eps) },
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
            },
            Inst::CallInd(_, _) => return Result::Err(core_exec_err("indirect call in functional model")),
        }
        r_terms.push(v0);
        r_tys.push(t0);
        if n_outs > 1usize {
            return Result::Err(core_exec_err("unsupported &mut call in functional model"));
        }
    }
    run_point_asserts_at(ctx, hir, core_out, fid, Pt::new(blk_id, u32::truncate(blk.body.len())), env, p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice(), prove, lets);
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
    let mut unused = Vec::<(u64, TermId, TermId)>::new();
    if eval_core_block_body_exec(ctx, hir, core_out, fid, fun, blk_id, blk, env, p_terms, p_tys, &mut r_terms, &mut r_tys, sink, false, &mut unused).is_err() {
        return Option::None;
    }
    // A call here is not proven by the model, so the walk must prove its preconditions.
    for ii in 0usize..blk.body.len() {
        if let Inst::Call(_, _) = &blk.body[ii].0 {
            ctx.model_proofs.fail_assert(fid.raw(), call_pre_key(Pt::new(blk_id, u32::truncate(ii))));
        }
    }
    for i in 0usize..core_out.point_pres.len() {
        if core_out.point_pres[i].0 == fid && core_out.point_pres[i].1.blk == blk_id {
            ctx.model_proofs.fail_assert(fid.raw(), point_pre_key(i));
        }
    }
    for i in 0usize..core_out.lemma_pres.len() {
        if core_out.lemma_pres[i].0 == fid && core_out.lemma_pres[i].1.blk == blk_id {
            ctx.model_proofs.fail_assert(fid.raw(), lemma_pre_key(i));
        }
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
    /// The values the loop head block computes, over `hp`: the edge args may name them.
    head_rt: Vec<TermId>,
    head_rty: Vec<TermId>,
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

fn eval_opnd_slice_exec(ctx: &mut SpecElabCtx, opnds: &[Opnd<CoreDX>], p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId]) -> (Vec<TermId>, Vec<TermId>) with Alloc {
    let mut ts = Vec::<TermId>::with_capacity(opnds.len());
    let mut tys = Vec::<TermId>::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        let (v, ty) = eval_core_opnd_exec(ctx, &opnds[i], p_terms, p_tys, r_terms, r_tys);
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

/// The two arms of a short-circuit condition hand every loop-head param to the join unchanged, and
/// the join's branch passes exactly those on.
fn cond_arms_keep_state(ta: &[TermId], fa: &[TermId], hp: &[TermId], jte: &Edge<CoreDX>, jfe: &Edge<CoreDX>) -> bool {
    if ta.len() != 1usize + hp.len() || fa.len() != ta.len() || jte.args.len() != hp.len() || jfe.args.len() != ta.len() { return false; }
    for k in 0usize..hp.len() {
        if ta[1usize + k] != hp[k] || fa[1usize + k] != hp[k] { return false; }
        if !is_param_opnd(&jte.args[k], 1usize + k) || !is_param_opnd(&jfe.args[1usize + k], 1usize + k) { return false; }
    }
    true
}

fn is_param_opnd(o: &Opnd<CoreDX>, i: usize) -> bool {
    match o {
        Opnd::Param(k) => (*k as usize) == i,
        _ => false,
    }
}

fn analyze_loop_head_exec(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, head_blk: u32, nat_blks: &[u32], hp: &[TermId], hpt: &[TermId], base_env: &CoreExecEnv, sink: &CoreExecSink) -> Result<LoopShapeInfo, SpecElabErr> with Alloc + div {
    let Option::Some(hbi) = lookup_core_block_idx(fun, head_blk) else {
        return Result::Err(core_exec_err("missing loop head"));
    };
    let hblk = &fun.blocks.entries[hbi].1;
    if !block_has_point_asserts(core_out, fid, head_blk) {
        let mut cenv = base_env.clone_env();
        let (mut rt, mut rty) = (Vec::<TermId>::with_capacity(hblk.body.len()), Vec::<TermId>::with_capacity(hblk.body.len()));
        let mut unused = Vec::<(u64, TermId, TermId)>::new();
        if eval_core_block_body_exec(ctx, hir, core_out, fid, fun, head_blk, hblk, &mut cenv, hp, hpt, &mut rt, &mut rty, sink, false, &mut unused).is_ok() {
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
                    return Result::Ok(LoopShapeInfo { is_uncond_loop: false, cond_prop: cp, cond_dec: dec, body_blk: te.to, exit_blk: fe.to, cond_src_blk: head_blk, body_edge_args: te.args.clone(), exit_edge_args: fe.args.clone(), head_rt: rt, head_rty: rty });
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
                                        // This shape drops the arms' other join args, so it holds only when
                                        // the condition leaves the loop state alone. Otherwise the whole head
                                        // block is walked as part of the body below.
                                        if region_local_idx(nat_blks, jte.to).is_some() && region_local_idx(nat_blks, jfe.to).is_none() && cond_arms_keep_state(ta.as_slice(), fa.as_slice(), hp, jte, jfe) {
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
                                                return Result::Ok(LoopShapeInfo { is_uncond_loop: false, cond_prop: cp, cond_dec: dec, body_blk: jte.to, exit_blk: jfe.to, cond_src_blk: tj, body_edge_args: b_args, exit_edge_args: e_args, head_rt: Vec::new(), head_rty: Vec::new() });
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
            CoreTerm::Switch(_, cases, de) => {
                for ci in 0usize..cases.entries.len() {
                    if exit_opt.is_none() && region_local_idx(nat_blks, cases.entries[ci].1.to).is_none() {
                        exit_opt = Option::Some(cases.entries[ci].1.to);
                    }
                }
                if exit_opt.is_none() && region_local_idx(nat_blks, de.to).is_none() {
                    exit_opt = Option::Some(de.to);
                }
                if exit_opt.is_some() { break; }
            }
            _ => {}
        }
    }
    let Option::Some(exit_blk) = exit_opt else {
        return Result::Err(core_exec_err("loop without exit"));
    };
    let mut b_args = Vec::<Opnd<CoreDX>>::with_capacity(hp.len());
    for k in 0usize..hp.len() { b_args.push(Opnd::Param(u32::truncate(k))); }
    Result::Ok(LoopShapeInfo { is_uncond_loop: true, cond_prop: ctx.base.true_ty, cond_dec: ctx.base.inst_dec_true, body_blk: head_blk, exit_blk, cond_src_blk: head_blk, body_edge_args: b_args, exit_edge_args: Vec::new(), head_rt: Vec::new(), head_rty: Vec::new() })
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
        Result::Err(r) => Result::Err(model_err_cs(ctx, env.fn_name.as_str(), r.as_str(), "`ensures` not proved where the function returns", g)),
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
    if detect_for_loop_head(fun, head_blk, false).is_some() && np >= 2usize {
        inv_parts.push(ctx.mk_app2(ctx.base.nat_le, init_args[0usize], hp[0usize]));
    }
    for ci in 0usize..hspec.inv.len() {
        let Option::Some(ip) = lower_core_clause_to_cic_exec(ctx, hir, core_out, &mut lenv, hp.as_slice(), hpt.as_slice(), &[], &[], Option::None, ctx.base.unit_ty, 1usize, &hspec.inv[ci].expr) else {
            return Result::Err(core_exec_err("loop invariant"));
        };
        let mut icjs = Vec::<TermId>::new();
        collect_conjuncts_cs(ctx, ip, &mut icjs, 16u32);
        for ji in 0usize..icjs.len() {
            // A conjunct over a `#[kernel]` spec is left to the certificate only when the
            // certificate states its clause; otherwise it is kept and proven here.
            if term_mentions_kernel_fn_cs(ctx, icjs[ji]) && is_certified_invariant_cs(hir, &hspec.inv[ci]) {
                continue;
            }
            inv_parts.push(icjs[ji]);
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
        Option::None => match detect_for_loop_head(fun, head_blk, false) {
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

    let (body_in_ts, body_in_tys) = eval_opnd_slice_exec(ctx, lshape.body_edge_args.as_slice(), hp.as_slice(), hpt.as_slice(), lshape.head_rt.as_slice(), lshape.head_rty.as_slice());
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
    let mut rt_fin = Vec::<TermId>::with_capacity(lshape.head_rt.len());
    for ri in 0usize..lshape.head_rt.len() { rt_fin.push(subst_core_lvars(ctx, lshape.head_rt[ri], vars.as_slice(), u_fin.as_slice())); }
    let (ep, ept) = eval_opnd_slice_exec(ctx, lshape.exit_edge_args.as_slice(), hp_fin.as_slice(), hpt_fin.as_slice(), rt_fin.as_slice(), lshape.head_rty.as_slice());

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
            Result::Ok(p) => p, Result::Err(_) => return Result::Err(model_err_cs(ctx, env.fn_name.as_str(), "loop inv_init", "loop invariant not proved on entry", inv_init_p))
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
    let (ep_f, ep_f_tys) = eval_opnd_slice_exec(ctx, lshape.exit_edge_args.as_slice(), hp.as_slice(), hpt.as_slice(), lshape.head_rt.as_slice(), lshape.head_rty.as_slice());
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
    // Committed with the enclosing `ensures` theorem, whose proof contains this induction.
    ctx.model_proofs.pend_loop(fid.raw(), head_blk);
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

/// The block's value and proof; the proofs of its `assert`s are part of the latter, so every
/// kernel checks them.
fn eval_core_block_exec(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, blk_id: u32, p_terms: &[TermId], p_tys: &[TermId], env: &mut CoreExecEnv, sink: &CoreExecSink, prove: bool, depth: u32) -> Result<CoreEvalOut, SpecElabErr> with Alloc + div decreases depth {
    let mut lets = Vec::<(u64, TermId, TermId)>::new();
    let mut out = eval_core_block_parts(ctx, hir, core_out, fid, fun, blk_id, p_terms, p_tys, env, sink, prove, depth, &mut lets)?;
    let mut k = lets.len();
    while k > 0usize decreases k {
        k -= 1usize;
        let (marker, prop, pf) = lets[k];
        let d = BinderInfo::Default;
        let (h, _) = ctx.fresh_fvar();
        let (m, _) = ctx.fresh_fvar();
        let lam_h = ctx.mk_lam_fv(ctx.base.nm_h, d, prop, h, out.pf);
        let lam_m = ctx.mk_lam_fv(ctx.base.nm_x, d, ctx.base.nat_ty, m, lam_h);
        let marked = ctx.arena.app(lam_m, ctx.arena.nat_lit(marker));
        out.pf = ctx.arena.app(marked, pf);
    }
    Result::Ok(out)
}

fn eval_core_block_parts(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fid: FunId, fun: &FunArena<CoreDX>, blk_id: u32, p_terms: &[TermId], p_tys: &[TermId], env: &mut CoreExecEnv, sink: &CoreExecSink, prove: bool, depth: u32, lets: &mut Vec<(u64, TermId, TermId)>) -> Result<CoreEvalOut, SpecElabErr> with Alloc + div decreases depth {
    if depth == 0u32 { return Result::Err(core_exec_err("Core0 eval depth")); }
    let Option::Some(bi) = lookup_core_block_idx(fun, blk_id) else {
        return Result::Err(core_exec_err("missing block"));
    };
    let blk = &fun.blocks.entries[bi].1;
    let (mut r_terms, mut r_tys) = (Vec::<TermId>::with_capacity(blk.body.len()), Vec::<TermId>::with_capacity(blk.body.len()));
    let div_self_opt = eval_core_block_body_exec(ctx, hir, core_out, fid, fun, blk_id, blk, env, p_terms, p_tys, &mut r_terms, &mut r_tys, sink, prove, lets)?;
    let d = BinderInfo::Default;
    match &blk.term {
        CoreTerm::Return(vals) => {
            let rv = if !env.out_tys.is_empty() {
                pack_mut_return_cs(ctx, env, vals.as_slice(), p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice())?
            } else {
                let raw_rv = if !vals.is_empty() {
                    eval_core_opnd_exec(ctx, &vals[0usize], p_terms, p_tys, r_terms.as_slice(), r_tys.as_slice()).0
                } else { ctx.base.unit_val };
                coerce_unit_enum_lit_cs(ctx, raw_rv, sink.ret_ty())
            };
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
                                Result::Ok(p) => p, Result::Err(r) => return Result::Err(model_err_cs(ctx, env.fn_name.as_str(), r.as_str(), "`requires` of the recursive call not proved", rg))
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
                            return Result::Err(model_err_cs(ctx, env.fn_name.as_str(), m.as_str(), "loop invariant not preserved", inv_next));
                        }
                    };
                    let hlt = match ctx.prove_goal(&mut env.st, ctx.mk_app2(ctx.base.nat_lt, meas_next, *old_meas), 8u32) {
                        Result::Ok(p) => p, Result::Err(_) => { let shown = ctx.mk_app2(ctx.base.nat_lt, meas_next, *old_meas); return Result::Err(model_err_cs(ctx, env.fn_name.as_str(), "decreases", "loop measure not proved to decrease", shown)) }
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
                Result::Ok(fpf) => Result::Ok(CoreEvalOut { val: dv, pf: ctx.mk_app2(ctx.base.false_elim_0, sink.goal_at(ctx, dv), fpf) }), Result::Err(_) => Result::Err(model_err_cs(ctx, env.fn_name.as_str(), "reachable trap", "a trap is not proved unreachable", ctx.base.false_ty))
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
            if let HirAttrKind::Builtin { kind: BuiltinAttrKind::Tactic, .. } = &hir.attrs[aidx].kind {
                return Option::None;
            }
        }
    }
    let (is_exec, has_body, parent_impl) = match &item.kind { HirItemKind::Fn { mode, body, parent_impl, .. } => (*mode == HirMode::Exec, body.is_some(), *parent_impl), _ => (false, false, Option::None) };
    if !is_exec || !has_body { return Option::None; }
    let mut self_ty_name = String::new();
    let mut trait_method = false;
    if let Option::Some(pi_id) = parent_impl {
        if (pi_id.index() as usize) < hir.items.len() {
            if let HirItemKind::Impl { trait_item, self_ty, .. } = &hir.items[pi_id.index() as usize].kind {
                if trait_item.is_some() { trait_method = true; }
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
                        if trait_item.is_some() { trait_method = true; }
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
                if sname == "__trait__" { trait_method = true; } else { self_ty_name = last_path_seg(sname); }
                break;
            }
        }
    }
    let short_name = last_path_seg(hir_name_to_string(&item.name).as_str());
    // Each function gets its own definition: one shared name would leave all but one unchecked.
    let (full_name, mut def_cic_name) = if trait_method {
        let mut uniq = short_name.clone();
        uniq.push_str("__f");
        push_u64_dec_cs(&mut uniq, fid.raw() as u64);
        (uniq.clone(), ctx.unit_child_name(uniq.as_str()))
    } else if !self_ty_name.is_empty() {
        let mut member = short_name.clone();
        if count_local_method_cs(hir, self_ty_name.as_str(), short_name.as_str()).0 > 1usize {
            member.push_str("__f");
            push_u64_dec_cs(&mut member, fid.raw() as u64);
        }
        let mut s = self_ty_name.clone();
        s.push_str("::");
        s.push_str(member.as_str());
        let st_nm = ctx.unit_child_name(self_ty_name.as_str());
        (s, ctx.arena.name_str(st_nm, member.as_str()))
    } else {
        // Every function sharing its name is suffixed, so a bare name never picks one of several.
        if count_local_named_cs(hir, short_name.as_str()).0 > 1usize {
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
                ctx.diag.name_fvar(fv, ps.as_str());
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
    let (assert_mark, decl_mark) = (ctx.model_proofs.assert_mark(), ctx.decls.len());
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
    let mut venv = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: gpts.clone(), ghost_param_tys: gptys.clone(), entry_params: epts.clone(), fn_name: meta.full_name.clone(), out_tys: Vec::new(), out_ret: ctx.base.unit_ty, refusal: String::new() };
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
    if !meta.has_ensures || requires_weakened(core_out, fun) { return Result::Ok(meta.def_cic_name); }

    let (r_fv, r_t) = ctx.fresh_fvar();
    let mut p_env = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: gpts, ghost_param_tys: gptys, entry_params: epts.clone(), fn_name: meta.full_name.clone(), out_tys: Vec::new(), out_ret: ctx.base.unit_ty, refusal: String::new() };
    for i in 0usize..pspecs.len() {
        p_env.st.vars.push(VarBind { fvar: pspecs[i].fv, term: pspecs[i].term, ty: pspecs[i].ty });
    }
    p_env.st.vars.push(VarBind { fvar: r_fv, term: r_t, ty: ret_ty });
    let (mut req_tmpls, mut ens_parts) = (Vec::<TermId>::new(), Vec::<TermId>::new());
    for ci in 0usize..fun.spec.contract.pre.len() {
        let Option::Some((rp, rd)) = lower_core_clause_parts_exec(ctx, hir, core_out, &mut p_env, epts.as_slice(), eptys.as_slice(), &[], &[], Option::None, ret_ty, ret_parts_cnt, &fun.spec.contract.pre[ci].expr) else {
            return Result::Err(core_exec_err("div pre"));
        };
        // Apart, so that each call proves them one at a time.
        req_tmpls.push(rp);
        if let Option::Some(dt) = rd { req_tmpls.push(dt); }
    }
    let etys: &[TyIx] = match lookup_core_block_idx(fun, fun.entry) {
        Option::Some(ei) => fun.blocks.entries[ei].1.params.as_slice(),
        Option::None => &[],
    };
    let ranges = value_ranges(ctx, fun, etys, epts.as_slice(), eptys.as_slice());
    for ci in 0usize..fun.spec.contract.post.len() {
        let Option::Some(ep) = lower_core_post_to_cic_exec(ctx, hir, core_out, &mut p_env, epts.as_slice(), eptys.as_slice(), r_t, ret_ty, ret_parts_cnt, ranges, &fun.spec.contract.post[ci].expr) else {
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
    // Partial correctness over every `ensures`: the walk need not prove them again.
    let loops_mark = ctx.model_proofs.mark();
    commit_model_proofs_cs(ctx, meta.fid, tnm, thm_ty, loops_mark, assert_mark, decl_mark);
    Result::Ok(meta.def_cic_name)
}

/// The `assert_marker` literals in the theorems recorded since `decl_mark`.
fn model_assert_markers(ctx: &SpecElabCtx, decl_mark: usize, lowest: u64) -> Vec<u64> with Alloc + div {
    let mut found = Vec::<u64>::new();
    let mut visited = HashMap::<u32, bool>::new();
    let mut stack = Vec::<TermId>::new();
    for di in decl_mark..ctx.decls.len() {
        if let crate::spec_elab::SpecDecl::Thm { val, .. } = &ctx.decls[di] { stack.push(*val); }
    }
    while stack.len() > 0usize {
        let Option::Some(cur) = stack.pop() else { break; };
        if visited.contains_key(&cur.index()) { continue; }
        let _ = visited.insert(cur.index(), true);
        match ctx.arena.term_node(cur) {
            TermNode::App { fun, arg } => {
                if let TermNode::Lam { dom, .. } = ctx.arena.term_node(fun) {
                    if dom == ctx.base.nat_ty {
                        if let TermNode::NatLit(NatLitData::Small(v)) = ctx.arena.term_node(arg) {
                            if v >= lowest { found.push(v); }
                        }
                    }
                }
                stack.push(fun);
                stack.push(arg);
            }
            TermNode::Lam { dom, body, .. } | TermNode::ForallE { dom, body, .. } => { stack.push(dom); stack.push(body); }
            TermNode::LetE { ty, val, body } => { stack.push(ty); stack.push(val); stack.push(body); }
            TermNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
    found
}

/// Commits what the just-recorded `ensures` theorem `nm : ty` of `fid` proves, so the safety
/// walk need not prove it again. Nothing is committed if the theorem was not recorded.
fn commit_model_proofs_cs(ctx: &mut SpecElabCtx, fid: FunId, nm: NameId, ty: TermId, mark: usize, assert_mark: usize, decl_mark: usize)
    with Alloc + div
{
    let n = ctx.decls.len();
    let mut recorded = false;
    if n > 0usize {
        if let crate::spec_elab::SpecDecl::Thm { name, ty: t, .. } = &ctx.decls[n - 1usize] {
            recorded = *name == nm && *t == ty;
        }
    }
    if !recorded { return; }
    ctx.model_proofs.commit(fid.raw(), mark);
    let lowest = assert_marker(ctx.model_proofs.assert_mark());
    let found = model_assert_markers(ctx, decl_mark, lowest);
    ctx.model_proofs.commit_asserts(fid.raw(), assert_mark, &found);
}

fn elaborate_core_fun_by_idx(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fi: usize) -> Result<NameId, SpecElabErr> with Alloc + div {
    let Option::Some(meta) = extract_core_fn_meta(ctx, hir, core_out, fi) else {
        return Result::Err(core_exec_err("not elaboratable Core0 exec fn"));
    };
    // The writes of `&mut` parameters must reach the model as values it returns.
    let misreads = model_misreads_cs(core_out, meta.fid);
    if misreads && !mut_model_follows_cs(core_out, meta.fid) {
        return Result::Err(core_exec_err("a function that writes through `&mut`, or calls one that does, in a way the model does not follow"));
    }
    let cic = model_cic_name_cs(ctx, core_out, &meta);
    if ctx.def_by_cic_name.contains_key(&cic.index()) {
        // Under `--file` each file has its own program: the name may be another function's.
        return match ctx.exec_def_owner.get(&cic.index()) {
            Option::Some(f) if *f == meta.fid.raw() => Result::Ok(cic),
            _ => Result::Err(core_exec_err("two definitions share one name; this function cannot be elaborated")),
        };
    }
    let prog_key = meta.item_id.index();
    if ctx.in_progress_items.contains_key(&prog_key) {
        return Result::Err(core_exec_err("unsupported non-div recursive/mutually-recursive executable fn"));
    }
    // Else each caller retries the callees below it.
    if misreads && ctx.model_proofs.model_failed(meta.fid.raw()) {
        return Result::Err(core_exec_err("no model of this function"));
    }
    let _ = ctx.in_progress_items.insert(prog_key, true);
    let mut res = elaborate_core_fun_by_idx_inner(ctx, hir, core_out, fi, &meta, true);
    // The walk proves what the model cannot (`&mut`): laws and callers still read the model.
    if res.is_err() && misreads && meta.has_ensures {
        res = elaborate_core_fun_by_idx_inner(ctx, hir, core_out, fi, &meta, false);
    }
    if res.is_err() && misreads { ctx.model_proofs.fail_model(meta.fid.raw()); }
    let _ = ctx.in_progress_items.remove(&prog_key);
    match res {
        Result::Ok(n) => {
            let _ = ctx.exec_def_owner.insert(cic.index(), meta.fid.raw());
            // A model that writes through `&mut` covers an `ensures` only with its theorem.
            if meta.has_ensures && (!misreads || ctx.model_proofs.has_post(meta.fid.raw())) {
                let _ = ctx.ensured_fids.insert(meta.fid.raw(), true);
            }
            Result::Ok(n)
        }
        Result::Err(e) => Result::Err(told_cs(ctx, e, meta.full_name.as_str(), fn_offset_cs(hir, core_out, meta.fid))),
    }
}

/// The model of `meta`'s function and, unless `prove` is false, the theorem of its `ensures`.
fn elaborate_core_fun_by_idx_inner(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, fi: usize, meta: &CoreFnMeta, prove: bool) -> Result<NameId, SpecElabErr> with Alloc + div {
    if meta.is_div_self_rec { return elaborate_core_div_fuel_fn(ctx, hir, core_out, meta); }
    let misreads = model_misreads_cs(core_out, meta.fid);
    let loops_mark = ctx.model_proofs.mark();
    let assert_mark = ctx.model_proofs.assert_mark();
    let decl_mark = ctx.decls.len();
    ctx.ensure_foundational_helpers();
    ctx.ensure_list_helpers();
    let fun = &core_out.prog.funs.entries[fi].1;
    let (pspecs, ret_ty, ret_parts_cnt) = build_core_fn_params(ctx, hir, fun, meta.item_id);
    let d = BinderInfo::Default;
    // The model of a function with `&mut` parameters returns their final values too.
    let muts = walk_mut_params(core_out, meta.fid);
    let cic = model_cic_name_cs(ctx, core_out, meta);
    let (mut out_tys, mut model_ty) = (Vec::<TermId>::new(), ret_ty);
    if !muts.is_empty() {
        let Option::Some(tys) = mut_out_tys_cs(ctx, &pspecs, &muts, ret_ty) else {
            return Result::Err(core_exec_err("a `&mut` parameter without a value"));
        };
        model_ty = prod_ty_cs(ctx, tys.as_slice());
        out_tys = tys;
        // A `Trap` takes a default value of this type.
        if ctx.default_val_of_ty(model_ty, 16u32).is_none() {
            return Result::Err(core_exec_err("`&mut` results without a default value"));
        }
    }
    if !meta.has_ensures || !prove {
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
        let mut venv = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: gpts, ghost_param_tys: gptys, entry_params: epts.clone(), fn_name: meta.full_name.clone(), out_tys: out_tys.clone(), out_ret: ret_ty, refusal: String::new() };
        for i in 0usize..pspecs.len() {
            venv.st.vars.push(VarBind { fvar: pspecs[i].fv, term: pspecs[i].term, ty: pspecs[i].ty });
        }
        let vsink = CoreExecSink::Top { ret_ty: model_ty, r_fv: ctx.fresh_fvar().0, post_tmpl: ctx.base.true_ty };
        let mut def_val = eval_core_block_exec(ctx, hir, core_out, meta.fid, fun, fun.entry, epts.as_slice(), eptys.as_slice(), &mut venv, &vsink, false, 64u32)?.val;
        let mut def_ty = model_ty;
        let mut pi = pspecs.len();
        while pi > 0usize decreases pi {
            pi -= 1usize;
            def_ty = ctx.mk_forall_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_ty);
            def_val = ctx.mk_lam_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_val);
        }
        if misreads && !model_types_faithful_cs(ctx, def_ty, def_val) {
            return Result::Err(core_exec_err("a type whose values the model does not keep, on a `&mut` path"));
        }
        let dk = ctx.next_core_def_key;
        ctx.next_core_def_key += 1u32;
        let def_hint = if !fun.spec.heads.entries.is_empty() { DefHints::Regular(1u32) } else { DefHints::Abbrev };
        ctx.record_def(cic, Vec::new(), def_ty, def_val, def_hint);
        let _ = ctx.def_ret_by_cic.insert(cic.index(), model_ty);
        if !muts.is_empty() {
            ctx.model_proofs.mut_models.push(MutModel { cic, outs: out_tys });
            return Result::Ok(cic);
        }
        let mut ptys = Vec::<TermId>::with_capacity(pspecs.len());
        for i in 0usize..pspecs.len() { ptys.push(pspecs[i].ty); }
        let _ = ctx.defs.insert(dk, DefMeta { cic_name: cic, param_tys: ptys, ret_ty, ty: def_ty, val: def_val, is_rec: false });
        let _ = ctx.def_by_path.insert(meta.full_name.clone(), cic);
        if meta.full_name == meta.short_name && !ctx.def_by_path.contains_key(&meta.short_name) {
            let _ = ctx.def_by_path.insert(meta.short_name.clone(), cic);
        }
        return Result::Ok(cic);
    }

    // Single-pass functional model + ensures proof: `def_val` and `pf` come from the SAME `CoreEvalOut`,
    // guaranteeing definitional agreement (`pf : post[r := def_val]`) by construction and doubling speed!
    let mut pf_env = CoreExecEnv { st: ProofState::new(Option::None), bool_props: Vec::new(), enum_fields: Vec::new(), ghost_params: Vec::new(), ghost_param_tys: Vec::new(), entry_params: Vec::new(), fn_name: meta.full_name.clone(), out_tys: out_tys.clone(), out_ret: ret_ty, refusal: String::new() };
    let (mut pbinds, mut pf_epts, mut pf_eptys) = (Vec::<(NameId, FVarId, TermId)>::with_capacity(pspecs.len()), Vec::<TermId>::new(), Vec::<TermId>::new());
    let mut fn_call = ctx.arena.const_term(cic, &[]);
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
    pf_env.st.vars.push(VarBind { fvar: r_fv, term: r_t, ty: model_ty });
    let weak = requires_weakened(core_out, fun);
    let mut req_binds = Vec::<(FVarId, TermId)>::new();
    for ci in 0usize..fun.spec.contract.pre.len() {
        let Option::Some((rp, rd)) = lower_core_clause_parts_exec(ctx, hir, core_out, &mut pf_env, pf_epts.as_slice(), pf_eptys.as_slice(), &[], &[], Option::None, ret_ty, ret_parts_cnt, &fun.spec.contract.pre[ci].expr) else {
            let mut m = String::from_str("unexpressible requires in ");
            m.push_str(meta.full_name.as_str());
            tell_refusal(&mut m, &pf_env);
            return Result::Err(SpecElabErr::UnsupportedExpr(m));
        };
        if !muts.is_empty() && term_mentions_kernel_fn_cs(ctx, rp) {
            return Result::Err(core_exec_err("a `#[kernel]` spec in a contract of a function with `&mut` parameters"));
        }
        if weak {
            continue;
        }
        // Apart, so that each call proves them one at a time.
        let (fh, ht) = ctx.fresh_fvar();
        req_binds.push((fh, rp));
        ctx.assume_hyp(&mut pf_env.st, ht, rp, 8u32);
        if let Option::Some(dt) = rd {
            let (fd, hd) = ctx.fresh_fvar();
            req_binds.push((fd, dt));
            ctx.assume_hyp(&mut pf_env.st, hd, dt, 8u32);
        }
    }
    let etys: &[TyIx] = match lookup_core_block_idx(fun, fun.entry) {
        Option::Some(ei) => fun.blocks.entries[ei].1.params.as_slice(),
        Option::None => &[],
    };
    let ranges = value_ranges(ctx, fun, etys, pf_epts.as_slice(), pf_eptys.as_slice());
    // The post reads each `&mut` parameter at its final value, and `old` at its entry value.
    let (mut post_ps, mut res_t) = (pf_epts.clone(), r_t);
    if !muts.is_empty() {
        let skip = if ret_ty == ctx.base.unit_ty { 0usize } else { 1usize };
        for i in 0usize..muts.len() {
            post_ps[muts[i]] = unpack_prod_val_cs(ctx, r_t, skip + i, out_tys.len());
        }
        res_t = if skip == 1usize { unpack_prod_val_cs(ctx, r_t, 0usize, out_tys.len()) } else { ctx.base.unit_val };
    }
    let mut ep = Vec::<TermId>::new();
    for ci in 0usize..fun.spec.contract.post.len() {
        let Option::Some(pt) = lower_core_post_to_cic_exec(ctx, hir, core_out, &mut pf_env, post_ps.as_slice(), pf_eptys.as_slice(), res_t, ret_ty, ret_parts_cnt, ranges, &fun.spec.contract.post[ci].expr) else {
            let mut m = String::from_str("unexpressible ensures in ");
            m.push_str(meta.full_name.as_str());
            tell_refusal(&mut m, &pf_env);
            return Result::Err(SpecElabErr::UnsupportedExpr(m));
        };
        ep.push(pt);
    }
    let raw_post = fold_prop_ands_cs(ctx, ep.as_slice());
    let (mut post_tmpl, mut has_local_parts) = (ctx.base.true_ty, true);
    let mentions_kernel = term_mentions_kernel_fn_cs(ctx, raw_post);
    if !muts.is_empty() && mentions_kernel {
        return Result::Err(core_exec_err("a `#[kernel]` spec in a contract of a function with `&mut` parameters"));
    }
    // Conjuncts over `#[kernel]` specs are left to the Lean certificate only when the certificate
    // states this function's contract; otherwise they are proven here, for every spec, or not at all.
    if !mentions_kernel || !is_cert_target_cs(hir, meta.item_id) {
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
    }
    let pf_sink = CoreExecSink::Top { ret_ty: model_ty, r_fv, post_tmpl };
    let pf_out = eval_core_block_exec(ctx, hir, core_out, meta.fid, fun, fun.entry, pf_epts.as_slice(), pf_eptys.as_slice(), &mut pf_env, &pf_sink, !weak, 64u32)?;
    let (mut def_val, mut def_ty) = (pf_out.val, model_ty);
    let mut pi = pspecs.len();
    while pi > 0usize decreases pi {
        pi -= 1usize;
        def_ty = ctx.mk_forall_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_ty);
        def_val = ctx.mk_lam_fv(pspecs[pi].name_id, d, pspecs[pi].ty, pspecs[pi].fv, def_val);
    }
    if misreads && !model_types_faithful_cs(ctx, def_ty, def_val) {
        return Result::Err(core_exec_err("a type whose values the model does not keep, on a `&mut` path"));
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
    ctx.record_def(cic, Vec::new(), def_ty, def_val, def_hint);
    let _ = ctx.def_ret_by_cic.insert(cic.index(), model_ty);
    if !muts.is_empty() {
        ctx.model_proofs.mut_models.push(MutModel { cic, outs: out_tys });
    } else {
        let mut ptys = Vec::<TermId>::with_capacity(pspecs.len());
        for i in 0usize..pspecs.len() { ptys.push(pspecs[i].ty); }
        let _ = ctx.defs.insert(dk, DefMeta { cic_name: cic, param_tys: ptys, ret_ty, ty: def_ty, val: def_val, is_rec: false });
        let _ = ctx.def_by_path.insert(meta.full_name.clone(), cic);
        if meta.full_name == meta.short_name && !ctx.def_by_path.contains_key(&meta.short_name) {
            let _ = ctx.def_by_path.insert(meta.short_name.clone(), cic);
        }
    }
    // Conjuncts over `#[kernel]` specs are never assumed: those excluded above are established only
    // by the Lean certificate (`driver/cert_check`), so this theorem states the remaining ones.
    if ep.is_empty() || !has_local_parts || weak { return Result::Ok(cic); }
    let mut pf = pf_out.pf;
    let mut full_ty = ctx.subst_fvar(post_tmpl, r_fv, fn_call);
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
    let mut ki = ctx.kernel_fn_fvars.len();
    while ki > 0usize decreases ki {
        ki -= 1usize;
        if ctx.term_contains_fvar(full_ty, ctx.kernel_fn_fvars[ki].fvar) {
            let knm = ctx.arena.name_str(NameId::ANONYMOUS, ctx.kernel_fn_fvars[ki].name.as_str());
            full_ty = ctx.mk_forall_fv(knm, d, ctx.kernel_fn_fvars[ki].fn_ty, ctx.kernel_fn_fvars[ki].fvar, full_ty);
            pf = ctx.mk_lam_fv(knm, d, ctx.kernel_fn_fvars[ki].fn_ty, ctx.kernel_fn_fvars[ki].fvar, pf);
        }
    }
    let ens_nm = ctx.arena.name_str(meta.def_cic_name, "ensures");
    ctx.record_thm(ens_nm, Vec::new(), full_ty, pf, false);
    commit_model_proofs_cs(ctx, meta.fid, ens_nm, full_ty, loops_mark, assert_mark, decl_mark);
    if !mentions_kernel {
        ctx.register_fn_ensures(FnEnsuresMeta { fn_cic: cic, thm_name: ens_nm, thm_ty: full_ty, param_count: pbinds.len(), req_count: req_binds.len() });
    }
    Result::Ok(cic)
}

/// The functional model reads every value where it is defined, so the writes of a `&mut`
/// parameter reach it only as values passed on: the callee's model returns the final values, and
/// Core0 writes them back into the caller's places (`mut_model_follows_cs`). Whether `fid` writes
/// through `&mut`, or calls a function that does.
fn model_misreads_cs(core_out: &CoreElabOutput, fid: FunId) -> bool with Alloc + div {
    let mut seen = Vec::<FunId>::new();
    seen.push(fid);
    let mut at = 0usize;
    while at < seen.len() {
        let f = seen[at];
        at += 1usize;
        if walk_mut_params(core_out, f).len() > 0usize { return true; }
        for k in 0usize..core_out.linked_misreads.len() {
            if core_out.linked_misreads[k] == f.raw() { return true; }
        }
        let Option::Some(fi) = lookup_core_fun_idx(core_out, f) else { continue; };
        let fun = &core_out.prog.funs.entries[fi].1;
        for bi in 0usize..fun.blocks.entries.len() {
            let blk = &fun.blocks.entries[bi].1;
            for ii in 0usize..blk.body.len() {
                let Inst::Call(Callee::Direct(c), _) = &blk.body[ii].0 else { continue; };
                let mut known = false;
                for k in 0usize..seen.len() {
                    if seen[k] == *c { known = true; break; }
                }
                if !known { seen.push(*c); }
            }
        }
    }
    false
}

/// Whether the model passes on what `fid` and its callees write through `&mut`: each function that
/// writes so, or calls one that does, has the shape `mut_model_shape_cs` asks, no call into
/// another file writes so, and none computes a term that walks a big literal. Anything else has no
/// model; the safety walk alone proves it.
fn mut_model_follows_cs(core_out: &CoreElabOutput, fid: FunId) -> bool with Alloc + div {
    let mut seen = Vec::<FunId>::new();
    seen.push(fid);
    let mut at = 0usize;
    while at < seen.len() {
        let f = seen[at];
        at += 1usize;
        for k in 0usize..core_out.linked_misreads.len() {
            if core_out.linked_misreads[k] == f.raw() { return false; }
        }
        let Option::Some(fi) = lookup_core_fun_idx(core_out, f) else { continue; };
        let fun = &core_out.prog.funs.entries[fi].1;
        if core_fun_walks_literal_cs(fun) { return false; }
        let n_muts = walk_mut_params(core_out, f).len();
        let mut writes = n_muts > 0usize;
        for bi in 0usize..fun.blocks.entries.len() {
            let blk = &fun.blocks.entries[bi].1;
            for ii in 0usize..blk.body.len() {
                let Inst::Call(Callee::Direct(c), _) = &blk.body[ii].0 else { continue; };
                if walk_mut_params(core_out, *c).len() > 0usize { writes = true; }
                let mut known = false;
                for k in 0usize..seen.len() {
                    if seen[k] == *c { known = true; break; }
                }
                if !known { seen.push(*c); }
            }
        }
        if writes && !mut_model_shape_cs(core_out, fi, n_muts) { return false; }
    }
    true
}

/// An upper bound of an operand computed from literals alone, such as a shift amount under its
/// mask or a literal behind a cast. `None` for an operand that reads a parameter or a call.
fn core_const_bound_cs(blk: &Block<CoreDX>, o: &Opnd<CoreDX>, depth: u32) -> Option<u64>
    decreases depth
{
    match o {
        Opnd::Lit(Val::Word(_, v)) => Option::Some(*v),
        Opnd::Res(r) => {
            if depth == 0u32 { return Option::None; }
            let mut off = 0usize;
            for ii in 0usize..blk.body.len() {
                let n = blk.body[ii].1.len();
                if (*r as usize) >= off + n {
                    off += n;
                    continue;
                }
                let Inst::Op(tagged, args) = &blk.body[ii].0 else { return Option::None; };
                if args.len() == 0usize { return Option::None; }
                let a = core_const_bound_cs(blk, &args[0usize], depth - 1u32)?;
                if args.len() == 1usize {
                    return match tagged.op {
                        CoreOp::Widen(_, _, _) | CoreOp::Trunc(_, _, _) => Option::Some(a),
                        _ => Option::None,
                    };
                }
                let b = core_const_bound_cs(blk, &args[1usize], depth - 1u32)?;
                return match tagged.op {
                    CoreOp::Chk(bin, _, _) | CoreOp::Wrap(bin, _, _) => Option::Some(match bin {
                        Bin::Add => a.saturating_add(b),
                        Bin::Mul => a.saturating_mul(b),
                        Bin::And => if a < b { a } else { b },
                        _ => 0xffff_ffff_ffff_ffffu64,
                    }),
                    _ => Option::None,
                };
            }
            Option::None
        }
        _ => Option::None,
    }
}

/// Whether `fun` computes a term the kernels evaluate by walking a big literal: `x + n`, `x - n` or
/// `x * n` over an unknown `x` with a big constant `n`, wrapping or checked, or a shift by a
/// constant over 16, which is `x * 2^k`. Over constants alone they compute, however big.
fn core_fun_walks_literal_cs(fun: &FunArena<CoreDX>) -> bool {
    for bi in 0usize..fun.blocks.entries.len() {
        let blk = &fun.blocks.entries[bi].1;
        for ii in 0usize..blk.body.len() {
            let Inst::Op(tagged, args) = &blk.body[ii].0 else { continue; };
            let bin = match tagged.op {
                CoreOp::Chk(b, _, _) | CoreOp::Wrap(b, _, _) => b,
                _ => continue,
            };
            if args.len() < 2usize || core_const_bound_cs(blk, &args[0usize], 8u32).is_some() { continue; }
            let Option::Some(v) = core_const_bound_cs(blk, &args[1usize], 8u32) else { continue; };
            let big = match bin {
                Bin::Add | Bin::Sub | Bin::Mul => v > 0xffffu64,
                Bin::Shl => v > 16u64,
                _ => false,
            };
            if big { return true; }
        }
    }
    false
}

/// Whether the model `def_ty`/`def_val` mentions no `Int`, `Char` or `String`, itself or in a
/// field of a type it uses. Signed, `char` and `str` fields have those types, while the evaluator
/// writes their values as `Nat`, so such a model is ill-typed. A pure function's model has the
/// same fault; a `&mut` path had no model before, so refusing it here keeps the walk's verdict.
fn model_types_faithful_cs(ctx: &SpecElabCtx, def_ty: TermId, def_val: TermId) -> bool with Alloc + div {
    let mut seen = HashMap::<u32, bool>::new();
    let mut stack = Vec::<TermId>::new();
    stack.push(def_ty);
    stack.push(def_val);
    while let Option::Some(t) = stack.pop() {
        if seen.contains_key(&t.index()) { continue; }
        let _ = seen.insert(t.index(), true);
        if t == ctx.base.int_ty || t == ctx.base.char_ty || t == ctx.base.string_ty { return false; }
        let mut induct = NameId::ANONYMOUS;
        match ctx.arena.term_node(t) {
            TermNode::Const { name, .. } => induct = name,
            TermNode::App { fun, arg } => { stack.push(fun); stack.push(arg); }
            TermNode::Lam { dom, body, .. } | TermNode::ForallE { dom, body, .. } => { stack.push(dom); stack.push(body); }
            TermNode::LetE { ty, val, body } => { stack.push(ty); stack.push(val); stack.push(body); }
            TermNode::Proj { struct_name, expr, .. } => { stack.push(expr); induct = struct_name; }
            _ => {}
        }
        if induct == NameId::ANONYMOUS { continue; }
        let key = match ctx.induct_by_cic_name.get(&induct.index()) {
            Option::Some(k) => *k,
            Option::None => match ctx.ctor_to_induct.get(&induct.index()) {
                Option::Some(k) => *k,
                Option::None => continue,
            },
        };
        let Option::Some(im) = ctx.inducts.get(&key) else { continue; };
        for ci in 0usize..im.ctors.len() {
            for fi in 0usize..im.ctors[ci].fields.len() {
                stack.push(im.ctors[ci].fields[fi].ty);
            }
        }
    }
    true
}

/// Function `fi`, with `n_muts` `&mut` parameters, neither loops, recurses nor traps, returns the
/// final value of each, and takes those of each callee's `&mut` parameters.
fn mut_model_shape_cs(core_out: &CoreElabOutput, fi: usize, n_muts: usize) -> bool with Alloc + div {
    let fid = core_out.prog.funs.entries[fi].0;
    let fun = &core_out.prog.funs.entries[fi].1;
    let rows = &fun.spec.contract.rows;
    if rows.has_trap || rows.has_div || core_fun_calls_self(fun, fid) { return false; }
    let Option::Some(ebi) = lookup_core_block_idx(fun, fun.entry) else { return false; };
    let Option::Some(cfg) = walk_cfg(fun, ebi) else { return false; };
    if cfg.back.len() > 0usize { return false; }
    for bi in 0usize..fun.blocks.entries.len() {
        let blk = &fun.blocks.entries[bi].1;
        match &blk.term {
            CoreTerm::Return(vals) => if n_muts > 0usize && vals.len() != 1usize + n_muts { return false; },
            CoreTerm::TailCall(_, _) => return false,
            _ => {}
        }
        for ii in 0usize..blk.body.len() {
            let Inst::Call(Callee::Direct(c), _) = &blk.body[ii].0 else { continue; };
            let n = walk_mut_params(core_out, *c).len();
            if n > 0usize && blk.body[ii].1.len() != 1usize + n { return false; }
        }
    }
    true
}

/// The name of the model of `meta`'s function: a function with `&mut` parameters has its own, as
/// its model is not a function a spec can call. No source name has a `'`.
fn model_cic_name_cs(ctx: &mut SpecElabCtx, core_out: &CoreElabOutput, meta: &CoreFnMeta) -> NameId with Alloc {
    if walk_mut_params(core_out, meta.fid).is_empty() { return meta.def_cic_name; }
    ctx.arena.name_str(meta.def_cic_name, "model'")
}

/// What the model of a function with the `&mut` parameters `muts` returns: its result, unless that
/// is `()`, then the final value of each, in parameter order.
fn mut_out_tys_cs(ctx: &SpecElabCtx, pspecs: &Vec<CoreParamSpec>, muts: &Vec<usize>, ret_ty: TermId) -> Option<Vec<TermId>> with Alloc {
    let mut exec = Vec::<TermId>::new();
    for i in 0usize..pspecs.len() {
        if !pspecs[i].is_ghost { exec.push(pspecs[i].ty); }
    }
    let mut tys = Vec::<TermId>::new();
    if ret_ty != ctx.base.unit_ty { tys.push(ret_ty); }
    for i in 0usize..muts.len() {
        if muts[i] >= exec.len() { return Option::None; }
        tys.push(exec[muts[i]]);
    }
    Option::Some(tys)
}

/// The right-nested product of `tys`, or its only type.
fn prod_ty_cs(ctx: &mut SpecElabCtx, tys: &[TermId]) -> TermId with Alloc {
    if tys.is_empty() { return ctx.base.unit_ty; }
    if tys.len() > 1usize { ctx.ensure_prod_inductive(); }
    let mut at = tys[tys.len() - 1usize];
    let mut i = tys.len() - 1usize;
    while i > 0usize decreases i {
        i -= 1usize;
        at = ctx.mk_app2(ctx.helpers.prod_0_0, tys[i], at);
    }
    at
}

/// The outputs of a call, whose model `call_t` is, to a function with `n_muts` `&mut` parameters:
/// its result (`()` if the model returns none), then each final value. False if `call_t` has no
/// such model.
fn push_mut_outs_cs(ctx: &mut SpecElabCtx, call_t: TermId, n_muts: usize, r_terms: &mut Vec<TermId>, r_tys: &mut Vec<TermId>) -> bool with Alloc {
    let (head, _) = ctx.unfold_app_head(call_t);
    let TermNode::Const { name, .. } = ctx.arena.term_node(head) else { return false; };
    for i in 0usize..ctx.model_proofs.mut_models.len() {
        if ctx.model_proofs.mut_models[i].cic != name { continue; }
        let outs = ctx.model_proofs.mut_models[i].outs.clone();
        let n = outs.len();
        if n != n_muts && n != n_muts + 1usize { return false; }
        if n == n_muts {
            r_terms.push(ctx.base.unit_val);
            r_tys.push(ctx.base.unit_ty);
        }
        for k in 0usize..n {
            r_terms.push(unpack_prod_val_cs(ctx, call_t, k, n));
            r_tys.push(outs[k]);
        }
        return true;
    }
    false
}

/// The value a function with `&mut` parameters returns in its model (`env.out_tys`), from the Core0
/// return `vals`: the result, then the final value of each `&mut` parameter.
fn pack_mut_return_cs(ctx: &mut SpecElabCtx, env: &CoreExecEnv, vals: &[Opnd<CoreDX>], p_terms: &[TermId], p_tys: &[TermId], r_terms: &[TermId], r_tys: &[TermId]) -> Result<TermId, SpecElabErr> with Alloc + div {
    let skip = if env.out_ret == ctx.base.unit_ty { 1usize } else { 0usize };
    let n = env.out_tys.len();
    if vals.len() != n + skip { return Result::Err(core_exec_err("a return without every `&mut` value")); }
    let mut parts = Vec::<TermId>::with_capacity(n);
    for c in 0usize..n {
        let (v, ty) = eval_core_opnd_exec(ctx, &vals[c + skip], p_terms, p_tys, r_terms, r_tys);
        let cv = coerce_unit_enum_lit_cs(ctx, v, env.out_tys[c]);
        // A term of the wrong type would fail the kernels on the whole unit.
        if cv == v && ty != env.out_tys[c] { return Result::Err(core_exec_err("a `&mut` value the model cannot type")); }
        parts.push(cv);
    }
    let mut av = parts[n - 1usize];
    let mut at = env.out_tys[n - 1usize];
    let mut c = n - 1usize;
    while c > 0usize decreases c {
        c -= 1usize;
        av = ctx.mk_app4(ctx.helpers.prod_mk_0_0, env.out_tys[c], at, parts[c], av);
        at = ctx.mk_app2(ctx.helpers.prod_0_0, env.out_tys[c], at);
    }
    Result::Ok(av)
}

/// Pass 2b (Pure-Core₀): Elaborates and strictly proves `ensures` for every monomorphic executable
/// `Core₀` function in `core_out.prog.funs` (ZERO `AstArena` reading!).
pub fn elaborate_core_exec_ensures_funs(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput) -> Result<(), SpecElabErr> with Alloc + div {
    for fi in 0usize..core_out.prog.funs.entries.len() {
        if let Option::Some(meta) = extract_core_fn_meta(ctx, hir, core_out, fi) {
            if !meta.has_ensures { continue; }
            if !model_misreads_cs(core_out, meta.fid) {
                let _ = elaborate_core_fun_by_idx(ctx, hir, core_out, fi)?;
            } else if mut_model_follows_cs(core_out, meta.fid) {
                // The walk proves what this leaves (`require_ensures_covered_cs`).
                let _ = elaborate_core_fun_by_idx(ctx, hir, core_out, fi);
            }
        }
    }
    require_ensures_covered_cs(ctx, hir, core_out)
}

fn linked_model_cs(ctx: &SpecElabCtx, fid: FunId) -> Option<usize> {
    for i in 0usize..ctx.model_proofs.linked.len() {
        if ctx.model_proofs.linked[i].fid == fid.raw() { return Option::Some(i); }
    }
    Option::None
}

/// Defines the models of the functions of other programs that the functions `roots` of program `p`
/// may call, their callees first, for the calls to read.
fn link_callee_models(ctx: &mut SpecElabCtx, hirs: &[HirArena], cores: &[CoreElabOutput], p: usize, roots: &Vec<usize>)
    -> Result<(), SpecElabErr> with Alloc + div
{
    let mut seen = Vec::<Vec<bool>>::with_capacity(cores.len());
    for q in 0usize..cores.len() {
        let mut row = Vec::<bool>::with_capacity(cores[q].prog.funs.entries.len());
        for _ in 0usize..cores[q].prog.funs.entries.len() { row.push(false); }
        seen.push(row);
    }
    // `(program, function, expanded, reached from another program)`
    let mut work = Vec::<(usize, usize, bool, bool)>::new();
    for i in 0usize..roots.len() {
        if !seen[p][roots[i]] { seen[p][roots[i]] = true; work.push((p, roots[i], false, false)); }
    }
    while work.len() > 0usize {
        let Option::Some((q, gi, expanded, linked)) = work.pop() else { break; };
        if !expanded {
            work.push((q, gi, true, linked));
            let fun = &cores[q].prog.funs.entries[gi].1;
            for bi in 0usize..fun.blocks.entries.len() {
                let blk = &fun.blocks.entries[bi].1;
                for ii in 0usize..blk.body.len() {
                    let Inst::Call(Callee::Direct(g), _) = &blk.body[ii].0 else { continue; };
                    let mut at: Option<(usize, usize, bool)> = match lookup_core_fun_idx(&cores[q], *g) {
                        Option::Some(hi) => Option::Some((q, hi, false)),
                        Option::None => Option::None,
                    };
                    if at.is_none() {
                        if let Option::Some((r, hi)) = walk_peer_fun(hirs, cores, *g) { at = Option::Some((r, hi, true)); }
                    }
                    let Option::Some((r, hi, cross)) = at else { continue; };
                    if seen[r][hi] {
                        // Reached earlier by a local call, and now from another program.
                        if cross { work.push((r, hi, true, true)); }
                        continue;
                    }
                    seen[r][hi] = true;
                    work.push((r, hi, false, cross));
                }
            }
            continue;
        }
        if !linked { continue; }
        let fid = cores[q].prog.funs.entries[gi].0;
        if linked_model_cs(ctx, fid).is_some() || model_misreads_cs(&cores[q], fid) { continue; }
        let Option::Some(meta) = extract_core_fn_meta(ctx, &hirs[q], &cores[q], gi) else { continue; };
        let cic = elaborate_core_fun_by_idx(ctx, &hirs[q], &cores[q], gi)?;
        let fun = &cores[q].prog.funs.entries[gi].1;
        let (pspecs, _, _) = build_core_fn_params(ctx, &hirs[q], fun, meta.item_id);
        let mut params = Vec::<TermId>::with_capacity(pspecs.len());
        for i in 0usize..pspecs.len() { params.push(pspecs[i].ty); }
        ctx.model_proofs.linked.push(LinkedModel { fid: fid.raw(), cic, params });
    }
    Result::Ok(())
}

/// [`elaborate_core_exec_ensures_funs`] for program `p` of a `--file` run, defining the models of
/// the functions of other programs it calls first.
pub fn elaborate_linked_ensures_funs(ctx: &mut SpecElabCtx, hirs: &[HirArena], cores: &[CoreElabOutput], p: usize)
    -> Result<(), SpecElabErr> with Alloc + div
{
    let mut roots = Vec::<usize>::new();
    let mut mut_roots = Vec::<usize>::new();
    for fi in 0usize..cores[p].prog.funs.entries.len() {
        if let Option::Some(meta) = extract_core_fn_meta(ctx, &hirs[p], &cores[p], fi) {
            if !meta.has_ensures { continue; }
            if !model_misreads_cs(&cores[p], meta.fid) { roots.push(fi); }
            else if mut_model_follows_cs(&cores[p], meta.fid) { mut_roots.push(fi); }
        }
    }
    link_callee_models(ctx, hirs, cores, p, &roots)?;
    // A model these lack only leaves their `ensures` to the walk.
    for i in 0usize..mut_roots.len() {
        let _ = link_callee_models(ctx, hirs, cores, p, &Vec::from([mut_roots[i]]));
    }
    elaborate_core_exec_ensures_funs(ctx, &hirs[p], &cores[p])
}

/// [`elaborate_core_exec_fn_by_name`] for program `p` of a `--file` run.
pub fn elaborate_linked_exec_fn_by_name(ctx: &mut SpecElabCtx, hirs: &[HirArena], cores: &[CoreElabOutput], p: usize, full_name: &str)
    -> Result<NameId, SpecElabErr> with Alloc + div
{
    for fi in 0usize..cores[p].prog.funs.entries.len() {
        if let Option::Some(meta) = extract_core_fn_meta(ctx, &hirs[p], &cores[p], fi) {
            if meta.full_name.as_str() == full_name && (!model_misreads_cs(&cores[p], meta.fid) || mut_model_follows_cs(&cores[p], meta.fid)) {
                link_callee_models(ctx, hirs, cores, p, &Vec::from([fi]))?;
                break;
            }
        }
    }
    elaborate_core_exec_fn_by_name(ctx, &hirs[p], &cores[p], full_name)
}

/// Every `ensures` must have been proven above, be stated by a certificate, or be left to the
/// safety walk that the driver runs next; a function that elaboration passed over (generic, or not
/// identifiable) is never a pass.
fn require_ensures_covered_cs(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput) -> Result<(), SpecElabErr> with Alloc + div {
    for fi in 0usize..core_out.prog.funs.entries.len() {
        let fid = core_out.prog.funs.entries[fi].0;
        if core_out.prog.funs.entries[fi].1.spec.contract.post.is_empty() || ctx.ensured_fids.contains_key(&fid.raw()) {
            continue;
        }
        if ctx.model_proofs.walker_follows && model_misreads_cs(core_out, fid) { continue; }
        let mut item: Option<HirItemId> = Option::None;
        for ii in 0usize..core_out.item_funs.len() {
            if core_out.item_funs[ii].1 == fid { item = Option::Some(core_out.item_funs[ii].0); }
        }
        let mut msg = String::from_str("no theorem states the ensures of ");
        match item {
            Option::Some(id) => {
                if is_cert_target_cs(hir, id) { continue; }
                if (id.index() as usize) < hir.items.len() { msg.push_str(format_item_path_core(hir, id).as_str()); }
            }
            Option::None => { msg.push_str("an executable function without a source item"); }
        }
        return Result::Err(SpecElabErr::UnsupportedExpr(msg));
    }
    Result::Ok(())
}

/// The definition `Core₀` gives the method `name` of the `impl` member written at bytes `lo..hi`,
/// elaborating it on first use. `None` unless exactly one function is that method, its model
/// follows it, and it takes no `&mut` parameter (a spec calls a function of its values).
pub fn elaborate_core_trait_method(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, name: &str, lo: u32, hi: u32) -> Option<Result<NameId, SpecElabErr>> with Alloc + div {
    let mut found = 0usize;
    let mut at = 0usize;
    for fi in 0usize..core_out.prog.funs.entries.len() {
        let fid = core_out.prog.funs.entries[fi].0;
        for ii in 0usize..core_out.item_funs.len() {
            if core_out.item_funs[ii].1 != fid { continue; }
            let idx = core_out.item_funs[ii].0.index() as usize;
            if idx >= hir.items.len() { continue; }
            let item = &hir.items[idx];
            if item.span.col != lo || item.span.len != hi.saturating_sub(lo) { continue; }
            if last_path_seg(hir_name_to_string(&item.name).as_str()).as_str() != name { continue; }
            found += 1usize;
            at = fi;
        }
    }
    if found != 1usize { return Option::None; }
    let fid = core_out.prog.funs.entries[at].0;
    if walk_mut_params(core_out, fid).len() > 0usize
        || (model_misreads_cs(core_out, fid) && !mut_model_follows_cs(core_out, fid))
    {
        return Option::None;
    }
    let Option::Some(meta) = extract_core_fn_meta(ctx, hir, core_out, at) else { return Option::None; };
    if let Option::Some(n) = ctx.def_by_path.get(&meta.full_name) { return Option::Some(Result::Ok(*n)); }
    Option::Some(elaborate_core_fun_by_idx(ctx, hir, core_out, at))
}

/// On-demand Pure-Core₀ elaboration of a single executable function referenced by a `law` or `ghost fn`.
pub fn elaborate_core_exec_fn_by_name(ctx: &mut SpecElabCtx, hir: &HirArena, core_out: &CoreElabOutput, full_name: &str) -> Result<NameId, SpecElabErr> with Alloc + div {
    let fn_s = String::from_str(full_name);
    if let Option::Some(n) = ctx.def_by_path.get(&fn_s) { return Result::Ok(*n); }
    for fi in 0usize..core_out.prog.funs.entries.len() {
        if let Option::Some(meta) = extract_core_fn_meta(ctx, hir, core_out, fi) {
            // Never by the last segment alone: `T::m` is not the free function `m`.
            if meta.full_name.as_str() == full_name {
                // A spec calls a function of its values: `c.next() == c.next()` would hold.
                if walk_mut_params(core_out, meta.fid).len() > 0usize {
                    return Result::Err(core_exec_err("a function with `&mut` parameters is no spec function"));
                }
                return elaborate_core_fun_by_idx(ctx, hir, core_out, fi);
            }
        }
    }
    let mut msg = String::from_str("executable fn not found in Core0: ");
    msg.push_str(full_name);
    Result::Err(SpecElabErr::UnsupportedExpr(msg))
}
