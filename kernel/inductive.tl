//! Independent Lean 4.35 inductive & quotient kernel validation and derivation (`kernel/inductive.tl`).
//!
//! Independently derives canonical `QuotVal`, `InductiveVal`, `ConstructorVal`, and `RecursorVal`
//! records (including `is_rec`, `is_reflexive`, `num_nested`, `large_elim`, `k`, and nested
//! auxiliary recursors `I.rec_1..`), then checks exported NDJSON records field-by-field against
//! the kernel-derived definitions (`Replay.lean` derive-and-compare parity).
//!
//! Zero explicit lifetime parameters, zero FFI, zero upward crate edges (`lang`, `std`,
//! `tcb`, `crate::*` only).

use crate::expr::{
    BI_DEFAULT, BI_IMPLICIT, ConstantInfo, ConstructorVal, ExprArena, ExprNode, InductiveVal,
    NAME_ANON, NameNode, QuotKind, QuotVal, RecursorRule, RecursorVal,
};
use crate::level::{LVL_ZERO, LevelArena, LevelNode};
use crate::tc::KernelEnv;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Lean sets no limit on the auxiliary types of nested elimination. A small stream can ask for
/// exponentially many, so this bounds them far above what a development uses.
const MAX_NESTED_TYPES: usize = 1024usize;

// ---- Section 1: Small Helpers, Stack-Safe DAG Predicates & Telescope Builders -----------------------

fn push_u64_dec(out: &mut String, v: u64) with Alloc {
    if v == 0u64 { out.push_str("0"); return; }
    let (mut tmp, mut n, mut x) = ([0u8; 20], 0usize, v);
    while x > 0u64 decreases x { tmp[n] = u8::truncate(x % 10u64) + b'0'; n += 1usize; x = x / 10u64; }
    while n > 0usize decreases n { n -= 1usize; if let Option::Some(ch) = char::from_u32(tmp[n] as u32) { out.push(ch); } }
}

fn err_lbl(label: &str, msg: &str) -> String with Alloc {
    let mut s = String::from_str(label); s.push_str(": "); s.push_str(msg); s
}

fn err_lbl_name(env: &KernelEnv, label: &str, pre: &str, nid: u32, suf: &str) -> String with Alloc {
    let mut s = String::from_str(label); s.push_str(": "); s.push_str(pre);
    let nm = env.names.format_name(nid); s.push_str(nm.as_str()); s.push_str(suf); s
}

fn clone_u32s(xs: &[u32]) -> Vec<u32> with Alloc {
    let mut out: Vec<u32> = Vec::with_capacity(xs.len()); out.extend_from_slice(xs); out
}

fn vec_eq_u32(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0usize..a.len() { if a[i] != b[i] { return false; } }
    true
}

fn find_index_u32(xs: &[u32], v: u32) -> Option<usize> {
    for i in 0usize..xs.len() { if xs[i] == v { return Option::Some(i); } }
    Option::None
}

fn slice_contains_u32(xs: &[u32], v: u32) -> bool {
    match find_index_u32(xs, v) { Option::Some(_) => true, Option::None => false }
}

fn names_nodup(xs: &[u32]) -> bool with Alloc {
    let mut seen: HashMap<u32, bool> = HashMap::with_capacity(xs.len());
    for i in 0usize..xs.len() { if seen.contains_key(&xs[i]) { return false; } let _ = seen.insert(xs[i], true); }
    true
}

fn is_suffix_u32(suf: &[u32], whole: &[u32]) -> bool {
    if suf.len() > whole.len() { return false; }
    let off = whole.len() - suf.len();
    for i in 0usize..suf.len() { if whole[off + i] != suf[i] { return false; } }
    true
}

fn levels_eq(lvls: &mut LevelArena, a: &[u32], b: &[u32]) -> bool with Alloc + div {
    if a.len() != b.len() { return false; }
    for i in 0usize..a.len() { if !lvls.is_eq(a[i], b[i]) { return false; } }
    true
}

fn quot_kind_eq(a: QuotKind, b: QuotKind) -> bool {
    match (a, b) {
        (QuotKind::Type, QuotKind::Type) | (QuotKind::Ctor, QuotKind::Ctor)
        | (QuotKind::Lift, QuotKind::Lift) | (QuotKind::Ind, QuotKind::Ind) => true,
        _ => false,
    }
}

fn is_closed_expr(exprs: &ExprArena, e: u32) -> bool {
    let m = exprs.meta[e as usize]; m.loose_bvar_range == 0u32 && !m.has_fvar
}

fn fresh_u_name(env: &mut KernelEnv, existing: &[u32]) -> u32 with Alloc + div {
    let u0 = env.names.mk_path1("u");
    if !slice_contains_u32(existing, u0) { return u0; }
    let mut idx: u64 = 1u64;
    loop {
        let mut s = String::from_str("u_"); push_u64_dec(&mut s, idx);
        let cand = env.names.mk_path1(s.as_str());
        if !slice_contains_u32(existing, cand) { return cand; }
        idx += 1u64;
    }
}

fn mk_rec_aux_name(env: &mut KernelEnv, base: u32, aux_one_based: usize) -> u32 with Alloc {
    let mut s = String::from_str("rec_"); push_u64_dec(&mut s, aux_one_based as u64);
    env.names.mk_str(base, s.as_str())
}

/// Stack-safe DAG check: does `root` syntactically mention any constant name in `targets`?
fn expr_mentions_any(exprs: &ExprArena, root: u32, targets: &[u32]) -> bool with Alloc + div {
    if targets.is_empty() { return false; }
    let (mut visited, mut stack): (HashMap<u32, bool>, Vec<u32>) = (HashMap::new(), Vec::with_capacity(32usize));
    stack.push(root);
    loop {
        let cur = match stack.pop() { Option::Some(v) => v, Option::None => return false };
        if visited.contains_key(&cur) || (cur as usize) >= exprs.nodes.len() { continue; }
        let _ = visited.insert(cur, true);
        match &exprs.nodes[cur as usize] {
            ExprNode::Const(nid, _) => if slice_contains_u32(targets, *nid) { return true; },
            ExprNode::App(f, a) => { stack.push(*a); stack.push(*f); }
            ExprNode::Lam(_, ty, b, _) | ExprNode::ForallE(_, ty, b, _) => { stack.push(*b); stack.push(*ty); }
            ExprNode::LetE(_, ty, v, b, _) => { stack.push(*b); stack.push(*v); stack.push(*ty); }
            ExprNode::MData(inner) => { stack.push(*inner); }
            ExprNode::Proj(tn, _, s) => { if slice_contains_u32(targets, *tn) { return true; } stack.push(*s); }
            _ => {}
        }
    }
}

/// Lean's `check_no_nested_aux`: the names under `_nested` belong to the auxiliary types of nested
/// elimination, which exist only while a block is checked. A constant or projection naming one
/// reaches into that environment, and a later declaration could give the name any type.
fn names_nested_aux(env: &mut KernelEnv, root: u32) -> bool with Alloc + div {
    let nested = env.names.mk_path1("_nested");
    let (mut visited, mut stack): (HashMap<u32, bool>, Vec<u32>) = (HashMap::new(), Vec::with_capacity(32usize));
    stack.push(root);
    loop {
        let cur = match stack.pop() { Option::Some(v) => v, Option::None => return false };
        if visited.contains_key(&cur) || (cur as usize) >= env.exprs.nodes.len() { continue; }
        let _ = visited.insert(cur, true);
        match &env.exprs.nodes[cur as usize] {
            ExprNode::Const(nid, _) => if name_under(env, *nid, nested) { return true; },
            ExprNode::App(f, a) => { stack.push(*a); stack.push(*f); }
            ExprNode::Lam(_, ty, b, _) | ExprNode::ForallE(_, ty, b, _) => { stack.push(*b); stack.push(*ty); }
            ExprNode::LetE(_, ty, v, b, _) => { stack.push(*b); stack.push(*v); stack.push(*ty); }
            ExprNode::MData(inner) => { stack.push(*inner); }
            ExprNode::Proj(tn, _, s) => { if name_under(env, *tn, nested) { return true; } stack.push(*s); }
            _ => {}
        }
    }
}

/// Is `pre` the name `name` or one of its prefixes?
fn name_under(env: &KernelEnv, name: u32, pre: u32) -> bool with div {
    let mut cur = name;
    loop {
        if cur == pre { return true; }
        cur = match &env.names.nodes[cur as usize] {
            NameNode::Str(p, _) | NameNode::Num(p, _) => *p,
            NameNode::Anon => return false,
        };
    }
}

#[derive(Copy, Clone, Eq)]
struct BindEntry { name: u32, ty: u32, bi: u8, fvar: u32, fvar_id: u32 }

fn mk_binder_telescope(
    exprs: &mut ExprArena, lvls: &LevelArena, binds: &[BindEntry], body: u32, is_forall: bool,
) -> u32 with Alloc + div {
    let mut fvar_ids: Vec<u32> = Vec::with_capacity(binds.len());
    for i in 0usize..binds.len() { fvar_ids.push(binds[i].fvar_id); }
    let mut res = exprs.abstract_fvars(lvls, body, fvar_ids.as_slice());
    let mut k = binds.len();
    while k > 0usize decreases k {
        k -= 1usize; let _ = fvar_ids.pop();
        let b = binds[k];
        let dom_abs = exprs.abstract_fvars(lvls, b.ty, fvar_ids.as_slice());
        res = if is_forall { exprs.mk_forall(b.name, dom_abs, res, b.bi) }
            else { exprs.mk_lam(b.name, dom_abs, res, b.bi) };
    }
    res
}

// The replayer renames the universe parameters of each derived record with Lean's
// `instantiateLevelParams`, which simplifies every `max` and `imax` it passes, and then compares
// levels as written. So does the kernel, or a stream spelling a level differently would pass here.

fn level_offset(lvls: &LevelArena, l: u32) -> (u32, u64) with div {
    let (mut cur, mut k) = (l, 0u64);
    loop { match lvls.nodes[cur as usize] { LevelNode::Succ(a) => { cur = a; k = k.wrapping_add(1u64); } _ => return (cur, k) } }
}

/// Lean's `subsumes`: `max a b` is `a`.
fn level_subsumes(lvls: &LevelArena, a: u32, b: u32) -> bool with div {
    let (base_b, off_b) = level_offset(lvls, b);
    if base_b == LVL_ZERO && level_offset(lvls, a).1 >= off_b { return true; }
    match lvls.nodes[a as usize] { LevelNode::Max(x, y) => b == x || b == y, _ => false }
}

/// Lean's `mkLevelMax'`.
fn lean_level_max(lvls: &mut LevelArena, a: u32, b: u32) -> u32 with Alloc + div {
    if a == b || b == LVL_ZERO { return a; }
    if a == LVL_ZERO { return b; }
    if level_subsumes(lvls, a, b) { return a; }
    if level_subsumes(lvls, b, a) { return b; }
    let ((base_a, off_a), (base_b, off_b)) = (level_offset(lvls, a), level_offset(lvls, b));
    if base_a == base_b { return if off_a >= off_b { a } else { b }; }
    lvls.mk_max(a, b)
}

fn level_never_zero(lvls: &LevelArena, l: u32) -> bool with div {
    match lvls.nodes[l as usize] {
        LevelNode::Succ(_) => true,
        LevelNode::Max(a, b) => level_never_zero(lvls, a) || level_never_zero(lvls, b),
        LevelNode::IMax(_, b) => level_never_zero(lvls, b),
        _ => false,
    }
}

fn lean_level_inst(lvls: &mut LevelArena, l: u32, names: &[u32], vals: &[u32]) -> u32 with Alloc + div {
    if !lvls.has_param_at(l) { return l; }
    let (mut tag, mut a, mut b) = (0u8, 0u32, 0u32);
    match lvls.nodes[l as usize] {
        LevelNode::Succ(x) => { tag = 1u8; a = x; }
        LevelNode::Max(x, y) => { tag = 2u8; a = x; b = y; }
        LevelNode::IMax(x, y) => { tag = 3u8; a = x; b = y; }
        LevelNode::Param(n) => { tag = 4u8; a = n; }
        LevelNode::Zero => {}
    }
    if tag == 0u8 { return l; }
    if tag == 4u8 { return match find_index_u32(names, a) { Option::Some(i) => vals[i], Option::None => l }; }
    let x = lean_level_inst(lvls, a, names, vals);
    if tag == 1u8 { return lvls.mk_succ(x); }
    let y = lean_level_inst(lvls, b, names, vals);
    if tag == 2u8 { return lean_level_max(lvls, x, y); }
    if level_never_zero(lvls, y) { return lean_level_max(lvls, x, y); }
    if y == LVL_ZERO || x == LVL_ZERO { return y; }
    if x == y { return x; }
    lvls.mk_imax(x, y)
}

// The kernel itself instantiates with the C++ constructors, which simplify differently from the
// replayer's and apply only to a node whose child changed. Nested elimination reads what they leave.

/// Lean's C++ `mk_max`.
fn kernel_level_max(lvls: &mut LevelArena, a: u32, b: u32) -> u32 with Alloc + div {
    let ((base_a, off_a), (base_b, off_b)) = (level_offset(lvls, a), level_offset(lvls, b));
    if base_a == LVL_ZERO && base_b == LVL_ZERO { return if off_a >= off_b { a } else { b }; }
    if a == b || b == LVL_ZERO { return a; }
    if a == LVL_ZERO { return b; }
    if let LevelNode::Max(x, y) = lvls.nodes[b as usize] { if x == a || y == a { return b; } }
    if let LevelNode::Max(x, y) = lvls.nodes[a as usize] { if x == b || y == b { return a; } }
    if base_a == base_b { return if off_a >= off_b { a } else { b }; }
    lvls.mk_max(a, b)
}

/// Lean's C++ `mk_imax`.
fn kernel_level_imax(lvls: &mut LevelArena, a: u32, b: u32) -> u32 with Alloc + div {
    if level_never_zero(lvls, b) { return kernel_level_max(lvls, a, b); }
    let one = lvls.mk_succ(LVL_ZERO);
    if b == LVL_ZERO || a == LVL_ZERO || a == one || a == b { return b; }
    lvls.mk_imax(a, b)
}

/// Lean's C++ `instantiate` on levels.
fn kernel_level_inst(lvls: &mut LevelArena, l: u32, names: &[u32], vals: &[u32]) -> u32 with Alloc + div {
    if !lvls.has_param_at(l) { return l; }
    let (mut tag, mut a, mut b) = (0u8, 0u32, 0u32);
    match lvls.nodes[l as usize] {
        LevelNode::Succ(x) => { tag = 1u8; a = x; }
        LevelNode::Max(x, y) => { tag = 2u8; a = x; b = y; }
        LevelNode::IMax(x, y) => { tag = 3u8; a = x; b = y; }
        LevelNode::Param(n) => { tag = 4u8; a = n; }
        LevelNode::Zero => {}
    }
    if tag == 0u8 { return l; }
    if tag == 4u8 { return match find_index_u32(names, a) { Option::Some(i) => vals[i], Option::None => l }; }
    let x = kernel_level_inst(lvls, a, names, vals);
    if tag == 1u8 { return if x == a { l } else { lvls.mk_succ(x) }; }
    let y = kernel_level_inst(lvls, b, names, vals);
    if x == a && y == b { l } else if tag == 2u8 { kernel_level_max(lvls, x, y) } else { kernel_level_imax(lvls, x, y) }
}

fn inst_level(lvls: &mut LevelArena, l: u32, names: &[u32], vals: &[u32], as_kernel: bool) -> u32 with Alloc + div {
    if as_kernel { kernel_level_inst(lvls, l, names, vals) } else { lean_level_inst(lvls, l, names, vals) }
}

/// Instantiates universe parameters as the kernel does (`as_kernel`), or as the replayer does.
fn inst_levels(env: &mut KernelEnv, memo: &mut HashMap<u32, u32>, e: u32, names: &[u32], vals: &[u32], as_kernel: bool) -> u32 with Alloc + div {
    if names.is_empty() || !env.exprs.meta[e as usize].has_lvl_param { return e; }
    if let Option::Some(r) = memo.get(&e) { return *r; }
    let (mut tag, mut nm, mut a, mut b, mut c, mut flag, mut bi) = (0u8, 0u32, 0u32, 0u32, 0u32, false, 0u8);
    let mut us: Vec<u32> = Vec::new();
    match &env.exprs.nodes[e as usize] {
        ExprNode::App(f, x) => { tag = 1u8; a = *f; b = *x; }
        ExprNode::Lam(n, t, body, i) => { tag = 2u8; nm = *n; a = *t; b = *body; bi = *i; }
        ExprNode::ForallE(n, t, body, i) => { tag = 3u8; nm = *n; a = *t; b = *body; bi = *i; }
        ExprNode::LetE(n, t, v, body, nd) => { tag = 4u8; nm = *n; a = *t; b = *v; c = *body; flag = *nd; }
        ExprNode::MData(inner) => { tag = 5u8; a = *inner; }
        ExprNode::Proj(tn, i, x) => { tag = 6u8; nm = *tn; b = *i; a = *x; }
        ExprNode::Sort(l) => { tag = 7u8; a = *l; }
        ExprNode::Const(n, l) => { tag = 8u8; nm = *n; us = l.clone(); }
        _ => {}
    }
    let r = if tag == 0u8 { e }
        else if tag == 7u8 { let l = inst_level(&mut env.lvls, a, names, vals, as_kernel); env.exprs.mk_sort(&env.lvls, l) }
        else if tag == 8u8 {
            let mut out: Vec<u32> = Vec::with_capacity(us.len());
            for i in 0usize..us.len() { out.push(inst_level(&mut env.lvls, us[i], names, vals, as_kernel)); }
            env.exprs.mk_const(&env.lvls, nm, out)
        } else {
            let x = inst_levels(env, memo, a, names, vals, as_kernel);
            if tag == 5u8 { env.exprs.mk_mdata(x) }
            else if tag == 6u8 { env.exprs.mk_proj(nm, b, x) }
            else {
                let y = inst_levels(env, memo, b, names, vals, as_kernel);
                if tag == 1u8 { env.exprs.mk_app(x, y) }
                else if tag == 2u8 { env.exprs.mk_lam(nm, x, y, bi) }
                else if tag == 3u8 { env.exprs.mk_forall(nm, x, y, bi) }
                else { let z = inst_levels(env, memo, c, names, vals, as_kernel); env.exprs.mk_let(nm, x, y, z, flag) }
            }
        };
    let _ = memo.insert(e, r);
    r
}

// ---- Section 2: Quotient Derivation & Exact Derive-and-Compare --------------------------------------

/// Independently derives the canonical Lean 4.35 `QuotVal` for `kind`, enforcing the exact `Eq`
/// inductive prerequisite (`Eq.{u}` with `num_params == 2`, `num_indices == 1`, safe).
pub fn derive_quot_val(env: &mut KernelEnv, kind: QuotKind) -> Result<QuotVal, String> with Alloc + div {
    let eq_ok = match env.decls.get(&env.wk.eq) {
        Option::Some(ConstantInfo::Induct(iv)) =>
            !iv.is_unsafe && iv.level_params.len() == 1usize && iv.num_params == 2u32 && iv.num_indices == 1u32,
        _ => false,
    };
    if !eq_ok { return Result::Err(String::from_str("failed to initialize quotient module: missing or invalid Eq")); }
    let (u_nm, v_nm) = (env.names.mk_path1("u"), env.names.mk_path1("v"));
    let (nm_alpha, nm_r, nm_beta) = (env.names.mk_path1("α"), env.names.mk_path1("r"), env.names.mk_path1("β"));
    let (nm_f, nm_a, nm_b, nm_q, nm_mk) = (
        env.names.mk_path1("f"), env.names.mk_path1("a"), env.names.mk_path1("b"),
        env.names.mk_path1("q"), env.names.mk_path1("mk"),
    );
    let (u_lvl, v_lvl) = (env.lvls.mk_param(u_nm), env.lvls.mk_param(v_nm));
    let (sort_u, sort_v, prop) = (
        env.exprs.mk_sort(&env.lvls, u_lvl), env.exprs.mk_sort(&env.lvls, v_lvl), env.exprs.mk_sort(&env.lvls, LVL_ZERO),
    );
    let (b0, b1, b2, b3, b4) = (
        env.exprs.mk_bvar(0u32), env.exprs.mk_bvar(1u32), env.exprs.mk_bvar(2u32),
        env.exprs.mk_bvar(3u32), env.exprs.mk_bvar(4u32),
    );
    let r_inner = env.exprs.mk_forall(nm_a, b1, prop, BI_DEFAULT);
    let r_ty = env.exprs.mk_forall(nm_a, b0, r_inner, BI_DEFAULT);
    let mut us_u: Vec<u32> = Vec::with_capacity(1usize); us_u.push(u_lvl);
    let quot_u = env.exprs.mk_const(&env.lvls, env.wk.quot, us_u);

    match kind {
        QuotKind::Type => {
            let body = env.exprs.mk_forall(nm_r, r_ty, sort_u, BI_DEFAULT);
            let ty = env.exprs.mk_forall(nm_alpha, sort_u, body, BI_IMPLICIT);
            let mut lp: Vec<u32> = Vec::with_capacity(1usize); lp.push(u_nm);
            Result::Ok(QuotVal { name: env.wk.quot, level_params: lp, ty, kind: QuotKind::Type })
        }
        QuotKind::Ctor => {
            let q_ar = env.exprs.mk_app(env.exprs.mk_app(quot_u, b2), b1);
            let fa = env.exprs.mk_forall(nm_a, b1, q_ar, BI_DEFAULT);
            let fr = env.exprs.mk_forall(nm_r, r_ty, fa, BI_DEFAULT);
            let ty = env.exprs.mk_forall(nm_alpha, sort_u, fr, BI_IMPLICIT);
            let mut lp: Vec<u32> = Vec::with_capacity(1usize); lp.push(u_nm);
            Result::Ok(QuotVal { name: env.wk.quot_mk, level_params: lp, ty, kind: QuotKind::Ctor })
        }
        QuotKind::Lift => {
            let mut us_v: Vec<u32> = Vec::with_capacity(1usize); us_v.push(v_lvl);
            let eq_v = env.exprs.mk_const(&env.lvls, env.wk.eq, us_v);
            let f_ty = env.exprs.mk_forall(nm_a, b2, b1, BI_DEFAULT);
            let rab = env.exprs.mk_app(env.exprs.mk_app(b4, b1), b0);
            let eq_app = env.exprs.mk_app(env.exprs.mk_app(env.exprs.mk_app(eq_v, b4), env.exprs.mk_app(b3, b2)), env.exprs.mk_app(b3, b1));
            let h1 = env.exprs.mk_forall(nm_a, rab, eq_app, BI_DEFAULT);
            let h2 = env.exprs.mk_forall(nm_b, b4, h1, BI_DEFAULT);
            let h_ty = env.exprs.mk_forall(nm_a, b3, h2, BI_DEFAULT);
            let q_ty = env.exprs.mk_app(env.exprs.mk_app(quot_u, b4), b3);
            let t0 = env.exprs.mk_forall(nm_a, q_ty, b3, BI_DEFAULT);
            let t1 = env.exprs.mk_forall(nm_a, h_ty, t0, BI_DEFAULT);
            let t2 = env.exprs.mk_forall(nm_f, f_ty, t1, BI_DEFAULT);
            let t3 = env.exprs.mk_forall(nm_beta, sort_v, t2, BI_IMPLICIT);
            let t4 = env.exprs.mk_forall(nm_r, r_ty, t3, BI_IMPLICIT);
            let ty = env.exprs.mk_forall(nm_alpha, sort_u, t4, BI_IMPLICIT);
            let mut lp: Vec<u32> = Vec::with_capacity(2usize); lp.push(u_nm); lp.push(v_nm);
            Result::Ok(QuotVal { name: env.wk.quot_lift, level_params: lp, ty, kind: QuotKind::Lift })
        }
        QuotKind::Ind => {
            let mut us_u2: Vec<u32> = Vec::with_capacity(1usize); us_u2.push(u_lvl);
            let qmk_u = env.exprs.mk_const(&env.lvls, env.wk.quot_mk, us_u2);
            let beta_ty = env.exprs.mk_forall(nm_a, env.exprs.mk_app(env.exprs.mk_app(quot_u, b1), b0), prop, BI_DEFAULT);
            let qmk_app = env.exprs.mk_app(env.exprs.mk_app(env.exprs.mk_app(qmk_u, b3), b2), b0);
            let mk_ty = env.exprs.mk_forall(nm_a, b2, env.exprs.mk_app(b1, qmk_app), BI_DEFAULT);
            let q_ty = env.exprs.mk_app(env.exprs.mk_app(quot_u, b3), b2);
            let t0 = env.exprs.mk_forall(nm_q, q_ty, env.exprs.mk_app(b2, b0), BI_DEFAULT);
            let t1 = env.exprs.mk_forall(nm_mk, mk_ty, t0, BI_DEFAULT);
            let t2 = env.exprs.mk_forall(nm_beta, beta_ty, t1, BI_IMPLICIT);
            let t3 = env.exprs.mk_forall(nm_r, r_ty, t2, BI_IMPLICIT);
            let ty = env.exprs.mk_forall(nm_alpha, sort_u, t3, BI_IMPLICIT);
            let mut lp: Vec<u32> = Vec::with_capacity(1usize); lp.push(u_nm);
            Result::Ok(QuotVal { name: env.wk.quot_ind, level_params: lp, ty, kind: QuotKind::Ind })
        }
    }
}

/// Exact `Replay.lean` `quotValMatches`: name, kind, universe parameter count/nodup, and `expr_eqv`.
pub fn quot_val_matches(env: &mut KernelEnv, derived: &QuotVal, exported: &QuotVal) -> bool with Alloc + div {
    if derived.name != exported.name || !quot_kind_eq(derived.kind, exported.kind)
        || derived.level_params.len() != exported.level_params.len()
        || !names_nodup(exported.level_params.as_slice())
    { return false; }
    let mut subst_lvls: Vec<u32> = Vec::with_capacity(exported.level_params.len());
    for i in 0usize..exported.level_params.len() { subst_lvls.push(env.lvls.mk_param(exported.level_params[i])); }
    let mut memo: HashMap<u32, u32> = HashMap::new();
    let inst_ty = inst_levels(env, &mut memo, derived.ty, derived.level_params.as_slice(), subst_lvls.as_slice(), false);
    env.exprs.expr_same(inst_ty, exported.ty)
}

// ---- Section 3: Inductive Block Internal Representation & Derive-and-Compare ------------------------

#[derive(Copy, Clone, Eq)]
struct FieldRecInfo { is_rec: bool, target_eff: usize, rec_depth: usize, is_prop: bool, is_ret_index: bool }

struct EffType {
    is_nested: bool, orig_ind_name: u32, j_lvls: Vec<u32>, j_params: Vec<u32>,
    ind_head_applied: u32, index_tel: u32, num_indices: u32, rec_name: u32,
    /// The constant standing for this type while constructors are checked: the type itself, or the
    /// temporary `_nested.J_i` that Lean declares for a nested occurrence.
    aux_name: u32,
}
impl Drop for EffType {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let EffType { is_nested: _, orig_ind_name: _, j_lvls, j_params, ind_head_applied: _, index_tel: _, num_indices: _, rec_name: _, aux_name: _ } = self;
        let _ = (j_lvls, j_params);
    }
}

struct EffCtor {
    ctor_name: u32, owner_eff: usize, ctor_head_applied: u32, ctor_body_ty: u32, nfields: u32, fields: Vec<FieldRecInfo>,
    /// `ctor_body_ty` with its nested occurrences replaced by auxiliary types, and the name Lean
    /// gives the constructor there.
    checked_body: u32, checked_name: u32,
}
impl Drop for EffCtor {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let EffCtor { ctor_name: _, owner_eff: _, ctor_head_applied: _, ctor_body_ty: _, nfields: _, fields, checked_body: _, checked_name: _ } = self;
        let _ = fields;
    }
}

struct DerivedIndBlock { ind_vals: Vec<InductiveVal>, ctor_vals: Vec<ConstructorVal>, rec_vals: Vec<RecursorVal>, num_nested: u32 }
impl Drop for DerivedIndBlock {
    effect E = Alloc;
    fn drop(self) with Alloc { let DerivedIndBlock { ind_vals, ctor_vals, rec_vals, num_nested: _ } = self; let _ = (ind_vals, ctor_vals, rec_vals); }
}

fn ind_val_matches(env: &mut KernelEnv, d: &InductiveVal, e: &InductiveVal) -> bool with Alloc + div {
    d.name == e.name && vec_eq_u32(d.level_params.as_slice(), e.level_params.as_slice())
        && d.num_params == e.num_params && d.num_indices == e.num_indices
        && vec_eq_u32(d.all.as_slice(), e.all.as_slice()) && vec_eq_u32(d.ctors.as_slice(), e.ctors.as_slice())
        && d.num_nested == e.num_nested && d.is_rec == e.is_rec && d.is_reflexive == e.is_reflexive
        && d.is_unsafe == e.is_unsafe && env.exprs.expr_same(d.ty, e.ty)
}

fn ctor_val_matches(env: &mut KernelEnv, d: &ConstructorVal, e: &ConstructorVal) -> bool with Alloc + div {
    d.name == e.name && vec_eq_u32(d.level_params.as_slice(), e.level_params.as_slice())
        && d.induct == e.induct && d.cidx == e.cidx && d.num_params == e.num_params
        && d.num_fields == e.num_fields && d.is_unsafe == e.is_unsafe && env.exprs.expr_same(d.ty, e.ty)
}

fn rec_val_mismatch_reason(env: &mut KernelEnv, ind_lvls: &[u32], d: &RecursorVal, e: &RecursorVal) -> Option<String> with Alloc + div {
    if d.name != e.name { return Option::Some(String::from_str("name")); }
    if !vec_eq_u32(d.all.as_slice(), e.all.as_slice()) { return Option::Some(String::from_str("all")); }
    if d.num_params != e.num_params { return Option::Some(String::from_str("num_params")); }
    if d.num_indices != e.num_indices { return Option::Some(String::from_str("num_indices")); }
    if d.num_motives != e.num_motives { return Option::Some(String::from_str("num_motives")); }
    if d.num_minors != e.num_minors { return Option::Some(String::from_str("num_minors")); }
    if d.k != e.k { return Option::Some(String::from_str("k")); }
    if d.is_unsafe != e.is_unsafe { return Option::Some(String::from_str("is_unsafe")); }
    if d.level_params.len() != e.level_params.len() { return Option::Some(String::from_str("lparams_len")); }
    if d.rules.len() != e.rules.len() { return Option::Some(String::from_str("rules_len")); }
    if !names_nodup(e.level_params.as_slice()) { return Option::Some(String::from_str("lparams_dup")); }
    if !is_suffix_u32(ind_lvls, e.level_params.as_slice()) { return Option::Some(String::from_str("lparams_suffix")); }
    let mut subst_lvls: Vec<u32> = Vec::with_capacity(e.level_params.len());
    for i in 0usize..e.level_params.len() { subst_lvls.push(env.lvls.mk_param(e.level_params[i])); }
    let mut memo: HashMap<u32, u32> = HashMap::new();
    let inst_ty = inst_levels(env, &mut memo, d.ty, d.level_params.as_slice(), subst_lvls.as_slice(), false);
    if !env.exprs.expr_same(inst_ty, e.ty) { return Option::Some(String::from_str("type_eqv")); }
    for i in 0usize..d.rules.len() {
        let (dr, er) = (d.rules[i], e.rules[i]);
        if dr.ctor != er.ctor || dr.nfields != er.nfields { return Option::Some(String::from_str("rule_hdr")); }
        let inst_rhs = inst_levels(env, &mut memo, dr.rhs, d.level_params.as_slice(), subst_lvls.as_slice(), false);
        if !env.exprs.expr_same(inst_rhs, er.rhs) { return Option::Some(String::from_str("rule_rhs_eqv")); }
    }
    Option::None
}

// ---- Section 4: Arity Checking, Constructor Positivity, Universes & Nested Inductives ---------------

fn try_peel_forall(env: &mut KernelEnv, e: u32) -> Result<Option<(u32, u32, u32, u8)>, String> with Alloc + div {
    let e0 = env.exprs.strip_mdata(e);
    if let ExprNode::ForallE(nm, d, b, bi) = &env.exprs.nodes[e0 as usize] { return Result::Ok(Option::Some((*nm, *d, *b, *bi))); }
    let w = env.exprs.strip_mdata(env.whnf(e0)?);
    match &env.exprs.nodes[w as usize] {
        ExprNode::ForallE(nm, d, b, bi) => Result::Ok(Option::Some((*nm, *d, *b, *bi))),
        _ => Result::Ok(Option::None),
    }
}

/// A declared constructor's binders are read as written, as Lean reads them: a redex, `let` or alias
/// that only reduces to a pi binds nothing.
fn written_forall(env: &KernelEnv, e: u32) -> Option<(u32, u32, u32, u8)> {
    if let ExprNode::ForallE(nm, d, b, bi) = &env.exprs.nodes[env.exprs.strip_mdata(e) as usize] { return Option::Some((*nm, *d, *b, *bi)); }
    Option::None
}

/// Is `arg` the parameter `param` itself?
fn is_param(env: &KernelEnv, arg: u32, param: u32) -> bool {
    match &env.exprs.nodes[env.exprs.strip_mdata(arg) as usize] {
        ExprNode::FVar(a) => match &env.exprs.nodes[param as usize] { ExprNode::FVar(p) => *a == *p, _ => false },
        _ => false,
    }
}

/// Lean's occurrence rule: a constructor type may name a declared type only as that type applied to
/// the block's universe parameters and parameters, as written.
fn occurrences_applied(env: &KernelEnv, root: u32, names: &[u32], us: &[u32], params: &[u32]) -> bool with Alloc + div {
    let (mut visited, mut stack): (HashMap<u32, bool>, Vec<u32>) = (HashMap::new(), Vec::with_capacity(32usize));
    stack.push(root);
    loop {
        let cur = match stack.pop() { Option::Some(v) => v, Option::None => return true };
        if visited.contains_key(&cur) || (cur as usize) >= env.exprs.nodes.len() { continue; }
        let _ = visited.insert(cur, true);
        let (fn_e, args) = env.exprs.get_app_fn_args(cur);
        if let ExprNode::Const(nid, l) = &env.exprs.nodes[fn_e as usize] {
            if slice_contains_u32(names, *nid) {
                if !vec_eq_u32(l.as_slice(), us) || args.len() < params.len() { return false; }
                for k in 0usize..params.len() { if !is_param(env, args[k], params[k]) { return false; } }
                for k in params.len()..args.len() { stack.push(args[k]); }
                continue;
            }
        }
        // An application spine is walked once, from its outermost node.
        if args.len() > 0usize {
            stack.push(fn_e);
            for k in 0usize..args.len() { stack.push(args[k]); }
            continue;
        }
        match &env.exprs.nodes[cur as usize] {
            ExprNode::Lam(_, ty, b, _) | ExprNode::ForallE(_, ty, b, _) => { stack.push(*b); stack.push(*ty); }
            ExprNode::LetE(_, ty, v, b, _) => { stack.push(*b); stack.push(*v); stack.push(*ty); }
            ExprNode::MData(inner) => { stack.push(*inner); }
            ExprNode::Proj(_, _, s) => { stack.push(*s); }
            _ => {}
        }
    }
}

/// Lean's `consumeTypeAnnotations`: recursor binders drop `optParam`, `autoParam`, `outParam`
/// and `semiOutParam` from declared types. Dropping one is sound only where the application is
/// definitionally its first argument, so anything else under these names is refused, as Lean's
/// type check of its generated recursors refuses it.
fn consume_type_annotations(env: &mut KernelEnv, e: u32) -> Result<u32, String> with Alloc + div {
    let mut cur = e;
    loop {
        let (head, args) = env.exprs.get_app_fn_args(cur);
        let nid = match &env.exprs.nodes[head as usize] { ExprNode::Const(n, _) => *n, _ => return Result::Ok(cur) };
        let arity = if nid == env.wk.opt_param || nid == env.wk.auto_param { 2usize }
            else if nid == env.wk.out_param || nid == env.wk.semi_out_param { 1usize }
            else { return Result::Ok(cur) };
        if args.len() != arity { return Result::Ok(cur); }
        if !env.is_def_eq(cur, args[0usize])? { return Result::Err(err_lbl_name(env, "inductive", "type annotation `", nid, "` is not the identity")); }
        cur = args[0usize];
    }
}

fn peel_index_telescope(env: &mut KernelEnv, index_tel: u32) -> Result<(Vec<BindEntry>, u32), String> with Alloc + div {
    let (mut cur, mut binds): (u32, Vec<BindEntry>) = (index_tel, Vec::new());
    loop {
        match try_peel_forall(env, cur)? {
            Option::Some((nm, dom_decl, body, bi)) => {
                let dom = consume_type_annotations(env, dom_decl)?;
                let fid = env.next_fvar; let fv = env.push_local(dom, Option::None);
                binds.push(BindEntry { name: nm, ty: dom, bi, fvar: fv, fvar_id: fid });
                cur = env.exprs.instantiate1(&env.lvls, body, fv);
            }
            Option::None => return Result::Ok((binds, env.ensure_sort(cur)?)),
        }
    }
}

// ---- Nested elimination, as Lean's `elim_nested_inductive` --------------------------------------------

struct NestedElim {
    eff_types: Vec<EffType>, eff_ctors: Vec<EffCtor>,
    /// The constants of the block, auxiliary ones included, in the order of `eff_types`.
    blk_names: Vec<u32>,
    /// The block's universe arguments and parameter locals.
    lvls: Vec<u32>, params: Vec<u32>,
    memo: HashMap<u32, u32>, next_aux: u64, first_name: u32, num_outer: usize,
}
impl Drop for NestedElim {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let NestedElim { eff_types, eff_ctors, blk_names, lvls, params, memo, next_aux: _, first_name: _, num_outer: _ } = self;
        let _ = (eff_types, eff_ctors, blk_names, lvls, params, memo);
    }
}

/// `name` with its prefix `from` replaced by `to`; `name` itself when `from` is no prefix of it.
fn replace_prefix(env: &mut KernelEnv, name: u32, from: u32, to: u32) -> u32 with Alloc + div {
    if name == from { return to; }
    if name == NAME_ANON { return name; }
    let (mut pre, mut seg, mut num, mut is_str) = (NAME_ANON, String::new(), 0u64, false);
    match &env.names.nodes[name as usize] {
        NameNode::Str(p, s) => { pre = *p; seg.push_str(s.as_str()); is_str = true; }
        NameNode::Num(p, k) => { pre = *p; num = *k; }
        NameNode::Anon => return name,
    }
    let new_pre = replace_prefix(env, pre, from, to);
    if new_pre == pre { return name; }
    if is_str { env.names.mk_str(new_pre, seg.as_str()) } else { env.names.mk_num(new_pre, num) }
}

/// Lean's `mk_unique_name`: `_nested.J_i` for the next `i` naming no constant.
fn fresh_aux_name(env: &mut KernelEnv, nx: &mut NestedElim, j_nid: u32) -> u32 with Alloc + div {
    let nested = env.names.mk_path1("_nested");
    let full = replace_prefix(env, j_nid, NAME_ANON, nested);
    loop {
        let (mut pre, mut seg) = (full, String::new());
        if let NameNode::Str(p, s) = &env.names.nodes[full as usize] { pre = *p; seg.push_str(s.as_str()); }
        seg.push_str("_"); push_u64_dec(&mut seg, nx.next_aux);
        nx.next_aux += 1u64;
        let cand = env.names.mk_str(pre, seg.as_str());
        if !env.has_decl(cand) { return cand; }
    }
}

/// `J`'s type, or one of its constructors', at levels `us` with its parameters instantiated, the
/// binders read as written.
fn instantiate_written(env: &mut KernelEnv, label: &str, ty: u32, lp: &[u32], us: &[u32], ds: &[u32]) -> Result<u32, String> with Alloc + div {
    let mut memo: HashMap<u32, u32> = HashMap::new();
    let mut cur = inst_levels(env, &mut memo, ty, lp, us, true);
    for p in 0usize..ds.len() {
        match written_forall(env, cur) {
            Option::Some((_, _, body, _)) => { cur = env.exprs.instantiate1(&env.lvls, body, ds[p]); }
            Option::None => return Result::Err(err_lbl(label, "invalid nested inductive declaration, incorrect number of parameters")),
        }
    }
    Result::Ok(cur)
}

/// The auxiliary type already standing for `J Ds`. Lean keys them on the expression as written.
fn find_aux(env: &KernelEnv, nx: &NestedElim, j_nid: u32, j_us: &[u32], ds: &[u32]) -> Option<usize> with Alloc + div {
    for i in nx.num_outer..nx.eff_types.len() {
        if nx.eff_types[i].orig_ind_name != j_nid || !vec_eq_u32(nx.eff_types[i].j_lvls.as_slice(), j_us)
            || nx.eff_types[i].j_params.len() != ds.len()
        { continue; }
        let mut same = true;
        for k in 0usize..ds.len() { if !env.exprs.expr_same(nx.eff_types[i].j_params[k], ds[k]) { same = false; break; } }
        if same { return Option::Some(i); }
    }
    Option::None
}

/// Registers an auxiliary type for every member of `J`'s block at `Ds`, returning `J`'s own.
fn add_aux(env: &mut KernelEnv, label: &str, nx: &mut NestedElim, j_nid: u32, j_us: &[u32], ds: &[u32]) -> Result<usize, String> with Alloc + div {
    let j_all = match env.decls.get(&j_nid) {
        Option::Some(ConstantInfo::Induct(jv)) => jv.all.clone(),
        _ => return Result::Err(err_lbl(label, "invalid nested inductive family")),
    };
    let mut target: Option<usize> = Option::None;
    for m in 0usize..j_all.len() {
        if nx.eff_types.len() >= nx.num_outer + MAX_NESTED_TYPES {
            return Result::Err(err_lbl(label, "nested inductive expansion limit exceeded"));
        }
        let jm = j_all[m];
        let (jm_lp, jm_ty, jm_ctors, jm_np) = match env.decls.get(&jm) {
            Option::Some(ConstantInfo::Induct(jv)) => (jv.level_params.clone(), jv.ty, jv.ctors.clone(), jv.num_params),
            _ => return Result::Err(err_lbl(label, "invalid nested inductive family")),
        };
        if jm_np as usize != ds.len() || jm_lp.len() != j_us.len() { return Result::Err(err_lbl(label, "invalid nested inductive family")); }
        let tel = instantiate_written(env, label, jm_ty, jm_lp.as_slice(), j_us, ds)?;
        let aux_name = fresh_aux_name(env, nx, jm);
        let idx = nx.eff_types.len();
        let rec_name = mk_rec_aux_name(env, nx.first_name, idx - nx.num_outer + 1usize);
        if jm == j_nid { target = Option::Some(idx); }
        let head_c = env.exprs.mk_const(&env.lvls, jm, clone_u32s(j_us));
        let ind_head_applied = env.exprs.mk_app_n(head_c, ds);
        nx.eff_types.push(EffType {
            is_nested: true, orig_ind_name: jm, j_lvls: clone_u32s(j_us), j_params: clone_u32s(ds),
            ind_head_applied, index_tel: tel, num_indices: 0u32, rec_name, aux_name,
        });
        nx.blk_names.push(aux_name);
        for ci in 0usize..jm_ctors.len() {
            let cn = jm_ctors[ci];
            let (c_lp, c_ty, c_nf) = match env.decls.get(&cn) {
                Option::Some(ConstantInfo::Ctor(cv)) => (cv.level_params.clone(), cv.ty, cv.num_fields),
                _ => return Result::Err(err_lbl(label, "missing nested constructor")),
            };
            let body = instantiate_written(env, label, c_ty, c_lp.as_slice(), j_us, ds)?;
            let c_head = env.exprs.mk_const(&env.lvls, cn, clone_u32s(j_us));
            let ctor_head_applied = env.exprs.mk_app_n(c_head, ds);
            let checked_name = replace_prefix(env, cn, jm, aux_name);
            nx.eff_ctors.push(EffCtor {
                ctor_name: cn, owner_eff: idx, ctor_head_applied, ctor_body_ty: body, nfields: c_nf, fields: Vec::new(),
                checked_body: body, checked_name,
            });
        }
    }
    match target { Option::Some(i) => Result::Ok(i), Option::None => Result::Err(err_lbl(label, "invalid nested inductive family")) }
}

/// Lean's `replace_if_nested`: `J Ds is`, `J` an inductive and `Ds` naming a type of the block,
/// becomes the auxiliary type applied to the block's parameters and `is`.
fn replace_if_nested(env: &mut KernelEnv, label: &str, nx: &mut NestedElim, e: u32) -> Result<Option<u32>, String> with Alloc + div {
    let is_app = match &env.exprs.nodes[e as usize] { ExprNode::App(_, _) => true, _ => false };
    if !is_app { return Result::Ok(Option::None); }
    let (head, args) = env.exprs.get_app_fn_args(e);
    let (j_nid, j_us) = match &env.exprs.nodes[head as usize] {
        ExprNode::Const(n, us) => (*n, us.clone()),
        _ => return Result::Ok(Option::None),
    };
    let (j_np, j_lp_len, j_unsafe) = match env.decls.get(&j_nid) {
        Option::Some(ConstantInfo::Induct(jv)) => (jv.num_params as usize, jv.level_params.len(), jv.is_unsafe),
        _ => return Result::Ok(Option::None),
    };
    if args.len() < j_np { return Result::Ok(Option::None); }
    let (mut nested, mut loose) = (false, false);
    for i in 0usize..j_np {
        if env.exprs.meta[args[i] as usize].loose_bvar_range > 0u32 { loose = true; }
        if expr_mentions_any(&env.exprs, args[i], nx.blk_names.as_slice()) { nested = true; }
    }
    if !nested { return Result::Ok(Option::None); }
    if loose { return Result::Err(err_lbl(label, "nested inductive parameter depends on non-parameter local")); }
    if j_unsafe || j_us.len() != j_lp_len { return Result::Err(err_lbl(label, "non-positive occurrence of inductive type")); }
    let idx = match find_aux(env, nx, j_nid, j_us.as_slice(), &args[0usize..j_np]) {
        Option::Some(i) => i,
        Option::None => add_aux(env, label, nx, j_nid, j_us.as_slice(), &args[0usize..j_np])?,
    };
    let aux_c = env.exprs.mk_const(&env.lvls, nx.blk_names[idx], clone_u32s(nx.lvls.as_slice()));
    let mut r = env.exprs.mk_app_n(aux_c, nx.params.as_slice());
    for i in j_np..args.len() { r = env.exprs.mk_app(r, args[i]); }
    Result::Ok(Option::Some(r))
}

/// Lean's `replace_all_nested`: outermost occurrences first, left to right.
fn replace_nested(env: &mut KernelEnv, label: &str, nx: &mut NestedElim, e: u32) -> Result<u32, String> with Alloc + div {
    if let Option::Some(r) = nx.memo.get(&e) { return Result::Ok(*r); }
    let r = match replace_if_nested(env, label, nx, e)? {
        Option::Some(r) => r,
        Option::None => {
            let (mut tag, mut nm, mut a, mut b, mut c, mut flag, mut bi) = (0u8, 0u32, 0u32, 0u32, 0u32, false, 0u8);
            match &env.exprs.nodes[e as usize] {
                ExprNode::App(f, x) => { tag = 1u8; a = *f; b = *x; }
                ExprNode::Lam(n, t, body, i) => { tag = 2u8; nm = *n; a = *t; b = *body; bi = *i; }
                ExprNode::ForallE(n, t, body, i) => { tag = 3u8; nm = *n; a = *t; b = *body; bi = *i; }
                ExprNode::LetE(n, t, v, body, nd) => { tag = 4u8; nm = *n; a = *t; b = *v; c = *body; flag = *nd; }
                ExprNode::MData(inner) => { tag = 5u8; a = *inner; }
                ExprNode::Proj(tn, i, x) => { tag = 6u8; nm = *tn; b = *i; a = *x; }
                _ => {}
            }
            if tag == 0u8 { e }
            else if tag == 1u8 {
                let (x, y) = (replace_nested(env, label, nx, a)?, replace_nested(env, label, nx, b)?);
                if x == a && y == b { e } else { env.exprs.mk_app(x, y) }
            } else if tag == 2u8 || tag == 3u8 {
                let (x, y) = (replace_nested(env, label, nx, a)?, replace_nested(env, label, nx, b)?);
                if x == a && y == b { e }
                else if tag == 2u8 { env.exprs.mk_lam(nm, x, y, bi) }
                else { env.exprs.mk_forall(nm, x, y, bi) }
            } else if tag == 4u8 {
                let (x, y) = (replace_nested(env, label, nx, a)?, replace_nested(env, label, nx, b)?);
                let z = replace_nested(env, label, nx, c)?;
                if x == a && y == b && z == c { e } else { env.exprs.mk_let(nm, x, y, z, flag) }
            } else {
                let x = replace_nested(env, label, nx, a)?;
                if x == a { e } else if tag == 5u8 { env.exprs.mk_mdata(x) } else { env.exprs.mk_proj(nm, b, x) }
            }
        }
    };
    let _ = nx.memo.insert(e, r);
    Result::Ok(r)
}

/// Lean's `check_positivity` over the expanded block, where no nesting remains: the field type is
/// reduced at every binder, and what mentions the block must be one of its types applied to the
/// parameters.
fn analyze_field_positivity(
    env: &mut KernelEnv, label: &str, nx: &NestedElim, field_ty: u32,
) -> Result<(bool, usize, usize), String> with Alloc + div {
    let mark = env.lctx.len();
    let (mut cur, mut depth): (u32, usize) = (field_ty, 0usize);
    loop {
        let w = match env.whnf(cur) { Result::Ok(w) => env.exprs.strip_mdata(w), Result::Err(e) => { env.pop_locals_to(mark); return Result::Err(e); } };
        if !expr_mentions_any(&env.exprs, w, nx.blk_names.as_slice()) { env.pop_locals_to(mark); return Result::Ok((false, 0usize, 0usize)); }
        cur = w;
        let (dom, body) = match written_forall(env, w) { Option::Some((_, d, b, _)) => (d, b), Option::None => break };
        if expr_mentions_any(&env.exprs, dom, nx.blk_names.as_slice()) {
            env.pop_locals_to(mark);
            return Result::Err(err_lbl(label, "non-positive occurrence of inductive type"));
        }
        let fv = env.push_local(dom, Option::None);
        cur = env.exprs.instantiate1(&env.lvls, body, fv);
        depth += 1usize;
    }
    let (head, args) = env.exprs.get_app_fn_args(cur);
    let (head_nid, head_us) = match &env.exprs.nodes[head as usize] {
        ExprNode::Const(nid, us) => (*nid, us.clone()),
        _ => { env.pop_locals_to(mark); return Result::Err(err_lbl(label, "non-positive occurrence of inductive type")); }
    };
    let r = match find_index_u32(nx.blk_names.as_slice(), head_nid) {
        Option::Some(r) => r,
        Option::None => { env.pop_locals_to(mark); return Result::Err(err_lbl(label, "non-positive occurrence of inductive type")); }
    };
    let num_params = nx.params.len();
    if !levels_eq(&mut env.lvls, head_us.as_slice(), nx.lvls.as_slice())
        || args.len() != num_params + (nx.eff_types[r].num_indices as usize)
    { env.pop_locals_to(mark); return Result::Err(err_lbl(label, "invalid recursive occurrence")); }
    for p in 0usize..num_params {
        let eq = match env.is_def_eq(args[p], nx.params[p]) { Result::Ok(b) => b, Result::Err(e) => { env.pop_locals_to(mark); return Result::Err(e); } };
        if !eq { env.pop_locals_to(mark); return Result::Err(err_lbl(label, "non-uniform parameter in recursive occurrence")); }
    }
    for i in num_params..args.len() {
        if expr_mentions_any(&env.exprs, args[i], nx.blk_names.as_slice()) {
            env.pop_locals_to(mark); return Result::Err(err_lbl(label, "non-positive occurrence of inductive type in index"));
        }
    }
    env.pop_locals_to(mark);
    Result::Ok((true, r, depth))
}

fn check_eff_ctor(
    env: &mut KernelEnv, label: &str, result_lvl: u32, nx: &mut NestedElim, ctor_idx: usize,
    is_rec_out: &mut bool, is_refl_out: &mut bool,
) -> Result<(), String> with Alloc + div {
    let mark = env.lctx.len();
    let (owner_eff, ctor_name, mut cur) = (nx.eff_ctors[ctor_idx].owner_eff, nx.eff_ctors[ctor_idx].ctor_name, nx.eff_ctors[ctor_idx].checked_body);
    let (mut field_fvar_ids, mut fields): (Vec<u32>, Vec<FieldRecInfo>) = (Vec::new(), Vec::new());
    loop {
        match written_forall(env, cur) {
            Option::Some((_, dom, body, _)) => {
                let dom_ty = match env.infer_type(dom, false) { Result::Ok(t) => t, Result::Err(e) => { env.pop_locals_to(mark); return Result::Err(e); } };
                let dom_lvl = match env.ensure_sort(dom_ty) { Result::Ok(l) => l, Result::Err(e) => { env.pop_locals_to(mark); return Result::Err(e); } };
                if !env.lvls.is_zero(result_lvl) && !env.lvls.is_leq(dom_lvl, result_lvl) {
                    env.pop_locals_to(mark);
                    return Result::Err(err_lbl_name(env, label, "invalid universe level in constructor `", ctor_name, "`"));
                }
                let (f_is_rec, f_target, f_depth) = match analyze_field_positivity(env, label, nx, dom) {
                    Result::Ok(v) => v, Result::Err(e) => { env.pop_locals_to(mark); return Result::Err(e); }
                };
                // Lean reads `isRec` and `isReflexive` off the field type as declared, before any reduction.
                if expr_mentions_any(&env.exprs, dom, nx.blk_names.as_slice()) {
                    *is_rec_out = true;
                    if let ExprNode::ForallE(_, _, _, _) = &env.exprs.nodes[env.exprs.strip_mdata(dom) as usize] { *is_refl_out = true; }
                }
                let fid = env.next_fvar; let fv = env.push_local(dom, Option::None);
                field_fvar_ids.push(fid);
                fields.push(FieldRecInfo { is_rec: f_is_rec, target_eff: f_target, rec_depth: f_depth, is_prop: env.lvls.is_zero(dom_lvl), is_ret_index: false });
                cur = env.exprs.instantiate1(&env.lvls, body, fv);
            }
            Option::None => break,
        }
    }
    // A constructor must return its applied inductive as written.
    let (ret_fn, ret_args) = env.exprs.get_app_fn_args(env.exprs.strip_mdata(cur));
    let (ret_nid, ret_us) = match &env.exprs.nodes[ret_fn as usize] {
        ExprNode::Const(nid, us) => (*nid, us.clone()),
        _ => { env.pop_locals_to(mark); return Result::Err(err_lbl_name(env, label, "invalid return type for constructor `", ctor_name, "`")); }
    };
    let num_params = nx.params.len();
    if ret_nid != nx.blk_names[owner_eff] || !levels_eq(&mut env.lvls, ret_us.as_slice(), nx.lvls.as_slice())
        || ret_args.len() != num_params + (nx.eff_types[owner_eff].num_indices as usize)
    {
        env.pop_locals_to(mark);
        return Result::Err(err_lbl_name(env, label, "invalid return type for constructor `", ctor_name, "`"));
    }
    for p in 0usize..num_params {
        let eq = match env.is_def_eq(ret_args[p], nx.params[p]) { Result::Ok(b) => b, Result::Err(e) => { env.pop_locals_to(mark); return Result::Err(e); } };
        if !eq { env.pop_locals_to(mark); return Result::Err(err_lbl_name(env, label, "constructor return parameter mismatch in `", ctor_name, "`")); }
    }
    for idx_i in num_params..ret_args.len() {
        let idx_arg = env.exprs.strip_mdata(ret_args[idx_i]);
        if expr_mentions_any(&env.exprs, idx_arg, nx.blk_names.as_slice()) {
            env.pop_locals_to(mark);
            return Result::Err(err_lbl_name(env, label, "inductive type occurs in constructor return index of `", ctor_name, "`"));
        }
        if let ExprNode::FVar(fid) = &env.exprs.nodes[idx_arg as usize] {
            for fi in 0usize..field_fvar_ids.len() { if *fid == field_fvar_ids[fi] { fields[fi].is_ret_index = true; } }
        }
    }
    env.pop_locals_to(mark);
    nx.eff_ctors[ctor_idx].nfields = u32::truncate(fields.len());
    nx.eff_ctors[ctor_idx].fields = fields;
    Result::Ok(())
}

// ---- Section 5: Recursor Derivation & Main Entrypoint (`check_and_add_inductive_block`) -------------

fn compute_large_elim_and_k(env: &KernelEnv, result_lvl: u32, eff_types: &[EffType], eff_ctors: &[EffCtor]) -> (bool, bool) {
    // Never zero, not merely "not always zero": a `Sort u` result is a proposition at u = 0.
    if env.lvls.is_nonzero(result_lvl) { return (true, false); }
    if eff_types.len() != 1usize { return (false, false); }
    if eff_ctors.is_empty() { return (true, false); }
    if eff_ctors.len() != 1usize { return (false, false); }
    let c = &eff_ctors[0usize];
    // K-like reduction only for a type that is a proposition at every level.
    if c.nfields == 0u32 { return (true, env.lvls.is_zero(result_lvl)); }
    for i in 0usize..c.fields.len() { if !c.fields[i].is_prop && !c.fields[i].is_ret_index { return (false, false); } }
    (true, false)
}

fn peel_n_foralls(env: &mut KernelEnv, start: u32, n: usize) -> Result<(Vec<BindEntry>, Vec<u32>, u32), String> with Alloc + div {
    let (mut cur, mut binds, mut fvars): (u32, Vec<BindEntry>, Vec<u32>) = (start, Vec::with_capacity(n), Vec::with_capacity(n));
    for _ in 0usize..n {
        match try_peel_forall(env, cur)? {
            Option::Some((nm, dom_decl, body, bi)) => {
                let dom = consume_type_annotations(env, dom_decl)?;
                let fid = env.next_fvar; let fv = env.push_local(dom, Option::None);
                binds.push(BindEntry { name: nm, ty: dom, bi, fvar: fv, fvar_id: fid }); fvars.push(fv);
                cur = env.exprs.instantiate1(&env.lvls, body, fv);
            }
            Option::None => return Result::Err(String::from_str("malformed telescope")),
        }
    }
    Result::Ok((binds, fvars, cur))
}

fn extract_tail_indices(env: &mut KernelEnv, tail: u32, skip_params: usize, force_whnf: bool) -> Result<Vec<u32>, String> with Alloc + div {
    let mut e = env.exprs.strip_mdata(tail);
    let (mut fn_e, mut args) = env.exprs.get_app_fn_args(e);
    let is_const = match &env.exprs.nodes[fn_e as usize] { ExprNode::Const(_, _) => true, _ => false };
    if force_whnf || !is_const {
        e = env.exprs.strip_mdata(env.whnf(e)?);
        let pair = env.exprs.get_app_fn_args(e); fn_e = pair.0; args = pair.1;
    }
    let _ = fn_e;
    let mut indices: Vec<u32> = Vec::new();
    for i in skip_params..args.len() { indices.push(args[i]); }
    Result::Ok(indices)
}

fn derive_recursors(
    env: &mut KernelEnv, all_type_names: &[u32], ind_lparams: &[u32], result_lvl: u32,
    param_binds: &[BindEntry], eff_types: &[EffType], eff_ctors: &[EffCtor],
) -> Result<Vec<RecursorVal>, String> with Alloc + div {
    let (large_elim, is_k) = compute_large_elim_and_k(env, result_lvl, eff_types, eff_ctors);
    let mut rec_lparams: Vec<u32> = Vec::with_capacity(ind_lparams.len() + 1usize);
    let motive_lvl = if large_elim { let u = fresh_u_name(env, ind_lparams); rec_lparams.push(u); env.lvls.mk_param(u) } else { LVL_ZERO };
    rec_lparams.extend_from_slice(ind_lparams);
    let mut rec_lvl_exprs: Vec<u32> = Vec::with_capacity(rec_lparams.len());
    for i in 0usize..rec_lparams.len() { rec_lvl_exprs.push(env.lvls.mk_param(rec_lparams[i])); }

    let (nm_motive, nm_t, nm_minor, nm_ih) = (
        env.names.mk_path1("motive"), env.names.mk_path1("t"), env.names.mk_path1("minor"), env.names.mk_path1("ih"),
    );
    let sort_motive = env.exprs.mk_sort(&env.lvls, motive_lvl);

    // 6a: Push motive binders (`lctx` currently holds `param_binds`).
    let pref_cap = param_binds.len() + eff_types.len() + eff_ctors.len();
    let (mut prefix_binds, mut prefix_fvars): (Vec<BindEntry>, Vec<u32>) = (Vec::with_capacity(pref_cap), Vec::with_capacity(pref_cap));
    for i in 0usize..param_binds.len() { prefix_binds.push(param_binds[i]); prefix_fvars.push(param_binds[i].fvar); }
    let mut motive_fvars: Vec<u32> = Vec::with_capacity(eff_types.len());
    for e in 0usize..eff_types.len() {
        let mark_m = env.lctx.len();
        let (mut m_binds, _) = match peel_index_telescope(env, eff_types[e].index_tel) {
            Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_m); return Result::Err(err); }
        };
        let mut idx_fvs: Vec<u32> = Vec::with_capacity(m_binds.len());
        for i in 0usize..m_binds.len() { idx_fvs.push(m_binds[i].fvar); }
        let major_ty = env.exprs.mk_app_n(eff_types[e].ind_head_applied, idx_fvs.as_slice());
        let mfid = env.next_fvar; let mfv = env.push_local(major_ty, Option::None);
        m_binds.push(BindEntry { name: nm_t, ty: major_ty, bi: BI_DEFAULT, fvar: mfv, fvar_id: mfid });
        let motive_ty = mk_binder_telescope(&mut env.exprs, &env.lvls, m_binds.as_slice(), sort_motive, true);
        env.pop_locals_to(mark_m);
        let fid = env.next_fvar; let fv = env.push_local(motive_ty, Option::None);
        prefix_binds.push(BindEntry { name: nm_motive, ty: motive_ty, bi: BI_IMPLICIT, fvar: fv, fvar_id: fid });
        prefix_fvars.push(fv); motive_fvars.push(fv);
    }

    // 6b: Push minor premise binders.
    let mut minor_fvars: Vec<u32> = Vec::with_capacity(eff_ctors.len());
    for ci in 0usize..eff_ctors.len() {
        let mark_c = env.lctx.len();
        let owner = eff_ctors[ci].owner_eff;
        let skip_p = if eff_types[owner].is_nested { eff_types[owner].j_params.len() } else { param_binds.len() };
        let (mut f_binds, f_fvars, tail) = match peel_n_foralls(env, eff_ctors[ci].ctor_body_ty, eff_ctors[ci].nfields as usize) {
            Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_c); return Result::Err(err); }
        };
        let ret_indices = match extract_tail_indices(env, tail, skip_p, false) {
            Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_c); return Result::Err(err); }
        };
        let mut ih_tys: Vec<u32> = Vec::new();
        for fi in 0usize..eff_ctors[ci].fields.len() {
            let finfo = eff_ctors[ci].fields[fi];
            if !finfo.is_rec { continue; }
            let te = finfo.target_eff;
            let t_skip = if eff_types[te].is_nested { eff_types[te].j_params.len() } else { param_binds.len() };
            let mark_r = env.lctx.len();
            let (r_binds, r_fvars, r_tail) = match peel_n_foralls(env, f_binds[fi].ty, finfo.rec_depth) {
                Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_c); return Result::Err(err); }
            };
            let t_indices = match extract_tail_indices(env, r_tail, t_skip, true) {
                Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_c); return Result::Err(err); }
            };
            let ih_body = env.exprs.mk_app(env.exprs.mk_app_n(motive_fvars[te], t_indices.as_slice()), env.exprs.mk_app_n(f_fvars[fi], r_fvars.as_slice()));
            ih_tys.push(mk_binder_telescope(&mut env.exprs, &env.lvls, r_binds.as_slice(), ih_body, true));
            env.pop_locals_to(mark_r);
        }
        for i in 0usize..ih_tys.len() {
            let fid = env.next_fvar; let fv = env.push_local(ih_tys[i], Option::None);
            f_binds.push(BindEntry { name: nm_ih, ty: ih_tys[i], bi: BI_DEFAULT, fvar: fv, fvar_id: fid });
        }
        let ctor_val = env.exprs.mk_app_n(eff_ctors[ci].ctor_head_applied, f_fvars.as_slice());
        let m_ret = env.exprs.mk_app(env.exprs.mk_app_n(motive_fvars[owner], ret_indices.as_slice()), ctor_val);
        let minor_ty = mk_binder_telescope(&mut env.exprs, &env.lvls, f_binds.as_slice(), m_ret, true);
        env.pop_locals_to(mark_c);
        let fid = env.next_fvar; let fv = env.push_local(minor_ty, Option::None);
        prefix_binds.push(BindEntry { name: nm_minor, ty: minor_ty, bi: BI_DEFAULT, fvar: fv, fvar_id: fid });
        prefix_fvars.push(fv); minor_fvars.push(fv);
    }

    // 6c: Build full `RecursorVal` (type + reduction rules) for each `eff_types[e]`.
    let mut out_recs: Vec<RecursorVal> = Vec::with_capacity(eff_types.len());
    for e in 0usize..eff_types.len() {
        let mark_t = env.lctx.len();
        let (idx_binds, _) = match peel_index_telescope(env, eff_types[e].index_tel) {
            Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_t); return Result::Err(err); }
        };
        let mut idx_fvs: Vec<u32> = Vec::with_capacity(idx_binds.len());
        for i in 0usize..idx_binds.len() { idx_fvs.push(idx_binds[i].fvar); }
        let major_ty = env.exprs.mk_app_n(eff_types[e].ind_head_applied, idx_fvs.as_slice());
        let mfid = env.next_fvar; let mfv = env.push_local(major_ty, Option::None);
        let ret = env.exprs.mk_app(env.exprs.mk_app_n(motive_fvars[e], idx_fvs.as_slice()), mfv);
        let mut full_binds: Vec<BindEntry> = Vec::with_capacity(prefix_binds.len() + idx_binds.len() + 1usize);
        full_binds.extend_from_slice(prefix_binds.as_slice());
        full_binds.extend_from_slice(idx_binds.as_slice());
        full_binds.push(BindEntry { name: nm_t, ty: major_ty, bi: BI_DEFAULT, fvar: mfv, fvar_id: mfid });
        let rec_ty = mk_binder_telescope(&mut env.exprs, &env.lvls, full_binds.as_slice(), ret, true);
        env.pop_locals_to(mark_t);

        let mut rules: Vec<RecursorRule> = Vec::new();
        for ci in 0usize..eff_ctors.len() {
            if eff_ctors[ci].owner_eff != e { continue; }
            let mark_ru = env.lctx.len();
            let (f_binds, f_fvars, _) = match peel_n_foralls(env, eff_ctors[ci].ctor_body_ty, eff_ctors[ci].nfields as usize) {
                Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_ru); return Result::Err(err); }
            };
            let mut rhs_body = env.exprs.mk_app_n(minor_fvars[ci], f_fvars.as_slice());
            for fi in 0usize..eff_ctors[ci].fields.len() {
                let finfo = eff_ctors[ci].fields[fi];
                if !finfo.is_rec { continue; }
                let te = finfo.target_eff;
                let t_skip = if eff_types[te].is_nested { eff_types[te].j_params.len() } else { param_binds.len() };
                let mark_r = env.lctx.len();
                let (r_binds, r_fvars, r_tail) = match peel_n_foralls(env, f_binds[fi].ty, finfo.rec_depth) {
                    Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_ru); return Result::Err(err); }
                };
                let t_indices = match extract_tail_indices(env, r_tail, t_skip, true) {
                    Result::Ok(v) => v, Result::Err(err) => { env.pop_locals_to(mark_ru); return Result::Err(err); }
                };
                let rec_c = env.exprs.mk_const(&env.lvls, eff_types[te].rec_name, clone_u32s(rec_lvl_exprs.as_slice()));
                let r2 = env.exprs.mk_app_n(env.exprs.mk_app_n(rec_c, prefix_fvars.as_slice()), t_indices.as_slice());
                let call = env.exprs.mk_app(r2, env.exprs.mk_app_n(f_fvars[fi], r_fvars.as_slice()));
                let rec_val = mk_binder_telescope(&mut env.exprs, &env.lvls, r_binds.as_slice(), call, false);
                env.pop_locals_to(mark_r);
                rhs_body = env.exprs.mk_app(rhs_body, rec_val);
            }
            let mut lam_binds: Vec<BindEntry> = Vec::with_capacity(prefix_binds.len() + f_binds.len());
            lam_binds.extend_from_slice(prefix_binds.as_slice());
            lam_binds.extend_from_slice(f_binds.as_slice());
            let rhs = mk_binder_telescope(&mut env.exprs, &env.lvls, lam_binds.as_slice(), rhs_body, false);
            env.pop_locals_to(mark_ru);
            rules.push(RecursorRule { ctor: eff_ctors[ci].ctor_name, nfields: eff_ctors[ci].nfields, rhs });
        }
        out_recs.push(RecursorVal {
            name: eff_types[e].rec_name, level_params: clone_u32s(rec_lparams.as_slice()), ty: rec_ty,
            all: clone_u32s(all_type_names), num_params: u32::truncate(param_binds.len()),
            num_indices: eff_types[e].num_indices, num_motives: u32::truncate(eff_types.len()),
            num_minors: u32::truncate(eff_ctors.len()), rules, k: is_k, is_unsafe: false,
        });
    }
    Result::Ok(out_recs)
}

fn check_inductive_inner(
    env: &mut KernelEnv, label: &str, all_type_names: &[u32], block_names: &[u32],
    types: &[InductiveVal], ctors: &[ConstructorVal], temps: &mut Vec<u32>,
) -> Result<DerivedIndBlock, String> with Alloc + div {
    let (first, num_params) = (&types[0usize], types[0usize].num_params as usize);
    env.reset_tc_state(first.level_params.as_slice());
    let mut ind_param_lvls: Vec<u32> = Vec::with_capacity(first.level_params.len());
    for i in 0usize..first.level_params.len() { ind_param_lvls.push(env.lvls.mk_param(first.level_params[i])); }

    let (mut param_binds, mut param_fvars): (Vec<BindEntry>, Vec<u32>) = (Vec::with_capacity(num_params), Vec::with_capacity(num_params));
    let (mut index_tels, mut num_indices_v): (Vec<u32>, Vec<u32>) = (Vec::with_capacity(types.len()), Vec::with_capacity(types.len()));
    let mut result_lvl: u32 = LVL_ZERO;

    for ti in 0usize..types.len() {
        let t_ty = types[ti].ty;
        if !is_closed_expr(&env.exprs, t_ty) { return Result::Err(err_lbl_name(env, label, "inductive type `", types[ti].name, "` is not closed")); }
        if env.lctx.len() > 0usize { env.pop_locals_to(0usize); }
        let s = env.infer_type(t_ty, true)?; let _ = env.ensure_sort(s)?;
        for p in 0usize..param_binds.len() { let _ = env.push_local(param_binds[p].ty, Option::None); }
        let mut cur = t_ty;
        for p in 0usize..num_params {
            // Lean reads the first type's parameters as written, and reduces to the others'.
            let binder = if ti == 0usize { written_forall(env, cur) } else { try_peel_forall(env, cur)? };
            let (nm, dom, body, bi) = match binder {
                Option::Some(v) => v,
                Option::None => return Result::Err(err_lbl_name(env, label, "inductive `", types[ti].name, "` has fewer binders than numParams")),
            };
            if ti == 0usize {
                // Lean keeps the declared parameter type (abbreviations included), minus annotations.
                let dom_a = consume_type_annotations(env, dom)?;
                let fid = env.next_fvar; let fv = env.push_local(dom_a, Option::None);
                param_binds.push(BindEntry { name: nm, ty: dom_a, bi, fvar: fv, fvar_id: fid });
                param_fvars.push(fv); cur = env.exprs.instantiate1(&env.lvls, body, fv);
            } else {
                if !env.is_def_eq(dom, param_binds[p].ty)? { return Result::Err(err_lbl_name(env, label, "inductive parameter mismatch on `", types[ti].name, "`")); }
                cur = env.exprs.instantiate1(&env.lvls, body, param_fvars[p]);
            }
        }
        let mark_i = env.lctx.len();
        let (idx_binds, lvl) = peel_index_telescope(env, cur)?;
        let ni = u32::truncate(idx_binds.len());
        env.pop_locals_to(mark_i);
        if ti == 0usize { result_lvl = lvl; }
        else if !env.lvls.is_eq(lvl, result_lvl) { return Result::Err(err_lbl(label, "mutually inductive types must live in the same universe")); }
        index_tels.push(cur); num_indices_v.push(ni);
    }

    let mut nx = NestedElim {
        eff_types: Vec::with_capacity(types.len()), eff_ctors: Vec::with_capacity(ctors.len()),
        blk_names: clone_u32s(all_type_names), lvls: clone_u32s(ind_param_lvls.as_slice()),
        params: clone_u32s(param_fvars.as_slice()), memo: HashMap::new(), next_aux: 1u64,
        first_name: first.name, num_outer: types.len(),
    };
    for ti in 0usize..types.len() {
        let ind_c = env.exprs.mk_const(&env.lvls, types[ti].name, clone_u32s(ind_param_lvls.as_slice()));
        let ind_head_applied = env.exprs.mk_app_n(ind_c, param_fvars.as_slice());
        let rec_name = env.names.mk_str(types[ti].name, "rec");
        nx.eff_types.push(EffType {
            is_nested: false, orig_ind_name: types[ti].name, j_lvls: Vec::new(), j_params: Vec::new(),
            ind_head_applied, index_tel: index_tels[ti], num_indices: num_indices_v[ti], rec_name, aux_name: types[ti].name,
        });
    }
    let mut ctor_cursor = 0usize;
    for ti in 0usize..types.len() {
        for _ in 0usize..types[ti].ctors.len() {
            let k = &ctors[ctor_cursor]; ctor_cursor += 1usize;
            if !is_closed_expr(&env.exprs, k.ty) { return Result::Err(err_lbl_name(env, label, "constructor `", k.name, "` type is not closed")); }
            let mut cur = k.ty;
            for p in 0usize..num_params {
                let body = match written_forall(env, cur) {
                    Option::Some((_, _, b, _)) => b,
                    Option::None => return Result::Err(err_lbl_name(env, label, "constructor `", k.name, "` has fewer binders than numParams")),
                };
                cur = env.exprs.instantiate1(&env.lvls, body, param_fvars[p]);
            }
            let c_head = env.exprs.mk_const(&env.lvls, k.name, clone_u32s(ind_param_lvls.as_slice()));
            let ctor_head_applied = env.exprs.mk_app_n(c_head, param_fvars.as_slice());
            nx.eff_ctors.push(EffCtor {
                ctor_name: k.name, owner_eff: ti, ctor_head_applied, ctor_body_ty: cur, nfields: 0u32, fields: Vec::new(),
                checked_body: cur, checked_name: k.name,
            });
        }
    }
    // Replace the nested occurrences as written, before anything reduces them away. The auxiliary
    // constructors this adds are replaced in turn.
    let mut ri = 0usize;
    loop {
        if ri >= nx.eff_ctors.len() { break; }
        let body = nx.eff_ctors[ri].ctor_body_ty;
        let replaced = replace_nested(env, label, &mut nx, body)?;
        nx.eff_ctors[ri].checked_body = replaced;
        ri += 1usize;
    }

    // Lean checks every type of the expanded block before it declares any of them.
    for ti in types.len()..nx.eff_types.len() {
        env.pop_locals_to(0usize);
        let (aux_name, tel) = (nx.eff_types[ti].aux_name, nx.eff_types[ti].index_tel);
        let aux_rec = env.names.mk_str(aux_name, "rec");
        if env.has_decl(aux_rec) || slice_contains_u32(block_names, aux_name) || slice_contains_u32(block_names, aux_rec) {
            return Result::Err(err_lbl_name(env, label, "alreadyDeclared `", aux_rec, "`"));
        }
        let aux_ty = mk_binder_telescope(&mut env.exprs, &env.lvls, param_binds.as_slice(), tel, true);
        let s = env.infer_type(aux_ty, true)?; let _ = env.ensure_sort(s)?;
        for p in 0usize..param_binds.len() { let _ = env.push_local(param_binds[p].ty, Option::None); }
        let (idx_binds, lvl) = peel_index_telescope(env, tel)?;
        nx.eff_types[ti].num_indices = u32::truncate(idx_binds.len());
        if !env.lvls.is_eq(lvl, result_lvl) { return Result::Err(err_lbl(label, "mutually inductive types must live in the same universe")); }
    }
    for i in 0usize..nx.eff_ctors.len() {
        if !nx.eff_types[nx.eff_ctors[i].owner_eff].is_nested { continue; }
        let cn = nx.eff_ctors[i].checked_name;
        let mut taken = env.has_decl(cn) || slice_contains_u32(block_names, cn);
        for j in 0usize..i { if nx.eff_ctors[j].checked_name == cn { taken = true; } }
        if taken { return Result::Err(err_lbl_name(env, label, "alreadyDeclared `", cn, "`")); }
    }

    for ti in 0usize..types.len() {
        let t = &types[ti];
        let _ = env.decls.insert(t.name, ConstantInfo::Induct(InductiveVal {
            name: t.name, level_params: t.level_params.clone(), ty: t.ty, num_params: first.num_params,
            num_indices: num_indices_v[ti], all: t.all.clone(), ctors: t.ctors.clone(), num_nested: 0u32,
            is_rec: false, is_unsafe: false, is_reflexive: false,
        }));
    }

    // As Lean, check the constructors as written before any auxiliary type exists.
    for ki in 0usize..ctors.len() {
        let k = &ctors[ki];
        env.pop_locals_to(0usize);
        let ks = env.infer_type(k.ty, true)?; let _ = env.ensure_sort(ks)?;
        for p in 0usize..param_binds.len() { let _ = env.push_local(param_binds[p].ty, Option::None); }
        let mut cur = k.ty;
        for p in 0usize..num_params {
            let (dom, body) = match written_forall(env, cur) {
                Option::Some((_, d, b, _)) => (d, b),
                Option::None => return Result::Err(err_lbl_name(env, label, "constructor `", k.name, "` has fewer binders than numParams")),
            };
            if !env.is_def_eq(dom, param_binds[p].ty)? { return Result::Err(err_lbl_name(env, label, "constructor parameter mismatch in `", k.name, "`")); }
            // No parameter domain can apply a declared type to all the parameters.
            if expr_mentions_any(&env.exprs, dom, all_type_names) { return Result::Err(err_lbl_name(env, label, "invalid occurrence of a declared type in `", k.name, "`")); }
            cur = env.exprs.instantiate1(&env.lvls, body, param_fvars[p]);
        }
        if !occurrences_applied(env, cur, all_type_names, ind_param_lvls.as_slice(), param_fvars.as_slice()) {
            return Result::Err(err_lbl_name(env, label, "invalid occurrence of a declared type in `", k.name, "`"));
        }
    }

    for ti in types.len()..nx.eff_types.len() {
        let (aux_name, num_indices, tel) = (nx.eff_types[ti].aux_name, nx.eff_types[ti].num_indices, nx.eff_types[ti].index_tel);
        let mut cs: Vec<u32> = Vec::new();
        for i in 0usize..nx.eff_ctors.len() { if nx.eff_ctors[i].owner_eff == ti { cs.push(nx.eff_ctors[i].checked_name); } }
        temps.push(aux_name);
        let aux_ty = mk_binder_telescope(&mut env.exprs, &env.lvls, param_binds.as_slice(), tel, true);
        let _ = env.decls.insert(aux_name, ConstantInfo::Induct(InductiveVal {
            name: aux_name, level_params: first.level_params.clone(), ty: aux_ty, num_params: first.num_params,
            num_indices, all: clone_u32s(nx.blk_names.as_slice()), ctors: cs, num_nested: 0u32, is_rec: false,
            is_unsafe: false, is_reflexive: false,
        }));
    }

    let (mut is_rec, mut is_reflexive, mut ci) = (false, false, 0usize);
    loop {
        if ci >= nx.eff_ctors.len() { break; }
        env.pop_locals_to(0usize);
        // Lean type-checks each constructor of the expanded block, the replaced ones included.
        let (body, checked) = (nx.eff_ctors[ci].ctor_body_ty, nx.eff_ctors[ci].checked_body);
        if checked != body || nx.eff_types[nx.eff_ctors[ci].owner_eff].is_nested {
            let full = mk_binder_telescope(&mut env.exprs, &env.lvls, param_binds.as_slice(), checked, true);
            let fs = env.infer_type(full, true)?; let _ = env.ensure_sort(fs)?;
        }
        for p in 0usize..param_binds.len() { let _ = env.push_local(param_binds[p].ty, Option::None); }
        check_eff_ctor(env, label, result_lvl, &mut nx, ci, &mut is_rec, &mut is_reflexive)?;
        ci += 1usize;
    }
    env.pop_locals_to(0usize);
    for p in 0usize..param_binds.len() { let _ = env.push_local(param_binds[p].ty, Option::None); }
    let num_nested = u32::truncate(nx.eff_types.len() - types.len());
    let rec_vals = derive_recursors(
        env, all_type_names, first.level_params.as_slice(), result_lvl,
        param_binds.as_slice(), nx.eff_types.as_slice(), nx.eff_ctors.as_slice(),
    )?;
    let (mut ind_vals, mut ctor_vals): (Vec<InductiveVal>, Vec<ConstructorVal>) = (Vec::with_capacity(types.len()), Vec::with_capacity(ctors.len()));
    for ti in 0usize..types.len() {
        ind_vals.push(InductiveVal {
            name: types[ti].name, level_params: types[ti].level_params.clone(), ty: types[ti].ty,
            num_params: first.num_params, num_indices: num_indices_v[ti], all: types[ti].all.clone(),
            ctors: types[ti].ctors.clone(), num_nested, is_rec, is_unsafe: false, is_reflexive,
        });
    }
    for ki in 0usize..ctors.len() {
        let k = &ctors[ki];
        ctor_vals.push(ConstructorVal {
            name: k.name, level_params: k.level_params.clone(), ty: k.ty, induct: k.induct,
            cidx: k.cidx, num_params: k.num_params, num_fields: nx.eff_ctors[ki].nfields, is_unsafe: false,
        });
    }
    Result::Ok(DerivedIndBlock { ind_vals, ctor_vals, rec_vals, num_nested })
}

/// Validates an exported inductive block, independently derives its `InductiveVal`, `ConstructorVal`,
/// and `RecursorVal` definitions (including nested auxiliary recursors), checks exact parity, and
/// inserts all derived declarations into `env.decls`. Returns `Ok(all_block_names)`.
pub fn check_and_add_inductive_block(
    env: &mut KernelEnv, label: &str, is_base: bool,
    types: &[InductiveVal], ctors: &[ConstructorVal], recs: &[RecursorVal],
) -> Result<Vec<u32>, String> with Alloc + div {
    if types.is_empty() { return Result::Err(err_lbl(label, "inductive block with empty `types`")); }
    let first = &types[0usize];
    let mut any_unsafe = false;
    for i in 0usize..types.len() { if types[i].is_unsafe { any_unsafe = true; break; } }
    for i in 0usize..ctors.len() { if ctors[i].is_unsafe { any_unsafe = true; break; } }
    for i in 0usize..recs.len() { if recs[i].is_unsafe { any_unsafe = true; break; } }
    if any_unsafe {
        let mut msg = err_lbl_name(env, label, "unsafe inductive block `", first.name, "` refused in ");
        msg.push_str(if is_base { "base" } else { "unit" });
        return Result::Err(msg);
    }

    let mut all_type_names: Vec<u32> = Vec::with_capacity(types.len());
    let mut all_block_names: Vec<u32> = Vec::with_capacity(types.len() + ctors.len() + recs.len());
    for i in 0usize..types.len() { all_type_names.push(types[i].name); all_block_names.push(types[i].name); }
    for i in 0usize..ctors.len() { all_block_names.push(ctors[i].name); }
    for i in 0usize..recs.len() { all_block_names.push(recs[i].name); }

    for i in 0usize..all_block_names.len() {
        if all_block_names[i] == NAME_ANON { return Result::Err(err_lbl(label, "anonymous constant name inside inductive block")); }
    }
    if !names_nodup(all_block_names.as_slice()) {
        return Result::Err(err_lbl_name(env, label, "duplicate constant name inside inductive block `", first.name, "`"));
    }
    for i in 0usize..all_block_names.len() {
        let bn = all_block_names[i];
        if !is_base && env.base_names.contains_key(&bn) {
            return Result::Err(err_lbl_name(env, label, "unit redeclares pinned base constant `", bn, "`"));
        }
        if env.has_decl(bn) { return Result::Err(err_lbl_name(env, label, "duplicate declaration `", bn, "`")); }
    }
    for i in 0usize..first.level_params.len() {
        if first.level_params[i] == NAME_ANON { return Result::Err(err_lbl(label, "anonymous universe parameter in inductive block")); }
    }
    if !names_nodup(first.level_params.as_slice()) {
        return Result::Err(err_lbl_name(env, label, "duplicate universe parameter in inductive `", first.name, "`"));
    }

    let mut ctor_cursor: usize = 0usize;
    for ti in 0usize..types.len() {
        let t = &types[ti];
        if !vec_eq_u32(t.all.as_slice(), all_type_names.as_slice())
            || !vec_eq_u32(t.level_params.as_slice(), first.level_params.as_slice())
            || t.num_params != first.num_params
        { return Result::Err(err_lbl_name(env, label, "inconsistent mutual inductive header on `", t.name, "`")); }
        for idx in 0usize..t.ctors.len() {
            if ctor_cursor >= ctors.len() { return Result::Err(err_lbl_name(env, label, "constructor count mismatch in `", t.name, "`")); }
            let k = &ctors[ctor_cursor]; ctor_cursor += 1usize;
            if k.name != t.ctors[idx] || k.induct != t.name || k.cidx != u32::truncate(idx)
                || !vec_eq_u32(k.level_params.as_slice(), first.level_params.as_slice()) || k.num_params != first.num_params
            { return Result::Err(err_lbl_name(env, label, "constructor `", k.name, "` header mismatch")); }
        }
    }
    if ctor_cursor != ctors.len() { return Result::Err(err_lbl_name(env, label, "extra unlisted constructors in `", first.name, "`")); }
    for i in 0usize..types.len() {
        if names_nested_aux(env, types[i].ty) { return Result::Err(err_lbl_name(env, label, "`", types[i].name, "` uses the reserved prefix `_nested`")); }
    }
    for i in 0usize..ctors.len() {
        if names_nested_aux(env, ctors[i].ty) { return Result::Err(err_lbl_name(env, label, "`", ctors[i].name, "` uses the reserved prefix `_nested`")); }
    }

    let mut temps: Vec<u32> = Vec::new();
    let derived_res = check_inductive_inner(env, label, all_type_names.as_slice(), all_block_names.as_slice(), types, ctors, &mut temps);
    for i in 0usize..temps.len() { env.forget_const(temps[i]); }
    let empty_lp: [u32; 0] = [];
    env.reset_tc_state(empty_lp.as_slice());
    let derived = match derived_res {
        Result::Ok(d) => d,
        Result::Err(err) => { for i in 0usize..all_type_names.len() { let _ = env.decls.remove(&all_type_names[i]); } return Result::Err(err); }
    };

    let mut cmp_err: Option<String> = Option::None;
    for i in 0usize..types.len() {
        if !ind_val_matches(env, &derived.ind_vals[i], &types[i]) {
            cmp_err = Option::Some(err_lbl_name(env, label, "inductive `", types[i].name, "` disagrees with kernel-derived InductiveVal")); break;
        }
    }
    if let Option::None = cmp_err {
        for i in 0usize..ctors.len() {
            if !ctor_val_matches(env, &derived.ctor_vals[i], &ctors[i]) {
                cmp_err = Option::Some(err_lbl_name(env, label, "constructor `", ctors[i].name, "` disagrees with kernel-derived ConstructorVal")); break;
            }
        }
    }
    if let Option::None = cmp_err {
        let mut expected_rec_names: Vec<u32> = Vec::with_capacity(types.len() + (derived.num_nested as usize));
        for i in 0usize..types.len() { expected_rec_names.push(env.names.mk_str(types[i].name, "rec")); }
        for j in 0usize..(derived.num_nested as usize) { expected_rec_names.push(mk_rec_aux_name(env, first.name, j + 1usize)); }
        if recs.len() != expected_rec_names.len() {
            let mut msg = err_lbl_name(env, label, "inductive `", first.name, "` recursor count mismatch (got ");
            push_u64_dec(&mut msg, recs.len() as u64); msg.push_str(", derived ");
            push_u64_dec(&mut msg, expected_rec_names.len() as u64); msg.push_str(")");
            cmp_err = Option::Some(msg);
        } else {
            for ei in 0usize..expected_rec_names.len() {
                let en = expected_rec_names[ei];
                let mut found = false;
                for ri in 0usize..recs.len() { if recs[ri].name == en { found = true; break; } }
                if !found { cmp_err = Option::Some(err_lbl_name(env, label, "inductive block missing kernel-derived recursor `", en, "`")); break; }
            }
        }
    }
    if let Option::None = cmp_err {
        for ri in 0usize..recs.len() {
            let er = &recs[ri];
            let mut d_idx: Option<usize> = Option::None;
            for di in 0usize..derived.rec_vals.len() { if derived.rec_vals[di].name == er.name { d_idx = Option::Some(di); break; } }
            match d_idx {
                Option::None => { cmp_err = Option::Some(err_lbl_name(env, label, "recursor `", er.name, "` not in kernel env")); break; }
                Option::Some(di) => if let Option::Some(why) = rec_val_mismatch_reason(env, first.level_params.as_slice(), &derived.rec_vals[di], er) {
                    let mut m = err_lbl_name(env, label, "recursor `", er.name, "` disagrees with kernel-derived RecursorVal (");
                    m.push_str(why.as_str()); m.push_str(")");
                    cmp_err = Option::Some(m); break;
                },
            }
        }
    }
    if let Option::Some(err) = cmp_err {
        for i in 0usize..all_type_names.len() { let _ = env.decls.remove(&all_type_names[i]); }
        return Result::Err(err);
    }

    let DerivedIndBlock { mut ind_vals, mut ctor_vals, mut rec_vals, num_nested: _ } = derived;
    while let Option::Some(iv) = ind_vals.pop() { let nm = iv.name; let _ = env.decls.insert(nm, ConstantInfo::Induct(iv)); }
    while let Option::Some(cv) = ctor_vals.pop() { let nm = cv.name; let _ = env.decls.insert(nm, ConstantInfo::Ctor(cv)); }
    while let Option::Some(mut rv) = rec_vals.pop() {
        let nm = rv.name;
        for ri in 0usize..recs.len() {
            if recs[ri].name == nm {
                let mut subst_lvls: Vec<u32> = Vec::with_capacity(recs[ri].level_params.len());
                for k in 0usize..recs[ri].level_params.len() { subst_lvls.push(env.lvls.mk_param(recs[ri].level_params[k])); }
                rv.ty = env.exprs.inst_level_params(&mut env.lvls, rv.ty, rv.level_params.as_slice(), subst_lvls.as_slice());
                for k in 0usize..rv.rules.len() {
                    rv.rules[k].rhs = env.exprs.inst_level_params(&mut env.lvls, rv.rules[k].rhs, rv.level_params.as_slice(), subst_lvls.as_slice());
                }
                rv.level_params = recs[ri].level_params.clone();
                break;
            }
        }
        let _ = env.decls.insert(nm, ConstantInfo::Rec(rv));
    }
    env.reset_tc_state(empty_lp.as_slice());
    Result::Ok(all_block_names)
}
