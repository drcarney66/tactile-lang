//! Contract clauses that mention a `#[kernel("...")]` spec: which clauses need a Lean certificate,
//! their translation into Lean, and the symbolic paths through a certified loop body.
//!
//! Such a clause is not proven by the Tactile kernel (the spec is opaque there). It counts as proven
//! only when the certificate (`crate::kernel_cert` in the driver) states exactly that clause and Lean
//! accepts it. This module validates the bound names and reads the HIR; anything it cannot translate
//! faithfully is reported so that the certificate is refused.

use crate::core_build::{format_item_path_core, fun_id_for_hir_item, push_u64_dec_core};
use compiler::front::hir::{
    ClauseKind, HirArena, HirBinOp, HirByArg, HirByStep, HirClauseId, HirExprId, HirExprKind, HirItemId, HirItemKind,
    HirLocalId, HirMode, HirPatId, HirPatKind, HirRetPart, HirStmtId, HirStmtKind, HirTyId, HirType,
    HirUnOp, IntKind,
};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use term::names::{Name, NameComponent};

// ---- Lean names -------------------------------------------------------------------------------------

fn is_alpha(c: u8) -> bool { (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z') }

fn is_digit(c: u8) -> bool { c >= b'0' && c <= b'9' }

/// Accepts dot-separated `[A-Za-z_][A-Za-z0-9_'!?]*` components only, so a bound name can never
/// carry Lean syntax (white space, `#`, comments, brackets) into the certificate.
pub fn lean_name_is_valid(s: &str) -> bool {
    let bs = s.as_bytes();
    let mut at_start = true;
    for i in 0usize..bs.len() {
        let c = bs[i];
        if c == b'.' {
            if at_start { return false; }
            at_start = true;
        } else if at_start {
            if !(is_alpha(c) || c == b'_') { return false; }
            at_start = false;
        } else if !(is_alpha(c) || is_digit(c) || c == b'_' || c == b'\'' || c == b'!' || c == b'?') {
            return false;
        }
    }
    bs.len() > 0usize && !at_start
}

pub fn item_path(hir: &HirArena, id: HirItemId) -> String with Alloc {
    if (id.index() as usize) < hir.items.len() {
        format_item_path_core(hir, id)
    } else {
        String::from_str("<unknown item>")
    }
}

/// Raw `#[kernel]` name bound to `id`, when `id` is a kernel item.
fn kernel_name_of(hir: &HirArena, id: HirItemId) -> Option<String> with Alloc {
    for i in 0usize..hir.kernel_items.len() {
        if hir.kernel_items[i].0 == id {
            return Option::Some(hir.kernel_items[i].1.clone());
        }
    }
    Option::None
}

/// Statement-level reference to a validated bound constant (immune to `open` and local binders).
pub fn root_const(hir: &HirArena, id: HirItemId) -> Option<String> with Alloc {
    let Option::Some(lean) = kernel_name_of(hir, id) else { return Option::None; };
    if !lean_name_is_valid(lean.as_str()) {
        return Option::None;
    }
    let mut s = String::from_str("_root_.");
    s.push_str(lean.as_str());
    Option::Some(s)
}

/// Error text for the first non-empty bound name that is not a Lean identifier.
pub fn kernel_bad_name(hir: &HirArena) -> Option<String> with Alloc {
    for i in 0usize..hir.kernel_items.len() {
        let name = hir.kernel_items[i].1.as_str();
        if name.as_bytes().len() > 0usize && !lean_name_is_valid(name) {
            let mut m = String::from_str("#[kernel] name is not a Lean identifier on ");
            m.push_str(item_path(hir, hir.kernel_items[i].0).as_str());
            return Option::Some(m);
        }
    }
    Option::None
}

// ---- Types ------------------------------------------------------------------------------------------

pub const LTY_NONE: u8 = 0u8;
pub const LTY_U64: u8 = 1u8;
pub const LTY_NAT: u8 = 2u8;
pub const LTY_U32: u8 = 3u8;
pub const LTY_SLICE_U32: u8 = 4u8;
pub const LTY_PROP: u8 = 5u8;

fn is_u32_slice(hir: &HirArena, t: HirTyId) -> bool {
    if (t.index() as usize) >= hir.types.len() { return false; }
    let HirType::Slice(el) = hir.ty(t) else { return false; };
    if (el.index() as usize) >= hir.types.len() { return false; }
    match hir.ty(*el) {
        HirType::Int(IntKind::U32) => true,
        _ => false,
    }
}

/// Lean carrier of a source type for contract translation (`LTY_NONE` when unsupported).
pub fn lty_of(hir: &HirArena, t: HirTyId) -> u8 {
    if (t.index() as usize) >= hir.types.len() { return LTY_NONE; }
    match hir.ty(t) {
        HirType::Int(k) => match k {
            IntKind::U64 => LTY_U64,
            IntKind::Usize | IntKind::Nat => LTY_NAT,
            IntKind::U32 => LTY_U32,
            _ => LTY_NONE,
        },
        HirType::Bool | HirType::Prop => LTY_PROP,
        HirType::Ref { inner, .. } => if is_u32_slice(hir, *inner) { LTY_SLICE_U32 } else { LTY_NONE },
        _ => LTY_NONE,
    }
}

pub fn local_lty(hir: &HirArena, l: u32) -> u8 {
    if (l as usize) >= hir.locals.len() { return LTY_NONE; }
    lty_of(hir, hir.locals[l as usize].ty)
}

/// Source type spelled for the preamble signature check (`Option::None` when unsupported).
pub fn bind_ty_name(hir: &HirArena, t: HirTyId) -> Option<String> with Alloc {
    if (t.index() as usize) >= hir.types.len() { return Option::None; }
    match hir.ty(t) {
        HirType::Int(k) => match k {
            IntKind::U64 => Option::Some(String::from_str("u64")),
            IntKind::Usize => Option::Some(String::from_str("usize")),
            IntKind::Nat => Option::Some(String::from_str("Nat")),
            IntKind::U32 => Option::Some(String::from_str("u32")),
            IntKind::U16 => Option::Some(String::from_str("u16")),
            IntKind::U8 => Option::Some(String::from_str("u8")),
            IntKind::I64 => Option::Some(String::from_str("i64")),
            IntKind::Isize => Option::Some(String::from_str("isize")),
            IntKind::I32 => Option::Some(String::from_str("i32")),
            _ => Option::None,
        },
        HirType::Bool => Option::Some(String::from_str("bool")),
        HirType::Unit => Option::Some(String::from_str("()")),
        HirType::Ref { inner, .. } => {
            if (inner.index() as usize) >= hir.types.len() { return Option::None; }
            let HirType::Slice(el) = hir.ty(*inner) else { return Option::None; };
            if (el.index() as usize) >= hir.types.len() { return Option::None; }
            match hir.ty(*el) {
                HirType::Int(IntKind::U32) => Option::Some(String::from_str("&[u32]")),
                HirType::Int(IntKind::U64) => Option::Some(String::from_str("&[u64]")),
                HirType::Int(IntKind::U8) => Option::Some(String::from_str("&[u8]")),
                _ => Option::None,
            }
        }
        _ => Option::None,
    }
}

/// The single result type of a `fn` item (unnamed results live in `ret_ty`, not `ret_parts`).
pub fn single_ret_ty(ret_parts: &Vec<HirRetPart>, ret_ty: HirTyId) -> Option<HirTyId> {
    if ret_parts.len() == 0usize {
        Option::Some(ret_ty)
    } else if ret_parts.len() == 1usize {
        Option::Some(ret_parts[0usize].ty)
    } else {
        Option::None
    }
}

// ---- HIR traversal ----------------------------------------------------------------------------------

fn push_clause_expr(hir: &HirArena, c: u32, out: &mut Vec<HirExprId>) with Alloc {
    if (c as usize) < hir.clauses.len() {
        out.push(hir.clauses[c as usize].expr);
    }
}

fn push_stmt_exprs(hir: &HirArena, s: HirStmtId, with_clauses: bool, out: &mut Vec<HirExprId>) with Alloc {
    if (s.index() as usize) >= hir.stmts.len() { return; }
    match &hir.stmts[s.index() as usize].kind {
        HirStmtKind::Let { init, else_block, .. } => {
            out.push(*init);
            if let Option::Some(e) = else_block { out.push(*e); }
        }
        HirStmtKind::Assert { prop, .. } => {
            if with_clauses { out.push(*prop); }
        }
        HirStmtKind::GhostStmt(e) => { out.push(*e); }
        HirStmtKind::Defer(e) => { out.push(*e); }
        HirStmtKind::Expr { expr, .. } => { out.push(*expr); }
        HirStmtKind::LocalItem(_) => {}
    }
}

/// Pushes the direct sub-expressions of `e` (contract clauses of nested loops, handlers, closures
/// and `assert` propositions only when `with_clauses`).
pub fn push_children(hir: &HirArena, e: HirExprId, with_clauses: bool, out: &mut Vec<HirExprId>) with Alloc {
    if (e.index() as usize) >= hir.exprs.len() { return; }
    match &hir.exprs[e.index() as usize].kind {
        HirExprKind::Call { args, .. } => {
            for i in 0usize..args.len() { out.push(args[i].0); }
        }
        HirExprKind::Perform { args, .. } => {
            for i in 0usize..args.len() { out.push(args[i].0); }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            out.push(*callee_expr);
            for i in 0usize..args.len() { out.push(args[i].0); }
        }
        HirExprKind::TryOp { expr, .. } => { out.push(*expr); }
        HirExprKind::Binary { lhs, rhs, .. } => { out.push(*lhs); out.push(*rhs); }
        HirExprKind::Unary { operand, .. } => { out.push(*operand); }
        HirExprKind::Assign { lhs, rhs, .. } => { out.push(*lhs); out.push(*rhs); }
        HirExprKind::Cast { expr, .. } => { out.push(*expr); }
        HirExprKind::Narrow { expr, .. } => { out.push(*expr); }
        HirExprKind::Index { base, index } => { out.push(*base); out.push(*index); }
        HirExprKind::Slice { base, lo, hi, .. } => {
            out.push(*base);
            if let Option::Some(x) = lo { out.push(*x); }
            if let Option::Some(x) = hi { out.push(*x); }
        }
        HirExprKind::Field { base, .. } => { out.push(*base); }
        HirExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() { out.push(fields[i].1); }
        }
        HirExprKind::TupleLit(es) => {
            for i in 0usize..es.len() { out.push(es[i]); }
        }
        HirExprKind::ArrayLit(es) => {
            for i in 0usize..es.len() { out.push(es[i]); }
        }
        HirExprKind::Repeat { elem, .. } => { out.push(*elem); }
        HirExprKind::Block { stmts, tail } => {
            for i in 0usize..stmts.len() { push_stmt_exprs(hir, stmts[i], with_clauses, out); }
            if let Option::Some(t) = tail { out.push(*t); }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            out.push(*cond);
            out.push(*then_branch);
            if let Option::Some(x) = else_branch { out.push(*x); }
        }
        HirExprKind::Match { scrutinee, arms } => {
            out.push(*scrutinee);
            for i in 0usize..arms.len() {
                if let Option::Some(g) = arms[i].guard { out.push(g); }
                out.push(arms[i].body);
            }
        }
        HirExprKind::Loop { invariants, decreases, body, .. } => {
            out.push(*body);
            if with_clauses {
                for i in 0usize..invariants.len() { push_clause_expr(hir, invariants[i].index(), out); }
                if let Option::Some(d) = decreases { push_clause_expr(hir, d.index(), out); }
            }
        }
        HirExprKind::While { cond, invariants, decreases, body, .. } => {
            out.push(*cond);
            out.push(*body);
            if with_clauses {
                for i in 0usize..invariants.len() { push_clause_expr(hir, invariants[i].index(), out); }
                if let Option::Some(d) = decreases { push_clause_expr(hir, d.index(), out); }
            }
        }
        HirExprKind::For { iter_expr, invariants, decreases, body, .. } => {
            out.push(*iter_expr);
            out.push(*body);
            if with_clauses {
                for i in 0usize..invariants.len() { push_clause_expr(hir, invariants[i].index(), out); }
                if let Option::Some(d) = decreases { push_clause_expr(hir, d.index(), out); }
            }
        }
        HirExprKind::Handle { scrutinee, invariants, arms, .. } => {
            out.push(*scrutinee);
            for i in 0usize..arms.len() { out.push(arms[i].body); }
            if with_clauses {
                for i in 0usize..invariants.len() { push_clause_expr(hir, invariants[i].index(), out); }
            }
        }
        HirExprKind::Resume { value } => { if let Option::Some(v) = value { out.push(*v); } }
        HirExprKind::Return { value } => { if let Option::Some(v) = value { out.push(*v); } }
        HirExprKind::Break { value, .. } => { if let Option::Some(v) = value { out.push(*v); } }
        HirExprKind::Closure { body, clauses, .. } => {
            if (body.index() as usize) < hir.bodies.len() {
                out.push(hir.bodies[body.index() as usize].root);
            }
            if with_clauses {
                for i in 0usize..clauses.len() { push_clause_expr(hir, clauses[i].index(), out); }
            }
        }
        HirExprKind::Quant { body, .. } => { out.push(*body); }
        HirExprKind::Returns { call, expected, .. } => { out.push(*call); out.push(*expected); }
        HirExprKind::Calc { start, steps } => {
            out.push(*start);
            for i in 0usize..steps.len() { out.push(steps[i].rhs); }
        }
        HirExprKind::Induction { arms, .. } => {
            for i in 0usize..arms.len() { out.push(arms[i].body); }
        }
        HirExprKind::GhostBlock(x) => { out.push(*x); }
        HirExprKind::Quote { splices, .. } => {
            for i in 0usize..splices.len() { out.push(splices[i]); }
        }
        _ => {}
    }
}

// ---- Which definitions depend on a kernel spec ------------------------------------------------------

/// Items and locals whose value depends on a `#[kernel]` spec. Calls that HIR leaves unresolved are
/// matched by the last name segment (methods separately from path calls).
pub struct Taint {
    items: Vec<bool>,
    locals: Vec<bool>,
    names: Vec<String>,
    method_names: Vec<String>,
    any: bool,
}

impl Drop for Taint {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Taint { items, locals, names, method_names, any: _ } = self;
        let _ = (items, locals, names, method_names);
    }
}

fn bit(v: &Vec<bool>, i: u32) -> bool {
    (i as usize) < v.len() && v[i as usize]
}

fn contains_name(v: &Vec<String>, s: &str) -> bool {
    for i in 0usize..v.len() {
        if v[i].as_str() == s { return true; }
    }
    false
}

fn name_last_segment(n: &Name) -> String with Alloc {
    let comps = n.components();
    let mut out = String::new();
    if comps.len() == 0usize { return out; }
    match &comps[comps.len() - 1usize] {
        NameComponent::Str(s) => {
            let bs = s.as_bytes();
            let mut start: usize = 0usize;
            for i in 0usize..bs.len() {
                if bs[i] == b':' { start = i + 1usize; }
            }
            for i in start..bs.len() { out.push(bs[i] as char); }
        }
        NameComponent::Num(v) => { push_u64_dec_core(&mut out, *v); }
    }
    out
}

fn is_method_item(hir: &HirArena, id: HirItemId) -> bool {
    for i in 0usize..hir.impl_self_names.len() {
        if hir.impl_self_names[i].0 == id { return true; }
    }
    if (id.index() as usize) >= hir.items.len() { return false; }
    match &hir.items[id.index() as usize].kind {
        HirItemKind::Fn { parent_impl, .. } => parent_impl.is_some(),
        _ => false,
    }
}

/// True when the callee of a `CallValue` is an unresolved call to a tainted name.
fn calls_tainted_name(hir: &HirArena, t: &Taint, callee: HirExprId) -> bool with Alloc {
    if (callee.index() as usize) >= hir.exprs.len() { return false; }
    let HirExprKind::Field { base, field_name, .. } = &hir.exprs[callee.index() as usize].kind else {
        return false;
    };
    let Option::Some(nm) = field_name else { return false; };
    let short = name_last_segment(nm);
    let path_call = (base.index() as usize) < hir.exprs.len() && match &hir.exprs[base.index() as usize].kind {
        HirExprKind::TupleLit(es) => es.len() == 0usize,
        _ => false,
    };
    if path_call {
        contains_name(&t.names, short.as_str()) || contains_name(&t.method_names, short.as_str())
    } else {
        contains_name(&t.method_names, short.as_str())
    }
}

/// Whether `root` refers to a tainted item or local. Fails closed if the walk exceeds its budget.
pub fn mentions_taint(hir: &HirArena, t: &Taint, root: HirExprId, with_clauses: bool) -> bool with Alloc {
    if !t.any { return false; }
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(e) = stack.pop() else { return false; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        match &hir.exprs[e.index() as usize].kind {
            HirExprKind::Local(l) => { if bit(&t.locals, l.index()) { return true; } }
            HirExprKind::ItemRef { item, .. } => { if bit(&t.items, item.index()) { return true; } }
            HirExprKind::Call { callee, .. } => { if bit(&t.items, callee.index()) { return true; } }
            HirExprKind::CallValue { callee_expr, .. } => {
                if calls_tainted_name(hir, t, *callee_expr) { return true; }
            }
            _ => {}
        }
        push_children(hir, e, with_clauses, &mut stack);
    }
    true
}

fn mark_item(hir: &HirArena, t: &mut Taint, id: HirItemId) -> bool with Alloc {
    let i = id.index() as usize;
    if i >= t.items.len() || i >= hir.items.len() || t.items[i] { return false; }
    t.items[i] = true;
    t.any = true;
    let short = name_last_segment(&hir.items[i].name);
    if is_method_item(hir, id) {
        t.method_names.push(short);
    } else {
        t.names.push(short);
    }
    true
}

/// Marks every local bound by pattern `root` as tainted; returns whether anything changed.
fn taint_pattern(hir: &HirArena, t: &mut Taint, root: HirPatId) -> bool with Alloc {
    let mut changed = false;
    let mut stack: Vec<HirPatId> = Vec::new();
    stack.push(root);
    let budget = hir.pats.len() * 2usize + 16usize;
    for _step in 0usize..budget {
        let Option::Some(p) = stack.pop() else { break; };
        if (p.index() as usize) >= hir.pats.len() { continue; }
        match &hir.pats[p.index() as usize].kind {
            HirPatKind::Binding { local, subpat, .. } => {
                let l = local.index() as usize;
                if l < t.locals.len() && !t.locals[l] {
                    t.locals[l] = true;
                    changed = true;
                }
                if let Option::Some(s) = subpat { stack.push(*s); }
            }
            HirPatKind::Tuple(ps) => { for i in 0usize..ps.len() { stack.push(ps[i]); } }
            HirPatKind::Or(ps) => { for i in 0usize..ps.len() { stack.push(ps[i]); } }
            HirPatKind::Struct { fields, .. } => { for i in 0usize..fields.len() { stack.push(fields[i].1); } }
            HirPatKind::Variant { fields, .. } => { for i in 0usize..fields.len() { stack.push(fields[i]); } }
            HirPatKind::Slice { prefix, rest, suffix } => {
                for i in 0usize..prefix.len() { stack.push(prefix[i]); }
                if let Option::Some(r) = rest { stack.push(*r); }
                for i in 0usize..suffix.len() { stack.push(suffix[i]); }
            }
            HirPatKind::Ref(s) => { stack.push(*s); }
            _ => {}
        }
    }
    changed
}

/// Local slot written by an assignment left-hand side (through `*`, fields and indexing).
pub fn assigned_base_local(hir: &HirArena, lhs: HirExprId) -> Option<u32> {
    let mut cur = lhs;
    for _step in 0usize..32usize {
        if (cur.index() as usize) >= hir.exprs.len() { return Option::None; }
        match &hir.exprs[cur.index() as usize].kind {
            HirExprKind::Local(l) => { return Option::Some(l.index()); }
            HirExprKind::Unary { operand, .. } => { cur = *operand; }
            HirExprKind::Field { base, .. } => { cur = *base; }
            HirExprKind::Index { base, .. } => { cur = *base; }
            _ => { return Option::None; }
        }
    }
    Option::None
}

/// One propagation pass of tainted values into the locals of the body rooted at `root`.
fn taint_locals_in(hir: &HirArena, t: &mut Taint, root: HirExprId) -> bool with Alloc {
    let mut changed = false;
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(e) = stack.pop() else { break; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        match &hir.exprs[e.index() as usize].kind {
            HirExprKind::Block { stmts, .. } => {
                for i in 0usize..stmts.len() {
                    if (stmts[i].index() as usize) >= hir.stmts.len() { continue; }
                    if let HirStmtKind::Let { pat, init, .. } = &hir.stmts[stmts[i].index() as usize].kind {
                        if mentions_taint(hir, t, *init, false) && taint_pattern(hir, t, *pat) { changed = true; }
                    }
                    // Bindings inside an assert's `by` step; `scan_body_clauses` refuses one too deep to walk.
                    if let HirStmtKind::Assert { by_step, .. } = &hir.stmts[stmts[i].index() as usize].kind {
                        if let Option::Some(step) = by_step { let _ = push_by_step_exprs(step, &mut stack, 16u32); }
                    }
                }
            }
            HirExprKind::Assign { lhs, rhs, .. } => {
                if mentions_taint(hir, t, *rhs, false) {
                    if let Option::Some(l) = assigned_base_local(hir, *lhs) {
                        if (l as usize) < t.locals.len() && !t.locals[l as usize] {
                            t.locals[l as usize] = true;
                            changed = true;
                        }
                    }
                }
            }
            HirExprKind::Match { scrutinee, arms } => {
                if mentions_taint(hir, t, *scrutinee, false) {
                    for i in 0usize..arms.len() {
                        if taint_pattern(hir, t, arms[i].pat) { changed = true; }
                    }
                }
            }
            _ => {}
        }
        push_children(hir, e, false, &mut stack);
    }
    changed
}

pub fn body_root_of(hir: &HirArena, i: usize) -> Option<HirExprId> {
    let body_opt = match &hir.items[i].kind {
        HirItemKind::Fn { body, .. } => match body {
            Option::Some(b) => Option::Some(b.index()),
            Option::None => Option::None,
        },
        HirItemKind::Const { body, .. } => match body {
            Option::Some(b) => Option::Some(b.index()),
            Option::None => Option::None,
        },
        _ => Option::None,
    };
    let Option::Some(b) = body_opt else { return Option::None; };
    if (b as usize) >= hir.bodies.len() { return Option::None; }
    Option::Some(hir.bodies[b as usize].root)
}

pub fn build_taint(hir: &HirArena) -> Taint with Alloc {
    let n = hir.items.len();
    let nl = hir.locals.len();
    let mut items: Vec<bool> = Vec::with_capacity(n);
    for _i in 0usize..n { items.push(false); }
    let mut locals: Vec<bool> = Vec::with_capacity(nl);
    for _i in 0usize..nl { locals.push(false); }
    let mut t = Taint { items, locals, names: Vec::new(), method_names: Vec::new(), any: false };
    for i in 0usize..hir.kernel_items.len() {
        let _ = mark_item(hir, &mut t, hir.kernel_items[i].0);
    }
    // Specs of dependencies, reached through extern stubs or unresolved paths.
    for i in 0usize..hir.dep_spec_names.len() { t.names.push(hir.dep_spec_names[i].clone()); t.any = true; }
    for i in 0usize..hir.dep_spec_methods.len() { t.method_names.push(hir.dep_spec_methods[i].clone()); t.any = true; }
    if !t.any { return t; }
    if hir.dep_spec_names.len() + hir.dep_spec_methods.len() > 0usize {
        for i in 0usize..n {
            if hir.items[i].parent_mod.0 != u32::MAX { continue; }
            let short = name_last_segment(&hir.items[i].name);
            if contains_name(&hir.dep_spec_names, short.as_str()) || contains_name(&hir.dep_spec_methods, short.as_str()) {
                t.items[i] = true;
            }
        }
    }
    // Fixed point over ghost definitions, constants and local bindings.
    for _round in 0usize..(n + nl + 2usize) {
        let mut changed = false;
        for i in 0usize..n {
            let Option::Some(root) = body_root_of(hir, i) else { continue; };
            if taint_locals_in(hir, &mut t, root) { changed = true; }
            if !t.items[i] && mentions_taint(hir, &t, root, false) {
                if mark_item(hir, &mut t, hir.items[i].id) { changed = true; }
            }
        }
        if !changed { break; }
    }
    t
}

// ---- Which clauses need a certificate ---------------------------------------------------------------

/// Executable function with kernel-spec clauses that a certificate can state.
pub struct CertTarget {
    pub item: HirItemId,
    pub fid: u64,
    pub label: String,
}

impl Drop for CertTarget {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CertTarget { item: _, fid: _, label } = self;
        let _ = label;
    }
}

/// Kernel-spec clauses of one crate: those a certificate must prove, and those nothing can.
pub struct KernelObligations {
    pub taint: Taint,
    pub targets: Vec<CertTarget>,
    pub uncovered: Vec<String>,
}

impl Drop for KernelObligations {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let KernelObligations { taint, targets, uncovered } = self;
        let _ = (taint, targets, uncovered);
    }
}

fn uncovered_note(hir: &HirArena, id: HirItemId, what: &str, out: &mut Vec<String>) with Alloc {
    let mut m = item_path(hir, id);
    m.push_str(": ");
    m.push_str(what);
    m.push_str(" mentions a #[kernel] spec and no certificate can state it");
    out.push(m);
}

fn clause_tainted(hir: &HirArena, t: &Taint, c: u32) -> bool with Alloc {
    (c as usize) < hir.clauses.len() && mentions_taint(hir, t, hir.clauses[c as usize].expr, true)
}

/// Body clauses of function `id`; returns whether a certificate is needed for loop invariants.
fn scan_body_clauses(
    hir: &HirArena,
    t: &Taint,
    id: HirItemId,
    root: HirExprId,
    certifiable: bool,
    out: &mut Vec<String>,
) -> bool with Alloc {
    let mut need = false;
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(e) = stack.pop() else { return need; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        match &hir.exprs[e.index() as usize].kind {
            HirExprKind::While { invariants, decreases, .. } => {
                for i in 0usize..invariants.len() {
                    if clause_tainted(hir, t, invariants[i].index()) {
                        if certifiable { need = true; } else { uncovered_note(hir, id, "a loop invariant", out); }
                    }
                }
                if let Option::Some(d) = decreases {
                    if clause_tainted(hir, t, d.index()) { uncovered_note(hir, id, "a decreases measure", out); }
                }
            }
            HirExprKind::Loop { invariants, decreases, .. } => {
                for i in 0usize..invariants.len() {
                    if clause_tainted(hir, t, invariants[i].index()) { uncovered_note(hir, id, "a `loop` invariant", out); }
                }
                if let Option::Some(d) = decreases {
                    if clause_tainted(hir, t, d.index()) { uncovered_note(hir, id, "a decreases measure", out); }
                }
            }
            HirExprKind::For { invariants, decreases, .. } => {
                for i in 0usize..invariants.len() {
                    if clause_tainted(hir, t, invariants[i].index()) { uncovered_note(hir, id, "a `for` invariant", out); }
                }
                if let Option::Some(d) = decreases {
                    if clause_tainted(hir, t, d.index()) { uncovered_note(hir, id, "a decreases measure", out); }
                }
            }
            HirExprKind::Handle { invariants, .. } => {
                for i in 0usize..invariants.len() {
                    if clause_tainted(hir, t, invariants[i].index()) { uncovered_note(hir, id, "a handler invariant", out); }
                }
            }
            HirExprKind::Closure { clauses, .. } => {
                for i in 0usize..clauses.len() {
                    if clause_tainted(hir, t, clauses[i].index()) { uncovered_note(hir, id, "a closure clause", out); }
                }
            }
            HirExprKind::Block { stmts, .. } => {
                for i in 0usize..stmts.len() {
                    if (stmts[i].index() as usize) >= hir.stmts.len() { continue; }
                    if let HirStmtKind::Assert { prop, by_step, .. } = &hir.stmts[stmts[i].index() as usize].kind {
                        if mentions_taint(hir, t, *prop, true) { uncovered_note(hir, id, "an assert", out); }
                        // Asserts nested in the `by` step (`push_children` does not walk it).
                        if let Option::Some(step) = by_step {
                            if !push_by_step_exprs(step, &mut stack, 16u32) {
                                uncovered_note(hir, id, "a body too large to scan", out);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        push_children(hir, e, true, &mut stack);
    }
    uncovered_note(hir, id, "a body too large to scan", out);
    need
}

fn generic_fn(hir: &HirArena, id: HirItemId) -> bool {
    let i = id.index() as usize;
    if i >= hir.items.len() { return true; }
    hir.items[i].generics.len() > 0usize
}

/// Every contract clause, loop invariant and assert that mentions a kernel spec, sorted into
/// certificate targets and uncovered clauses. `requires` clauses are the caller's obligation and
/// laws are proven by the Tactile kernel itself (with the spec opaque).
pub fn analyze_kernel_obligations(hir: &HirArena) -> KernelObligations with Alloc {
    let t = build_taint(hir);
    let mut targets: Vec<CertTarget> = Vec::new();
    let mut uncovered: Vec<String> = Vec::new();
    if hir.unbound_kernel_specs.len() > 0usize {
        uncovered.push(String::from_str("a #[kernel] spec declared in a function body or trait cannot be bound"));
    }
    if !t.any {
        return KernelObligations { taint: t, targets, uncovered };
    }
    for i in 0usize..hir.items.len() {
        let id = hir.items[i].id;
        match &hir.items[i].kind {
            HirItemKind::Fn { mode, clauses, body, .. } => {
                let exec = match mode { HirMode::Exec => true, HirMode::Ghost => false };
                let has_body = body.is_some();
                let is_kernel = kernel_name_of(hir, id).is_some();
                let certifiable = exec && has_body && !is_kernel && !generic_fn(hir, id);
                let mut need = false;
                for ci in 0usize..clauses.len() {
                    let c = clauses[ci].index() as usize;
                    if c >= hir.clauses.len() { continue; }
                    let what = match &hir.clauses[c].kind {
                        ClauseKind::Requires => "",
                        ClauseKind::Ensures => "ensures",
                        ClauseKind::OkIf => "ok_if",
                        ClauseKind::Exits => "exits",
                        ClauseKind::Decreases => "decreases",
                        ClauseKind::Invariant => "invariant",
                    };
                    // A postcondition on a spec claims something about the bound Lean constant,
                    // which nothing checks, whether or not it mentions another spec.
                    if is_kernel && (what == "ensures" || what == "ok_if" || what == "exits") {
                        let mut m = item_path(hir, id);
                        m.push_str(": a postcondition of a #[kernel] spec is never checked");
                        uncovered.push(m);
                        continue;
                    }
                    if what == "" || !mentions_taint(hir, &t, hir.clauses[c].expr, true) { continue; }
                    if what == "ensures" && certifiable {
                        need = true;
                    } else {
                        uncovered_note(hir, id, what, &mut uncovered);
                    }
                }
                if let Option::Some(root) = body_root_of(hir, i) {
                    if scan_body_clauses(hir, &t, id, root, certifiable, &mut uncovered) { need = true; }
                }
                if need {
                    targets.push(CertTarget { item: id, fid: fun_id_for_hir_item(hir, id).raw(), label: item_path(hir, id) });
                }
            }
            HirItemKind::Struct { invariants, .. } => {
                for ci in 0usize..invariants.len() {
                    if clause_tainted(hir, &t, invariants[ci].index()) {
                        uncovered_note(hir, id, "a struct invariant", &mut uncovered);
                    }
                }
            }
            HirItemKind::Effect { ops, .. } => {
                for oi in 0usize..ops.len() {
                    for ci in 0usize..ops[oi].clauses.len() {
                        let c = ops[oi].clauses[ci].index() as usize;
                        if c >= hir.clauses.len() { continue; }
                        let is_req = match &hir.clauses[c].kind { ClauseKind::Requires => true, _ => false };
                        if !is_req && mentions_taint(hir, &t, hir.clauses[c].expr, true) {
                            uncovered_note(hir, id, "an effect operation clause", &mut uncovered);
                        }
                    }
                }
            }
            HirItemKind::Const { .. } => {
                if let Option::Some(root) = body_root_of(hir, i) {
                    let _ = scan_body_clauses(hir, &t, id, root, false, &mut uncovered);
                }
            }
            _ => {}
        }
    }
    KernelObligations { taint: t, targets, uncovered }
}

// ---- Contract translation ---------------------------------------------------------------------------

/// Local slot to Lean term and carrier; the latest binding wins.
pub struct TEnv {
    keys: Vec<u32>,
    terms: Vec<String>,
    tys: Vec<u8>,
}

impl Drop for TEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let TEnv { keys, terms, tys } = self;
        let _ = (keys, terms, tys);
    }
}

pub fn env_new() -> TEnv with Alloc {
    TEnv { keys: Vec::new(), terms: Vec::new(), tys: Vec::new() }
}

pub fn env_set(env: &mut TEnv, k: u32, term: String, ty: u8) with Alloc {
    env.keys.push(k);
    env.terms.push(term);
    env.tys.push(ty);
}

pub fn env_get(env: &TEnv, k: u32) -> Option<(String, u8)> with Alloc {
    let n = env.keys.len();
    for j in 0usize..n {
        let i = n - 1usize - j;
        if env.keys[i] == k {
            return Option::Some((env.terms[i].clone(), env.tys[i]));
        }
    }
    Option::None
}

pub fn env_clone(env: &TEnv) -> TEnv with Alloc {
    let mut out = env_new();
    for i in 0usize..env.keys.len() {
        env_set(&mut out, env.keys[i], env.terms[i].clone(), env.tys[i]);
    }
    out
}

/// `exec` translation of loop code: machine arithmetic is allowed, and each element read binds a
/// fresh `v<k>` with its `xs[i]? = some v<k>` hypothesis (appended to `binders`).
pub struct ExecCx {
    pub exec: bool,
    pub binders: Vec<String>,
    pub elem_index: Vec<String>,
}

impl Drop for ExecCx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExecCx { exec: _, binders, elem_index } = self;
        let _ = (binders, elem_index);
    }
}

pub fn pure_cx() -> ExecCx with Alloc {
    ExecCx { exec: false, binders: Vec::new(), elem_index: Vec::new() }
}

fn infix(a: &str, op: &str, b: &str) -> String with Alloc {
    let mut s = String::from_str("(");
    s.push_str(a);
    s.push(' ');
    s.push_str(op);
    s.push(' ');
    s.push_str(b);
    s.push(')');
    s
}

fn is_int_lit(hir: &HirArena, e: HirExprId) -> bool {
    (e.index() as usize) < hir.exprs.len() && match &hir.exprs[e.index() as usize].kind {
        HirExprKind::LitInt { .. } => true,
        _ => false,
    }
}

/// Typed numeral for a non-negative literal that fits its Lean carrier.
fn lit_term(hir: &HirArena, e: HirExprId, value: i64, unsigned: bool, want: u8) -> Option<(String, u8)> with Alloc {
    for i in 0usize..hir.oversized_lits.len() {
        if hir.oversized_lits[i] == e { return Option::None; }
    }
    let own = lty_of(hir, hir.exprs[e.index() as usize].ty);
    let ty = if want == LTY_U64 || want == LTY_NAT || want == LTY_U32 {
        want
    } else if own == LTY_U64 || own == LTY_NAT || own == LTY_U32 {
        own
    } else {
        LTY_NAT
    };
    if !unsigned && value < 0i64 { return Option::None; }
    let v = value.cast_unsigned();
    if ty == LTY_U32 && v > 4294967295u64 { return Option::None; }
    let mut s = String::from_str("(");
    push_u64_dec_core(&mut s, v);
    if ty == LTY_U64 {
        s.push_str(" : UInt64)");
    } else if ty == LTY_U32 {
        s.push_str(" : UInt32)");
    } else {
        s.push_str(" : Nat)");
    }
    Option::Some((s, ty))
}

pub fn int_carrier(t: u8) -> bool { t == LTY_U64 || t == LTY_NAT || t == LTY_U32 }

/// Translates `e` to a Lean term; `Option::None` refuses anything whose meaning is not preserved.
pub fn tr(hir: &HirArena, env: &TEnv, cx: &mut ExecCx, e: HirExprId, want: u8, fuel: u32) -> Option<(String, u8)> with Alloc
    decreases fuel
{
    if fuel == 0u32 || (e.index() as usize) >= hir.exprs.len() { return Option::None; }
    let f = fuel - 1u32;
    let ex = &hir.exprs[e.index() as usize];
    match &ex.kind {
        HirExprKind::LitInt { value, unsigned, .. } => lit_term(hir, e, *value, *unsigned, want),
        HirExprKind::LitBool(b) => {
            if *b {
                Option::Some((String::from_str("True"), LTY_PROP))
            } else {
                Option::Some((String::from_str("False"), LTY_PROP))
            }
        }
        HirExprKind::Local(l) => env_get(env, l.index()),
        HirExprKind::GhostBlock(x) => tr(hir, env, cx, *x, want, f),
        HirExprKind::Block { stmts, tail } => {
            if stmts.len() != 0usize { return Option::None; }
            let Option::Some(t) = tail else { return Option::None; };
            tr(hir, env, cx, *t, want, f)
        }
        HirExprKind::Unary { op, operand, .. } => match op {
            HirUnOp::Not => {
                let Option::Some((a, at)) = tr(hir, env, cx, *operand, LTY_PROP, f) else { return Option::None; };
                if at != LTY_PROP { return Option::None; }
                let mut s = String::from_str("(¬ ");
                s.push_str(a.as_str());
                s.push(')');
                Option::Some((s, LTY_PROP))
            }
            HirUnOp::Deref | HirUnOp::Ref => tr(hir, env, cx, *operand, want, f),
            _ => Option::None,
        },
        HirExprKind::Binary { op, lhs, rhs, .. } => {
            let l = *lhs;
            let r = *rhs;
            let logic = match op {
                HirBinOp::And => "∧",
                HirBinOp::Or => "∨",
                HirBinOp::Implies => "→",
                HirBinOp::Iff => "↔",
                _ => "",
            };
            if logic != "" {
                let Option::Some((a, at)) = tr(hir, env, cx, l, LTY_PROP, f) else { return Option::None; };
                let n_after = cx.elem_index.len();
                let Option::Some((b, bt)) = tr(hir, env, cx, r, LTY_PROP, f) else { return Option::None; };
                // An element read under a connective is conditional; it cannot be assumed.
                if cx.elem_index.len() != n_after { return Option::None; }
                if at != LTY_PROP || bt != LTY_PROP { return Option::None; }
                return Option::Some((infix(a.as_str(), logic, b.as_str()), LTY_PROP));
            }
            let lit_first = is_int_lit(hir, l) && !is_int_lit(hir, r);
            let first = if lit_first { r } else { l };
            let second = if lit_first { l } else { r };
            let Option::Some((x, xt)) = tr(hir, env, cx, first, LTY_NONE, f) else { return Option::None; };
            let Option::Some((y, yt)) = tr(hir, env, cx, second, xt, f) else { return Option::None; };
            let (a, at, b, bt) = if lit_first { (y, yt, x, xt) } else { (x, xt, y, yt) };
            if at != bt || !int_carrier(at) { return Option::None; }
            let cmp = match op {
                HirBinOp::Eq => "=",
                HirBinOp::Ne => "≠",
                HirBinOp::Lt => "<",
                HirBinOp::Le => "≤",
                HirBinOp::Gt => ">",
                HirBinOp::Ge => ">=",
                _ => "",
            };
            if cmp == ">" { return Option::Some((infix(b.as_str(), "<", a.as_str()), LTY_PROP)); }
            if cmp == ">=" { return Option::Some((infix(b.as_str(), "≤", a.as_str()), LTY_PROP)); }
            if cmp != "" { return Option::Some((infix(a.as_str(), cmp, b.as_str()), LTY_PROP)); }
            if !cx.exec { return Option::None; }
            let arith = match op {
                HirBinOp::Add => "+",
                HirBinOp::Sub => "-",
                HirBinOp::Mul => "*",
                HirBinOp::BitAnd => "&&&",
                HirBinOp::BitOr => "|||",
                HirBinOp::BitXor => "^^^",
                _ => "",
            };
            if arith == "" { return Option::None; }
            Option::Some((infix(a.as_str(), arith, b.as_str()), at))
        }
        HirExprKind::Call { callee, args, .. } => {
            let Option::Some(k) = root_const(hir, *callee) else { return Option::None; };
            let ci = callee.index() as usize;
            // Type arguments have no counterpart in the bound constant: refuse rather than drop them.
            if ci >= hir.items.len() || generic_fn(hir, *callee) { return Option::None; }
            let HirItemKind::Fn { params, ret_parts, ret_ty, .. } = &hir.items[ci].kind else { return Option::None; };
            if params.len() != args.len() { return Option::None; }
            let Option::Some(rt_id) = single_ret_ty(ret_parts, *ret_ty) else { return Option::None; };
            let rt = lty_of(hir, rt_id);
            if !int_carrier(rt) { return Option::None; }
            if args.len() == 0usize { return Option::Some((k, rt)); }
            let mut s = String::from_str("(");
            s.push_str(k.as_str());
            for i in 0usize..args.len() {
                let pt = local_lty(hir, params[i].index());
                if pt == LTY_NONE || pt == LTY_PROP { return Option::None; }
                let Option::Some((a, at)) = tr(hir, env, cx, args[i].0, pt, f) else { return Option::None; };
                if at != pt { return Option::None; }
                s.push(' ');
                s.push_str(a.as_str());
            }
            s.push(')');
            Option::Some((s, rt))
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if (callee_expr.index() as usize) >= hir.exprs.len() || args.len() == 0usize { return Option::None; }
            let HirExprKind::Field { base, field_name, .. } = &hir.exprs[callee_expr.index() as usize].kind else {
                return Option::None;
            };
            // Only `recv.m(..)` shares its receiver with `args[0]`. An unresolved path call
            // (`a::len(x)`) or a call through a field must not be read as the builtin `x.len()`.
            if base.index() != args[0usize].0.index() { return Option::None; }
            let Option::Some(nm) = field_name else { return Option::None; };
            let m = name_last_segment(nm);
            let ms = m.as_str();
            let Option::Some((recv, rty)) = tr(hir, env, cx, args[0usize].0, LTY_NONE, f) else { return Option::None; };
            if ms == "len" && args.len() == 1usize && rty == LTY_SLICE_U32 {
                let mut s = recv;
                s.push_str(".length");
                return Option::Some((s, LTY_NAT));
            }
            if (ms == "view" || ms == "as_slice") && args.len() == 1usize && rty == LTY_SLICE_U32 {
                return Option::Some((recv, rty));
            }
            if !cx.exec || args.len() != 2usize || !(rty == LTY_U64 || rty == LTY_U32) { return Option::None; }
            let op = if ms == "wrapping_add" { "+" } else if ms == "wrapping_sub" { "-" } else if ms == "wrapping_mul" { "*" } else { "" };
            if op == "" { return Option::None; }
            let Option::Some((b, bt)) = tr(hir, env, cx, args[1usize].0, rty, f) else { return Option::None; };
            if bt != rty { return Option::None; }
            Option::Some((infix(recv.as_str(), op, b.as_str()), rty))
        }
        HirExprKind::Cast { expr, target, .. } => {
            let tl = lty_of(hir, *target);
            if !int_carrier(tl) { return Option::None; }
            let Option::Some((a, at)) = tr(hir, env, cx, *expr, if is_int_lit(hir, *expr) { tl } else { LTY_NONE }, f) else {
                return Option::None;
            };
            if at == tl { return Option::Some((a, tl)); }
            if tl == LTY_NAT && (at == LTY_U64 || at == LTY_U32) {
                let mut s = String::from_str("(");
                s.push_str(a.as_str());
                s.push_str(").toNat");
                return Option::Some((s, tl));
            }
            if tl == LTY_U64 && at == LTY_U32 {
                let mut s = String::from_str("(UInt64.ofNat (");
                s.push_str(a.as_str());
                s.push_str(").toNat)");
                return Option::Some((s, tl));
            }
            Option::None
        }
        HirExprKind::Index { base, index } => {
            if !cx.exec { return Option::None; }
            let Option::Some((b, bt)) = tr(hir, env, cx, *base, LTY_NONE, f) else { return Option::None; };
            let Option::Some((i, it)) = tr(hir, env, cx, *index, LTY_NAT, f) else { return Option::None; };
            if bt != LTY_SLICE_U32 || it != LTY_NAT { return Option::None; }
            let k = cx.elem_index.len() as u64;
            let mut v = String::from_str("v");
            push_u64_dec_core(&mut v, k);
            let mut d = String::from_str("(");
            d.push_str(v.as_str());
            d.push_str(" : UInt32)");
            cx.binders.push(d);
            let mut h = String::from_str("(hv");
            push_u64_dec_core(&mut h, k);
            h.push_str(" : ");
            h.push_str(b.as_str());
            h.push('[');
            h.push_str(i.as_str());
            h.push_str("]? = some ");
            h.push_str(v.as_str());
            h.push(')');
            cx.binders.push(h);
            cx.elem_index.push(i);
            Option::Some((v, LTY_U32))
        }
        _ => Option::None,
    }
}

/// Splits `e` at top-level `&&`.
pub fn conjuncts(hir: &HirArena, e: HirExprId, out: &mut Vec<HirExprId>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel > 0u32 && (e.index() as usize) < hir.exprs.len() {
        if let HirExprKind::Binary { op, lhs, rhs, .. } = &hir.exprs[e.index() as usize].kind {
            if let HirBinOp::And = op {
                conjuncts(hir, *lhs, out, fuel - 1u32);
                conjuncts(hir, *rhs, out, fuel - 1u32);
                return;
            }
        }
    }
    out.push(e);
}

/// Right-nested conjunction (`True` when empty).
pub fn fold_and(parts: &Vec<String>) -> String with Alloc {
    let n = parts.len();
    if n == 0usize { return String::from_str("True"); }
    let mut out = String::new();
    for i in 0usize..(n - 1usize) {
        out.push('(');
        out.push_str(parts[i].as_str());
        out.push_str(" ∧ ");
    }
    out.push_str(parts[n - 1usize].as_str());
    for _i in 0usize..(n - 1usize) { out.push(')'); }
    out
}

pub fn clause_conjuncts(hir: &HirArena, clauses: &Vec<HirClauseId>, ensures: bool, out: &mut Vec<HirExprId>) with Alloc {
    for i in 0usize..clauses.len() {
        let c = clauses[i].index() as usize;
        if c >= hir.clauses.len() { continue; }
        let take = match &hir.clauses[c].kind {
            ClauseKind::Requires => !ensures,
            ClauseKind::Ensures => ensures,
            _ => false,
        };
        if take { conjuncts(hir, hir.clauses[c].expr, out, 64u32); }
    }
}

/// The local `e` names, looking through `&` and `*` only.
fn peel_local(hir: &HirArena, e: HirExprId) -> Option<u32> {
    let mut cur = e;
    for _step in 0usize..8usize {
        if (cur.index() as usize) >= hir.exprs.len() { return Option::None; }
        match &hir.exprs[cur.index() as usize].kind {
            HirExprKind::Local(l) => { return Option::Some(l.index()); }
            HirExprKind::Unary { op, operand, .. } => match op {
                HirUnOp::Deref | HirUnOp::Ref => { cur = *operand; }
                _ => { return Option::None; }
            },
            _ => { return Option::None; }
        }
    }
    Option::None
}

fn is_local_named(hir: &HirArena, e: HirExprId, l: u32) -> bool {
    match peel_local(hir, e) {
        Option::Some(x) => x == l,
        Option::None => false,
    }
}

/// A kernel call whose arguments are exactly the locals `locals`, in order.
fn call_on_locals(hir: &HirArena, args: &Vec<(HirExprId, bool)>, locals: &Vec<u32>) -> bool {
    if args.len() != locals.len() { return false; }
    for i in 0usize..args.len() {
        if !is_local_named(hir, args[i].0, locals[i]) { return false; }
    }
    true
}

/// `res == K(..)` or `K(..) == res` for a kernel spec `K`: `(K, result on the left, args == params)`.
pub fn result_spec_eq(hir: &HirArena, e: HirExprId, res: u32, params: &Vec<u32>) -> Option<(HirItemId, bool, bool)> with Alloc {
    if (e.index() as usize) >= hir.exprs.len() { return Option::None; }
    let HirExprKind::Binary { op, lhs, rhs, .. } = &hir.exprs[e.index() as usize].kind else { return Option::None; };
    if let HirBinOp::Eq = op {
    } else {
        return Option::None;
    }
    let result_first = is_local_named(hir, *lhs, res);
    if !result_first && !is_local_named(hir, *rhs, res) { return Option::None; }
    let call = if result_first { *rhs } else { *lhs };
    if (call.index() as usize) >= hir.exprs.len() { return Option::None; }
    let HirExprKind::Call { callee, args, .. } = &hir.exprs[call.index() as usize].kind else { return Option::None; };
    if kernel_name_of(hir, *callee).is_none() { return Option::None; }
    Option::Some((*callee, result_first, call_on_locals(hir, args, params)))
}

// ---- Loop verification conditions -------------------------------------------------------------------

const MAX_PATHS: usize = 8usize;

/// One symbolic control path through the loop body (next work item at the end).
pub struct LoopPath {
    pub work_stmt: Vec<bool>,
    pub work_id: Vec<u32>,
    pub env: TEnv,
    pub cx: ExecCx,
    pub n_branch: u32,
}

impl Drop for LoopPath {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LoopPath { work_stmt, work_id, env, cx, n_branch: _ } = self;
        let _ = (work_stmt, work_id, env, cx);
    }
}

fn push_work(p: &mut LoopPath, is_stmt: bool, id: u32) with Alloc {
    p.work_stmt.push(is_stmt);
    p.work_id.push(id);
}

fn clone_strings(v: &Vec<String>) -> Vec<String> with Alloc {
    let mut out: Vec<String> = Vec::with_capacity(v.len());
    for i in 0usize..v.len() { out.push(v[i].clone()); }
    out
}

fn path_clone(p: &LoopPath) -> LoopPath with Alloc {
    let mut ws: Vec<bool> = Vec::with_capacity(p.work_stmt.len());
    for i in 0usize..p.work_stmt.len() { ws.push(p.work_stmt[i]); }
    let mut wi: Vec<u32> = Vec::with_capacity(p.work_id.len());
    for i in 0usize..p.work_id.len() { wi.push(p.work_id[i]); }
    let cx = ExecCx { exec: p.cx.exec, binders: clone_strings(&p.cx.binders), elem_index: clone_strings(&p.cx.elem_index) };
    LoopPath { work_stmt: ws, work_id: wi, env: env_clone(&p.env), cx, n_branch: p.n_branch }
}

fn local_is_mut_ref(hir: &HirArena, l: HirLocalId) -> bool {
    let i = l.index() as usize;
    if i >= hir.locals.len() { return true; }
    let t = hir.locals[i].ty.index() as usize;
    t >= hir.types.len() || match &hir.types[t] { HirType::MutRef(_) => true, _ => false }
}

fn mentions_mut_local(hir: &HirArena, root: HirExprId) -> bool with Alloc {
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(e) = stack.pop() else { return false; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        if let HirExprKind::Local(l) = &hir.exprs[e.index() as usize].kind {
            let i = l.index() as usize;
            if i >= hir.locals.len() || hir.locals[i].is_mut { return true; }
        }
        push_children(hir, e, false, &mut stack);
    }
    true
}

/// Whether this `CallValue` is `recv.m(..)` for a builtin method that only reads (`xs.len()`).
fn calls_reading_method(hir: &HirArena, callee: HirExprId, args: &Vec<(HirExprId, bool)>) -> bool with Alloc {
    if (callee.index() as usize) >= hir.exprs.len() || args.len() == 0usize { return false; }
    let HirExprKind::Field { base, field_name, .. } = &hir.exprs[callee.index() as usize].kind else { return false; };
    if base.index() != args[0usize].0.index() { return false; }
    let Option::Some(nm) = field_name else { return false; };
    let m = name_last_segment(nm);
    let ms = m.as_str();
    ms == "len" || ms == "is_empty" || ms == "view" || ms == "as_slice" || ms == "index_at"
        || ms == "wrapping_add" || ms == "wrapping_sub" || ms == "wrapping_mul" || ms == "saturating_add"
        || ms == "saturating_sub" || ms == "cast_unsigned" || ms == "cast_signed"
}

/// A call may write through an argument unless it is a law, or a function of this crate without a
/// `&mut` parameter. An unknown callee might borrow any `mut` local among its arguments.
fn call_may_write(hir: &HirArena, callee: HirItemId, args: &Vec<(HirExprId, bool)>) -> bool with Alloc {
    let i = callee.index() as usize;
    if i >= hir.items.len() { return true; }
    if hir.items[i].parent_mod.0 != u32::MAX {
        match &hir.items[i].kind {
            HirItemKind::Law { .. } => { return false; }
            HirItemKind::Fn { params, .. } => {
                for p in 0usize..params.len() {
                    if local_is_mut_ref(hir, params[p]) { return true; }
                }
                return false;
            }
            _ => {}
        }
    }
    for a in 0usize..args.len() {
        if mentions_mut_local(hir, args[a].0) { return true; }
    }
    false
}

/// Pushes the expressions a `by` step evaluates; false when it is too deep to walk.
fn push_by_step_exprs(step: &HirByStep, out: &mut Vec<HirExprId>, fuel: u32) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 { return false; }
    match step {
        HirByStep::ProofExpr(e) => { out.push(*e); }
        HirByStep::LawCall { args, .. } => {
            for i in 0usize..args.len() {
                if let Option::Some(a) = &args[i] { out.push(*a); }
            }
        }
        HirByStep::HypRef { args, .. } => {
            for i in 0usize..args.len() { out.push(args[i]); }
        }
        HirByStep::TacticCall { args, .. } => {
            for i in 0usize..args.len() {
                match &args[i] {
                    HirByArg::TermArg(e) => { out.push(*e); }
                    HirByArg::ComptimeVal(e) => { out.push(*e); }
                    HirByArg::TacArg(s) => { if !push_by_step_exprs(s, out, fuel - 1u32) { return false; } }
                    HirByArg::HintArg { .. } => {}
                }
            }
        }
    }
    true
}

/// Whether the `by` step of clause `c` might write a local.
pub fn clause_step_may_write(hir: &HirArena, c: u32) -> bool with Alloc {
    if (c as usize) >= hir.clauses.len() { return true; }
    let Option::Some(step) = &hir.clauses[c as usize].by_step else { return false; };
    let mut exprs: Vec<HirExprId> = Vec::new();
    if !push_by_step_exprs(step, &mut exprs, 16u32) { return true; }
    for i in 0usize..exprs.len() {
        if ghost_may_write(hir, exprs[i]) { return true; }
    }
    false
}

/// Whether an `assert` statement (its proposition or `by` step) might write a local.
pub fn assert_may_write(hir: &HirArena, s: HirStmtId) -> bool with Alloc {
    if (s.index() as usize) >= hir.stmts.len() { return true; }
    let HirStmtKind::Assert { prop, by_step, .. } = &hir.stmts[s.index() as usize].kind else { return true; };
    let mut exprs: Vec<HirExprId> = Vec::new();
    exprs.push(*prop);
    if let Option::Some(step) = by_step {
        if !push_by_step_exprs(step, &mut exprs, 16u32) { return true; }
    }
    for i in 0usize..exprs.len() {
        if ghost_may_write(hir, exprs[i]) { return true; }
    }
    false
}

/// Whether the ghost code under `root` might write a local: an assignment, a `&mut`, a call that
/// may take one, or anything opaque. Certificates skip ghost code, so such code is refused.
pub fn ghost_may_write(hir: &HirArena, root: HirExprId) -> bool with Alloc {
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(e) = stack.pop() else { return false; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        match &hir.exprs[e.index() as usize].kind {
            HirExprKind::Assign { .. } => { return true; }
            HirExprKind::CallValue { callee_expr, args } => {
                if !calls_reading_method(hir, *callee_expr, args) {
                    if mentions_mut_local(hir, *callee_expr) { return true; }
                    for a in 0usize..args.len() {
                        if mentions_mut_local(hir, args[a].0) { return true; }
                    }
                }
            }
            HirExprKind::Perform { .. } => { return true; }
            HirExprKind::Handle { .. } => { return true; }
            HirExprKind::Unary { op, .. } => { if let HirUnOp::MutRef = op { return true; } }
            HirExprKind::Local(l) => { if local_is_mut_ref(hir, *l) { return true; } }
            HirExprKind::Call { callee, args, .. } => { if call_may_write(hir, *callee, args) { return true; } }
            HirExprKind::Block { stmts, .. } => {
                for i in 0usize..stmts.len() {
                    if (stmts[i].index() as usize) >= hir.stmts.len() { return true; }
                    let HirStmtKind::Assert { by_step, .. } = &hir.stmts[stmts[i].index() as usize].kind else { continue; };
                    if let Option::Some(step) = by_step {
                        if !push_by_step_exprs(step, &mut stack, 16u32) { return true; }
                    }
                }
            }
            _ => {}
        }
        push_children(hir, e, true, &mut stack);
    }
    true
}

pub fn contains_u32(v: &Vec<u32>, x: u32) -> bool {
    for i in 0usize..v.len() {
        if v[i] == x { return true; }
    }
    false
}

/// `(local, init)` of a plain `let x = init;` statement.
pub fn simple_let(hir: &HirArena, s: HirStmtId) -> Option<(u32, HirExprId)> {
    if (s.index() as usize) >= hir.stmts.len() { return Option::None; }
    let HirStmtKind::Let { pat, init, else_block, .. } = &hir.stmts[s.index() as usize].kind else {
        return Option::None;
    };
    if else_block.is_some() || (pat.index() as usize) >= hir.pats.len() { return Option::None; }
    let HirPatKind::Binding { local, subpat, .. } = &hir.pats[pat.index() as usize].kind else {
        return Option::None;
    };
    if subpat.is_some() { return Option::None; }
    Option::Some((local.index(), *init))
}

/// Locals assigned or declared under `root`; `false` when some assignment target is not a local.
pub fn loop_locals(hir: &HirArena, root: HirExprId, assigned: &mut Vec<u32>, declared: &mut Vec<u32>) -> bool with Alloc {
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(e) = stack.pop() else { return true; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        match &hir.exprs[e.index() as usize].kind {
            HirExprKind::Assign { lhs, .. } => {
                if (lhs.index() as usize) >= hir.exprs.len() { return false; }
                let HirExprKind::Local(l) = &hir.exprs[lhs.index() as usize].kind else { return false; };
                if !contains_u32(assigned, l.index()) { assigned.push(l.index()); }
            }
            HirExprKind::Block { stmts, .. } => {
                for i in 0usize..stmts.len() {
                    if let Option::Some((l, _)) = simple_let(hir, stmts[i]) { declared.push(l); }
                }
            }
            _ => {}
        }
        push_children(hir, e, false, &mut stack);
    }
    false
}

/// Executes the loop body; returns the paths that reach the next iteration (`return` paths leave
/// the function and carry no invariant obligation). `Option::None` for unsupported code.
pub fn run_body(hir: &HirArena, body: HirExprId, start: &TEnv) -> Option<Vec<LoopPath>> with Alloc {
    let mut first = LoopPath {
        work_stmt: Vec::new(),
        work_id: Vec::new(),
        env: env_clone(start),
        cx: ExecCx { exec: true, binders: Vec::new(), elem_index: Vec::new() },
        n_branch: 0u32,
    };
    push_work(&mut first, false, body.index());
    let mut todo: Vec<LoopPath> = Vec::new();
    todo.push(first);
    let mut done: Vec<LoopPath> = Vec::new();
    for _step in 0usize..4096usize {
        let Option::Some(path) = todo.pop() else { return Option::Some(done); };
        let mut p = path;
        let Option::Some(is_stmt) = p.work_stmt.pop() else {
            done.push(p);
            if done.len() > MAX_PATHS { return Option::None; }
            continue;
        };
        let Option::Some(id) = p.work_id.pop() else { return Option::None; };
        if is_stmt {
            if (id as usize) >= hir.stmts.len() { return Option::None; }
            let sid = HirStmtId(id);
            match &hir.stmts[id as usize].kind {
                HirStmtKind::Let { .. } => {
                    let Option::Some((l, init)) = simple_let(hir, sid) else { return Option::None; };
                    let want = local_lty(hir, l);
                    let Option::Some((v, vt)) = tr(hir, &p.env, &mut p.cx, init, want, 64u32) else { return Option::None; };
                    if vt != want || !int_carrier(vt) { return Option::None; }
                    env_set(&mut p.env, l, v, vt);
                }
                HirStmtKind::Assert { .. } => { if assert_may_write(hir, sid) { return Option::None; } }
                HirStmtKind::GhostStmt(g) => { if ghost_may_write(hir, *g) { return Option::None; } }
                HirStmtKind::Expr { expr, .. } => { push_work(&mut p, false, expr.index()); }
                HirStmtKind::LocalItem(_) => {}
                HirStmtKind::Defer(_) => { return Option::None; }
            }
            todo.push(p);
            continue;
        }
        if (id as usize) >= hir.exprs.len() { return Option::None; }
        match &hir.exprs[id as usize].kind {
            HirExprKind::Block { stmts, tail } => {
                if let Option::Some(t) = tail { push_work(&mut p, false, t.index()); }
                let n = stmts.len();
                for i in 0usize..n { push_work(&mut p, true, stmts[n - 1usize - i].index()); }
                todo.push(p);
            }
            HirExprKind::If { cond, then_branch, else_branch } => {
                let Option::Some((c, ct)) = tr(hir, &p.env, &mut p.cx, *cond, LTY_PROP, 64u32) else { return Option::None; };
                if ct != LTY_PROP { return Option::None; }
                let mut q = path_clone(&p);
                let mut tag = String::from_str("(hP");
                push_u64_dec_core(&mut tag, p.n_branch as u64);
                tag.push_str(" : ");
                let mut yes = tag.clone();
                yes.push_str(c.as_str());
                yes.push(')');
                let mut no = tag;
                no.push_str("¬ ");
                no.push_str(c.as_str());
                no.push(')');
                p.cx.binders.push(yes);
                q.cx.binders.push(no);
                p.n_branch += 1u32;
                q.n_branch += 1u32;
                push_work(&mut p, false, then_branch.index());
                if let Option::Some(x) = else_branch { push_work(&mut q, false, x.index()); }
                todo.push(q);
                todo.push(p);
            }
            HirExprKind::Assign { lhs, rhs, compound } => {
                if (lhs.index() as usize) >= hir.exprs.len() { return Option::None; }
                let HirExprKind::Local(l) = &hir.exprs[lhs.index() as usize].kind else { return Option::None; };
                let slot = l.index();
                let want = local_lty(hir, slot);
                let Option::Some((v, vt)) = tr(hir, &p.env, &mut p.cx, *rhs, want, 64u32) else { return Option::None; };
                if vt != want || !int_carrier(vt) { return Option::None; }
                let mut value = v;
                if let Option::Some(op) = compound {
                    let sym = match op {
                        HirBinOp::Add => "+",
                        HirBinOp::Sub => "-",
                        HirBinOp::Mul => "*",
                        HirBinOp::BitAnd => "&&&",
                        HirBinOp::BitOr => "|||",
                        HirBinOp::BitXor => "^^^",
                        _ => "",
                    };
                    if sym == "" { return Option::None; }
                    let Option::Some((cur, cur_t)) = env_get(&p.env, slot) else { return Option::None; };
                    if cur_t != want { return Option::None; }
                    value = infix(cur.as_str(), sym, value.as_str());
                }
                env_set(&mut p.env, slot, value, want);
                todo.push(p);
            }
            HirExprKind::Return { .. } | HirExprKind::Unreachable => {}
            HirExprKind::Continue { .. } => {
                p.work_stmt = Vec::new();
                p.work_id = Vec::new();
                todo.push(p);
            }
            HirExprKind::GhostBlock(g) => {
                if ghost_may_write(hir, *g) { return Option::None; }
                todo.push(p);
            }
            HirExprKind::TupleLit(es) => {
                if es.len() != 0usize { return Option::None; }
                todo.push(p);
            }
            HirExprKind::Local(_) | HirExprKind::LitInt { .. } => { todo.push(p); }
            _ => { return Option::None; }
        }
    }
    Option::None
}

/// First kernel call `K(slice, v)` in `e` with `v` a loop state variable: the prefix spec.
pub fn find_prefix_call(hir: &HirArena, e: HirExprId, slice: u32, state: &Vec<u32>) -> Option<(HirItemId, u32)> with Alloc {
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(e);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(x) = stack.pop() else { return Option::None; };
        if (x.index() as usize) >= hir.exprs.len() { continue; }
        if let HirExprKind::Call { callee, args, .. } = &hir.exprs[x.index() as usize].kind {
            if args.len() == 2usize && is_local_named(hir, args[0usize].0, slice) && kernel_name_of(hir, *callee).is_some() {
                if let Option::Some(v) = peel_local(hir, args[1usize].0) {
                    if contains_u32(state, v) { return Option::Some((*callee, v)); }
                }
            }
        }
        push_children(hir, x, false, &mut stack);
    }
    Option::None
}

/// Number of loops under `root` carrying an invariant that mentions a kernel spec.
pub fn count_spec_loops(hir: &HirArena, t: &Taint, root: HirExprId) -> usize with Alloc {
    let mut n: usize = 0usize;
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    let budget = hir.exprs.len() * 4usize + 64usize;
    for _step in 0usize..budget {
        let Option::Some(e) = stack.pop() else { return n; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        if let HirExprKind::While { invariants, .. } = &hir.exprs[e.index() as usize].kind {
            let mut hit = false;
            for i in 0usize..invariants.len() {
                if clause_tainted(hir, t, invariants[i].index()) { hit = true; }
            }
            if hit { n += 1usize; }
        }
        push_children(hir, e, false, &mut stack);
    }
    n + 2usize
}

/// The `while` loop that is a direct statement (or tail) of the function body, with the statements
/// before it.
pub fn find_root_loop(hir: &HirArena, root: HirExprId, before: &mut Vec<HirStmtId>) -> Option<HirExprId> with Alloc {
    if (root.index() as usize) >= hir.exprs.len() { return Option::None; }
    let HirExprKind::Block { stmts, tail } = &hir.exprs[root.index() as usize].kind else { return Option::None; };
    for i in 0usize..stmts.len() {
        if (stmts[i].index() as usize) >= hir.stmts.len() { return Option::None; }
        if let HirStmtKind::Expr { expr, .. } = &hir.stmts[stmts[i].index() as usize].kind {
            if (expr.index() as usize) < hir.exprs.len() {
                if let HirExprKind::While { .. } = &hir.exprs[expr.index() as usize].kind {
                    return Option::Some(*expr);
                }
            }
        }
        before.push(stmts[i]);
    }
    let Option::Some(t) = tail else { return Option::None; };
    if (t.index() as usize) >= hir.exprs.len() { return Option::None; }
    if let HirExprKind::While { .. } = &hir.exprs[t.index() as usize].kind {
        return Option::Some(*t);
    }
    Option::None
}

// ---- Shapes the loop certificate reads ---------------------------------------------------------------

/// `(condition, invariants, body)` of a `while` loop.
pub fn while_parts(hir: &HirArena, e: HirExprId) -> Option<(HirExprId, Vec<HirClauseId>, HirExprId)> with Alloc {
    if (e.index() as usize) >= hir.exprs.len() { return Option::None; }
    let HirExprKind::While { cond, invariants, body, .. } = &hir.exprs[e.index() as usize].kind else {
        return Option::None;
    };
    let mut invs: Vec<HirClauseId> = Vec::with_capacity(invariants.len());
    for i in 0usize..invariants.len() { invs.push(invariants[i]); }
    Option::Some((*cond, invs, *body))
}

/// A statement before the certified loop, as far as the loop certificate distinguishes them.
pub enum PreLoopStmt {
    Let,
    /// A local item, or an `assert` that writes nothing: no effect on the entry state.
    Inert,
    Ghost(HirExprId),
    /// An `assert` that may write a variable.
    WritingAssert,
    Other,
}

pub fn pre_loop_stmt(hir: &HirArena, s: HirStmtId) -> PreLoopStmt with Alloc {
    if (s.index() as usize) >= hir.stmts.len() { return PreLoopStmt::Other; }
    match &hir.stmts[s.index() as usize].kind {
        HirStmtKind::Let { .. } => PreLoopStmt::Let,
        HirStmtKind::Assert { .. } => if assert_may_write(hir, s) { PreLoopStmt::WritingAssert } else { PreLoopStmt::Inert },
        HirStmtKind::LocalItem(_) => PreLoopStmt::Inert,
        HirStmtKind::GhostStmt(g) => PreLoopStmt::Ghost(*g),
        _ => PreLoopStmt::Other,
    }
}
