//! Pre-check for `--target x86_64-linux` (`compiler/elab/x64_guard.tl`).
//!
//! `lower_hir` and the Core0 elaboration drop or rewrite several surface constructs without a
//! diagnostic: unhandled expressions become `true` or `()`, `?` and `handle` keep only their
//! operand, a `for` over anything but a range runs zero times, literal patterns become `_`, loop
//! labels are dropped, a path that resolves to nothing is `0`, and many writes through `&mut` go to
//! a copy. A binary built from that Core0 does not run the program as written, so the x86_64 path
//! rejects what it recognises. This is a stopgap: delete each rule when the elaboration handles its
//! construct. The list comes from probing and is not known to be complete.

use compiler::front::hir::{
    HirArena, HirExprId, HirExprKind, HirItemId, HirItemKind, HirMode, HirPatId, HirPatKind,
    HirStmtKind, HirTyId, HirType, HirUnOp, IntKind,
};
use compiler::front::lex::Span;
use compiler::front::parse::{
    AstArena, BinOp, DeclIdent, ExprId, ExprKind, ItemKind, LitAst, PatElem, PatKind, StmtKind,
    TypeKind,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::int::{u8, u32, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use term::names::NameComponent;
use crate::core_build::{expr_is_repeatable, let_init_of, trait_impl_gives, written_recv_ty};

fn x64_reject(what: &str) -> Result<(), String> with Alloc {
    let mut m = String::from_str("not supported on x86_64-linux because Core0 elaboration miscompiles it: ");
    m.push_str(what);
    Result::Err(m)
}

/// Whether a pattern is `_` or a plain name.
fn x64_simple_pat(hir: &HirArena, id: HirPatId) -> bool with trap {
    if (id.index() as usize) >= hir.pats.len() {
        return false;
    }
    match &hir.pats[id.index() as usize].kind {
        HirPatKind::Wild => true,
        HirPatKind::Binding { subpat, .. } => subpat.is_none(),
        _ => false,
    }
}

/// Whether a pattern takes apart a tuple or struct.
fn x64_product_pat(hir: &HirArena, id: HirPatId) -> bool with trap {
    if (id.index() as usize) >= hir.pats.len() {
        return false;
    }
    match &hir.pats[id.index() as usize].kind {
        HirPatKind::Tuple(_) => true,
        HirPatKind::Struct { .. } => true,
        _ => false,
    }
}

/// Signedness and width of a machine integer type, `(false, 0)` for any other type.
fn x64_int(hir: &HirArena, ty: HirTyId) -> (bool, u32) with trap {
    if (ty.index() as usize) >= hir.types.len() {
        return (false, 0u32);
    }
    match &hir.types[ty.index() as usize] {
        HirType::Int(k) => match k {
            IntKind::U8 => (false, 8u32),
            IntKind::U16 => (false, 16u32),
            IntKind::U32 => (false, 32u32),
            IntKind::U64 => (false, 64u32),
            IntKind::Usize => (false, 64u32),
            IntKind::I8 => (true, 8u32),
            IntKind::I16 => (true, 16u32),
            IntKind::I32 => (true, 32u32),
            IntKind::I64 => (true, 64u32),
            IntKind::Isize => (true, 64u32),
            _ => (false, 0u32),
        },
        _ => (false, 0u32),
    }
}

/// Ranges the Core0 loop is not trusted with: a missing bound, a bound of no integer type, and `..=`
/// up to a 64-bit value that may be `MAX`.
fn x64_guard_range(hir: &HirArena, lo: Option<HirExprId>, hi: Option<HirExprId>, inclusive: bool)
    -> Result<(), String> with Alloc + trap
{
    let Option::Some(lo) = lo else { return x64_reject("`for` over a range with no start"); };
    let Option::Some(hi) = hi else { return x64_reject("`for` over a range with no end (it runs no iterations)"); };
    if (lo.index() as usize) >= hir.exprs.len() || (hi.index() as usize) >= hir.exprs.len() {
        return x64_reject("`for` over a range with a missing bound");
    }
    let (_, lo_bits) = x64_int(hir, hir.exprs[lo.index() as usize].ty);
    let (_, hi_bits) = x64_int(hir, hir.exprs[hi.index() as usize].ty);
    if lo_bits == 0u32 || hi_bits == 0u32 {
        return x64_reject("`for` over a range whose bounds have no integer type");
    }
    if inclusive && hi_bits == 64u32 {
        let below_max = match &hir.exprs[hi.index() as usize].kind {
            HirExprKind::LitInt { value, .. } => (*value).cast_unsigned() != u64::MAX,
            _ => false,
        };
        if !below_max {
            return x64_reject("`..=` up to a 64-bit value that is not a literal below `MAX` (the counter overflows)");
        }
    }
    Result::Ok(())
}

/// The method name and receiver of a method call.
fn x64_method(hir: &HirArena, call: HirExprId) -> Option<(&str, HirExprId)> {
    if (call.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    let HirExprKind::CallValue { callee_expr, .. } = &hir.exprs[call.index() as usize].kind else {
        return Option::None;
    };
    if (callee_expr.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    let HirExprKind::Field { base, field_name, .. } = &hir.exprs[callee_expr.index() as usize].kind else {
        return Option::None;
    };
    let Option::Some(name) = field_name else { return Option::None; };
    let cs = name.components();
    if cs.len() == 0usize {
        return Option::None;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => Option::Some((s.as_str(), *base)),
        NameComponent::Num(_) => Option::None,
    }
}

/// The type of `e` if it is a `std` `Vec` or `String`: the type written for it, or for what it is a
/// clone of.
fn x64_std_vec_or_string(hir: &HirArena, e: HirExprId) -> Option<HirTyId> with Alloc + trap {
    let mut cur = e;
    for _step in 0usize..64usize {
        if (cur.index() as usize) >= hir.exprs.len() {
            return Option::None;
        }
        let t = written_recv_ty(hir, cur, 8u32);
        if (t.index() as usize) < hir.types.len() {
            let HirType::Adt { item, .. } = &hir.types[t.index() as usize] else { return Option::None; };
            if (item.index() as usize) >= hir.items.len() {
                return Option::None;
            }
            // A `struct Vec` of the unit, or of any other module, has another name.
            let parts = hir.items[item.index() as usize].name.components();
            if parts.len() != 1usize {
                return Option::None;
            }
            let std = match &parts[0usize] {
                NameComponent::Str(s) => s.as_str() == "std::alloc::vec::Vec" || s.as_str() == "std::alloc::string::String",
                NameComponent::Num(_) => false,
            };
            return if std { Option::Some(t) } else { Option::None };
        }
        if let HirExprKind::Local(local) = &hir.exprs[cur.index() as usize].kind {
            let Option::Some(init) = let_init_of(hir, *local) else { return Option::None; };
            cur = init;
        } else {
            let Option::Some((m, base)) = x64_method(hir, cur) else { return Option::None; };
            if m != "clone" {
                return Option::None;
            }
            cur = base;
        }
    }
    Option::None
}

/// Whether reading the value of `expr` as unsigned is right: it has an unsigned type, or it comes
/// from `wrapping_*`/`saturating_*` calls on a receiver that has one or on a `std` length.
fn x64_surely_unsigned(hir: &HirArena, expr: HirExprId) -> bool with Alloc + trap {
    let mut cur = expr;
    for _step in 0usize..64usize {
        if (cur.index() as usize) >= hir.exprs.len() {
            return false;
        }
        let (signed, bits) = x64_int(hir, hir.exprs[cur.index() as usize].ty);
        if bits != 0u32 {
            return !signed;
        }
        let Option::Some((m, base)) = x64_method(hir, cur) else { return false; };
        if m == "cast_unsigned" {
            return true;
        }
        // `std`'s `len` returns `usize`; a single-file check does not load its signature.
        if m == "len" {
            let Option::Some(t) = x64_std_vec_or_string(hir, base) else { return false; };
            return !trait_impl_gives(hir, Option::Some(t), "len");
        }
        if !(m.starts_with("wrapping_") || m.starts_with("saturating_")) {
            return false;
        }
        cur = base;
    }
    false
}

/// An integer method the front end has no type for (the receiver comes from code it did not load):
/// Core0 compares and widens its result as unsigned.
fn x64_untyped_int_method(hir: &HirArena, id: HirExprId) -> bool with Alloc + trap {
    if (id.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let Option::Some((m, _)) = x64_method(hir, id) else { return false; };
    (m.starts_with("wrapping_") || m.starts_with("saturating_") || m == "cast_signed")
        && x64_int(hir, hir.exprs[id.index() as usize].ty).1 == 0u32
        && (m == "cast_signed" || !x64_surely_unsigned(hir, id))
}

/// What Core0 gets wrong for every verification, whatever the target: a method name that several
/// `impl`s share, an integer method of unknown signedness, and an index with side effects in a place
/// that is written back, which the elaboration evaluates once to read and again to write. Empty when
/// there is none.
pub fn core0_misreads(hir: &HirArena) -> String with Alloc + trap {
    if ambiguous_method_use(hir, true) {
        return String::from_str("unsupported: a method that shares its `Type::name` with another: the proof may use the other one's contract");
    }
    for i in 0usize..hir.exprs.len() {
        let e = &hir.exprs[i];
        if e.mode != HirMode::Exec {
            continue;
        }
        if x64_untyped_int_method(hir, HirExprId(u32::truncate(i))) {
            return String::from_str("unsupported: an integer method whose possibly signed result has no known type");
        }
        let twice = match &e.kind {
            HirExprKind::Assign { lhs, compound, .. } => !x64_reeval_ok(hir, *lhs, compound.is_some()),
            HirExprKind::Call { callee, args, .. } => {
                let mut bad = false;
                for k in 0usize..args.len() {
                    if !args[k].1 && x64_mut_param(hir, *callee, k) && !x64_reeval_ok(hir, args[k].0, true) { bad = true; }
                }
                bad
            }
            HirExprKind::Unary { op: HirUnOp::MutRef, operand, .. } => !x64_reeval_ok(hir, *operand, true),
            _ => false,
        };
        if twice {
            return String::from_str("unsupported: an index with side effects in a place that is written back runs twice in the proof");
        }
    }
    String::new()
}

fn x64_guard_exprs(hir: &HirArena) -> Result<(), String> with Alloc + trap {
    for i in 0usize..hir.exprs.len() {
        let e = &hir.exprs[i];
        if e.mode != HirMode::Exec {
            continue;
        }
        if x64_untyped_int_method(hir, HirExprId(u32::truncate(i))) {
            return x64_reject("an integer method whose possibly signed result has no known type");
        }
        match &e.kind {
            HirExprKind::TryOp { .. } => { return x64_reject("`?` (the early return is dropped)"); }
            HirExprKind::Handle { .. } => { return x64_reject("`handle` (the handlers are dropped)"); }
            HirExprKind::Perform { .. } => { return x64_reject("an effect operation (it is dropped)"); }
            HirExprKind::Closure { .. } => { return x64_reject("a closure (it becomes `()`)"); }
            HirExprKind::Unary { op: HirUnOp::Neg, operand, .. } => {
                // `-x` is lowered as `0 - x`, which traps when `x` is the literal of `MIN`. The
                // elaboration takes the literal as it is when its own type is that signed type.
                if (operand.index() as usize) < hir.exprs.len() {
                    if let HirExprKind::LitInt { value, .. } = &hir.exprs[operand.index() as usize].kind {
                        let (signed, bits) = x64_int(hir, e.ty);
                        let (lit_signed, lit_bits) = x64_int(hir, hir.exprs[operand.index() as usize].ty);
                        if signed && (*value).cast_unsigned() == 1u64 << (bits - 1u32) && !(lit_signed && lit_bits == bits) {
                            return x64_reject("`-` before a literal of a signed type's `MIN` that is typed differently (it traps)");
                        }
                    }
                }
            }
            HirExprKind::Error => { return x64_reject("an expression the front end could not lower"); }
            HirExprKind::LitBool(_) => {
                if (e.ty.index() as usize) < hir.types.len() {
                    match &hir.types[e.ty.index() as usize] {
                        HirType::Bool => {}
                        HirType::Error => {}
                        _ => { return x64_reject("a literal or expression that is lowered to `true` (byte literals among them)"); }
                    }
                }
            }
            HirExprKind::For { iter_expr, .. } => {
                if (iter_expr.index() as usize) < hir.exprs.len() {
                    match &hir.exprs[iter_expr.index() as usize].kind {
                        HirExprKind::Slice { lo, hi, inclusive, .. } => {
                            x64_guard_range(hir, *lo, *hi, *inclusive)?;
                        }
                        _ => { return x64_reject("`for` over anything but a range `a..b` (the body never runs)"); }
                    }
                }
            }
            HirExprKind::Match { arms, .. } => {
                for k in 0usize..arms.len() {
                    if arms[k].guard.is_some() {
                        return x64_reject("a `match` guard (it is ignored)");
                    }
                    if arms.len() > 1usize && x64_product_pat(hir, arms[k].pat) {
                        return x64_reject("several `match` arms on a tuple or struct (it switches on the first component)");
                    }
                }
            }
            _ => {}
        }
    }
    Result::Ok(())
}

fn x64_guard_pats(hir: &HirArena) -> Result<(), String> with Alloc + trap {
    for i in 0usize..hir.pats.len() {
        let p = &hir.pats[i];
        if p.mode != HirMode::Exec {
            continue;
        }
        match &p.kind {
            HirPatKind::Wild => {
                // `lower_pat` turns literal, range and constant patterns into a refutable `_`.
                if p.is_refutable {
                    return x64_reject("a literal, range or constant pattern (it matches everything)");
                }
            }
            HirPatKind::Or(_) => { return x64_reject("an or-pattern `a | b`"); }
            HirPatKind::Slice { .. } => { return x64_reject("a slice pattern"); }
            HirPatKind::Ref(_) => { return x64_reject("a `&` pattern"); }
            HirPatKind::Binding { subpat, .. } => {
                if subpat.is_some() {
                    return x64_reject("an `@` pattern (its sub-pattern is not checked)");
                }
            }
            HirPatKind::Tuple(ps) => {
                for k in 0usize..ps.len() {
                    if !x64_simple_pat(hir, ps[k]) {
                        return x64_reject("a nested pattern (it is not checked)");
                    }
                }
            }
            HirPatKind::Variant { fields, .. } => {
                for k in 0usize..fields.len() {
                    if !x64_simple_pat(hir, fields[k]) {
                        return x64_reject("a nested pattern (it is not checked)");
                    }
                }
            }
            HirPatKind::Struct { fields, .. } => {
                for k in 0usize..fields.len() {
                    if !x64_simple_pat(hir, fields[k].1) {
                        return x64_reject("a nested pattern (it is not checked)");
                    }
                }
            }
            _ => {}
        }
    }
    Result::Ok(())
}


/// The source text of `sp`, or the empty string outside the root files.
fn x64_text(srcs: &[String], sp: Span) -> String with Alloc + trap {
    let mut out: Vec<u8> = Vec::new();
    let f = sp.file.0 as usize;
    if f < srcs.len() {
        let bytes = srcs[f].as_bytes();
        let lo = sp.lo as usize;
        let hi = sp.hi as usize;
        if lo <= hi && hi <= bytes.len() {
            for i in lo..hi {
                out.push(bytes[i]);
            }
        }
    }
    match String::from_utf8(out) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

/// Whether `..` only ends a tuple pattern: anywhere else the later positions shift down.
fn x64_rest_ok(elems: &Vec<PatElem>) -> bool with trap {
    for k in 0usize..elems.len() {
        if let PatElem::Rest { binding, .. } = &elems[k] {
            if binding.is_some() || k + 1usize != elems.len() {
                return false;
            }
        }
    }
    true
}

/// Whether the label of a `break` or `continue` at `at` is on the innermost loop around it, which
/// is the only target `lower_hir` keeps.
fn x64_label_is_innermost(ast: &AstArena, srcs: &[String], at: Span, label: Span) -> bool
    with Alloc + trap
{
    let exprs = ast.exprs.as_slice();
    let mut inner: usize = exprs.len();
    for i in 0usize..exprs.len() {
        let is_loop = match &exprs[i].kind {
            ExprKind::Loop { .. } => true,
            ExprKind::While { .. } => true,
            ExprKind::For { .. } => true,
            _ => false,
        };
        let sp = exprs[i].span;
        if is_loop && sp.file.0 == at.file.0 && sp.lo <= at.lo && at.hi <= sp.hi {
            if inner == exprs.len() || exprs[inner].span.lo < sp.lo {
                inner = i;
            }
        }
    }
    let name = x64_text(srcs, label);
    for i in 0usize..exprs.len() {
        if let ExprKind::Labeled { label: outer, body } = &exprs[i].kind {
            if (body.raw as usize) == inner && x64_text(srcs, *outer).as_str() == name.as_str() {
                return true;
            }
        }
    }
    false
}

/// The rules that need names (loop labels, constants) or the written form of a record literal or
/// tuple pattern, which HIR no longer has. Record fields themselves are placed by name by
/// `lower_hir`, and `elab::unfaithful` refuses what it cannot place.
fn x64_guard_ast(ast: &AstArena, srcs: &[String]) -> Result<(), String>
    with Alloc + trap
{
    let exprs = ast.exprs.as_slice();
    for i in 0usize..exprs.len() {
        if (exprs[i].span.file.0 as usize) >= srcs.len() {
            continue;
        }
        let jump = match &exprs[i].kind {
            ExprKind::Break { label, .. } => *label,
            ExprKind::Continue { label } => *label,
            _ => Option::None,
        };
        if let Option::Some(label) = jump {
            if !x64_label_is_innermost(ast, srcs, exprs[i].span, label) {
                return x64_reject("`break` or `continue` to an outer loop or block (the label is dropped)");
            }
        }
        if let ExprKind::StructLit { base, .. } = &exprs[i].kind {
            if let Option::Some(b) = base {
                let plain = match ast.exprs.get(*b) {
                    Option::Some(be) => match &be.kind {
                        ExprKind::Path(_) => true,
                        _ => false,
                    },
                    Option::None => false,
                };
                if !plain {
                    return x64_reject("`..base` with a computed base (it is evaluated once per copied field)");
                }
            }
        }
    }
    let mut consts: Vec<String> = Vec::new();
    let items = ast.items.as_slice();
    for i in 0usize..items.len() {
        if let ItemKind::Const(c) = &items[i].kind {
            if let DeclIdent::Ident(sp) = &c.name {
                consts.push(x64_text(srcs, *sp));
            }
        }
    }
    let pats = ast.pats.as_slice();
    for i in 0usize..pats.len() {
        if (pats[i].span.file.0 as usize) >= srcs.len() {
            continue;
        }
        match &pats[i].kind {
            PatKind::Ident { name, .. } => {
                let text = x64_text(srcs, *name);
                for k in 0usize..consts.len() {
                    if consts[k].as_str() == text.as_str() {
                        return x64_reject("a constant used as a pattern (it binds a new variable instead)");
                    }
                }
            }
            PatKind::Tuple(elems) => {
                if !x64_rest_ok(elems) {
                    return x64_reject("`..` before the end of a tuple pattern (later positions shift)");
                }
            }
            PatKind::TupleStruct { elems, .. } => {
                if !x64_rest_ok(elems) {
                    return x64_reject("`..` before the end of a tuple pattern (later positions shift)");
                }
            }
            _ => {}
        }
    }
    Result::Ok(())
}

/// Whether `lower_hir` can read the array length `eid`: it evaluates literals joined by `+`, `-`
/// and `*`, and takes anything else (a named `const`, a division) to be 0.
fn x64_literal_len(ast: &AstArena, eid: ExprId, depth: u32) -> bool
    with trap
    decreases depth
{
    if depth == 0u32 {
        return false;
    }
    match ast.exprs.get(eid) {
        Option::None => false,
        Option::Some(e) => match &e.kind {
            ExprKind::Lit(LitAst::Int { neg: false, data }) => data.value_u64.is_some(),
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul => {
                    x64_literal_len(ast, *lhs, depth - 1u32) && x64_literal_len(ast, *rhs, depth - 1u32)
                }
                _ => false,
            },
            _ => false,
        },
    }
}

/// Statements that are dropped and array lengths that are misread.
fn x64_guard_forms(ast: &AstArena, srcs: &[String]) -> Result<(), String> with Alloc + trap {
    let stmts = ast.stmts.as_slice();
    for i in 0usize..stmts.len() {
        if (stmts[i].span.file.0 as usize) >= srcs.len() {
            continue;
        }
        match &stmts[i].kind {
            StmtKind::Defer(_) => { return x64_reject("`defer` (the block never runs)"); }
            StmtKind::LocalItem(_) => {
                return x64_reject("an item inside a function body (a local `const` reads as 0)");
            }
            _ => {}
        }
    }
    let message = "an array length that is not a literal expression (it is read as 0)";
    let types = ast.types.as_slice();
    for i in 0usize..types.len() {
        if (types[i].span.file.0 as usize) < srcs.len() {
            if let TypeKind::Array(_, len) = &types[i].kind {
                if !x64_literal_len(ast, *len, 8u32) {
                    return x64_reject(message);
                }
            }
        }
    }
    let exprs = ast.exprs.as_slice();
    for i in 0usize..exprs.len() {
        if (exprs[i].span.file.0 as usize) < srcs.len() {
            if let ExprKind::Repeat { count, .. } = &exprs[i].kind {
                if !x64_literal_len(ast, *count, 8u32) {
                    return x64_reject(message);
                }
            }
        }
    }
    Result::Ok(())
}

fn x64_is_mut_ty(hir: &HirArena, ty: HirTyId) -> bool with trap {
    if (ty.index() as usize) >= hir.types.len() {
        return false;
    }
    match &hir.types[ty.index() as usize] {
        HirType::MutRef(_) => true,
        _ => false,
    }
}

fn x64_is_fn(hir: &HirArena, item: HirItemId) -> bool with trap {
    if (item.index() as usize) >= hir.items.len() {
        return false;
    }
    match &hir.items[item.index() as usize].kind {
        HirItemKind::Fn { .. } => true,
        _ => false,
    }
}

/// Whether the `k`-th parameter of `callee` is `&mut`, so that its argument is written back.
fn x64_mut_param(hir: &HirArena, callee: HirItemId, k: usize) -> bool with trap {
    if (callee.index() as usize) >= hir.items.len() {
        return false;
    }
    match &hir.items[callee.index() as usize].kind {
        HirItemKind::Fn { params, .. } => {
            k < params.len() && (params[k].index() as usize) < hir.locals.len()
                && x64_is_mut_ty(hir, hir.locals[params[k].index() as usize].ty)
        }
        _ => false,
    }
}

/// The local a place starts from, or `Option::None` for anything that is not a chain of fields,
/// elements and dereferences of a local.
fn x64_root(hir: &HirArena, e: HirExprId) -> Option<usize> with trap {
    let mut cur = e;
    for _step in 0usize..64usize {
        if (cur.index() as usize) >= hir.exprs.len() {
            return Option::None;
        }
        match &hir.exprs[cur.index() as usize].kind {
            HirExprKind::Local(lid) => { return Option::Some(lid.index() as usize); }
            HirExprKind::Field { base, .. } => { cur = *base; }
            HirExprKind::Index { base, .. } => { cur = *base; }
            HirExprKind::Unary { op: HirUnOp::Deref | HirUnOp::MutRef, operand, .. } => { cur = *operand; }
            _ => { return Option::None; }
        }
    }
    Option::None
}

/// Whether a place goes through an element of an array.
fn x64_indexed(hir: &HirArena, e: HirExprId) -> bool with trap {
    let mut cur = e;
    for _step in 0usize..64usize {
        if (cur.index() as usize) >= hir.exprs.len() {
            return true;
        }
        match &hir.exprs[cur.index() as usize].kind {
            HirExprKind::Field { base, .. } => { cur = *base; }
            HirExprKind::Unary { operand, .. } => { cur = *operand; }
            HirExprKind::Local(_) => { return false; }
            _ => { return true; }
        }
    }
    true
}

/// Whether `e` is written `&mut ..`.
fn x64_is_borrow(hir: &HirArena, e: HirExprId) -> bool with trap {
    if (e.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.exprs[e.index() as usize].kind {
        HirExprKind::Unary { op: HirUnOp::MutRef, .. } => true,
        _ => false,
    }
}

/// Whether `e` is a local that holds a `&mut` reference.
fn x64_ref_local(hir: &HirArena, isref: &Vec<bool>, e: HirExprId) -> bool with trap {
    if (e.index() as usize) >= hir.exprs.len() {
        return false;
    }
    match &hir.exprs[e.index() as usize].kind {
        HirExprKind::Local(lid) => (lid.index() as usize) < isref.len() && isref[lid.index() as usize],
        _ => false,
    }
}

/// Whether `e` is a local declared `&`: one bound to a `&mut` value holds what it borrows, so
/// re-pointing it rebinds it.
fn x64_shared_local(hir: &HirArena, e: HirExprId) -> bool with trap {
    if (e.index() as usize) >= hir.exprs.len() {
        return false;
    }
    let HirExprKind::Local(lid) = &hir.exprs[e.index() as usize].kind else { return false; };
    if (lid.index() as usize) >= hir.locals.len() {
        return false;
    }
    let ty = hir.locals[lid.index() as usize].ty;
    (ty.index() as usize) < hir.types.len() && match &hir.types[ty.index() as usize] {
        HirType::Ref { .. } => true,
        _ => false,
    }
}

/// Whether the value of `e` is a `&mut` reference.
fn x64_is_ref(hir: &HirArena, isref: &Vec<bool>, e: HirExprId) -> bool with trap {
    x64_is_borrow(hir, e) || x64_ref_local(hir, isref, e)
}

/// Whether writing the place `e` runs no side effect twice. The elaboration evaluates an index again
/// when a field or element of it is written, and once more when the old value is read (`again`: a
/// compound assignment or a `&mut` argument).
fn x64_reeval_ok(hir: &HirArena, e: HirExprId, again: bool) -> bool with trap {
    let mut cur = e;
    let mut below = false;
    for _step in 0usize..64usize {
        if (cur.index() as usize) >= hir.exprs.len() {
            return false;
        }
        match &hir.exprs[cur.index() as usize].kind {
            HirExprKind::Index { base, index } => {
                if (again || below) && !expr_is_repeatable(hir, *index, 32u32) {
                    return false;
                }
                below = true;
                cur = *base;
            }
            HirExprKind::Field { base, .. } => { below = true; cur = *base; }
            HirExprKind::Unary { operand, .. } => { cur = *operand; }
            _ => { return true; }
        }
    }
    false
}

/// Adds the expressions directly below `e`, ghost arguments excepted.
fn x64_children(hir: &HirArena, e: HirExprId, out: &mut Vec<HirExprId>) with Alloc + trap {
    if (e.index() as usize) >= hir.exprs.len() {
        return;
    }
    match &hir.exprs[e.index() as usize].kind {
        HirExprKind::Call { args, .. } => {
            for k in 0usize..args.len() {
                if !args[k].1 {
                    out.push(args[k].0);
                }
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            out.push(*callee_expr);
            for k in 0usize..args.len() {
                if !args[k].1 {
                    out.push(args[k].0);
                }
            }
        }
        HirExprKind::Binary { lhs, rhs, .. } => { out.push(*lhs); out.push(*rhs); }
        HirExprKind::Assign { lhs, rhs, .. } => { out.push(*lhs); out.push(*rhs); }
        HirExprKind::Unary { operand, .. } => { out.push(*operand); }
        HirExprKind::Cast { expr, .. } => { out.push(*expr); }
        HirExprKind::Narrow { expr, .. } => { out.push(*expr); }
        HirExprKind::Index { base, index } => { out.push(*base); out.push(*index); }
        HirExprKind::Slice { base, lo, hi, .. } => {
            out.push(*base);
            if let Option::Some(x) = lo {
                out.push(*x);
            }
            if let Option::Some(x) = hi {
                out.push(*x);
            }
        }
        HirExprKind::Field { base, .. } => { out.push(*base); }
        HirExprKind::StructLit { fields, .. } => {
            for k in 0usize..fields.len() {
                out.push(fields[k].1);
            }
        }
        HirExprKind::TupleLit(es) => {
            for k in 0usize..es.len() {
                out.push(es[k]);
            }
        }
        HirExprKind::ArrayLit(es) => {
            for k in 0usize..es.len() {
                out.push(es[k]);
            }
        }
        HirExprKind::Repeat { elem, .. } => { out.push(*elem); }
        HirExprKind::Block { stmts, tail } => {
            for k in 0usize..stmts.len() {
                if (stmts[k].index() as usize) < hir.stmts.len() {
                    match &hir.stmts[stmts[k].index() as usize].kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            out.push(*init);
                            if let Option::Some(x) = else_block {
                                out.push(*x);
                            }
                        }
                        HirStmtKind::Expr { expr, .. } => { out.push(*expr); }
                        _ => {}
                    }
                }
            }
            if let Option::Some(t) = tail {
                out.push(*t);
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            out.push(*cond);
            out.push(*then_branch);
            if let Option::Some(x) = else_branch {
                out.push(*x);
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            out.push(*scrutinee);
            for k in 0usize..arms.len() {
                out.push(arms[k].body);
            }
        }
        HirExprKind::Loop { body, .. } => { out.push(*body); }
        HirExprKind::While { cond, body, .. } => { out.push(*cond); out.push(*body); }
        HirExprKind::For { iter_expr, body, .. } => { out.push(*iter_expr); out.push(*body); }
        HirExprKind::Return { value } => {
            if let Option::Some(x) = value {
                out.push(*x);
            }
        }
        HirExprKind::Break { value, .. } => {
            if let Option::Some(x) = value {
                out.push(*x);
            }
        }
        _ => {}
    }
}

/// Adds the locals whose places `e` itself writes: an assignment target, a `&mut` borrow or the
/// argument of a `&mut` parameter.
fn x64_own_writes(hir: &HirArena, e: HirExprId, out: &mut Vec<usize>) with Alloc + trap {
    if (e.index() as usize) >= hir.exprs.len() {
        return;
    }
    match &hir.exprs[e.index() as usize].kind {
        HirExprKind::Assign { lhs, .. } => {
            if let Option::Some(r) = x64_root(hir, *lhs) {
                out.push(r);
            }
        }
        HirExprKind::Unary { op: HirUnOp::MutRef, operand, .. } => {
            if let Option::Some(r) = x64_root(hir, *operand) {
                out.push(r);
            }
        }
        HirExprKind::Call { callee, args, .. } => {
            for k in 0usize..args.len() {
                if !args[k].1 && x64_mut_param(hir, *callee, k) {
                    if let Option::Some(r) = x64_root(hir, args[k].0) {
                        out.push(r);
                    }
                }
            }
        }
        _ => {}
    }
}

/// `e` and everything below it. An empty list means there was too much of it to follow.
fn x64_subtree(hir: &HirArena, e: HirExprId) -> Vec<HirExprId> with Alloc + trap {
    let mut all: Vec<HirExprId> = Vec::new();
    all.push(e);
    let mut at: usize = 0usize;
    for _step in 0usize..(2usize * hir.exprs.len() + 1usize) {
        if at >= all.len() {
            return all;
        }
        let id = all[at];
        x64_children(hir, id, &mut all);
        at += 1usize;
    }
    let none: Vec<HirExprId> = Vec::new();
    none
}

/// The local a `let r = &mut ..` chain ends in.
fn x64_resolve(root_of: &Vec<usize>, local: usize) -> usize with trap {
    let mut cur = local;
    for _step in 0usize..64usize {
        if cur >= root_of.len() || root_of[cur] == cur {
            return cur;
        }
        cur = root_of[cur];
    }
    cur
}

fn x64_member(list: &Vec<usize>, x: usize) -> bool with trap {
    for k in 0usize..list.len() {
        if list[k] == x {
            return true;
        }
    }
    false
}

/// The locals a pattern binds.
fn x64_bindings(hir: &HirArena, pat: HirPatId) -> Vec<usize> with Alloc + trap {
    let mut out: Vec<usize> = Vec::new();
    let mut work: Vec<HirPatId> = Vec::new();
    work.push(pat);
    let mut at: usize = 0usize;
    for _step in 0usize..(hir.pats.len() + 1usize) {
        if at >= work.len() {
            break;
        }
        let id = work[at];
        at += 1usize;
        if (id.index() as usize) >= hir.pats.len() {
            continue;
        }
        match &hir.pats[id.index() as usize].kind {
            HirPatKind::Binding { local, subpat, .. } => {
                if (local.index() as usize) < hir.locals.len() {
                    out.push(local.index() as usize);
                }
                if let Option::Some(s) = subpat {
                    work.push(*s);
                }
            }
            HirPatKind::Tuple(ps) => {
                for k in 0usize..ps.len() {
                    work.push(ps[k]);
                }
            }
            HirPatKind::Or(ps) => {
                for k in 0usize..ps.len() {
                    work.push(ps[k]);
                }
            }
            HirPatKind::Struct { fields, .. } => {
                for k in 0usize..fields.len() {
                    work.push(fields[k].1);
                }
            }
            HirPatKind::Variant { fields, .. } => {
                for k in 0usize..fields.len() {
                    work.push(fields[k]);
                }
            }
            HirPatKind::Ref(p) => { work.push(*p); }
            _ => {}
        }
    }
    out
}

/// Arguments are copied in from left to right and written back in that order after the call.
fn x64_guard_call(
    hir: &HirArena,
    callee: HirItemId,
    args: &Vec<(HirExprId, bool)>,
    isref: &Vec<bool>,
    root_of: &Vec<usize>,
) -> Result<(), String> with Alloc + trap {
    for k in 0usize..args.len() {
        if args[k].1 {
            continue;
        }
        if x64_mut_param(hir, callee, k) {
            if x64_root(hir, args[k].0).is_none() {
                return x64_reject("a `&mut` argument that is not a variable, field or element (the write-back is dropped)");
            }
            if !x64_reeval_ok(hir, args[k].0, true) {
                return x64_reject("an index with side effects in a `&mut` argument (it runs twice)");
            }
        } else if !x64_is_fn(hir, callee) && x64_is_ref(hir, isref, args[k].0) {
            return x64_reject("a `&mut` reference stored in a value (writes through it are lost)");
        }
    }
    for i in 0usize..args.len() {
        if args[i].1 || !x64_mut_param(hir, callee, i) {
            continue;
        }
        let root = match x64_root(hir, args[i].0) {
            Option::Some(r) => x64_resolve(root_of, r),
            Option::None => { continue; }
        };
        // The locals its indices read, which are read again for the write-back.
        let mut used: Vec<usize> = Vec::new();
        let place = x64_subtree(hir, args[i].0);
        for p in 0usize..place.len() {
            if (place[p].index() as usize) < hir.exprs.len() {
                if let HirExprKind::Index { index, .. } = &hir.exprs[place[p].index() as usize].kind {
                    let under = x64_subtree(hir, *index);
                    for u in 0usize..under.len() {
                        if (under[u].index() as usize) < hir.exprs.len() {
                            if let HirExprKind::Local(lid) = &hir.exprs[under[u].index() as usize].kind {
                                used.push(x64_resolve(root_of, lid.index() as usize));
                            }
                        }
                    }
                }
            }
        }
        for j in 0usize..args.len() {
            if j == i || args[j].1 {
                continue;
            }
            if x64_mut_param(hir, callee, j) {
                if j < i {
                    if let Option::Some(r) = x64_root(hir, args[j].0) {
                        if x64_member(&used, x64_resolve(root_of, r)) {
                            return x64_reject("an index of a `&mut` argument that the call changes (the write-back goes to another element)");
                        }
                    }
                }
            } else if j > i {
                let under = x64_subtree(hir, args[j].0);
                if under.len() == 0usize {
                    return x64_reject("an argument too large to check after a `&mut` argument");
                }
                let mut writes: Vec<usize> = Vec::new();
                for u in 0usize..under.len() {
                    x64_own_writes(hir, under[u], &mut writes);
                }
                for w in 0usize..writes.len() {
                    let r = x64_resolve(root_of, writes[w]);
                    if r == root || x64_member(&used, r) {
                        return x64_reject("an argument that writes what an earlier `&mut` argument already copied (one of the writes is lost)");
                    }
                }
            }
        }
    }
    Result::Ok(())
}

/// Writes that the elaboration loses, repeats or misplaces. It models `&mut` in two ways: a `let` of
/// `&mut` a variable or field path is an alias (unless the binding is declared `&`), and an argument
/// that is a place is copied in and written back. Every other reference becomes a copy of the value
/// it points at.
fn x64_guard_places(hir: &HirArena) -> Result<(), String> with Alloc + trap {
    let locals = hir.locals.len();
    let mut isref: Vec<bool> = Vec::with_capacity(locals);
    let mut written: Vec<bool> = Vec::with_capacity(locals);
    let mut root_of: Vec<usize> = Vec::with_capacity(locals);
    for l in 0usize..locals {
        isref.push(false);
        written.push(false);
        root_of.push(l);
    }
    for i in 0usize..hir.items.len() {
        if let HirItemKind::Fn { params, .. } = &hir.items[i].kind {
            for k in 0usize..params.len() {
                let p = params[k].index() as usize;
                if p < locals && x64_is_mut_ty(hir, hir.locals[p].ty) {
                    isref[p] = true;
                }
            }
        }
    }
    for i in 0usize..hir.stmts.len() {
        if let HirStmtKind::Let { pat, init, .. } = &hir.stmts[i].kind {
            if x64_is_borrow(hir, *init) {
                let bound = x64_bindings(hir, *pat);
                for b in 0usize..bound.len() {
                    isref[bound[b]] = true;
                    if !x64_indexed(hir, *init) {
                        if let Option::Some(r) = x64_root(hir, *init) {
                            root_of[bound[b]] = r;
                        }
                    }
                }
            }
        }
    }
    // Bindings taken from a reference are references too.
    let mut settled = false;
    for _round in 0usize..8usize {
        let mut found: Vec<usize> = Vec::new();
        for i in 0usize..hir.exprs.len() {
            if let HirExprKind::Match { scrutinee, arms } = &hir.exprs[i].kind {
                if x64_is_ref(hir, &isref, *scrutinee) {
                    for a in 0usize..arms.len() {
                        let bound = x64_bindings(hir, arms[a].pat);
                        for b in 0usize..bound.len() {
                            found.push(bound[b]);
                        }
                    }
                }
            }
        }
        for i in 0usize..hir.stmts.len() {
            if let HirStmtKind::Let { pat, init, .. } = &hir.stmts[i].kind {
                if x64_is_ref(hir, &isref, *init) {
                    let bound = x64_bindings(hir, *pat);
                    for b in 0usize..bound.len() {
                        found.push(bound[b]);
                    }
                }
            }
        }
        let mut changed = false;
        for f in 0usize..found.len() {
            if !isref[found[f]] {
                isref[found[f]] = true;
                changed = true;
            }
        }
        if !changed {
            settled = true;
            break;
        }
    }
    if !settled {
        return x64_reject("`&mut` references rebound through many patterns");
    }
    for i in 0usize..hir.exprs.len() {
        if hir.exprs[i].mode == HirMode::Exec {
            let mut writes: Vec<usize> = Vec::new();
            x64_own_writes(hir, hir.exprs[i].id, &mut writes);
            for w in 0usize..writes.len() {
                if writes[w] < locals {
                    written[writes[w]] = true;
                }
            }
        }
    }
    let moved = "a `&mut` reference passed on as a value (writes through it are lost)";
    for i in 0usize..hir.exprs.len() {
        let e = &hir.exprs[i];
        if e.mode != HirMode::Exec {
            continue;
        }
        match &e.kind {
            HirExprKind::Assign { lhs, rhs, compound } => {
                if x64_root(hir, *lhs).is_none() {
                    return x64_reject("assignment to anything but a variable, field or element, destructuring among them (it is dropped)");
                }
                if compound.is_none() && x64_ref_local(hir, &isref, *lhs) && x64_is_ref(hir, &isref, *rhs)
                    && !x64_shared_local(hir, *lhs) {
                    return x64_reject("re-pointing a `&mut` binding (it writes through it instead)");
                }
                if !x64_reeval_ok(hir, *lhs, compound.is_some()) {
                    return x64_reject("an index with side effects in an assigned place (it runs twice)");
                }
            }
            HirExprKind::Call { callee, args, .. } => {
                x64_guard_call(hir, *callee, args, &isref, &root_of)?;
            }
            HirExprKind::Block { tail, .. } => {
                if let Option::Some(t) = tail {
                    if x64_is_ref(hir, &isref, *t) {
                        return x64_reject(moved);
                    }
                }
            }
            HirExprKind::Match { scrutinee, arms } => {
                for a in 0usize..arms.len() {
                    if x64_is_ref(hir, &isref, arms[a].body) {
                        return x64_reject(moved);
                    }
                    if x64_is_ref(hir, &isref, *scrutinee) {
                        let bound = x64_bindings(hir, arms[a].pat);
                        for b in 0usize..bound.len() {
                            if written[bound[b]] {
                                return x64_reject("a write through a pattern binding of a `&mut` value (the binding is a copy)");
                            }
                        }
                    }
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for k in 0usize..fields.len() {
                    if x64_is_ref(hir, &isref, fields[k].1) {
                        return x64_reject(moved);
                    }
                }
            }
            HirExprKind::TupleLit(es) => {
                for k in 0usize..es.len() {
                    if x64_is_ref(hir, &isref, es[k]) {
                        return x64_reject(moved);
                    }
                }
            }
            HirExprKind::ArrayLit(es) => {
                for k in 0usize..es.len() {
                    if x64_is_ref(hir, &isref, es[k]) {
                        return x64_reject(moved);
                    }
                }
            }
            _ => {}
        }
    }
    for i in 0usize..hir.stmts.len() {
        if hir.stmts[i].mode != HirMode::Exec {
            continue;
        }
        if let HirStmtKind::Let { pat, ascribed_ty, init, else_block, .. } = &hir.stmts[i].kind {
            let by_value = match ascribed_ty {
                Option::Some(t) => (t.index() as usize) < hir.types.len()
                    && hir.types[t.index() as usize] != HirType::Error && !x64_is_mut_ty(hir, *t),
                Option::None => false,
            };
            let alias = else_block.is_none() && x64_simple_pat(hir, *pat) && x64_is_borrow(hir, *init)
                && !x64_indexed(hir, *init);
            if x64_is_ref(hir, &isref, *init) && !alias && !by_value {
                let bound = x64_bindings(hir, *pat);
                for b in 0usize..bound.len() {
                    if written[bound[b]] {
                        return x64_reject("a write through a copy of a `&mut` value (`let` aliases only `&mut` a variable or field path)");
                    }
                }
            }
        }
    }
    Result::Ok(())
}

/// Rejects the constructs that would be miscompiled. `srcs` holds the root files, each at the
/// index of its `FileId`.
pub fn x64_guard(hir: &HirArena, ast: &AstArena, srcs: &[String]) -> Result<(), String>
    with Alloc + trap
{
    x64_guard_exprs(hir)?;
    x64_guard_pats(hir)?;
    x64_guard_places(hir)?;
    x64_guard_forms(ast, srcs)?;
    x64_guard_ast(ast, srcs)
}

/// Rejects exec code whose names `lower_hir` resolves wrongly: a path that resolves to nothing is
/// lowered as `0`, and a method looked up by a `Type::name` that another method shares may be the
/// other one. The driver asks after code generation, so that a call to something unresolved is
/// reported as that.
pub fn x64_guard_names(hir: &HirArena) -> Result<(), String> with Alloc + trap {
    for i in 0usize..hir.unresolved_paths.len() {
        let e = hir.unresolved_paths[i].index() as usize;
        if e < hir.exprs.len() && hir.exprs[e].mode == HirMode::Exec {
            return x64_reject("a path it cannot resolve, such as an associated constant or a `const` parameter (it is read as 0)");
        }
    }
    if ambiguous_method_use(hir, false) {
        return x64_reject("a method that shares its `Type::name` with another (the call may reach the other one)");
    }
    Result::Ok(())
}

/// Whether an expression (only exec ones unless `ghost_too`) names a method that shares its
/// `Type::name` with another: `lower_hir` takes the first one, whatever the receiver's type
/// arguments are.
fn ambiguous_method_use(hir: &HirArena, ghost_too: bool) -> bool with trap {
    if hir.ambiguous_methods.len() == 0usize {
        return false;
    }
    for i in 0usize..hir.exprs.len() {
        let e = &hir.exprs[i];
        if !ghost_too && e.mode != HirMode::Exec {
            continue;
        }
        let used = match &e.kind {
            HirExprKind::Call { callee, .. } => Option::Some(*callee),
            HirExprKind::ItemRef { item, .. } => Option::Some(*item),
            _ => Option::None,
        };
        if let Option::Some(item) = used {
            for k in 0usize..hir.ambiguous_methods.len() {
                if hir.ambiguous_methods[k].index() == item.index() {
                    return true;
                }
            }
        }
    }
    false
}
