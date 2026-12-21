//! Constructs elaboration does not carry into Core0 faithfully (`compiler/elab/unfaithful.tl`).
//!
//! Destructors are never called, the C back end reads a returned value only after the `defer`
//! blocks have run and an operand's local only after later operands have, it guesses types the
//! source leaves to inference, and a `&mut` borrow is written back only where elaboration knows the
//! place. A unit where that can change behaviour was neither verified nor compiled as written, so
//! it must not pass. Delete each check once the reason for it is gone.

use compiler::elab::kernel_contract::{assigned_base_local, push_children};
use compiler::front::hir::{
    HirArena, HirBinOp, HirExprId, HirExprKind, HirGenericId, HirGenericKind, HirItemId, HirItemKind,
    HirMode, HirPatId, HirPatKind, HirStmtId, HirStmtKind, HirTyId, HirType, HirUnOp, IntKind,
};
use std::alloc::string::String;
use std::alloc::vec::Vec;
use term::names::{Name, NameComponent};

/// The first such construct, or the empty string.
pub fn unfaithful_construct(hir: &HirArena) -> String with Alloc + div {
    for si in 0usize..hir.stmts.len() {
        match &hir.stmts[si].kind {
            HirStmtKind::Defer(body) => {
                if !is_erased_stmt(hir, hir.stmts[si].id) && !is_erased(hir, *body) {
                    return String::from_str("unsupported: a `defer` block with run-time code is refused: the C back end runs it before the returned value is read");
                }
            }
            _ => {}
        }
    }
    let drops = unfaithful_destructor(hir);
    if !drops.is_empty() {
        return drops;
    }
    if has_copied_borrow(hir) {
        return String::from_str("unsupported: this use of `&mut` is elaborated as a copy, so writes through it would be lost");
    }
    if !hir.unplaced_lits.is_empty() {
        return String::from_str("unsupported: a struct literal whose fields cannot be placed in declaration order is not elaborated");
    }
    for i in 0usize..hir.pats.len() {
        match &hir.pats[i].kind {
            HirPatKind::Error => {
                return String::from_str("unsupported: a range, string or constant pattern is not elaborated");
            }
            _ => {}
        }
    }
    let late = late_read(hir);
    if !late.is_empty() {
        return late;
    }
    guessed_type(hir)
}

/// Why a destructor of the crate is refused, or the empty string: elaboration never calls
/// destructors, so one may only release memory.
pub fn unfaithful_destructor(hir: &HirArena) -> String with Alloc + div {
    if working_destructors(hir).len() > 0usize { destructor_message() } else { String::new() }
}

/// `unfaithful_destructor` for the destructors that the functions `roots` may run: those of a type
/// a value there may hold. A value comes from a parameter or from an item an expression names (a
/// callee, a constructed type, a constant or an effect), whose declared types must be known. The
/// inferred types add to them, and an unknown one is passed over, but not where a generic callee
/// returns it. A generic function may hold any type.
pub fn unfaithful_destructor_reached(hir: &HirArena, roots: &Vec<HirItemId>) -> String with Alloc + div {
    let drops = working_destructors(hir);
    if drops.len() == 0usize { return String::new(); }
    let mut bad: Vec<u32> = Vec::new();
    for i in 0usize..drops.len() {
        let HirItemKind::Fn { params, .. } = &hir.item(drops[i]).kind else { return destructor_message(); };
        if params.len() == 0usize { return destructor_message(); }
        match self_item(hir, hir.local(params[0usize]).ty) {
            Option::Some(k) => { bad.push(k); }
            Option::None => { return destructor_message(); }
        }
    }
    let mut declared: Vec<HirTyId> = Vec::new();
    let mut inferred: Vec<HirTyId> = Vec::new();
    // The items named: callees, constructed types, constants and effects.
    let mut items: Vec<HirItemId> = Vec::new();
    let mut exprs: Vec<HirExprId> = Vec::new();
    for r in 0usize..roots.len() {
        let HirItemKind::Fn { mode, params, ret_ty, body, .. } = &hir.item(roots[r]).kind else { continue; };
        if *mode == HirMode::Ghost { continue; }
        for p in 0usize..params.len() {
            if mentions_param(hir, hir.local(params[p]).ty) { return destructor_message(); }
            declared.push(hir.local(params[p]).ty);
        }
        if mentions_param(hir, *ret_ty) { return destructor_message(); }
        declared.push(*ret_ty);
        if let Option::Some(b) = body { exprs.push(hir.body(*b).root); }
    }
    for _step in 0usize..(hir.exprs.len() * 4usize + 64usize) {
        let Option::Some(e) = exprs.pop() else { break; };
        let k = e.index() as usize;
        if k >= hir.exprs.len() || hir.exprs[k].mode == HirMode::Ghost { continue; }
        match &hir.exprs[k].kind {
            HirExprKind::Call { callee: item, ty_args, .. } => {
                items.push(*item);
                for a in 0usize..ty_args.len() { inferred.push(ty_args[a]); }
                if let HirItemKind::Fn { ret_ty, .. } = &hir.item(*item).kind {
                    if mentions_param(hir, *ret_ty) && mentions_error(hir, hir.exprs[k].ty) { return destructor_message(); }
                }
            }
            HirExprKind::ItemRef { item, ty_args } => {
                items.push(*item);
                for a in 0usize..ty_args.len() { inferred.push(ty_args[a]); }
            }
            HirExprKind::StructLit { item, .. } => { items.push(*item); }
            HirExprKind::Perform { effect_id, op_index, .. } => {
                items.push(*effect_id);
                if let HirItemKind::Effect { ops, .. } = &hir.item(*effect_id).kind {
                    if *op_index < ops.len() && mentions_param(hir, ops[*op_index].ret_ty) && mentions_error(hir, hir.exprs[k].ty) { return destructor_message(); }
                }
            }
            HirExprKind::Handle { handled_effects, .. } => {
                for i in 0usize..handled_effects.len() { items.push(handled_effects[i]); }
            }
            _ => {}
        }
        if mentions_param(hir, hir.exprs[k].ty) { return destructor_message(); }
        inferred.push(hir.exprs[k].ty);
        push_children(hir, e, false, &mut exprs);
    }
    let mut seen_item: Vec<bool> = Vec::with_capacity(hir.items.len());
    for _ in 0usize..hir.items.len() { seen_item.push(false); }
    let mut seen_ty: Vec<bool> = Vec::with_capacity(hir.types.len());
    for _ in 0usize..hir.types.len() { seen_ty.push(false); }
    let mut seen_declared: Vec<bool> = Vec::with_capacity(hir.types.len());
    for _ in 0usize..hir.types.len() { seen_declared.push(false); }
    // Each type and item is expanded once; running out of steps refuses.
    let steps = (items.len() + declared.len() + inferred.len() + hir.types.len() + hir.fields.len() + 1024usize) * 16usize;
    for _step in 0usize..steps {
        if let Option::Some(item) = items.pop() {
            let i = item.index() as usize;
            if i >= seen_item.len() || seen_item[i] { continue; }
            seen_item.update(i, |s| { *s = true; });
            for b in 0usize..bad.len() { if bad[b] == item.index() { return destructor_message(); } }
            match &hir.item(item).kind {
                HirItemKind::Fn { params, ret_ty, .. } => {
                    for p in 0usize..params.len() { declared.push(hir.local(params[p]).ty); }
                    declared.push(*ret_ty);
                }
                HirItemKind::Struct { fields, .. } => {
                    for f in 0usize..fields.len() { declared.push(hir.field(fields[f]).ty); }
                }
                HirItemKind::Enum { variants, .. } => {
                    for v in 0usize..variants.len() {
                        let fs = &hir.variant(variants[v]).fields;
                        for f in 0usize..fs.len() { declared.push(hir.field(fs[f]).ty); }
                    }
                }
                HirItemKind::Const { ty, .. } => { declared.push(*ty); }
                HirItemKind::Effect { ops, .. } => {
                    for o in 0usize..ops.len() {
                        for p in 0usize..ops[o].params.len() { declared.push(hir.local(ops[o].params[p]).ty); }
                        declared.push(ops[o].ret_ty);
                    }
                }
                _ => {}
            }
            continue;
        }
        let strict = declared.len() > 0usize;
        let next = if strict { declared.pop() } else { inferred.pop() };
        let Option::Some(t) = next else { return String::new(); };
        let k = t.index() as usize;
        if k >= hir.types.len() || seen_declared[k] || (!strict && seen_ty[k]) { continue; }
        seen_ty.update(k, |s| { *s = true; });
        if strict { seen_declared.update(k, |s| { *s = true; }); }
        let mut parts: Vec<HirTyId> = Vec::new();
        match &hir.types[k] {
            HirType::Adt { item, args } => {
                items.push(*item);
                for a in 0usize..args.len() { parts.push(args[a]); }
            }
            HirType::Slice(x) | HirType::MutRef(x) => { parts.push(*x); }
            HirType::Array { elem, .. } => { parts.push(*elem); }
            HirType::Ref { inner, .. } | HirType::RawPtr { inner, .. } => { parts.push(*inner); }
            HirType::Tuple(ts) => {
                for a in 0usize..ts.len() { parts.push(ts[a]); }
            }
            HirType::Closure { params, ret, .. } => {
                for a in 0usize..params.len() { parts.push(params[a]); }
                parts.push(*ret);
            }
            HirType::Error => { if strict { return destructor_message(); } }
            _ => {}
        }
        for a in 0usize..parts.len() { if strict { declared.push(parts[a]); } else { inferred.push(parts[a]); } }
    }
    destructor_message()
}

/// Whether `t` mentions a type parameter, so that a value of it may have any type.
fn mentions_param(hir: &HirArena, t: HirTyId) -> bool with Alloc + div { mentions(hir, t, false) }

/// Whether some part of `t` is not known.
fn mentions_error(hir: &HirArena, t: HirTyId) -> bool with Alloc + div { mentions(hir, t, true) }

fn mentions(hir: &HirArena, t: HirTyId, error: bool) -> bool with Alloc + div {
    let mut work: Vec<HirTyId> = Vec::new();
    work.push(t);
    for _step in 0usize..256usize {
        let Option::Some(c) = work.pop() else { return false; };
        if (c.index() as usize) >= hir.types.len() { continue; }
        match &hir.types[c.index() as usize] {
            HirType::GenericParam(_) | HirType::AssocType { .. } => { if !error { return true; } }
            HirType::Error => { if error { return true; } }
            HirType::Adt { args, .. } => { for a in 0usize..args.len() { work.push(args[a]); } }
            HirType::Tuple(ts) => { for a in 0usize..ts.len() { work.push(ts[a]); } }
            HirType::Slice(x) | HirType::MutRef(x) => { work.push(*x); }
            HirType::Array { elem, .. } => { work.push(*elem); }
            HirType::Ref { inner, .. } | HirType::RawPtr { inner, .. } => { work.push(*inner); }
            _ => {}
        }
    }
    true
}

fn destructor_message() -> String with Alloc {
    String::from_str("unsupported: a destructor does more than release memory, and elaboration never calls destructors")
}

/// The item of `t` behind any references.
fn self_item(hir: &HirArena, t: HirTyId) -> Option<u32> {
    let mut cur = t;
    for _step in 0usize..8usize {
        if (cur.index() as usize) >= hir.types.len() { return Option::None; }
        match &hir.types[cur.index() as usize] {
            HirType::Ref { inner, .. } => { cur = *inner; }
            HirType::MutRef(inner) => { cur = *inner; }
            HirType::Adt { item, .. } => { return Option::Some(item.index()); }
            _ => { return Option::None; }
        }
    }
    Option::None
}

/// The `drop` methods of trait impls that do more than release memory.
fn working_destructors(hir: &HirArena) -> Vec<HirItemId> with Alloc + div {
    let mut out: Vec<HirItemId> = Vec::new();
    // Trait impls have no item of their own: their methods are listed under `__trait__`.
    for i in 0usize..hir.impl_self_names.len() {
        if hir.impl_self_names[i].1.as_str() != "__trait__" { continue; }
        let id = hir.impl_self_names[i].0;
        let item = hir.item(id);
        if !is_drop_name(&item.name) { continue; }
        if let HirItemKind::Fn { body, .. } = &item.kind {
            if let Option::Some(b) = body {
                if !only_releases(hir, hir.body(*b).root) { out.push(id); }
            }
        }
    }
    out
}

/// The first type the C back end would guess differently from the proof, or the empty string.
///
/// The C back end types an unsuffixed integer literal from the type it expects where the literal
/// stands and makes it an `i32` where it expects none; a `let` without an annotation then takes
/// that type, and a type parameter that nothing fixes becomes `u32`. In the walk, `known` follows
/// the positions where the back end expects the right type and is false wherever that is not sure.
fn guessed_type(hir: &HirArena) -> String with Alloc + div {
    let mut todo: Vec<(HirExprId, bool)> = Vec::new();
    for i in 0usize..hir.items.len() {
        match &hir.items[i].kind {
            HirItemKind::Fn { mode, body, .. } => {
                if *mode == HirMode::Ghost { continue; }
                if let Option::Some(b) = body { todo.push((hir.body(*b).root, true)); }
            }
            HirItemKind::Const { mode, body, .. } => {
                if *mode == HirMode::Ghost { continue; }
                if let Option::Some(b) = body { todo.push((hir.body(*b).root, true)); }
            }
            _ => {}
        }
    }
    for _step in 0usize..(hir.exprs.len() * 8usize + 64usize) {
        let Option::Some(next) = todo.pop() else { return String::new(); };
        let e = next.0;
        let known = next.1;
        let x = hir.expr(e);
        if x.mode == HirMode::Ghost { continue; }
        match &x.kind {
            HirExprKind::LitInt { suffixed, .. } => {
                if !*suffixed && !known && !is_i32(hir, x.ty) {
                    return String::from_str("unsupported: an integer literal without a suffix, where the C back end expects no type and makes it an `i32`");
                }
            }
            HirExprKind::Block { stmts, tail } => {
                for i in 0usize..stmts.len() {
                    let st = hir.stmt(stmts[i]);
                    if st.mode == HirMode::Ghost { continue; }
                    match &st.kind {
                        HirStmtKind::Let { pat, ascribed_ty, init, is_ghost, else_block, .. } => {
                            if *is_ghost { continue; }
                            // A `_` in the annotation leaves the type to the back end too.
                            let annotated = !has_expr(&hir.inferred_inits, *init) && match ascribed_ty {
                                Option::Some(t) => !has_placeholder(hir, *t, 32u32),
                                Option::None => false,
                            };
                            if !annotated && leaves_type_open(hir, *init, 32u32) {
                                return open_type_message();
                            }
                            if annotated || !only_converted(hir, *pat, *init) {
                                todo.push((*init, annotated));
                            }
                            if let Option::Some(b) = else_block { todo.push((*b, false)); }
                        }
                        HirStmtKind::Defer(b) => { todo.push((*b, false)); }
                        HirStmtKind::Expr { expr, .. } => { todo.push((*expr, false)); }
                        _ => {}
                    }
                }
                if let Option::Some(t) = tail { todo.push((*t, known)); }
            }
            HirExprKind::Call { callee, args, .. } => {
                for j in 0usize..args.len() {
                    if args[j].1 { continue; }
                    todo.push((args[j].0, typed_by_signature(hir, e, *callee, args, j)));
                }
            }
            HirExprKind::CallValue { callee_expr, args } => {
                // A path call that was not resolved is a "field" of `()`, not a method call.
                let is_method_call = match &hir.expr(*callee_expr).kind {
                    HirExprKind::Field { base, .. } => !is_unit(hir, *base),
                    _ => false,
                };
                if !is_method_call { todo.push((*callee_expr, false)); }
                let typed = is_method_call && !has_closure(hir, args);
                for j in 0usize..args.len() {
                    if args[j].1 { continue; }
                    todo.push((args[j].0, typed && j > 0usize));
                }
            }
            HirExprKind::Perform { effect_id, args, .. } => {
                let it = hir.item(*effect_id);
                let typed = it.generics.is_empty() && !is_named(&it.name, "Fail");
                for j in 0usize..args.len() {
                    if !args[j].1 { todo.push((args[j].0, typed)); }
                }
            }
            HirExprKind::Binary { op, lhs, rhs, .. } => {
                let (l, r) = match op {
                    HirBinOp::And | HirBinOp::Or => (true, true),
                    HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le | HirBinOp::Gt
                    | HirBinOp::Ge => (false, true),
                    _ => (known, true),
                };
                todo.push((*lhs, l));
                todo.push((*rhs, r));
            }
            HirExprKind::Unary { op, operand, .. } => {
                let inner = match op {
                    HirUnOp::Neg | HirUnOp::Not => known,
                    _ => false,
                };
                todo.push((*operand, inner));
            }
            HirExprKind::Assign { lhs, rhs, .. } => {
                todo.push((*lhs, false));
                todo.push((*rhs, true));
            }
            HirExprKind::StructLit { item, fields } => {
                let it = hir.item(*item);
                // Only a plain struct types its fields by itself.
                let plain = it.generics.is_empty() && match &it.kind {
                    HirItemKind::Struct { .. } => true,
                    _ => false,
                };
                for i in 0usize..fields.len() { todo.push((fields[i].1, known || plain)); }
            }
            HirExprKind::TupleLit(es) => {
                for i in 0usize..es.len() { todo.push((es[i], known)); }
            }
            HirExprKind::ArrayLit(es) => {
                // The first element types the others.
                for i in 0usize..es.len() { todo.push((es[i], known || i > 0usize)); }
            }
            HirExprKind::Repeat { elem, .. } => { todo.push((*elem, known)); }
            HirExprKind::If { cond, then_branch, else_branch } => {
                todo.push((*cond, true));
                todo.push((*then_branch, known));
                if let Option::Some(b) = else_branch { todo.push((*b, known)); }
            }
            HirExprKind::Match { scrutinee, arms } => {
                if leaves_type_open(hir, *scrutinee, 32u32) { return open_type_message(); }
                todo.push((*scrutinee, false));
                for i in 0usize..arms.len() {
                    if let Option::Some(g) = arms[i].guard { todo.push((g, true)); }
                    todo.push((arms[i].body, known));
                }
            }
            HirExprKind::For { iter_expr, body, .. } => {
                let range = match &hir.expr(*iter_expr).kind {
                    HirExprKind::Slice { base, lo, hi, .. } => {
                        if let HirExprKind::LitBool(_) = &hir.expr(*base).kind {
                            // The lower bound types the upper one.
                            if let Option::Some(b) = lo { todo.push((*b, false)); }
                            if let Option::Some(b) = hi { todo.push((*b, true)); }
                            true
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
                if !range {
                    if leaves_type_open(hir, *iter_expr, 32u32) { return open_type_message(); }
                    todo.push((*iter_expr, false));
                }
                todo.push((*body, false));
            }
            HirExprKind::Index { base, index } => {
                todo.push((*base, false));
                todo.push((*index, true));
            }
            HirExprKind::Slice { base, lo, hi, .. } => {
                todo.push((*base, false));
                if let Option::Some(b) = lo { todo.push((*b, true)); }
                if let Option::Some(b) = hi { todo.push((*b, true)); }
            }
            HirExprKind::While { cond, body, .. } => {
                todo.push((*cond, true));
                todo.push((*body, false));
            }
            HirExprKind::Return { value } => {
                if let Option::Some(v) = value { todo.push((*v, true)); }
            }
            _ => {
                let mut kids: Vec<HirExprId> = Vec::new();
                push_children(hir, e, false, &mut kids);
                for i in 0usize..kids.len() { todo.push((kids[i], false)); }
            }
        }
    }
    String::from_str("unsupported: the types in this unit could not be checked against the C back end's")
}

fn open_type_message() -> String with Alloc {
    String::from_str("unsupported: a value whose type needs an annotation: the C back end guesses the type parameters that nothing fixes")
}

/// Whether `e` leaves a type parameter for its context to fix: a constructor of a generic enum
/// whose payload does not mention each one, or a generic call whose arguments do not.
fn leaves_type_open(hir: &HirArena, e: HirExprId, fuel: u32) -> bool with Alloc + div {
    if fuel == 0u32 { return true; }
    let deeper = fuel - 1u32;
    match &hir.expr(e).kind {
        HirExprKind::StructLit { item, fields } => {
            let it = hir.item(*item);
            // A plain struct's declared field types fix its values.
            if it.generics.is_empty() {
                if let HirItemKind::Struct { .. } = &it.kind { return false; }
            }
            for i in 0usize..fields.len() {
                if leaves_type_open(hir, fields[i].1, deeper) { return true; }
            }
            if it.generics.is_empty() { return false; }
            let HirItemKind::Enum { variants, .. } = &it.kind else { return false; };
            // The first entry of a variant literal is its tag.
            if fields.is_empty() || fields[0usize].0 >= variants.len() { return true; }
            let payload = &hir.variant(variants[fields[0usize].0]).fields;
            if payload.len() + 1usize != fields.len() { return true; }
            for g in 0usize..it.generics.len() {
                let mut fixed = false;
                for i in 0usize..payload.len() {
                    let ty = hir.field(payload[i]).ty;
                    if mentions_generic(hir, ty, Option::Some(it.generics[g]), 32u32) { fixed = true; }
                }
                if !fixed { return true; }
            }
            false
        }
        HirExprKind::Call { callee, args, .. } => {
            for i in 0usize..args.len() {
                if !args[i].1 && leaves_type_open(hir, args[i].0, deeper) { return true; }
            }
            let it = hir.item(*callee);
            if it.generics.is_empty() { return false; }
            let HirItemKind::Fn { params, .. } = &it.kind else { return true; };
            // A receiver fixes the parameters of its `impl`.
            let mut first = 0usize;
            if has_expr(&hir.method_syntax_calls, e) {
                if let Option::Some(n) = impl_generics_of(hir, *callee) { first = n; }
            }
            for g in first..it.generics.len() {
                if let HirGenericKind::Effect = &hir.generic(it.generics[g]).kind { continue; }
                let mut fixed = false;
                for i in 0usize..params.len() {
                    let ty = hir.local(params[i]).ty;
                    if mentions_generic(hir, ty, Option::Some(it.generics[g]), 32u32) { fixed = true; }
                }
                if !fixed { return true; }
            }
            false
        }
        HirExprKind::TupleLit(es) => {
            for i in 0usize..es.len() {
                if leaves_type_open(hir, es[i], deeper) { return true; }
            }
            false
        }
        HirExprKind::ArrayLit(es) => {
            for i in 0usize..es.len() {
                if leaves_type_open(hir, es[i], deeper) { return true; }
            }
            false
        }
        HirExprKind::Repeat { elem, .. } => leaves_type_open(hir, *elem, deeper),
        HirExprKind::Block { tail, .. } => match tail {
            Option::Some(t) => leaves_type_open(hir, *t, deeper),
            Option::None => false,
        },
        // Branches are merged, so one that fixes the type is enough.
        HirExprKind::If { then_branch, else_branch, .. } => match else_branch {
            Option::Some(b) => {
                leaves_type_open(hir, *then_branch, deeper) && leaves_type_open(hir, *b, deeper)
            }
            Option::None => false,
        },
        HirExprKind::Match { arms, .. } => {
            for i in 0usize..arms.len() {
                if !leaves_type_open(hir, arms[i].body, deeper) { return false; }
            }
            arms.len() > 0usize
        }
        HirExprKind::Unary { operand, .. } => leaves_type_open(hir, *operand, deeper),
        HirExprKind::TryOp { expr, .. } => leaves_type_open(hir, *expr, deeper),
        HirExprKind::Handle { scrutinee, .. } => leaves_type_open(hir, *scrutinee, deeper),
        HirExprKind::CallValue { args, .. } => {
            for i in 0usize..args.len() {
                if !args[i].1 && leaves_type_open(hir, args[i].0, deeper) { return true; }
            }
            false
        }
        HirExprKind::Local(_)
        | HirExprKind::LitInt { .. }
        | HirExprKind::LitBool(_)
        | HirExprKind::LitChar(_)
        | HirExprKind::LitStr(_)
        | HirExprKind::ItemRef { .. }
        | HirExprKind::Field { .. }
        | HirExprKind::Index { .. }
        | HirExprKind::Slice { .. }
        | HirExprKind::Cast { .. }
        | HirExprKind::Narrow { .. }
        | HirExprKind::Binary { .. }
        | HirExprKind::Perform { .. }
        | HirExprKind::Assign { .. }
        | HirExprKind::GhostBlock(_)
        | HirExprKind::Closure { .. } => false,
        // A loop's value, and anything else, is assumed to leave one.
        _ => true,
    }
}

/// Whether type `t` mentions generic parameter `g`, or any generic parameter if `g` is `None`.
fn mentions_generic(hir: &HirArena, t: HirTyId, g: Option<HirGenericId>, fuel: u32) -> bool with div {
    if fuel == 0u32 || (t.index() as usize) >= hir.types.len() { return true; }
    let deeper = fuel - 1u32;
    match &hir.types[t.index() as usize] {
        HirType::GenericParam(p) => match g {
            Option::Some(want) => p.index() == want.index(),
            Option::None => true,
        },
        HirType::AssocType { .. } => true,
        HirType::Slice(i) | HirType::MutRef(i) => mentions_generic(hir, *i, g, deeper),
        HirType::Array { elem, .. } => mentions_generic(hir, *elem, g, deeper),
        HirType::Ref { inner, .. } => mentions_generic(hir, *inner, g, deeper),
        HirType::RawPtr { inner, .. } => mentions_generic(hir, *inner, g, deeper),
        HirType::Tuple(ts) => {
            for i in 0usize..ts.len() {
                if mentions_generic(hir, ts[i], g, deeper) { return true; }
            }
            false
        }
        HirType::Adt { args, .. } => {
            for i in 0usize..args.len() {
                if mentions_generic(hir, args[i], g, deeper) { return true; }
            }
            false
        }
        _ => false,
    }
}

/// Whether the back end types argument `j` of the call `e` from `callee`'s signature: it does so
/// for a free function, and for a method only where it is called as `receiver.method(..)`.
fn typed_by_signature(
    hir: &HirArena,
    e: HirExprId,
    callee: HirItemId,
    args: &Vec<(HirExprId, bool)>,
    j: usize,
) -> bool with div {
    let HirItemKind::Fn { params, .. } = &hir.item(callee).kind else { return false; };
    j < params.len()
        && !has_closure(hir, args)
        && (impl_generics_of(hir, callee).is_none() || has_expr(&hir.method_syntax_calls, e))
        && !mentions_generic(hir, hir.local(params[j]).ty, Option::None, 32u32)
}

/// Whether `pat = init` binds an immutable name to a literal that fits an `i32` and every use of
/// the name converts it straight away, so that the back end's `i32` for it changes no value.
fn only_converted(hir: &HirArena, pat: HirPatId, init: HirExprId) -> bool with Alloc + div {
    let HirExprKind::LitInt { value, .. } = &hir.expr(init).kind else { return false; };
    if *value < 0i64 || *value > 2147483647i64 { return false; }
    let HirPatKind::Binding { local, is_mut, subpat, .. } = &hir.pat(pat).kind else { return false; };
    if *is_mut || subpat.is_some() { return false; }
    let mut converted: Vec<HirExprId> = Vec::new();
    for i in 0usize..hir.exprs.len() {
        match &hir.exprs[i].kind {
            HirExprKind::Cast { expr, .. } => { converted.push(*expr); }
            HirExprKind::Call { callee, args, .. } => {
                for j in 0usize..args.len() {
                    if typed_by_signature(hir, hir.exprs[i].id, *callee, args, j) {
                        converted.push(args[j].0);
                    }
                }
            }
            _ => {}
        }
    }
    for i in 0usize..hir.exprs.len() {
        if hir.exprs[i].mode == HirMode::Ghost { continue; }
        if let HirExprKind::Local(l) = &hir.exprs[i].kind {
            if l.index() == local.index() && !has_expr(&converted, hir.exprs[i].id) { return false; }
        }
    }
    true
}

/// Whether type `t` has a part the source did not write, which lowers to the error type.
fn has_placeholder(hir: &HirArena, t: HirTyId, fuel: u32) -> bool with div {
    if fuel == 0u32 || (t.index() as usize) >= hir.types.len() { return true; }
    let deeper = fuel - 1u32;
    match &hir.types[t.index() as usize] {
        HirType::Error => true,
        HirType::Slice(i) | HirType::MutRef(i) => has_placeholder(hir, *i, deeper),
        HirType::Array { elem, .. } => has_placeholder(hir, *elem, deeper),
        HirType::Ref { inner, .. } => has_placeholder(hir, *inner, deeper),
        HirType::RawPtr { inner, .. } => has_placeholder(hir, *inner, deeper),
        HirType::Tuple(ts) => {
            for i in 0usize..ts.len() {
                if has_placeholder(hir, ts[i], deeper) { return true; }
            }
            false
        }
        HirType::Adt { args, .. } => {
            for i in 0usize..args.len() {
                if has_placeholder(hir, args[i], deeper) { return true; }
            }
            false
        }
        _ => false,
    }
}

fn is_i32(hir: &HirArena, t: HirTyId) -> bool {
    (t.index() as usize) < hir.types.len() && match &hir.types[t.index() as usize] {
        HirType::Int(k) => match k {
            IntKind::I32 => true,
            _ => false,
        },
        _ => false,
    }
}

fn is_unit(hir: &HirArena, e: HirExprId) -> bool {
    match &hir.expr(e).kind {
        HirExprKind::TupleLit(es) => es.is_empty(),
        _ => false,
    }
}

fn has_expr(list: &Vec<HirExprId>, e: HirExprId) -> bool {
    for i in 0usize..list.len() {
        if list[i].index() == e.index() { return true; }
    }
    false
}

fn has_closure(hir: &HirArena, args: &Vec<(HirExprId, bool)>) -> bool {
    for i in 0usize..args.len() {
        if let HirExprKind::Closure { .. } = &hir.expr(args[i].0).kind { return true; }
    }
    false
}

/// If `item` is declared in an `impl`, how many of its generics are the `impl`'s.
fn impl_generics_of(hir: &HirArena, item: HirItemId) -> Option<usize> {
    for i in 0usize..hir.method_impl_generics.len() {
        if hir.method_impl_generics[i].0.index() == item.index() {
            return Option::Some(hir.method_impl_generics[i].1);
        }
    }
    Option::None
}

fn is_named(name: &Name, last: &str) -> bool {
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => s.as_str() == last,
        NameComponent::Num(_) => false,
    }
}

/// The first place where the C back end reads a local after code that Core0 runs later has written
/// it, or the empty string. The C back end passes a local by its place, so an operand that names
/// one is read only when the operation runs, after every later operand.
fn late_read(hir: &HirArena) -> String with Alloc + div {
    for i in 0usize..hir.exprs.len() {
        match hir.exprs[i].mode {
            HirMode::Ghost => { continue; }
            HirMode::Exec => {}
        }
        let mut ops: Vec<HirExprId> = Vec::new();
        match &hir.exprs[i].kind {
            HirExprKind::Call { args, .. } => {
                for a in 0usize..args.len() {
                    if !args[a].1 { ops.push(args[a].0); }
                }
            }
            HirExprKind::Perform { args, .. } => {
                for a in 0usize..args.len() {
                    if !args[a].1 { ops.push(args[a].0); }
                }
            }
            HirExprKind::CallValue { callee_expr, args } => {
                // The callee of a method call is the receiver again, which is `args[0]`.
                match &hir.expr(*callee_expr).kind {
                    HirExprKind::Field { .. } => {}
                    _ => { ops.push(*callee_expr); }
                }
                for a in 0usize..args.len() {
                    if !args[a].1 { ops.push(args[a].0); }
                }
            }
            HirExprKind::Binary { op, lhs, rhs, .. } => {
                // `&&` and `||` decide on their left operand before the right one runs.
                if *op != HirBinOp::And && *op != HirBinOp::Or {
                    ops.push(*lhs);
                    ops.push(*rhs);
                }
            }
            HirExprKind::TupleLit(es) => {
                for a in 0usize..es.len() { ops.push(es[a]); }
            }
            HirExprKind::ArrayLit(es) => {
                for a in 0usize..es.len() { ops.push(es[a]); }
            }
            HirExprKind::StructLit { fields, .. } => {
                for a in 0usize..fields.len() { ops.push(fields[a].1); }
            }
            HirExprKind::Index { base, index } => {
                ops.push(*base);
                ops.push(*index);
            }
            HirExprKind::Slice { base, lo, hi, .. } => {
                ops.push(*base);
                if let Option::Some(x) = lo { ops.push(*x); }
                if let Option::Some(x) = hi { ops.push(*x); }
            }
            HirExprKind::Assign { lhs, rhs, .. } => {
                // The place is computed before the value, which must not change an index in it.
                let written = written_locals(hir, *rhs);
                let mut place = *lhs;
                for _step in 0usize..32usize {
                    match &hir.expr(place).kind {
                        HirExprKind::Index { base, index } => {
                            if meets(&mentioned_locals(hir, *index), &written) {
                                return late_read_message();
                            }
                            place = *base;
                        }
                        HirExprKind::Field { base, .. } => { place = *base; }
                        HirExprKind::Unary { operand, .. } => { place = *operand; }
                        _ => { break; }
                    }
                }
            }
            HirExprKind::Match { scrutinee, arms } => {
                // A later arm binds from the scrutinee's place, read after an earlier guard.
                let read = mentioned_locals(hir, *scrutinee);
                for a in 0usize..arms.len() {
                    if let Option::Some(g) = arms[a].guard {
                        if meets(&read, &written_locals(hir, g)) {
                            return String::from_str("unsupported: a match guard writes what the scrutinee reads: the C back end binds a later arm from the written value");
                        }
                    }
                }
            }
            HirExprKind::For { iter_expr, body, .. } => {
                // An array is iterated in place, not copied.
                let t = hir.expr(*iter_expr).ty.index() as usize;
                if t < hir.types.len() {
                    if let HirType::Array { .. } = &hir.types[t] {
                        if let Option::Some(l) = assigned_base_local(hir, *iter_expr) {
                            let mut arr: Vec<u32> = Vec::new();
                            arr.push(l);
                            if meets(&arr, &written_locals(hir, *body)) {
                                return String::from_str("unsupported: a `for` loop over an array that its body writes: the C back end iterates the array in place");
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        for k in 1usize..ops.len() {
            let written = written_locals(hir, ops[k]);
            if written.len() > 0usize {
                for j in 0usize..k {
                    if meets(&mentioned_locals(hir, ops[j]), &written) {
                        return late_read_message();
                    }
                }
            }
        }
    }
    String::new()
}

fn late_read_message() -> String with Alloc {
    String::from_str("unsupported: a later operand writes a local that an earlier one reads: the C back end reads it after the write")
}

fn meets(a: &Vec<u32>, b: &Vec<u32>) -> bool {
    for i in 0usize..a.len() {
        for j in 0usize..b.len() {
            if a[i] == b[j] { return true; }
        }
    }
    false
}

/// The locals named anywhere in `root`.
fn mentioned_locals(hir: &HirArena, root: HirExprId) -> Vec<u32> with Alloc + div {
    let mut out: Vec<u32> = Vec::new();
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    for _step in 0usize..(hir.exprs.len() * 4usize + 64usize) {
        let Option::Some(e) = stack.pop() else { break; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        if let HirExprKind::Local(l) = &hir.expr(e).kind {
            out.push(l.index());
        }
        push_children(hir, e, false, &mut stack);
    }
    out
}

/// The locals `root` may write: assigned, borrowed `&mut`, passed where the callee takes `&mut`,
/// or the receiver of a method with no `impl` in the unit that is not known to only read it.
fn written_locals(hir: &HirArena, root: HirExprId) -> Vec<u32> with Alloc + div {
    let mut out: Vec<u32> = Vec::new();
    let mut stack: Vec<HirExprId> = Vec::new();
    stack.push(root);
    for _step in 0usize..(hir.exprs.len() * 4usize + 64usize) {
        let Option::Some(e) = stack.pop() else { break; };
        if (e.index() as usize) >= hir.exprs.len() { continue; }
        match &hir.expr(e).kind {
            HirExprKind::Assign { lhs, .. } => {
                if let Option::Some(l) = assigned_base_local(hir, *lhs) { out.push(l); }
            }
            HirExprKind::Unary { op, operand, .. } => {
                if *op == HirUnOp::MutRef {
                    if let Option::Some(l) = assigned_base_local(hir, *operand) { out.push(l); }
                }
            }
            HirExprKind::Call { callee, args, .. } => {
                if let HirItemKind::Fn { params, .. } = &hir.item(*callee).kind {
                    for j in 0usize..args.len() {
                        if j < params.len() && is_mut_ref(hir, hir.local(params[j]).ty.index() as usize) {
                            if let Option::Some(l) = assigned_base_local(hir, args[j].0) { out.push(l); }
                        }
                    }
                }
            }
            HirExprKind::CallValue { callee_expr, args } => {
                if let HirExprKind::Field { field_name, .. } = &hir.expr(*callee_expr).kind {
                    let reads_only = match field_name {
                        Option::Some(n) => is_reading_method(n),
                        Option::None => false,
                    };
                    if !reads_only && args.len() > 0usize {
                        if let Option::Some(l) = assigned_base_local(hir, args[0usize].0) { out.push(l); }
                    }
                }
            }
            _ => {}
        }
        push_children(hir, e, false, &mut stack);
    }
    out
}

fn is_mut_ref(hir: &HirArena, ty: usize) -> bool {
    ty < hir.types.len() && match &hir.types[ty] {
        HirType::MutRef(_) => true,
        _ => false,
    }
}

/// Built-in methods that leave their receiver unchanged.
fn is_reading_method(name: &Name) -> bool {
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => {
            let m = s.as_str();
            m == "len" || m == "is_empty" || m == "get" || m == "view" || m == "as_slice"
                || m == "as_str" || m == "as_bytes" || m == "iter" || m == "clone" || m == "copy"
                || m == "contains" || m == "eq" || m == "ne" || m == "min" || m == "max"
                || m == "abs" || m == "pow" || m == "subrange" || m == "index"
                || m == "cast_signed" || m == "cast_unsigned"
                || m.starts_with("wrapping_") || m.starts_with("checked_")
                || m.starts_with("saturating_") || m.starts_with("overflowing_")
                || m.starts_with("count_") || m.starts_with("leading_")
                || m.starts_with("trailing_") || m.starts_with("is_")
        }
        NameComponent::Num(_) => false,
    }
}

/// Whether some run-time `&mut` value is used where elaboration copies instead of borrowing.
/// It writes back a `&mut` call argument, tracks `let s = &mut place` (no indexing) as an alias,
/// and reads or writes through a named borrow. Everywhere else `&mut` is just the value.
fn has_copied_borrow(hir: &HirArena) -> bool with Alloc + div {
    let n = hir.exprs.len();
    let mut ok: Vec<bool> = Vec::with_capacity(n);
    for _ in 0usize..n { ok.push(false); }
    for i in 0usize..n {
        match &hir.exprs[i].kind {
            HirExprKind::Call { args, .. } => {
                for a in 0usize..args.len() {
                    if is_name_or_borrow(hir, args[a].0, true) { mark(&mut ok, args[a].0); }
                }
            }
            // A call linked into another `--file` file is lowered as a direct call, so its
            // `&mut` results are written back too.
            HirExprKind::CallValue { args, .. } => {
                if hir.linked_call(hir.exprs[i].id).is_some() {
                    for a in 0usize..args.len() {
                        if is_name_or_borrow(hir, args[a].0, true) { mark(&mut ok, args[a].0); }
                    }
                }
            }
            HirExprKind::Unary { op, operand, .. } => {
                if (*op == HirUnOp::Deref || *op == HirUnOp::MutRef) && is_name_or_borrow(hir, *operand, true) {
                    mark(&mut ok, *operand);
                }
            }
            HirExprKind::Field { base, .. } => {
                if is_name_or_borrow(hir, *base, true) { mark(&mut ok, *base); }
            }
            HirExprKind::Index { base, .. } => {
                if is_name_or_borrow(hir, *base, true) { mark(&mut ok, *base); }
            }
            HirExprKind::Match { scrutinee, arms } => {
                // A binding would be a copy of part of the borrowed value.
                let mut binds = false;
                for a in 0usize..arms.len() {
                    if !binds_nothing(hir, arms[a].pat) { binds = true; }
                }
                if !binds && is_name_or_borrow(hir, *scrutinee, true) { mark(&mut ok, *scrutinee); }
            }
            _ => {}
        }
    }
    for si in 0usize..hir.stmts.len() {
        match &hir.stmts[si].kind {
            HirStmtKind::Let { pat, init, else_block, .. } => {
                if else_block.is_none() && (pat.index() as usize) < hir.pats.len() {
                    match &hir.pat(*pat).kind {
                        HirPatKind::Binding { .. } => {
                            if is_name_or_borrow(hir, *init, false) && is_borrow(hir, *init) {
                                mark(&mut ok, *init);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    for i in 0usize..n {
        match hir.exprs[i].mode {
            HirMode::Ghost => { continue; }
            HirMode::Exec => {}
        }
        let t = hir.exprs[i].ty.index() as usize;
        if t >= hir.types.len() || ok[i] { continue; }
        match &hir.types[t] {
            HirType::MutRef(_) => { return true; }
            _ => {}
        }
    }
    false
}

fn binds_nothing(hir: &HirArena, p: HirPatId) -> bool with div {
    match &hir.pat(p).kind {
        HirPatKind::Wild => true,
        HirPatKind::Variant { fields, .. } => {
            for i in 0usize..fields.len() {
                if !binds_nothing(hir, fields[i]) { return false; }
            }
            true
        }
        _ => false,
    }
}

fn mark(ok: &mut Vec<bool>, e: HirExprId) {
    let i = e.index() as usize;
    if i < ok.len() { ok[i] = true; }
}

fn is_borrow(hir: &HirArena, e: HirExprId) -> bool {
    match &hir.expr(e).kind {
        HirExprKind::Unary { op, .. } => *op == HirUnOp::MutRef,
        _ => false,
    }
}

/// A local, or `&mut place`. An `indexed` place is fine as a call argument, not as an alias.
fn is_name_or_borrow(hir: &HirArena, e: HirExprId, indexed: bool) -> bool with div {
    match &hir.expr(e).kind {
        HirExprKind::Local(_) => true,
        HirExprKind::Unary { op, operand, .. } => {
            *op == HirUnOp::MutRef && is_place(hir, *operand, indexed)
        }
        _ => false,
    }
}

fn is_place(hir: &HirArena, e: HirExprId, indexed: bool) -> bool with div {
    match &hir.expr(e).kind {
        HirExprKind::Local(_) => true,
        HirExprKind::Field { base, .. } => is_place(hir, *base, indexed),
        HirExprKind::Index { base, .. } => indexed && is_place(hir, *base, indexed),
        HirExprKind::Unary { op, operand, .. } => {
            (*op == HirUnOp::Deref || *op == HirUnOp::MutRef) && is_place(hir, *operand, indexed)
        }
        _ => false,
    }
}

fn is_drop_name(name: &Name) -> bool {
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => s.as_str() == "drop",
        NameComponent::Num(_) => false,
    }
}

/// Whether an expression is erased, so that skipping it changes nothing at run time.
fn is_erased(hir: &HirArena, e: HirExprId) -> bool with div {
    let x = hir.expr(e);
    match x.mode {
        HirMode::Ghost => { return true; }
        HirMode::Exec => {}
    }
    match &x.kind {
        HirExprKind::GhostBlock(_) => true,
        HirExprKind::Block { stmts, tail } => {
            for i in 0usize..stmts.len() {
                if !is_erased_stmt(hir, stmts[i]) { return false; }
            }
            match tail {
                Option::Some(t) => is_erased(hir, *t),
                Option::None => true,
            }
        }
        _ => false,
    }
}

fn is_erased_stmt(hir: &HirArena, s: HirStmtId) -> bool with div {
    let st = hir.stmt(s);
    match st.mode {
        HirMode::Ghost => { return true; }
        HirMode::Exec => {}
    }
    match &st.kind {
        HirStmtKind::GhostStmt(_) => true,
        HirStmtKind::Assert { .. } => true,
        HirStmtKind::LocalItem(_) => true,
        HirStmtKind::Expr { expr, .. } => is_erased(hir, *expr),
        HirStmtKind::Defer(body) => is_erased(hir, *body),
        HirStmtKind::Let { is_ghost, .. } => *is_ghost,
    }
}

/// Whether a destructor body only takes `self` apart and lets the pieces go, so that never
/// running it merely leaks memory.
fn only_releases(hir: &HirArena, e: HirExprId) -> bool with div {
    if is_erased(hir, e) {
        return true;
    }
    match &hir.expr(e).kind {
        HirExprKind::Local(_) => true,
        HirExprKind::Field { base, .. } => only_releases(hir, *base),
        HirExprKind::TupleLit(parts) => {
            for i in 0usize..parts.len() {
                if !only_releases(hir, parts[i]) { return false; }
            }
            true
        }
        HirExprKind::Block { stmts, tail } => {
            for i in 0usize..stmts.len() {
                if is_erased_stmt(hir, stmts[i]) { continue; }
                let ok = match &hir.stmt(stmts[i]).kind {
                    HirStmtKind::Let { init, else_block, .. } => match else_block {
                        Option::None => only_releases(hir, *init),
                        Option::Some(_) => false,
                    },
                    HirStmtKind::Expr { expr, .. } => only_releases(hir, *expr),
                    _ => false,
                };
                if !ok { return false; }
            }
            match tail {
                Option::Some(t) => only_releases(hir, *t),
                Option::None => true,
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            for i in 0usize..arms.len() {
                match arms[i].guard {
                    Option::Some(_) => { return false; }
                    Option::None => {}
                }
                if !only_releases(hir, arms[i].body) { return false; }
            }
            only_releases(hir, *scrutinee)
        }
        _ => false,
    }
}
