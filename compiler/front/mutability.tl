//! Mutability (`compiler/front/mutability.tl`): a place may be written, or borrowed `&mut`, only
//! when it is reached through a `mut` binding or a `&mut` reference, and never through a `&` one.
//! Raw pointers keep their own rules. The proof takes a `&` reference for a copy of what it names,
//! and the x86_64 back end passes a copy, so a write through one would be lost in both while the
//! C back end would make it.
//!
//! Checked are assignment and compound assignment (statements, and arm and closure bodies),
//! `&mut e`, and a call of a method taking `&mut self`, which borrows its receiver as `&mut e`
//! does. A `&mut` value is second-class, so none is ever behind a `&`: passing one on needs no
//! check.
//!
//! The type checker leaves some method calls unresolved. Such a call whose name a `&mut self`
//! method has is checked as one, and where the type that decides is not known, as for any write,
//! it is refused.

use crate::borrow::{find_self_local_in_block, report_borrow_error};
use crate::lex::Span;
use crate::loans::{ExternOwnershipMap, ParamPassing};
use crate::parse::{
    ArmBody, AstArena, AstFile, ClosureBody, EffectMemberKind, ExprId, ExprKind, FieldPatAst, FnItem,
    ImplMemberKind, ItemId, ItemKind, MatchArm, PatId, PatKind, StmtId, StmtKind, TraitMemberKind,
    UnOp,
};
use crate::resolve::{DefKind, LocalId, ResolveMap, Resolution};
use crate::types::{TyKind, TypeTable, PATH_MUT_REF, PATH_SHARED, PATH_UNKNOWN};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u32, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::arena::Id;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;

/// Why a place may not be written.
#[derive(Copy, Eq)]
enum Frozen {
    /// Its binding is not declared `mut`.
    Binding,
    /// It is behind a `&` reference.
    Shared,
    /// It is a constant.
    Const,
    /// It is another item, which names no storage.
    Item,
    /// It is the value of a block, `if` or `match`, which may be a copy.
    Temporary,
    /// The type that decides is not known here.
    Unknown,
}

/// What the check reads.
struct MutCx {
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    ext: &ExternOwnershipMap,
    /// Whether each file, by index, is checked.
    checked: Vec<bool>,
    /// The bindings declared `mut`.
    muts: HashMap<LocalId, bool>,
    /// Another pass, over the libraries' sources, sees the types this one cannot.
    libs_checked_elsewhere: bool,
}

impl MutCx {
    fn here(&self, sp: Span) -> bool {
        let index = sp.file.index() as usize;
        index < self.checked.len() && self.checked[index]
    }

    fn note_mut_pat(&mut self, pid: PatId) with Alloc {
        let ast = self.ast;
        let res_map = self.res_map;
        let Option::Some(pat) = ast.pats.get(pid) else { return; };
        match &pat.kind {
            PatKind::Ident { is_mut, .. } => if *is_mut {
                if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&pid) {
                    let _ = self.muts.insert(*lid, true);
                }
            },
            PatKind::Struct { fields, .. } => {
                for i in 0usize..fields.len() {
                    match &fields[i] {
                        FieldPatAst::Field { is_mut, field_name, pat: Option::None, .. } => if *is_mut {
                            let key = (field_name.file.index(), field_name.lo, field_name.hi);
                            if let Option::Some(lid) = res_map.shorthand_res.get(&key) {
                                let _ = self.muts.insert(*lid, true);
                            }
                        },
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    /// `mut self`: the only receiver that is a `mut` binding. A body that never names `self` has
    /// no write of it to check.
    fn note_mut_self(&mut self, f: &FnItem) with Alloc {
        let Option::Some(sp) = f.params.self_param else { return; };
        if sp.is_ref || !sp.is_mut {
            return;
        }
        let Option::Some(body) = f.body else { return; };
        let depth = self.ast.exprs.len() + self.ast.blocks.len() + 8usize;
        if let Option::Some(lid) = find_self_local_in_block(body, self.ast, self.res_map, depth) {
            let _ = self.muts.insert(lid, true);
        }
    }

    fn note_mut_selves(&mut self, iid: ItemId) with Alloc {
        let ast = self.ast;
        let Option::Some(item) = ast.items.get(iid) else { return; };
        match &item.kind {
            ItemKind::Impl(im) => {
                for m in 0usize..im.members.len() {
                    if let ImplMemberKind::Fn(f) = &im.members[m].kind {
                        self.note_mut_self(f);
                    }
                }
            }
            ItemKind::Trait(tr) => {
                for m in 0usize..tr.members.len() {
                    if let TraitMemberKind::Fn(f) = &tr.members[m].kind {
                        self.note_mut_self(f);
                    }
                }
            }
            ItemKind::Effect(ef) => {
                for m in 0usize..ef.members.len() {
                    if let EffectMemberKind::GhostFn { func, .. } = &ef.members[m].kind {
                        self.note_mut_self(func);
                    }
                }
            }
            _ => {}
        }
    }

    /// Why the place `eid` may not be written: `None` if it may. With `binding`, a local at its
    /// root must be declared `mut`; without, it is enough that no `&` is on the way, as for what a
    /// `&mut` reference reached from there names. Code that was not resolved or typed (another
    /// group of files, a configured-out item) has nothing to check.
    fn frozen(&self, eid: ExprId, binding: bool, depth: usize) -> Option<Frozen>
        decreases depth
    {
        if depth == 0usize {
            return Option::Some(Frozen::Unknown);
        }
        let next = depth - 1usize;
        let ast = self.ast;
        let res_map = self.res_map;
        let types = self.types;
        let Option::Some(expr) = ast.exprs.get(eid) else { return Option::None; };
        match &expr.kind {
            ExprKind::Path(_) | ExprKind::QualPath(_) => match res_map.expr_res.get(&eid) {
                Option::Some(Resolution::Local(lid)) => if binding && !self.muts.contains_key(lid) {
                    Option::Some(Frozen::Binding)
                } else {
                    Option::None
                },
                Option::Some(Resolution::Def(kind, _)) => match kind {
                    DefKind::Const | DefKind::AssocConst | DefKind::GenericConstParam => {
                        Option::Some(Frozen::Const)
                    }
                    _ => Option::Some(Frozen::Item),
                },
                _ => Option::None,
            },
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Index { base, .. } => self.through(eid, *base, binding, next),
            ExprKind::Unary { op: UnOp::Deref, operand } => {
                let Option::Some(ty) = types.expr_tys.get(operand) else { return Option::None; };
                let Option::Some(node) = types.arena.tys.get(*ty) else { return Option::Some(Frozen::Unknown); };
                match &node.kind {
                    TyKind::Ref { is_mut, .. } => if *is_mut {
                        self.frozen(*operand, false, next)
                    } else {
                        Option::Some(Frozen::Shared)
                    },
                    TyKind::RawPtr { .. } => Option::None,
                    TyKind::Infer(_) | TyKind::IntInfer { .. } | TyKind::Error => Option::Some(Frozen::Unknown),
                    // What owns its pointee (a `Box`) is written where it may be written; what has
                    // no `DerefMut` is not written through.
                    _ => match types.place_paths.get(&eid) {
                        Option::Some(path) => self.passing(*path, *operand, binding, next),
                        Option::None => Option::Some(Frozen::Unknown),
                    },
                }
            }
            // A fresh value, which writing changes and nothing else.
            ExprKind::Lit(_) | ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::Repeat { .. }
            | ExprKind::StructLit { .. } | ExprKind::Call { .. } | ExprKind::MethodCall { .. }
            | ExprKind::Unary { .. } | ExprKind::Binary { .. } | ExprKind::Closure { .. } => Option::None,
            // A block, `if` or `match` may hand on a place, which the C back end would write where
            // the proof and x86_64 write a copy. Reached through `&mut`, it is a `&mut` value.
            _ => if binding { Option::Some(Frozen::Temporary) } else { Option::None },
        }
    }

    /// `frozen` of `base`, for what is reached from it on a path that passes the `PATH_*` bits
    /// `path`.
    fn passing(&self, path: u8, base: ExprId, binding: bool, depth: usize) -> Option<Frozen>
        decreases depth
    {
        if depth == 0usize || (path & PATH_SHARED) != 0u8 {
            return Option::Some(if depth == 0usize { Frozen::Unknown } else { Frozen::Shared });
        }
        if (path & PATH_UNKNOWN) != 0u8 {
            return match self.frozen(base, false, depth - 1usize) {
                Option::Some(Frozen::Shared) => Option::Some(Frozen::Shared),
                _ => Option::Some(Frozen::Unknown),
            };
        }
        self.frozen(base, binding && (path & PATH_MUT_REF) == 0u8, depth - 1usize)
    }

    /// `frozen` for the projection `proj` of `base`, or the `&mut self` receiver `base` of the call
    /// `proj`, both of which dereference `base` as far as the type checker found, or else as far as
    /// it is a reference.
    fn through(&self, proj: ExprId, base: ExprId, binding: bool, depth: usize) -> Option<Frozen>
        decreases depth
    {
        if depth == 0usize {
            return Option::Some(Frozen::Unknown);
        }
        let types = self.types;
        if let Option::Some(path) = types.place_paths.get(&proj) {
            return self.passing(*path, base, binding, depth - 1usize);
        }
        let Option::Some(start) = types.expr_tys.get(&base) else { return Option::None; };
        let mut ty = *start;
        let mut by_ref = false;
        for _ in 0u32..64u32 {
            let Option::Some(node) = types.arena.tys.get(ty) else { return Option::Some(Frozen::Unknown); };
            match &node.kind {
                TyKind::Ref { is_mut, inner, .. } => {
                    if !*is_mut {
                        return Option::Some(Frozen::Shared);
                    }
                    by_ref = true;
                    ty = *inner;
                }
                // A `&` already on the way here stays, whatever the type of this place is.
                TyKind::Infer(_) | TyKind::IntInfer { .. } | TyKind::Error => {
                    return match self.frozen(base, false, depth - 1usize) {
                        Option::Some(Frozen::Shared) => Option::Some(Frozen::Shared),
                        _ => Option::Some(Frozen::Unknown),
                    };
                }
                _ => break,
            }
        }
        self.frozen(base, binding && !by_ref, depth - 1usize)
    }

    /// Whether the call borrows its receiver `&mut`, or names such a method and resolved to none.
    /// What a contract or ghost code calls is not run, and borrows nothing.
    fn takes_mut_self(&self, call: ExprId) -> bool {
        let res_map = self.res_map;
        let types = self.types;
        let ext = self.ext;
        if types.ghost_method_calls.contains_key(&call) {
            return false;
        }
        // Alone, a file does not say what a library type's methods are: the check over the
        // libraries' sources resolves them.
        if !self.libs_checked_elsewhere && types.maybe_mut_self_calls.contains_key(&call) {
            return true;
        }
        match res_map.expr_res.get(&call) {
            Option::Some(Resolution::Def(_, def)) => match types.fn_sigs.get(def) {
                Option::Some(sig) => sig.has_self_mut_ref,
                Option::None => match ext.fn_self_passing.get(def) {
                    Option::Some(p) => match p {
                        ParamPassing::MutRef => true,
                        _ => false,
                    },
                    Option::None => false,
                },
            },
            _ => match types.method_self_passing.get(&call) {
                Option::Some(3u8) => true,
                _ => false,
            },
        }
    }

    fn check_assign(&self, lhs: ExprId) with Diag + Alloc {
        let ast = self.ast;
        let Option::Some(expr) = ast.exprs.get(lhs) else { return; };
        let sp = expr.span;
        if !self.here(sp) {
            return;
        }
        let Option::Some(why) = self.frozen(lhs, true, ast.exprs.len() + 1usize) else { return; };
        match why {
            Frozen::Binding => report_borrow_error(
                "assign-immutable",
                "cannot assign to a binding that is not declared `mut`",
                sp,
                Option::Some("declare the binding `mut`"),
            ),
            Frozen::Shared => report_borrow_error(
                "assign-through-shared",
                "cannot assign through a `&` reference",
                sp,
                Option::Some("take a `&mut` reference"),
            ),
            Frozen::Const | Frozen::Item => report_borrow_error(
                "assign-immutable",
                "cannot assign to a constant or another item",
                sp,
                Option::Some("copy it into a `let mut` binding first"),
            ),
            Frozen::Temporary => report_borrow_error(
                "assign-temporary",
                "cannot assign to the value of a block, `if` or `match`, which may be a copy",
                sp,
                Option::Some("name the place itself, or copy the value into a `let mut` binding first"),
            ),
            Frozen::Unknown => self.report_unknown(sp),
        }
    }

    /// `&mut` of the place `eid`; with `receiver`, the borrow a `&mut self` method, called by
    /// that expression, takes of it.
    fn check_borrow_mut(&self, eid: ExprId, receiver: Option<ExprId>, sp: Span) with Diag + Alloc {
        let depth = self.ast.exprs.len() + 1usize;
        let found = match receiver {
            Option::Some(call) => self.through(call, eid, true, depth),
            Option::None => self.frozen(eid, true, depth),
        };
        let receiver = receiver.is_some();
        let Option::Some(why) = found else { return; };
        match why {
            Frozen::Binding => report_borrow_error(
                "borrow-mut-immutable",
                if receiver {
                    "a `&mut self` method cannot borrow a binding that is not declared `mut`"
                } else {
                    "cannot borrow a binding that is not declared `mut` as mutable"
                },
                sp,
                Option::Some("declare the binding `mut`"),
            ),
            Frozen::Shared => report_borrow_error(
                "borrow-mut-through-shared",
                if receiver {
                    "a `&mut self` method cannot borrow what is behind a `&` reference"
                } else {
                    "cannot borrow what is behind a `&` reference as mutable"
                },
                sp,
                Option::Some("take a `&mut` reference"),
            ),
            Frozen::Const => report_borrow_error(
                "borrow-mut-immutable",
                "cannot borrow a constant as mutable",
                sp,
                Option::Some("copy it into a `let mut` binding first"),
            ),
            // A unit struct or variant used as a value is a temporary.
            Frozen::Item => {}
            Frozen::Temporary => report_borrow_error(
                "borrow-mut-temporary",
                "cannot borrow as mutable the value of a block, `if` or `match`, which may be a copy",
                sp,
                Option::Some("name the place itself, or copy the value into a `let mut` binding first"),
            ),
            Frozen::Unknown => self.report_unknown(sp),
        }
    }

    fn report_unknown(&self, sp: Span) with Diag + Alloc {
        if !self.libs_checked_elsewhere {
            report_borrow_error(
                "unknown-mutability",
                "cannot tell whether this place may be written: its type is not known here",
                sp,
                Option::Some("annotate the type of the binding it starts from"),
            );
        }
    }

    fn check_arm_body(&self, body: &ArmBody) with Diag + Alloc {
        if let ArmBody::Assign { lhs, .. } = body {
            self.check_assign(*lhs);
        }
    }
}

/// Refuses every write and `&mut` borrow, in the code of `files`, of a place that may not be
/// written. The walk is over the arenas, so no position is passed over; `files` may be only some
/// of those the arenas hold, and only they were typed.
pub fn check_mutability(
    files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    ext: &ExternOwnershipMap,
    libs_checked_elsewhere: bool,
) with Diag + Alloc {
    let mut checked: Vec<bool> = Vec::new();
    for f in 0usize..files.len() {
        let index = files[f].file.index() as usize;
        for _ in checked.len()..index + 1usize {
            checked.push(false);
        }
        checked.update(index, |c| { *c = true; });
    }
    let mut cx = MutCx { ast, res_map, types, ext, muts: HashMap::new(), checked, libs_checked_elsewhere };
    for i in 0u32..u32::truncate(ast.pats.len()) {
        let pid: PatId = Id::from_raw(i);
        let Option::Some(pat) = ast.pats.get(pid) else { continue; };
        if cx.here(pat.span) {
            cx.note_mut_pat(pid);
        }
    }
    for i in 0u32..u32::truncate(ast.items.len()) {
        let iid: ItemId = Id::from_raw(i);
        let Option::Some(item) = ast.items.get(iid) else { continue; };
        if cx.here(item.span) {
            cx.note_mut_selves(iid);
        }
    }
    for i in 0u32..u32::truncate(ast.stmts.len()) {
        let sid: StmtId = Id::from_raw(i);
        let Option::Some(stmt) = ast.stmts.get(sid) else { continue; };
        match &stmt.kind {
            StmtKind::Assign { lhs, .. } | StmtKind::GhostAssign { lhs, .. } => cx.check_assign(*lhs),
            _ => {}
        }
    }
    for i in 0u32..u32::truncate(ast.arms.len()) {
        if let Option::Some(MatchArm::Arm { body, .. }) = ast.arms.get(Id::from_raw(i)) {
            cx.check_arm_body(body);
        }
    }
    for i in 0u32..u32::truncate(ast.handler_arms.len()) {
        if let Option::Some(arm) = ast.handler_arms.get(Id::from_raw(i)) {
            cx.check_arm_body(&arm.body);
        }
    }
    for i in 0u32..u32::truncate(ast.ind_arms.len()) {
        if let Option::Some(arm) = ast.ind_arms.get(Id::from_raw(i)) {
            cx.check_arm_body(&arm.body);
        }
    }
    for i in 0u32..u32::truncate(ast.exprs.len()) {
        let eid: ExprId = Id::from_raw(i);
        let Option::Some(expr) = ast.exprs.get(eid) else { continue; };
        if !cx.here(expr.span) {
            continue;
        }
        match &expr.kind {
            ExprKind::Closure { body, .. } => {
                if let ClosureBody::Assign { lhs, .. } = body {
                    cx.check_assign(*lhs);
                }
            }
            ExprKind::Unary { op: UnOp::RefMut, operand } => cx.check_borrow_mut(*operand, Option::None, expr.span),
            ExprKind::MethodCall { receiver, .. } => {
                if cx.takes_mut_self(eid) {
                    cx.check_borrow_mut(*receiver, Option::Some(eid), expr.span);
                }
            }
            _ => {}
        }
    }
}
