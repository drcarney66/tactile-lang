//! Exclusive (`&mut`) borrows (`compiler/front/excl.tl`).
//!
//! The model has value semantics, so no place may be reached by two paths while one can write it.
//! While a local holds a `&mut` borrow of a place, or a value borrowed through one (`&*r`, a
//! struct holding that, a closure capturing it, the result of a closure given the `&mut`), nothing
//! reads, copies, borrows, moves, indexes or writes an overlapping place except through that
//! local. Operands are checked the same way against the borrows the earlier operands of their
//! call still hold; a method receiver is borrowed in two phases. A returned value carries no
//! borrow taken through a `&mut`, so the result of a `fn` never borrows a `&mut` argument.
//!
//! The walk goes backwards over each body: `live` is the set of locals used later.

use crate::borrow::{
    collect_pat_locals, extract_place, find_self_local_id, places_conflict, report_borrow_error,
    ty_is_any_ref, ty_is_mut_ref, Place, PlaceStep,
};
use crate::lex::Span;
use crate::loans::{carried_only_from, ExternOwnershipMap, LoanTable};
use crate::parse::{
    ArgAst, ArmBody, AssignOp, AstArena, BinOp, BlockId, ClosureBody, ExprId, ExprKind,
    FieldInitAst, FnItem, MatchArm, PatId, PatKind, StmtKind, UnOp,
};
use crate::resolve::{DefId, DefKind, LocalId, ResolveMap, Resolution};
use crate::types::{GenericArgTy, TyId, TyKind, TypeTable};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u32, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;

/// What a function body is checked against.
pub struct ExclCx {
    pub ast: &AstArena,
    pub res_map: &ResolveMap,
    pub types: &TypeTable,
    pub loans: &LoanTable,
    pub ext: &ExternOwnershipMap,
}

/// A place, and the references it was reached through.
struct Reach {
    root: LocalId,
    steps: Vec<PlaceStep>,
    via: Vec<LocalId>,
}

/// A borrow a value carries: exclusive (`&mut`), or a shared view through one.
struct Lend {
    reach: Reach,
    exclusive: bool,
}

/// A borrow a local holds.
struct Held {
    holder: LocalId,
    lend: Lend,
}

fn has_id(set: &Vec<LocalId>, lid: LocalId) -> bool {
    for i in 0usize..set.len() {
        if set[i] == lid {
            return true;
        }
    }
    false
}

fn add_id(set: &mut Vec<LocalId>, lid: LocalId) with Alloc {
    if !has_id(set, lid) {
        set.push(lid);
    }
}

fn add_ids(set: &mut Vec<LocalId>, more: &Vec<LocalId>) with Alloc {
    for i in 0usize..more.len() {
        add_id(set, more[i]);
    }
}

fn copy_ids(set: &Vec<LocalId>) -> Vec<LocalId> with Alloc {
    let mut out: Vec<LocalId> = Vec::new();
    for i in 0usize..set.len() {
        out.push(set[i]);
    }
    out
}

fn copy_steps(steps: &Vec<PlaceStep>) -> Vec<PlaceStep> with Alloc {
    let mut out: Vec<PlaceStep> = Vec::new();
    for i in 0usize..steps.len() {
        out.push(steps[i]);
    }
    out
}

fn copy_reach(r: &Reach) -> Reach with Alloc {
    Reach { root: r.root, steps: copy_steps(&r.steps), via: copy_ids(&r.via) }
}

fn copy_lend(l: &Lend) -> Lend with Alloc {
    Lend { reach: copy_reach(&l.reach), exclusive: l.exclusive }
}

fn step_eq(a: PlaceStep, b: PlaceStep) -> bool {
    match (a, b) {
        (PlaceStep::Field(x), PlaceStep::Field(y)) => x == y,
        (PlaceStep::Index(_), PlaceStep::Index(_)) => true,
        (PlaceStep::SliceRange(_), PlaceStep::SliceRange(_)) => true,
        (PlaceStep::Deref, PlaceStep::Deref) => true,
        (PlaceStep::RawPtrDeref, PlaceStep::RawPtrDeref) => true,
        _ => false,
    }
}

fn same_lend(a: &Lend, b: &Lend) -> bool {
    if a.exclusive != b.exclusive || a.reach.root != b.reach.root || a.reach.steps.len() != b.reach.steps.len()
        || a.reach.via.len() != b.reach.via.len()
    {
        return false;
    }
    for i in 0usize..a.reach.steps.len() {
        if !step_eq(a.reach.steps[i], b.reach.steps[i]) {
            return false;
        }
    }
    for i in 0usize..a.reach.via.len() {
        if !has_id(&b.reach.via, a.reach.via[i]) {
            return false;
        }
    }
    true
}

fn overlaps(a: &Reach, b: &Reach, span: Span) -> bool with Alloc {
    let pa = Place { root: a.root, steps: copy_steps(&a.steps), span };
    let pb = Place { root: b.root, steps: copy_steps(&b.steps), span };
    places_conflict(&pa, &pb)
}

/// How an operand reaches its callee.
#[derive(Copy, Eq)]
enum Passing {
    Value,
    Shared,
    Mut,
}

struct Excl {
    held: Vec<Held>,
    /// Borrows the earlier operands of the calls around the current expression hold.
    temps: Vec<Lend>,
    /// Indices into `temps` of method receivers still reserved: the calls among the arguments
    /// may reborrow through the same reference.
    soft: Vec<usize>,
    /// Set while a call reborrows a place it is handed.
    reborrowing: bool,
    /// The names bound together by each destructuring pattern.
    siblings: Vec<Vec<LocalId>>,
    live: Vec<LocalId>,
    after_loop: Vec<LocalId>,
    loop_head: Vec<LocalId>,
    deferred: Vec<LocalId>,
    /// Set while only the locals an expression uses and declares are wanted.
    recording: bool,
    used: Vec<LocalId>,
    written: Vec<LocalId>,
    declared: Vec<LocalId>,
    /// Set on the last walk, once every borrow is known.
    report: bool,
    reported: HashMap<(u32, u32), bool>,
    /// `self` of a `from *self` method, whose own data the result may not borrow.
    protected: Option<LocalId>,
}

impl Excl {
    fn new() -> Excl with Alloc {
        Excl {
            held: Vec::new(),
            temps: Vec::new(),
            soft: Vec::new(),
            reborrowing: false,
            siblings: Vec::new(),
            live: Vec::new(),
            after_loop: Vec::new(),
            loop_head: Vec::new(),
            deferred: Vec::new(),
            recording: false,
            used: Vec::new(),
            written: Vec::new(),
            declared: Vec::new(),
            report: false,
            reported: HashMap::new(),
            protected: Option::None,
        }
    }

    fn refuse(&mut self, code: &str, msg: &str, help: &str, span: Span) with Diag + Alloc {
        if !self.report || self.recording || self.reported.contains_key(&(span.lo, span.hi)) {
            return;
        }
        let _ = self.reported.insert((span.lo, span.hi), true);
        report_borrow_error(code, msg, span, Option::Some(help));
    }

    /// Whether `holder` and a local the access goes through come from one pattern.
    fn beside(&self, holder: LocalId, via: &Vec<LocalId>) -> bool {
        for i in 0usize..self.siblings.len() {
            if has_id(&self.siblings[i], holder) {
                for k in 0usize..via.len() {
                    if has_id(&self.siblings[i], via[k]) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn holds_any(&self, lid: LocalId) -> bool {
        for i in 0usize..self.held.len() {
            if self.held[i].holder == lid {
                return true;
            }
        }
        false
    }

    fn add_held(&mut self, holder: LocalId, lend: &Lend) with Alloc {
        for i in 0usize..self.held.len() {
            if self.held[i].holder == holder && same_lend(&self.held[i].lend, lend) {
                return;
            }
        }
        // A borrow that keeps deriving from itself in a loop stops growing here.
        if self.held.len() < 512usize && lend.reach.steps.len() < 8usize {
            self.held.push(Held { holder, lend: copy_lend(lend) });
        }
    }

    fn local_is_ref(&self, cx: &ExclCx, lid: LocalId) -> bool {
        match cx.types.local_tys.get(&lid) {
            Option::Some(t) => ty_is_any_ref(*t, cx.types),
            Option::None => false,
        }
    }

    fn local_is_mut_ref(&self, cx: &ExclCx, lid: LocalId) -> bool {
        match cx.types.local_tys.get(&lid) {
            Option::Some(t) => ty_is_mut_ref(*t, cx.types),
            Option::None => false,
        }
    }

    fn expr_is_shared_ref(&self, cx: &ExclCx, e: ExprId) -> bool {
        match cx.types.expr_tys.get(&e) {
            Option::Some(t) => ty_is_any_ref(*t, cx.types) && !ty_is_mut_ref(*t, cx.types),
            Option::None => false,
        }
    }

    // ---- What a value borrows ------------------------------------------------------------------

    /// Whether a value of `ty` may hold a reference.
    fn may_hold(&self, cx: &ExclCx, ty: TyId, depth: usize) -> bool
        decreases depth
    {
        if depth == 0usize {
            return true;
        }
        let next = depth - 1usize;
        match cx.types.arena.tys.get(ty) {
            Option::None => true,
            Option::Some(node) => match &node.kind {
                TyKind::Ref { is_static, .. } => !*is_static,
                TyKind::Slice(e) => self.may_hold(cx, *e, next),
                TyKind::Array { elem, .. } => self.may_hold(cx, *elem, next),
                TyKind::Tuple(elems) => {
                    for i in 0usize..elems.len() {
                        if self.may_hold(cx, elems[i], next) {
                            return true;
                        }
                    }
                    false
                }
                TyKind::Adt { def, args } => {
                    if cx.loans.adt_carries_loans.contains_key(def) || cx.ext.adt_carries_loans.contains_key(def) {
                        return true;
                    }
                    for i in 0usize..args.len() {
                        match &args[i] {
                            GenericArgTy::Type(t) => {
                                if self.may_hold(cx, *t, next) {
                                    return true;
                                }
                            }
                            _ => {}
                        }
                    }
                    false
                }
                TyKind::Closure { .. } | TyKind::Infer(_) => true,
                _ => false,
            },
        }
    }

    fn expr_may_hold(&self, cx: &ExclCx, e: ExprId) -> bool {
        // A declared result type is concrete where the recorded one may not be.
        if !self.method_result_may_hold(cx, e) {
            return false;
        }
        if let Option::Some(t) = cx.types.expr_tys.get(&e) {
            let inferred = match cx.types.arena.tys.get(*t) {
                Option::Some(n) => match &n.kind {
                    TyKind::Infer(_) => false,
                    _ => true,
                },
                Option::None => false,
            };
            if inferred {
                return self.may_hold(cx, *t, 8usize);
            }
        }
        true
    }

    /// A method result whose type was not recorded is judged by the declared one.
    fn method_result_may_hold(&self, cx: &ExclCx, e: ExprId) -> bool {
        let is_method = match cx.ast.exprs.get(e) {
            Option::Some(x) => match &x.kind {
                ExprKind::MethodCall { .. } => true,
                _ => false,
            },
            Option::None => false,
        };
        if !is_method {
            return true;
        }
        let def = match self.method_def(cx, e) {
            Option::Some(d) => d,
            Option::None => return true,
        };
        let ret = match cx.types.fn_sigs.get(&def) {
            Option::Some(sig) => sig.exec_ret_ty,
            Option::None => return true,
        };
        match cx.types.arena.tys.get(ret) {
            Option::Some(n) => match &n.kind {
                TyKind::Prim(_) => false,
                TyKind::Adt { .. } | TyKind::Ref { .. } | TyKind::Tuple(_) => self.may_hold(cx, ret, 8usize),
                // `Self` or a parameter: a result of a method can only hold what the receiver does.
                _ => self.receiver_may_hold(cx, e),
            },
            Option::None => true,
        }
    }

    fn receiver_may_hold(&self, cx: &ExclCx, e: ExprId) -> bool {
        let receiver = match cx.ast.exprs.get(e) {
            Option::Some(x) => match &x.kind {
                ExprKind::MethodCall { receiver, .. } => *receiver,
                _ => return true,
            },
            Option::None => return true,
        };
        let ty = match cx.types.expr_tys.get(&receiver) {
            Option::Some(t) => *t,
            Option::None => return true,
        };
        let data = match cx.types.arena.tys.get(ty) {
            Option::Some(n) => match &n.kind {
                TyKind::Ref { inner, .. } => *inner,
                _ => ty,
            },
            Option::None => ty,
        };
        self.may_hold(cx, data, 8usize)
    }

    /// Where the place `p` lives, seen through the references it is reached by.
    fn targets(&self, cx: &ExclCx, p: &Place, out: &mut Vec<Reach>) with Alloc {
        if self.local_is_ref(cx, p.root) {
            let skip = if p.steps.len() > 0usize && step_eq(p.steps[0usize], PlaceStep::Deref) {
                1usize
            } else {
                0usize
            };
            let mut held_any = false;
            for i in 0usize..self.held.len() {
                if self.held[i].holder == p.root {
                    held_any = true;
                    let mut steps = copy_steps(&self.held[i].lend.reach.steps);
                    for k in skip..p.steps.len() {
                        steps.push(p.steps[k]);
                    }
                    let mut via = copy_ids(&self.held[i].lend.reach.via);
                    add_id(&mut via, p.root);
                    out.push(Reach { root: self.held[i].lend.reach.root, steps, via });
                }
            }
            if !held_any {
                let mut steps: Vec<PlaceStep> = Vec::new();
                steps.push(PlaceStep::Deref);
                for k in skip..p.steps.len() {
                    steps.push(p.steps[k]);
                }
                let mut via: Vec<LocalId> = Vec::new();
                via.push(p.root);
                out.push(Reach { root: p.root, steps, via });
            }
            return;
        }
        out.push(Reach { root: p.root, steps: copy_steps(&p.steps), via: Vec::new() });
        // `*w.r` reaches what the value `w` borrowed.
        let mut after = 0usize;
        for k in 0usize..p.steps.len() {
            if after == 0usize && step_eq(p.steps[k], PlaceStep::Deref) {
                after = k + 1usize;
            }
        }
        if after > 0usize {
            for i in 0usize..self.held.len() {
                if self.held[i].holder == p.root {
                    let mut steps = copy_steps(&self.held[i].lend.reach.steps);
                    for k in after..p.steps.len() {
                        steps.push(p.steps[k]);
                    }
                    let mut via = copy_ids(&self.held[i].lend.reach.via);
                    add_id(&mut via, p.root);
                    out.push(Reach { root: self.held[i].lend.reach.root, steps, via });
                }
            }
        }
    }

    /// The borrows the value of the local `lid` carries.
    fn local_lends(&self, cx: &ExclCx, lid: LocalId, out: &mut Vec<Lend>) with Alloc {
        let mut any = false;
        for i in 0usize..self.held.len() {
            if self.held[i].holder == lid {
                any = true;
                let mut l = copy_lend(&self.held[i].lend);
                add_id(&mut l.reach.via, lid);
                out.push(l);
            }
        }
        if !any && self.local_is_mut_ref(cx, lid) {
            let mut steps: Vec<PlaceStep> = Vec::new();
            steps.push(PlaceStep::Deref);
            let mut via: Vec<LocalId> = Vec::new();
            via.push(lid);
            out.push(Lend { reach: Reach { root: lid, steps, via }, exclusive: true });
        }
    }

    /// The borrows stored in the data at `p`: those the locals it lives in hold.
    fn data_lends(&self, cx: &ExclCx, p: &Place, out: &mut Vec<Lend>) with Alloc {
        let mut at: Vec<Reach> = Vec::new();
        self.targets(cx, p, &mut at);
        for t in 0usize..at.len() {
            // What a reference local holds are the places it names, not what is stored in them.
            if self.local_is_ref(cx, at[t].root) {
                continue;
            }
            for i in 0usize..self.held.len() {
                if self.held[i].holder == at[t].root {
                    let mut l = copy_lend(&self.held[i].lend);
                    add_ids(&mut l.reach.via, &at[t].via);
                    add_id(&mut l.reach.via, at[t].root);
                    out.push(l);
                }
            }
        }
    }

    /// Whether the place `e` lies behind a `&` stored in the data it starts from.
    fn behind_shared(&self, cx: &ExclCx, e: ExprId, depth: usize) -> bool
        decreases depth
    {
        if depth == 0usize {
            return false;
        }
        let base = match cx.ast.exprs.get(e) {
            Option::Some(x) => match &x.kind {
                ExprKind::Field { base, .. }
                | ExprKind::TupleIndex { base, .. }
                | ExprKind::Index { base, .. }
                | ExprKind::Unary { op: UnOp::Deref, operand: base } => *base,
                _ => return false,
            },
            Option::None => return false,
        };
        let is_path = match cx.ast.exprs.get(base) {
            Option::Some(x) => match &x.kind {
                ExprKind::Path(_) => true,
                _ => false,
            },
            Option::None => false,
        };
        if is_path {
            return false;
        }
        self.expr_is_shared_ref(cx, base) || self.behind_shared(cx, base, depth - 1usize)
    }

    /// The borrows `&operand` / `&mut operand` creates.
    fn borrow_lends(&self, cx: &ExclCx, operand: ExprId, exclusive: bool, out: &mut Vec<Lend>, depth: usize)
        with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        match extract_place(operand, cx.ast, cx.res_map, cx.types, depth) {
            Option::Some(p) => {
                // What a `&` points to is never written: only what it carries is borrowed.
                if self.behind_shared(cx, operand, depth) {
                    self.data_lends(cx, &p, out);
                    return;
                }
                let through = self.local_is_mut_ref(cx, p.root) || self.holds_any(p.root)
                    || self.protected == Option::Some(p.root);
                let mut at: Vec<Reach> = Vec::new();
                self.targets(cx, &p, &mut at);
                for i in 0usize..at.len() {
                    if exclusive || (through && at[i].via.len() > 0usize) {
                        out.push(Lend { reach: copy_reach(&at[i]), exclusive });
                    }
                }
                self.data_lends(cx, &p, out);
            }
            Option::None => self.lends(cx, operand, out, depth - 1usize),
        }
    }

    /// The borrows the value of `e` carries.
    fn lends(&self, cx: &ExclCx, e: ExprId, out: &mut Vec<Lend>, depth: usize) with Alloc
        decreases depth
    {
        if depth == 0usize || !self.expr_may_hold(cx, e) {
            return;
        }
        let next = depth - 1usize;
        let expr = match cx.ast.exprs.get(e) {
            Option::Some(x) => x,
            Option::None => return,
        };
        match &expr.kind {
            ExprKind::Path(_) | ExprKind::QualPath(_) => {
                if let Option::Some(Resolution::Local(lid)) = cx.res_map.expr_res.get(&e) {
                    self.local_lends(cx, *lid, out);
                }
            }
            ExprKind::Unary { op: UnOp::Ref, operand } => self.borrow_lends(cx, *operand, false, out, next),
            ExprKind::Unary { op: UnOp::RefMut, operand } => self.borrow_lends(cx, *operand, true, out, next),
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Index { base, .. }
            | ExprKind::Unary { op: UnOp::Deref, operand: base } => {
                match extract_place(e, cx.ast, cx.res_map, cx.types, next) {
                    Option::Some(p) => {
                        self.data_lends(cx, &p, out);
                        // A part of what a `&` local views is viewed through it too.
                        if self.local_is_ref(cx, p.root) && !self.local_is_mut_ref(cx, p.root) {
                            self.local_lends(cx, p.root, out);
                        }
                    }
                    Option::None => self.lends(cx, *base, out, next),
                }
            }
            ExprKind::Call { callee, args } => self.call_lends(cx, *callee, args.as_slice(), out, next),
            ExprKind::MethodCall { receiver, args, .. } => {
                let known = self.method_def(cx, e);
                self.receiver_lends(cx, *receiver, self.receiver_passing(cx, e), known, out, next);
                for i in 0usize..args.len() {
                    let pass = self.arg_passing(cx, known, i, args[i].expr);
                    self.arg_lends(cx, args[i].expr, pass, known.is_some(), out, next);
                }
            }
            ExprKind::Block(b) => self.tail_lends(cx, *b, out, next),
            ExprKind::If { then_block, else_expr, .. } => {
                self.tail_lends(cx, *then_block, out, next);
                if let Option::Some(x) = else_expr {
                    self.lends(cx, *x, out, next);
                }
            }
            ExprKind::Match { arms, .. } => {
                for i in 0u32..arms.len() {
                    if let Option::Some(MatchArm::Arm { body: ArmBody::Expr(x), .. }) = cx.ast.arms.get(arms.at(i)) {
                        self.lends(cx, *x, out, next);
                    }
                }
            }
            ExprKind::Try(x)
            | ExprKind::Cast { expr: x, .. }
            | ExprKind::Labeled { body: x, .. } => self.lends(cx, *x, out, next),
            ExprKind::StructLit { fields, base, .. } => {
                for i in 0usize..fields.len() {
                    match &fields[i] {
                        FieldInitAst::Field { value: Option::Some(v), .. } => self.lends(cx, *v, out, next),
                        FieldInitAst::Field { name, value: Option::None, .. } => {
                            if let Option::Some(lid) = cx.types.shorthand_field_locals.get(&(name.file.index(), name.lo, name.hi)) {
                                self.local_lends(cx, *lid, out);
                            }
                        }
                        _ => {}
                    }
                }
                if let Option::Some(b) = base {
                    self.lends(cx, *b, out, next);
                }
            }
            ExprKind::Tuple(args) => {
                for i in 0usize..args.len() {
                    self.lends(cx, args[i].expr, out, next);
                }
            }
            ExprKind::Array(elems) => {
                for i in 0usize..elems.len() {
                    self.lends(cx, elems[i], out, next);
                }
            }
            ExprKind::Repeat { elem, .. } => self.lends(cx, *elem, out, next),
            _ => {}
        }
    }

    fn tail_lends(&self, cx: &ExclCx, b: BlockId, out: &mut Vec<Lend>, depth: usize) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        if let Option::Some(block) = cx.ast.blocks.get(b) {
            if let Option::Some(t) = block.tail {
                self.lends(cx, t, out, depth - 1usize);
            }
        }
    }

    /// What a method receiver passes into the result.
    fn receiver_lends(
        &self,
        cx: &ExclCx,
        receiver: ExprId,
        pass: Passing,
        known: Option<DefId>,
        out: &mut Vec<Lend>,
        depth: usize,
    ) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        if pass == Passing::Value {
            self.lends(cx, receiver, out, next);
            return;
        }
        let carried = match known {
            Option::Some(d) => cx.loans.fn_carried_only.contains_key(&d) || cx.ext.fn_carried_only.contains_key(&d),
            Option::None => false,
        };
        // A receiver that already is a `&` is passed on.
        let is_shared_ref = self.expr_is_shared_ref(cx, receiver);
        match extract_place(receiver, cx.ast, cx.res_map, cx.types, next) {
            Option::Some(p) => if carried || (pass == Passing::Mut && known.is_some()) {
                self.data_lends(cx, &p, out);
            } else if is_shared_ref {
                self.lends(cx, receiver, out, next);
            } else {
                self.borrow_lends(cx, receiver, pass == Passing::Mut, out, next);
            },
            Option::None => self.lends(cx, receiver, out, next),
        }
    }

    /// What an argument passes into the result. A `fn` never returns a borrow of a `&mut`
    /// argument (its own returns are checked); a closure or effect operation may.
    fn arg_lends(&self, cx: &ExclCx, arg: ExprId, pass: Passing, known: bool, out: &mut Vec<Lend>, depth: usize)
        with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        let (operand, is_borrow) = match cx.ast.exprs.get(arg) {
            Option::Some(x) => match &x.kind {
                ExprKind::Unary { op: UnOp::Ref, operand } => (*operand, true),
                ExprKind::Unary { op: UnOp::RefMut, operand } => (*operand, true),
                _ => (arg, false),
            },
            Option::None => (arg, false),
        };
        match pass {
            Passing::Value => self.lends(cx, arg, out, next),
            Passing::Shared => {
                // A `&` parameter only sees what it is given.
                let mark = out.len();
                if is_borrow {
                    self.borrow_lends(cx, operand, false, out, next);
                } else {
                    self.lends(cx, arg, out, next);
                }
                for i in mark..out.len() {
                    out[i].exclusive = false;
                }
            },
            Passing::Mut => if !known {
                if is_borrow {
                    self.borrow_lends(cx, operand, true, out, next);
                } else {
                    self.lends(cx, arg, out, next);
                }
            } else {
                match extract_place(operand, cx.ast, cx.res_map, cx.types, next) {
                    Option::Some(p) => self.data_lends(cx, &p, out),
                    Option::None => self.lends(cx, operand, out, next),
                }
            },
        }
    }

    fn call_lends(&self, cx: &ExclCx, callee: ExprId, args: &[ArgAst], out: &mut Vec<Lend>, depth: usize)
        with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        let (known, opaque) = self.callee_def(cx, callee);
        if opaque {
            // A closure's result may come from what it captured.
            self.lends(cx, callee, out, next);
        }
        for i in 0usize..args.len() {
            let pass = self.arg_passing(cx, known, i, args[i].expr);
            self.arg_lends(cx, args[i].expr, pass, !opaque, out, next);
        }
    }

    /// The callee's definition, and whether its body is one this check does not see.
    fn callee_def(&self, cx: &ExclCx, callee: ExprId) -> (Option<DefId>, bool) {
        match cx.res_map.expr_res.get(&callee) {
            Option::Some(Resolution::Def(DefKind::EffectOp, d)) => (Option::Some(*d), true),
            Option::Some(Resolution::Def(_, d)) => (Option::Some(*d), false),
            // A `fn` this unit has no signature for is still a `fn`.
            _ => (Option::None, !cx.res_map.external_fns.contains_key(&callee)),
        }
    }

    fn method_def(&self, cx: &ExclCx, call: ExprId) -> Option<DefId> {
        // Type-directed method calls are resolved by `types`, qualified ones by `resolve`.
        if let Option::Some(d) = cx.types.resolved_method_defs.get(&call) {
            return Option::Some(*d);
        }
        match cx.res_map.expr_res.get(&call) {
            Option::Some(Resolution::Def(DefKind::EffectOp, _)) => Option::None,
            Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
            _ => Option::None,
        }
    }

    fn receiver_passing(&self, cx: &ExclCx, call: ExprId) -> Passing {
        if let Option::Some(def) = self.method_def(cx, call) {
            if let Option::Some(sig) = cx.types.fn_sigs.get(&def) {
                return if sig.has_self_mut_ref {
                    Passing::Mut
                } else if sig.has_self_ref {
                    Passing::Shared
                } else {
                    Passing::Value
                };
            }
        }
        match cx.types.method_self_passing.get(&call) {
            Option::Some(p) => if *p == 1u8 {
                Passing::Value
            } else if *p == 3u8 {
                Passing::Mut
            } else {
                Passing::Shared
            },
            Option::None => Passing::Shared,
        }
    }

    fn arg_passing(&self, cx: &ExclCx, def: Option<DefId>, i: usize, arg: ExprId) -> Passing {
        if let Option::Some(d) = def {
            if let Option::Some(sig) = cx.types.fn_sigs.get(&d) {
                if i < sig.param_tys.len() {
                    if let Option::Some(node) = cx.types.arena.tys.get(sig.param_tys[i]) {
                        match &node.kind {
                            TyKind::Ref { is_mut, .. } => return if *is_mut { Passing::Mut } else { Passing::Shared },
                            TyKind::Param { .. } => {}
                            _ => return Passing::Value,
                        }
                    }
                }
            }
        }
        match cx.ast.exprs.get(arg) {
            Option::Some(x) => match &x.kind {
                ExprKind::Unary { op: UnOp::RefMut, .. } => Passing::Mut,
                ExprKind::Unary { op: UnOp::Ref, .. } => Passing::Shared,
                _ => match cx.types.expr_tys.get(&arg) {
                    Option::Some(t) => if ty_is_mut_ref(*t, cx.types) { Passing::Mut } else { Passing::Value },
                    Option::None => Passing::Value,
                },
            },
            Option::None => Passing::Value,
        }
    }

    // ---- Accesses --------------------------------------------------------------------------------

    /// Checks one access of `at` against the borrows held by operands and by live locals.
    fn check(&mut self, at: &Reach, write: bool, span: Span) with Diag + Alloc {
        let mut bad = false;
        for i in 0usize..self.temps.len() {
            if (self.temps[i].exclusive || write) && overlaps(&self.temps[i].reach, at, span) {
                let mut tolerated = false;
                if self.reborrowing {
                    for k in 0usize..self.soft.len() {
                        if self.soft[k] == i {
                            tolerated = true;
                        }
                    }
                }
                if !tolerated {
                    bad = true;
                }
            }
        }
        for i in 0usize..self.held.len() {
            let holder = self.held[i].holder;
            if !has_id(&self.live, holder) || has_id(&at.via, holder) || self.beside(holder, &at.via) {
                continue;
            }
            // Live `&` loans are what `loans` checks; this pass holds the `&mut` ones.
            if !self.held[i].lend.exclusive {
                continue;
            }
            if overlaps(&self.held[i].lend.reach, at, span) {
                bad = true;
            }
        }
        if bad {
            self.refuse(
                "borrow-conflict",
                "cannot use a place while a `&mut` borrow of it is live",
                "go through the `&mut` reference, or copy the value into a `let` before borrowing",
                span,
            );
        }
    }

    fn access(&mut self, cx: &ExclCx, p: &Place, write: bool) with Diag + Alloc {
        if self.recording {
            add_id(&mut self.used, p.root);
            if write {
                add_id(&mut self.written, p.root);
            }
            return;
        }
        let mut at: Vec<Reach> = Vec::new();
        self.targets(cx, p, &mut at);
        for i in 0usize..at.len() {
            self.check(&at[i], write, p.span);
        }
    }

    fn use_local(&mut self, cx: &ExclCx, lid: LocalId, write: bool, span: Span) with Diag + Alloc {
        let p = Place { root: lid, steps: Vec::new(), span };
        self.access(cx, &p, write);
        add_id(&mut self.live, lid);
    }

    fn declare(&mut self, cx: &ExclCx, pat: PatId, out: &mut Vec<LocalId>) with Alloc {
        collect_pat_locals(pat, cx.ast, cx.res_map, out, cx.ast.pats.len() + 2usize);
        for i in 0usize..out.len() {
            add_id(&mut self.declared, out[i]);
        }
        let mut kept: Vec<LocalId> = Vec::new();
        for i in 0usize..self.live.len() {
            if !has_id(out, self.live[i]) {
                kept.push(self.live[i]);
            }
        }
        self.live = kept;
    }

    /// The locals `bound` take over what `from` carries; a reference bound into a borrowed
    /// scrutinee borrows from it.
    fn bind(&mut self, cx: &ExclCx, pat: PatId, bound: &Vec<LocalId>, from: ExprId, depth: usize) with Alloc {
        // A plain name takes the value; a destructuring pattern may bind references into it.
        let destructures = match cx.ast.pats.get(pat) {
            Option::Some(p) => match &p.kind {
                PatKind::Ident { .. } => false,
                _ => true,
            },
            Option::None => true,
        };
        if destructures && bound.len() > 1usize {
            // The names of one pattern bind disjoint parts.
            self.siblings.push(copy_ids(bound));
        }
        for i in 0usize..bound.len() {
            let lid = bound[i];
            if let Option::Some(t) = cx.types.local_tys.get(&lid) {
                if !self.may_hold(cx, *t, 8usize) {
                    continue;
                }
            }
            let mut got: Vec<Lend> = Vec::new();
            self.lends(cx, from, &mut got, depth);
            let is_ref = self.local_is_ref(cx, lid);
            let is_mut = self.local_is_mut_ref(cx, lid);
            if destructures && is_ref && (is_mut || got.len() == 0usize) {
                let scrut_ref = match cx.types.expr_tys.get(&from) {
                    Option::Some(t) => ty_is_any_ref(*t, cx.types),
                    Option::None => false,
                };
                if scrut_ref {
                    match extract_place(from, cx.ast, cx.res_map, cx.types, depth) {
                        Option::Some(p) => {
                            if self.local_is_mut_ref(cx, p.root) || self.holds_any(p.root) {
                                let mut at: Vec<Reach> = Vec::new();
                                self.targets(cx, &p, &mut at);
                                for k in 0usize..at.len() {
                                    got.push(Lend { reach: copy_reach(&at[k]), exclusive: is_mut });
                                }
                            }
                        }
                        Option::None => {}
                    }
                }
            }
            for k in 0usize..got.len() {
                // A value that borrows through itself adds nothing.
                if got[k].reach.root != lid {
                    self.add_held(lid, &got[k]);
                }
            }
        }
    }

    // ---- The walk --------------------------------------------------------------------------------

    /// The index expressions of a place, last one first.
    fn indices(&mut self, cx: &ExclCx, e: ExprId, depth: usize) -> (found: bool) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return false;
        }
        let next = depth - 1usize;
        match cx.ast.exprs.get(e) {
            Option::Some(x) => match &x.kind {
                ExprKind::Field { base, .. }
                | ExprKind::TupleIndex { base, .. }
                | ExprKind::Unary { op: UnOp::Deref, operand: base } => self.indices(cx, *base, next),
                ExprKind::Index { base, index } => {
                    self.walk(cx, *index, next);
                    let _ = self.indices(cx, *base, next);
                    true
                }
                _ => false,
            },
            Option::None => false,
        }
    }

    /// `e` used as a place: read, or written through `=` / `&mut`.
    fn walk_place(&mut self, cx: &ExclCx, e: ExprId, write: bool, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        match extract_place(e, cx.ast, cx.res_map, cx.types, next) {
            Option::Some(p) => {
                self.access(cx, &p, write);
                let reborrowing = self.reborrowing;
                self.reborrowing = false;
                // The place is held while its indices are evaluated.
                if self.indices(cx, e, next) {
                    self.access(cx, &p, false);
                }
                self.reborrowing = reborrowing;
                add_id(&mut self.live, p.root);
            }
            Option::None => match cx.ast.exprs.get(e) {
                Option::Some(x) => match &x.kind {
                    ExprKind::Field { base, .. }
                    | ExprKind::TupleIndex { base, .. }
                    | ExprKind::Unary { op: UnOp::Deref, operand: base } => self.walk_place(cx, *base, write, next),
                    ExprKind::Index { base, index } => {
                        self.walk(cx, *index, next);
                        self.walk_place(cx, *base, write, next);
                    }
                    _ => self.walk(cx, e, next),
                },
                Option::None => {}
            },
        }
    }

    /// The borrows an operand keeps while the operands after it are evaluated.
    fn hold_operand(&mut self, cx: &ExclCx, arg: ExprId, pass: Passing, depth: usize) with Alloc {
        let (operand, is_borrow, exclusive) = match cx.ast.exprs.get(arg) {
            Option::Some(x) => match &x.kind {
                ExprKind::Unary { op: UnOp::RefMut, operand } => (*operand, true, true),
                ExprKind::Unary { op: UnOp::Ref, operand } => (*operand, true, false),
                _ => (arg, false, false),
            },
            Option::None => (arg, false, false),
        };
        // Explicit `&mut` is exclusive at once. A `&` and the two-phase borrows (a receiver, or
        // a `&mut` local passed on) let the later operands read.
        if is_borrow || pass != Passing::Value {
            match extract_place(operand, cx.ast, cx.res_map, cx.types, depth) {
                Option::Some(p) => {
                    let mut at: Vec<Reach> = Vec::new();
                    self.targets(cx, &p, &mut at);
                    for i in 0usize..at.len() {
                        self.temps.push(Lend { reach: copy_reach(&at[i]), exclusive });
                    }
                    return;
                }
                Option::None => {}
            }
        }
        let mut got: Vec<Lend> = Vec::new();
        self.lends(cx, arg, &mut got, depth);
        for i in 0usize..got.len() {
            self.temps.push(copy_lend(&got[i]));
        }
    }

    fn release(&mut self, mark: usize) {
        while self.temps.len() > mark
            invariant self.temps.len() >= mark
            decreases self.temps.len() - mark
        {
            let _ = self.temps.pop();
        }
        while self.soft.len() > 0usize && self.soft[self.soft.len() - 1usize] >= mark
            decreases self.soft.len()
        {
            let _ = self.soft.pop();
        }
    }

    /// The locals whose references an operand hands to the call: the call uses them.
    fn passed_on(&mut self, cx: &ExclCx, arg: ExprId, depth: usize) with Alloc {
        let mut got: Vec<Lend> = Vec::new();
        self.lends(cx, arg, &mut got, depth);
        for i in 0usize..got.len() {
            add_ids(&mut self.live, &got[i].reach.via);
        }
    }

    /// Operands `from..` in order: each is walked with the borrows of those before it held.
    fn operands(
        &mut self,
        cx: &ExclCx,
        ops: &Vec<ExprId>,
        passing: &Vec<Passing>,
        from: usize,
        method: bool,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        for i in from..ops.len() {
            self.passed_on(cx, ops[i], next);
        }
        let mut j = ops.len();
        while j > from
            invariant j <= ops.len()
            decreases j
        {
            j -= 1usize;
            let mark = self.temps.len();
            for i in 0usize..j {
                let before = self.temps.len();
                self.hold_operand(cx, ops[i], passing[i], next);
                if ((method && i == 0usize) || passing[i] == Passing::Mut) && !self.borrows_explicitly(cx, ops[i]) {
                    for t in before..self.temps.len() {
                        self.soft.push(t);
                    }
                }
            }
            self.walk_operand(cx, ops[j], passing[j], next);
            self.release(mark);
        }
    }

    /// An operand walked as the callee takes it: a `&mut` local passed as `&` is only read.
    fn walk_operand(&mut self, cx: &ExclCx, arg: ExprId, pass: Passing, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        if pass != Passing::Value && extract_place(arg, cx.ast, cx.res_map, cx.types, next).is_some() {
            let reborrowing = self.reborrowing;
            self.reborrowing = !self.borrows_explicitly(cx, arg);
            self.walk_place(cx, arg, pass == Passing::Mut, next);
            self.reborrowing = reborrowing;
        } else {
            self.walk(cx, arg, next);
        }
    }

    fn borrows_explicitly(&self, cx: &ExclCx, e: ExprId) -> bool {
        match cx.ast.exprs.get(e) {
            Option::Some(x) => match &x.kind {
                ExprKind::Unary { op: UnOp::Ref, .. } | ExprKind::Unary { op: UnOp::RefMut, .. } => true,
                _ => false,
            },
            Option::None => false,
        }
    }

    fn walk(&mut self, cx: &ExclCx, e: ExprId, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        let expr = match cx.ast.exprs.get(e) {
            Option::Some(x) => x,
            Option::None => return,
        };
        let sp = expr.span;
        match &expr.kind {
            ExprKind::Lit(_) | ExprKind::Error => {}
            ExprKind::Path(_) | ExprKind::QualPath(_) => {
                if let Option::Some(Resolution::Local(lid)) = cx.res_map.expr_res.get(&e) {
                    let write = self.local_is_mut_ref(cx, *lid);
                    self.use_local(cx, *lid, write, sp);
                }
            }
            ExprKind::Unary { op: UnOp::Ref, operand } => self.walk_place(cx, *operand, false, next),
            ExprKind::Unary { op: UnOp::RefMut, operand } => self.walk_place(cx, *operand, true, next),
            ExprKind::Unary { op: UnOp::Deref, operand } => {
                if extract_place(e, cx.ast, cx.res_map, cx.types, next).is_some() {
                    self.walk_place(cx, e, false, next);
                } else {
                    self.walk(cx, *operand, next);
                }
            }
            ExprKind::Unary { operand, .. } => self.walk(cx, *operand, next),
            ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. } => {
                self.walk_place(cx, e, false, next);
            }
            ExprKind::Binary { op, lhs, rhs } => {
                // A comparison of compound values borrows its left operand across the right.
                let compares = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
                    _ => false,
                };
                let primitive = match cx.types.expr_tys.get(lhs) {
                    Option::Some(t) => match cx.types.arena.tys.get(*t) {
                        Option::Some(n) => match &n.kind {
                            TyKind::Prim(_) => true,
                            _ => false,
                        },
                        Option::None => false,
                    },
                    Option::None => false,
                };
                let mark = self.temps.len();
                if compares && !primitive {
                    self.hold_operand(cx, *lhs, Passing::Shared, next);
                }
                self.walk(cx, *rhs, next);
                self.release(mark);
                self.walk(cx, *lhs, next);
            }
            ExprKind::Call { callee, args } => {
                if !self.recording {
                    self.stored_by_call(cx, e, next);
                }
                let (def, opaque) = self.callee_def(cx, *callee);
                let mut ops: Vec<ExprId> = Vec::new();
                let mut passing: Vec<Passing> = Vec::new();
                for i in 0usize..args.len() {
                    ops.push(args[i].expr);
                    passing.push(self.arg_passing(cx, def, i, args[i].expr));
                }
                if opaque {
                    self.passed_on(cx, *callee, next);
                }
                self.operands(cx, &ops, &passing, 0usize, false, next);
                self.walk(cx, *callee, next);
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                if !self.recording {
                    self.stored_by_call(cx, e, next);
                }
                let def = self.method_def(cx, e);
                let pass = self.receiver_passing(cx, e);
                let mut ops: Vec<ExprId> = Vec::new();
                let mut passing: Vec<Passing> = Vec::new();
                ops.push(*receiver);
                passing.push(pass);
                for i in 0usize..args.len() {
                    ops.push(args[i].expr);
                    passing.push(self.arg_passing(cx, def, i, args[i].expr));
                }
                match extract_place(*receiver, cx.ast, cx.res_map, cx.types, next) {
                    Option::Some(p) => if pass == Passing::Mut {
                        // Two phases: the receiver is read before the arguments and written by
                        // the call, after them.
                        self.reborrowing = true;
                        self.access(cx, &p, true);
                        self.reborrowing = false;
                        add_id(&mut self.live, p.root);
                        self.operands(cx, &ops, &passing, 1usize, true, next);
                        self.walk_place(cx, *receiver, false, next);
                    } else {
                        self.operands(cx, &ops, &passing, 0usize, true, next);
                    },
                    Option::None => self.operands(cx, &ops, &passing, 0usize, true, next),
                }
            }
            ExprKind::Return(value) => {
                self.live = copy_ids(&self.deferred);
                if let Option::Some(v) = value {
                    self.returned(cx, *v, next);
                    self.walk(cx, *v, next);
                }
            }
            ExprKind::Resume(value) => {
                if let Option::Some(v) = value {
                    self.returned(cx, *v, next);
                    self.walk(cx, *v, next);
                }
            }
            ExprKind::Break { value, .. } => {
                self.live = copy_ids(&self.after_loop);
                add_ids(&mut self.live, &self.deferred);
                if let Option::Some(v) = value {
                    let mut got: Vec<Lend> = Vec::new();
                    self.lends(cx, *v, &mut got, next);
                    if got.len() > 0usize {
                        self.refuse(
                            "borrow-conflict",
                            "cannot `break` with a value borrowed through `&mut`",
                            "borrow after the loop",
                            sp,
                        );
                    }
                    self.walk(cx, *v, next);
                }
            }
            ExprKind::Continue { .. } => {
                self.live = copy_ids(&self.loop_head);
                add_ids(&mut self.live, &self.deferred);
            }
            ExprKind::Block(b) => self.walk_block(cx, *b, next),
            ExprKind::If { cond, then_block, else_expr } => {
                let after = copy_ids(&self.live);
                if let Option::Some(x) = else_expr {
                    self.walk(cx, *x, next);
                }
                let else_live = copy_ids(&self.live);
                self.live = after;
                self.walk_block(cx, *then_block, next);
                add_ids(&mut self.live, &else_live);
                self.walk(cx, *cond, next);
            }
            ExprKind::CondLet { pat, scrutinee } => {
                let mut bound: Vec<LocalId> = Vec::new();
                self.declare(cx, *pat, &mut bound);
                if !self.recording {
                    self.bind(cx, *pat, &bound, *scrutinee, next);
                }
                self.walk_place(cx, *scrutinee, false, next);
            }
            ExprKind::Match { scrutinee, arms } => {
                let after = copy_ids(&self.live);
                let mut joined = copy_ids(&self.live);
                for i in 0u32..arms.len() {
                    if let Option::Some(MatchArm::Arm { pat, guard, body, .. }) = cx.ast.arms.get(arms.at(i)) {
                        self.live = copy_ids(&after);
                        match body {
                            ArmBody::Expr(x) => self.walk(cx, *x, next),
                            ArmBody::Assign { lhs, op, rhs } => self.walk_assign(cx, *op, *lhs, *rhs, next),
                        }
                        if let Option::Some(g) = guard {
                            self.walk(cx, *g, next);
                        }
                        let mut bound: Vec<LocalId> = Vec::new();
                        self.declare(cx, *pat, &mut bound);
                        if !self.recording {
                            self.bind(cx, *pat, &bound, *scrutinee, next);
                        }
                        add_ids(&mut joined, &self.live);
                    }
                }
                self.live = joined;
                self.walk_place(cx, *scrutinee, false, next);
            }
            ExprKind::Loop { body, .. } => self.walk_loop(cx, Option::None, *body, next),
            ExprKind::While { cond, body, .. } => self.walk_loop(cx, Option::Some(*cond), *body, next),
            ExprKind::For { pat, iter_expr, body, .. } => {
                let mark = self.temps.len();
                // The iterator keeps what it borrows while the body runs.
                self.hold_operand(cx, *iter_expr, Passing::Value, next);
                self.walk_loop(cx, Option::None, *body, next);
                self.release(mark);
                let mut bound: Vec<LocalId> = Vec::new();
                self.declare(cx, *pat, &mut bound);
                if !self.recording {
                    self.bind(cx, *pat, &bound, *iter_expr, next);
                }
                self.walk(cx, *iter_expr, next);
            }
            ExprKind::Closure { body, .. } => self.walk_closure(cx, body, sp, next),
            ExprKind::Handle { scrutinee, arms, .. } => {
                let after = copy_ids(&self.live);
                let mut joined = copy_ids(&self.live);
                for i in 0u32..arms.len() {
                    if let Option::Some(arm) = cx.ast.handler_arms.get(arms.at(i)) {
                        self.live = copy_ids(&after);
                        match &arm.body {
                            ArmBody::Expr(x) => self.walk(cx, *x, next),
                            ArmBody::Assign { lhs, op, rhs } => self.walk_assign(cx, *op, *lhs, *rhs, next),
                        }
                        add_ids(&mut joined, &self.live);
                    }
                }
                self.live = joined;
                self.walk(cx, *scrutinee, next);
            }
            ExprKind::StructLit { fields, base, .. } => {
                if let Option::Some(b) = base {
                    self.walk(cx, *b, next);
                }
                let mut j = fields.len();
                while j > 0usize
                    invariant j <= fields.len()
                    decreases j
                {
                    j -= 1usize;
                    let mark = self.temps.len();
                    for i in 0usize..j {
                        if let FieldInitAst::Field { value: Option::Some(v), .. } = &fields[i] {
                            self.hold_operand(cx, *v, Passing::Value, next);
                        }
                    }
                    match &fields[j] {
                        FieldInitAst::Field { value: Option::Some(v), .. } => self.walk(cx, *v, next),
                        FieldInitAst::Field { name, value: Option::None, span, .. } => {
                            if let Option::Some(lid) = cx.types.shorthand_field_locals.get(&(name.file.index(), name.lo, name.hi)) {
                                self.use_local(cx, *lid, false, *span);
                            }
                        }
                        _ => {}
                    }
                    self.release(mark);
                }
            }
            ExprKind::Tuple(args) => {
                let mut ops: Vec<ExprId> = Vec::new();
                let mut passing: Vec<Passing> = Vec::new();
                for i in 0usize..args.len() {
                    ops.push(args[i].expr);
                    passing.push(Passing::Value);
                }
                self.operands(cx, &ops, &passing, 0usize, false, next);
            }
            ExprKind::Array(elems) => {
                let mut ops: Vec<ExprId> = Vec::new();
                let mut passing: Vec<Passing> = Vec::new();
                for i in 0usize..elems.len() {
                    ops.push(elems[i]);
                    passing.push(Passing::Value);
                }
                self.operands(cx, &ops, &passing, 0usize, false, next);
            }
            ExprKind::Repeat { elem, count } => {
                self.walk(cx, *count, next);
                self.walk(cx, *elem, next);
            }
            ExprKind::Try(x)
            | ExprKind::Cast { expr: x, .. }
            | ExprKind::Labeled { body: x, .. } => self.walk(cx, *x, next),
            ExprKind::Range { lo, hi, .. } => {
                if let Option::Some(x) = hi {
                    self.walk(cx, *x, next);
                }
                if let Option::Some(x) = lo {
                    self.walk(cx, *x, next);
                }
            }
            ExprKind::Quant { body, .. } => self.walk_block(cx, *body, next),
            ExprKind::Calc { start, steps } => {
                for i in 0usize..steps.len() {
                    self.walk(cx, steps[i].rhs, next);
                }
                self.walk(cx, *start, next);
            }
            ExprKind::Induction { .. }
            | ExprKind::Quote { .. }
            | ExprKind::Splice(_)
            | ExprKind::ByExpr(_) => {}
        }
    }

    /// A returned value may not borrow through a `&mut`: callers rely on that.
    fn returned(&mut self, cx: &ExclCx, v: ExprId, depth: usize) with Diag + Alloc {
        if !self.report || self.recording {
            return;
        }
        let mut got: Vec<Lend> = Vec::new();
        self.lends(cx, v, &mut got, depth);
        if got.len() > 0usize {
            let sp = match cx.ast.exprs.get(v) {
                Option::Some(x) => x.span,
                Option::None => return,
            };
            self.refuse(
                "escaping-local-loan",
                "cannot return a value borrowed through `&mut`",
                "return an owned value, or take the parameter by `&`",
                sp,
            );
        }
    }

    fn walk_loop(&mut self, cx: &ExclCx, cond: Option<ExprId>, body: BlockId, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        if self.recording {
            self.walk_block(cx, body, next);
            if let Option::Some(c) = cond {
                self.walk(cx, c, next);
            }
            return;
        }
        // Everything declared outside and used inside stays live around the loop.
        let after = copy_ids(&self.live);
        let saved_used = copy_ids(&self.used);
        let saved_declared = copy_ids(&self.declared);
        self.used = Vec::new();
        self.declared = Vec::new();
        self.recording = true;
        self.walk_block(cx, body, next);
        if let Option::Some(c) = cond {
            self.walk(cx, c, next);
        }
        self.recording = false;
        let mut head = copy_ids(&after);
        for i in 0usize..self.used.len() {
            if !has_id(&self.declared, self.used[i]) {
                add_id(&mut head, self.used[i]);
            }
        }
        self.used = saved_used;
        self.declared = saved_declared;
        let outer_after = copy_ids(&self.after_loop);
        let outer_head = copy_ids(&self.loop_head);
        self.after_loop = copy_ids(&after);
        self.loop_head = copy_ids(&head);
        self.live = copy_ids(&head);
        self.walk_block(cx, body, next);
        if let Option::Some(c) = cond {
            add_ids(&mut self.live, &after);
            self.walk(cx, c, next);
        }
        add_ids(&mut self.live, &head);
        self.after_loop = outer_after;
        self.loop_head = outer_head;
    }

    /// A closure borrows what it captures: `&mut` if the body writes it, and the borrows a
    /// captured reference holds.
    fn walk_closure(&mut self, cx: &ExclCx, body: &ClosureBody, span: Span, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        if self.recording {
            self.walk_closure_body(cx, body, next);
            return;
        }
        let saved_live = copy_ids(&self.live);
        let saved_used = copy_ids(&self.used);
        let saved_written = copy_ids(&self.written);
        let saved_declared = copy_ids(&self.declared);
        self.used = Vec::new();
        self.written = Vec::new();
        self.declared = Vec::new();
        self.recording = true;
        self.walk_closure_body(cx, body, next);
        self.recording = false;
        let mut captured: Vec<LocalId> = Vec::new();
        let mut written: Vec<LocalId> = Vec::new();
        for i in 0usize..self.used.len() {
            if !has_id(&self.declared, self.used[i]) {
                captured.push(self.used[i]);
                if has_id(&self.written, self.used[i]) {
                    written.push(self.used[i]);
                }
            }
        }
        self.used = saved_used;
        self.written = saved_written;
        self.declared = saved_declared;
        // The body runs later, on its own.
        self.live = Vec::new();
        self.walk_closure_body(cx, body, next);
        self.live = saved_live;
        for i in 0usize..captured.len() {
            self.use_local(cx, captured[i], has_id(&written, captured[i]), span);
        }
    }

    fn walk_closure_body(&mut self, cx: &ExclCx, body: &ClosureBody, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        match body {
            ClosureBody::TypedBlock { body: b, .. } => self.walk_block(cx, *b, next),
            ClosureBody::Expr(x) => self.walk(cx, *x, next),
            ClosureBody::Assign { lhs, op, rhs, .. } => self.walk_assign(cx, *op, *lhs, *rhs, next),
        }
    }

    /// The borrows a closure value holds, for the local it is bound to.
    fn closure_lends(&mut self, cx: &ExclCx, init: ExprId, bound: &Vec<LocalId>, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize || bound.len() != 1usize {
            return;
        }
        let saved_used = copy_ids(&self.used);
        let saved_written = copy_ids(&self.written);
        let saved_declared = copy_ids(&self.declared);
        let saved_live = copy_ids(&self.live);
        self.used = Vec::new();
        self.written = Vec::new();
        self.declared = Vec::new();
        self.recording = true;
        if let Option::Some(x) = cx.ast.exprs.get(init) {
            if let ExprKind::Closure { body, .. } = &x.kind {
                self.walk_closure_body(cx, body, depth - 1usize);
            }
        }
        self.recording = false;
        for i in 0usize..self.used.len() {
            let lid = self.used[i];
            if has_id(&self.declared, lid) {
                continue;
            }
            let writes = has_id(&self.written, lid);
            let mut got: Vec<Lend> = Vec::new();
            self.local_lends(cx, lid, &mut got);
            if got.len() == 0usize && writes {
                got.push(Lend { reach: Reach { root: lid, steps: Vec::new(), via: Vec::new() }, exclusive: true });
            }
            for k in 0usize..got.len() {
                let mut l = copy_lend(&got[k]);
                l.exclusive = l.exclusive && writes;
                self.add_held(bound[0usize], &l);
            }
        }
        self.used = saved_used;
        self.written = saved_written;
        self.declared = saved_declared;
        self.live = saved_live;
    }

    fn walk_assign(&mut self, cx: &ExclCx, op: AssignOp, lhs: ExprId, rhs: ExprId, depth: usize)
        with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        match extract_place(lhs, cx.ast, cx.res_map, cx.types, next) {
            Option::Some(p) => {
                // The target takes over what the value borrows.
                if !self.recording && self.expr_may_hold(cx, rhs) {
                    let mut got: Vec<Lend> = Vec::new();
                    self.lends(cx, rhs, &mut got, next);
                    let mut at: Vec<Reach> = Vec::new();
                    self.targets(cx, &p, &mut at);
                    for k in 0usize..got.len() {
                        if got[k].reach.root != p.root {
                            self.add_held(p.root, &got[k]);
                            for t in 0usize..at.len() {
                                if at[t].root != p.root && got[k].reach.root != at[t].root {
                                    self.add_held(at[t].root, &got[k]);
                                }
                            }
                        }
                    }
                }
                if p.steps.len() == 0usize && op == AssignOp::Assign && self.local_is_ref(cx, p.root) {
                    // Pointing a reference elsewhere uses nothing it named before.
                    let mut kept: Vec<LocalId> = Vec::new();
                    for i in 0usize..self.live.len() {
                        if self.live[i] != p.root {
                            kept.push(self.live[i]);
                        }
                    }
                    self.live = kept;
                } else {
                    self.walk_place(cx, lhs, true, next);
                }
            }
            Option::None => self.walk_place(cx, lhs, true, next),
        }
        self.walk(cx, rhs, next);
    }

    /// Shared views in the other operands may be kept in what a `&mut` operand names.
    fn stored_by_call(&mut self, cx: &ExclCx, e: ExprId, depth: usize) with Alloc {
        let expr = match cx.ast.exprs.get(e) {
            Option::Some(x) => x,
            Option::None => return,
        };
        let mut ops: Vec<ExprId> = Vec::new();
        let mut muts: Vec<bool> = Vec::new();
        match &expr.kind {
            ExprKind::Call { callee, args } => {
                let (def, _) = self.callee_def(cx, *callee);
                for i in 0usize..args.len() {
                    ops.push(args[i].expr);
                    muts.push(self.arg_passing(cx, def, i, args[i].expr) == Passing::Mut);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                let def = self.method_def(cx, e);
                ops.push(*receiver);
                muts.push(self.receiver_passing(cx, e) == Passing::Mut);
                for i in 0usize..args.len() {
                    ops.push(args[i].expr);
                    muts.push(self.arg_passing(cx, def, i, args[i].expr) == Passing::Mut);
                }
            }
            _ => return,
        }
        for i in 0usize..ops.len() {
            if !muts[i] {
                continue;
            }
            let operand = match cx.ast.exprs.get(ops[i]) {
                Option::Some(x) => match &x.kind {
                    ExprKind::Unary { op: UnOp::RefMut, operand } => *operand,
                    _ => ops[i],
                },
                Option::None => ops[i],
            };
            // Only a place whose type can keep a reference.
            let keeps = match cx.types.expr_tys.get(&operand) {
                Option::Some(t) => match cx.types.arena.tys.get(*t) {
                    Option::Some(n) => match &n.kind {
                        TyKind::Ref { inner, .. } => self.may_hold(cx, *inner, 8usize),
                        _ => self.may_hold(cx, *t, 8usize),
                    },
                    Option::None => true,
                },
                Option::None => true,
            };
            if !keeps {
                continue;
            }
            let mut got: Vec<Lend> = Vec::new();
            for j in 0usize..ops.len() {
                if j != i && !muts[j] {
                    self.lends(cx, ops[j], &mut got, depth);
                }
            }
            for k in 0usize..got.len() {
                got[k].exclusive = false;
            }
            if got.len() == 0usize {
                continue;
            }
            match extract_place(operand, cx.ast, cx.res_map, cx.types, depth) {
                Option::Some(p) => {
                    let mut at: Vec<Reach> = Vec::new();
                    self.targets(cx, &p, &mut at);
                    for t in 0usize..at.len() {
                        for k in 0usize..got.len() {
                            if got[k].reach.root != at[t].root && !self.local_is_ref(cx, at[t].root) {
                                self.add_held(at[t].root, &got[k]);
                            }
                        }
                    }
                }
                Option::None => {}
            }
        }
    }

    fn walk_block(&mut self, cx: &ExclCx, b: BlockId, depth: usize) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next = depth - 1usize;
        let block = match cx.ast.blocks.get(b) {
            Option::Some(x) => x,
            Option::None => return,
        };
        // A `defer` runs at every exit after it: what it uses stays live to the end.
        let saved_deferred = copy_ids(&self.deferred);
        for i in 0u32..block.stmts.len() {
            if let Option::Some(stmt) = cx.ast.stmts.get(block.stmts.at(i)) {
                if let StmtKind::Defer(db) = &stmt.kind {
                    let after = copy_ids(&self.live);
                    self.live = Vec::new();
                    self.walk_block(cx, *db, next);
                    add_ids(&mut self.deferred, &self.live);
                    self.live = after;
                    add_ids(&mut self.live, &self.deferred);
                }
            }
        }
        if let Option::Some(t) = block.tail {
            self.walk(cx, t, next);
        }
        let mut i = block.stmts.len();
        while i > 0u32
            invariant i <= block.stmts.len()
            decreases i
        {
            i -= 1u32;
            if let Option::Some(stmt) = cx.ast.stmts.get(block.stmts.at(i)) {
                match &stmt.kind {
                    StmtKind::Let { pat, init, else_block, .. } => {
                        let mut bound: Vec<LocalId> = Vec::new();
                        self.declare(cx, *pat, &mut bound);
                        if !self.recording {
                            self.closure_lends(cx, *init, &bound, next);
                            self.bind(cx, *pat, &bound, *init, next);
                        }
                        if let Option::Some(eb) = else_block {
                            let after = copy_ids(&self.live);
                            self.walk_block(cx, *eb, next);
                            add_ids(&mut self.live, &after);
                        }
                        self.walk(cx, *init, next);
                    }
                    StmtKind::Assign { op, lhs, rhs, .. } => self.walk_assign(cx, *op, *lhs, *rhs, next),
                    StmtKind::GhostAssign { op, lhs, rhs, .. } => self.walk_assign(cx, *op, *lhs, *rhs, next),
                    StmtKind::Expr { expr, .. } => self.walk(cx, *expr, next),
                    StmtKind::GhostBlock(expr) | StmtKind::GhostExpr { expr, .. } => self.walk(cx, *expr, next),
                    StmtKind::Assert { pred, .. } => self.walk(cx, *pred, next),
                    StmtKind::Defer(_) | StmtKind::Empty | StmtKind::LocalItem(_) => {}
                }
            }
        }
        self.deferred = saved_deferred;
    }
}

/// Checks the `&mut` borrows of one `fn` body.
pub fn check_exclusive(fn_item: &FnItem, cx: &ExclCx) with Diag + Alloc {
    let body = match fn_item.body {
        Option::Some(b) => b,
        Option::None => return,
    };
    let depth = cx.ast.exprs.len() + cx.ast.blocks.len() + 8usize;
    let mut st = Excl::new();
    if let Option::Some(sp) = fn_item.params.self_param {
        if sp.is_ref && carried_only_from(&fn_item.tail.loans) {
            st.protected = Option::Some(find_self_local_id(body, cx.res_map));
        }
    }
    // Walk until every local's borrows are known, then once more to report.
    let mut round = 0u32;
    while round < 4u32
        invariant round <= 4u32
        decreases 4u32 - round
    {
        round += 1u32;
        let before = st.held.len();
        st.live = Vec::new();
        st.walk_block(cx, body, depth);
        if st.held.len() == before {
            break;
        }
    }
    st.report = true;
    st.live = Vec::new();
    if let Option::Some(block) = cx.ast.blocks.get(body) {
        if let Option::Some(t) = block.tail {
            st.returned(cx, t, depth);
        }
    }
    st.walk_block(cx, body, depth);
}
