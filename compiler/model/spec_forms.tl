//! Function and compound values, call preconditions and binding forms of specifications
//! (`compiler/model/spec_forms.tl`).
//!
//! A value of a machine-typed slot is checked where it is built. Function values carry their
//! parameter and result types to their applications; compound values are checked part by part.

use compiler::elab::law_scope::type_key;
use compiler::front::parse::{ArgAst, AstArena, BinOp, BlockId, ClauseKind, ClosureBody, ExprId, ExprKind, FnItem, ImplMemberKind, ItemKind, LitAst, PatElem, PatKind, QuantBinder, RetTypeAst, StmtKind, TypeId, TypeKind, TypePathAst, UnOp};
use compiler::front::spec_src::{SrcBind, SrcTy, pat_ident_name, spec_stmt_refusal, str_eq, type_path_segs};
use compiler::model::core_safety::{unpack_prod_ty_cs, unpack_prod_val_cs};
pub use compiler::model::lean_contract::{contract_fvar, imported_law};
use compiler::model::spec_ast::{AstCrateState, AstRecCtx};
use compiler::model::spec_elab::{ProofState, SpecElabCtx, SpecElabErr};
use compiler::model::spec_ob::{AstLocal, CmpSide, bound_prop, src_env, src_self, to_bits, word_range};
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u32, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::arena::Id;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use term::arena::{BinderInfo, FVarId, TermId, TermNode};
use term::names::{Name, NameId};

impl AstCrateState {
    /// The source type of `eid` where translating the enclosing expression relies on it; lowering
    /// `eid` against it proves it on every path that can produce the value.
    pub(crate) fn relied_src(&self, srcs: &[String], ast: &AstArena, eid: ExprId, locals: &[AstLocal]) -> SrcTy with Alloc + div {
        let s = self.src_ty(srcs, ast, eid, locals);
        if self.ix.src_holds_machine(srcs, ast, s) { s } else { SrcTy::Unknown }
    }

    /// A compound or function value flowing into a slot of such a type must be built from parts
    /// checked against the slot, or already have a type that fits it. (Scalars: `range_check`.)
    pub(crate) fn compound_check(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        t: TermId,
        locals: &[AstLocal],
        want: SrcTy,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<(), SpecElabErr> with Alloc + div
        decreases limit
    {
        let holds = match want {
            SrcTy::Fn(_) => true,
            SrcTy::Word(_, _) => false,
            _ => self.ix.src_holds_machine(srcs, ast, want),
        };
        if !holds || self.ob.lenient || self.builds_value(ctx, srcs, ast, eid, t, locals) {
            return Result::Ok(());
        }
        let s = self.src_ty(srcs, ast, eid, locals);
        if self.ix.src_compat(srcs, ast, s, want, 32u32) {
            return Result::Ok(());
        }
        if let Option::Some(local) = self.local_named(srcs, ast, eid, locals) {
            if self.recheck_built(ctx, srcs, ast, local, locals, want, rec_ctx, limit)? {
                return Result::Ok(());
            }
        }
        Result::Err(SpecElabErr::Obligation(String::from_str("value may not fit its machine integer type")))
    }

    /// A local bound to a value built without a type is checked where it is used: its parts are
    /// lowered again against `want`, under the bindings they were lowered with (no lowered value
    /// depends on the expected type). `false` if `term` is not such a local.
    pub(crate) fn recheck_built(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        term: TermId,
        locals: &[AstLocal],
        want: SrcTy,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<bool, SpecElabErr> with Alloc + div
        decreases limit
    {
        let mut k = self.built_locals.len();
        while k > 0usize decreases k {
            k -= 1usize;
            let (bound, init, mark) = self.built_locals[k];
            if bound == term {
                if limit == 0u32 || mark > locals.len() {
                    return Result::Ok(false);
                }
                let mut at = Vec::<AstLocal>::with_capacity(mark);
                for i in 0usize..mark {
                    at.push(locals[i].clone_local());
                }
                self.ob.want = want;
                let _ = self.lower_expr(ctx, srcs, ast, init, false, Option::None, &mut at, rec_ctx, limit - 1u32)?;
                return Result::Ok(true);
            }
        }
        Result::Ok(false)
    }

    /// The term of the local a single-segment path names.
    pub(crate) fn local_named(&self, srcs: &[String], ast: &AstArena, eid: ExprId, locals: &[AstLocal]) -> Option<TermId> with Alloc {
        let ExprKind::Path(p) = &ast.exprs.as_slice()[(eid).as_usize()].kind else {
            return Option::None;
        };
        let segs = type_path_segs(srcs, p);
        if segs.len() != 1usize {
            return Option::None;
        }
        let mut i = locals.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if str_eq(locals[i].name.as_str(), segs[0usize].as_str()) {
                return Option::Some(locals[i].term);
            }
        }
        Option::None
    }

    /// `true` for expressions whose parts are checked against the expected type as they are lowered.
    pub(crate) fn builds_value(&self, ctx: &SpecElabCtx, srcs: &[String], ast: &AstArena, eid: ExprId, t: TermId, locals: &[AstLocal]) -> bool with Alloc + div {
        match &ast.exprs.as_slice()[(eid).as_usize()].kind {
            ExprKind::Block(_) | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Array(_)
            | ExprKind::Tuple(_) | ExprKind::StructLit { .. } | ExprKind::Closure { .. } => true,
            ExprKind::Unary { op, operand: _ } => *op == UnOp::Ref || *op == UnOp::Deref,
            ExprKind::Binary { op, lhs: _, rhs: _ } => *op == BinOp::Append,
            // A call or method builds its value only when a constructor or built-in operation
            // lowered it: a user function of the same name checks nothing against the expected type.
            ExprKind::Call { .. } => self.built_term == Option::Some(t),
            ExprKind::MethodCall { .. } => {
                // String bytes are `u8` by construction.
                if let Option::Some((h, _)) = ctx.unfold_app1(t) {
                    if ctx.helpers.string_bytes_emitted && h == ctx.helpers.string_bytes_def {
                        return true;
                    }
                }
                self.built_term == Option::Some(t)
            }
            ExprKind::Path(p) => {
                let segs = type_path_segs(srcs, p);
                if segs.len() >= 2usize && str_eq(segs[segs.len() - 2usize].as_str(), "Option") && str_eq(segs[segs.len() - 1usize].as_str(), "None") {
                    return true;
                }
                if segs.len() == 1usize {
                    let mut i = locals.len();
                    while i > 0usize decreases i {
                        i -= 1usize;
                        if str_eq(locals[i].name.as_str(), segs[0usize].as_str()) {
                            return self.fn_local(locals[i].term).is_some();
                        }
                    }
                }
                self.fn_item_of_path(srcs, p).is_some()
            }
            _ => false,
        }
    }

    /// Resolves names as in an item of `file` whose `Self` is `self_ty`; returns the previous pair.
    pub(crate) fn set_scope(&mut self, self_ty: String, file: u32) -> (String, u32) with Alloc {
        let prev = (self.scope.cur_self_ty.clone(), self.scope.cur_file);
        self.ix.cur_self = self_ty.clone();
        self.scope.cur_self_ty = self_ty;
        self.scope.cur_file = file;
        prev
    }

    /// The `Self` type and file in which the names of the function `full` resolve.
    fn decl_scope(&self, ast: &AstArena, full: &String) -> (String, u32) with Alloc {
        let (item_id, self_ty) = match self.fn_by_full.get(full) {
            Option::Some(i) => (self.fns[*i].item_id, match &self.fns[*i].self_type_name { Option::Some(s) => s.clone(), Option::None => String::new() }),
            Option::None => match self.kernel_fn_by_name.get(full) {
                Option::Some(k) => (self.kernel_fns[*k].item_id, String::new()),
                Option::None => return (self.scope.cur_self_ty.clone(), self.scope.cur_file),
            },
        };
        (self_ty, (&ast.items.as_slice()[(Id::from_raw(item_id)).as_usize()]).span.file.0)
    }

    /// The function item a path used as a value names, resolved as `lower_path_expr` resolves it:
    /// a different answer would leave that function's preconditions unchecked.
    pub(crate) fn fn_item_of_path(&self, srcs: &[String], p: &TypePathAst) -> Option<usize> with Alloc {
        let segs = self.scope.expr_path_segs(srcs, p);
        if segs.is_empty() {
            return Option::None;
        }
        let last = segs[segs.len() - 1usize].as_str();
        if segs.len() >= 2usize {
            let mut full = segs[segs.len() - 2usize].clone();
            full.push_str("::");
            full.push_str(last);
            if self.ix.variants.contains_key(&full) {
                return Option::None;
            }
            if let Option::Some(i) = self.fn_by_full.get(&full) {
                return if self.fns[*i].is_const { Option::None } else { Option::Some(*i) };
            }
        }
        if !self.scope.last_segment_may_name(segs.as_slice()) {
            return Option::None;
        }
        match self.fn_by_full.get(&String::from_str(last)) {
            Option::Some(i) => if self.fns[*i].is_const { Option::None } else { Option::Some(*i) },
            Option::None => Option::None,
        }
    }

    /// The expression that built the function value the path `eid` names, if it names one.
    pub(crate) fn path_fn_value(&self, srcs: &[String], ast: &AstArena, eid: ExprId, p: &TypePathAst, locals: &[AstLocal]) -> Option<ExprId> with Alloc {
        let segs = type_path_segs(srcs, p);
        if segs.len() == 1usize {
            let mut i = locals.len();
            while i > 0usize decreases i {
                i -= 1usize;
                if str_eq(locals[i].name.as_str(), segs[0usize].as_str()) {
                    return self.fn_local(locals[i].term);
                }
            }
        }
        if self.fn_item_of_path(srcs, p).is_some() { Option::Some(eid) } else { Option::None }
    }

    /// Declared parameter types of what the call `callee(..)` applies: the closure or function item
    /// it denotes, else its function type.
    pub(crate) fn callee_param_tys(&self, srcs: &[String], ast: &AstArena, callee: ExprId, locals: &[AstLocal]) -> Option<Vec<Option<TypeId>>> with Alloc + div {
        let e = peel_value(ast, callee);
        let value = match &ast.exprs.as_slice()[(e).as_usize()].kind {
            ExprKind::Closure { .. } => Option::Some(e),
            ExprKind::Path(p) => self.path_fn_value(srcs, ast, e, p, locals),
            _ => Option::None,
        };
        if let Option::Some(fe) = value {
            return self.fn_value_param_tys(srcs, ast, fe);
        }
        match self.src_ty(srcs, ast, callee, locals) {
            SrcTy::Fn(tid) => {
                if let TypeKind::GhostFn { params, ret: _ } = &ast.types.as_slice()[(tid).as_usize()].kind {
                    let mut out = Vec::<Option<TypeId>>::with_capacity(params.len());
                    for i in 0usize..params.len() {
                        out.push(Option::Some(params[i]));
                    }
                    return Option::Some(out);
                }
            }
            // A map or set is applied to its keys or elements.
            SrcTy::Map(k, _) => {
                let mut out = Vec::<Option<TypeId>>::new();
                out.push(Option::Some(k));
                return Option::Some(out);
            }
            SrcTy::Set(t) => {
                let mut out = Vec::<Option<TypeId>>::new();
                out.push(Option::Some(t));
                return Option::Some(out);
            }
            _ => {}
        }
        Option::None
    }

    /// For an unannotated `let`: the function value `init` builds (a closure or function item), and
    /// whether it instead copies a local that holds one.
    pub(crate) fn fn_value_init(&self, srcs: &[String], ast: &AstArena, init: ExprId, locals: &[AstLocal]) -> (Option<ExprId>, bool) with Alloc {
        let e = peel_value(ast, init);
        match &ast.exprs.as_slice()[(e).as_usize()].kind {
            ExprKind::Closure { .. } => (Option::Some(e), false),
            ExprKind::Path(p) => {
                let segs = type_path_segs(srcs, p);
                if segs.len() == 1usize {
                    let mut i = locals.len();
                    while i > 0usize decreases i {
                        i -= 1usize;
                        if str_eq(locals[i].name.as_str(), segs[0usize].as_str()) {
                            return (Option::None, self.fn_local(locals[i].term).is_some());
                        }
                    }
                }
                if self.fn_item_of_path(srcs, p).is_some() {
                    return (Option::Some(e), false);
                }
                (Option::None, false)
            }
            _ => (Option::None, false),
        }
    }

    /// The expression that bound the local with term `term`, when it is a function value.
    pub(crate) fn fn_local(&self, term: TermId) -> Option<ExprId> {
        let mut i = self.fn_locals.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.fn_locals[i].0 == term {
                return Option::Some(self.fn_locals[i].1);
            }
        }
        Option::None
    }

    /// The number of bindings the function value held by `term` saw: its body refers to those, not
    /// to later ones of the same names. `len` when `term` holds no local function value.
    pub(crate) fn fn_scope(&self, term: TermId, len: usize) -> usize {
        let mut i = self.fn_locals.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.fn_locals[i].0 == term {
                let mark = self.fn_locals[i].2;
                return if mark < len { mark } else { len };
            }
        }
        len
    }

    /// `fn_scope` of the function value the expression `eid` names.
    pub(crate) fn scope_of(&self, srcs: &[String], ast: &AstArena, eid: ExprId, locals: &[AstLocal]) -> usize with Alloc {
        match self.local_named(srcs, ast, eid, locals) {
            Option::Some(t) => self.fn_scope(t, locals.len()),
            Option::None => locals.len(),
        }
    }

    /// Declared parameter types of the function value `eid`: a closure literal or a function item
    /// (`None` entries have no declared type).
    pub(crate) fn fn_value_param_tys(&self, srcs: &[String], ast: &AstArena, eid: ExprId) -> Option<Vec<Option<TypeId>>> with Alloc {
        match &ast.exprs.as_slice()[(eid).as_usize()].kind {
            ExprKind::Closure { is_move: _, params, body: _ } => {
                let mut out = Vec::<Option<TypeId>>::with_capacity(params.len());
                for i in 0usize..params.len() {
                    out.push(params[i].ty);
                }
                Option::Some(out)
            }
            ExprKind::Path(p) => {
                let full = &self.fns[self.fn_item_of_path(srcs, p)?].full_name;
                let mut out = Vec::<Option<TypeId>>::new();
                if let Option::Some(h) = self.ix.fn_has_self.get(full) {
                    if *h {
                        out.push(Option::None);
                    }
                }
                if let Option::Some(tys) = self.ix.fn_params.get(full) {
                    for i in 0usize..tys.len() {
                        out.push(Option::Some(tys[i]));
                    }
                }
                Option::Some(out)
            }
            _ => Option::None,
        }
    }

    pub(crate) fn opt_type_src(&self, srcs: &[String], ast: &AstArena, tid: Option<TypeId>) -> SrcTy with Alloc + div {
        match tid {
            Option::Some(t) => self.ix.src_of_type(srcs, ast, t, SrcTy::Unknown, 32u32),
            Option::None => SrcTy::Unknown,
        }
    }

    /// `true` when a function with parameters `params` may be applied to every argument a function
    /// value of source type `f` is applied to.
    pub(crate) fn params_accept(&self, srcs: &[String], ast: &AstArena, params: &[Option<TypeId>], f: SrcTy) -> bool with Alloc + div {
        for i in 0usize..params.len() {
            let p = self.opt_type_src(srcs, ast, params[i]);
            if !self.ix.src_compat(srcs, ast, self.ix.fn_param_src(srcs, ast, f, i, SrcTy::Unknown), p, 32u32) {
                return false;
            }
        }
        true
    }

    /// `true` when every result of the function value `eid`, built under the first `scope`
    /// bindings, fits `want`.
    pub(crate) fn result_fits(&self, srcs: &[String], ast: &AstArena, eid: ExprId, want: SrcTy, args: (SrcTy, SrcTy), locals: &[AstLocal], scope: usize) -> bool with Alloc + div {
        match &ast.exprs.as_slice()[(eid).as_usize()].kind {
            ExprKind::Closure { is_move: _, params, body } => match body {
                ClosureBody::TypedBlock { ret: RetTypeAst::Unnamed(t), .. } => {
                    self.ix.src_compat(srcs, ast, self.opt_type_src(srcs, ast, Option::Some(*t)), want, 32u32)
                }
                ClosureBody::Expr(be) => {
                    let mut env = src_env(locals);
                    env.truncate(scope);
                    for i in 0usize..params.len() {
                        let passed = if i == 0usize { args.0 } else if i == 1usize { args.1 } else { SrcTy::Unknown };
                        let ty = if params[i].ty.is_none() { passed } else { self.opt_type_src(srcs, ast, params[i].ty) };
                        env.push(SrcBind { name: pat_ident_name(srcs, ast, params[i].pat), ty });
                    }
                    if let SrcTy::Word(bits, signed) = want {
                        return self.ix.fits(srcs, ast, *be, bits, signed, &mut env, src_self(locals), 32u32);
                    }
                    self.ix.src_compat(srcs, ast, self.ix.expr_src(srcs, ast, *be, &mut env, src_self(locals), 32u32), want, 32u32)
                }
                _ => !self.ix.src_holds_machine(srcs, ast, want),
            },
            ExprKind::Path(p) => match self.fn_item_of_path(srcs, p) {
                Option::Some(i) => self.ix.src_compat(srcs, ast, self.ix.result_src(srcs, ast, &self.fns[i].full_name), want, 32u32),
                Option::None => !self.ix.src_holds_machine(srcs, ast, want),
            },
            _ => !self.ix.src_holds_machine(srcs, ast, want),
        }
    }

    /// A function item or closure local used as a value must only meet arguments its parameters
    /// accept: its applications are checked (`checked`), or its expected type ensures it.
    pub(crate) fn check_fn_value(&self, srcs: &[String], ast: &AstArena, eid: ExprId, want: SrcTy, checked: bool, locals: &[AstLocal], scope: usize) -> Result<(), SpecElabErr> with Alloc + div {
        if self.ob.lenient {
            return Result::Ok(());
        }
        // A function value drops its function's preconditions, which the body may rely on.
        if let ExprKind::Path(p) = &ast.exprs.as_slice()[(eid).as_usize()].kind {
            if let Option::Some(i) = self.fn_item_of_path(srcs, p) {
                if self.has_requires(ast, i) {
                    return Result::Err(SpecElabErr::Obligation(String::from_str("a function with preconditions may not be used as a value")));
                }
            }
        }
        let params = match self.fn_value_param_tys(srcs, ast, eid) {
            Option::Some(p) => p,
            Option::None => return Result::Ok(()),
        };
        let accepted = checked || self.params_accept(srcs, ast, params.as_slice(), want);
        let ret = self.ix.fn_ret_src(srcs, ast, want, SrcTy::Unknown);
        if accepted && (checked || self.result_fits(srcs, ast, eid, ret, (SrcTy::Unknown, SrcTy::Unknown), locals, scope)) {
            return Result::Ok(());
        }
        Result::Err(SpecElabErr::Obligation(String::from_str("function value may be applied outside its machine integer parameter types")))
    }

    /// `true` when the function item `i` states preconditions.
    pub(crate) fn has_requires(&self, ast: &AstArena, i: usize) -> bool {
        let it = (&ast.items.as_slice()[(Id::from_raw(self.fns[i].item_id)).as_usize()]);
        let f: &FnItem = match (&it.kind, self.fns[i].impl_member_idx) {
            (ItemKind::Fn(f), Option::None) => f,
            (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind {
                ImplMemberKind::Fn(f) => f,
                _ => return false,
            },
            _ => return false,
        };
        for ci in 0u32..f.tail.clauses.len() {
            if ast.clauses.as_slice()[(f.tail.clauses.at(ci)).as_usize()].kind == ClauseKind::Requires {
                return true;
            }
        }
        false
    }

    /// `true` when every result of the function `fa` was checked against the type `check_results`
    /// was given: a closure (checked as it is lowered), or a specification function, whose body is
    /// checked against the result type that fits it.
    pub(crate) fn results_checked(&self, srcs: &[String], ast: &AstArena, fa: ExprId, locals: &[AstLocal]) -> bool with Alloc {
        let e = peel_value(ast, fa);
        let value = match &ast.exprs.as_slice()[(e).as_usize()].kind {
            ExprKind::Closure { .. } => Option::Some(e),
            ExprKind::Path(p) => self.path_fn_value(srcs, ast, e, p, locals),
            _ => Option::None,
        };
        let Option::Some(fe) = value else {
            return false;
        };
        match &ast.exprs.as_slice()[(fe).as_usize()].kind {
            ExprKind::Closure { .. } => true,
            ExprKind::Path(p) => match self.fn_item_of_path(srcs, p) {
                Option::Some(i) => self.fns[i].is_ghost,
                Option::None => false,
            },
            _ => false,
        }
    }

    /// The declared type of a fold function's accumulator parameter; without an annotation, the
    /// machine type of the initial value, which is the accumulator's type.
    pub(crate) fn fold_acc_src(&self, srcs: &[String], ast: &AstArena, fparams: &Option<Vec<Option<TypeId>>>, init: ExprId, locals: &[AstLocal]) -> SrcTy with Alloc + div {
        if let Option::Some(ps) = fparams {
            if ps.len() > 0usize && ps[0usize].is_some() {
                return self.opt_type_src(srcs, ast, ps[0usize]);
            }
        }
        match self.src_ty(srcs, ast, init, locals) {
            SrcTy::Word(bits, signed) => SrcTy::Word(bits, signed),
            _ => SrcTy::Unknown,
        }
    }

    /// The receiver elements a function is applied to must fit its parameter `idx`.
    pub(crate) fn check_elems(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        recv_id: ExprId,
        recv_exp_ty: Option<TermId>,
        fparams: &Option<Vec<Option<TypeId>>>,
        idx: usize,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<(), SpecElabErr> with Alloc + div
        decreases limit
    {
        let mut elem: Option<TypeId> = Option::None;
        if let Option::Some(ps) = fparams {
            if idx < ps.len() {
                elem = ps[idx];
            }
        }
        let relied = self.relied_src(srcs, ast, recv_id, locals.as_slice());
        let holds_fns = self.ix.src_holds_fn(srcs, ast, self.ix.elem_src(srcs, ast, relied, src_self(locals.as_slice())));
        match elem {
            Option::Some(t) => {
                let p = self.ix.src_of_type(srcs, ast, t, SrcTy::Unknown, 32u32);
                if holds_fns || self.ix.src_holds_machine(srcs, ast, p) {
                    self.ob.want = SrcTy::Seq(t, false);
                    let _ = self.lower_expr(ctx, srcs, ast, recv_id, false, recv_exp_ty, locals, rec_ctx, limit)?;
                }
            }
            Option::None => {
                if holds_fns {
                    return Result::Err(SpecElabErr::Obligation(String::from_str("function value may be applied outside its machine integer parameter types")));
                }
            }
        }
        Result::Ok(())
    }

    /// Every result of the function `fa` must fit `want`. (A closure literal with an expression
    /// body is checked against it as it is lowered.)
    pub(crate) fn check_results(&self, srcs: &[String], ast: &AstArena, fa: ExprId, want: SrcTy, args: (SrcTy, SrcTy), locals: &[AstLocal]) -> Result<(), SpecElabErr> with Alloc + div {
        if self.ob.lenient || !self.ix.src_holds_machine(srcs, ast, want) {
            return Result::Ok(());
        }
        let e = peel_value(ast, fa);
        let value = match &ast.exprs.as_slice()[(e).as_usize()].kind {
            ExprKind::Closure { is_move: _, params: _, body } => match body {
                ClosureBody::Expr(_) => return Result::Ok(()),
                _ => Option::Some(e),
            },
            ExprKind::Path(p) => self.path_fn_value(srcs, ast, e, p, locals),
            _ => Option::None,
        };
        let fits = match value {
            Option::Some(fe) => self.result_fits(srcs, ast, fe, want, args, locals, self.scope_of(srcs, ast, e, locals)),
            Option::None => {
                let ret = self.ix.fn_ret_src(srcs, ast, self.src_ty(srcs, ast, fa, locals), SrcTy::Unknown);
                self.ix.src_compat(srcs, ast, ret, want, 32u32)
            }
        };
        if fits {
            return Result::Ok(());
        }
        Result::Err(SpecElabErr::Obligation(String::from_str("value may not fit its machine integer type")))
    }

    /// Parameter names (`self` first) and `requires` clauses of the function `full` that specification
    /// code calls: an executable one owes its `requires` there too.
    pub(crate) fn spec_pre(&self, srcs: &[String], ast: &AstArena, full: &String) -> (Vec<String>, Vec<ExprId>) with Alloc {
        let mut names = Vec::<String>::new();
        let mut reqs = Vec::<ExprId>::new();
        let (item_id, mem) = match self.fn_by_full.get(full) {
            Option::Some(i) => (self.fns[*i].item_id, self.fns[*i].impl_member_idx),
            Option::None => match self.kernel_fn_by_name.get(full) {
                Option::Some(k) => (self.kernel_fns[*k].item_id, Option::None),
                Option::None => return (names, reqs),
            },
        };
        let it = (&ast.items.as_slice()[(Id::from_raw(item_id)).as_usize()]);
        let f: &FnItem = match (&it.kind, mem) {
            (ItemKind::Fn(f), Option::None) => f,
            (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind {
                ImplMemberKind::Fn(f) => f,
                _ => return (names, reqs),
            },
            _ => return (names, reqs),
        };
        for ci in 0u32..f.tail.clauses.len() {
            let cl = &ast.clauses.as_slice()[(f.tail.clauses.at(ci)).as_usize()];
            if cl.kind == ClauseKind::Requires {
                reqs.push(cl.expr);
            }
        }
        if f.params.self_param.is_some() {
            names.push(String::from_str("self"));
        }
        for pi in 0usize..f.params.params.len() {
            names.push(pat_ident_name(srcs, ast, f.params.params[pi].pat));
        }
        (names, reqs)
    }

    /// The `requires` clauses of a specification function must hold at each call.
    pub(crate) fn require_pre(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        full: &String,
        actuals: &[TermId],
        locals: &[AstLocal],
        limit: u32,
    ) -> Result<(), SpecElabErr> with Alloc + div
        decreases limit
    {
        let (names, reqs) = self.spec_pre(srcs, ast, full);
        if reqs.is_empty() {
            return Result::Ok(());
        }
        let exec = match self.fn_by_full.get(full) { Option::Some(i) => !self.fns[*i].is_ghost, Option::None => false };
        if limit == 0u32 || names.len() != actuals.len() {
            return Result::Err(SpecElabErr::Obligation(String::from_str("precondition of a specification function call cannot be stated")));
        }
        let mut args = Vec::<AstLocal>::with_capacity(names.len());
        for i in 0usize..names.len() {
            let ty = self.infer_ast_term_ty(ctx, actuals[i], locals);
            let (fv, _) = ctx.fresh_fvar();
            args.push(AstLocal { name: names[i].clone(), fvar: fv, term: actuals[i], ty, src: self.ix.param_src(srcs, ast, full, i) });
        }
        let (sty, file) = self.decl_scope(ast, full);
        let (outer, outer_file) = self.set_scope(sty, file);
        // A later clause may rely on an earlier one.
        let mark = self.ob.hyps.len();
        let mut res: Result<(), SpecElabErr> = Result::Ok(());
        for i in 0usize..reqs.len() {
            let (lenient, calls_only, collect) = (self.ob.lenient, self.ob.calls_only, self.ob.collect);
            let owe = collect || (exec && self.ob.defer_exec);
            self.ob.lenient = true;
            self.ob.calls_only = false;
            self.ob.collect = false;
            let p = self.lower_expr(ctx, srcs, ast, reqs[i], true, Option::Some(ctx.base.prop_ty), &mut args, Option::None, limit - 1u32);
            self.ob.lenient = lenient;
            self.ob.calls_only = calls_only;
            self.ob.collect = collect;
            res = match p {
                Result::Ok(pp) => {
                    let checked = if owe {
                        self.ob.owe(ctx, pp);
                        Result::Ok(())
                    } else {
                        self.ob.lenient = lenient && !calls_only;
                        let c = self.ob.require(ctx, pp, "precondition of a specification function call may not hold");
                        self.ob.lenient = lenient;
                        c
                    };
                    let _ = self.ob.assume(ctx, pp);
                    checked
                }
                Result::Err(e) => Result::Err(e),
            };
            if res.is_err() {
                break;
            }
        }
        self.ob.pop_hyps(mark);
        let _ = self.set_scope(outer, outer_file);
        res
    }

    /// Assumes the ranges of the machine-typed `locals` (values are range-checked where they are
    /// built) and the `requires` clauses of `full`, stated as at its call sites; a clause that
    /// cannot be stated is not assumed.
    pub(crate) fn assume_pre(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        full: &String,
        locals: &mut Vec<AstLocal>,
    ) -> usize with Alloc + div {
        let mark = self.ob.hyps.len();
        let mut ignored = Vec::<TermId>::new();
        self.assume_ranges(ctx, srcs, ast, locals.as_slice(), &mut ignored, false);
        let (_, reqs) = self.spec_pre(srcs, ast, full);
        let (sty, file) = self.decl_scope(ast, full);
        let (outer, outer_file) = self.set_scope(sty, file);
        for i in 0usize..reqs.len() {
            let lenient = self.ob.lenient;
            self.ob.lenient = true;
            let p = self.lower_expr(ctx, srcs, ast, reqs[i], true, Option::Some(ctx.base.prop_ty), locals, Option::None, 36u32);
            self.ob.lenient = lenient;
            if let Result::Ok(pp) = p {
                let _ = self.ob.assume(ctx, pp);
            }
        }
        let _ = self.set_scope(outer, outer_file);
        mark
    }

    /// Assumes the ranges of the machine-typed `locals`, and adds to `out` those of the parameters
    /// of compound types (with `words`, of machine types too): a proof may need them as premises.
    pub(crate) fn assume_ranges(
        &mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, locals: &[AstLocal], out: &mut Vec<TermId>, words: bool,
    ) with Alloc + div {
        for i in 0usize..locals.len() {
            // A result is not ranged: only words are checked where a function returns them.
            let param = if let TermNode::FVar(_) = ctx.arena.term_node(locals[i].term) { true } else { false };
            if let SrcTy::Word(w, signed) = locals[i].src {
                if locals[i].ty == (if signed { ctx.base.int_ty } else { ctx.base.nat_ty }) {
                    let r = word_range(ctx, locals[i].term, w, signed);
                    let _ = self.ob.assume(ctx, r);
                    if words && param { out.push(r); }
                }
            } else if param {
                if let Option::Some(r) = self.param_range(ctx, srcs, ast, locals[i].src, locals[i].ty, locals[i].term) {
                    let _ = self.ob.assume(ctx, r);
                    out.push(r);
                }
            }
        }
    }

    pub(crate) fn lower_block_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        bid: BlockId,
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("block depth limit")));
        }
        let next = limit - 1u32;
        let (want, hint) = self.ob.take();
        let blk = (&ast.blocks.as_slice()[(bid).as_usize()]);
        let mark = locals.len();
        let let_mark = self.ob.lets.len();
        let mut let_binds = Vec::<(NameId, FVarId, TermId, TermId)>::new();
        for si in 0u32..blk.stmts.len() {
            let st = (&ast.stmts.as_slice()[(blk.stmts.at(si)).as_usize()]);
            if let Option::Some(why) = spec_stmt_refusal(ast, blk.stmts.at(si)) {
                return Result::Err(SpecElabErr::UnsupportedExpr(why));
            }
            if let StmtKind::Let { pat, ty, init, .. } = &st.kind {
                // Destructure tuple patterns `let (a, b, ...) = e;` (literal tuple or arbitrary tuple expr via `Prod.proj`).
                if let PatKind::Tuple(pelems) = &ast.pats.as_slice()[(*pat).as_usize()].kind {
                    let ann = match ty {
                        Option::Some(tid) => self.type_src(srcs, ast, *tid, locals.as_slice()),
                        Option::None => SrcTy::Unknown,
                    };
                    if let ExprKind::Tuple(iargs) = &ast.exprs.as_slice()[(*init).as_usize()].kind {
                        if pelems.len() == iargs.len() {
                            for pi in 0usize..pelems.len() {
                                if let PatElem::Pat { pat: sub_p, .. } = &pelems[pi] {
                                    let declared = self.ix.tup_elem(srcs, ast, ann, pi);
                                    let esrc = if declared != SrcTy::Unknown { declared } else { self.src_ty(srcs, ast, iargs[pi].expr, locals.as_slice()) };
                                    self.ob.want = esrc;
                                    let val_t = self.lower_expr(ctx, srcs, ast, iargs[pi].expr, false, Option::None, locals, rec_ctx, next)?;
                                    let val_ty = self.infer_ast_term_ty(ctx, val_t, locals.as_slice());
                                    // As for a plain `let`, an untyped compound element is checked where used.
                                    let built = ty.is_none() && self.builds_value(ctx, srcs, ast, iargs[pi].expr, val_t, locals.as_slice());
                                    let mark_before = locals.len();
                                    let pname = pat_ident_name(srcs, ast, *sub_p);
                                    let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                                    let (fv, ft) = ctx.fresh_fvar();
                                    if let TermNode::FVar(_) = ctx.arena.term_node(val_t) {
                                        locals.push(AstLocal { name: pname, fvar: fv, term: val_t, ty: val_ty, src: esrc });
                                    } else {
                                        let_binds.push((pnm, fv, val_ty, val_t));
                                        self.ob.push_let(fv, val_t);
                                        locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: val_ty, src: esrc });
                                        if built {
                                            self.built_locals.push((ft, iargs[pi].expr, mark_before));
                                        }
                                    }
                                }
                            }
                            continue;
                        }
                    }
                    let rsrc = if ann != SrcTy::Unknown { ann } else { self.src_ty(srcs, ast, *init, locals.as_slice()) };
                    self.ob.want = rsrc;
                    let rhs_t = self.lower_expr(ctx, srcs, ast, *init, false, Option::None, locals, rec_ctx, next)?;
                    let rhs_ty = self.infer_ast_term_ty(ctx, rhs_t, locals.as_slice());
                    for pi in 0usize..pelems.len() {
                        if let PatElem::Pat { pat: sub_p, .. } = &pelems[pi] {
                            let c_val = unpack_prod_val_cs(ctx, rhs_t, pi, pelems.len());
                            let c_ty = unpack_prod_ty_cs(ctx, rhs_ty, pi, pelems.len());
                            let pname = pat_ident_name(srcs, ast, *sub_p); let (fv, ft) = ctx.fresh_fvar();
                            let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                            let_binds.push((pnm, fv, c_ty, c_val));
                            self.ob.push_let(fv, c_val);
                            locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: c_ty, src: self.ix.tup_elem(srcs, ast, rsrc, pi) });
                        }
                    }
                    continue;
                }
                let exp_t = match ty {
                    Option::Some(tid) => Option::Some(self.lower_type(ctx, srcs, ast, *tid, Option::None, Option::None, 24u32)?),
                    Option::None => Option::None,
                };
                let lsrc = match ty {
                    Option::Some(tid) => self.type_src(srcs, ast, *tid, locals.as_slice()),
                    Option::None => self.src_ty(srcs, ast, *init, locals.as_slice()),
                };
                // The binding is trusted to have its type, inferred or annotated.
                self.ob.want = lsrc;
                // An unannotated function value is only trusted at applications of this name.
                let (new_fn, fn_alias): (Option<ExprId>, bool) = match ty {
                    Option::Some(_) => (Option::None, false),
                    Option::None => self.fn_value_init(srcs, ast, *init, locals.as_slice()),
                };
                self.fn_checked = new_fn.is_some() || fn_alias;
                let val_t = self.lower_expr(ctx, srcs, ast, *init, false, exp_t, locals, rec_ctx, next)?;
                self.fn_checked = false;
                let val_ty = match exp_t {
                    Option::Some(t) => t,
                    Option::None => self.infer_ast_term_ty(ctx, val_t, locals.as_slice()),
                };
                let pname = pat_ident_name(srcs, ast, *pat);
                let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                // An untyped compound value is checked where it is used (`compound_check`).
                let built = ty.is_none() && new_fn.is_none() && self.builds_value(ctx, srcs, ast, *init, val_t, locals.as_slice());
                let mark_before = locals.len();
                let (fv, ft) = ctx.fresh_fvar();
                if let TermNode::FVar(_) = ctx.arena.term_node(val_t) {
                    locals.push(AstLocal { name: pname, fvar: fv, term: val_t, ty: val_ty, src: lsrc });
                } else {
                    let_binds.push((pnm, fv, val_ty, val_t));
                    self.ob.push_let(fv, val_t);
                    locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: val_ty, src: lsrc });
                    if let Option::Some(fe) = new_fn {
                        self.fn_locals.push((ft, fe, mark_before));
                    } else if built {
                        self.built_locals.push((ft, *init, mark_before));
                    }
                }
            }
        }
        let mut res = match blk.tail {
            Option::Some(tid) => {
                self.ob.expect(want, hint);
                self.lower_expr(ctx, srcs, ast, tid, as_prop, expected_ty, locals, rec_ctx, next)?
            }
            Option::None => if as_prop { ctx.base.true_ty } else { ctx.base.unit_val },
        };
        while locals.len() > mark decreases locals.len() {
            let _ = locals.pop();
        }
        self.ob.pop_lets(let_mark);
        // Substitute let-bindings directly (beta-reduced) so definitional reduction & rewriting stay clean.
        let mut li = let_binds.len();
        while li > 0usize decreases li {
            li -= 1usize;
            res = ctx.subst_fvar(res, let_binds[li].1, let_binds[li].3);
        }
        Result::Ok(res)
    }

    /// A function with machine-typed parameters may only flow where its applications are checked
    /// against them: into a slot whose function types pass it nothing else.
    pub(crate) fn check_fn_escape(&self, srcs: &[String], ast: &AstArena, eid: ExprId, locals: &[AstLocal], want: SrcTy) -> Result<(), SpecElabErr> with Alloc + div {
        let s = self.src_ty(srcs, ast, eid, locals);
        if self.ix.src_holds_fn(srcs, ast, s) && !self.ix.src_compat(srcs, ast, s, want, 32u32) {
            return Result::Err(SpecElabErr::Obligation(String::from_str("function value may be applied outside its machine integer parameter types")));
        }
        Result::Ok(())
    }

    pub(crate) fn lower_quant_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        is_forall: bool,
        binders: &[QuantBinder],
        body_bid: BlockId,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("quant depth limit")));
        }
        let next = limit - 1u32;
        let mark = locals.len();
        let hyp_mark = self.ob.hyps.len();
        let mut qbinds = Vec::<(NameId, FVarId, TermId, Option<TermId>)>::with_capacity(binders.len());
        for bi in 0usize..binders.len() {
            let (fv, ft) = ctx.fresh_fvar();
            let (pat, pty, src, guard) = match &binders[bi] {
                QuantBinder::Typed { pat, ty, .. } => {
                    let pty = self.lower_type(ctx, srcs, ast, *ty, Option::None, Option::None, 24u32)?;
                    let src = self.type_src(srcs, ast, *ty, locals.as_slice());
                    // A bound variable ranges over the values of its type only.
                    let guard = match src {
                        SrcTy::Word(w, signed) => Option::Some(word_range(ctx, ft, w, signed)),
                        _ => self.binder_range(ctx, srcs, ast, *ty, pty, ft)?,
                    };
                    (*pat, pty, src, guard)
                }
                QuantBinder::Bounded { pat, domain, .. } => {
                    let (lo, hi, inclusive) = match &ast.exprs.as_slice()[(*domain).as_usize()].kind {
                        ExprKind::Range { lo, hi, inclusive } => (*lo, *hi, *inclusive),
                        _ => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("quantifier domain is not a range"))),
                    };
                    // The variable has the domain's type: `Int` when a bound is signed or the range
                    // may reach below zero (an `Int` bound, or a difference that may be negative).
                    // A signed machine bound also confines it to that width.
                    let lo_src = match lo {
                        Option::Some(le) => self.src_ty(srcs, ast, le, locals.as_slice()),
                        Option::None => SrcTy::Unknown,
                    };
                    let hi_src = match hi {
                        Option::Some(he) => self.src_ty(srcs, ast, he, locals.as_slice()),
                        Option::None => SrcTy::Unknown,
                    };
                    let signed_bits = match (lo_src, hi_src) {
                        (SrcTy::Word(a, true), SrcTy::Word(b, true)) => Option::Some(if a > b { a } else { b }),
                        (SrcTy::Word(a, true), _) => Option::Some(a),
                        (_, SrcTy::Word(b, true)) => Option::Some(b),
                        _ => Option::None,
                    };
                    let mut int_dom = signed_bits.is_some();
                    let mut lo_side: Option<(CmpSide, TermId)> = Option::None;
                    if let Option::Some(le) = lo {
                        let (l, lty) = self.lower_side(ctx, srcs, ast, le, Option::None, SrcTy::Unknown, locals, rec_ctx, next)?;
                        if lty == ctx.base.int_ty {
                            int_dom = true;
                        }
                        if let CmpSide::Diff(_, _) = l {
                            int_dom = true;
                        }
                        lo_side = Option::Some((l, lty));
                    }
                    let mut src = SrcTy::Nat;
                    let mut hi_side: Option<(CmpSide, TermId)> = Option::None;
                    if let Option::Some(he) = hi {
                        if let SrcTy::Word(w, false) = hi_src {
                            src = SrcTy::Word(w, false);
                            // The binder's type relies on the bound being in range.
                            self.ob.want = src;
                        }
                        let (h, hty) = self.lower_side(ctx, srcs, ast, he, Option::None, SrcTy::Unknown, locals, rec_ctx, next)?;
                        if hty == ctx.base.int_ty {
                            int_dom = true;
                        }
                        hi_side = Option::Some((h, hty));
                    }
                    if int_dom {
                        src = match signed_bits {
                            Option::Some(w) => SrcTy::Word(w, true),
                            Option::None => SrcTy::Int,
                        };
                    }
                    let mut parts = Vec::<TermId>::new();
                    if let Option::Some((l, lty)) = lo_side {
                        // `0 <= x` says nothing about a `Nat`.
                        if int_dom || l != CmpSide::Val(ctx.arena.nat_lit(0u64)) {
                            parts.push(bound_prop(ctx, BinOp::Le, l, lty == ctx.base.int_ty, CmpSide::Val(ft), int_dom)?);
                        }
                    }
                    if let Option::Some((h, hty)) = hi_side {
                        let op = if inclusive { BinOp::Le } else { BinOp::Lt };
                        parts.push(bound_prop(ctx, op, CmpSide::Val(ft), int_dom, h, hty == ctx.base.int_ty)?);
                    }
                    if let Option::Some(w) = signed_bits {
                        parts.push(word_range(ctx, ft, w, true));
                    }
                    let mut guard: Option<TermId> = Option::None;
                    let mut k = parts.len();
                    while k > 0usize decreases k {
                        k -= 1usize;
                        guard = match guard {
                            Option::Some(g) => Option::Some(ctx.mk_app2(ctx.base.and_c, parts[k], g)),
                            Option::None => Option::Some(parts[k]),
                        };
                    }
                    let pty = if int_dom { ctx.base.int_ty } else { ctx.base.nat_ty };
                    (*pat, pty, src, guard)
                }
            };
            let pname = pat_ident_name(srcs, ast, pat);
            let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
            qbinds.push((pnm, fv, pty, guard));
            locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: pty, src });
            if let Option::Some(g) = guard {
                let _ = self.ob.assume(ctx, g);
            }
        }
        let body = self.lower_block_expr(ctx, srcs, ast, body_bid, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next);
        self.ob.pop_hyps(hyp_mark);
        while locals.len() > mark decreases locals.len() {
            let _ = locals.pop();
        }
        let mut acc = body?;
        let mut bi = qbinds.len();
        while bi > 0usize decreases bi {
            bi -= 1usize;
            let (nm, fv, pty, guard) = qbinds[bi];
            self.ob.bind(ctx, nm, pty, fv);
            if is_forall {
                if let Option::Some(g) = guard {
                    acc = ctx.mk_arrow(g, acc);
                }
                acc = ctx.mk_forall_fv(nm, BinderInfo::Default, pty, fv, acc);
            } else {
                if let Option::Some(g) = guard {
                    acc = ctx.mk_app2(ctx.base.and_c, g, acc);
                }
                let pred = ctx.mk_lam_fv(nm, BinderInfo::Default, pty, fv, acc);
                acc = ctx.mk_app2(ctx.base.exists_1, pty, pred);
            }
        }
        Result::Ok(acc)
    }

    /// Takes the range standing in `goal` before the binder `next` of a quantifier proof step as a
    /// hypothesis: the arrow whose domain is not that binder's type.
    pub(crate) fn intro_binder_range(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        next: &QuantBinder,
        goal: &mut TermId,
        st: &mut ProofState,
        intros: &mut Vec<(NameId, BinderInfo, TermId, FVarId)>,
    ) with Alloc + div {
        let TermNode::ForallE { bi, dom, body } = ctx.arena.term_node(*goal) else { return; };
        let is_binder = match next {
            QuantBinder::Typed { ty, .. } => match self.lower_type(ctx, srcs, ast, *ty, Option::None, Option::None, 24u32) {
                Result::Ok(t) => dom == t,
                Result::Err(_) => true,
            },
            QuantBinder::Bounded { .. } => dom == ctx.base.nat_ty || dom == ctx.base.int_ty,
        };
        if is_binder || ctx.arena.loose_bvar_bound(body) != 0u32 {
            return;
        }
        let (fh, ht) = ctx.fresh_fvar();
        intros.push((ctx.base.nm_h, bi, dom, fh));
        ctx.assume_hyp(st, ht, dom, 4u32);
        *goal = body;
    }

    /// Width of a signed machine integer a value of type `tid` is (through references, aliases,
    /// `Box`, `Ghost` and `Self`), or 0 for a type holding no signed integer. Other types holding
    /// one cannot cross into an executable function's model.
    pub(crate) fn boundary_width(&self, srcs: &[String], ast: &AstArena, tid: TypeId, self_ty: Option<TypeId>) -> Result<u32, SpecElabErr> with Alloc + div {
        let mut t = tid;
        let mut fuel = 16u32;
        while fuel > 0u32 decreases fuel {
            fuel -= 1u32;
            match &ast.types.as_slice()[(t).as_usize()].kind {
                TypeKind::Ref { inner, .. } => t = *inner,
                TypeKind::RawPtr { .. } => return Result::Ok(0u32),
                _ => break,
            }
        }
        let ss = match self_ty {
            Option::Some(st) => self.ix.src_of_type(srcs, ast, st, SrcTy::Unknown, 32u32),
            Option::None => SrcTy::Unknown,
        };
        if let SrcTy::Word(w, signed) = self.ix.src_of_type(srcs, ast, t, ss, 32u32) {
            return Result::Ok(if signed { w } else { 0u32 });
        }
        let mut seen = Vec::<usize>::new();
        if self.ix.type_holds_machine(srcs, ast, t, true, self_ty, &mut seen, 32u32) {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("signed values cross an executable call boundary inside a compound type")));
        }
        Result::Ok(0u32)
    }

    /// The boundary of the executable function `fidx`, whose Core0 model works on bit patterns: the
    /// signed width of each parameter (`self` first) and of the result, 0 where none is needed.
    pub(crate) fn exec_boundary(&self, srcs: &[String], ast: &AstArena, fidx: usize) -> Result<(Vec<u32>, u32), SpecElabErr> with Alloc + div {
        let mut params = Vec::<u32>::new();
        if self.fns[fidx].is_ghost || self.fns[fidx].is_const {
            return Result::Ok((params, 0u32));
        }
        let it = (&ast.items.as_slice()[(Id::from_raw(self.fns[fidx].item_id)).as_usize()]);
        let (f, self_ty): (&FnItem, Option<TypeId>) = match (&it.kind, self.fns[fidx].impl_member_idx) {
            (ItemKind::Fn(f), Option::None) => (f, Option::None),
            (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind {
                ImplMemberKind::Fn(f) => (f, Option::Some(imp.self_ty)),
                _ => return Result::Ok((params, 0u32)),
            },
            _ => return Result::Ok((params, 0u32)),
        };
        if f.params.self_param.is_some() {
            let w = match self_ty {
                Option::Some(st) => self.boundary_width(srcs, ast, st, self_ty)?,
                Option::None => 0u32,
            };
            params.push(w);
        }
        for pi in 0usize..f.params.params.len() {
            let w = self.boundary_width(srcs, ast, f.params.params[pi].ty, self_ty)?;
            params.push(w);
        }
        let mut ret = 0u32;
        match &f.tail.ret {
            Option::Some(rt) => match rt {
                RetTypeAst::Unnamed(t) => ret = self.boundary_width(srcs, ast, *t, self_ty)?,
                RetTypeAst::Named(parts, _) => {
                    for i in 0usize..parts.len() {
                        let w = self.boundary_width(srcs, ast, parts[i].ty, self_ty)?;
                        if w != 0u32 && parts.len() != 1usize {
                            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("signed values cross an executable call boundary inside a compound type")));
                        }
                        ret = w;
                    }
                }
            },
            Option::None => {}
        }
        Result::Ok((params, ret))
    }

    /// Lowers an argument for a signed parameter of an executable function, as its bit pattern.
    pub(crate) fn lower_bits_arg(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        w: u32,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        self.ob.want = SrcTy::Word(w, true);
        let v = self.lower_expr(ctx, srcs, ast, eid, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, limit)?;
        Result::Ok(to_bits(ctx, v, w))
    }

    /// Built-in `Map` (`K -> Option V`) and `Set` (`T -> Prop`) methods of a receiver
    /// `recv_t : dom -> body`; `Option::None` for other methods. Keys, elements and values fill
    /// slots of the collection's type (for an update, the expected one), so they are checked
    /// against it: a value of the collection's type holds only values of that type.
    pub(crate) fn lower_coll_method(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        mname: &str,
        args: &[ArgAst],
        recv_t: TermId,
        recv_ty: TermId,
        recv_src: SrcTy,
        want: SrcTy,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<Option<TermId>, SpecElabErr> with Alloc + div
        decreases limit
    {
        let (dom, body) = match ctx.arena.term_node(recv_ty) {
            TermNode::ForallE { dom, body, .. } => (dom, body),
            _ => return Result::Ok(Option::None),
        };
        if ctx.arena.loose_bvar_bound(body) != 0u32 {
            return Result::Ok(Option::None);
        }
        let is_insert = str_eq(mname, "insert");
        let coll = match want {
            SrcTy::Map(_, _) | SrcTy::Set(_) | SrcTy::Fn(_) => if is_insert { want } else { recv_src },
            _ => recv_src,
        };
        let key = self.ix.fn_param_src(srcs, ast, coll, 0usize, src_self(locals.as_slice()));
        if (str_eq(mname, "lookup") || str_eq(mname, "get")) && args.len() == 1usize {
            let k = self.lower_slot(ctx, srcs, ast, args[0usize].expr, key, dom, locals, rec_ctx, limit)?;
            return Result::Ok(Option::Some(ctx.arena.app(recv_t, k)));
        }
        if str_eq(mname, "contains_key") && args.len() == 1usize {
            ctx.ensure_option_inductive();
            let k = self.lower_slot(ctx, srcs, ast, args[0usize].expr, key, dom, locals, rec_ctx, limit)?;
            let (_, ba) = ctx.unfold_app_head(body);
            let v_ty = if ba.len() == 1usize { ba[0usize] } else { ctx.base.nat_ty };
            let none_v = ctx.arena.app(ctx.helpers.opt_none_0, v_ty);
            let eq_none = ctx.mk_eq(body, ctx.arena.app(recv_t, k), none_v);
            return Result::Ok(Option::Some(ctx.arena.app(ctx.base.not_c, eq_none)));
        }
        if str_eq(mname, "contains") && args.len() == 1usize {
            let x = self.lower_slot(ctx, srcs, ast, args[0usize].expr, key, dom, locals, rec_ctx, limit)?;
            return Result::Ok(Option::Some(ctx.arena.app(recv_t, x)));
        }
        if str_eq(mname, "subset") && args.len() == 1usize && body == ctx.base.prop_ty {
            let other = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(recv_ty), locals, rec_ctx, limit)?;
            let (fx, x_t) = ctx.fresh_fvar();
            let imp = ctx.mk_arrow(ctx.arena.app(recv_t, x_t), ctx.arena.app(other, x_t));
            return Result::Ok(Option::Some(ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, dom, fx, imp)));
        }
        if is_insert && args.len() == 1usize && body == ctx.base.prop_ty {
            // `Set::insert(x)` -> `fun (y : dom) => Or (Eq dom y x) (recv y)`.
            let x = self.lower_slot(ctx, srcs, ast, args[0usize].expr, key, dom, locals, rec_ctx, limit)?;
            let (fy, y_t) = ctx.fresh_fvar();
            let disj = ctx.mk_app2(ctx.base.or_c, ctx.mk_eq(dom, y_t, x), ctx.arena.app(recv_t, y_t));
            let set = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, dom, fy, disj);
            self.built_term = Option::Some(set);
            return Result::Ok(Option::Some(set));
        }
        if is_insert && args.len() == 2usize && body != ctx.base.prop_ty {
            // Constructive `Map::insert(k, v)` -> `fun (k' : K) => Bool.rec (fun _ => Option V) (m k') (Option.some V v) (beq k' k)`!
            ctx.ensure_option_inductive();
            let (_, ba) = ctx.unfold_app_head(body);
            let v_ty = if ba.len() == 1usize { ba[0usize] } else { ctx.base.nat_ty };
            let value = self.ix.opt_elem(srcs, ast, self.ix.fn_ret_src(srcs, ast, coll, src_self(locals.as_slice())));
            let k = self.lower_slot(ctx, srcs, ast, args[0usize].expr, key, dom, locals, rec_ctx, limit)?;
            let v = self.lower_slot(ctx, srcs, ast, args[1usize].expr, value, v_ty, locals, rec_ctx, limit)?;
            let (fk2, k2_t) = ctx.fresh_fvar();
            let beq_opt: Option<TermId> = if dom == ctx.base.nat_ty {
                Option::Some(ctx.mk_app2(ctx.base.nat_beq, k2_t, k))
            } else if dom == ctx.base.bool_ty {
                let eq_p = ctx.mk_eq(ctx.base.bool_ty, k2_t, k);
                let dec = ctx.mk_app2(ctx.base.bool_dec_eq, k2_t, k);
                Option::Some(ctx.mk_app2(ctx.base.decidable_decide, eq_p, dec))
            } else {
                let (dh, _) = ctx.unfold_app_head(dom);
                let mut beq_fidx: Option<usize> = Option::None;
                if let TermNode::Const { name: d_cic, .. } = ctx.arena.term_node(dh) {
                    let beq_s = String::from_str("beq");
                    if let Option::Some(cands) = self.methods_by_short.get(&beq_s) {
                        for ci in 0usize..cands.len() {
                            let fidx = cands[ci];
                            if let Option::Some(stn) = &self.fns[fidx].self_type_name {
                                if ctx.unit_child_name(stn.as_str()) == d_cic {
                                    self.require_unique(type_key(stn.as_str()).as_str())?;
                                    self.require_unique(self.fns[fidx].full_name.as_str())?;
                                    beq_fidx = Option::Some(fidx);
                                    break;
                                }
                            }
                        }
                    }
                }
                match beq_fidx {
                    Option::Some(fidx) => {
                        let beq_cic = self.elaborate_fn_idx(ctx, srcs, ast, fidx)?;
                        Option::Some(ctx.mk_app2(ctx.arena.const_term(beq_cic, &[]), k2_t, k))
                    }
                    Option::None => Option::None,
                }
            };
            if let Option::Some(beq_t) = beq_opt {
                let (fb, _) = ctx.fresh_fvar();
                let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, ctx.base.bool_ty, fb, body);
                let some_v = ctx.mk_app2(ctx.helpers.opt_some_0, v_ty, v);
                let old_v = ctx.arena.app(recv_t, k2_t);
                let branch = ctx.mk_app4(ctx.base.bool_rec_1, mot, old_v, some_v, beq_t);
                let map = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, dom, fk2, branch);
                self.built_term = Option::Some(map);
                return Result::Ok(Option::Some(map));
            }
        }
        Result::Ok(Option::None)
    }

    /// `eid` as an argument filling a slot of source type `slot`, of CIC type `exp`.
    fn lower_slot(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        slot: SrcTy,
        exp: TermId,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        self.ob.want = slot;
        self.lower_expr(ctx, srcs, ast, eid, false, Option::Some(exp), locals, rec_ctx, limit)
    }
}

/// An integer literal, possibly negated or parenthesized.
pub(crate) fn is_int_lit_expr(ast: &AstArena, eid: ExprId) -> bool {
    let e = peel_value(ast, eid);
    match &ast.exprs.as_slice()[(e).as_usize()].kind {
        ExprKind::Lit(LitAst::Int { neg: _, data: _ }) => true,
        ExprKind::Unary { op, operand } => {
            if *op != UnOp::Neg {
                return false;
            }
            match &ast.exprs.as_slice()[(*operand).as_usize()].kind {
                ExprKind::Lit(LitAst::Int { neg: _, data: _ }) => true,
                _ => false,
            }
        }
        _ => false,
    }
}

/// `eid` without the borrows and grouping parentheses around it.
pub(crate) fn peel_value(ast: &AstArena, eid: ExprId) -> ExprId {
    let mut e = eid;
    let mut fuel = 16u32;
    while fuel > 0u32 decreases fuel {
        fuel -= 1u32;
        match &ast.exprs.as_slice()[(e).as_usize()].kind {
            ExprKind::Tuple(args) => {
                if args.len() != 1usize {
                    break;
                }
                e = args[0usize].expr;
            }
            ExprKind::Unary { op, operand } => {
                if *op != UnOp::Ref && *op != UnOp::Deref {
                    break;
                }
                e = *operand;
            }
            _ => break,
        }
    }
    e
}
