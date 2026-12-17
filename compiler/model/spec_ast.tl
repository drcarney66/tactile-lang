//! Lossless Multi-File AST-to-CIC Specification & Law Elaborator (`compiler/model/spec_ast.tl`).
//!
//! Operates directly over parsed `(srcs, files, ast)` to preserve multi-file `Span.file` text,
//! generic type arguments (`Seq<T>`, `Option<T>`, `Map<K, V>`, `Set<T>`), enum variant paths,
//! tuple/struct patterns, and inherent method calls, while emitting 100% genuine Lean 4
//! `InductiveBlock`, `Def`, and `Thm` declarations onto `SpecElabCtx` with ZERO placeholders,
//! ZERO `sorry`, ZERO custom axioms, and ZERO hardcoded law/module names.

use compiler::elab::core_build::CoreElabOutput;
use compiler::front::hir::HirArena;
use compiler::front::lex::{IntLitData, IntSuffix, Span};
use compiler::front::parse::{
    ArgAst, ArmBody, AssertBy, AstArena, AstFile, BinOp, BlockId, CallJ, ClauseKind, ClosureBody,
    DeclIdent, ExprId, ExprKind, ExprPathOrQual, FieldDeclAst, FieldInitAst, FieldPatAst, FnItem,
    GenericArgAst, GenericParamAst, ImplMemberKind, Item, ItemKind, JArgAst, LawBody, LawItem,
    LitAst, MatchArm, OpenAst, PatElem, PatId, PatKind, PathSegKind, QuantBinder, RetTypeAst,
    StmtKind, StructBodyAst, TypeId, TypeKind, TypePathAst, UnOp,
};
use compiler::model::core_safety::{
    elaborate_core_exec_ensures_funs, elaborate_core_exec_fn_by_name, push_u64_dec_cs,
    unpack_prod_ty_cs, unpack_prod_val_cs,
};
use compiler::model::spec_elab::{
    CtorFieldMeta, CtorMeta, DefMeta, FnEnsuresMeta, KernelFnMeta, LawMeta, ProofState, SpecElabCtx,
    SpecElabErr, SpecElabReport, VarBind,
};
use export::ndjson::DefHints;
use lang::bool::bool;
use lang::char::char;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use term::arena::{BinderInfo, FVarId, TermId, TermNode};
use term::debruijn::{instantiate1, open_binder};
use term::names::{Name, NameId};

// ---- Source Span Helpers (Multi-File Lossless) ------------------------------------------------------

fn span_to_string(srcs: &[String], sp: Span) -> String with Alloc {
    let fi = sp.file.index() as usize;
    if fi >= srcs.len() {
        return String::new();
    }
    let bytes = srcs[fi].as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo > hi || hi > bytes.len() {
        return String::new();
    }
    let mut out = String::new();
    for i in lo..hi {
        out.push(bytes[i] as char);
    }
    out
}

fn unquote_str_lit(srcs: &[String], sp: Span) -> String with Alloc {
    let fi = sp.file.index() as usize;
    if fi >= srcs.len() { return String::new(); }
    let bs = srcs[fi].as_bytes();
    let (lo, hi) = (sp.lo as usize, sp.hi as usize);
    if lo + 2usize > hi || hi > bs.len() || bs[lo] != b'"' || bs[hi - 1usize] != b'"' {
        return span_to_string(srcs, sp);
    }
    let (mut out, mut i, end) = (String::with_capacity(hi - lo), lo + 1usize, hi - 1usize);
    while i < end decreases end - i {
        if bs[i] == b'\\' && i + 1usize < end {
            let nx = bs[i + 1usize];
            out.push(if nx == b'n' { '\n' } else if nx == b't' { '\t' } else if nx == b'r' { '\r' } else if nx == b'\\' { '\\' } else if nx == b'"' { '"' } else { nx as char });
            i += 2usize;
        } else {
            out.push(bs[i] as char);
            i += 1usize;
        }
    }
    out
}

fn decl_ident_str(srcs: &[String], di: DeclIdent) -> String with Alloc {
    match di {
        DeclIdent::Ident(sp) => span_to_string(srcs, sp),
        DeclIdent::Splice(_) => String::from_str("_splice"),
    }
}

fn path_seg_str(srcs: &[String], seg: PathSegKind) -> String with Alloc {
    match seg {
        PathSegKind::Ident(sp) => span_to_string(srcs, sp),
        PathSegKind::SelfLower(_) => String::from_str("self"),
        PathSegKind::SelfUpper(_) => String::from_str("Self"),
        PathSegKind::Super(_) => String::from_str("super"),
        PathSegKind::Crate(_) => String::from_str("crate"),
        PathSegKind::Label(sp) => span_to_string(srcs, sp),
    }
}

fn type_path_segs(srcs: &[String], p: &TypePathAst) -> Vec<String> with Alloc {
    let mut out = Vec::<String>::with_capacity(p.segs.len());
    for i in 0usize..p.segs.len() {
        out.push(path_seg_str(srcs, p.segs[i].kind));
    }
    out
}

fn type_path_last(srcs: &[String], p: &TypePathAst) -> String with Alloc {
    if p.segs.is_empty() {
        return String::new();
    }
    path_seg_str(srcs, p.segs[p.segs.len() - 1usize].kind)
}

fn str_eq(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    for i in 0usize..ab.len() {
        if ab[i] != bb[i] {
            return false;
        }
    }
    true
}

fn parse_int_lit_u64(srcs: &[String], data: IntLitData) -> u64 {
    if let Option::Some(v) = data.value_u64 {
        return v;
    }
    let fi = data.digits.file.index() as usize;
    if fi >= srcs.len() {
        return 0u64;
    }
    let bytes = srcs[fi].as_bytes();
    let lo = data.digits.lo as usize;
    let hi = data.digits.hi as usize;
    if lo > hi || hi > bytes.len() {
        return 0u64;
    }
    let mut acc: u64 = 0u64;
    for i in lo..hi {
        let b = bytes[i];
        if b >= 48u8 && b <= 57u8 {
            acc = acc.saturating_mul(10u64).saturating_add((b - 48u8) as u64);
        }
    }
    acc
}

fn pat_ident_name(srcs: &[String], ast: &AstArena, pat_id: PatId) -> String with Alloc {
    let mut cur = pat_id;
    for _ in 0usize..16usize {
        let p = (&ast.pats.as_slice()[(cur).as_usize()]);
        match &p.kind {
            PatKind::Ident { name, .. } => return span_to_string(srcs, *name),
            PatKind::Ref { inner, .. } => cur = *inner,
            _ => return String::from_str("_"),
        }
    }
    String::from_str("_")
}

fn item_has_attr(srcs: &[String], ast: &AstArena, it: &Item, attr_name: &str) -> bool with Alloc {
    let attrs = it.meta.attrs;
    for i in 0u32..attrs.len() {
        let a = &ast.attrs.as_slice()[(attrs.at(i)).as_usize()];
        if !a.path.segs.is_empty() {
            let last = path_seg_str(srcs, a.path.segs[a.path.segs.len() - 1usize]);
            if str_eq(last.as_str(), attr_name) {
                return true;
            }
        }
    }
    false
}

fn type_is_unsigned_machine_int(srcs: &[String], ast: &AstArena, tid: TypeId) -> bool with Alloc {
    if let TypeKind::Path { path, .. } = &ast.types.as_slice()[(tid).as_usize()].kind {
        let last = type_path_last(srcs, path);
        return str_eq(last.as_str(), "u8")
            || str_eq(last.as_str(), "u16")
            || str_eq(last.as_str(), "u32")
            || str_eq(last.as_str(), "u64")
            || str_eq(last.as_str(), "u128")
            || str_eq(last.as_str(), "usize");
    }
    false
}

fn int_lit_mod_width(data: IntLitData) -> Option<u64> {
    match data.suffix {
        IntSuffix::U8 => Option::Some(256u64),
        IntSuffix::U16 => Option::Some(65536u64),
        IntSuffix::U32 => Option::Some(4294967296u64),
        _ => Option::None,
    }
}

fn int_lit_is_signed(data: IntLitData) -> bool {
    match data.suffix {
        IntSuffix::I8 | IntSuffix::I16 | IntSuffix::I32 | IntSuffix::I64 | IntSuffix::Isize => true,
        _ => false,
    }
}

// ---- Indexed AST Item Tables ------------------------------------------------------------------------

struct AstTypeEntry {
    key_id: u32,
    name: String,
    item_id: u32,
    is_struct: bool,
    emitted: bool,
    in_progress: bool,
}

impl Drop for AstTypeEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstTypeEntry { key_id: _, name, item_id: _, is_struct: _, emitted: _, in_progress: _ } = self;
        let _ = name;
    }
}

struct AstFnEntry {
    key_id: u32,
    full_name: String,
    short_name: String,
    self_type_name: Option<String>,
    item_id: u32,
    impl_member_idx: Option<usize>,
    is_const: bool,
    is_ghost: bool,
    is_open: bool,
    emitted: bool,
    in_progress: bool,
}

impl Drop for AstFnEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstFnEntry {
            key_id: _,
            full_name,
            short_name,
            self_type_name,
            item_id: _,
            impl_member_idx: _,
            is_const: _,
            is_ghost: _,
            is_open: _,
            emitted: _,
            in_progress: _,
        } = self;
        let _ = (full_name, short_name, self_type_name);
    }
}

struct AstLawEntry {
    key_id: u32,
    full_name: String,
    short_name: String,
    self_type_name: Option<String>,
    item_id: u32,
    impl_member_idx: Option<usize>,
}

impl Drop for AstLawEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstLawEntry {
            key_id: _,
            full_name,
            short_name,
            self_type_name,
            item_id: _,
            impl_member_idx: _,
        } = self;
        let _ = (full_name, short_name, self_type_name);
    }
}

struct AstLocal {
    name: String,
    fvar: FVarId,
    term: TermId,
    ty: TermId,
}

impl Drop for AstLocal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstLocal { name, fvar: _, term: _, ty: _ } = self;
        let _ = name;
    }
}

impl AstLocal {
    fn clone_local(&self) -> AstLocal with Alloc {
        AstLocal {
            name: self.name.clone(),
            fvar: self.fvar.copy(),
            term: self.term.copy(),
            ty: self.ty.copy(),
        }
    }
}

/// Higher-order recursion context active while lowering a recursive `open ghost fn` body.
struct AstRecCtx {
    fn_full_name: String,
    fn_short_name: String,
    rec_param_idx: usize,
    rec_param_name: String,
    /// `(field_var_name, ih_term)` where `ih_term : other_param_tys -> ret_ty`.
    ih_by_var: Vec<(String, TermId)>,
    /// Optional `List` structural recursion info (`param_name`, `head_t`, `tail_t`, `elem_ty`, `ih_t`, `is_nil`).
    list_rec: Option<(String, TermId, TermId, TermId, TermId, bool)>,
    /// Optional `Nat` structural recursion info (`param_name`, `pred_t`, `ih_t`, `is_zero`).
    nat_rec: Option<(String, TermId, TermId, bool)>,
    /// Optional fuel-bounded `Nat.rec` IH term (`P0 -> ... -> Pn -> ret_ty`) for general `decreases <nat>` recursion.
    fuel_rec: Option<TermId>,
}

impl Drop for AstRecCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstRecCtx {
            fn_full_name,
            fn_short_name,
            rec_param_idx: _,
            rec_param_name,
            ih_by_var,
            list_rec,
            nat_rec,
            fuel_rec: _,
        } = self;
        let _ = (fn_full_name, fn_short_name, rec_param_name, ih_by_var, list_rec, nat_rec);
    }
}

/// Active law induction hypothesis binding for recursive law calls inside a `match` arm.
struct LawIhBind {
    field_name: String,
    field_term: TermId,
    ih_pf: TermId,
    ih_prop: TermId,
}

impl Drop for LawIhBind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LawIhBind { field_name, field_term: _, ih_pf: _, ih_prop: _ } = self;
        let _ = field_name;
    }
}

struct AstProofEnv {
    st: ProofState,
    locals: Vec<AstLocal>,
    law_name: String,
    law_param_names: Vec<String>,
    law_ihs: Vec<LawIhBind>,
}

impl Drop for AstProofEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstProofEnv { st, locals, law_name, law_param_names, law_ihs } = self;
        let _ = (st, locals, law_name, law_param_names, law_ihs);
    }
}

impl AstProofEnv {
    fn clone_env(&self) -> AstProofEnv with Alloc {
        let mut locals = Vec::<AstLocal>::with_capacity(self.locals.len());
        for i in 0usize..self.locals.len() {
            locals.push(self.locals[i].clone_local());
        }
        let mut pnames = Vec::<String>::with_capacity(self.law_param_names.len());
        for i in 0usize..self.law_param_names.len() {
            pnames.push(self.law_param_names[i].clone());
        }
        let mut ihs = Vec::<LawIhBind>::with_capacity(self.law_ihs.len());
        for i in 0usize..self.law_ihs.len() {
            ihs.push(LawIhBind {
                field_name: self.law_ihs[i].field_name.clone(),
                field_term: self.law_ihs[i].field_term,
                ih_pf: self.law_ihs[i].ih_pf,
                ih_prop: self.law_ihs[i].ih_prop,
            });
        }
        AstProofEnv {
            st: self.st.clone_state(),
            locals,
            law_name: self.law_name.clone(),
            law_param_names: pnames,
            law_ihs: ihs,
        }
    }

    fn lookup_local(&self, name: &str) -> Option<(FVarId, TermId, TermId)> {
        let mut i = self.locals.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if str_eq(self.locals[i].name.as_str(), name) {
                return Option::Some((self.locals[i].fvar, self.locals[i].term, self.locals[i].ty));
            }
        }
        Option::None
    }
}

struct AstKernelFnEntry {
    name: String,
    item_id: u32,
    fvar: FVarId,
    fvar_term: TermId,
    fn_ty: TermId,
    param_tys: Vec<TermId>,
    ret_ty: TermId,
    lowered: bool,
}

impl Drop for AstKernelFnEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstKernelFnEntry {
            name,
            item_id: _,
            fvar: _,
            fvar_term: _,
            fn_ty: _,
            param_tys,
            ret_ty: _,
            lowered: _,
        } = self;
        let _ = (name, param_tys);
    }
}

struct AstCrateState {
    types: Vec<AstTypeEntry>,
    type_by_name: HashMap<String, usize>,
    type_aliases: HashMap<String, TypeId>,
    fns: Vec<AstFnEntry>,
    fn_by_full: HashMap<String, usize>,
    methods_by_short: HashMap<String, Vec<usize>>,
    kernel_fns: Vec<AstKernelFnEntry>,
    kernel_fn_by_name: HashMap<String, usize>,
    laws: Vec<AstLawEntry>,
    law_by_name: HashMap<String, u32>,
    next_key: u32,
    generic_ty_stack: Vec<(String, TermId)>,
}

impl Drop for AstCrateState {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstCrateState {
            types,
            type_by_name,
            type_aliases,
            fns,
            fn_by_full,
            methods_by_short,
            kernel_fns,
            kernel_fn_by_name,
            laws,
            law_by_name,
            next_key: _,
            generic_ty_stack,
        } = self;
        let _ = (
            types,
            type_by_name,
            type_aliases,
            fns,
            fn_by_full,
            methods_by_short,
            kernel_fns,
            kernel_fn_by_name,
            laws,
            law_by_name,
            generic_ty_stack,
        );
    }
}

impl AstCrateState {
    fn new() -> AstCrateState {
        AstCrateState {
            types: Vec::new(),
            type_by_name: HashMap::new(),
            type_aliases: HashMap::new(),
            fns: Vec::new(),
            fn_by_full: HashMap::new(),
            methods_by_short: HashMap::new(),
            kernel_fns: Vec::new(),
            kernel_fn_by_name: HashMap::new(),
            laws: Vec::new(),
            law_by_name: HashMap::new(),
            next_key: 1u32,
            generic_ty_stack: Vec::new(),
        }
    }

    fn ensure_kernel_fn_lowered(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        kidx: usize,
    ) -> Result<(TermId, Vec<TermId>, TermId), SpecElabErr> with Alloc + div {
        if self.kernel_fns[kidx].lowered {
            let mut ptys = Vec::<TermId>::with_capacity(self.kernel_fns[kidx].param_tys.len());
            for i in 0usize..self.kernel_fns[kidx].param_tys.len() {
                ptys.push(self.kernel_fns[kidx].param_tys[i]);
            }
            return Result::Ok((self.kernel_fns[kidx].fvar_term, ptys, self.kernel_fns[kidx].ret_ty));
        }
        let item_id = self.kernel_fns[kidx].item_id;
        let fn_ref = match &ast.items.as_slice()[(Id::from_raw(item_id)).as_usize()].kind {
            ItemKind::Fn(f) => f,
            _ => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing kernel fn item"))),
        };
        let mut ptys = Vec::<TermId>::with_capacity(fn_ref.params.params.len());
        for pi in 0usize..fn_ref.params.params.len() {
            let pty = self.lower_type(ctx, srcs, ast, fn_ref.params.params[pi].ty, Option::None, Option::None, 32u32)?;
            ptys.push(pty);
        }
        let rty = self.lower_ret_type_ast(ctx, srcs, ast, &fn_ref.tail.ret, Option::None)?;
        let mut fn_ty = rty;
        let mut pi = ptys.len();
        while pi > 0usize decreases pi {
            pi -= 1usize;
            fn_ty = ctx.mk_arrow(ptys[pi], fn_ty);
        }
        let (fv, ft) = ctx.fresh_fvar();
        let mut ptys_clone = Vec::<TermId>::with_capacity(ptys.len());
        for i in 0usize..ptys.len() {
            ptys_clone.push(ptys[i]);
        }
        self.kernel_fns[kidx].fvar = fv;
        self.kernel_fns[kidx].fvar_term = ft;
        self.kernel_fns[kidx].fn_ty = fn_ty;
        self.kernel_fns[kidx].param_tys = ptys;
        self.kernel_fns[kidx].ret_ty = rty;
        self.kernel_fns[kidx].lowered = true;
        ctx.kernel_fn_fvars.push(KernelFnMeta {
            name: self.kernel_fns[kidx].name.clone(),
            fvar: fv,
            fvar_term: ft,
            fn_ty,
            ret_ty: rty,
        });
        Result::Ok((ft, ptys_clone, rty))
    }

    fn alloc_key(&mut self) -> u32 {
        let k = self.next_key;
        self.next_key = self.next_key.wrapping_add(1u32);
        k
    }

    fn lookup_generic(&self, name: &str) -> Option<TermId> {
        let mut i = self.generic_ty_stack.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if str_eq(self.generic_ty_stack[i].0.as_str(), name) {
                return Option::Some(self.generic_ty_stack[i].1);
            }
        }
        Option::None
    }

    fn truncate_generics(&mut self, mark: usize) {
        while self.generic_ty_stack.len() > mark decreases self.generic_ty_stack.len() {
            let _ = self.generic_ty_stack.pop();
        }
    }

    fn push_ind_generics(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        generics: &[GenericParamAst],
        param_binds: &mut Vec<(NameId, FVarId, TermId)>,
        mut ind_applied: TermId,
    ) -> TermId with Alloc {
        for gi in 0usize..generics.len() {
            if let GenericParamAst::Type { name, .. } = &generics[gi] {
                let gstr = span_to_string(srcs, *name);
                let gnm = ctx.arena.intern_name(&Name::str1(gstr.as_str()));
                let (fv, ft) = ctx.fresh_fvar();
                param_binds.push((gnm, fv, ft));
                self.generic_ty_stack.push((gstr, ft));
                ind_applied = ctx.arena.app(ind_applied, ft);
            }
        }
        ind_applied
    }

    fn lower_ret_type_ast(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        ret: &Option<RetTypeAst>,
        self_ty_cic: Option<TermId>,
    ) -> Result<TermId, SpecElabErr> with Alloc + div {
        match ret {
            Option::Some(RetTypeAst::Unnamed(tid)) => self.lower_type(ctx, srcs, ast, *tid, self_ty_cic, Option::None, 32u32),
            Option::Some(RetTypeAst::Named(parts, _)) => {
                if parts.len() == 1usize {
                    self.lower_type(ctx, srcs, ast, parts[0usize].ty, self_ty_cic, Option::None, 32u32)
                } else if parts.is_empty() {
                    Result::Ok(ctx.base.unit_ty)
                } else {
                    ctx.ensure_prod_inductive();
                    let mut acc = self.lower_type(ctx, srcs, ast, parts[parts.len() - 1usize].ty, self_ty_cic, Option::None, 32u32)?;
                    let mut k = parts.len() - 1usize;
                    while k > 0usize decreases k {
                        k -= 1usize;
                        let a = self.lower_type(ctx, srcs, ast, parts[k].ty, self_ty_cic, Option::None, 32u32)?;
                        acc = ctx.mk_app2(ctx.helpers.prod_0_0, a, acc);
                    }
                    Result::Ok(acc)
                }
            }
            Option::None => Result::Ok(ctx.base.unit_ty),
        }
    }

    fn register_type_entry(&mut self, name: String, item_id: u32, is_struct: bool) with Alloc {
        if !self.type_by_name.contains_key(&name) {
            let idx = self.types.len();
            let key_id = self.alloc_key();
            let _ = self.type_by_name.insert(name.clone(), idx);
            self.types.push(AstTypeEntry {
                key_id,
                name,
                item_id,
                is_struct,
                emitted: false,
                in_progress: false,
            });
        }
    }

    fn register_free_fn_entry(&mut self, name: String, item_id: u32, is_const: bool, is_ghost: bool, is_open: bool) with Alloc {
        if !self.fn_by_full.contains_key(&name) {
            let idx = self.fns.len();
            let key_id = self.alloc_key();
            let _ = self.fn_by_full.insert(name.clone(), idx);
            self.fns.push(AstFnEntry {
                key_id,
                full_name: name.clone(),
                short_name: name,
                self_type_name: Option::None,
                item_id,
                impl_member_idx: Option::None,
                is_const,
                is_ghost,
                is_open,
                emitted: false,
                in_progress: false,
            });
        }
    }

    fn finish_fn_def_record(
        &mut self,
        ctx: &mut SpecElabCtx,
        fidx: usize,
        key_id: u32,
        def_cic_name: NameId,
        full_name: String,
        short_name: String,
        param_tys: Vec<TermId>,
        ret_ty: TermId,
        ty: TermId,
        val: TermId,
        is_rec: bool,
    ) with Alloc {
        let hints = if is_rec { DefHints::Regular(1u32) } else { DefHints::Abbrev };
        ctx.record_def(def_cic_name, Vec::new(), ty, val, hints);
        let _ = ctx.def_ret_by_cic.insert(def_cic_name.index(), ret_ty);
        let _ = ctx.defs.insert(key_id, DefMeta {
            cic_name: def_cic_name,
            param_tys,
            ret_ty,
            ty,
            val,
            is_rec,
        });
        let _ = ctx.def_by_path.insert(full_name, def_cic_name);
        if !ctx.def_by_path.contains_key(&short_name) {
            let _ = ctx.def_by_path.insert(short_name, def_cic_name);
        }
        self.fns[fidx].in_progress = false;
        self.fns[fidx].emitted = true;
    }

    /// Collects all top-level Struct, Enum, TypeAlias, Const, Fn, Law, and inherent Impl items
    /// across all files in source order.
    fn index_files(&mut self, srcs: &[String], files: &[AstFile], ast: &AstArena) with Alloc {
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            let n = items.len();
            for ii in 0u32..n {
                let item_id = items.at(ii);
                let it = (&ast.items.as_slice()[(item_id).as_usize()]);
                let is_ghost = it.mods.ghost_span.is_some();
                let is_open = match it.mods.open_mod {
                    OpenAst::None => false,
                    _ => true,
                };
                match &it.kind {
                    ItemKind::Struct(s) => {
                        let name = decl_ident_str(srcs, s.name);
                        self.register_type_entry(name, item_id.index(), true);
                    }
                    ItemKind::Enum(e) => {
                        let name = decl_ident_str(srcs, e.name);
                        self.register_type_entry(name, item_id.index(), false);
                    }
                    ItemKind::TypeAlias(ta) => {
                        if let Option::Some(aliased) = ta.aliased {
                            let name = decl_ident_str(srcs, ta.name);
                            let _ = self.type_aliases.insert(name, aliased);
                        }
                    }
                    ItemKind::Const(c) => {
                        let name = decl_ident_str(srcs, c.name);
                        self.register_free_fn_entry(name, item_id.index(), true, is_ghost, true);
                    }
                    ItemKind::Fn(f) => {
                        let name = decl_ident_str(srcs, f.name);
                        if f.body.is_some() {
                            self.register_free_fn_entry(name, item_id.index(), false, is_ghost, is_open);
                        } else if f.body.is_none() && is_ghost && item_has_attr(srcs, ast, it, "kernel") && !self.kernel_fn_by_name.contains_key(&name) {
                            let kidx = self.kernel_fns.len();
                            let _ = self.kernel_fn_by_name.insert(name.clone(), kidx);
                            self.kernel_fns.push(AstKernelFnEntry {
                                name,
                                item_id: item_id.index(),
                                fvar: FVarId::from_raw(0u32),
                                fvar_term: TermId::from_raw(0u32),
                                fn_ty: TermId::from_raw(0u32),
                                param_tys: Vec::new(),
                                ret_ty: TermId::from_raw(0u32),
                                lowered: false,
                            });
                        }
                    }
                    ItemKind::Law(l) => {
                        if !l.is_impl_law {
                            let name = decl_ident_str(srcs, l.name);
                            let key_id = self.alloc_key();
                            self.laws.push(AstLawEntry {
                                key_id,
                                full_name: name.clone(),
                                short_name: name,
                                self_type_name: Option::None,
                                item_id: item_id.index(),
                                impl_member_idx: Option::None,
                            });
                        }
                    }
                    ItemKind::Impl(imp) => {
                        // Index inherent impls (`trait_ty.is_none()`).
                        if imp.trait_ty.is_none() {
                            let self_ty_name = match &ast.types.as_slice()[(imp.self_ty).as_usize()].kind {
                                TypeKind::Path { path, .. } => type_path_last(srcs, path),
                                _ => String::new(),
                            };
                            if !self_ty_name.is_empty() {
                                for mi in 0usize..imp.members.len() {
                                    let mem = &imp.members[mi];
                                    let m_ghost = mem.mods.ghost_span.is_some();
                                    let m_open = match mem.mods.open_mod {
                                        OpenAst::None => false,
                                        _ => true,
                                    };
                                    match &mem.kind {
                                        ImplMemberKind::Fn(f) => {
                                            if f.body.is_some() {
                                                let sname = decl_ident_str(srcs, f.name);
                                                let mut full = self_ty_name.clone();
                                                full.push_str("::");
                                                full.push_str(sname.as_str());
                                                if !self.fn_by_full.contains_key(&full) {
                                                    let idx = self.fns.len();
                                                    let key_id = self.alloc_key();
                                                    let _ = self.fn_by_full.insert(full.clone(), idx);
                                                    let mut list = match self.methods_by_short.get(&sname) {
                                                        Option::Some(v) => {
                                                            let mut c = Vec::<usize>::with_capacity(v.len() + 1usize);
                                                            for k in 0usize..v.len() { c.push(v[k]); }
                                                            c
                                                        }
                                                        Option::None => Vec::new(),
                                                    };
                                                    list.push(idx);
                                                    let _ = self.methods_by_short.insert(sname.clone(), list);
                                                    self.fns.push(AstFnEntry {
                                                        key_id,
                                                        full_name: full,
                                                        short_name: sname,
                                                        self_type_name: Option::Some(self_ty_name.clone()),
                                                        item_id: item_id.index(),
                                                        impl_member_idx: Option::Some(mi),
                                                        is_const: false,
                                                        is_ghost: m_ghost,
                                                        is_open: m_open,
                                                        emitted: false,
                                                        in_progress: false,
                                                    });
                                                }
                                            }
                                        }
                                        ImplMemberKind::Law(l) => {
                                            if !l.is_impl_law {
                                                let sname = decl_ident_str(srcs, l.name);
                                                let mut full = self_ty_name.clone();
                                                full.push_str("::");
                                                full.push_str(sname.as_str());
                                                let key_id = self.alloc_key();
                                                self.laws.push(AstLawEntry {
                                                    key_id,
                                                    full_name: full,
                                                    short_name: sname,
                                                    self_type_name: Option::Some(self_ty_name.clone()),
                                                    item_id: item_id.index(),
                                                    impl_member_idx: Option::Some(mi),
                                                });
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // ---- Type Lowering ------------------------------------------------------------------------------

    fn lower_type(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        ty_id: TypeId,
        self_ty_opt: Option<TermId>,
        self_rec: Option<(&str, TermId)>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedType(String::from_str("type recursion limit")));
        }
        let next = limit - 1u32;
        let ty = (&ast.types.as_slice()[(ty_id).as_usize()]);
        match &ty.kind {
            TypeKind::Ref { inner, .. } | TypeKind::RawPtr { inner, .. } => {
                // `&[T]` -> `List T`; `&T` -> `T` in pure specification model.
                let inner_ast = (&ast.types.as_slice()[(*inner).as_usize()]);
                if let TypeKind::Slice(elem) = &inner_ast.kind {
                    let elem_t = self.lower_type(ctx, srcs, ast, *elem, self_ty_opt, self_rec, next)?;
                    return Result::Ok(ctx.arena.app(ctx.base.list_0, elem_t));
                }
                self.lower_type(ctx, srcs, ast, *inner, self_ty_opt, self_rec, next)
            }
            TypeKind::Slice(elem) | TypeKind::Array(elem, _) => {
                let elem_t = self.lower_type(ctx, srcs, ast, *elem, self_ty_opt, self_rec, next)?;
                Result::Ok(ctx.arena.app(ctx.base.list_0, elem_t))
            }
            TypeKind::Tuple(elems) => {
                if elems.is_empty() {
                    return Result::Ok(ctx.base.unit_ty);
                }
                if elems.len() == 1usize {
                    return self.lower_type(ctx, srcs, ast, elems[0usize], self_ty_opt, self_rec, next);
                }
                ctx.ensure_prod_inductive();
                let mut acc = self.lower_type(ctx, srcs, ast, elems[elems.len() - 1usize], self_ty_opt, self_rec, next)?;
                let mut i = elems.len() - 1usize;
                while i > 0usize decreases i {
                    i -= 1usize;
                    let a = self.lower_type(ctx, srcs, ast, elems[i], self_ty_opt, self_rec, next)?;
                    acc = ctx.mk_app2(ctx.helpers.prod_0_0, a, acc);
                }
                Result::Ok(acc)
            }
            TypeKind::GhostFn { params, ret } => {
                let mut acc = self.lower_type(ctx, srcs, ast, *ret, self_ty_opt, self_rec, next)?;
                let mut i = params.len();
                while i > 0usize decreases i {
                    i -= 1usize;
                    let pty = self.lower_type(ctx, srcs, ast, params[i], self_ty_opt, self_rec, next)?;
                    acc = ctx.mk_arrow(pty, acc);
                }
                Result::Ok(acc)
            }
            TypeKind::Path { path, .. } => {
                let last = type_path_last(srcs, path);
                if str_eq(last.as_str(), "Self") {
                    if let Option::Some(st) = self_ty_opt {
                        return Result::Ok(st);
                    }
                    if let Option::Some((_, rt)) = self_rec {
                        return Result::Ok(rt);
                    }
                }
                if let Option::Some((rname, rt)) = self_rec {
                    if str_eq(last.as_str(), rname) {
                        return Result::Ok(rt);
                    }
                }
                if let Option::Some(gt) = self.lookup_generic(last.as_str()) {
                    return Result::Ok(gt);
                }
                // Built-in primitive & container types.
                if str_eq(last.as_str(), "Nat")
                    || str_eq(last.as_str(), "u8")
                    || str_eq(last.as_str(), "u16")
                    || str_eq(last.as_str(), "u32")
                    || str_eq(last.as_str(), "u64")
                    || str_eq(last.as_str(), "u128")
                    || str_eq(last.as_str(), "usize")
                {
                    return Result::Ok(ctx.base.nat_ty);
                }
                if str_eq(last.as_str(), "Int")
                    || str_eq(last.as_str(), "i8")
                    || str_eq(last.as_str(), "i16")
                    || str_eq(last.as_str(), "i32")
                    || str_eq(last.as_str(), "i64")
                    || str_eq(last.as_str(), "isize")
                {
                    return Result::Ok(ctx.base.int_ty);
                }
                if str_eq(last.as_str(), "bool") {
                    return Result::Ok(ctx.base.bool_ty);
                }
                if str_eq(last.as_str(), "Prop") {
                    return Result::Ok(ctx.base.prop_ty);
                }
                if str_eq(last.as_str(), "char") {
                    return Result::Ok(ctx.base.char_ty);
                }
                if str_eq(last.as_str(), "String") || str_eq(last.as_str(), "str") {
                    return Result::Ok(ctx.base.string_ty);
                }
                if str_eq(last.as_str(), "Ordering") {
                    let ord_cic = ctx.ensure_ordering_inductive();
                    return Result::Ok(ctx.arena.const_term(ord_cic, &[]));
                }
                // Collect generic type arguments on the final segment.
                let mut gargs = Vec::<TypeId>::new();
                if !path.segs.is_empty() {
                    if let Option::Some(arg_list) = &path.segs[path.segs.len() - 1usize].args {
                        for ai in 0usize..arg_list.len() {
                            if let GenericArgAst::TypeOrRow(ts, _) = &arg_list[ai] {
                                if ts.len() == 1usize {
                                    gargs.push(ts[0usize]);
                                }
                            }
                        }
                    }
                }
                if str_eq(last.as_str(), "Seq") || str_eq(last.as_str(), "Vec") || str_eq(last.as_str(), "List") {
                    let elem_t = if gargs.len() >= 1usize {
                        self.lower_type(ctx, srcs, ast, gargs[0usize], self_ty_opt, self_rec, next)?
                    } else {
                        ctx.base.nat_ty
                    };
                    return Result::Ok(ctx.arena.app(ctx.base.list_0, elem_t));
                }
                if str_eq(last.as_str(), "Option") {
                    ctx.ensure_option_inductive();
                    let elem_t = if gargs.len() >= 1usize {
                        self.lower_type(ctx, srcs, ast, gargs[0usize], self_ty_opt, self_rec, next)?
                    } else {
                        ctx.base.nat_ty
                    };
                    return Result::Ok(ctx.arena.app(ctx.helpers.opt_0, elem_t));
                }
                if str_eq(last.as_str(), "Map") || str_eq(last.as_str(), "HashMap") {
                    ctx.ensure_option_inductive();
                    let k_t = if gargs.len() >= 1usize {
                        self.lower_type(ctx, srcs, ast, gargs[0usize], self_ty_opt, self_rec, next)?
                    } else {
                        ctx.base.nat_ty
                    };
                    let v_t = if gargs.len() >= 2usize {
                        self.lower_type(ctx, srcs, ast, gargs[1usize], self_ty_opt, self_rec, next)?
                    } else {
                        ctx.base.nat_ty
                    };
                    let opt_v = ctx.arena.app(ctx.helpers.opt_0, v_t);
                    return Result::Ok(ctx.mk_arrow(k_t, opt_v));
                }
                if str_eq(last.as_str(), "Set") {
                    let e_t = if gargs.len() >= 1usize {
                        self.lower_type(ctx, srcs, ast, gargs[0usize], self_ty_opt, self_rec, next)?
                    } else {
                        ctx.base.nat_ty
                    };
                    return Result::Ok(ctx.mk_arrow(e_t, ctx.base.prop_ty));
                }
                if str_eq(last.as_str(), "Box") || str_eq(last.as_str(), "Ghost") {
                    if gargs.len() >= 1usize {
                        return self.lower_type(ctx, srcs, ast, gargs[0usize], self_ty_opt, self_rec, next);
                    }
                }
                if let Option::Some(aliased) = self.type_aliases.get(&last) {
                    let aliased_id = *aliased;
                    return self.lower_type(ctx, srcs, ast, aliased_id, self_ty_opt, self_rec, next);
                }
                if let Option::Some(tidx) = self.type_by_name.get(&last) {
                    let tidx_val = *tidx;
                    let ind_name = self.elaborate_type_idx(ctx, srcs, ast, tidx_val)?;
                    let mut cur = ctx.arena.const_term(ind_name, &[]);
                    for ai in 0usize..gargs.len() {
                        let at = self.lower_type(ctx, srcs, ast, gargs[ai], self_ty_opt, self_rec, next)?;
                        cur = ctx.arena.app(cur, at);
                    }
                    return Result::Ok(cur);
                }
                // Unknown external/Opaque type (e.g. `Name`, `Arena`, etc. if referenced): treat as `Nat` only if opaque?
                // No — fail clearly if truly unknown so we never silently mis-elaborate!
                let mut msg = String::from_str("unknown type: ");
                msg.push_str(last.as_str());
                Result::Err(SpecElabErr::UnsupportedType(msg))
            }
            _ => Result::Err(SpecElabErr::UnsupportedType(String::from_str("unsupported AST type form"))),
        }
    }

    // ---- Pass 1: Inductive Emission -----------------------------------------------------------------

    fn lower_struct_body_fields(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        body: &StructBodyAst,
        ind_applied: TermId,
        tname: &str,
        any_rec: &mut bool,
    ) -> Result<(Vec<CtorFieldMeta>, Vec<String>), SpecElabErr> with Alloc + div {
        let mut fmetas = Vec::<CtorFieldMeta>::new();
        let mut fnames = Vec::<String>::new();
        match body {
            StructBodyAst::Record(fields) => {
                for fi in 0usize..fields.len() {
                    if let FieldDeclAst::Field { name, ty, .. } = &fields[fi] {
                        let fstr = decl_ident_str(srcs, *name);
                        let fnm = ctx.arena.intern_name(&Name::str1(fstr.as_str()));
                        let fty = self.lower_type(ctx, srcs, ast, *ty, Option::Some(ind_applied), Option::Some((tname, ind_applied)), 32u32)?;
                        let f_rec = fty == ind_applied;
                        if f_rec { *any_rec = true; }
                        fmetas.push(CtorFieldMeta { name: fnm, ty: fty, is_rec: f_rec });
                        fnames.push(fstr);
                    }
                }
            }
            StructBodyAst::Tuple(fields) => {
                for fi in 0usize..fields.len() {
                    let mut fstr = String::from_str("f");
                    push_u64_dec_cs(&mut fstr, fi as u64);
                    let fnm = ctx.arena.intern_name(&Name::str1(fstr.as_str()));
                    let fty = self.lower_type(ctx, srcs, ast, fields[fi].ty, Option::Some(ind_applied), Option::Some((tname, ind_applied)), 32u32)?;
                    let f_rec = fty == ind_applied;
                    if f_rec { *any_rec = true; }
                    fmetas.push(CtorFieldMeta { name: fnm, ty: fty, is_rec: f_rec });
                    fnames.push(fstr);
                }
            }
            StructBodyAst::Unit => {}
        }
        Result::Ok((fmetas, fnames))
    }

    fn elaborate_type_idx(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        tidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        let key_id = self.types[tidx].key_id;
        if self.types[tidx].emitted {
            if let Option::Some(im) = ctx.inducts.get(&key_id) {
                return Result::Ok(im.cic_name);
            }
        }
        if self.types[tidx].in_progress {
            return Result::Err(SpecElabErr::UnsupportedType(String::from_str("cyclic mutual inductive not supported")));
        }
        self.types[tidx].in_progress = true;

        let tname = self.types[tidx].name.clone();
        let item_id = self.types[tidx].item_id;
        let it = (&ast.items.as_slice()[(Id::from_raw(item_id)).as_usize()]);
        let ind_name = ctx.unit_child_name(tname.as_str());
        let rec_name = ctx.arena.name_str(ind_name, "rec");
        let ind_head = ctx.arena.const_term(ind_name, &[]);

        let g_mark = self.generic_ty_stack.len();
        let mut param_binds = Vec::<(NameId, FVarId, TermId)>::new();
        let mut ind_applied = ind_head;
        let mut ctor_metas = Vec::<CtorMeta>::new();
        let mut is_struct = false;
        let mut any_rec = false;

        match &it.kind {
            ItemKind::Struct(s) => {
                is_struct = true;
                ind_applied = self.push_ind_generics(ctx, srcs, s.generics.as_slice(), &mut param_binds, ind_applied);
                let mk_nm = ctx.arena.name_str(ind_name, "mk");
                let (fmetas, fnames) = match self.lower_struct_body_fields(ctx, srcs, ast, &s.body, ind_applied, tname.as_str(), &mut any_rec) {
                    Result::Ok(p) => p,
                    Result::Err(e) => {
                        self.truncate_generics(g_mark);
                        self.types[tidx].in_progress = false;
                        return Result::Err(e);
                    }
                };
                ctor_metas.push(CtorMeta {
                    hir_variant: Option::None,
                    short_name: String::from_str("mk"),
                    cic_name: mk_nm,
                    cidx: 0u32,
                    fields: fmetas,
                    field_names: fnames,
                });
            }
            ItemKind::Enum(e) => {
                ind_applied = self.push_ind_generics(ctx, srcs, e.generics.as_slice(), &mut param_binds, ind_applied);
                for vi in 0usize..e.variants.len() {
                    let var = &e.variants[vi];
                    let vstr = decl_ident_str(srcs, var.name);
                    let cnm = ctx.arena.name_str(ind_name, vstr.as_str());
                    let (fmetas, fnames) = match self.lower_struct_body_fields(ctx, srcs, ast, &var.body, ind_applied, tname.as_str(), &mut any_rec) {
                        Result::Ok(p) => p,
                        Result::Err(e) => {
                            self.truncate_generics(g_mark);
                            self.types[tidx].in_progress = false;
                            return Result::Err(e);
                        }
                    };
                    ctor_metas.push(CtorMeta {
                        hir_variant: Option::None,
                        short_name: vstr,
                        cic_name: cnm,
                        cidx: u32::truncate(vi),
                        fields: fmetas,
                        field_names: fnames,
                    });
                }
            }
            _ => {
                self.truncate_generics(g_mark);
                self.types[tidx].in_progress = false;
                return Result::Err(SpecElabErr::UnsupportedType(String::from_str("expected struct or enum")));
            }
        }

        ctx.emit_inductive_from_metas(key_id, ind_name, rec_name, param_binds.as_slice(), ind_applied, is_struct, any_rec, ctor_metas);
        let _ = ctx.induct_by_short.insert(tname.clone(), key_id);
        self.truncate_generics(g_mark);
        self.types[tidx].in_progress = false;
        self.types[tidx].emitted = true;
        Result::Ok(ind_name)
    }

    // ---- Pass 2: Function & Const Definition Elaboration --------------------------------------------

    fn elaborate_fn_idx(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        fidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        let key_id = self.fns[fidx].key_id;
        // Executable functions are NEVER elaborated from AstArena — strictly delegated to Core0 (`core_safety`).
        if !self.fns[fidx].is_ghost && !self.fns[fidx].is_const {
            if let Option::Some(n) = ctx.def_by_path.get(&self.fns[fidx].full_name) {
                return Result::Ok(*n);
            }
            if let Option::Some(n) = ctx.def_by_path.get(&self.fns[fidx].short_name) {
                return Result::Ok(*n);
            }
            let mut msg = String::from_str("executable fn not elaborated from Core0: ");
            msg.push_str(self.fns[fidx].full_name.as_str());
            return Result::Err(SpecElabErr::UnsupportedExpr(msg));
        }
        if self.fns[fidx].emitted {
            if let Option::Some(dm) = ctx.defs.get(&key_id) {
                return Result::Ok(dm.cic_name);
            }
        }
        if self.fns[fidx].in_progress {
            let mut msg = String::from_str("unsupported mutual recursion in ");
            msg.push_str(self.fns[fidx].full_name.as_str());
            return Result::Err(SpecElabErr::UnsupportedExpr(msg));
        }
        self.fns[fidx].in_progress = true;
        ctx.ensure_foundational_helpers();
        ctx.ensure_list_helpers();

        let full_name = self.fns[fidx].full_name.clone();
        let short_name = self.fns[fidx].short_name.clone();
        let self_ty_name_opt = match &self.fns[fidx].self_type_name {
            Option::Some(s) => Option::Some(s.clone()),
            Option::None => Option::None,
        };
        let is_const = self.fns[fidx].is_const;
        let item_id_raw = self.fns[fidx].item_id;
        let mem_idx_opt = self.fns[fidx].impl_member_idx;

        let def_cic_name = match &self_ty_name_opt {
            Option::Some(stn) => {
                let st_nm = ctx.unit_child_name(stn.as_str());
                ctx.arena.name_str(st_nm, short_name.as_str())
            }
            Option::None => ctx.unit_child_name(short_name.as_str()),
        };

        let self_ty_cic = match &self_ty_name_opt {
            Option::Some(stn) => {
                if let Option::Some(tidx) = self.type_by_name.get(stn) {
                    let tidx_v = *tidx;
                    let ind_nm = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
                    Option::Some(ctx.arena.const_term(ind_nm, &[]))
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        };

        let it = (&ast.items.as_slice()[(Id::from_raw(item_id_raw)).as_usize()]);

        // Handle ghost/exec const.
        if is_const {
            if let ItemKind::Const(c) = &it.kind {
                let cty = self.lower_type(ctx, srcs, ast, c.ty, Option::None, Option::None, 32u32)?;
                let mut locs = Vec::<AstLocal>::new();
                let as_prop = cty == ctx.base.prop_ty;
                let cval = self.lower_expr(ctx, srcs, ast, c.value, as_prop, Option::Some(cty), &mut locs, Option::None, 48u32)?;
                self.finish_fn_def_record(ctx, fidx, key_id, def_cic_name, full_name, short_name, Vec::new(), cty, cty, cval, false);
                return Result::Ok(def_cic_name);
            }
        }

        // Extract FnItem (free or impl member).
        let (fn_body_id, param_specs, ret_ty_cic, is_generic_fn, gen_binds) = {
            let fn_ref: &FnItem = match (&it.kind, mem_idx_opt) {
                (ItemKind::Fn(f), Option::None) => f,
                (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind {
                    ImplMemberKind::Fn(f) => f,
                    _ => {
                        self.fns[fidx].in_progress = false;
                        return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing impl fn")));
                    }
                },
                _ => {
                    self.fns[fidx].in_progress = false;
                    return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing fn item")));
                }
            };
            let body_id = match fn_ref.body {
                Option::Some(b) => b,
                Option::None => {
                    self.fns[fidx].in_progress = false;
                    return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("bodiless fn")));
                }
            };
            let g_mark = self.generic_ty_stack.len();
            let mut gbs = Vec::<(NameId, FVarId, TermId)>::new();
            for gi in 0usize..fn_ref.generics.len() {
                if let GenericParamAst::Type { name, .. } = &fn_ref.generics[gi] {
                    let gstr = span_to_string(srcs, *name);
                    let gnm = ctx.arena.intern_name(&Name::str1(gstr.as_str()));
                    let (fv, ft) = ctx.fresh_fvar();
                    gbs.push((gnm, fv, ft));
                    self.generic_ty_stack.push((gstr, ft));
                }
            }
            let mut pspecs = Vec::<(String, NameId, FVarId, TermId, TermId)>::new();
            if fn_ref.params.self_param.is_some() {
                let st_t = match self_ty_cic {
                    Option::Some(t) => t,
                    Option::None => {
                        self.truncate_generics(g_mark);
                        self.fns[fidx].in_progress = false;
                        return Result::Err(SpecElabErr::UnsupportedType(String::from_str("missing Self type")));
                    }
                };
                let (fv, ft) = ctx.fresh_fvar();
                let nm = ctx.arena.intern_name(&Name::str1("self"));
                pspecs.push((String::from_str("self"), nm, fv, ft, st_t));
            }
            for pi in 0usize..fn_ref.params.params.len() {
                let vp = &fn_ref.params.params[pi];
                let pstr = pat_ident_name(srcs, ast, vp.pat);
                let pnm = ctx.arena.intern_name(&Name::str1(pstr.as_str()));
                let pty = match self.lower_type(ctx, srcs, ast, vp.ty, self_ty_cic, Option::None, 32u32) {
                    Result::Ok(t) => t,
                    Result::Err(e) => {
                        self.truncate_generics(g_mark);
                        self.fns[fidx].in_progress = false;
                        return Result::Err(e);
                    }
                };
                let (fv, ft) = ctx.fresh_fvar();
                pspecs.push((pstr, pnm, fv, ft, pty));
            }
            let rty = match self.lower_ret_type_ast(ctx, srcs, ast, &fn_ref.tail.ret, self_ty_cic) {
                Result::Ok(t) => t,
                Result::Err(e) => {
                    self.truncate_generics(g_mark);
                    self.fns[fidx].in_progress = false;
                    return Result::Err(e);
                }
            };
            let is_gen = !gbs.is_empty();
            (body_id, pspecs, rty, is_gen, gbs)
        };
        let _ = is_generic_fn;

        // Build full CIC function type.
        let mut def_ty = ret_ty_cic;
        let mut pi = param_specs.len();
        while pi > 0usize decreases pi {
            pi -= 1usize;
            def_ty = ctx.mk_forall_fv(param_specs[pi].1, BinderInfo::Default, param_specs[pi].4, param_specs[pi].2, def_ty);
        }
        let mut gi = gen_binds.len();
        while gi > 0usize decreases gi {
            gi -= 1usize;
            def_ty = ctx.mk_forall_fv(gen_binds[gi].0, BinderInfo::Default, ctx.base.type0_ty, gen_binds[gi].1, def_ty);
        }

        // Check if body is structurally recursive!
        let as_prop = ret_ty_cic == ctx.base.prop_ty;
        let is_method_fn = self_ty_name_opt.is_some();
        let self_ty_is_rec = match self_ty_cic {
            Option::Some(stc) => match ctx.arena.term_node(stc) {
                TermNode::Const { name: scic, .. } => match ctx.induct_by_cic_name.get(&scic.index()) {
                    Option::Some(ik) => match ctx.inducts.get(ik) {
                        Option::Some(im) => im.is_rec,
                        Option::None => false,
                    },
                    Option::None => false,
                },
                _ => false,
            },
            Option::None => false,
        };
        let is_self_rec = self.block_mentions_fn(srcs, ast, fn_body_id, full_name.as_str(), short_name.as_str(), is_method_fn, self_ty_is_rec, 48u32);

        let body_term_res = if is_self_rec {
            self.lower_recursive_fn_body(
                ctx,
                srcs,
                ast,
                full_name.as_str(),
                short_name.as_str(),
                fn_body_id,
                param_specs.as_slice(),
                ret_ty_cic,
                as_prop,
            )
        } else {
            let mut locs = Vec::<AstLocal>::with_capacity(param_specs.len());
            for i in 0usize..param_specs.len() {
                locs.push(AstLocal {
                    name: param_specs[i].0.clone(),
                    fvar: param_specs[i].2,
                    term: param_specs[i].3,
                    ty: param_specs[i].4,
                });
            }
            self.lower_block_expr(ctx, srcs, ast, fn_body_id, as_prop, Option::Some(ret_ty_cic), &mut locs, Option::None, 48u32)
        };

        let mut def_val = match body_term_res {
            Result::Ok(v) => v,
            Result::Err(e) => {
                self.truncate_generics(self.generic_ty_stack.len().saturating_sub(gen_binds.len()));
                self.fns[fidx].in_progress = false;
                return Result::Err(e);
            }
        };

        let mut pi2 = param_specs.len();
        while pi2 > 0usize decreases pi2 {
            pi2 -= 1usize;
            def_val = ctx.mk_lam_fv(param_specs[pi2].1, BinderInfo::Default, param_specs[pi2].4, param_specs[pi2].2, def_val);
        }
        let mut gi2 = gen_binds.len();
        while gi2 > 0usize decreases gi2 {
            gi2 -= 1usize;
            def_val = ctx.mk_lam_fv(gen_binds[gi2].0, BinderInfo::Default, ctx.base.type0_ty, gen_binds[gi2].1, def_val);
        }

        self.truncate_generics(self.generic_ty_stack.len().saturating_sub(gen_binds.len()));

        let mut ptys = Vec::<TermId>::with_capacity(gen_binds.len() + param_specs.len());
        for _ in 0usize..gen_binds.len() {
            ptys.push(ctx.base.type0_ty);
        }
        for i in 0usize..param_specs.len() {
            ptys.push(param_specs[i].4);
        }
        self.finish_fn_def_record(ctx, fidx, key_id, def_cic_name, full_name, short_name, ptys, ret_ty_cic, def_ty, def_val, is_self_rec);
        if gen_binds.is_empty() {
            self.try_prove_fn_ensures(ctx, srcs, ast, item_id_raw, mem_idx_opt, def_cic_name, param_specs.as_slice(), ret_ty_cic, is_self_rec);
        }
        Result::Ok(def_cic_name)
    }

    /// Automatically proves and registers `<fn>__ensures` whenever an `open ghost fn` carries
    /// explicit `ensures` clauses (strictly zero-axiom, proved by `List.rec`/`Nat.rec`/`prove_goal`).
    fn try_prove_fn_ensures(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        item_id_raw: u32,
        mem_idx_opt: Option<usize>,
        def_cic_name: NameId,
        param_specs: &[(String, NameId, FVarId, TermId, TermId)],
        ret_ty: TermId,
        is_self_rec: bool,
    ) with Alloc + div {
        let it = &ast.items.as_slice()[(Id::from_raw(item_id_raw)).as_usize()];
        let fn_ref: &FnItem = match (&it.kind, mem_idx_opt) {
            (ItemKind::Fn(f), Option::None) => f,
            (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind {
                ImplMemberKind::Fn(f) => f,
                _ => return,
            },
            _ => return,
        };
        let mut has_ens = false;
        for ci in 0u32..fn_ref.tail.clauses.len() {
            if ast.clauses.as_slice()[(fn_ref.tail.clauses.at(ci)).as_usize()].kind == ClauseKind::Ensures {
                has_ens = true;
                break;
            }
        }
        if !has_ens {
            return;
        }
        let ret_name_opt: Option<String> = match &fn_ref.tail.ret {
            Option::Some(RetTypeAst::Named(parts, _)) => {
                if parts.len() == 1usize { Option::Some(span_to_string(srcs, parts[0usize].name)) } else { Option::None }
            }
            _ => Option::None,
        };

        // Create fresh parameter fvars for the ensures theorem.
        let mut pbinds = Vec::<(String, NameId, FVarId, TermId, TermId)>::with_capacity(param_specs.len());
        let mut locals = Vec::<AstLocal>::with_capacity(param_specs.len() + 1usize);
        let mut st = ProofState::new(Option::None);
        let mut fn_call = ctx.arena.const_term(def_cic_name, &[]);
        for pi in 0usize..param_specs.len() {
            let (fv, ft) = ctx.fresh_fvar();
            pbinds.push((param_specs[pi].0.clone(), param_specs[pi].1, fv, ft, param_specs[pi].4));
            locals.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fv, term: ft, ty: param_specs[pi].4 });
            st.vars.push(VarBind { fvar: fv, term: ft, ty: param_specs[pi].4 });
            fn_call = ctx.arena.app(fn_call, ft);
        }
        if let Option::Some(rname) = ret_name_opt {
            let (rfv, _) = ctx.fresh_fvar();
            locals.push(AstLocal { name: rname, fvar: rfv, term: fn_call, ty: ret_ty });
        }

        let mut req_binds = Vec::<(FVarId, TermId, TermId)>::new();
        let mut ens_props = Vec::<TermId>::new();
        for ci in 0u32..fn_ref.tail.clauses.len() {
            let cl = &ast.clauses.as_slice()[(fn_ref.tail.clauses.at(ci)).as_usize()];
            if cl.kind == ClauseKind::Requires {
                match self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut locals, Option::None, 36u32) {
                    Result::Ok(rp) => {
                        let (fh, ht) = ctx.fresh_fvar();
                        req_binds.push((fh, ht, rp));
                        ctx.assume_hyp(&mut st, ht, rp, 4u32);
                    }
                    Result::Err(_) => return,
                }
            } else if cl.kind == ClauseKind::Ensures {
                match self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut locals, Option::None, 36u32) {
                    Result::Ok(ep) => ens_props.push(ep),
                    Result::Err(_) => return,
                }
            }
        }
        if ens_props.is_empty() {
            return;
        }
        let mut goal = ens_props[ens_props.len() - 1usize];
        let mut ei = ens_props.len() - 1usize;
        while ei > 0usize decreases ei {
            ei -= 1usize;
            goal = ctx.mk_app2(ctx.base.and_c, ens_props[ei], goal);
        }

        // Attempt to prove `goal` genuinely!
        ctx.ensure_foundational_helpers();
        let mut pf_opt: Option<TermId> = Option::None;
        if is_self_rec && req_binds.is_empty() && !pbinds.is_empty() {
            let (p0h, p0a) = ctx.unfold_app_head(pbinds[0usize].4);
            if p0h == ctx.base.list_0 && p0a.len() == 1usize {
                // `List.rec.{0, 0}` induction on `pbinds[0]`!
                let elem_ty = p0a[0usize];
                let list_ty = pbinds[0usize].4;
                let p0_fv = pbinds[0usize].2;
                let p0_t = pbinds[0usize].3;
                let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, list_ty, p0_fv, goal);
                let nil_val = ctx.arena.app(ctx.base.list_nil_0, elem_ty);
                let nil_goal = ctx.subst_fvar(goal, p0_fv, nil_val);
                let mut st_nil = st.clone_state();
                if let Result::Ok(nil_pf) = self.prove_ind_step_conj(ctx, &mut st_nil, nil_goal, Option::None, 4u32) {
                    let (fh, h_t) = ctx.fresh_fvar();
                    let (ft, tl_t) = ctx.fresh_fvar();
                    let cons_val = ctx.mk_app3(ctx.base.list_cons_0, elem_ty, h_t, tl_t);
                    let ih_ty = ctx.subst_fvar(goal, p0_fv, tl_t);
                    let (fih, ih_t) = ctx.fresh_fvar();
                    let cons_goal = ctx.subst_fvar(goal, p0_fv, cons_val);
                    let mut st_cons = st.clone_state();
                    st_cons.vars.push(VarBind { fvar: fh, term: h_t, ty: elem_ty });
                    st_cons.vars.push(VarBind { fvar: ft, term: tl_t, ty: list_ty });
                    ctx.assume_hyp(&mut st_cons, ih_t, ih_ty, 4u32);
                    if let Result::Ok(cons_body_pf) = self.prove_ind_step_conj(ctx, &mut st_cons, cons_goal, Option::Some(ctx.mk_app2(ctx.helpers.list_len_def, elem_ty, tl_t)), 4u32) {
                        let cons_pf = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, elem_ty, fh,
                            ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, list_ty, ft,
                                ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_ty, fih, cons_body_pf)));
                        pf_opt = Option::Some(ctx.mk_app5(ctx.base.list_rec_0_0, elem_ty, mot, nil_pf, cons_pf, p0_t));
                    }
                }
            } else if pbinds[0usize].4 == ctx.base.nat_ty {
                // `Nat.rec.{0}` induction on `pbinds[0]`!
                let nat = ctx.base.nat_ty;
                let p0_fv = pbinds[0usize].2;
                let p0_t = pbinds[0usize].3;
                let mot = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, p0_fv, goal);
                let z_goal = ctx.subst_fvar(goal, p0_fv, ctx.arena.nat_lit(0u64));
                let mut st_z = st.clone_state();
                if let Result::Ok(z_pf) = self.prove_ind_step_conj(ctx, &mut st_z, z_goal, Option::None, 4u32) {
                    let (fk, k_t) = ctx.fresh_fvar();
                    let sk_t = ctx.arena.app(ctx.base.nat_succ, k_t);
                    let ih_ty = ctx.subst_fvar(goal, p0_fv, k_t);
                    let (fih, ih_t) = ctx.fresh_fvar();
                    let s_goal = ctx.subst_fvar(goal, p0_fv, sk_t);
                    let mut st_s = st.clone_state();
                    st_s.vars.push(VarBind { fvar: fk, term: k_t, ty: nat });
                    ctx.assume_hyp(&mut st_s, ih_t, ih_ty, 4u32);
                    if let Result::Ok(s_body_pf) = self.prove_ind_step_conj(ctx, &mut st_s, s_goal, Option::Some(k_t), 4u32) {
                        let s_pf = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fk,
                            ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_ty, fih, s_body_pf));
                        pf_opt = Option::Some(ctx.mk_app4(ctx.base.nat_rec_0, mot, z_pf, s_pf, p0_t));
                    }
                }
            }
        }
        if pf_opt.is_none() {
            if let Result::Ok(p) = ctx.prove_goal(&mut st, goal, 8u32) {
                pf_opt = Option::Some(p);
            }
        }
        let mut pf = match pf_opt {
            Option::Some(p) => p,
            Option::None => return,
        };
        let mut full_ty = goal;
        let mut ri = req_binds.len();
        while ri > 0usize decreases ri {
            ri -= 1usize;
            full_ty = ctx.mk_forall_fv(ctx.base.nm_h, BinderInfo::Default, req_binds[ri].2, req_binds[ri].0, full_ty);
            pf = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, req_binds[ri].2, req_binds[ri].0, pf);
        }
        let mut pi = pbinds.len();
        while pi > 0usize decreases pi {
            pi -= 1usize;
            full_ty = ctx.mk_forall_fv(pbinds[pi].1, BinderInfo::Default, pbinds[pi].4, pbinds[pi].2, full_ty);
            pf = ctx.mk_lam_fv(pbinds[pi].1, BinderInfo::Default, pbinds[pi].4, pbinds[pi].2, pf);
        }
        let ens_nm = ctx.arena.name_str(def_cic_name, "ensures");
        ctx.record_thm(ens_nm, Vec::new(), full_ty, pf, true);
        ctx.register_fn_ensures(FnEnsuresMeta { fn_cic: def_cic_name, thm_name: ens_nm, thm_ty: full_ty, param_count: pbinds.len(), req_count: req_binds.len() });
    }

    /// Proves conjunctions / bounded index quantifiers `forall i : Nat, i < Nat.succ bound -> P i`
    /// during automatic `List.rec` / `Nat.rec` function-contract proving.
    fn prove_ind_step_conj(
        &mut self,
        ctx: &mut SpecElabCtx,
        st: &mut ProofState,
        goal: TermId,
        bound_opt: Option<TermId>,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        if depth == 0u32 {
            return ctx.prove_goal(st, goal, 8u32);
        }
        let (gh, ga) = ctx.unfold_app_head(goal);
        if let TermNode::Const { name, .. } = ctx.arena.term_node(gh) {
            if name == ctx.base.nm_and && ga.len() == 2usize {
                let p1 = self.prove_ind_step_conj(ctx, st, ga[0usize], bound_opt, depth - 1u32)?;
                let p2 = self.prove_ind_step_conj(ctx, st, ga[1usize], bound_opt, depth - 1u32)?;
                return Result::Ok(ctx.mk_app4(ctx.base.and_intro, ga[0usize], ga[1usize], p1, p2));
            }
        }
        // Check `forall (i : Nat), Nat.lt i (Nat.succ bound) -> body i`!
        if let Option::Some(bound) = bound_opt {
            if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(goal) {
                if dom == ctx.base.nat_ty {
                    let (fi, i_t) = ctx.fresh_fvar();
                    if let Result::Ok(opened) = open_binder(&mut ctx.arena, body, fi) {
                        // Strategy 1: `Nat.rec.{0}` on `i` (`0` vs `succ k` with `Nat.lt_of_succ_lt_succ` — exact for `List.cons`!).
                        let nat = ctx.base.nat_ty;
                        let nmot = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fi, opened);
                        let z_goal = ctx.subst_fvar(opened, fi, ctx.arena.nat_lit(0u64));
                        let mut st_z = st.clone_state();
                        if let Result::Ok(z_pf) = ctx.prove_goal(&mut st_z, z_goal, 8u32) {
                            let (fk, k_t) = ctx.fresh_fvar();
                            let sk_t = ctx.arena.app(ctx.base.nat_succ, k_t);
                            let nih_ty = ctx.subst_fvar(opened, fi, k_t);
                            let (fnih, _) = ctx.fresh_fvar();
                            let s_goal = ctx.subst_fvar(opened, fi, sk_t);
                            let mut st_s = st.clone_state();
                            st_s.vars.push(VarBind { fvar: fk, term: k_t, ty: nat });
                            // If `s_goal` is `Nat.lt (Nat.succ k) len_c -> P`, introduce `h_lt` and derive `k < bound`!
                            if let TermNode::ForallE { dom: hdom, body: hbody, .. } = ctx.arena.term_node(s_goal) {
                                if ctx.arena.loose_bvar_bound(hbody) == 0u32 {
                                    let (fhlt, hlt) = ctx.fresh_fvar();
                                    ctx.assume_hyp(&mut st_s, hlt, hdom, 3u32);
                                    let lt_kb = ctx.mk_app2(ctx.base.nat_lt, k_t, bound);
                                    let lt_kb_pf = ctx.mk_app3(ctx.base.nat_lt_of_succ_lt_succ, k_t, bound, hlt);
                                    ctx.assume_hyp(&mut st_s, lt_kb_pf, lt_kb, 3u32);
                                    self.instantiate_univ_hyps_for_var(ctx, &mut st_s, k_t, nat);
                                    if let Result::Ok(sp_inner) = ctx.prove_goal(&mut st_s, hbody, 8u32) {
                                        let s_pf = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fk,
                                            ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, nih_ty, fnih,
                                                ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, hdom, fhlt, sp_inner)));
                                        let body_pf = ctx.mk_app4(ctx.base.nat_rec_0, nmot, z_pf, s_pf, i_t);
                                        return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fi, body_pf));
                                    }
                                }
                            }
                        }
                        // Strategy 2: `Decidable.byCases (i < bound)` (exact for `Nat.rec` + `snoc`!).
                        let cond = ctx.mk_app2(ctx.base.nat_lt, i_t, bound);
                        let dec = ctx.mk_app2(ctx.base.nat_dec_lt, i_t, bound);
                        let (fh1, h1) = ctx.fresh_fvar();
                        let mut st1 = st.clone_state();
                        st1.vars.push(VarBind { fvar: fi, term: i_t, ty: nat });
                        ctx.assume_hyp(&mut st1, h1, cond, 3u32);
                        self.instantiate_univ_hyps_for_var(ctx, &mut st1, i_t, nat);
                        if let Result::Ok(pf1) = ctx.prove_goal(&mut st1, opened, 8u32) {
                            let not_c = ctx.arena.app(ctx.base.not_c, cond);
                            let (fh2, h2) = ctx.fresh_fvar();
                            let mut st2 = st.clone_state();
                            st2.vars.push(VarBind { fvar: fi, term: i_t, ty: nat });
                            ctx.assume_hyp(&mut st2, h2, not_c, 3u32);
                            if let Result::Ok(pf2) = ctx.prove_goal(&mut st2, opened, 8u32) {
                                let l1 = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, cond, fh1, pf1);
                                let l2 = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, not_c, fh2, pf2);
                                let body_pf = ctx.mk_app5(ctx.base.decidable_by_cases_0, cond, opened, dec, l1, l2);
                                return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fi, body_pf));
                            }
                        }
                    }
                }
            }
        }
        ctx.prove_goal(st, goal, 8u32)
    }

    fn instantiate_univ_hyps_for_var(&mut self, ctx: &mut SpecElabCtx, st: &mut ProofState, var_t: TermId, var_ty: TermId) with Alloc + div {
        let hlen = st.hyps.len();
        for hi in 0usize..hlen {
            let hp = st.hyps[hi].prop_term;
            let hpf = st.hyps[hi].proof_term;
            if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(hp) {
                if dom == var_ty && ctx.arena.loose_bvar_bound(body) > 0u32 {
                    if let Result::Ok(inst_p) = instantiate1(&mut ctx.arena, body, var_t) {
                        let inst_pf = ctx.arena.app(hpf, var_t);
                        ctx.assume_hyp(st, inst_pf, inst_p, 3u32);
                        // If `inst_p` is `A -> B` and `A` is already in `st.hyps`, immediately fire modus ponens!
                        if let TermNode::ForallE { dom: adom, body: abody, .. } = ctx.arena.term_node(inst_p) {
                            if ctx.arena.loose_bvar_bound(abody) == 0u32 {
                                for hj in 0usize..st.hyps.len() {
                                    if st.hyps[hj].prop_term == adom || ctx.is_def_eq(st.hyps[hj].prop_term, adom) {
                                        let mp_pf = ctx.arena.app(inst_pf, st.hyps[hj].proof_term);
                                        ctx.assume_hyp(st, mp_pf, abody, 3u32);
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

    fn block_mentions_fn(&self, srcs: &[String], ast: &AstArena, bid: BlockId, full: &str, short: &str, is_method: bool, self_ty_is_rec: bool, limit: u32) -> bool
        decreases limit
    {
        if limit == 0u32 { return false; }
        let next = limit - 1u32;
        let b = (&ast.blocks.as_slice()[(bid).as_usize()]);
        for i in 0u32..b.stmts.len() {
            let st = (&ast.stmts.as_slice()[(b.stmts.at(i)).as_usize()]);
            match &st.kind {
                StmtKind::Let { init, .. } => {
                    if self.expr_mentions_fn(srcs, ast, *init, full, short, is_method, self_ty_is_rec, next) { return true; }
                }
                StmtKind::Expr { expr, .. } | StmtKind::GhostBlock(expr) | StmtKind::GhostExpr { expr, .. } => {
                    if self.expr_mentions_fn(srcs, ast, *expr, full, short, is_method, self_ty_is_rec, next) { return true; }
                }
                _ => {}
            }
        }
        if let Option::Some(tail) = b.tail {
            return self.expr_mentions_fn(srcs, ast, tail, full, short, is_method, self_ty_is_rec, next);
        }
        false
    }

    fn expr_mentions_fn(&self, srcs: &[String], ast: &AstArena, eid: ExprId, full: &str, short: &str, is_method: bool, self_ty_is_rec: bool, limit: u32) -> bool
        decreases limit
    {
        if limit == 0u32 { return false; }
        let next = limit - 1u32;
        let e = (&ast.exprs.as_slice()[(eid).as_usize()]);
        match &e.kind {
            ExprKind::Call { callee, args } => {
                if let ExprKind::Path(p) = &ast.exprs.as_slice()[(*callee).as_usize()].kind {
                    let segs = type_path_segs(srcs, p);
                    let last = if segs.is_empty() { "" } else { segs[segs.len() - 1usize].as_str() };
                    if !is_method && segs.len() == 1usize && str_eq(last, short) {
                        return true;
                    }
                    if segs.len() >= 2usize {
                        let mut q = segs[segs.len() - 2usize].clone();
                        q.push_str("::");
                        q.push_str(last);
                        if str_eq(q.as_str(), full) {
                            return true;
                        }
                    }
                }
                if self.expr_mentions_fn(srcs, ast, *callee, full, short, is_method, self_ty_is_rec, next) { return true; }
                for i in 0usize..args.len() {
                    if self.expr_mentions_fn(srcs, ast, args[i].expr, full, short, is_method, self_ty_is_rec, next) { return true; }
                }
                false
            }
            ExprKind::MethodCall { receiver, method, args, .. } => {
                let m = span_to_string(srcs, *method);
                if is_method && str_eq(m.as_str(), short) {
                    if self_ty_is_rec {
                        return true;
                    }
                    if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                        if str_eq(type_path_last(srcs, rp).as_str(), "self") {
                            return true;
                        }
                    }
                }
                if self.expr_mentions_fn(srcs, ast, *receiver, full, short, is_method, self_ty_is_rec, next) { return true; }
                for i in 0usize..args.len() {
                    if self.expr_mentions_fn(srcs, ast, args[i].expr, full, short, is_method, self_ty_is_rec, next) { return true; }
                }
                false
            }
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr_mentions_fn(srcs, ast, *lhs, full, short, is_method, self_ty_is_rec, next)
                    || self.expr_mentions_fn(srcs, ast, *rhs, full, short, is_method, self_ty_is_rec, next)
            }
            ExprKind::Unary { operand, .. } | ExprKind::Cast { expr: operand, .. } | ExprKind::Field { base: operand, .. } | ExprKind::TupleIndex { base: operand, .. } => {
                self.expr_mentions_fn(srcs, ast, *operand, full, short, is_method, self_ty_is_rec, next)
            }
            ExprKind::Block(b) => self.block_mentions_fn(srcs, ast, *b, full, short, is_method, self_ty_is_rec, next),
            ExprKind::If { cond, then_block, else_expr } => {
                if self.expr_mentions_fn(srcs, ast, *cond, full, short, is_method, self_ty_is_rec, next) { return true; }
                if self.block_mentions_fn(srcs, ast, *then_block, full, short, is_method, self_ty_is_rec, next) { return true; }
                if let Option::Some(ee) = else_expr {
                    return self.expr_mentions_fn(srcs, ast, *ee, full, short, is_method, self_ty_is_rec, next);
                }
                false
            }
            ExprKind::Match { scrutinee, arms } => {
                if self.expr_mentions_fn(srcs, ast, *scrutinee, full, short, is_method, self_ty_is_rec, next) { return true; }
                for i in 0u32..arms.len() {
                    if let MatchArm::Arm { body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
                        if self.expr_mentions_fn(srcs, ast, *be, full, short, is_method, self_ty_is_rec, next) { return true; }
                    }
                }
                false
            }
            ExprKind::Quant { body, .. } => self.block_mentions_fn(srcs, ast, *body, full, short, is_method, self_ty_is_rec, next),
            ExprKind::StructLit { fields, .. } => {
                for i in 0usize..fields.len() {
                    if let FieldInitAst::Field { value: Option::Some(ve), .. } = &fields[i] {
                        if self.expr_mentions_fn(srcs, ast, *ve, full, short, is_method, self_ty_is_rec, next) { return true; }
                    }
                }
                false
            }
            ExprKind::Tuple(args) => {
                for i in 0usize..args.len() {
                    if self.expr_mentions_fn(srcs, ast, args[i].expr, full, short, is_method, self_ty_is_rec, next) { return true; }
                }
                false
            }
            _ => false,
        }
    }

    /// Lowers a structurally recursive `open ghost fn` via higher-order `Ind.rec`, `List.rec`, or `Nat.rec`.
    fn lower_recursive_fn_body(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        full_name: &str,
        short_name: &str,
        body_id: BlockId,
        param_specs: &[(String, NameId, FVarId, TermId, TermId)],
        ret_ty: TermId,
        as_prop: bool,
    ) -> Result<TermId, SpecElabErr> with Alloc + div {
        let blk = (&ast.blocks.as_slice()[(body_id).as_usize()]);
        let tail_id = match blk.tail {
            Option::Some(t) => t,
            Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("recursive fn missing tail expr"))),
        };
        let tail_expr = (&ast.exprs.as_slice()[(tail_id).as_usize()]);

        // Case 1: `match rec_param { ... }` -> higher-order `Ind.rec`!
        if let ExprKind::Match { scrutinee, arms } = &tail_expr.kind {
            if let ExprKind::Path(sp) = &ast.exprs.as_slice()[(*scrutinee).as_usize()].kind {
                let sname = type_path_last(srcs, sp);
                let mut rec_pidx_opt: Option<usize> = Option::None;
                for i in 0usize..param_specs.len() {
                    if str_eq(param_specs[i].0.as_str(), sname.as_str()) {
                        rec_pidx_opt = Option::Some(i);
                        break;
                    }
                }
                if let Option::Some(rec_pidx) = rec_pidx_opt {
                    let scrut_ty = param_specs[rec_pidx].4;
                    let (shead, sargs) = ctx.unfold_app_head(scrut_ty);
                    if let TermNode::Const { name: ind_cic, .. } = ctx.arena.term_node(shead) {
                        if let Option::Some(ind_key) = ctx.induct_by_cic_name.get(&ind_cic.index()) {
                            let ikey = *ind_key;
                            let mut rec_name = NameId::ANONYMOUS;
                            let mut num_params: usize = 0usize;
                            let mut num_ctors: usize = 0usize;
                            if let Option::Some(im) = ctx.inducts.get(&ikey) {
                                rec_name = im.rec_name;
                                num_params = im.num_params as usize;
                                num_ctors = im.ctors.len();
                            }
                            // Higher-order motive: `λ _ : Ind => (other_params...) -> ret_ty`!
                            let mut ho_ty = ret_ty;
                            let mut oi = param_specs.len();
                            while oi > 0usize decreases oi {
                                oi -= 1usize;
                                if oi != rec_pidx {
                                    ho_ty = ctx.mk_arrow(param_specs[oi].4, ho_ty);
                                }
                            }
                            let (fm, _) = ctx.fresh_fvar();
                            let motive = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, scrut_ty, fm, ho_ty);
                            let mut rec_app = ctx.arena.const_term(rec_name, &[ctx.base.lvl_one]);
                            for pi in 0usize..num_params {
                                if pi < sargs.len() {
                                    rec_app = ctx.arena.app(rec_app, sargs[pi]);
                                }
                            }
                            rec_app = ctx.arena.app(rec_app, motive);

                            for ci in 0usize..num_ctors {
                                let mut c_short = String::new();
                                let mut c_fields = Vec::<CtorFieldMeta>::new();
                                let mut c_fnames = Vec::<String>::new();
                                if let Option::Some(im) = ctx.inducts.get(&ikey) {
                                    c_short = im.ctors[ci].short_name.clone();
                                    for fi in 0usize..im.ctors[ci].fields.len() {
                                        c_fields.push(im.ctors[ci].fields[fi].copy());
                                        c_fnames.push(im.ctors[ci].field_names[fi].clone());
                                    }
                                }
                                let (arm_expr, pat_names) = match find_ast_arm(srcs, ast, *arms, c_short.as_str()) {
                                    Option::Some(v) => v,
                                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive match in recursive fn"))),
                                };
                                // Fresh binders for constructor fields + IHs + other parameters!
                                let mut f_binds = Vec::<(NameId, FVarId, TermId, TermId, String)>::with_capacity(c_fields.len());
                                for fi in 0usize..c_fields.len() {
                                    let (fv, ft) = ctx.fresh_fvar();
                                    let vname = if fi < pat_names.len() && !str_eq(pat_names[fi].as_str(), "_") {
                                        pat_names[fi].clone()
                                    } else {
                                        c_fnames[fi].clone()
                                    };
                                    f_binds.push((c_fields[fi].name, fv, ft, c_fields[fi].ty, vname));
                                }
                                let mut ih_binds = Vec::<(FVarId, TermId)>::new();
                                let mut ih_map = Vec::<(String, TermId)>::new();
                                let mut ih_locals = Vec::<AstLocal>::new();
                                for fi in 0usize..c_fields.len() {
                                    if c_fields[fi].is_rec {
                                        let (fv_ih, ih_t) = ctx.fresh_fvar();
                                        ih_binds.push((fv_ih, ho_ty));
                                        ih_map.push((f_binds[fi].4.clone(), ih_t));
                                        ih_locals.push(AstLocal { name: String::from_str("_ind_ih"), fvar: fv_ih, term: ih_t, ty: ho_ty });
                                    }
                                }
                                let mut other_binds = Vec::<(NameId, FVarId, TermId, TermId, String)>::new();
                                let mut locs = Vec::<AstLocal>::new();
                                for ii in 0usize..ih_locals.len() {
                                    locs.push(ih_locals[ii].clone_local());
                                }
                                for fi in 0usize..f_binds.len() {
                                    locs.push(AstLocal {
                                        name: f_binds[fi].4.clone(),
                                        fvar: f_binds[fi].1,
                                        term: f_binds[fi].2,
                                        ty: f_binds[fi].3,
                                    });
                                }
                                for oi2 in 0usize..param_specs.len() {
                                    if oi2 != rec_pidx {
                                        let (fv_o, o_t) = ctx.fresh_fvar();
                                        other_binds.push((param_specs[oi2].1, fv_o, o_t, param_specs[oi2].4, param_specs[oi2].0.clone()));
                                        locs.push(AstLocal {
                                            name: param_specs[oi2].0.clone(),
                                            fvar: fv_o,
                                            term: o_t,
                                            ty: param_specs[oi2].4,
                                        });
                                    }
                                }
                                let rctx = AstRecCtx {
                                    fn_full_name: String::from_str(full_name),
                                    fn_short_name: String::from_str(short_name),
                                    rec_param_idx: rec_pidx,
                                    rec_param_name: param_specs[rec_pidx].0.clone(),
                                    ih_by_var: ih_map,
                                    list_rec: Option::None,
                                    nat_rec: Option::None,
                                    fuel_rec: Option::None,
                                };
                                let mut minor = self.lower_expr(ctx, srcs, ast, arm_expr, as_prop, Option::Some(ret_ty), &mut locs, Option::Some(&rctx), 44u32)?;
                                let mut oi3 = other_binds.len();
                                while oi3 > 0usize decreases oi3 {
                                    oi3 -= 1usize;
                                    minor = ctx.mk_lam_fv(other_binds[oi3].0, BinderInfo::Default, other_binds[oi3].3, other_binds[oi3].1, minor);
                                }
                                let mut ii = ih_binds.len();
                                while ii > 0usize decreases ii {
                                    ii -= 1usize;
                                    minor = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_binds[ii].1, ih_binds[ii].0, minor);
                                }
                                let mut fi2 = f_binds.len();
                                while fi2 > 0usize decreases fi2 {
                                    fi2 -= 1usize;
                                    minor = ctx.mk_lam_fv(f_binds[fi2].0, BinderInfo::Default, f_binds[fi2].3, f_binds[fi2].1, minor);
                                }
                                rec_app = ctx.arena.app(rec_app, minor);
                            }

                            let mut res = ctx.arena.app(rec_app, param_specs[rec_pidx].3);
                            for oi4 in 0usize..param_specs.len() {
                                if oi4 != rec_pidx {
                                    res = ctx.arena.app(res, param_specs[oi4].3);
                                }
                            }
                            return Result::Ok(res);
                        }
                    }
                }
            }
        }

        // Case 1b: `match (rec_param, other_param) { ... }` -> higher-order `Ind.rec` on `rec_param` + inner `Ind2.rec` on `other_param`!
        if let ExprKind::Match { scrutinee, arms } = &tail_expr.kind {
            if let ExprKind::Tuple(targs) = &ast.exprs.as_slice()[(*scrutinee).as_usize()].kind {
                if targs.len() == 2usize {
                    if let (ExprKind::Path(sp0), ExprKind::Path(sp1)) = (
                        &ast.exprs.as_slice()[(targs[0usize].expr).as_usize()].kind,
                        &ast.exprs.as_slice()[(targs[1usize].expr).as_usize()].kind,
                    ) {
                        let s0_name = type_path_last(srcs, sp0);
                        let s1_name = type_path_last(srcs, sp1);
                        let mut p0_opt: Option<usize> = Option::None;
                        let mut p1_opt: Option<usize> = Option::None;
                        for i in 0usize..param_specs.len() {
                            if str_eq(param_specs[i].0.as_str(), s0_name.as_str()) { p0_opt = Option::Some(i); }
                            if str_eq(param_specs[i].0.as_str(), s1_name.as_str()) { p1_opt = Option::Some(i); }
                        }
                        if let (Option::Some(p0), Option::Some(p1)) = (p0_opt, p1_opt) {
                            if p0 != p1 {
                                let ty0 = param_specs[p0].4;
                                let ty1 = param_specs[p1].4;
                                let (h0, a0) = ctx.unfold_app_head(ty0);
                                let (h1, a1) = ctx.unfold_app_head(ty1);
                                if let (TermNode::Const { name: n0, .. }, TermNode::Const { name: n1, .. }) =
                                    (ctx.arena.term_node(h0), ctx.arena.term_node(h1))
                                {
                                    if let (Option::Some(k0_r), Option::Some(k1_r)) =
                                        (ctx.induct_by_cic_name.get(&n0.index()), ctx.induct_by_cic_name.get(&n1.index()))
                                    {
                                        let k0 = *k0_r;
                                        let k1 = *k1_r;
                                        let mut r0_nm = NameId::ANONYMOUS;
                                        let mut np0: usize = 0usize;
                                        let mut nc0: usize = 0usize;
                                        if let Option::Some(im) = ctx.inducts.get(&k0) {
                                            r0_nm = im.rec_name; np0 = im.num_params as usize; nc0 = im.ctors.len();
                                        }
                                        let mut r1_nm = NameId::ANONYMOUS;
                                        let mut np1: usize = 0usize;
                                        let mut nc1: usize = 0usize;
                                        if let Option::Some(im) = ctx.inducts.get(&k1) {
                                            r1_nm = im.rec_name; np1 = im.num_params as usize; nc1 = im.ctors.len();
                                        }
                                        let mut ho_ty = ret_ty;
                                        let mut oi = param_specs.len();
                                        while oi > 0usize decreases oi {
                                            oi -= 1usize;
                                            if oi != p0 { ho_ty = ctx.mk_arrow(param_specs[oi].4, ho_ty); }
                                        }
                                        let (fm0, _) = ctx.fresh_fvar();
                                        let mot0 = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, ty0, fm0, ho_ty);
                                        let mut outer = ctx.arena.const_term(r0_nm, &[ctx.base.lvl_one]);
                                        for pi in 0usize..np0 { if pi < a0.len() { outer = ctx.arena.app(outer, a0[pi]); } }
                                        outer = ctx.arena.app(outer, mot0);

                                        for c0 in 0usize..nc0 {
                                            let mut s0 = String::new();
                                            let mut f0 = Vec::<CtorFieldMeta>::new();
                                            let mut fn0 = Vec::<String>::new();
                                            if let Option::Some(im) = ctx.inducts.get(&k0) {
                                                s0 = im.ctors[c0].short_name.clone();
                                                for fi in 0usize..im.ctors[c0].fields.len() {
                                                    f0.push(im.ctors[c0].fields[fi].copy());
                                                    fn0.push(im.ctors[c0].field_names[fi].clone());
                                                }
                                            }
                                            let mut fb0 = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(f0.len());
                                            for fi in 0usize..f0.len() {
                                                let (fv, ft) = ctx.fresh_fvar();
                                                fb0.push((f0[fi].name, fv, ft, f0[fi].ty));
                                            }
                                            let mut ih_binds = Vec::<(FVarId, TermId)>::new();
                                            let mut ih_by_fidx = Vec::<(usize, TermId)>::new();
                                            for fi in 0usize..f0.len() {
                                                if f0[fi].is_rec {
                                                    let (fih, iht) = ctx.fresh_fvar();
                                                    ih_binds.push((fih, ho_ty));
                                                    ih_by_fidx.push((fi, iht));
                                                }
                                            }
                                            let mut other_binds = Vec::<(usize, NameId, FVarId, TermId, TermId)>::new();
                                            let mut p1_term = param_specs[p1].3;
                                            for oi2 in 0usize..param_specs.len() {
                                                if oi2 != p0 {
                                                    let (fvo, ot) = ctx.fresh_fvar();
                                                    other_binds.push((oi2, param_specs[oi2].1, fvo, ot, param_specs[oi2].4));
                                                    if oi2 == p1 { p1_term = ot; }
                                                }
                                            }
                                            let (fm1, _) = ctx.fresh_fvar();
                                            let mot1 = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, ty1, fm1, ret_ty);
                                            let mut inner = ctx.arena.const_term(r1_nm, &[ctx.base.lvl_one]);
                                            for pi in 0usize..np1 { if pi < a1.len() { inner = ctx.arena.app(inner, a1[pi]); } }
                                            inner = ctx.arena.app(inner, mot1);

                                            for c1 in 0usize..nc1 {
                                                let mut s1 = String::new();
                                                let mut f1 = Vec::<CtorFieldMeta>::new();
                                                if let Option::Some(im) = ctx.inducts.get(&k1) {
                                                    s1 = im.ctors[c1].short_name.clone();
                                                    for fi in 0usize..im.ctors[c1].fields.len() { f1.push(im.ctors[c1].fields[fi].copy()); }
                                                }
                                                let (arm_e, p0_names, p1_names) = match find_ast_tuple2_arm(srcs, ast, *arms, s0.as_str(), s1.as_str()) {
                                                    Option::Some(v) => v,
                                                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive tuple match in recursive fn"))),
                                                };
                                                let mut locs = Vec::<AstLocal>::new();
                                                let mut ih_map = Vec::<(String, TermId)>::new();
                                                for fi in 0usize..fb0.len() {
                                                    let vn = if fi < p0_names.len() && !str_eq(p0_names[fi].as_str(), "_") {
                                                        p0_names[fi].clone()
                                                    } else {
                                                        fn0[fi].clone()
                                                    };
                                                    locs.push(AstLocal { name: vn.clone(), fvar: fb0[fi].1, term: fb0[fi].2, ty: fb0[fi].3 });
                                                    for k in 0usize..ih_by_fidx.len() {
                                                        if ih_by_fidx[k].0 == fi {
                                                            ih_map.push((vn.clone(), ih_by_fidx[k].1));
                                                        }
                                                    }
                                                }
                                                for oi2 in 0usize..other_binds.len() {
                                                    let idx_o = other_binds[oi2].0;
                                                    locs.push(AstLocal {
                                                        name: param_specs[idx_o].0.clone(),
                                                        fvar: other_binds[oi2].2,
                                                        term: other_binds[oi2].3,
                                                        ty: other_binds[oi2].4,
                                                    });
                                                }
                                                let mut fb1 = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(f1.len());
                                                for fi in 0usize..f1.len() {
                                                    let (fv, ft) = ctx.fresh_fvar();
                                                    fb1.push((f1[fi].name, fv, ft, f1[fi].ty));
                                                    if fi < p1_names.len() && !str_eq(p1_names[fi].as_str(), "_") {
                                                        locs.push(AstLocal { name: p1_names[fi].clone(), fvar: fv, term: ft, ty: f1[fi].ty });
                                                    }
                                                }
                                                let rctx = AstRecCtx {
                                                    fn_full_name: String::from_str(full_name),
                                                    fn_short_name: String::from_str(short_name),
                                                    rec_param_idx: p0,
                                                    rec_param_name: param_specs[p0].0.clone(),
                                                    ih_by_var: ih_map,
                                                    list_rec: Option::None,
                                                    nat_rec: Option::None,
                                                    fuel_rec: Option::None,
                                                };
                                                let mut body = self.lower_expr(ctx, srcs, ast, arm_e, as_prop, Option::Some(ret_ty), &mut locs, Option::Some(&rctx), 44u32)?;
                                                for fi in 0usize..f1.len() {
                                                    if f1[fi].is_rec {
                                                        let (fih, _) = ctx.fresh_fvar();
                                                        body = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ret_ty, fih, body);
                                                    }
                                                }
                                                let mut fi2 = fb1.len();
                                                while fi2 > 0usize decreases fi2 {
                                                    fi2 -= 1usize;
                                                    body = ctx.mk_lam_fv(fb1[fi2].0, BinderInfo::Default, fb1[fi2].3, fb1[fi2].1, body);
                                                }
                                                inner = ctx.arena.app(inner, body);
                                            }
                                            let mut m0 = ctx.arena.app(inner, p1_term);
                                            let mut oi3 = other_binds.len();
                                            while oi3 > 0usize decreases oi3 {
                                                oi3 -= 1usize;
                                                m0 = ctx.mk_lam_fv(other_binds[oi3].1, BinderInfo::Default, other_binds[oi3].4, other_binds[oi3].2, m0);
                                            }
                                            let mut ii = ih_binds.len();
                                            while ii > 0usize decreases ii {
                                                ii -= 1usize;
                                                m0 = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_binds[ii].1, ih_binds[ii].0, m0);
                                            }
                                            let mut fi2 = fb0.len();
                                            while fi2 > 0usize decreases fi2 {
                                                fi2 -= 1usize;
                                                m0 = ctx.mk_lam_fv(fb0[fi2].0, BinderInfo::Default, fb0[fi2].3, fb0[fi2].1, m0);
                                            }
                                            outer = ctx.arena.app(outer, m0);
                                        }
                                        let mut res = ctx.arena.app(outer, param_specs[p0].3);
                                        for oi4 in 0usize..param_specs.len() {
                                            if oi4 != p0 { res = ctx.arena.app(res, param_specs[oi4].3); }
                                        }
                                        return Result::Ok(res);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Case 2: General `List` structural recursion on any `List α` parameter `p`!
        let mut last_list_err: Option<SpecElabErr> = Option::None;
        for pi in 0usize..param_specs.len() {
            let (lh, la) = ctx.unfold_app_head(param_specs[pi].4);
            if lh == ctx.base.list_0 && la.len() == 1usize {
                let elem_ty = la[0usize];
                let list_ty = param_specs[pi].4;
                let ho_ty = rec_ho_ty(ctx, param_specs, ret_ty, Option::Some(pi));
                let (fm, _) = ctx.fresh_fvar();
                let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, list_ty, fm, ho_ty);
                let nil_val = ctx.arena.app(ctx.base.list_nil_0, elem_ty);
                let mut nil_locs = Vec::<AstLocal>::new();
                nil_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fm, term: nil_val, ty: list_ty });
                let nil_other = rec_push_other_params(ctx, param_specs, Option::Some(pi), &mut nil_locs);
                let nil_rctx = AstRecCtx {
                    fn_full_name: String::from_str(full_name),
                    fn_short_name: String::from_str(short_name),
                    rec_param_idx: pi,
                    rec_param_name: param_specs[pi].0.clone(),
                    ih_by_var: Vec::new(),
                    list_rec: Option::Some((param_specs[pi].0.clone(), nil_val, nil_val, elem_ty, nil_val, true)),
                    nat_rec: Option::None,
                    fuel_rec: Option::None,
                };
                match self.lower_block_expr(ctx, srcs, ast, body_id, as_prop, Option::Some(ret_ty), &mut nil_locs, Option::Some(&nil_rctx), 44u32) {
                    Result::Err(e) => {
                        last_list_err = Option::Some(e);
                    }
                    Result::Ok(nil_br_raw) => {
                        let nil_br = rec_wrap_other_lams(ctx, nil_other.as_slice(), nil_br_raw);
                        let (fh, h_t) = ctx.fresh_fvar();
                        let (ft, tl_t) = ctx.fresh_fvar();
                        let (fih, ih_t) = ctx.fresh_fvar();
                        let cons_val = ctx.mk_app3(ctx.base.list_cons_0, elem_ty, h_t, tl_t);
                        let mut cons_locs = Vec::<AstLocal>::new();
                        cons_locs.push(AstLocal { name: String::from_str("_list_h"), fvar: fh, term: h_t, ty: elem_ty });
                        cons_locs.push(AstLocal { name: String::from_str("_list_tl"), fvar: ft, term: tl_t, ty: list_ty });
                        cons_locs.push(AstLocal { name: String::from_str("_list_ih"), fvar: fih, term: ih_t, ty: ho_ty });
                        cons_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: ft, term: cons_val, ty: list_ty });
                        let cons_other = rec_push_other_params(ctx, param_specs, Option::Some(pi), &mut cons_locs);
                        let cons_rctx = AstRecCtx {
                            fn_full_name: String::from_str(full_name),
                            fn_short_name: String::from_str(short_name),
                            rec_param_idx: pi,
                            rec_param_name: param_specs[pi].0.clone(),
                            ih_by_var: Vec::new(),
                            list_rec: Option::Some((param_specs[pi].0.clone(), h_t, tl_t, elem_ty, ih_t, false)),
                            nat_rec: Option::None,
                            fuel_rec: Option::None,
                        };
                        match self.lower_block_expr(ctx, srcs, ast, body_id, as_prop, Option::Some(ret_ty), &mut cons_locs, Option::Some(&cons_rctx), 44u32) {
                            Result::Err(e) => {
                                last_list_err = Option::Some(e);
                            }
                            Result::Ok(cons_br_raw) => {
                                let mut cons_br = rec_wrap_other_lams(ctx, cons_other.as_slice(), cons_br_raw);
                                cons_br = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ho_ty, fih, cons_br);
                                cons_br = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, list_ty, ft, cons_br);
                                cons_br = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, elem_ty, fh, cons_br);
                                let res = ctx.mk_app5(ctx.base.list_rec_1_0, elem_ty, mot, nil_br, cons_br, param_specs[pi].3);
                                return Result::Ok(rec_apply_other_args(ctx, param_specs, Option::Some(pi), res));
                            }
                        }
                    }
                }
            }
        }

        // Case 3: `if k == 0 { base } else { step }` -> higher-order `Nat.rec`!
        if let ExprKind::If { cond, then_block, else_expr: Option::Some(else_eid) } = &tail_expr.kind {
            if let ExprKind::Binary { op: BinOp::Eq, lhs, rhs } = &ast.exprs.as_slice()[(*cond).as_usize()].kind {
                let rhs_is_zero = match &ast.exprs.as_slice()[(*rhs).as_usize()].kind {
                    ExprKind::Lit(LitAst::Int { neg: false, data }) => parse_int_lit_u64(srcs, *data) == 0u64,
                    _ => false,
                };
                if rhs_is_zero {
                    // Check `k == 0` where `k` is a `Nat` parameter.
                    if let ExprKind::Path(kp) = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                        let kname = type_path_last(srcs, kp);
                        for pi in 0usize..param_specs.len() {
                            if str_eq(param_specs[pi].0.as_str(), kname.as_str()) && param_specs[pi].4 == ctx.base.nat_ty {
                                let nat = ctx.base.nat_ty;
                                let ho_ty = rec_ho_ty(ctx, param_specs, ret_ty, Option::Some(pi));
                                let (fm, _) = ctx.fresh_fvar();
                                let mot = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fm, ho_ty);
                                let mut z_locs = Vec::<AstLocal>::new();
                                z_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fm, term: ctx.arena.nat_lit(0u64), ty: nat });
                                let z_other = rec_push_other_params(ctx, param_specs, Option::Some(pi), &mut z_locs);
                                let z_br_raw = self.lower_block_expr(ctx, srcs, ast, *then_block, as_prop, Option::Some(ret_ty), &mut z_locs, Option::None, 44u32)?;
                                let z_br = rec_wrap_other_lams(ctx, z_other.as_slice(), z_br_raw);
                                let (fk, k_t) = ctx.fresh_fvar();
                                let (fih, ih_t) = ctx.fresh_fvar();
                                let sk_t = ctx.arena.app(ctx.base.nat_succ, k_t);
                                let mut s_locs = Vec::<AstLocal>::new();
                                s_locs.push(AstLocal { name: String::from_str("_nat_k"), fvar: fk, term: k_t, ty: nat });
                                s_locs.push(AstLocal { name: String::from_str("_nat_ih"), fvar: fih, term: ih_t, ty: ho_ty });
                                s_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fk, term: sk_t, ty: nat });
                                let s_other = rec_push_other_params(ctx, param_specs, Option::Some(pi), &mut s_locs);
                                let rctx = AstRecCtx {
                                    fn_full_name: String::from_str(full_name),
                                    fn_short_name: String::from_str(short_name),
                                    rec_param_idx: pi,
                                    rec_param_name: param_specs[pi].0.clone(),
                                    ih_by_var: Vec::new(),
                                    list_rec: Option::None,
                                    nat_rec: Option::Some((param_specs[pi].0.clone(), k_t, ih_t, false)),
                                    fuel_rec: Option::None,
                                };
                                let s_br_raw = self.lower_expr(ctx, srcs, ast, *else_eid, as_prop, Option::Some(ret_ty), &mut s_locs, Option::Some(&rctx), 44u32)?;
                                let mut s_br = rec_wrap_other_lams(ctx, s_other.as_slice(), s_br_raw);
                                s_br = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ho_ty, fih, s_br);
                                s_br = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fk, s_br);
                                let res = ctx.mk_app4(ctx.base.nat_rec_1, mot, z_br, s_br, param_specs[pi].3);
                                return Result::Ok(rec_apply_other_args(ctx, param_specs, Option::Some(pi), res));
                            }
                        }
                    }
                }
            }
        }

        // Case 4: General well-founded / fuel-bounded `Nat.rec` recursion (`decreases <nat_param>` or multi-list `decreases a.len() + b.len()`)!
        // Computes `fuel = Nat.succ <nat_param>` (or sum of `List` lengths + 1) so every structurally decreasing call lowers to `ih a0 ... an`.
        {
            let nat = ctx.base.nat_ty;
            let mut fuel_t_opt: Option<TermId> = Option::None;
            // Prefer the last `Nat` parameter (e.g. `denote_level(nodes, id)`), else sum of all `List` parameter lengths!
            // Use `Nat.add 1 p` (not `Nat.succ p`) so symbolic `p` stays compact in WHNF while concrete `p` evaluates in O(1)!
            let mut pi = param_specs.len();
            while pi > 0usize decreases pi {
                pi -= 1usize;
                if param_specs[pi].4 == nat {
                    fuel_t_opt = Option::Some(ctx.mk_app2(ctx.base.nat_add, ctx.arena.nat_lit(1u64), param_specs[pi].3));
                    break;
                }
            }
            if fuel_t_opt.is_none() {
                let mut sum_opt: Option<TermId> = Option::None;
                for pi2 in 0usize..param_specs.len() {
                    let (lh, la) = ctx.unfold_app_head(param_specs[pi2].4);
                    if lh == ctx.base.list_0 && la.len() == 1usize {
                        ctx.ensure_list_helpers();
                        let lt = ctx.mk_app2(ctx.helpers.list_len_def, la[0usize], param_specs[pi2].3);
                        sum_opt = match sum_opt {
                            Option::None => Option::Some(lt),
                            Option::Some(prev) => Option::Some(ctx.mk_app2(ctx.base.nat_add, prev, lt)),
                        };
                    }
                }
                if let Option::Some(s) = sum_opt {
                    fuel_t_opt = Option::Some(ctx.mk_app2(ctx.base.nat_add, ctx.arena.nat_lit(1u64), s));
                }
            }
            if let Option::Some(fuel_t) = fuel_t_opt {
                if let Option::Some(def_ret) = ctx.default_val_of_ty(ret_ty, 8u32) {
                    let ho_ty = rec_ho_ty(ctx, param_specs, ret_ty, Option::None);
                    let (fm, _) = ctx.fresh_fvar();
                    let mot = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fm, ho_ty);
                    let mut z_br = def_ret;
                    let mut zi = param_specs.len();
                    while zi > 0usize decreases zi {
                        zi -= 1usize;
                        let (fz, _) = ctx.fresh_fvar();
                        z_br = ctx.mk_lam_fv(param_specs[zi].1, BinderInfo::Default, param_specs[zi].4, fz, z_br);
                    }
                    let (ffuel, fuel_fv_t) = ctx.fresh_fvar();
                    let (fih, ih_t) = ctx.fresh_fvar();
                    let mut s_locs = Vec::<AstLocal>::with_capacity(param_specs.len() + 2usize);
                    s_locs.push(AstLocal { name: String::from_str("_fuel"), fvar: ffuel, term: fuel_fv_t, ty: nat });
                    s_locs.push(AstLocal { name: String::from_str("_fuel_ih"), fvar: fih, term: ih_t, ty: ho_ty });
                    let s_params = rec_push_other_params(ctx, param_specs, Option::None, &mut s_locs);
                    let rctx = AstRecCtx {
                        fn_full_name: String::from_str(full_name),
                        fn_short_name: String::from_str(short_name),
                        rec_param_idx: 0usize,
                        rec_param_name: String::new(),
                        ih_by_var: Vec::new(),
                        list_rec: Option::None,
                        nat_rec: Option::None,
                        fuel_rec: Option::Some(ih_t),
                    };
                    if let Result::Ok(s_br_raw) = self.lower_block_expr(ctx, srcs, ast, body_id, as_prop, Option::Some(ret_ty), &mut s_locs, Option::Some(&rctx), 44u32) {
                        let mut s_br = rec_wrap_other_lams(ctx, s_params.as_slice(), s_br_raw);
                        s_br = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ho_ty, fih, s_br);
                        s_br = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, ffuel, s_br);
                        let res = ctx.mk_app4(ctx.base.nat_rec_1, mot, z_br, s_br, fuel_t);
                        return Result::Ok(rec_apply_other_args(ctx, param_specs, Option::None, res));
                    }
                }
            }
        }

        if let Option::Some(e) = last_list_err {
            return Result::Err(e);
        }
        let mut msg = String::from_str("unsupported recursion pattern in fn ");
        msg.push_str(full_name);
        Result::Err(SpecElabErr::UnsupportedExpr(msg))
    }

    // ---- Expression Lowering ------------------------------------------------------------------------

    fn infer_ast_term_ty(&mut self, ctx: &mut SpecElabCtx, t: TermId, locals: &[AstLocal]) -> TermId with Alloc + div {
        let mut vars = Vec::<VarBind>::with_capacity(locals.len());
        for i in 0usize..locals.len() {
            if locals[i].term == t {
                return locals[i].ty;
            }
            vars.push(VarBind { fvar: locals[i].fvar, term: locals[i].term, ty: locals[i].ty });
        }
        if let TermNode::Proj { struct_name, field_idx, expr } = ctx.arena.term_node(t) {
            if ctx.helpers.prod_emitted && struct_name == ctx.helpers.prod_name {
                let sty = self.infer_ast_term_ty(ctx, expr, locals);
                let (_, sa) = ctx.unfold_app_head(sty);
                if sa.len() == 2usize {
                    return if field_idx == 0u32 { sa[0usize] } else { sa[1usize] };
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
        let (head, args) = ctx.unfold_app_head(t);
        if let TermNode::Const { name, .. } = ctx.arena.term_node(head) {
            if ctx.helpers.list_helpers_emitted {
                if name == ctx.helpers.list_len_name {
                    return ctx.base.nat_ty;
                }
                if name == ctx.helpers.list_get_name && args.len() >= 1usize {
                    return args[0usize];
                }
                if (name == ctx.helpers.list_tail_name || name == ctx.helpers.list_snoc_name
                    || name == ctx.helpers.list_drop_name || name == ctx.helpers.list_take_name)
                    && args.len() >= 1usize
                {
                    return ctx.arena.app(ctx.base.list_0, args[0usize]);
                }
                if name == ctx.helpers.list_map_name && args.len() >= 2usize {
                    return ctx.arena.app(ctx.base.list_0, args[1usize]);
                }
                if name == ctx.helpers.list_foldl_name && args.len() >= 2usize {
                    return args[1usize];
                }
            }
            if head == ctx.base.list_nil_0 && args.len() >= 1usize {
                return ctx.arena.app(ctx.base.list_0, args[0usize]);
            }
            if head == ctx.base.list_cons_0 && args.len() >= 1usize {
                return ctx.arena.app(ctx.base.list_0, args[0usize]);
            }
            if head == ctx.base.list_append_0 && args.len() >= 1usize {
                return ctx.arena.app(ctx.base.list_0, args[0usize]);
            }
            if name == ctx.base.nm_ite && args.len() >= 1usize {
                return args[0usize];
            }
            if ctx.helpers.opt_emitted {
                if (name == ctx.helpers.opt_none_name || name == ctx.helpers.opt_some_name) && args.len() >= 1usize {
                    return ctx.arena.app(ctx.helpers.opt_0, args[0usize]);
                }
            }
            if ctx.helpers.prod_emitted && name == ctx.helpers.prod_mk_name && args.len() >= 2usize {
                return ctx.mk_app2(ctx.helpers.prod_0_0, args[0usize], args[1usize]);
            }
            if name == ctx.base.nm_int_of_nat || name == ctx.base.nm_int_neg_succ
                || name == ctx.base.nm_int_neg || name == ctx.base.nm_int_neg_of_nat
                || name == ctx.base.nm_int_sub_nat_nat
            {
                return ctx.base.int_ty;
            }
            if name == ctx.base.nm_int_nat_abs {
                return ctx.base.nat_ty;
            }
            if ctx.helpers.int_arith_emitted {
                if name == ctx.helpers.int_add_name || name == ctx.helpers.int_sub_name || name == ctx.helpers.int_mul_name {
                    return ctx.base.int_ty;
                }
                if name == ctx.helpers.int_le_name || name == ctx.helpers.int_lt_name {
                    return ctx.base.prop_ty;
                }
            }
        }
        // Check function application `f x` where `f : K -> Option V` (Map::lookup) or `T -> Prop` (Set::contains).
        if let TermNode::App { fun, .. } = ctx.arena.term_node(t) {
            let fty = self.infer_ast_term_ty(ctx, fun, locals);
            if let TermNode::ForallE { body, .. } = ctx.arena.term_node(fty) {
                if ctx.arena.loose_bvar_bound(body) == 0u32 {
                    return body;
                }
            }
        }
        ctx.infer_cic_ty(t, vars.as_slice())
    }

    fn lower_block_expr(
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
        let blk = (&ast.blocks.as_slice()[(bid).as_usize()]);
        let mark = locals.len();
        let mut let_binds = Vec::<(NameId, FVarId, TermId, TermId)>::new();
        for si in 0u32..blk.stmts.len() {
            let st = (&ast.stmts.as_slice()[(blk.stmts.at(si)).as_usize()]);
            if let StmtKind::Let { pat, ty, init, .. } = &st.kind {
                // Destructure tuple patterns `let (a, b, ...) = e;` (literal tuple or arbitrary tuple expr via `Prod.proj`).
                if let PatKind::Tuple(pelems) = &ast.pats.as_slice()[(*pat).as_usize()].kind {
                    if let ExprKind::Tuple(iargs) = &ast.exprs.as_slice()[(*init).as_usize()].kind {
                        if pelems.len() == iargs.len() {
                            for pi in 0usize..pelems.len() {
                                if let PatElem::Pat { pat: sub_p, .. } = &pelems[pi] {
                                    let val_t = self.lower_expr(ctx, srcs, ast, iargs[pi].expr, false, Option::None, locals, rec_ctx, next)?;
                                    let val_ty = self.infer_ast_term_ty(ctx, val_t, locals.as_slice());
                                    let pname = pat_ident_name(srcs, ast, *sub_p);
                                    let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                                    let (fv, ft) = ctx.fresh_fvar();
                                    let_binds.push((pnm, fv, val_ty, val_t));
                                    locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: val_ty });
                                }
                            }
                            continue;
                        }
                    }
                    let rhs_t = self.lower_expr(ctx, srcs, ast, *init, false, Option::None, locals, rec_ctx, next)?;
                    let rhs_ty = self.infer_ast_term_ty(ctx, rhs_t, locals.as_slice());
                    for pi in 0usize..pelems.len() {
                        if let PatElem::Pat { pat: sub_p, .. } = &pelems[pi] {
                            let c_val = unpack_prod_val_cs(ctx, rhs_t, pi, pelems.len());
                            let c_ty = unpack_prod_ty_cs(ctx, rhs_ty, pi, pelems.len());
                            let pname = pat_ident_name(srcs, ast, *sub_p); let (fv, ft) = ctx.fresh_fvar();
                            let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                            let_binds.push((pnm, fv, c_ty, c_val));
                            locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: c_ty });
                        }
                    }
                    continue;
                }
                let exp_t = match ty {
                    Option::Some(tid) => Option::Some(self.lower_type(ctx, srcs, ast, *tid, Option::None, Option::None, 24u32)?),
                    Option::None => Option::None,
                };
                let val_t = self.lower_expr(ctx, srcs, ast, *init, false, exp_t, locals, rec_ctx, next)?;
                let val_ty = match exp_t {
                    Option::Some(t) => t,
                    Option::None => self.infer_ast_term_ty(ctx, val_t, locals.as_slice()),
                };
                let pname = pat_ident_name(srcs, ast, *pat);
                let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                let (fv, ft) = ctx.fresh_fvar();
                if let TermNode::FVar(_) = ctx.arena.term_node(val_t) {
                    locals.push(AstLocal { name: pname, fvar: fv, term: val_t, ty: val_ty });
                } else {
                    let_binds.push((pnm, fv, val_ty, val_t));
                    locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: val_ty });
                }
            }
        }
        let mut res = match blk.tail {
            Option::Some(tid) => self.lower_expr(ctx, srcs, ast, tid, as_prop, expected_ty, locals, rec_ctx, next)?,
            Option::None => if as_prop { ctx.base.true_ty } else { ctx.base.unit_val },
        };
        while locals.len() > mark decreases locals.len() {
            let _ = locals.pop();
        }
        // Substitute let-bindings directly (beta-reduced) so definitional reduction & rewriting stay clean.
        let mut li = let_binds.len();
        while li > 0usize decreases li {
            li -= 1usize;
            res = ctx.subst_fvar(res, let_binds[li].1, let_binds[li].3);
        }
        Result::Ok(res)
    }

    fn lower_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("expr depth limit")));
        }
        let next = limit - 1u32;
        let e = (&ast.exprs.as_slice()[(eid).as_usize()]);
        match &e.kind {
            ExprKind::Lit(LitAst::Bool(b)) => {
                if as_prop {
                    Result::Ok(if *b { ctx.base.true_ty } else { ctx.base.false_ty })
                } else {
                    Result::Ok(if *b { ctx.base.bool_true } else { ctx.base.bool_false })
                }
            }
            ExprKind::Lit(LitAst::Int { neg, data }) => {
                let v = parse_int_lit_u64(srcs, *data);
                let n = ctx.arena.nat_lit(v);
                if !(*neg) && expected_ty == Option::Some(ctx.base.nat_ty) {
                    Result::Ok(n)
                } else if *neg || int_lit_is_signed(*data) || expected_ty == Option::Some(ctx.base.int_ty) {
                    let pos = ctx.arena.app(ctx.base.int_of_nat, n);
                    Result::Ok(if *neg { ctx.arena.app(ctx.base.int_neg, pos) } else { pos })
                } else {
                    Result::Ok(n)
                }
            }
            ExprKind::Lit(LitAst::Str(sp)) => {
                let s = unquote_str_lit(srcs, *sp);
                Result::Ok(ctx.arena.str_lit(s.as_str()))
            }
            ExprKind::Block(bid) => {
                self.lower_block_expr(ctx, srcs, ast, *bid, as_prop, expected_ty, locals, rec_ctx, next)
            }
            ExprKind::Cast { expr, target } => {
                let inner = self.lower_expr(ctx, srcs, ast, *expr, false, Option::None, locals, rec_ctx, next)?;
                let last = if target.segs.is_empty() { String::new() } else { path_seg_str(srcs, target.segs[target.segs.len() - 1usize]) };
                if str_eq(last.as_str(), "Int") || str_eq(last.as_str(), "i64") || str_eq(last.as_str(), "i32") {
                    let ity = self.infer_ast_term_ty(ctx, inner, locals.as_slice());
                    if ity == ctx.base.nat_ty {
                        return Result::Ok(ctx.arena.app(ctx.base.int_of_nat, inner));
                    }
                }
                Result::Ok(inner)
            }
            ExprKind::Path(p) => {
                self.lower_path_expr(ctx, srcs, ast, p, as_prop, expected_ty, locals)
            }
            ExprKind::Array(elems) => {
                let mut elem_ty_opt: Option<TermId> = match expected_ty {
                    Option::Some(et) => {
                        let (eh, ea) = ctx.unfold_app_head(et);
                        if eh == ctx.base.list_0 && ea.len() == 1usize { Option::Some(ea[0usize]) } else { Option::None }
                    }
                    Option::None => Option::None,
                };
                let mut vals = Vec::<TermId>::with_capacity(elems.len());
                for ei in 0usize..elems.len() {
                    let v = self.lower_expr(ctx, srcs, ast, elems[ei], false, elem_ty_opt, locals, rec_ctx, next)?;
                    if elem_ty_opt.is_none() {
                        elem_ty_opt = Option::Some(self.infer_ast_term_ty(ctx, v, locals.as_slice()));
                    }
                    vals.push(v);
                }
                let elem_ty = match elem_ty_opt { Option::Some(t) => t, Option::None => ctx.base.nat_ty };
                let mut acc = ctx.arena.app(ctx.base.list_nil_0, elem_ty);
                let mut ei = vals.len();
                while ei > 0usize decreases ei {
                    ei -= 1usize;
                    acc = ctx.mk_app3(ctx.base.list_cons_0, elem_ty, vals[ei], acc);
                }
                Result::Ok(acc)
            }
            ExprKind::Tuple(args) => {
                if args.is_empty() {
                    return Result::Ok(ctx.base.unit_val);
                }
                if args.len() == 1usize {
                    return self.lower_expr(ctx, srcs, ast, args[0usize].expr, as_prop, expected_ty, locals, rec_ctx, next);
                }
                ctx.ensure_prod_inductive();
                let mut vals = Vec::<TermId>::with_capacity(args.len());
                let mut tys = Vec::<TermId>::with_capacity(args.len());
                for i in 0usize..args.len() {
                    let v = self.lower_expr(ctx, srcs, ast, args[i].expr, false, Option::None, locals, rec_ctx, next)?;
                    let ty = self.infer_ast_term_ty(ctx, v, locals.as_slice());
                    vals.push(v);
                    tys.push(ty);
                }
                let mut acc_v = vals[vals.len() - 1usize];
                let mut acc_t = tys[tys.len() - 1usize];
                let mut i = vals.len() - 1usize;
                while i > 0usize decreases i {
                    i -= 1usize;
                    acc_v = ctx.mk_app4(ctx.helpers.prod_mk_0_0, tys[i], acc_t, vals[i], acc_v);
                    acc_t = ctx.mk_app2(ctx.helpers.prod_0_0, tys[i], acc_t);
                }
                Result::Ok(acc_v)
            }
            ExprKind::TupleIndex { base, index, .. } => {
                let bt = self.lower_expr(ctx, srcs, ast, *base, false, Option::None, locals, rec_ctx, next)?;
                let bty = self.infer_ast_term_ty(ctx, bt, locals.as_slice());
                let (bh, _) = ctx.unfold_app_head(bty);
                if let TermNode::Const { name: ind_cic, .. } = ctx.arena.term_node(bh) {
                    if let Option::Some(ikey) = ctx.induct_by_cic_name.get(&ind_cic.index()) {
                        let k = *ikey;
                        if let Option::Some(im) = ctx.inducts.get(&k) {
                            if im.is_struct && im.ctors.len() == 1usize && (*index as usize) < im.ctors[0usize].fields.len() {
                                let proj = ctx.arena.proj(ind_cic, *index, bt);
                                if as_prop && im.ctors[0usize].fields[*index as usize].ty == ctx.base.bool_ty {
                                    return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, proj, ctx.base.bool_true));
                                }
                                return Result::Ok(proj);
                            }
                        }
                    }
                }
                ctx.ensure_prod_inductive();
                let mut cur = bt;
                let mut rem = *index;
                while rem > 0u32 decreases rem {
                    cur = ctx.arena.proj(ctx.helpers.prod_name, 1u32, cur);
                    rem -= 1u32;
                }
                let cur_ty = self.infer_ast_term_ty(ctx, cur, locals.as_slice());
                let (ch, _) = ctx.unfold_app_head(cur_ty);
                if let TermNode::Const { name, .. } = ctx.arena.term_node(ch) {
                    if name == ctx.helpers.prod_name {
                        cur = ctx.arena.proj(ctx.helpers.prod_name, 0u32, cur);
                    }
                }
                Result::Ok(cur)
            }
            ExprKind::Field { base, member, .. } => {
                let bt = self.lower_expr(ctx, srcs, ast, *base, false, Option::None, locals, rec_ctx, next)?;
                let bty = self.infer_ast_term_ty(ctx, bt, locals.as_slice());
                let fname = span_to_string(srcs, *member);
                let (bh, _) = ctx.unfold_app_head(bty);
                if let TermNode::Const { name: ind_cic, .. } = ctx.arena.term_node(bh) {
                    if let Option::Some(ikey) = ctx.induct_by_cic_name.get(&ind_cic.index()) {
                        let k = *ikey;
                        if let Option::Some(im) = ctx.inducts.get(&k) {
                            if im.is_struct && im.ctors.len() == 1usize {
                                for fi in 0usize..im.ctors[0usize].field_names.len() {
                                    if str_eq(im.ctors[0usize].field_names[fi].as_str(), fname.as_str()) {
                                        let proj = ctx.arena.proj(ind_cic, u32::truncate(fi), bt);
                                        if as_prop && im.ctors[0usize].fields[fi].ty == ctx.base.bool_ty {
                                            return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, proj, ctx.base.bool_true));
                                        }
                                        return Result::Ok(proj);
                                    }
                                }
                            }
                        }
                    }
                }
                let mut msg = String::from_str("unknown struct field: ");
                msg.push_str(fname.as_str());
                Result::Err(SpecElabErr::UnsupportedExpr(msg))
            }
            ExprKind::StructLit { path, fields, base } => {
                let segs = type_path_segs(srcs, path);
                let tname = if segs.is_empty() { String::new() } else { segs[segs.len() - 1usize].clone() };
                let prev_s = if segs.len() >= 2usize { segs[segs.len() - 2usize].clone() } else { String::new() };
                let (tidx, vname_opt): (usize, Option<String>) = match self.type_by_name.get(&tname) {
                    Option::Some(i) => (*i, Option::None),
                    Option::None => match self.type_by_name.get(&prev_s) {
                        Option::Some(i) => (*i, Option::Some(tname.clone())),
                        Option::None => {
                            let mut msg = String::from_str("unknown struct literal: ");
                            msg.push_str(tname.as_str());
                            return Result::Err(SpecElabErr::UnsupportedExpr(msg));
                        }
                    },
                };
                let ind_nm = self.elaborate_type_idx(ctx, srcs, ast, tidx)?;
                let ikey = self.types[tidx].key_id;
                let base_t_opt = match base {
                    Option::Some(be) => Option::Some(self.lower_expr(ctx, srcs, ast, *be, false, Option::None, locals, rec_ctx, next)?),
                    Option::None => Option::None,
                };
                let mut ctor_nm = NameId::ANONYMOUS;
                let mut fnames = Vec::<String>::new();
                let mut ftys = Vec::<TermId>::new();
                if let Option::Some(im) = ctx.inducts.get(&ikey) {
                    let mut cidx_opt: Option<usize> = Option::None;
                    match &vname_opt {
                        Option::None => if im.ctors.len() == 1usize { cidx_opt = Option::Some(0usize); },
                        Option::Some(vn) => {
                            for ci in 0usize..im.ctors.len() {
                                if str_eq(im.ctors[ci].short_name.as_str(), vn.as_str()) {
                                    cidx_opt = Option::Some(ci);
                                    break;
                                }
                            }
                        }
                    }
                    if let Option::Some(ci) = cidx_opt {
                        ctor_nm = im.ctors[ci].cic_name;
                        for fi in 0usize..im.ctors[ci].fields.len() {
                            fnames.push(im.ctors[ci].field_names[fi].clone());
                            ftys.push(im.ctors[ci].fields[fi].ty);
                        }
                    }
                }
                let mut cur = ctx.arena.const_term(ctor_nm, &[]);
                for fi in 0usize..fnames.len() {
                    let mut val_opt: Option<TermId> = Option::None;
                    for si in 0usize..fields.len() {
                        if let FieldInitAst::Field { name, value, .. } = &fields[si] {
                            let sn = span_to_string(srcs, *name);
                            if str_eq(sn.as_str(), fnames[fi].as_str()) {
                                let v = match value {
                                    Option::Some(ve) => self.lower_expr(ctx, srcs, ast, *ve, false, Option::Some(ftys[fi]), locals, rec_ctx, next)?,
                                    Option::None => {
                                        let mut found: Option<TermId> = Option::None;
                                        let mut li = locals.len();
                                        while li > 0usize decreases li {
                                            li -= 1usize;
                                            if str_eq(locals[li].name.as_str(), sn.as_str()) {
                                                found = Option::Some(locals[li].term);
                                                break;
                                            }
                                        }
                                        match found {
                                            Option::Some(t) => t,
                                            Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing shorthand field local"))),
                                        }
                                    }
                                };
                                val_opt = Option::Some(v);
                                break;
                            }
                        }
                    }
                    let fv_t = match val_opt {
                        Option::Some(v) => v,
                        Option::None => match base_t_opt {
                            Option::Some(bt) => ctx.arena.proj(ind_nm, u32::truncate(fi), bt),
                            Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing field in struct literal"))),
                        },
                    };
                    cur = ctx.arena.app(cur, fv_t);
                }
                Result::Ok(cur)
            }
            ExprKind::Unary { op, operand } => {
                match *op {
                    UnOp::Ref | UnOp::Deref => {
                        self.lower_expr(ctx, srcs, ast, *operand, as_prop, expected_ty, locals, rec_ctx, next)
                    }
                    UnOp::RefMut => {
                        Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("mut ref in spec expr")))
                    }
                    UnOp::Not => {
                        if as_prop {
                            let p = self.lower_expr(ctx, srcs, ast, *operand, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                            Result::Ok(ctx.arena.app(ctx.base.not_c, p))
                        } else {
                            let b = self.lower_expr(ctx, srcs, ast, *operand, false, Option::Some(ctx.base.bool_ty), locals, rec_ctx, next)?;
                            Result::Ok(ctx.arena.app(ctx.base.bool_not, b))
                        }
                    }
                    UnOp::Neg => {
                        let v = self.lower_expr(ctx, srcs, ast, *operand, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, next)?;
                        Result::Ok(ctx.arena.app(ctx.base.int_neg, v))
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                self.lower_binary_expr(ctx, srcs, ast, *op, *lhs, *rhs, as_prop, expected_ty, locals, rec_ctx, next)
            }
            ExprKind::If { cond, then_block, else_expr } => {
                // Short-circuit `p.len() == 0` inside `List.rec` nil/cons branches so dead recursive branches are not lowered!
                if let Option::Some(rc) = rec_ctx {
                    if let Option::Some((lname, _, _, _, _, is_nil)) = &rc.list_rec {
                        if let ExprKind::Binary { op: BinOp::Eq, lhs, rhs } = &ast.exprs.as_slice()[(*cond).as_usize()].kind {
                            let rhs_z = match &ast.exprs.as_slice()[(*rhs).as_usize()].kind {
                                ExprKind::Lit(LitAst::Int { neg: false, data }) => parse_int_lit_u64(srcs, *data) == 0u64,
                                _ => false,
                            };
                            if rhs_z {
                                if let ExprKind::MethodCall { receiver, method, args, .. } = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                                    if str_eq(span_to_string(srcs, *method).as_str(), "len") && args.is_empty() {
                                        if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                                            if str_eq(type_path_last(srcs, rp).as_str(), lname.as_str()) {
                                                if *is_nil {
                                                    return self.lower_block_expr(ctx, srcs, ast, *then_block, as_prop, expected_ty, locals, rec_ctx, next);
                                                } else if let Option::Some(ee) = else_expr {
                                                    return self.lower_expr(ctx, srcs, ast, *ee, as_prop, expected_ty, locals, rec_ctx, next);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let c_prop = self.lower_expr(ctx, srcs, ast, *cond, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                let t_val = self.lower_block_expr(ctx, srcs, ast, *then_block, as_prop, expected_ty, locals, rec_ctx, next)?;
                let e_val = match else_expr {
                    Option::Some(ee) => self.lower_expr(ctx, srcs, ast, *ee, as_prop, expected_ty, locals, rec_ctx, next)?,
                    Option::None => if as_prop { ctx.base.true_ty } else { ctx.base.unit_val },
                };
                if as_prop {
                    let not_c = ctx.arena.app(ctx.base.not_c, c_prop);
                    let br_t = ctx.mk_arrow(c_prop, t_val);
                    let br_e = ctx.mk_arrow(not_c, e_val);
                    return Result::Ok(ctx.mk_app2(ctx.base.and_c, br_t, br_e));
                }
                let res_ty = match expected_ty {
                    Option::Some(t) => t,
                    Option::None => self.infer_ast_term_ty(ctx, t_val, locals.as_slice()),
                };
                let dec = match ctx.build_decidable(c_prop, 12u32) {
                    Option::Some(d) => d,
                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-decidable condition in value `if`"))),
                };
                Result::Ok(ctx.mk_app5(ctx.base.ite_1, res_ty, c_prop, dec, t_val, e_val))
            }
            ExprKind::Quant { is_forall, binders, body } => {
                self.lower_quant_expr(ctx, srcs, ast, *is_forall, binders.as_slice(), *body, locals, rec_ctx, next)
            }
            ExprKind::Call { callee, args } => {
                self.lower_call_expr(ctx, srcs, ast, *callee, args.as_slice(), as_prop, expected_ty, locals, rec_ctx, next)
            }
            ExprKind::MethodCall { receiver, method, args, .. } => {
                self.lower_method_call_expr(ctx, srcs, ast, *receiver, *method, args.as_slice(), as_prop, expected_ty, locals, rec_ctx, next)
            }
            ExprKind::Match { scrutinee, arms } => {
                self.lower_match_expr(ctx, srcs, ast, *scrutinee, *arms, as_prop, expected_ty, locals, rec_ctx, next)
            }
            ExprKind::Index { base, index } => {
                let bt = self.lower_expr(ctx, srcs, ast, *base, false, Option::None, locals, rec_ctx, next)?;
                let (bh, ba) = ctx.unfold_app_head(self.infer_ast_term_ty(ctx, bt, locals.as_slice()));
                if bh == ctx.base.list_0 && ba.len() == 1usize {
                    let elem_ty = ba[0usize]; ctx.ensure_list_helpers();
                    let idx_t = self.lower_expr(ctx, srcs, ast, *index, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                    let def_e = match ctx.default_val_of_ty(elem_ty, 8u32) { Option::Some(d) => d, Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("index default"))) };
                    let res = ctx.mk_app4(ctx.helpers.list_get_def, elem_ty, bt, idx_t, def_e);
                    return Result::Ok(if as_prop && elem_ty == ctx.base.bool_ty { ctx.mk_eq(ctx.base.bool_ty, res, ctx.base.bool_true) } else { res });
                }
                Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("index base")))
            }
            ExprKind::Closure { params, body, .. } => {
                let mut p_binds = Vec::<(NameId, FVarId, TermId)>::with_capacity(params.len());
                let mark = locals.len();
                let mut cur_exp = expected_ty;
                for pi in 0usize..params.len() {
                    let pname = pat_ident_name(srcs, ast, params[pi].pat);
                    let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                    let (exp_dom, next_exp) = match cur_exp {
                        Option::Some(et) => match ctx.arena.term_node(et) {
                            TermNode::ForallE { dom, body: cod, .. } => {
                                if ctx.arena.loose_bvar_bound(cod) == 0u32 {
                                    (Option::Some(dom), Option::Some(cod))
                                } else {
                                    (Option::Some(dom), Option::None)
                                }
                            }
                            _ => (Option::None, Option::None),
                        },
                        Option::None => (Option::None, Option::None),
                    };
                    cur_exp = next_exp;
                    let pty = match params[pi].ty {
                        Option::Some(tid) => self.lower_type(ctx, srcs, ast, tid, Option::None, Option::None, 24u32)?,
                        Option::None => match exp_dom {
                            Option::Some(d) => d,
                            Option::None => ctx.base.nat_ty,
                        },
                    };
                    let (fv, ft) = ctx.fresh_fvar();
                    p_binds.push((pnm, fv, pty));
                    locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: pty });
                }
                let mut b_t = match body {
                    ClosureBody::Expr(be) => self.lower_expr(ctx, srcs, ast, *be, false, cur_exp, locals, rec_ctx, next)?,
                    ClosureBody::TypedBlock { body: bid, .. } => {
                        self.lower_block_expr(ctx, srcs, ast, *bid, false, cur_exp, locals, rec_ctx, next)?
                    }
                    _ => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported closure body"))),
                };
                while locals.len() > mark decreases locals.len() {
                    let _ = locals.pop();
                }
                let mut pi = p_binds.len();
                while pi > 0usize decreases pi {
                    pi -= 1usize;
                    b_t = ctx.mk_lam_fv(p_binds[pi].0, BinderInfo::Default, p_binds[pi].2, p_binds[pi].1, b_t);
                }
                Result::Ok(b_t)
            }
            _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported AST expression form"))),
        }
    }

    fn lower_path_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        p: &TypePathAst,
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &[AstLocal],
    ) -> Result<TermId, SpecElabErr> with Alloc + div {
        let segs = type_path_segs(srcs, p);
        if segs.is_empty() {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("empty path")));
        }
        if segs.len() == 1usize {
            let name = segs[0usize].as_str();
            let mut i = locals.len();
            while i > 0usize decreases i {
                i -= 1usize;
                if str_eq(locals[i].name.as_str(), name) {
                    let t = locals[i].term;
                    if as_prop && locals[i].ty == ctx.base.bool_ty {
                        return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true));
                    }
                    return Result::Ok(t);
                }
            }
            if let Option::Some(fidx) = self.fn_by_full.get(&segs[0usize]) {
                let fidx_v = *fidx;
                let nm = self.elaborate_fn_idx(ctx, srcs, ast, fidx_v)?;
                let t = ctx.arena.const_term(nm, &[]);
                if as_prop {
                    if let Option::Some(rty) = ctx.def_ret_by_cic.get(&nm.index()) {
                        if *rty == ctx.base.bool_ty {
                            return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, t, ctx.base.bool_true));
                        }
                    }
                }
                return Result::Ok(t);
            }
            if let Option::Some(tidx) = self.type_by_name.get(&segs[0usize]) {
                let tidx_v = *tidx;
                if self.types[tidx_v].is_struct {
                    let _ = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
                    let ikey = self.types[tidx_v].key_id;
                    if let Option::Some(im) = ctx.inducts.get(&ikey) {
                        if im.ctors.len() == 1usize && im.ctors[0usize].fields.is_empty() {
                            return Result::Ok(ctx.arena.const_term(im.ctors[0usize].cic_name, &[]));
                        }
                    }
                }
            }
        }
        // Two-or-more segment path: `Type::Variant` or `Option::None` or `Ordering::Less`!
        let last = segs[segs.len() - 1usize].as_str();
        let prev = if segs.len() >= 2usize { segs[segs.len() - 2usize].as_str() } else { "" };
        if str_eq(prev, "Option") && str_eq(last, "None") {
            ctx.ensure_option_inductive();
            let elem_ty = match expected_ty {
                Option::Some(et) => {
                    let (eh, ea) = ctx.unfold_app_head(et);
                    if eh == ctx.helpers.opt_0 && ea.len() == 1usize { ea[0usize] } else { ctx.base.nat_ty }
                }
                Option::None => ctx.base.nat_ty,
            };
            return Result::Ok(ctx.arena.app(ctx.helpers.opt_none_0, elem_ty));
        }
        if str_eq(prev, "Ordering") {
            let ord_cic = ctx.ensure_ordering_inductive();
            if str_eq(last, "Less") { return Result::Ok(ctx.arena.const_term(ctx.arena.name_str(ord_cic, "Less"), &[])); }
            if str_eq(last, "Equal") { return Result::Ok(ctx.arena.const_term(ctx.arena.name_str(ord_cic, "Equal"), &[])); }
            if str_eq(last, "Greater") { return Result::Ok(ctx.arena.const_term(ctx.arena.name_str(ord_cic, "Greater"), &[])); }
        }
        if str_eq(prev, "u8") && str_eq(last, "MAX") {
            return Result::Ok(ctx.arena.nat_lit(255u64));
        }
        if str_eq(prev, "u16") && str_eq(last, "MAX") {
            return Result::Ok(ctx.arena.nat_lit(65535u64));
        }
        if str_eq(prev, "u32") && str_eq(last, "MAX") {
            return Result::Ok(ctx.arena.nat_lit(4294967295u64));
        }
        if (str_eq(prev, "u64") || str_eq(prev, "usize")) && str_eq(last, "MAX") {
            return Result::Ok(ctx.arena.nat_lit(18446744073709551615u64));
        }
        let prev_s = String::from_str(prev);
        if let Option::Some(tidx) = self.type_by_name.get(&prev_s) {
            let tidx_v = *tidx;
            let _ = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
            let ikey = self.types[tidx_v].key_id;
            if let Option::Some(im) = ctx.inducts.get(&ikey) {
                for ci in 0usize..im.ctors.len() {
                    if str_eq(im.ctors[ci].short_name.as_str(), last) {
                        return Result::Ok(ctx.arena.const_term(im.ctors[ci].cic_name, &[]));
                    }
                }
            }
        }
        // Check `SelfTy::const_or_fn`.
        let mut full = String::from_str(prev);
        full.push_str("::");
        full.push_str(last);
        if let Option::Some(fidx) = self.fn_by_full.get(&full) {
            let fidx_v = *fidx;
            let nm = self.elaborate_fn_idx(ctx, srcs, ast, fidx_v)?;
            return Result::Ok(ctx.arena.const_term(nm, &[]));
        }
        if let Option::Some(fidx) = self.fn_by_full.get(&String::from_str(last)) {
            let fidx_v = *fidx;
            let nm = self.elaborate_fn_idx(ctx, srcs, ast, fidx_v)?;
            return Result::Ok(ctx.arena.const_term(nm, &[]));
        }
        let mut msg = String::from_str("unresolved path: ");
        msg.push_str(full.as_str());
        Result::Err(SpecElabErr::UnsupportedExpr(msg))
    }

    fn lower_binary_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        op: BinOp,
        lhs_id: ExprId,
        rhs_id: ExprId,
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("binary depth limit")));
        }
        let next = limit - 1u32;
        match op {
            BinOp::Implies => {
                let a = self.lower_expr(ctx, srcs, ast, lhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                let b = self.lower_expr(ctx, srcs, ast, rhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                Result::Ok(ctx.mk_arrow(a, b))
            }
            BinOp::Iff => {
                let a = self.lower_expr(ctx, srcs, ast, lhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                let b = self.lower_expr(ctx, srcs, ast, rhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                Result::Ok(ctx.mk_app2(ctx.base.iff_c, a, b))
            }
            BinOp::And => {
                if as_prop {
                    let a = self.lower_expr(ctx, srcs, ast, lhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                    let b = self.lower_expr(ctx, srcs, ast, rhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                    Result::Ok(ctx.mk_app2(ctx.base.and_c, a, b))
                } else {
                    let a = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::Some(ctx.base.bool_ty), locals, rec_ctx, next)?;
                    let b = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(ctx.base.bool_ty), locals, rec_ctx, next)?;
                    Result::Ok(ctx.mk_app2(ctx.base.bool_and, a, b))
                }
            }
            BinOp::Or => {
                if as_prop {
                    let a = self.lower_expr(ctx, srcs, ast, lhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                    let b = self.lower_expr(ctx, srcs, ast, rhs_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                    Result::Ok(ctx.mk_app2(ctx.base.or_c, a, b))
                } else {
                    let a = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::Some(ctx.base.bool_ty), locals, rec_ctx, next)?;
                    let b = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(ctx.base.bool_ty), locals, rec_ctx, next)?;
                    Result::Ok(ctx.mk_app2(ctx.base.bool_or, a, b))
                }
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::None, locals, rec_ctx, next)?;
                let lty = self.infer_ast_term_ty(ctx, lt, locals.as_slice());
                let rt = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(lty), locals, rec_ctx, next)?;
                let eq_p = ctx.mk_eq(lty, lt, rt);
                if op == BinOp::Eq {
                    if as_prop {
                        Result::Ok(eq_p)
                    } else if lty == ctx.base.nat_ty {
                        Result::Ok(ctx.mk_app2(ctx.base.nat_beq, lt, rt))
                    } else if let Option::Some(dec) = ctx.build_decidable(eq_p, 8u32) {
                        Result::Ok(ctx.mk_app2(ctx.base.decidable_decide, eq_p, dec))
                    } else {
                        Result::Ok(eq_p)
                    }
                } else {
                    let ne_p = ctx.arena.app(ctx.base.not_c, eq_p);
                    if as_prop {
                        Result::Ok(ne_p)
                    } else if lty == ctx.base.nat_ty {
                        Result::Ok(ctx.arena.app(ctx.base.bool_not, ctx.mk_app2(ctx.base.nat_beq, lt, rt)))
                    } else if let Option::Some(dec) = ctx.build_decidable(ne_p, 8u32) {
                        Result::Ok(ctx.mk_app2(ctx.base.decidable_decide, ne_p, dec))
                    } else {
                        Result::Ok(ne_p)
                    }
                }
            }
            BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt => {
                let lt0 = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::None, locals, rec_ctx, next)?;
                let lty0 = self.infer_ast_term_ty(ctx, lt0, locals.as_slice());
                let rt0 = self.lower_expr(ctx, srcs, ast, rhs_id, false, if lty0 == ctx.base.int_ty { Option::Some(ctx.base.int_ty) } else { Option::None }, locals, rec_ctx, next)?;
                let rty0 = self.infer_ast_term_ty(ctx, rt0, locals.as_slice());
                if lty0 == ctx.base.int_ty || rty0 == ctx.base.int_ty {
                    ctx.ensure_int_arith_helpers();
                    let lt = if lty0 == ctx.base.int_ty { lt0 } else { self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, next)? };
                    let rt = if rty0 == ctx.base.int_ty { rt0 } else { self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, next)? };
                    return match op {
                        BinOp::Le => Result::Ok(ctx.mk_app2(ctx.helpers.int_le_def, lt, rt)),
                        BinOp::Lt => Result::Ok(ctx.mk_app2(ctx.helpers.int_lt_def, lt, rt)),
                        BinOp::Ge => Result::Ok(ctx.mk_app2(ctx.helpers.int_le_def, rt, lt)),
                        BinOp::Gt => Result::Ok(ctx.mk_app2(ctx.helpers.int_lt_def, rt, lt)),
                        _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
                    };
                }
                let lt = lt0;
                let rt = rt0;
                if as_prop {
                    match op {
                        BinOp::Le => Result::Ok(ctx.mk_app2(ctx.base.nat_le, lt, rt)),
                        BinOp::Lt => Result::Ok(ctx.mk_app2(ctx.base.nat_lt, lt, rt)),
                        BinOp::Ge => Result::Ok(ctx.mk_app2(ctx.base.nat_le, rt, lt)),
                        BinOp::Gt => Result::Ok(ctx.mk_app2(ctx.base.nat_lt, rt, lt)),
                        _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
                    }
                } else {
                    match op {
                        BinOp::Le => Result::Ok(ctx.mk_app2(ctx.base.nat_ble, lt, rt)),
                        BinOp::Ge => Result::Ok(ctx.mk_app2(ctx.base.nat_ble, rt, lt)),
                        BinOp::Lt => Result::Ok(ctx.mk_app2(ctx.base.nat_ble, ctx.arena.app(ctx.base.nat_succ, lt), rt)),
                        BinOp::Gt => Result::Ok(ctx.mk_app2(ctx.base.nat_ble, ctx.arena.app(ctx.base.nat_succ, rt), lt)),
                        _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
                    }
                }
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                // Fast check for `k - 1` inside `Nat.rec`!
                if op == BinOp::Sub {
                    if let Option::Some(rc) = rec_ctx {
                        if let Option::Some((kname, pred_t, _, _)) = &rc.nat_rec {
                            if let ExprKind::Path(lp) = &ast.exprs.as_slice()[(lhs_id).as_usize()].kind {
                                let ln = type_path_last(srcs, lp);
                                if str_eq(ln.as_str(), kname.as_str()) {
                                    if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(rhs_id).as_usize()].kind {
                                        if parse_int_lit_u64(srcs, *data) == 1u64 {
                                            return Result::Ok(*pred_t);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let lt0 = self.lower_expr(ctx, srcs, ast, lhs_id, false, expected_ty, locals, rec_ctx, next)?;
                let lty0 = self.infer_ast_term_ty(ctx, lt0, locals.as_slice());
                let rt0 = self.lower_expr(ctx, srcs, ast, rhs_id, false, if lty0 == ctx.base.int_ty { Option::Some(ctx.base.int_ty) } else { expected_ty }, locals, rec_ctx, next)?;
                let rty0 = self.infer_ast_term_ty(ctx, rt0, locals.as_slice());
                if (op == BinOp::Add || op == BinOp::Sub || op == BinOp::Mul) && (lty0 == ctx.base.int_ty || rty0 == ctx.base.int_ty) {
                    ctx.ensure_int_arith_helpers();
                    let lt = if lty0 == ctx.base.int_ty { lt0 } else { self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, next)? };
                    let rt = if rty0 == ctx.base.int_ty { rt0 } else { self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, next)? };
                    return match op {
                        BinOp::Add => Result::Ok(ctx.mk_app2(ctx.helpers.int_add_def, lt, rt)),
                        BinOp::Sub => Result::Ok(ctx.mk_app2(ctx.helpers.int_sub_def, lt, rt)),
                        BinOp::Mul => Result::Ok(ctx.mk_app2(ctx.helpers.int_mul_def, lt, rt)),
                        _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
                    };
                }
                let lt = lt0;
                let rt = rt0;
                match op {
                    BinOp::Add => Result::Ok(ctx.mk_app2(ctx.base.nat_add, lt, rt)),
                    BinOp::Sub => Result::Ok(ctx.mk_app2(ctx.base.nat_sub, lt, rt)),
                    BinOp::Mul => Result::Ok(ctx.mk_app2(ctx.base.nat_mul, lt, rt)),
                    BinOp::Div => Result::Ok(ctx.mk_app2(ctx.base.nat_div, lt, rt)),
                    BinOp::Rem => Result::Ok(ctx.mk_app2(ctx.base.nat_mod, lt, rt)),
                    _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
                }
            }
            BinOp::Shr | BinOp::Shl | BinOp::BitAnd => {
                let lt = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let rt = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let rlit = ctx.try_nat_lit(ctx.reduce_whnf(rt, 8u32));
                if op == BinOp::BitAnd {
                    if let Option::Some(m) = rlit { if m < 18446744073709551615u64 && ((m + 1u64) & m) == 0u64 { return Result::Ok(ctx.mk_app2(ctx.base.nat_mod, lt, ctx.arena.nat_lit(m + 1u64))); } }
                    return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("BitAnd mask")));
                }
                let p2 = match rlit { Option::Some(k) if k <= 63u64 => ctx.arena.nat_lit(1u64 << u32::truncate(k)), _ => ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), rt) };
                Result::Ok(ctx.mk_app2(if op == BinOp::Shr { ctx.base.nat_div } else { ctx.base.nat_mul }, lt, p2))
            }
            BinOp::Append => {
                let lt = self.lower_expr(ctx, srcs, ast, lhs_id, false, expected_ty, locals, rec_ctx, next)?;
                let lty = self.infer_ast_term_ty(ctx, lt, locals.as_slice());
                let rt = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(lty), locals, rec_ctx, next)?;
                let (_, la) = ctx.unfold_app_head(lty);
                let elem_ty = if la.len() == 1usize { la[0usize] } else { ctx.base.nat_ty };
                Result::Ok(ctx.mk_app3(ctx.base.list_append_0, elem_ty, lt, rt))
            }
            _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
        }
    }

    fn lower_quant_expr(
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
        let mut qbinds = Vec::<(NameId, FVarId, TermId, Option<TermId>)>::with_capacity(binders.len());
        for bi in 0usize..binders.len() {
            match &binders[bi] {
                QuantBinder::Typed { pat, ty, .. } => {
                    let pname = pat_ident_name(srcs, ast, *pat);
                    let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                    let pty = self.lower_type(ctx, srcs, ast, *ty, Option::None, Option::None, 24u32)?;
                    let (fv, ft) = ctx.fresh_fvar();
                    qbinds.push((pnm, fv, pty, Option::None));
                    locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: pty });
                }
                QuantBinder::Bounded { pat, domain, .. } => {
                    let pname = pat_ident_name(srcs, ast, *pat);
                    let pnm = ctx.arena.intern_name(&Name::str1(pname.as_str()));
                    let (fv, ft) = ctx.fresh_fvar();
                    let guard_opt = match &ast.exprs.as_slice()[(*domain).as_usize()].kind {
                        ExprKind::Range { lo, hi, inclusive } => {
                            let mut g_parts = Vec::<TermId>::new();
                            if let Option::Some(le) = lo {
                                let lo_t = self.lower_expr(ctx, srcs, ast, *le, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                                if lo_t != ctx.arena.nat_lit(0u64) {
                                    g_parts.push(ctx.mk_app2(ctx.base.nat_le, lo_t, ft));
                                }
                            }
                            if let Option::Some(he) = hi {
                                let hi_t = self.lower_expr(ctx, srcs, ast, *he, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                                if *inclusive {
                                    g_parts.push(ctx.mk_app2(ctx.base.nat_le, ft, hi_t));
                                } else {
                                    g_parts.push(ctx.mk_app2(ctx.base.nat_lt, ft, hi_t));
                                }
                            }
                            if g_parts.is_empty() {
                                Option::None
                            } else if g_parts.len() == 1usize {
                                Option::Some(g_parts[0usize])
                            } else {
                                Option::Some(ctx.mk_app2(ctx.base.and_c, g_parts[0usize], g_parts[1usize]))
                            }
                        }
                        _ => Option::None,
                    };
                    qbinds.push((pnm, fv, ctx.base.nat_ty, guard_opt));
                    locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: ctx.base.nat_ty });
                }
            }
        }
        let mut acc = self.lower_block_expr(ctx, srcs, ast, body_bid, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
        while locals.len() > mark decreases locals.len() {
            let _ = locals.pop();
        }
        let mut bi = qbinds.len();
        while bi > 0usize decreases bi {
            bi -= 1usize;
            if is_forall {
                if let Option::Some(g) = qbinds[bi].3 {
                    acc = ctx.mk_arrow(g, acc);
                }
                acc = ctx.mk_forall_fv(qbinds[bi].0, BinderInfo::Default, qbinds[bi].2, qbinds[bi].1, acc);
            } else {
                if let Option::Some(g) = qbinds[bi].3 {
                    acc = ctx.mk_app2(ctx.base.and_c, g, acc);
                }
                let pred = ctx.mk_lam_fv(qbinds[bi].0, BinderInfo::Default, qbinds[bi].2, qbinds[bi].1, acc);
                acc = ctx.mk_app2(ctx.base.exists_1, qbinds[bi].2, pred);
            }
        }
        Result::Ok(acc)
    }

    fn lower_call_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        callee_id: ExprId,
        args: &[ArgAst],
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("call depth limit")));
        }
        let next = limit - 1u32;

        if let ExprKind::Path(p) = &ast.exprs.as_slice()[(callee_id).as_usize()].kind {
            let segs = type_path_segs(srcs, p);
            let last = if segs.is_empty() { "" } else { segs[segs.len() - 1usize].as_str() };
            let prev = if segs.len() >= 2usize { segs[segs.len() - 2usize].as_str() } else { "" };

            // 1. Check recursive self-call inside `rec_ctx`!
            if let Option::Some(rc) = rec_ctx {
                let matches_rec = str_eq(last, rc.fn_short_name.as_str())
                    || (segs.len() >= 2usize && {
                        let mut full = String::from_str(prev);
                        full.push_str("::");
                        full.push_str(last);
                        str_eq(full.as_str(), rc.fn_full_name.as_str())
                    });
                if matches_rec {
                    if let Option::Some(ih_t) = rc.fuel_rec {
                        let mut cur = ih_t;
                        for ai in 0usize..args.len() {
                            let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, Option::None, locals, rec_ctx, next)?;
                            cur = ctx.arena.app(cur, av);
                        }
                        return Result::Ok(cur);
                    }
                }
                if matches_rec && rc.rec_param_idx < args.len() {
                    let rec_arg_e = args[rc.rec_param_idx].expr;
                    let rec_arg_name = if let ExprKind::Path(ap) = &ast.exprs.as_slice()[rec_arg_e.as_usize()].kind {
                        Option::Some(type_path_last(srcs, ap))
                    } else { Option::None };
                    let mut rec_arg_term: Option<TermId> = Option::None;
                    if let Option::Some(aname) = &rec_arg_name {
                        let mut li = locals.len();
                        while li > 0usize decreases li {
                            li -= 1usize;
                            if str_eq(locals[li].name.as_str(), aname.as_str()) {
                                rec_arg_term = Option::Some(locals[li].term);
                                break;
                            }
                        }
                    }
                    let mut ih_head: Option<TermId> = Option::None;
                    if let Option::Some(an) = &rec_arg_name {
                        for ii in 0usize..rc.ih_by_var.len() {
                            if str_eq(rc.ih_by_var[ii].0.as_str(), an.as_str()) {
                                ih_head = Option::Some(rc.ih_by_var[ii].1);
                                break;
                            }
                        }
                    }
                    if ih_head.is_none() {
                        if let Option::Some((lname, _, tl_t, _, ih_t, is_nil)) = &rc.list_rec {
                            if !*is_nil && (self.is_list_tail_expr(srcs, ast, rec_arg_e, lname.as_str()) || rec_arg_term == Option::Some(*tl_t)) {
                                ih_head = Option::Some(*ih_t);
                            }
                        }
                    }
                    if ih_head.is_none() {
                        if let Option::Some((kname, pred_t, ih_t, is_zero)) = &rc.nat_rec {
                            if !*is_zero && (self.is_nat_pred_expr(srcs, ast, rec_arg_e, kname.as_str()) || rec_arg_term == Option::Some(*pred_t)) {
                                ih_head = Option::Some(*ih_t);
                            }
                        }
                    }
                    if let Option::Some(mut cur) = ih_head {
                        for ai in 0usize..args.len() {
                            if ai != rc.rec_param_idx {
                                let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, Option::None, locals, rec_ctx, next)?;
                                cur = ctx.arena.app(cur, av);
                            }
                        }
                        return Result::Ok(cur);
                    }
                }
            }

            // 2. Built-in container constructors: `Seq::empty`, `Seq::singleton`, `Seq::cons`, `Option::Some`, `Map::empty`, `Set::empty`, `Nat::pow`.
            if str_eq(last, "truncate") && args.len() == 1usize && (str_eq(prev, "u32") || str_eq(prev, "u16") || str_eq(prev, "u8") || str_eq(prev, "u64") || str_eq(prev, "usize")) {
                let e_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let m = if str_eq(prev, "u32") { 4294967296u64 } else if str_eq(prev, "u16") { 65536u64 } else if str_eq(prev, "u8") { 256u64 } else { 0u64 };
                return Result::Ok(if m > 0u64 { ctx.mk_app2(ctx.base.nat_mod, e_t, ctx.arena.nat_lit(m)) } else { e_t });
            }
            if str_eq(last, "narrow") && args.len() == 1usize {
                let is_u = str_eq(prev, "u8") || str_eq(prev, "u16") || str_eq(prev, "u32") || str_eq(prev, "u64") || str_eq(prev, "usize");
                let is_i = str_eq(prev, "i8") || str_eq(prev, "i16") || str_eq(prev, "i32") || str_eq(prev, "i64") || str_eq(prev, "isize");
                if is_u || is_i {
                    let target_ty = if is_i { ctx.base.int_ty } else { ctx.base.nat_ty };
                    return self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(target_ty), locals, rec_ctx, next);
                }
            }
            if prev.is_empty() {
                let ts = String::from_str(last);
                if let Option::Some(tidx) = self.type_by_name.get(&ts) {
                    let tidx_v = *tidx;
                    if self.types[tidx_v].is_struct {
                        let _ = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
                        let ikey = self.types[tidx_v].key_id;
                        let mut ctor_nm = NameId::ANONYMOUS;
                        let mut ftys = Vec::<TermId>::new();
                        let mut matched = false;
                        if let Option::Some(im) = ctx.inducts.get(&ikey) {
                            if im.ctors.len() == 1usize && im.ctors[0usize].fields.len() == args.len() {
                                ctor_nm = im.ctors[0usize].cic_name;
                                for fi in 0usize..im.ctors[0usize].fields.len() {
                                    ftys.push(im.ctors[0usize].fields[fi].ty);
                                }
                                matched = true;
                            }
                        }
                        if matched {
                            let mut cur = ctx.arena.const_term(ctor_nm, &[]);
                            for ai in 0usize..args.len() {
                                let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, Option::Some(ftys[ai]), locals, rec_ctx, next)?;
                                cur = ctx.arena.app(cur, av);
                            }
                            return Result::Ok(cur);
                        }
                    }
                }
            }
            if str_eq(prev, "Seq") || str_eq(prev, "Vec") {
                if str_eq(last, "empty") || str_eq(last, "new") || str_eq(last, "with_capacity") {
                    let mut elem_ty_opt: Option<TermId> = match expected_ty { Option::Some(et) => { let (eh, ea) = ctx.unfold_app_head(et); if eh == ctx.base.list_0 && ea.len() == 1usize { Option::Some(ea[0usize]) } else { Option::None } }, Option::None => Option::None };
                    if elem_ty_opt.is_none() && p.segs.len() >= 2usize {
                        if let Option::Some(alist) = &p.segs[p.segs.len() - 2usize].args {
                            if !alist.is_empty() { if let GenericArgAst::TypeOrRow(ts, _) = &alist[0usize] { if ts.len() == 1usize { elem_ty_opt = Option::Some(self.lower_type(ctx, srcs, ast, ts[0usize], Option::None, Option::None, 24u32)?); } } }
                        }
                    }
                    return Result::Ok(ctx.arena.app(ctx.base.list_nil_0, match elem_ty_opt { Option::Some(t) => t, Option::None => ctx.base.nat_ty }));
                }
                if str_eq(last, "singleton") && args.len() == 1usize {
                    let x = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                    let ety = self.infer_ast_term_ty(ctx, x, locals.as_slice());
                    let nil_e = ctx.arena.app(ctx.base.list_nil_0, ety);
                    return Result::Ok(ctx.mk_app3(ctx.base.list_cons_0, ety, x, nil_e));
                }
                if str_eq(last, "cons") && args.len() == 2usize {
                    let h = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                    let ety = self.infer_ast_term_ty(ctx, h, locals.as_slice());
                    let list_e = ctx.arena.app(ctx.base.list_0, ety);
                    let tl = self.lower_expr(ctx, srcs, ast, args[1usize].expr, false, Option::Some(list_e), locals, rec_ctx, next)?;
                    return Result::Ok(ctx.mk_app3(ctx.base.list_cons_0, ety, h, tl));
                }
                if str_eq(last, "from") && args.len() == 1usize {
                    return self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, expected_ty, locals, rec_ctx, next);
                }
            }
            if str_eq(prev, "Option") && str_eq(last, "Some") && args.len() == 1usize {
                ctx.ensure_option_inductive();
                let x = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                let ety = self.infer_ast_term_ty(ctx, x, locals.as_slice());
                return Result::Ok(ctx.mk_app2(ctx.helpers.opt_some_0, ety, x));
            }
            if str_eq(prev, "Map") && str_eq(last, "empty") && args.is_empty() {
                ctx.ensure_option_inductive();
                let (k_ty, v_ty) = match expected_ty {
                    Option::Some(et) => match ctx.arena.term_node(et) {
                        TermNode::ForallE { dom, body, .. } => {
                            let (_, ba) = ctx.unfold_app_head(body);
                            let vt = if ba.len() == 1usize { ba[0usize] } else { ctx.base.nat_ty };
                            (dom, vt)
                        }
                        _ => (ctx.base.nat_ty, ctx.base.nat_ty),
                    },
                    Option::None => (ctx.base.nat_ty, ctx.base.nat_ty),
                };
                let (fk, _) = ctx.fresh_fvar();
                let none_v = ctx.arena.app(ctx.helpers.opt_none_0, v_ty);
                return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, k_ty, fk, none_v));
            }
            if str_eq(prev, "Set") && str_eq(last, "empty") && args.is_empty() {
                let e_ty = match expected_ty {
                    Option::Some(et) => match ctx.arena.term_node(et) {
                        TermNode::ForallE { dom, .. } => dom,
                        _ => ctx.base.nat_ty,
                    },
                    Option::None => ctx.base.nat_ty,
                };
                let (fx, _) = ctx.fresh_fvar();
                return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, e_ty, fx, ctx.base.false_ty));
            }
            if str_eq(prev, "String") && str_eq(last, "from_str") && args.len() == 1usize {
                return self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.string_ty), locals, rec_ctx, next);
            }

            // 3. Enum variant constructor call `EnumType::Variant(a1, ...)`.
            if !prev.is_empty() {
                let prev_s = String::from_str(prev);
                if let Option::Some(tidx) = self.type_by_name.get(&prev_s) {
                    let tidx_v = *tidx;
                    let _ = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
                    let ikey = self.types[tidx_v].key_id;
                    let mut cinfo: Option<(NameId, Vec<TermId>)> = Option::None;
                    if let Option::Some(im) = ctx.inducts.get(&ikey) {
                        for ci in 0usize..im.ctors.len() {
                            if str_eq(im.ctors[ci].short_name.as_str(), last) {
                                let mut ftys = Vec::<TermId>::with_capacity(im.ctors[ci].fields.len());
                                for fi in 0usize..im.ctors[ci].fields.len() {
                                    ftys.push(im.ctors[ci].fields[fi].ty);
                                }
                                cinfo = Option::Some((im.ctors[ci].cic_name, ftys));
                                break;
                            }
                        }
                    }
                    if let Option::Some((cnm, ftys)) = cinfo {
                        let mut cur = ctx.arena.const_term(cnm, &[]);
                        for ai in 0usize..args.len() {
                            let exp_a = if ai < ftys.len() { Option::Some(ftys[ai]) } else { Option::None };
                            let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, exp_a, locals, rec_ctx, next)?;
                            cur = ctx.arena.app(cur, av);
                        }
                        return Result::Ok(cur);
                    }
                }
            }

            // 4. Associated or free function call (`Type::fn(args)` or `fn(args)`).
            let lookup_key = if !prev.is_empty() {
                let mut s = String::from_str(prev);
                s.push_str("::");
                s.push_str(last);
                s
            } else {
                String::from_str(last)
            };
            let fidx_opt = match self.fn_by_full.get(&lookup_key) {
                Option::Some(i) => Option::Some(*i),
                Option::None => match self.fn_by_full.get(&String::from_str(last)) {
                    Option::Some(i) => Option::Some(*i),
                    Option::None => Option::None,
                },
            };
            if let Option::Some(fidx) = fidx_opt {
                let f_cic = self.elaborate_fn_idx(ctx, srcs, ast, fidx)?;
                let f_key = self.fns[fidx].key_id;
                let mut ptys = Vec::<TermId>::new();
                let mut rty = ctx.base.nat_ty;
                if let Option::Some(dm) = ctx.defs.get(&f_key) {
                    rty = dm.ret_ty;
                    for pi in 0usize..dm.param_tys.len() {
                        ptys.push(dm.param_tys[pi]);
                    }
                } else {
                    if let Option::Some(rt) = ctx.def_ret_by_cic.get(&f_cic.index()) {
                        rty = *rt;
                    }
                    for di in 0usize..ctx.decls.len() {
                        if let crate::spec_elab::SpecDecl::Def { name, ty, .. } = &ctx.decls[di] {
                            if *name == f_cic {
                                let mut cur_t = *ty;
                                for _ in 0usize..args.len() {
                                    if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_t) {
                                        ptys.push(dom);
                                        cur_t = body;
                                    } else { break; }
                                }
                                break;
                            }
                        }
                    }
                }
                let mut cur = ctx.arena.const_term(f_cic, &[]);
                for ai in 0usize..args.len() {
                    let exp_a = if ai < ptys.len() { Option::Some(ptys[ai]) } else { Option::None };
                    let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, exp_a, locals, rec_ctx, next)?;
                    cur = ctx.arena.app(cur, av);
                }
                if as_prop && rty == ctx.base.bool_ty {
                    return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
                }
                return Result::Ok(cur);
            }

            // 4b. Bodiless `#[kernel("...")]` external Lean spec ghost function (universally quantified, ZERO custom axioms).
            let kidx_opt = match self.kernel_fn_by_name.get(&String::from_str(last)) {
                Option::Some(i) => Option::Some(*i),
                Option::None => Option::None,
            };
            if let Option::Some(kidx) = kidx_opt {
                let (ft, ptys, rty) = self.ensure_kernel_fn_lowered(ctx, srcs, ast, kidx)?;
                let mut cur = ft;
                for ai in 0usize..args.len() {
                    let exp_a = if ai < ptys.len() { Option::Some(ptys[ai]) } else { Option::None };
                    let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, exp_a, locals, rec_ctx, next)?;
                    cur = ctx.arena.app(cur, av);
                }
                if as_prop && rty == ctx.base.bool_ty {
                    return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
                }
                return Result::Ok(cur);
            }
        }

        // 5. Higher-order function value call `f(a1, ...)`.
        let callee_t = self.lower_expr(ctx, srcs, ast, callee_id, false, Option::None, locals, rec_ctx, next)?;
        let mut cur = callee_t;
        for ai in 0usize..args.len() {
            let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, Option::None, locals, rec_ctx, next)?;
            cur = ctx.arena.app(cur, av);
        }
        let rty = self.infer_ast_term_ty(ctx, cur, locals.as_slice());
        if as_prop && rty == ctx.base.bool_ty {
            return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
        }
        Result::Ok(cur)
    }

    fn is_list_tail_expr(&self, srcs: &[String], ast: &AstArena, eid: ExprId, list_var: &str) -> bool {
        if let ExprKind::MethodCall { receiver, method, args, .. } = &ast.exprs.as_slice()[(eid).as_usize()].kind {
            let m = span_to_string(srcs, *method);
            if str_eq(m.as_str(), "subrange") && args.len() == 2usize {
                if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                    if str_eq(type_path_last(srcs, rp).as_str(), list_var) {
                        if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(args[0usize].expr).as_usize()].kind {
                            if parse_int_lit_u64(srcs, *data) == 1u64 {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }

    fn is_nat_pred_expr(&self, srcs: &[String], ast: &AstArena, eid: ExprId, nat_var: &str) -> bool {
        match &ast.exprs.as_slice()[(eid).as_usize()].kind {
            ExprKind::Binary { op: BinOp::Sub, lhs, rhs } => {
                if let ExprKind::Path(lp) = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                    if str_eq(type_path_last(srcs, lp).as_str(), nat_var) {
                        if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(*rhs).as_usize()].kind {
                            if parse_int_lit_u64(srcs, *data) == 1u64 {
                                return true;
                            }
                        }
                    }
                }
            }
            ExprKind::MethodCall { receiver, method, args, .. } => {
                if str_eq(span_to_string(srcs, *method).as_str(), "saturating_sub") && args.len() == 1usize {
                    if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                        if str_eq(type_path_last(srcs, rp).as_str(), nat_var) {
                            if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(args[0usize].expr).as_usize()].kind {
                                if parse_int_lit_u64(srcs, *data) == 1u64 {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        false
    }

    fn lower_method_call_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        recv_id: ExprId,
        method_sp: Span,
        args: &[ArgAst],
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("method call depth limit")));
        }
        let next = limit - 1u32;
        let mname = span_to_string(srcs, method_sp);

        // 1. Check recursive method self-call `field_var.m(args...)` inside `rec_ctx`!
        if let Option::Some(rc) = rec_ctx {
            if str_eq(mname.as_str(), rc.fn_short_name.as_str()) && rc.rec_param_idx == 0usize {
                if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(recv_id).as_usize()].kind {
                    let rname = type_path_last(srcs, rp);
                    for ii in 0usize..rc.ih_by_var.len() {
                        if str_eq(rc.ih_by_var[ii].0.as_str(), rname.as_str()) {
                            let mut cur = rc.ih_by_var[ii].1;
                            for ai in 0usize..args.len() {
                                let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, Option::None, locals, rec_ctx, next)?;
                                cur = ctx.arena.app(cur, av);
                            }
                            return Result::Ok(cur);
                        }
                    }
                }
            }
            // Check `List.rec` shortcuts: `s.index_at(0)` -> `h_t`, `s.subrange(1, s.len())` -> `tl_t`!
            if let Option::Some((lname, h_t, tl_t, _, _, is_nil)) = &rc.list_rec {
                if !*is_nil {
                    if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(recv_id).as_usize()].kind {
                        if str_eq(type_path_last(srcs, rp).as_str(), lname.as_str()) {
                            if str_eq(mname.as_str(), "index_at") && args.len() == 1usize {
                                if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(args[0usize].expr).as_usize()].kind {
                                    if parse_int_lit_u64(srcs, *data) == 0u64 {
                                        return Result::Ok(*h_t);
                                    }
                                }
                            }
                            if str_eq(mname.as_str(), "subrange") && args.len() == 2usize {
                                if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(args[0usize].expr).as_usize()].kind {
                                    if parse_int_lit_u64(srcs, *data) == 1u64 {
                                        return Result::Ok(*tl_t);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // Check `Nat.rec` shortcut: `k.saturating_sub(1)` -> `pred_t`!
            if let Option::Some((kname, pred_t, _, is_zero)) = &rc.nat_rec {
                if !*is_zero && str_eq(mname.as_str(), "saturating_sub") && args.len() == 1usize {
                    if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(recv_id).as_usize()].kind {
                        if str_eq(type_path_last(srcs, rp).as_str(), kname.as_str()) {
                            if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(args[0usize].expr).as_usize()].kind {
                                if parse_int_lit_u64(srcs, *data) == 1u64 {
                                    return Result::Ok(*pred_t);
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Identity methods `.copy()`, `.clone()`, `.as_slice()`, `.as_str()`, and `.view()` (String -> UTF-8 bytes!).
        if (str_eq(mname.as_str(), "copy") || str_eq(mname.as_str(), "clone")
            || str_eq(mname.as_str(), "as_slice") || str_eq(mname.as_str(), "as_str")) && args.is_empty()
        {
            return self.lower_expr(ctx, srcs, ast, recv_id, as_prop, expected_ty, locals, rec_ctx, next);
        }
        if str_eq(mname.as_str(), "view") && args.is_empty() {
            let rv = self.lower_expr(ctx, srcs, ast, recv_id, as_prop, expected_ty, locals, rec_ctx, next)?;
            if self.infer_ast_term_ty(ctx, rv, locals.as_slice()) == ctx.base.string_ty {
                ctx.ensure_string_bytes_helper();
                return Result::Ok(ctx.arena.app(ctx.helpers.string_bytes_def, rv));
            }
            return Result::Ok(rv);
        }

        // Propagate list element type into receiver for `Seq::push` chains (`Seq::empty().push(x)...`).
        let recv_exp_ty: Option<TermId> = if str_eq(mname.as_str(), "push") && args.len() == 1usize {
            match expected_ty {
                Option::Some(et) => Option::Some(et),
                Option::None => {
                    let probe_v = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                    let probe_ty = self.infer_ast_term_ty(ctx, probe_v, locals.as_slice());
                    Option::Some(ctx.arena.app(ctx.base.list_0, probe_ty))
                }
            }
        } else {
            Option::None
        };

        let recv_t = self.lower_expr(ctx, srcs, ast, recv_id, false, recv_exp_ty, locals, rec_ctx, next)?;
        let recv_ty = self.infer_ast_term_ty(ctx, recv_t, locals.as_slice());

        if recv_ty == ctx.base.string_ty && str_eq(mname.as_str(), "as_bytes") && args.is_empty() {
            ctx.ensure_string_bytes_helper();
            return Result::Ok(ctx.arena.app(ctx.helpers.string_bytes_def, recv_t));
        }

        // 3. Built-in `List` (`Seq` / `Vec`) methods!
        let (rhead, rargs) = ctx.unfold_app_head(recv_ty);
        if rhead == ctx.base.list_0 && rargs.len() == 1usize {
            let elem_ty = rargs[0usize];
            ctx.ensure_list_helpers();
            if str_eq(mname.as_str(), "len") && args.is_empty() {
                return Result::Ok(ctx.mk_app2(ctx.helpers.list_len_def, elem_ty, recv_t));
            }
            if str_eq(mname.as_str(), "index_at") && args.len() == 1usize {
                let idx_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let def_e = match ctx.default_val_of_ty(elem_ty, 8u32) {
                    Option::Some(d) => d,
                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("no default inhabitant for Seq::index_at element type"))),
                };
                return Result::Ok(ctx.mk_app4(ctx.helpers.list_get_def, elem_ty, recv_t, idx_t, def_e));
            }
            if str_eq(mname.as_str(), "push") && args.len() == 1usize {
                let v = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(elem_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app3(ctx.helpers.list_snoc_def, elem_ty, recv_t, v));
            }
            if str_eq(mname.as_str(), "truncate") && args.len() == 1usize {
                ctx.ensure_list_take_helpers();
                let n_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app3(ctx.helpers.list_take_def, elem_ty, n_t, recv_t));
            }
            if str_eq(mname.as_str(), "subrange") && args.len() == 2usize {
                let lo_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let hi_t = self.lower_expr(ctx, srcs, ast, args[1usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let dropped = ctx.mk_app3(ctx.helpers.list_drop_def, elem_ty, lo_t, recv_t);
                let recv_len = ctx.mk_app2(ctx.helpers.list_len_def, elem_ty, recv_t);
                if hi_t == recv_len {
                    return Result::Ok(dropped);
                }
                let len_sub = ctx.mk_app2(ctx.base.nat_sub, hi_t, lo_t);
                return Result::Ok(ctx.mk_app3(ctx.helpers.list_take_def, elem_ty, len_sub, dropped));
            }
            if str_eq(mname.as_str(), "is_empty") && args.is_empty() {
                let len_t = ctx.mk_app2(ctx.helpers.list_len_def, elem_ty, recv_t);
                let eq_z = ctx.mk_eq(ctx.base.nat_ty, len_t, ctx.arena.nat_lit(0u64));
                return Result::Ok(if as_prop { eq_z } else { ctx.mk_app2(ctx.base.nat_beq, len_t, ctx.arena.nat_lit(0u64)) });
            }
            if str_eq(mname.as_str(), "map") && args.len() == 1usize {
                let f_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                let b_ty = match ctx.arena.term_node(f_t) {
                    TermNode::Lam { body, .. } => {
                        let (_, fv_t) = ctx.fresh_fvar();
                        match instantiate1(&mut ctx.arena, body, fv_t) {
                            Result::Ok(b_inst) => self.infer_ast_term_ty(ctx, b_inst, locals.as_slice()),
                            Result::Err(_) => elem_ty,
                        }
                    }
                    _ => elem_ty,
                };
                return Result::Ok(ctx.mk_app4(ctx.helpers.list_map_def, elem_ty, b_ty, f_t, recv_t));
            }
            if str_eq(mname.as_str(), "fold") && args.len() == 2usize {
                let init_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, expected_ty, locals, rec_ctx, next)?;
                let acc_ty = match expected_ty {
                    Option::Some(et) => et,
                    Option::None => self.infer_ast_term_ty(ctx, init_t, locals.as_slice()),
                };
                let fn_exp = ctx.mk_arrow(acc_ty, ctx.mk_arrow(elem_ty, acc_ty));
                let f_t = self.lower_expr(ctx, srcs, ast, args[1usize].expr, false, Option::Some(fn_exp), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app5(ctx.helpers.list_foldl_def, elem_ty, acc_ty, f_t, init_t, recv_t));
            }
            if str_eq(mname.as_str(), "is_sorted") && args.is_empty() && elem_ty == ctx.base.nat_ty {
                let (fi, i_t) = ctx.fresh_fvar();
                let (fj, j_t) = ctx.fresh_fvar();
                let nat = ctx.base.nat_ty;
                let zero = ctx.arena.nat_lit(0u64);
                let len_t = ctx.mk_app2(ctx.helpers.list_len_def, nat, recv_t);
                let xi = ctx.mk_app4(ctx.helpers.list_get_def, nat, recv_t, i_t, zero);
                let xj = ctx.mk_app4(ctx.helpers.list_get_def, nat, recv_t, j_t, zero);
                let body = ctx.mk_arrow(ctx.mk_app2(ctx.base.nat_le, i_t, j_t), ctx.mk_arrow(ctx.mk_app2(ctx.base.nat_lt, j_t, len_t), ctx.mk_app2(ctx.base.nat_le, xi, xj)));
                return Result::Ok(ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, nat, fi, ctx.mk_forall_fv(ctx.base.nm_y, BinderInfo::Default, nat, fj, body)));
            }
            if str_eq(mname.as_str(), "view") && args.is_empty() {
                return Result::Ok(recv_t);
            }
        }

        // 4. Built-in `Map` (`K -> Option V`) and `Set` (`T -> Prop`) methods!
        if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(recv_ty) {
            if ctx.arena.loose_bvar_bound(body) == 0u32 {
                if (str_eq(mname.as_str(), "lookup") || str_eq(mname.as_str(), "get")) && args.len() == 1usize {
                    let k = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(dom), locals, rec_ctx, next)?;
                    return Result::Ok(ctx.arena.app(recv_t, k));
                }
                if str_eq(mname.as_str(), "contains_key") && args.len() == 1usize {
                    ctx.ensure_option_inductive();
                    let k = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(dom), locals, rec_ctx, next)?;
                    let (_, ba) = ctx.unfold_app_head(body);
                    let v_ty = if ba.len() == 1usize { ba[0usize] } else { ctx.base.nat_ty };
                    let none_v = ctx.arena.app(ctx.helpers.opt_none_0, v_ty);
                    let eq_none = ctx.mk_eq(body, ctx.arena.app(recv_t, k), none_v);
                    return Result::Ok(ctx.arena.app(ctx.base.not_c, eq_none));
                }
                if str_eq(mname.as_str(), "contains") && args.len() == 1usize {
                    let x = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(dom), locals, rec_ctx, next)?;
                    return Result::Ok(ctx.arena.app(recv_t, x));
                }
                if str_eq(mname.as_str(), "subset") && args.len() == 1usize && body == ctx.base.prop_ty {
                    let other = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(recv_ty), locals, rec_ctx, next)?;
                    let (fx, x_t) = ctx.fresh_fvar();
                    let imp = ctx.mk_arrow(ctx.arena.app(recv_t, x_t), ctx.arena.app(other, x_t));
                    return Result::Ok(ctx.mk_forall_fv(ctx.base.nm_x, BinderInfo::Default, dom, fx, imp));
                }
                if str_eq(mname.as_str(), "insert") && args.len() == 1usize && body == ctx.base.prop_ty {
                    // `Set::insert(x)` -> `fun (y : dom) => Or (Eq dom y x) (recv y)`.
                    let x = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(dom), locals, rec_ctx, next)?;
                    let (fy, y_t) = ctx.fresh_fvar();
                    let disj = ctx.mk_app2(ctx.base.or_c, ctx.mk_eq(dom, y_t, x), ctx.arena.app(recv_t, y_t));
                    return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, dom, fy, disj));
                }
                if str_eq(mname.as_str(), "insert") && args.len() == 2usize && body != ctx.base.prop_ty {
                    // Constructive `Map::insert(k, v)` -> `fun (k' : K) => Bool.rec (fun _ => Option V) (m k') (Option.some V v) (beq k' k)`!
                    ctx.ensure_option_inductive();
                    let (_, ba) = ctx.unfold_app_head(body);
                    let v_ty = if ba.len() == 1usize { ba[0usize] } else { ctx.base.nat_ty };
                    let k = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(dom), locals, rec_ctx, next)?;
                    let v = self.lower_expr(ctx, srcs, ast, args[1usize].expr, false, Option::Some(v_ty), locals, rec_ctx, next)?;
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
                        return Result::Ok(ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, dom, fk2, branch));
                    }
                }
            }
        }

        // 5. Built-in `Option` methods (`.is_some()`, `.is_none()`).
        if ctx.helpers.opt_emitted && rhead == ctx.helpers.opt_0 && rargs.len() == 1usize {
            let elem_ty = rargs[0usize];
            if str_eq(mname.as_str(), "is_none") && args.is_empty() {
                let none_t = ctx.arena.app(ctx.helpers.opt_none_0, elem_ty);
                return Result::Ok(ctx.mk_eq(recv_ty, recv_t, none_t));
            }
            if str_eq(mname.as_str(), "is_some") && args.is_empty() {
                let none_t = ctx.arena.app(ctx.helpers.opt_none_0, elem_ty);
                return Result::Ok(ctx.arena.app(ctx.base.not_c, ctx.mk_eq(recv_ty, recv_t, none_t)));
            }
        }

        // 6. Built-in `Nat` & `Int` methods (`max`, `pow`, `saturating_*`, `wrapping_*`, `cast_unsigned`, `cast_signed`).
        if recv_ty == ctx.base.int_ty {
            if str_eq(mname.as_str(), "cast_unsigned") && args.is_empty() {
                return Result::Ok(ctx.arena.app(ctx.base.int_nat_abs, recv_t));
            }
            if str_eq(mname.as_str(), "cast_signed") && args.is_empty() {
                return Result::Ok(recv_t);
            }
        }
        if recv_ty == ctx.base.nat_ty {
            if str_eq(mname.as_str(), "max") && args.len() == 1usize {
                ctx.ensure_foundational_helpers();
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app2(ctx.helpers.nat_max_def, recv_t, b));
            }
            if str_eq(mname.as_str(), "pow") && args.len() == 1usize {
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app2(ctx.base.nat_pow, recv_t, b));
            }
            if str_eq(mname.as_str(), "saturating_sub") && args.len() == 1usize {
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app2(ctx.base.nat_sub, recv_t, b));
            }
            if (str_eq(mname.as_str(), "wrapping_add") || str_eq(mname.as_str(), "saturating_add")) && args.len() == 1usize {
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let sum = ctx.mk_app2(ctx.base.nat_add, recv_t, b);
                if str_eq(mname.as_str(), "wrapping_add") {
                    if let (ExprKind::Lit(LitAst::Int { neg: false, data: d0 }), ExprKind::Lit(LitAst::Int { neg: false, data: d1 })) =
                        (&ast.exprs.as_slice()[(recv_id).as_usize()].kind, &ast.exprs.as_slice()[(args[0usize].expr).as_usize()].kind)
                    {
                        let _ = d1;
                        if let Option::Some(m) = int_lit_mod_width(*d0) {
                            return Result::Ok(ctx.mk_app2(ctx.base.nat_mod, sum, ctx.arena.nat_lit(m)));
                        }
                    }
                }
                return Result::Ok(sum);
            }
            if str_eq(mname.as_str(), "wrapping_sub") && args.len() == 1usize {
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app2(ctx.base.nat_sub, recv_t, b));
            }
            if str_eq(mname.as_str(), "wrapping_mul") && args.len() == 1usize {
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app2(ctx.base.nat_mul, recv_t, b));
            }
            if str_eq(mname.as_str(), "cast_unsigned") && args.is_empty() {
                return Result::Ok(recv_t);
            }
            if str_eq(mname.as_str(), "cmp") && args.len() == 1usize {
                let ord_cic = ctx.ensure_ordering_inductive();
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let ord_ty = ctx.arena.const_term(ord_cic, &[]);
                let lt_t = ctx.arena.const_term(ctx.arena.name_str(ord_cic, "Less"), &[]);
                let eq_t = ctx.arena.const_term(ctx.arena.name_str(ord_cic, "Equal"), &[]);
                let gt_t = ctx.arena.const_term(ctx.arena.name_str(ord_cic, "Greater"), &[]);
                let c_lt = ctx.mk_app2(ctx.base.nat_lt, recv_t, b);
                let c_gt = ctx.mk_app2(ctx.base.nat_lt, b, recv_t);
                let inner = ctx.mk_app5(ctx.base.ite_1, ord_ty, c_gt, ctx.mk_app2(ctx.base.nat_dec_lt, b, recv_t), gt_t, eq_t);
                return Result::Ok(ctx.mk_app5(ctx.base.ite_1, ord_ty, c_lt, ctx.mk_app2(ctx.base.nat_dec_lt, recv_t, b), lt_t, inner));
            }
            if str_eq(mname.as_str(), "cast_signed") && args.is_empty() {
                return Result::Ok(ctx.arena.app(ctx.base.int_of_nat, recv_t));
            }
        }

        // 7. Inherent `impl SelfTy { fn m(&self, ...) }` dispatch via inferred `recv_ty`!
        let mut target_fidx: Option<usize> = Option::None;
        if let TermNode::Const { name: r_cic, .. } = ctx.arena.term_node(rhead) {
            if let Option::Some(cands) = self.methods_by_short.get(&mname) {
                for ci in 0usize..cands.len() {
                    let fidx = cands[ci];
                    if let Option::Some(stn) = &self.fns[fidx].self_type_name {
                        let expected_cic = ctx.unit_child_name(stn.as_str());
                        if expected_cic == r_cic {
                            target_fidx = Option::Some(fidx);
                            break;
                        }
                    }
                }
                if target_fidx.is_none() && cands.len() == 1usize {
                    target_fidx = Option::Some(cands[0usize]);
                }
            }
        }
        if let Option::Some(fidx) = target_fidx {
            let f_cic = self.elaborate_fn_idx(ctx, srcs, ast, fidx)?;
            let f_key = self.fns[fidx].key_id;
            let mut ptys = Vec::<TermId>::new();
            let mut rty = ctx.base.nat_ty;
            if let Option::Some(dm) = ctx.defs.get(&f_key) {
                rty = dm.ret_ty;
                for pi in 0usize..dm.param_tys.len() {
                    ptys.push(dm.param_tys[pi]);
                }
            } else if let Option::Some(rt) = ctx.def_ret_by_cic.get(&f_cic.index()) {
                rty = *rt;
            }
            let mut cur = ctx.arena.app(ctx.arena.const_term(f_cic, &[]), recv_t);
            for ai in 0usize..args.len() {
                let exp_a = if (ai + 1usize) < ptys.len() { Option::Some(ptys[ai + 1usize]) } else { Option::None };
                let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, exp_a, locals, rec_ctx, next)?;
                cur = ctx.arena.app(cur, av);
            }
            if as_prop && rty == ctx.base.bool_ty {
                return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
            }
            return Result::Ok(cur);
        }

        let mut msg = String::from_str("unresolved method call: ");
        msg.push_str(mname.as_str());
        Result::Err(SpecElabErr::UnsupportedExpr(msg))
    }

    fn lower_match_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        scrut_id: ExprId,
        arms: IdRange<MatchArm>,
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("match depth limit")));
        }
        let next = limit - 1u32;
        let scrut_t = self.lower_expr(ctx, srcs, ast, scrut_id, false, Option::None, locals, rec_ctx, next)?;
        let scrut_ty = self.infer_ast_term_ty(ctx, scrut_t, locals.as_slice());
        let (shead, sargs) = ctx.unfold_app_head(scrut_ty);

        // Option match -> `<unit_ns>.Option.rec`!
        if ctx.helpers.opt_emitted && shead == ctx.helpers.opt_0 && sargs.len() == 1usize {
            let elem_ty = sargs[0usize];
            let none_arm = find_ast_arm(srcs, ast, arms, "None");
            let some_arm = find_ast_arm(srcs, ast, arms, "Some");
            let none_e = match none_arm {
                Option::Some((be, _)) => be,
                Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing Option::None arm"))),
            };
            let (some_e, some_pnames) = match some_arm {
                Option::Some(v) => v,
                Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing Option::Some arm"))),
            };
            let none_val = self.lower_expr(ctx, srcs, ast, none_e, as_prop, expected_ty, locals, rec_ctx, next)?;
            let res_ty = if as_prop {
                ctx.base.prop_ty
            } else {
                match expected_ty {
                    Option::Some(t) => t,
                    Option::None => self.infer_ast_term_ty(ctx, none_val, locals.as_slice()),
                }
            };
            let (fx, x_t) = ctx.fresh_fvar();
            let vname = if !some_pnames.is_empty() && !str_eq(some_pnames[0usize].as_str(), "_") {
                some_pnames[0usize].clone()
            } else {
                String::from_str("x")
            };
            let mark = locals.len();
            locals.push(AstLocal { name: vname, fvar: fx, term: x_t, ty: elem_ty });
            let some_body = self.lower_expr(ctx, srcs, ast, some_e, as_prop, Option::Some(res_ty), locals, rec_ctx, next)?;
            while locals.len() > mark decreases locals.len() { let _ = locals.pop(); }
            let some_val = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, elem_ty, fx, some_body);
            let (fm, _) = ctx.fresh_fvar();
            let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, scrut_ty, fm, res_ty);
            return Result::Ok(ctx.mk_app5(ctx.helpers.opt_rec_1_0, elem_ty, mot, none_val, some_val, scrut_t));
        }

        // Bool match -> `Bool.rec`!
        if scrut_ty == ctx.base.bool_ty {
            let f_arm = find_ast_bool_arm(ast, arms, false);
            let t_arm = find_ast_bool_arm(ast, arms, true);
            let f_e = match f_arm {
                Option::Some(e) => e,
                Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing false arm"))),
            };
            let t_e = match t_arm {
                Option::Some(e) => e,
                Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing true arm"))),
            };
            let f_v = self.lower_expr(ctx, srcs, ast, f_e, as_prop, expected_ty, locals, rec_ctx, next)?;
            let res_ty = if as_prop {
                ctx.base.prop_ty
            } else {
                match expected_ty {
                    Option::Some(t) => t,
                    Option::None => self.infer_ast_term_ty(ctx, f_v, locals.as_slice()),
                }
            };
            let t_v = self.lower_expr(ctx, srcs, ast, t_e, as_prop, Option::Some(res_ty), locals, rec_ctx, next)?;
            let (fm, _) = ctx.fresh_fvar();
            let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, ctx.base.bool_ty, fm, res_ty);
            return Result::Ok(ctx.mk_app4(ctx.base.bool_rec_1, mot, f_v, t_v, scrut_t));
        }

        // Tuple match `match (a, b) { ... }` (2-tuple of inductives!).
        if let ExprKind::Tuple(targs) = &ast.exprs.as_slice()[(scrut_id).as_usize()].kind {
            if targs.len() == 2usize {
                return self.lower_tuple2_match_expr(ctx, srcs, ast, targs[0usize].expr, targs[1usize].expr, arms, as_prop, expected_ty, locals, rec_ctx, next);
            }
        }

        // Unit inductive match -> `Ind.rec`!
        if let TermNode::Const { name: ind_cic, .. } = ctx.arena.term_node(shead) {
            if let Option::Some(ikey) = ctx.induct_by_cic_name.get(&ind_cic.index()) {
                let k = *ikey;
                let mut rec_name = NameId::ANONYMOUS;
                let mut num_params: usize = 0usize;
                let mut num_ctors: usize = 0usize;
                if let Option::Some(im) = ctx.inducts.get(&k) {
                    rec_name = im.rec_name;
                    num_params = im.num_params as usize;
                    num_ctors = im.ctors.len();
                }
                let mut res_ty_opt: Option<TermId> = if as_prop { Option::Some(ctx.base.prop_ty) } else { expected_ty };
                let mut minors = Vec::<TermId>::with_capacity(num_ctors);
                for ci in 0usize..num_ctors {
                    let mut c_short = String::new();
                    let mut c_fields = Vec::<CtorFieldMeta>::new();
                    let mut c_fnames = Vec::<String>::new();
                    if let Option::Some(im) = ctx.inducts.get(&k) {
                        c_short = im.ctors[ci].short_name.clone();
                        for fi in 0usize..im.ctors[ci].fields.len() {
                            c_fields.push(im.ctors[ci].fields[fi].copy());
                            c_fnames.push(im.ctors[ci].field_names[fi].clone());
                        }
                    }
                    let matched = find_ast_arm(srcs, ast, arms, c_short.as_str());
                    let (arm_e, pat_names) = match matched {
                        Option::Some(v) => v,
                        Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive match"))),
                    };
                    let mark = locals.len();
                    let mut f_binds = Vec::<(NameId, FVarId, TermId)>::with_capacity(c_fields.len());
                    for fi in 0usize..c_fields.len() {
                        let (fv, ft) = ctx.fresh_fvar();
                        let vname = if fi < pat_names.len() && !str_eq(pat_names[fi].as_str(), "_") {
                            pat_names[fi].clone()
                        } else {
                            c_fnames[fi].clone()
                        };
                        f_binds.push((c_fields[fi].name, fv, c_fields[fi].ty));
                        locals.push(AstLocal { name: vname, fvar: fv, term: ft, ty: c_fields[fi].ty });
                    }
                    let mut m_body = self.lower_expr(ctx, srcs, ast, arm_e, as_prop, res_ty_opt, locals, rec_ctx, next)?;
                    if res_ty_opt.is_none() {
                        res_ty_opt = Option::Some(self.infer_ast_term_ty(ctx, m_body, locals.as_slice()));
                    }
                    while locals.len() > mark decreases locals.len() { let _ = locals.pop(); }
                    let rty_now = match res_ty_opt { Option::Some(t) => t, Option::None => ctx.base.nat_ty };
                    let mut rec_cnt: usize = 0usize;
                    for fi in 0usize..c_fields.len() {
                        if c_fields[fi].is_rec { rec_cnt += 1usize; }
                    }
                    for _ in 0usize..rec_cnt {
                        let (fih, _) = ctx.fresh_fvar();
                        m_body = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, rty_now, fih, m_body);
                    }
                    let mut fi2 = f_binds.len();
                    while fi2 > 0usize decreases fi2 {
                        fi2 -= 1usize;
                        m_body = ctx.mk_lam_fv(f_binds[fi2].0, BinderInfo::Default, f_binds[fi2].2, f_binds[fi2].1, m_body);
                    }
                    minors.push(m_body);
                }
                let res_ty = match res_ty_opt { Option::Some(t) => t, Option::None => ctx.base.nat_ty };
                let (fm, _) = ctx.fresh_fvar();
                let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, scrut_ty, fm, res_ty);
                let mut rec_app = ctx.arena.const_term(rec_name, &[ctx.base.lvl_one]);
                for pi in 0usize..num_params {
                    if pi < sargs.len() { rec_app = ctx.arena.app(rec_app, sargs[pi]); }
                }
                rec_app = ctx.arena.app(rec_app, mot);
                for mi in 0usize..minors.len() {
                    rec_app = ctx.arena.app(rec_app, minors[mi]);
                }
                return Result::Ok(ctx.arena.app(rec_app, scrut_t));
            }
        }

        Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported match scrutinee type")))
    }

    fn lower_tuple2_match_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        e0_id: ExprId,
        e1_id: ExprId,
        arms: IdRange<MatchArm>,
        as_prop: bool,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("tuple match depth limit")));
        }
        let next = limit - 1u32;
        let t0 = self.lower_expr(ctx, srcs, ast, e0_id, false, Option::None, locals, rec_ctx, next)?;
        let ty0 = self.infer_ast_term_ty(ctx, t0, locals.as_slice());
        let t1 = self.lower_expr(ctx, srcs, ast, e1_id, false, Option::None, locals, rec_ctx, next)?;
        let ty1 = self.infer_ast_term_ty(ctx, t1, locals.as_slice());
        let (h0, a0) = ctx.unfold_app_head(ty0);
        let (h1, a1) = ctx.unfold_app_head(ty1);
        let (k0, k1) = match (ctx.arena.term_node(h0), ctx.arena.term_node(h1)) {
            (TermNode::Const { name: n0, .. }, TermNode::Const { name: n1, .. }) => {
                match (ctx.induct_by_cic_name.get(&n0.index()), ctx.induct_by_cic_name.get(&n1.index())) {
                    (Option::Some(i0), Option::Some(i1)) => (*i0, *i1),
                    _ => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("tuple match requires inductive scrutinees"))),
                }
            }
            _ => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("tuple match requires inductive scrutinees"))),
        };
        let mut r0_nm = NameId::ANONYMOUS;
        let mut np0: usize = 0usize;
        let mut nc0: usize = 0usize;
        if let Option::Some(im) = ctx.inducts.get(&k0) {
            r0_nm = im.rec_name;
            np0 = im.num_params as usize;
            nc0 = im.ctors.len();
        }
        let mut r1_nm = NameId::ANONYMOUS;
        let mut np1: usize = 0usize;
        let mut nc1: usize = 0usize;
        if let Option::Some(im) = ctx.inducts.get(&k1) {
            r1_nm = im.rec_name;
            np1 = im.num_params as usize;
            nc1 = im.ctors.len();
        }
        let res_ty = if as_prop {
            ctx.base.prop_ty
        } else {
            match expected_ty { Option::Some(t) => t, Option::None => ctx.base.bool_ty }
        };
        let rec_lvl = if as_prop { ctx.base.lvl_zero } else { ctx.base.lvl_one };
        let (fm0, _) = ctx.fresh_fvar();
        let mot0 = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, ty0, fm0, res_ty);
        let mut outer = ctx.arena.const_term(r0_nm, &[rec_lvl]);
        for pi in 0usize..np0 { if pi < a0.len() { outer = ctx.arena.app(outer, a0[pi]); } }
        outer = ctx.arena.app(outer, mot0);

        for c0 in 0usize..nc0 {
            let mut s0 = String::new();
            let mut f0 = Vec::<CtorFieldMeta>::new();
            if let Option::Some(im) = ctx.inducts.get(&k0) {
                s0 = im.ctors[c0].short_name.clone();
                for fi in 0usize..im.ctors[c0].fields.len() { f0.push(im.ctors[c0].fields[fi].copy()); }
            }
            let (fm1, _) = ctx.fresh_fvar();
            let mot1 = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, ty1, fm1, res_ty);
            let mut inner = ctx.arena.const_term(r1_nm, &[rec_lvl]);
            for pi in 0usize..np1 { if pi < a1.len() { inner = ctx.arena.app(inner, a1[pi]); } }
            inner = ctx.arena.app(inner, mot1);

            let mark0 = locals.len();
            let mut fb0 = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(f0.len());
            for fi in 0usize..f0.len() {
                let (fv, ft) = ctx.fresh_fvar();
                fb0.push((f0[fi].name, fv, ft, f0[fi].ty));
            }
            for c1 in 0usize..nc1 {
                let mut s1 = String::new();
                let mut f1 = Vec::<CtorFieldMeta>::new();
                if let Option::Some(im) = ctx.inducts.get(&k1) {
                    s1 = im.ctors[c1].short_name.clone();
                    for fi in 0usize..im.ctors[c1].fields.len() { f1.push(im.ctors[c1].fields[fi].copy()); }
                }
                let matched = find_ast_tuple2_arm(srcs, ast, arms, s0.as_str(), s1.as_str());
                let (arm_e, p0_names, p1_names) = match matched {
                    Option::Some(v) => v,
                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive tuple match"))),
                };
                let mark1 = locals.len();
                for fi in 0usize..fb0.len() {
                    if fi < p0_names.len() && !str_eq(p0_names[fi].as_str(), "_") {
                        locals.push(AstLocal { name: p0_names[fi].clone(), fvar: fb0[fi].1, term: fb0[fi].2, ty: fb0[fi].3 });
                    }
                }
                let mut fb1 = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(f1.len());
                for fi in 0usize..f1.len() {
                    let (fv, ft) = ctx.fresh_fvar();
                    fb1.push((f1[fi].name, fv, ft, f1[fi].ty));
                    if fi < p1_names.len() && !str_eq(p1_names[fi].as_str(), "_") {
                        locals.push(AstLocal { name: p1_names[fi].clone(), fvar: fv, term: ft, ty: f1[fi].ty });
                    }
                }
                let mut body = self.lower_expr(ctx, srcs, ast, arm_e, as_prop, Option::Some(res_ty), locals, rec_ctx, next)?;
                while locals.len() > mark1 decreases locals.len() { let _ = locals.pop(); }
                for fi in 0usize..f1.len() {
                    if f1[fi].is_rec {
                        let (fih, _) = ctx.fresh_fvar();
                        body = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, res_ty, fih, body);
                    }
                }
                let mut fi2 = fb1.len();
                while fi2 > 0usize decreases fi2 {
                    fi2 -= 1usize;
                    body = ctx.mk_lam_fv(fb1[fi2].0, BinderInfo::Default, fb1[fi2].3, fb1[fi2].1, body);
                }
                inner = ctx.arena.app(inner, body);
            }
            while locals.len() > mark0 decreases locals.len() { let _ = locals.pop(); }
            let mut m0 = ctx.arena.app(inner, t1);
            for fi in 0usize..f0.len() {
                if f0[fi].is_rec {
                    let (fih, _) = ctx.fresh_fvar();
                    m0 = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, res_ty, fih, m0);
                }
            }
            let mut fi2 = fb0.len();
            while fi2 > 0usize decreases fi2 {
                fi2 -= 1usize;
                m0 = ctx.mk_lam_fv(fb0[fi2].0, BinderInfo::Default, fb0[fi2].3, fb0[fi2].1, m0);
            }
            outer = ctx.arena.app(outer, m0);
        }
        Result::Ok(ctx.arena.app(outer, t0))
    }

    // ---- Pass 3: Law Elaboration & Genuine CIC Proof Synthesis --------------------------------------

    fn elaborate_law_idx(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        lidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        ctx.ensure_foundational_helpers();
        ctx.ensure_list_helpers();

        let key_id = self.laws[lidx].key_id;
        let full_name = self.laws[lidx].full_name.clone();
        let short_name = self.laws[lidx].short_name.clone();
        let self_ty_name_opt = match &self.laws[lidx].self_type_name {
            Option::Some(s) => Option::Some(s.clone()),
            Option::None => Option::None,
        };
        let item_id_raw = self.laws[lidx].item_id;
        let mem_idx_opt = self.laws[lidx].impl_member_idx;

        let law_cic_name = match &self_ty_name_opt {
            Option::Some(stn) => {
                let st_nm = ctx.unit_child_name(stn.as_str());
                ctx.arena.name_str(st_nm, short_name.as_str())
            }
            Option::None => ctx.unit_child_name(short_name.as_str()),
        };

        let self_ty_cic = match &self_ty_name_opt {
            Option::Some(stn) => {
                if let Option::Some(tidx) = self.type_by_name.get(stn) {
                    let tidx_v = *tidx;
                    let ind_nm = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
                    Option::Some(ctx.arena.const_term(ind_nm, &[]))
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        };

        let it = (&ast.items.as_slice()[(Id::from_raw(item_id_raw)).as_usize()]);
        let law_ref: &LawItem = match (&it.kind, mem_idx_opt) {
            (ItemKind::Law(l), Option::None) => l,
            (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind {
                ImplMemberKind::Law(l) => l,
                _ => return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing impl law") }),
            },
            _ => return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing law item") }),
        };

        // 1. Lower generic params and value params.
        let g_mark = self.generic_ty_stack.len();
        let mut gen_binds = Vec::<(NameId, FVarId, TermId)>::new();
        for gi in 0usize..law_ref.generics.len() {
            if let GenericParamAst::Type { name, .. } = &law_ref.generics[gi] {
                let gstr = span_to_string(srcs, *name);
                let gnm = ctx.arena.intern_name(&Name::str1(gstr.as_str()));
                let (fv, ft) = ctx.fresh_fvar();
                gen_binds.push((gnm, fv, ft));
                self.generic_ty_stack.push((gstr, ft));
            }
        }

        let mut env = AstProofEnv {
            st: ProofState::new(Option::Some(key_id)),
            locals: Vec::new(),
            law_name: short_name.clone(),
            law_param_names: Vec::new(),
            law_ihs: Vec::new(),
        };
        let mut param_binds = Vec::<(String, NameId, FVarId, TermId, TermId)>::new();
        let mut uint_param_names = Vec::<String>::new();
        let mut uint_param_bounds = Vec::<(TermId, u32)>::new();
        if law_ref.params.self_param.is_some() {
            let st_t = match self_ty_cic {
                Option::Some(t) => t,
                Option::None => {
                    self.truncate_generics(g_mark);
                    return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing Self type in law") });
                }
            };
            let (fv, ft) = ctx.fresh_fvar();
            let nm = ctx.arena.intern_name(&Name::str1("self"));
            param_binds.push((String::from_str("self"), nm, fv, ft, st_t));
            env.st.vars.push(VarBind { fvar: fv, term: ft, ty: st_t });
            env.locals.push(AstLocal { name: String::from_str("self"), fvar: fv, term: ft, ty: st_t });
            env.law_param_names.push(String::from_str("self"));
        }
        for pi in 0usize..law_ref.params.params.len() {
            let vp = &law_ref.params.params[pi];
            let pstr = pat_ident_name(srcs, ast, vp.pat);
            let pnm = ctx.arena.intern_name(&Name::str1(pstr.as_str()));
            let pty = match self.lower_type(ctx, srcs, ast, vp.ty, self_ty_cic, Option::None, 32u32) {
                Result::Ok(t) => t,
                Result::Err(e) => {
                    self.truncate_generics(g_mark);
                    return Result::Err(e);
                }
            };
            let (fv, ft) = ctx.fresh_fvar();
            if type_is_unsigned_machine_int(srcs, ast, vp.ty) {
                uint_param_names.push(pstr.clone());
                if let TypeKind::Path { path: tp, .. } = &ast.types.as_slice()[vp.ty.as_usize()].kind {
                    let tn = type_path_last(srcs, tp);
                    let wbits: u32 = if str_eq(tn.as_str(), "u8") { 8u32 }
                        else if str_eq(tn.as_str(), "u16") { 16u32 }
                        else if str_eq(tn.as_str(), "u32") { 32u32 }
                        else if str_eq(tn.as_str(), "u64") || str_eq(tn.as_str(), "usize") { 64u32 }
                        else { 0u32 };
                    if wbits > 0u32 { uint_param_bounds.push((ft, wbits)); }
                }
            }
            param_binds.push((pstr.clone(), pnm, fv, ft, pty));
            env.st.vars.push(VarBind { fvar: fv, term: ft, ty: pty });
            env.locals.push(AstLocal { name: pstr.clone(), fvar: fv, term: ft, ty: pty });
            env.law_param_names.push(pstr);
        }

        // 2. Lower EXACT `requires` and `ensures` clauses!
        let mut req_binds = Vec::<(FVarId, TermId, TermId)>::new();
        let mut ens_props = Vec::<TermId>::new();
        for ci in 0u32..law_ref.clauses.len() {
            let cl = (&ast.clauses.as_slice()[(law_ref.clauses.at(ci)).as_usize()]);
            if cl.kind == ClauseKind::Requires {
                let mut rp = match self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 44u32) {
                    Result::Ok(t) => t,
                    Result::Err(e) => {
                        self.truncate_generics(g_mark);
                        return Result::Err(e);
                    }
                };
                // Exact integer semantics for checked subtraction `a - b` on unsigned
                // machine integer parameters (`u8..u128`/`usize`) inside `requires`: `x <= a - b` implies `b <= a`.
                if !uint_param_names.is_empty() {
                    if let ExprKind::Binary { op: BinOp::Le, rhs: sub_e, .. } = &ast.exprs.as_slice()[(cl.expr).as_usize()].kind {
                        if let ExprKind::Binary { op: BinOp::Sub, lhs: sa, rhs: sb } = &ast.exprs.as_slice()[(*sub_e).as_usize()].kind {
                            let is_uint_var = |eid: ExprId| -> bool {
                                if let ExprKind::Path(p) = &ast.exprs.as_slice()[(eid).as_usize()].kind {
                                    let nm = type_path_last(srcs, p);
                                    for ui in 0usize..uint_param_names.len() {
                                        if str_eq(uint_param_names[ui].as_str(), nm.as_str()) { return true; }
                                    }
                                }
                                false
                            };
                            if is_uint_var(*sa) || is_uint_var(*sb) {
                                if let Option::Some((rh, ra0, ra1)) = ctx.unfold_app2(rp) {
                                    if rh == ctx.base.nat_le {
                                        if let Option::Some((sh, sa0, sa1)) = ctx.unfold_app2(ra1) {
                                            if sh == ctx.base.nat_sub {
                                                let _ = ra0;
                                                rp = ctx.mk_app2(ctx.base.and_c, ctx.mk_app2(ctx.base.nat_le, sa1, sa0), rp);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let (fh, ht) = ctx.fresh_fvar();
                req_binds.push((fh, ht, rp));
                ctx.assume_hyp(&mut env.st, ht, rp, 12u32);
            } else if cl.kind == ClauseKind::Ensures {
                let ep = match self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 44u32) {
                    Result::Ok(t) => t,
                    Result::Err(e) => {
                        self.truncate_generics(g_mark);
                        return Result::Err(e);
                    }
                };
                if let Option::Some(cj) = &cl.by_call {
                    self.assume_callj_law_hints(ctx, srcs, ast, cj, &mut env.st);
                }
                ens_props.push(ep);
            }
        }

        let goal_prop = if ens_props.is_empty() {
            ctx.base.true_ty
        } else {
            let mut acc = ens_props[ens_props.len() - 1usize];
            let mut ei = ens_props.len() - 1usize;
            while ei > 0usize decreases ei {
                ei -= 1usize;
                acc = ctx.mk_app2(ctx.base.and_c, ens_props[ei], acc);
            }
            acc
        };

        // 3. Auto-instantiate proved `fn__ensures` contracts for any contracted fns mentioned in `goal_prop`.
        ctx.instantiate_fn_ensures_in_term(goal_prop, &mut env.st, 24u32);

        // 4. Synthesize GENUINE CIC proof term guided by the law's body!
        let mut pf_res = match &law_ref.body {
            LawBody::Block(bid) => self.prove_with_ast_block(ctx, srcs, ast, *bid, &mut env, goal_prop, 12u32),
            LawBody::ByCall(cj) => {
                self.assume_callj_law_hints(ctx, srcs, ast, cj, &mut env.st);
                ctx.prove_goal(&mut env.st, goal_prop, 10u32)
            }
            LawBody::None => ctx.prove_goal(&mut env.st, goal_prop, 10u32),
        };
        if pf_res.is_err() && !uint_param_bounds.is_empty() {
            for ui in 0usize..uint_param_bounds.len() {
                let (pt, wb) = uint_param_bounds[ui];
                let lim = if wb < 64u32 { ctx.arena.nat_lit(1u64 << wb) } else {
                    ctx.mk_app2(ctx.base.nat_pow, ctx.arena.nat_lit(2u64), ctx.arena.nat_lit(64u64))
                };
                let bp = ctx.mk_app2(ctx.base.nat_lt, pt, lim);
                let (fh, ht) = ctx.fresh_fvar();
                req_binds.push((fh, ht, bp));
                ctx.assume_hyp(&mut env.st, ht, bp, 4u32);
            }
            pf_res = match &law_ref.body {
                LawBody::Block(bid) => self.prove_with_ast_block(ctx, srcs, ast, *bid, &mut env, goal_prop, 12u32),
                LawBody::ByCall(_) | LawBody::None => ctx.prove_goal(&mut env.st, goal_prop, 10u32),
            };
        }
        let mut pf = match pf_res {
            Result::Ok(p) => p,
            Result::Err(reason) => {
                self.truncate_generics(g_mark);
                return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: reason });
            }
        };

        // Build EXACT full CIC theorem type & close proof binders identically!
        let mut full_ty = goal_prop;
        let mut ri2 = req_binds.len();
        while ri2 > 0usize decreases ri2 {
            ri2 -= 1usize;
            full_ty = ctx.mk_forall_fv(ctx.base.nm_h, BinderInfo::Default, req_binds[ri2].2, req_binds[ri2].0, full_ty);
            pf = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, req_binds[ri2].2, req_binds[ri2].0, pf);
        }
        let mut pi2 = param_binds.len();
        while pi2 > 0usize decreases pi2 {
            pi2 -= 1usize;
            full_ty = ctx.mk_forall_fv(param_binds[pi2].1, BinderInfo::Default, param_binds[pi2].4, param_binds[pi2].2, full_ty);
            pf = ctx.mk_lam_fv(param_binds[pi2].1, BinderInfo::Default, param_binds[pi2].4, param_binds[pi2].2, pf);
        }
        let mut gi2 = gen_binds.len();
        while gi2 > 0usize decreases gi2 {
            gi2 -= 1usize;
            full_ty = ctx.mk_forall_fv(gen_binds[gi2].0, BinderInfo::Default, ctx.base.type0_ty, gen_binds[gi2].1, full_ty);
            pf = ctx.mk_lam_fv(gen_binds[gi2].0, BinderInfo::Default, ctx.base.type0_ty, gen_binds[gi2].1, pf);
        }

        self.truncate_generics(g_mark);
        ctx.record_thm(law_cic_name, Vec::new(), full_ty, pf, false);
        let _ = ctx.laws.insert(key_id, LawMeta {
            cic_name: law_cic_name,
            prop_ty: full_ty,
            param_count: gen_binds.len() + param_binds.len(),
            req_count: req_binds.len(),
        });
        let _ = self.law_by_name.insert(short_name, key_id);
        let _ = self.law_by_name.insert(full_name, key_id);
        Result::Ok(law_cic_name)
    }

    // ---- Body-Guided Proof Elaboration (Structural Induction, Lemma Calls, `if`, `assert`) ----------

    fn prove_with_ast_block(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        bid: BlockId,
        env: &mut AstProofEnv,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        self.prove_with_ast_block_from(ctx, srcs, ast, bid, 0u32, env, goal, depth)
    }

    fn prove_with_ast_block_from(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        bid: BlockId,
        start_si: u32,
        env: &mut AstProofEnv,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        if depth == 0u32 {
            return ctx.prove_goal(&mut env.st, goal, 8u32);
        }
        let next = depth - 1u32;
        let blk = (&ast.blocks.as_slice()[(bid).as_usize()]);
        let mut let_wraps = Vec::<(FVarId, TermId, TermId)>::new();

        for si in start_si..blk.stmts.len() {
            let st = (&ast.stmts.as_slice()[(blk.stmts.at(si)).as_usize()]);
            match &st.kind {
                StmtKind::Expr { expr, .. } | StmtKind::GhostBlock(expr) | StmtKind::GhostExpr { expr, .. } => {
                    // Check if statement is a `match` / `if` / `forall` proof step (control-flow proof!).
                    let ek = &ast.exprs.as_slice()[(*expr).as_usize()].kind;
                    match ek {
                        ExprKind::Match { .. } | ExprKind::If { .. } | ExprKind::Quant { is_forall: true, .. } => {
                            if si + 1u32 == blk.stmts.len() && blk.tail.is_none() {
                                let pf = self.prove_with_ast_expr(ctx, srcs, ast, *expr, env, goal, next)?;
                                return Result::Ok(wrap_lets(ctx, let_wraps.as_slice(), pf));
                            }
                            // Non-final `if cond { lemma_call(); }` splits the remaining block via `Decidable.byCases`!
                            if let ExprKind::If { cond, then_block, else_expr } = ek {
                                if let Result::Ok(c_prop) = self.lower_expr(ctx, srcs, ast, *cond, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32) {
                                    if let Option::Some(dec) = ctx.build_decidable(c_prop, 12u32) {
                                        let (fh_t, ht) = ctx.fresh_fvar();
                                        let mut env_t = env.clone_env();
                                        ctx.assume_hyp(&mut env_t.st, ht, c_prop, 4u32);
                                        self.exec_stmt_block_effects(ctx, srcs, ast, *then_block, &mut env_t);
                                        let pf_t = self.prove_with_ast_block_from(ctx, srcs, ast, bid, si + 1u32, &mut env_t, goal, next)?;

                                        let not_c = ctx.arena.app(ctx.base.not_c, c_prop);
                                        let (fh_f, hf) = ctx.fresh_fvar();
                                        let mut env_f = env.clone_env();
                                        ctx.assume_hyp(&mut env_f.st, hf, not_c, 4u32);
                                        if let Option::Some(ee) = else_expr {
                                            if let ExprKind::Block(eb) = &ast.exprs.as_slice()[(*ee).as_usize()].kind {
                                                self.exec_stmt_block_effects(ctx, srcs, ast, *eb, &mut env_f);
                                            }
                                        }
                                        let pf_f = self.prove_with_ast_block_from(ctx, srcs, ast, bid, si + 1u32, &mut env_f, goal, next)?;
                                        let lam_t = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, c_prop, fh_t, pf_t);
                                        let lam_f = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, not_c, fh_f, pf_f);
                                        let split_pf = ctx.mk_app5(ctx.base.decidable_by_cases_0, c_prop, goal, dec, lam_t, lam_f);
                                        return Result::Ok(wrap_lets(ctx, let_wraps.as_slice(), split_pf));
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    // Otherwise treat as a lemma call or intermediate fact to assume in `env.st.hyps`!
                    self.try_apply_lemma_stmt(ctx, srcs, ast, *expr, env);
                }
                StmtKind::Assert { pred, by_just, .. } => {
                    if let Result::Ok(p_t) = self.lower_expr(ctx, srcs, ast, *pred, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32) {
                        if let Result::Ok(p_pf) = self.prove_assert_pred(ctx, srcs, ast, p_t, by_just, env, next) {
                            ctx.assume_hyp(&mut env.st, p_pf, p_t, 4u32);
                        }
                    }
                }
                StmtKind::Let { pat, ty, init, .. } => {
                    let exp_t = match ty {
                        Option::Some(tid) => match self.lower_type(ctx, srcs, ast, *tid, Option::None, Option::None, 24u32) {
                            Result::Ok(t) => Option::Some(t),
                            Result::Err(_) => Option::None,
                        },
                        Option::None => Option::None,
                    };
                    if let Result::Ok(val_t) = self.lower_expr(ctx, srcs, ast, *init, false, exp_t, &mut env.locals, Option::None, 32u32) {
                        // If a proved equality hyp equates `val_t` to a cleaner FVar (e.g. `_list_take_len : s.subrange(1, len) = tl`),
                        // bind the proof-local directly to that FVar so subsequent lemma calls match `tl` cleanly!
                        let mut bound_t = val_t;
                        let whnf_val = ctx.reduce_whnf(val_t, 12u32);
                        if let TermNode::FVar(_) = ctx.arena.term_node(whnf_val) {
                            bound_t = whnf_val;
                        } else {
                            for hi in 0usize..env.st.hyps.len() {
                                let (hh, ha) = ctx.unfold_app_head(env.st.hyps[hi].prop_term);
                                if let TermNode::Const { name: hn, .. } = ctx.arena.term_node(hh) {
                                    if hn == ctx.base.nm_eq && ha.len() == 3usize {
                                        if let TermNode::FVar(_) = ctx.arena.term_node(ha[2usize]) {
                                            if ctx.is_def_eq(ha[1usize], val_t) {
                                                bound_t = ha[2usize];
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let val_ty = match exp_t {
                            Option::Some(t) => t,
                            Option::None => self.infer_ast_term_ty(ctx, bound_t, env.locals.as_slice()),
                        };
                        let pname = pat_ident_name(srcs, ast, *pat);
                        if let TermNode::FVar(bfv) = ctx.arena.term_node(bound_t) {
                            env.locals.push(AstLocal { name: pname, fvar: bfv, term: bound_t, ty: val_ty });
                        } else {
                            let (fv, _) = ctx.fresh_fvar();
                            let_wraps.push((fv, val_ty, bound_t));
                            env.locals.push(AstLocal { name: pname, fvar: fv, term: bound_t, ty: val_ty });
                        }
                    }
                }
                _ => {}
            }
        }

        let pf = match blk.tail {
            Option::Some(tail_id) => self.prove_with_ast_expr(ctx, srcs, ast, tail_id, env, goal, next)?,
            Option::None => ctx.prove_goal(&mut env.st, goal, 10u32)?,
        };
        Result::Ok(wrap_lets(ctx, let_wraps.as_slice(), pf))
    }

    fn exec_stmt_block_effects(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        bid: BlockId,
        env: &mut AstProofEnv,
    ) with Alloc + div {
        let blk = (&ast.blocks.as_slice()[(bid).as_usize()]);
        for si in 0u32..blk.stmts.len() {
            let st = (&ast.stmts.as_slice()[(blk.stmts.at(si)).as_usize()]);
            match &st.kind {
                StmtKind::Expr { expr, .. } | StmtKind::GhostBlock(expr) | StmtKind::GhostExpr { expr, .. } => {
                    self.try_apply_lemma_stmt(ctx, srcs, ast, *expr, env);
                }
                StmtKind::Assert { pred, by_just, .. } => {
                    if let Result::Ok(p_t) = self.lower_expr(ctx, srcs, ast, *pred, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32) {
                        if let Result::Ok(p_pf) = self.prove_assert_pred(ctx, srcs, ast, p_t, by_just, env, 8u32) {
                            ctx.assume_hyp(&mut env.st, p_pf, p_t, 4u32);
                        }
                    }
                }
                _ => {}
            }
        }
        if let Option::Some(tid) = blk.tail {
            self.try_apply_lemma_stmt(ctx, srcs, ast, tid, env);
        }
    }

    fn prove_assert_pred(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        p_t: TermId,
        by_just: &Option<AssertBy>,
        env: &mut AstProofEnv,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        if let Option::Some(bj) = by_just {
            match bj {
                AssertBy::Block(b_id) => {
                    let mut sub_env = env.clone_env();
                    let mut cur_g = p_t;
                    let mut arr_binds = Vec::<(BinderInfo, TermId, FVarId)>::new();
                    for _ in 0usize..8usize {
                        if let TermNode::ForallE { bi: binfo, dom, body: gbody } = ctx.arena.term_node(cur_g) {
                            if ctx.arena.loose_bvar_bound(gbody) == 0u32 {
                                let (fh, ht) = ctx.fresh_fvar();
                                arr_binds.push((binfo, dom, fh));
                                ctx.assume_hyp(&mut sub_env.st, ht, dom, 4u32);
                                cur_g = gbody;
                                continue;
                            }
                        }
                        break;
                    }
                    let mut pf_b = self.prove_with_ast_block(ctx, srcs, ast, *b_id, &mut sub_env, cur_g, depth)?;
                    let mut ai = arr_binds.len();
                    while ai > 0usize decreases ai {
                        ai -= 1usize;
                        pf_b = ctx.mk_lam_fv(ctx.base.nm_h, arr_binds[ai].0, arr_binds[ai].1, arr_binds[ai].2, pf_b);
                    }
                    return Result::Ok(pf_b);
                }
                AssertBy::Quant(q_id) => {
                    let mut sub_env = env.clone_env();
                    return self.prove_with_ast_expr(ctx, srcs, ast, *q_id, &mut sub_env, p_t, depth);
                }
                AssertBy::Call(cj) => {
                    let mut sub_st = env.st.clone_state();
                    self.assume_callj_law_hints(ctx, srcs, ast, cj, &mut sub_st);
                    return ctx.prove_goal(&mut sub_st, p_t, 8u32);
                }
                _ => {}
            }
        }
        ctx.prove_goal(&mut env.st, p_t, 8u32)
    }

    fn try_apply_lemma_stmt(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        env: &mut AstProofEnv,
    ) with Alloc + div {
        let (callee_name, call_args) = match &ast.exprs.as_slice()[(eid).as_usize()].kind {
            ExprKind::Call { callee, args } => match &ast.exprs.as_slice()[(*callee).as_usize()].kind {
                ExprKind::Path(p) => (type_path_last(srcs, p), args.as_slice()),
                _ => return,
            },
            _ => return,
        };

        // 1. Recursive call to the CURRENT law -> instantiate matching structural IH from `env.law_ihs`!
        if str_eq(callee_name.as_str(), env.law_name.as_str()) {
            let mut lowered_args = Vec::<TermId>::with_capacity(call_args.len());
            for ai in 0usize..call_args.len() {
                match self.lower_expr(ctx, srcs, ast, call_args[ai].expr, false, Option::None, &mut env.locals, Option::None, 24u32) {
                    Result::Ok(t) => lowered_args.push(t),
                    Result::Err(_) => return,
                }
            }
            for ii in 0usize..env.law_ihs.len() {
                let ih_field_t = env.law_ihs[ii].field_term;
                let mut matched_pos: Option<usize> = Option::None;
                for ai in 0usize..lowered_args.len() {
                    if lowered_args[ai] == ih_field_t || ctx.is_def_eq(lowered_args[ai], ih_field_t) {
                        matched_pos = Option::Some(ai);
                        break;
                    }
                    // Also check if an equality hypothesis in `env.st.hyps` equates `lowered_args[ai]` with `ih_field_t` (e.g. `_list_take_len`).
                    for hi in 0usize..env.st.hyps.len() {
                        let (hh, ha) = ctx.unfold_app_head(env.st.hyps[hi].prop_term);
                        if let TermNode::Const { name: hn, .. } = ctx.arena.term_node(hh) {
                            if hn == ctx.base.nm_eq && ha.len() == 3usize {
                                if (ctx.is_def_eq(ha[1usize], lowered_args[ai]) && ha[2usize] == ih_field_t)
                                    || (ctx.is_def_eq(ha[2usize], lowered_args[ai]) && ha[1usize] == ih_field_t)
                                {
                                    matched_pos = Option::Some(ai);
                                    break;
                                }
                            }
                        }
                    }
                    if matched_pos.is_some() {
                        break;
                    }
                }
                if let Option::Some(mpos) = matched_pos {
                    let mut cur_pf = env.law_ihs[ii].ih_pf;
                    let mut cur_ty = env.law_ihs[ii].ih_prop;
                    // Apply all other arguments in order to the generalized IH!
                    for ai in 0usize..lowered_args.len() {
                        if ai != mpos {
                            if let TermNode::ForallE { body, .. } = ctx.arena.term_node(cur_ty) {
                                if let Result::Ok(inst) = instantiate1(&mut ctx.arena, body, lowered_args[ai]) {
                                    cur_pf = ctx.arena.app(cur_pf, lowered_args[ai]);
                                    cur_ty = inst;
                                }
                            }
                        }
                    }
                    // Discharge any remaining non-dependent requirement arrows!
                    for _ in 0usize..8usize {
                        if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) {
                            if ctx.arena.loose_bvar_bound(body) == 0u32 {
                                if let Result::Ok(req_pf) = ctx.prove_goal(&mut env.st, dom, 6u32) {
                                    cur_pf = ctx.arena.app(cur_pf, req_pf);
                                    cur_ty = body;
                                    continue;
                                }
                            }
                        }
                        break;
                    }
                    ctx.assume_hyp(&mut env.st, cur_pf, cur_ty, 4u32);
                    return;
                }
            }
        }

        // 2. Call to an earlier proved law in `self.law_by_name`!
        let lm_opt = match self.law_by_name.get(&callee_name) {
            Option::Some(lk) => match ctx.laws.get(lk) {
                Option::Some(lm) => Option::Some(lm.copy()),
                Option::None => Option::None,
            },
            Option::None => Option::None,
        };
        if let Option::Some(lm) = lm_opt {
            let mut cur_pf = ctx.arena.const_term(lm.cic_name, &[]);
            let mut cur_ty = lm.prop_ty;
            let mut ok = true;
            for ai in 0usize..call_args.len() {
                if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) {
                    match self.lower_expr(ctx, srcs, ast, call_args[ai].expr, false, Option::Some(dom), &mut env.locals, Option::None, 24u32) {
                        Result::Ok(av) => {
                            cur_pf = ctx.arena.app(cur_pf, av);
                            cur_ty = match instantiate1(&mut ctx.arena, body, av) {
                                Result::Ok(r) => r,
                                Result::Err(_) => { ok = false; break; }
                            };
                        }
                        Result::Err(_) => { ok = false; break; }
                    }
                }
            }
            if ok {
                for _ in 0usize..lm.req_count {
                    if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) {
                        if let Result::Ok(req_pf) = ctx.prove_goal(&mut env.st, dom, 6u32) {
                            cur_pf = ctx.arena.app(cur_pf, req_pf);
                            cur_ty = body;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if ok {
                ctx.assume_hyp(&mut env.st, cur_pf, cur_ty, 4u32);
            }
        }
    }

    fn prove_with_ast_expr(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        env: &mut AstProofEnv,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        if depth == 0u32 {
            return ctx.prove_goal(&mut env.st, goal, 8u32);
        }
        let next = depth - 1u32;
        let e = (&ast.exprs.as_slice()[(eid).as_usize()]);

        match &e.kind {
            ExprKind::Block(bid) => {
                return self.prove_with_ast_block(ctx, srcs, ast, *bid, env, goal, next);
            }
            ExprKind::Call { .. } => {
                self.try_apply_lemma_stmt(ctx, srcs, ast, eid, env);
                return ctx.prove_goal(&mut env.st, goal, 10u32);
            }
            ExprKind::Quant { is_forall: true, binders, body } => {
                // Introduce leading forall binders matching `goal`!
                let mut cur_goal = goal;
                let mut env2 = env.clone_env();
                let mut intro_binds = Vec::<(NameId, BinderInfo, TermId, FVarId)>::new();
                for bi in 0usize..binders.len() {
                    let cur_is_fa = match ctx.arena.term_node(cur_goal) { TermNode::ForallE { .. } => true, _ => false };
                    if !cur_is_fa {
                        let wh = ctx.reduce_whnf(cur_goal, 12u32);
                        if let TermNode::ForallE { .. } = ctx.arena.term_node(wh) {
                            cur_goal = wh;
                        }
                    }
                    if let TermNode::ForallE { bi: binfo, dom, body: gbody } = ctx.arena.term_node(cur_goal) {
                        let bnm = ctx.arena.binder_display_name(cur_goal);
                        let (fv, ft) = ctx.fresh_fvar();
                        let opened = match open_binder(&mut ctx.arena, gbody, fv) {
                            Result::Ok(o) => o,
                            Result::Err(_) => return Result::Err(String::from_str("failed to open forall goal")),
                        };
                        let pname = match &binders[bi] {
                            QuantBinder::Typed { pat, .. } | QuantBinder::Bounded { pat, .. } => pat_ident_name(srcs, ast, *pat),
                        };
                        intro_binds.push((bnm, binfo, dom, fv));
                        env2.st.vars.push(VarBind { fvar: fv, term: ft, ty: dom });
                        env2.locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: dom });
                        self.instantiate_univ_hyps_for_var(ctx, &mut env2.st, ft, dom);
                        cur_goal = opened;
                    }
                }
                for _ in 0usize..8usize {
                    if let TermNode::ForallE { bi: binfo, dom, body: gbody } = ctx.arena.term_node(cur_goal) {
                        if ctx.arena.loose_bvar_bound(gbody) == 0u32 {
                            let (fh, ht) = ctx.fresh_fvar();
                            intro_binds.push((ctx.base.nm_h, binfo, dom, fh));
                            ctx.assume_hyp(&mut env2.st, ht, dom, 4u32);
                            cur_goal = gbody;
                            continue;
                        }
                    }
                    break;
                }
                let mut pf = self.prove_with_ast_block(ctx, srcs, ast, *body, &mut env2, cur_goal, next)?;
                let mut ii = intro_binds.len();
                while ii > 0usize decreases ii {
                    ii -= 1usize;
                    pf = ctx.mk_lam_fv(intro_binds[ii].0, intro_binds[ii].1, intro_binds[ii].2, intro_binds[ii].3, pf);
                }
                return Result::Ok(pf);
            }
            ExprKind::If { cond, then_block, else_expr } => {
                // Check for structural `Nat.rec.{0}` (`if k == 0`) or `List.rec.{0, 0}` (`if s.len() == 0`) induction!
                if let Option::Some(else_eid) = else_expr {
                    if let ExprKind::Binary { op: BinOp::Eq, lhs, rhs } = &ast.exprs.as_slice()[(*cond).as_usize()].kind {
                        let rhs_is_zero = match &ast.exprs.as_slice()[(*rhs).as_usize()].kind {
                            ExprKind::Lit(LitAst::Int { neg: false, data }) => parse_int_lit_u64(srcs, *data) == 0u64,
                            _ => false,
                        };
                        if rhs_is_zero {
                            // Strategy A: `if k == 0 { ... } else { ... }` -> `Nat.rec.{0}` on `k: Nat`!
                            if let ExprKind::Path(kp) = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                                let kname = type_path_last(srcs, kp);
                                if let Option::Some((kfv, kt, kty)) = env.lookup_local(kname.as_str()) {
                                    if kty == ctx.base.nat_ty && kt == ctx.arena.fvar(kfv) {
                                        match self.prove_with_ast_nat_ind(ctx, srcs, ast, kname.as_str(), kfv, kt, *then_block, *else_eid, env, goal, next) {
                                            Result::Ok(pf) => return Result::Ok(pf),
                                            Result::Err(e) => {
                                                if self.expr_mentions_fn(srcs, ast, *else_eid, env.law_name.as_str(), env.law_name.as_str(), false, false, 32u32) {
                                                    return Result::Err(e);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            // Strategy B: `if s.len() == 0 { ... } else { ... }` -> `List.rec.{0, 0}` on `s: List T`!
                            if let ExprKind::MethodCall { receiver, method, args, .. } = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                                if str_eq(span_to_string(srcs, *method).as_str(), "len") && args.is_empty() {
                                    if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                                        let sname = type_path_last(srcs, rp);
                                        if let Option::Some((sfv, st_t, sty)) = env.lookup_local(sname.as_str()) {
                                            let (sh, sa) = ctx.unfold_app_head(sty);
                                            if sh == ctx.base.list_0 && sa.len() == 1usize && st_t == ctx.arena.fvar(sfv) {
                                                match self.prove_with_ast_list_ind(ctx, srcs, ast, sname.as_str(), sfv, st_t, sty, sa[0usize], *then_block, *else_eid, env, goal, next) {
                                                    Result::Ok(pf) => return Result::Ok(pf),
                                                    Result::Err(e) => {
                                                        if self.expr_mentions_fn(srcs, ast, *else_eid, env.law_name.as_str(), env.law_name.as_str(), false, false, 32u32) {
                                                            return Result::Err(e);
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
                if let Result::Ok(c_prop) = self.lower_expr(ctx, srcs, ast, *cond, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32) {
                    if let Option::Some(dec) = ctx.build_decidable(c_prop, 12u32) {
                        let (fh_t, ht) = ctx.fresh_fvar();
                        let mut env_t = env.clone_env();
                        ctx.assume_hyp(&mut env_t.st, ht, c_prop, 4u32);
                        let pf_t = self.prove_with_ast_block(ctx, srcs, ast, *then_block, &mut env_t, goal, next)?;

                        let not_c = ctx.arena.app(ctx.base.not_c, c_prop);
                        let (fh_f, hf) = ctx.fresh_fvar();
                        let mut env_f = env.clone_env();
                        ctx.assume_hyp(&mut env_f.st, hf, not_c, 4u32);
                        let pf_f = match else_expr {
                            Option::Some(ee) => self.prove_with_ast_expr(ctx, srcs, ast, *ee, &mut env_f, goal, next)?,
                            Option::None => ctx.prove_goal(&mut env_f.st, goal, 10u32)?,
                        };
                        let lam_t = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, c_prop, fh_t, pf_t);
                        let lam_f = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, not_c, fh_f, pf_f);
                        return Result::Ok(ctx.mk_app5(ctx.base.decidable_by_cases_0, c_prop, goal, dec, lam_t, lam_f));
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                return self.prove_with_ast_match(ctx, srcs, ast, *scrutinee, *arms, env, goal, next);
            }
            ExprKind::ByExpr(cj) => {
                self.assume_callj_law_hints(ctx, srcs, ast, cj, &mut env.st);
                return ctx.prove_goal(&mut env.st, goal, 10u32);
            }
            _ => {}
        }

        ctx.prove_goal(&mut env.st, goal, 10u32)
    }

    fn assume_law_hint_path(&self, ctx: &mut SpecElabCtx, srcs: &[String], p: &TypePathAst, st: &mut ProofState) with Alloc + div {
        let segs = type_path_segs(srcs, p);
        if segs.is_empty() {
            return;
        }
        let last = &segs[segs.len() - 1usize];
        let lk_opt = match self.law_by_name.get(last) {
            Option::Some(k) => Option::Some(*k),
            Option::None => if segs.len() >= 2usize {
                let mut full = segs[segs.len() - 2usize].clone();
                full.push_str("::");
                full.push_str(last.as_str());
                match self.law_by_name.get(&full) {
                    Option::Some(k) => Option::Some(*k),
                    Option::None => Option::None,
                }
            } else {
                Option::None
            },
        };
        if let Option::Some(lk) = lk_opt {
            if let Option::Some(lm) = ctx.laws.get(&lk) {
                let cnm = lm.cic_name;
                let pty = lm.prop_ty;
                let pf_t = ctx.arena.const_term(cnm, &[]);
                ctx.assume_hyp(st, pf_t, pty, 1u32);
            }
        }
    }

    fn assume_callj_law_hints(&self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, cj: &CallJ, st: &mut ProofState) with Alloc + div {
        self.assume_law_hint_path(ctx, srcs, &cj.head, st);
        if let Option::Some(args) = &cj.args {
            for ai in 0usize..args.len() {
                if let JArgAst::Expr(eid) = &args[ai] {
                    match &ast.exprs.as_slice()[(*eid).as_usize()].kind {
                        ExprKind::Path(p) => self.assume_law_hint_path(ctx, srcs, p, st),
                        ExprKind::Array(elems) => {
                            for ei in 0usize..elems.len() {
                                if let ExprKind::Path(p) = &ast.exprs.as_slice()[(elems[ei]).as_usize()].kind {
                                    self.assume_law_hint_path(ctx, srcs, p, st);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    fn init_ind_branch_env(
        &self,
        ctx: &mut SpecElabCtx,
        env: &AstProofEnv,
        keep_vars: &[AstLocal],
        keep_hyps: &[(TermId, TermId)],
    ) -> AstProofEnv with Alloc + div {
        let mut br_env = AstProofEnv {
            st: ProofState::new(env.st.law_item),
            locals: Vec::new(),
            law_name: env.law_name.clone(),
            law_param_names: Vec::new(),
            law_ihs: Vec::new(),
        };
        for i in 0usize..env.law_param_names.len() { br_env.law_param_names.push(env.law_param_names[i].clone()); }
        for i in 0usize..env.law_ihs.len() {
            br_env.law_ihs.push(LawIhBind {
                field_name: env.law_ihs[i].field_name.clone(),
                field_term: env.law_ihs[i].field_term,
                ih_pf: env.law_ihs[i].ih_pf,
                ih_prop: env.law_ihs[i].ih_prop,
            });
        }
        for ki in 0usize..keep_vars.len() {
            br_env.st.vars.push(VarBind { fvar: keep_vars[ki].fvar, term: keep_vars[ki].term, ty: keep_vars[ki].ty });
            br_env.locals.push(keep_vars[ki].clone_local());
        }
        for ki in 0usize..keep_hyps.len() { ctx.assume_hyp(&mut br_env.st, keep_hyps[ki].0, keep_hyps[ki].1, 2u32); }
        br_env
    }

    fn setup_ind_branch_reintro(
        &self,
        ctx: &mut SpecElabCtx,
        br_env: &mut AstProofEnv,
        goal: TermId,
        ind_fv: FVarId,
        ind_val: TermId,
        gen_vars: &[(String, FVarId, TermId, TermId)],
        gen_hyps: &[(TermId, TermId)],
        derived_locals: &[AstLocal],
    ) -> (TermId, Vec<(NameId, FVarId, TermId, TermId)>, Vec<(FVarId, TermId)>) with Alloc + div {
        let mut reintro_vars = Vec::<(NameId, FVarId, TermId, TermId)>::new();
        let mut reintro_hyps = Vec::<(FVarId, TermId)>::new();
        let mut branch_goal = ctx.subst_fvar(goal, ind_fv, ind_val);
        for g in 0usize..gen_vars.len() {
            let (nfv, nft) = ctx.fresh_fvar();
            let nm = ctx.arena.intern_name(&Name::str1(gen_vars[g].0.as_str()));
            reintro_vars.push((nm, nfv, nft, gen_vars[g].3));
            br_env.st.vars.push(VarBind { fvar: nfv, term: nft, ty: gen_vars[g].3 });
            br_env.locals.push(AstLocal { name: gen_vars[g].0.clone(), fvar: nfv, term: nft, ty: gen_vars[g].3 });
            branch_goal = ctx.subst_fvar(branch_goal, gen_vars[g].1, nft);
        }
        for di in 0usize..derived_locals.len() {
            let mut dterm = ctx.subst_fvar(derived_locals[di].term, ind_fv, ind_val);
            for g in 0usize..gen_vars.len() { dterm = ctx.subst_fvar(dterm, gen_vars[g].1, reintro_vars[g].2); }
            let (fdl, _) = ctx.fresh_fvar();
            br_env.locals.push(AstLocal { name: derived_locals[di].name.clone(), fvar: fdl, term: dterm, ty: derived_locals[di].ty });
        }
        let mut ghi = gen_hyps.len();
        while ghi > 0usize decreases ghi {
            ghi -= 1usize;
            let mut gp = ctx.subst_fvar(gen_hyps[ghi].1, ind_fv, ind_val);
            for g in 0usize..gen_vars.len() { gp = ctx.subst_fvar(gp, gen_vars[g].1, reintro_vars[g].2); }
            let (fgh, ght) = ctx.fresh_fvar();
            reintro_hyps.push((fgh, gp));
            ctx.assume_hyp(&mut br_env.st, ght, gp, 12u32);
        }
        (branch_goal, reintro_vars, reintro_hyps)
    }

    fn close_ind_branch_reintro(
        &self,
        ctx: &mut SpecElabCtx,
        mut pf: TermId,
        reintro_vars: &[(NameId, FVarId, TermId, TermId)],
        reintro_hyps: &[(FVarId, TermId)],
    ) -> TermId with Alloc {
        let mut ri = reintro_hyps.len();
        while ri > 0usize decreases ri { ri -= 1usize; pf = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, reintro_hyps[ri].1, reintro_hyps[ri].0, pf); }
        let mut vi = reintro_vars.len();
        while vi > 0usize decreases vi { vi -= 1usize; pf = ctx.mk_lam_fv(reintro_vars[vi].0, BinderInfo::Default, reintro_vars[vi].3, reintro_vars[vi].1, pf); }
        pf
    }

    fn partition_ind_motive(
        &self,
        ctx: &mut SpecElabCtx,
        env: &AstProofEnv,
        target_fv: FVarId,
        goal: TermId,
        derived_mode: u8,
        skip_name: &str,
        unfold_hyp: bool,
    ) -> (TermId, Vec<(String, FVarId, TermId, TermId)>, Vec<AstLocal>, Vec<AstLocal>, Vec<(TermId, TermId)>, Vec<(TermId, TermId)>) with Alloc + div {
        let mut gen_vars = Vec::<(String, FVarId, TermId, TermId)>::new();
        let mut keep_vars = Vec::<AstLocal>::new();
        let mut derived_locals = Vec::<AstLocal>::new();
        let mut gen_hyps = Vec::<(TermId, TermId)>::new();
        let mut keep_hyps = Vec::<(TermId, TermId)>::new();
        let mut motive_body = goal;
        for li in 0usize..env.locals.len() {
            let lf = env.locals[li].fvar;
            if env.locals[li].term != ctx.arena.fvar(lf) {
                if derived_mode == 1u8 {
                    if lf != target_fv && !ctx.is_prop_type_term(env.locals[li].ty) && !ctx.term_contains_fvar(env.locals[li].term, target_fv) {
                        keep_vars.push(env.locals[li].clone_local());
                    }
                } else if derived_mode == 2u8 {
                    if env.locals[li].name.as_str() != skip_name && !ctx.is_prop_type_term(env.locals[li].ty) {
                        derived_locals.push(env.locals[li].clone_local());
                    }
                }
                continue;
            }
            if lf != target_fv && !ctx.is_prop_type_term(env.locals[li].ty) {
                let mut in_outer_ih = false;
                for ii in 0usize..env.law_ihs.len() {
                    if ctx.term_contains_fvar(env.law_ihs[ii].ih_prop, lf) || env.law_ihs[ii].field_term == env.locals[li].term {
                        in_outer_ih = true;
                        break;
                    }
                }
                if !in_outer_ih && !ctx.term_contains_fvar(env.locals[li].ty, target_fv) {
                    let mut dup = false;
                    for g in 0usize..gen_vars.len() {
                        if gen_vars[g].1 == lf { dup = true; break; }
                    }
                    if !dup {
                        gen_vars.push((env.locals[li].name.clone(), lf, env.locals[li].term, env.locals[li].ty));
                    }
                } else if in_outer_ih {
                    keep_vars.push(env.locals[li].clone_local());
                }
            }
        }
        let mut hi = env.st.hyps.len();
        while hi > 0usize decreases hi {
            hi -= 1usize;
            let hp = env.st.hyps[hi].prop_term;
            let mut touches = ctx.term_contains_fvar(hp, target_fv);
            if !touches {
                for g in 0usize..gen_vars.len() {
                    if ctx.term_contains_fvar(hp, gen_vars[g].1) { touches = true; break; }
                }
            }
            if touches {
                let ph = if unfold_hyp { let (h0, _) = ctx.unfold_app_head(env.st.hyps[hi].proof_term); h0 } else { env.st.hyps[hi].proof_term };
                if let TermNode::FVar(_) = ctx.arena.term_node(ph) {
                    gen_hyps.push((env.st.hyps[hi].proof_term, hp));
                    motive_body = ctx.mk_arrow(hp, motive_body);
                }
            } else {
                keep_hyps.push((env.st.hyps[hi].proof_term, hp));
            }
        }
        let mut gi = gen_vars.len();
        while gi > 0usize decreases gi {
            gi -= 1usize;
            let nm = ctx.arena.intern_name(&Name::str1(gen_vars[gi].0.as_str()));
            motive_body = ctx.mk_forall_fv(nm, BinderInfo::Default, gen_vars[gi].3, gen_vars[gi].1, motive_body);
        }
        (motive_body, gen_vars, keep_vars, derived_locals, gen_hyps, keep_hyps)
    }

    /// Generalized structural `Nat.rec.{0}` induction for `if k == 0 { base } else { step }` inside laws!
    fn prove_with_ast_nat_ind(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        k_name: &str,
        k_fv: FVarId,
        k_t: TermId,
        then_block: BlockId,
        else_eid: ExprId,
        env: &mut AstProofEnv,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        let nat = ctx.base.nat_ty;
        let zero = ctx.arena.nat_lit(0u64);
        let (motive_body, gen_vars, keep_vars, _, gen_hyps, keep_hyps) =
            self.partition_ind_motive(ctx, env, k_fv, goal, 1u8, "", true);
        let motive = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, k_fv, motive_body);

        // Base case `k = 0`:
        let z_pf = {
            let mut br_env = self.init_ind_branch_env(ctx, env, keep_vars.as_slice(), keep_hyps.as_slice());
            let (fk0, _) = ctx.fresh_fvar();
            br_env.locals.push(AstLocal { name: String::from_str(k_name), fvar: fk0, term: zero, ty: nat });
            let (branch_goal, reintro_vars, reintro_hyps) = self.setup_ind_branch_reintro(ctx, &mut br_env, goal, k_fv, zero, gen_vars.as_slice(), gen_hyps.as_slice(), &[]);
            let pf = match self.prove_with_ast_block(ctx, srcs, ast, then_block, &mut br_env, branch_goal, depth) {
                Result::Ok(p) => p,
                Result::Err(r) => {
                    let mut m = String::from_str("nat-ind zero: ");
                    m.push_str(r.as_str());
                    return Result::Err(m);
                }
            };
            self.close_ind_branch_reintro(ctx, pf, reintro_vars.as_slice(), reintro_hyps.as_slice())
        };

        // Step case `k = Nat.succ n`:
        let s_pf = {
            let (fn_, n_t) = ctx.fresh_fvar();
            let sn_t = ctx.arena.app(ctx.base.nat_succ, n_t);
            let ih_prop = ctx.subst_fvar(motive_body, k_fv, n_t);
            let (fih, ih_t) = ctx.fresh_fvar();
            let mut br_env = self.init_ind_branch_env(ctx, env, keep_vars.as_slice(), keep_hyps.as_slice());
            br_env.st.vars.push(VarBind { fvar: fn_, term: n_t, ty: nat });
            br_env.locals.push(AstLocal { name: String::from_str(k_name), fvar: fn_, term: sn_t, ty: nat });
            ctx.assume_hyp(&mut br_env.st, ih_t, ih_prop, 4u32);
            br_env.law_ihs.push(LawIhBind {
                field_name: String::from_str(k_name),
                field_term: n_t,
                ih_pf: ih_t,
                ih_prop,
            });
            let (branch_goal, reintro_vars, reintro_hyps) = self.setup_ind_branch_reintro(ctx, &mut br_env, goal, k_fv, sn_t, gen_vars.as_slice(), gen_hyps.as_slice(), &[]);
            self.instantiate_univ_hyps_for_var(ctx, &mut br_env.st, ctx.arena.nat_lit(0u64), ctx.base.nat_ty);
            let pf0 = match self.prove_with_ast_expr(ctx, srcs, ast, else_eid, &mut br_env, branch_goal, depth) {
                Result::Ok(p) => p,
                Result::Err(r) => {
                    let mut m = String::from_str("nat-ind succ: ");
                    m.push_str(r.as_str());
                    return Result::Err(m);
                }
            };
            let pf = self.close_ind_branch_reintro(ctx, pf0, reintro_vars.as_slice(), reintro_hyps.as_slice());
            let pf_ih = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_prop, fih, pf);
            ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fn_, pf_ih)
        };

        let mut final_pf = ctx.mk_app4(ctx.base.nat_rec_0, motive, z_pf, s_pf, k_t);
        for g in 0usize..gen_vars.len() { final_pf = ctx.arena.app(final_pf, gen_vars[g].2); }
        let mut ghi2 = gen_hyps.len();
        while ghi2 > 0usize decreases ghi2 { ghi2 -= 1usize; final_pf = ctx.arena.app(final_pf, gen_hyps[ghi2].0); }
        Result::Ok(final_pf)
    }

    /// Generalized structural `List.rec.{0, 0}` induction for `if s.len() == 0 { nil } else { cons }` inside laws!
    fn prove_with_ast_list_ind(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        s_name: &str,
        s_fv: FVarId,
        s_t: TermId,
        list_ty: TermId,
        elem_ty: TermId,
        then_block: BlockId,
        else_eid: ExprId,
        env: &mut AstProofEnv,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        ctx.ensure_list_helpers();
        let nil_val = ctx.arena.app(ctx.base.list_nil_0, elem_ty);
        let (motive_body, gen_vars, keep_vars, derived_locals, gen_hyps, keep_hyps) =
            self.partition_ind_motive(ctx, env, s_fv, goal, 2u8, s_name, true);
        let motive = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, list_ty, s_fv, motive_body);

        // Nil case `s = List.nil elem_ty`:
        let nil_pf = {
            let mut br_env = self.init_ind_branch_env(ctx, env, keep_vars.as_slice(), keep_hyps.as_slice());
            let (fs0, _) = ctx.fresh_fvar();
            br_env.locals.push(AstLocal { name: String::from_str(s_name), fvar: fs0, term: nil_val, ty: list_ty });
            let (branch_goal, reintro_vars, reintro_hyps) = self.setup_ind_branch_reintro(ctx, &mut br_env, goal, s_fv, nil_val, gen_vars.as_slice(), gen_hyps.as_slice(), derived_locals.as_slice());
            let pf = match self.prove_with_ast_block(ctx, srcs, ast, then_block, &mut br_env, branch_goal, depth) {
                Result::Ok(p) => p,
                Result::Err(r) => {
                    let mut m = String::from_str("list-ind nil: ");
                    m.push_str(r.as_str());
                    return Result::Err(m);
                }
            };
            self.close_ind_branch_reintro(ctx, pf, reintro_vars.as_slice(), reintro_hyps.as_slice())
        };

        // Cons case `s = List.cons elem_ty h tl`:
        let cons_pf = {
            let (fh, h_t) = ctx.fresh_fvar();
            let (ft, tl_t) = ctx.fresh_fvar();
            let cons_val = ctx.mk_app3(ctx.base.list_cons_0, elem_ty, h_t, tl_t);
            let ih_prop = ctx.subst_fvar(motive_body, s_fv, tl_t);
            let (fih, ih_t) = ctx.fresh_fvar();
            let mut br_env = self.init_ind_branch_env(ctx, env, keep_vars.as_slice(), keep_hyps.as_slice());
            br_env.st.vars.push(VarBind { fvar: fh, term: h_t, ty: elem_ty });
            br_env.st.vars.push(VarBind { fvar: ft, term: tl_t, ty: list_ty });
            let (fcs, _) = ctx.fresh_fvar();
            br_env.locals.push(AstLocal { name: String::from_str(s_name), fvar: fcs, term: cons_val, ty: list_ty });
            ctx.assume_hyp(&mut br_env.st, ih_t, ih_prop, 4u32);
            let tl_take = ctx.mk_app3(ctx.helpers.list_take_def, elem_ty, ctx.mk_app2(ctx.helpers.list_len_def, elem_ty, tl_t), tl_t);
            let tl_take_eq = ctx.mk_eq(list_ty, tl_take, tl_t);
            let tl_take_pf = ctx.mk_app2(ctx.helpers.list_take_len, elem_ty, tl_t);
            ctx.assume_hyp(&mut br_env.st, tl_take_pf, tl_take_eq, 2u32);
            br_env.law_ihs.push(LawIhBind {
                field_name: String::from_str(s_name),
                field_term: tl_t,
                ih_pf: ih_t,
                ih_prop,
            });
            let (branch_goal, reintro_vars, reintro_hyps) = self.setup_ind_branch_reintro(ctx, &mut br_env, goal, s_fv, cons_val, gen_vars.as_slice(), gen_hyps.as_slice(), derived_locals.as_slice());
            self.instantiate_univ_hyps_for_var(ctx, &mut br_env.st, ctx.arena.nat_lit(0u64), ctx.base.nat_ty);
            let pf0 = match self.prove_with_ast_expr(ctx, srcs, ast, else_eid, &mut br_env, branch_goal, depth) {
                Result::Ok(p) => p,
                Result::Err(r) => {
                    let mut m = String::from_str("list-ind cons: ");
                    m.push_str(r.as_str());
                    return Result::Err(m);
                }
            };
            let pf = self.close_ind_branch_reintro(ctx, pf0, reintro_vars.as_slice(), reintro_hyps.as_slice());
            let pf1 = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_prop, fih, pf);
            let pf2 = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, list_ty, ft, pf1);
            ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, elem_ty, fh, pf2)
        };

        let mut final_pf = ctx.mk_app5(ctx.base.list_rec_0_0, elem_ty, motive, nil_pf, cons_pf, s_t);
        for g in 0usize..gen_vars.len() { final_pf = ctx.arena.app(final_pf, gen_vars[g].2); }
        let mut ghi2 = gen_hyps.len();
        while ghi2 > 0usize decreases ghi2 { ghi2 -= 1usize; final_pf = ctx.arena.app(final_pf, gen_hyps[ghi2].0); }
        Result::Ok(final_pf)
    }

    /// Generalized structural induction on `match scrutinee { ... }` inside a law proof body!
    /// Generalizes all other free variables and hypotheses into the recursor motive so IHs are
    /// fully polymorphic over changing parameters (e.g. `k + 1`, `Seq::cons(dom, ctx)`).
    fn prove_with_ast_match(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        scrut_id: ExprId,
        arms: IdRange<MatchArm>,
        env: &mut AstProofEnv,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        let scrut_t = match self.lower_expr(ctx, srcs, ast, scrut_id, false, Option::None, &mut env.locals, Option::None, 32u32) {
            Result::Ok(t) => t,
            Result::Err(_) => return ctx.prove_goal(&mut env.st, goal, 10u32),
        };
        let scrut_ty = self.infer_ast_term_ty(ctx, scrut_t, env.locals.as_slice());
        let scrut_fv_opt: Option<FVarId> = match ctx.arena.term_node(scrut_t) {
            TermNode::FVar(fv) => Option::Some(fv),
            _ => Option::None,
        };
        let (shead, sargs) = ctx.unfold_app_head(scrut_ty);

        let ind_key = match ctx.arena.term_node(shead) {
            TermNode::Const { name: ind_cic, .. } => match ctx.induct_by_cic_name.get(&ind_cic.index()) {
                Option::Some(k) => *k,
                Option::None => return ctx.prove_goal(&mut env.st, goal, 10u32),
            },
            _ => return ctx.prove_goal(&mut env.st, goal, 10u32),
        };

        let mut rec_name = NameId::ANONYMOUS;
        let mut num_params: usize = 0usize;
        let mut num_ctors: usize = 0usize;
        if let Option::Some(im) = ctx.inducts.get(&ind_key) {
            rec_name = im.rec_name;
            num_params = im.num_params as usize;
            num_ctors = im.ctors.len();
        }

        // Generalize OTHER parameters (vars != scrut_fv) and ALL hypotheses that mention scrut_fv or any generalized var!
        let (motive_body, gen_vars, keep_vars, _, gen_hyps, keep_hyps) = match scrut_fv_opt {
            Option::Some(sfv) => self.partition_ind_motive(ctx, env, sfv, goal, 0u8, "", false),
            Option::None => (
                goal,
                Vec::<(String, FVarId, TermId, TermId)>::new(),
                Vec::<AstLocal>::new(),
                Vec::<AstLocal>::new(),
                Vec::<(TermId, TermId)>::new(),
                Vec::<(TermId, TermId)>::new(),
            ),
        };

        let (motive, use_eq_guard) = match scrut_fv_opt {
            Option::Some(sfv) => (
                ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, scrut_ty, sfv, motive_body),
                false,
            ),
            Option::None => {
                let (ft, tt) = ctx.fresh_fvar();
                let eq_p = ctx.mk_eq(scrut_ty, scrut_t, tt);
                (
                    ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, scrut_ty, ft, ctx.mk_arrow(eq_p, goal)),
                    true,
                )
            }
        };

        let mut rec_app = ctx.arena.const_term(rec_name, &[ctx.base.lvl_zero]);
        for pi in 0usize..num_params {
            if pi < sargs.len() { rec_app = ctx.arena.app(rec_app, sargs[pi]); }
        }
        rec_app = ctx.arena.app(rec_app, motive);

        for ci in 0usize..num_ctors {
            let mut c_short = String::new();
            let mut c_cic_name = NameId::ANONYMOUS;
            let mut c_fields = Vec::<CtorFieldMeta>::new();
            let mut c_fnames = Vec::<String>::new();
            if let Option::Some(im) = ctx.inducts.get(&ind_key) {
                c_short = im.ctors[ci].short_name.clone();
                c_cic_name = im.ctors[ci].cic_name;
                for fi in 0usize..im.ctors[ci].fields.len() {
                    c_fields.push(im.ctors[ci].fields[fi].copy());
                    c_fnames.push(im.ctors[ci].field_names[fi].clone());
                }
            }
            let matched = find_ast_arm(srcs, ast, arms, c_short.as_str());
            let pat_names = match &matched {
                Option::Some((_, pn)) => {
                    let mut v = Vec::<String>::with_capacity(pn.len());
                    for i in 0usize..pn.len() { v.push(pn[i].clone()); }
                    v
                }
                Option::None => Vec::new(),
            };

            let mut br_env = self.init_ind_branch_env(ctx, env, keep_vars.as_slice(), keep_hyps.as_slice());

            let mut f_binds = Vec::<(NameId, FVarId, TermId, TermId, String)>::with_capacity(c_fields.len());
            let mut ctor_val = ctx.arena.const_term(c_cic_name, &[]);
            for pi in 0usize..num_params {
                if pi < sargs.len() { ctor_val = ctx.arena.app(ctor_val, sargs[pi]); }
            }
            for fi in 0usize..c_fields.len() {
                let (fv, ft) = ctx.fresh_fvar();
                let vname = if fi < pat_names.len() && !str_eq(pat_names[fi].as_str(), "_") {
                    pat_names[fi].clone()
                } else {
                    c_fnames[fi].clone()
                };
                f_binds.push((c_fields[fi].name, fv, ft, c_fields[fi].ty, vname.clone()));
                ctor_val = ctx.arena.app(ctor_val, ft);
                br_env.st.vars.push(VarBind { fvar: fv, term: ft, ty: c_fields[fi].ty });
                br_env.locals.push(AstLocal { name: vname, fvar: fv, term: ft, ty: c_fields[fi].ty });
            }

            // Bind exact generalized induction hypotheses `ih : motive f_rec`!
            let mut ih_binds = Vec::<(FVarId, TermId)>::new();
            for fi in 0usize..c_fields.len() {
                if c_fields[fi].is_rec {
                    let ih_prop = match scrut_fv_opt {
                        Option::Some(sfv) => ctx.subst_fvar(motive_body, sfv, f_binds[fi].2),
                        Option::None => ctx.arena.app(motive, f_binds[fi].2),
                    };
                    let (fv_ih, ih_t) = ctx.fresh_fvar();
                    ih_binds.push((fv_ih, ih_prop));
                    ctx.assume_hyp(&mut br_env.st, ih_t, ih_prop, 4u32);
                    br_env.law_ihs.push(LawIhBind {
                        field_name: f_binds[fi].4.clone(),
                        field_term: f_binds[fi].2,
                        ih_pf: ih_t,
                        ih_prop,
                    });
                }
            }

            // Re-introduce generalized vars and generalized hyps (with fresh fvars, substituting `sfv -> ctor_val`)!
            let mut reintro_vars = Vec::<(NameId, FVarId, TermId, TermId)>::new();
            let mut reintro_hyps = Vec::<(FVarId, TermId)>::new();
            let mut branch_goal = match scrut_fv_opt {
                Option::Some(sfv) => ctx.subst_fvar(goal, sfv, ctor_val),
                Option::None => goal,
            };

            if let Option::Some(sfv) = scrut_fv_opt {
                for g in 0usize..gen_vars.len() {
                    let (nfv, nft) = ctx.fresh_fvar();
                    let nm = ctx.arena.intern_name(&Name::str1(gen_vars[g].0.as_str()));
                    reintro_vars.push((nm, nfv, nft, gen_vars[g].3));
                    br_env.st.vars.push(VarBind { fvar: nfv, term: nft, ty: gen_vars[g].3 });
                    br_env.locals.push(AstLocal { name: gen_vars[g].0.clone(), fvar: nfv, term: nft, ty: gen_vars[g].3 });
                    branch_goal = ctx.subst_fvar(branch_goal, gen_vars[g].1, nft);
                }
                let mut gi = gen_hyps.len();
                while gi > 0usize decreases gi {
                    gi -= 1usize;
                    let mut gp = ctx.subst_fvar(gen_hyps[gi].1, sfv, ctor_val);
                    for g in 0usize..gen_vars.len() {
                        gp = ctx.subst_fvar(gp, gen_vars[g].1, reintro_vars[g].2);
                    }
                    let (fgh, ght) = ctx.fresh_fvar();
                    reintro_hyps.push((fgh, gp));
                    ctx.assume_hyp(&mut br_env.st, ght, gp, 12u32);
                }
            } else if use_eq_guard {
                // Keep outer locals/vars/hyps in `br_env` when scrutinee wasn't an fvar.
                for i in 0usize..env.st.vars.len() { br_env.st.vars.push(env.st.vars[i].copy()); }
                for i in 0usize..env.locals.len() { br_env.locals.push(env.locals[i].clone_local()); }
                for i in 0usize..env.st.hyps.len() { br_env.st.hyps.push(env.st.hyps[i].copy()); }
                let eq_p = ctx.mk_eq(scrut_ty, scrut_t, ctor_val);
                let (feq, heq) = ctx.fresh_fvar();
                reintro_hyps.push((feq, eq_p));
                ctx.assume_hyp(&mut br_env.st, heq, eq_p, 4u32);
            }

            // Auto-instantiate any proved `fn__ensures` mentioned in `branch_goal` and universal hyps on new field vars!
            ctx.instantiate_fn_ensures_in_term(branch_goal, &mut br_env.st, 24u32);
            for fi in 0usize..f_binds.len() {
                self.instantiate_univ_hyps_for_var(ctx, &mut br_env.st, f_binds[fi].2, f_binds[fi].3);
            }

            let mut minor_pf = match matched {
                Option::Some((arm_e, _)) => match self.prove_with_ast_expr(ctx, srcs, ast, arm_e, &mut br_env, branch_goal, depth) {
                    Result::Ok(p) => p,
                    Result::Err(r) => {
                        let mut m = String::from_str("arm `");
                        m.push_str(c_short.as_str());
                        m.push_str("`: ");
                        m.push_str(r.as_str());
                        return Result::Err(m);
                    }
                },
                Option::None => match ctx.prove_goal(&mut br_env.st, branch_goal, 10u32) {
                    Result::Ok(p) => p,
                    Result::Err(r) => {
                        let mut m = String::from_str("arm `");
                        m.push_str(c_short.as_str());
                        m.push_str("`: ");
                        m.push_str(r.as_str());
                        return Result::Err(m);
                    }
                },
            };

            let mut ri = reintro_hyps.len();
            while ri > 0usize decreases ri {
                ri -= 1usize;
                minor_pf = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, reintro_hyps[ri].1, reintro_hyps[ri].0, minor_pf);
            }
            let mut vi = reintro_vars.len();
            while vi > 0usize decreases vi {
                vi -= 1usize;
                minor_pf = ctx.mk_lam_fv(reintro_vars[vi].0, BinderInfo::Default, reintro_vars[vi].3, reintro_vars[vi].1, minor_pf);
            }
            let mut ii = ih_binds.len();
            while ii > 0usize decreases ii {
                ii -= 1usize;
                minor_pf = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_binds[ii].1, ih_binds[ii].0, minor_pf);
            }
            let mut fi = f_binds.len();
            while fi > 0usize decreases fi {
                fi -= 1usize;
                minor_pf = ctx.mk_lam_fv(f_binds[fi].0, BinderInfo::Default, f_binds[fi].3, f_binds[fi].1, minor_pf);
            }
            rec_app = ctx.arena.app(rec_app, minor_pf);
        }

        let mut final_pf = ctx.arena.app(rec_app, scrut_t);
        if use_eq_guard {
            final_pf = ctx.arena.app(final_pf, ctx.mk_eq_refl(scrut_ty, scrut_t));
        } else {
            for g in 0usize..gen_vars.len() {
                final_pf = ctx.arena.app(final_pf, gen_vars[g].2);
            }
            let mut gi = gen_hyps.len();
            while gi > 0usize decreases gi {
                gi -= 1usize;
                final_pf = ctx.arena.app(final_pf, gen_hyps[gi].0);
            }
        }
        Result::Ok(final_pf)
    }

}
fn wrap_lets(ctx: &mut SpecElabCtx, lets: &[(FVarId, TermId, TermId)], mut pf: TermId) -> TermId with Alloc {
    let mut i = lets.len();
    while i > 0usize decreases i {
        i -= 1usize;
        pf = ctx.subst_fvar(pf, lets[i].0, lets[i].2);
    }
    pf
}

// ---- AST Pattern Matching Utilities -----------------------------------------------------------------

fn pat_matches_ctor(srcs: &[String], ast: &AstArena, pat_id: PatId, ctor_short: &str) -> Option<Vec<String>> with Alloc + div {
    let p = (&ast.pats.as_slice()[(pat_id).as_usize()]);
    match &p.kind {
        PatKind::Wild => Option::Some(Vec::new()),
        PatKind::Ident { name, subpat: Option::None, .. } => {
            let s = span_to_string(srcs, *name);
            if str_eq(s.as_str(), ctor_short) {
                Option::Some(Vec::new())
            } else {
                let bs = s.as_bytes();
                if !bs.is_empty() && bs[0usize] >= 65u8 && bs[0usize] <= 90u8 {
                    Option::None
                } else {
                    Option::Some(Vec::new())
                }
            }
        }
        PatKind::Path(ExprPathOrQual::Path(tp)) => {
            let last = type_path_last(srcs, tp);
            if str_eq(last.as_str(), ctor_short) {
                Option::Some(Vec::new())
            } else {
                Option::None
            }
        }
        PatKind::TupleStruct { path: ExprPathOrQual::Path(tp), elems } => {
            let last = type_path_last(srcs, tp);
            if str_eq(last.as_str(), ctor_short) {
                let mut names = Vec::<String>::with_capacity(elems.len());
                for i in 0usize..elems.len() {
                    match &elems[i] {
                        PatElem::Pat { pat, .. } => names.push(pat_ident_name(srcs, ast, *pat)),
                        PatElem::Rest { .. } => {}
                    }
                }
                Option::Some(names)
            } else {
                Option::None
            }
        }
        PatKind::Struct { path: ExprPathOrQual::Path(tp), fields, .. } => {
            let last = type_path_last(srcs, tp);
            if str_eq(last.as_str(), ctor_short) {
                let mut names = Vec::<String>::with_capacity(fields.len());
                for i in 0usize..fields.len() {
                    if let FieldPatAst::Field { field_name, pat, .. } = &fields[i] {
                        match pat {
                            Option::Some(pid) => names.push(pat_ident_name(srcs, ast, *pid)),
                            Option::None => names.push(span_to_string(srcs, *field_name)),
                        }
                    }
                }
                Option::Some(names)
            } else {
                Option::None
            }
        }
        PatKind::Or(alts) => {
            for i in 0usize..alts.len() {
                if let Option::Some(ns) = pat_matches_ctor(srcs, ast, alts[i], ctor_short) {
                    return Option::Some(ns);
                }
            }
            Option::None
        }
        PatKind::Ref { inner, .. } => pat_matches_ctor(srcs, ast, *inner, ctor_short),
        _ => Option::None,
    }
}

fn find_ast_arm(
    srcs: &[String],
    ast: &AstArena,
    arms: IdRange<MatchArm>,
    ctor_short: &str,
) -> Option<(ExprId, Vec<String>)> with Alloc + div {
    for i in 0u32..arms.len() {
        if let MatchArm::Arm { pat, body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
            if let Option::Some(names) = pat_matches_ctor(srcs, ast, *pat, ctor_short) {
                return Option::Some((*be, names));
            }
        }
    }
    Option::None
}

fn find_ast_tuple2_arm(
    srcs: &[String],
    ast: &AstArena,
    arms: IdRange<MatchArm>,
    c0: &str,
    c1: &str,
) -> Option<(ExprId, Vec<String>, Vec<String>)> with Alloc + div {
    for i in 0u32..arms.len() {
        if let MatchArm::Arm { pat, body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
            let p = (&ast.pats.as_slice()[(*pat).as_usize()]);
            match &p.kind {
                PatKind::Wild => return Option::Some((*be, Vec::new(), Vec::new())),
                PatKind::Tuple(elems) => {
                    if elems.len() == 2usize {
                        if let (PatElem::Pat { pat: p0, .. }, PatElem::Pat { pat: p1, .. }) = (&elems[0usize], &elems[1usize]) {
                            if let Option::Some(n0) = pat_matches_ctor(srcs, ast, *p0, c0) {
                                if let Option::Some(n1) = pat_matches_ctor(srcs, ast, *p1, c1) {
                                    return Option::Some((*be, n0, n1));
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Option::None
}

fn find_ast_bool_arm(ast: &AstArena, arms: IdRange<MatchArm>, target: bool) -> Option<ExprId> {
    for i in 0u32..arms.len() {
        if let MatchArm::Arm { pat, body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
            match &ast.pats.as_slice()[(*pat).as_usize()].kind {
                PatKind::Lit(LitAst::Bool(b)) => {
                    if *b == target { return Option::Some(*be); }
                }
                PatKind::Wild => return Option::Some(*be),
                _ => {}
            }
        }
    }
    Option::None
}


// ---- Public Entrypoint ------------------------------------------------------------------------------

/// Internal implementation shared by full-verification and spec-only bundle entrypoints.
/// Machine-safety verification now runs strictly over `Core0` (`compiler::model::core_safety`).
fn elaborate_ast_crate_impl(
    ctx: &mut SpecElabCtx,
    srcs: &[String],
    files: &[AstFile],
    ast: &AstArena,
    one_core: Option<(&HirArena, &CoreElabOutput)>,
    many_hirs: &[HirArena],
    many_cores: &[CoreElabOutput],
) -> Result<SpecElabReport, SpecElabErr> with Alloc + div {
    let mut state = AstCrateState::new();
    state.index_files(srcs, files, ast);

    // Pass 1: Elaborate all Struct / Enum types.
    for ti in 0usize..state.types.len() {
        let _ = state.elaborate_type_idx(ctx, srcs, ast, ti)?;
    }

    // Pass 2: Elaborate all `open ghost fn`, `const`, and `#[kernel("...")]` items.
    for ki in 0usize..state.kernel_fns.len() {
        let _ = state.ensure_kernel_fn_lowered(ctx, srcs, ast, ki)?;
    }
    for fi in 0usize..state.fns.len() {
        if (state.fns[fi].is_ghost && state.fns[fi].is_open) || state.fns[fi].is_const {
            let _ = state.elaborate_fn_idx(ctx, srcs, ast, fi)?;
        }
    }

    // Pass 2b (Pure-Core₀): Elaborate and strictly prove ALL monomorphic executable `ensures`
    // functions directly from `CoreElabOutput.prog.funs` (ZERO `AstArena` reading!).
    let n_many = if many_hirs.len() < many_cores.len() { many_hirs.len() } else { many_cores.len() };
    if let Option::Some((h, co)) = one_core {
        elaborate_core_exec_ensures_funs(ctx, h, co)?;
    } else {
        for ci in 0usize..n_many {
            elaborate_core_exec_ensures_funs(ctx, &many_hirs[ci], &many_cores[ci])?;
        }
    }

    // Also elaborate from `Core₀` any non-`ensures` executable fn cited by a `law` in this crate.
    if !state.laws.is_empty() {
        for fi in 0usize..state.fns.len() {
            if !state.fns[fi].is_ghost && !state.fns[fi].is_const && !ctx.def_by_path.contains_key(&state.fns[fi].full_name) {
                let sname = state.fns[fi].short_name.as_str();
                let mut cited = false;
                for li in 0usize..state.laws.len() {
                    let lit = &ast.items.as_slice()[(Id::from_raw(state.laws[li].item_id)).as_usize()];
                    let ltxt = span_to_string(srcs, lit.span);
                    let hb = ltxt.as_bytes();
                    let nb = sname.as_bytes();
                    if !nb.is_empty() && nb.len() <= hb.len() {
                        let mut hi: usize = 0usize;
                        while hi + nb.len() <= hb.len() decreases hb.len() - hi {
                            let mut ok = true;
                            for ni in 0usize..nb.len() {
                                if hb[hi + ni] != nb[ni] { ok = false; break; }
                            }
                            if ok { cited = true; break; }
                            hi += 1usize;
                        }
                    }
                    if cited { break; }
                }
                if cited {
                    if let Option::Some((h, co)) = one_core {
                        let _ = elaborate_core_exec_fn_by_name(ctx, h, co, state.fns[fi].full_name.as_str(), sname);
                    } else {
                        for ci in 0usize..n_many {
                            if elaborate_core_exec_fn_by_name(ctx, &many_hirs[ci], &many_cores[ci], state.fns[fi].full_name.as_str(), sname).is_ok() {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // Pass 3: Elaborate and genuinely prove every `law` item!
    for li in 0usize..state.laws.len() {
        let _ = state.elaborate_law_idx(ctx, srcs, ast, li)?;
    }

    let mut names_copy = Vec::<Name>::with_capacity(ctx.report.decl_names.len());
    for i in 0usize..ctx.report.decl_names.len() {
        names_copy.push(ctx.report.decl_names[i].clone());
    }
    Result::Ok(SpecElabReport {
        inductives_emitted: ctx.report.inductives_emitted,
        defs_emitted: ctx.report.defs_emitted,
        helper_thms_emitted: ctx.report.helper_thms_emitted,
        laws_proved: ctx.report.laws_proved,
        decl_names: names_copy,
    })
}

fn rec_ho_ty(
    ctx: &mut SpecElabCtx,
    param_specs: &[(String, NameId, FVarId, TermId, TermId)],
    ret_ty: TermId,
    skip_pi: Option<usize>,
) -> TermId with Alloc {
    let mut ho_ty = ret_ty;
    let mut oi = param_specs.len();
    while oi > 0usize decreases oi {
        oi -= 1usize;
        if skip_pi != Option::Some(oi) {
            ho_ty = ctx.mk_arrow(param_specs[oi].4, ho_ty);
        }
    }
    ho_ty
}

fn rec_push_other_params(
    ctx: &mut SpecElabCtx,
    param_specs: &[(String, NameId, FVarId, TermId, TermId)],
    skip_pi: Option<usize>,
    locs: &mut Vec<AstLocal>,
) -> Vec<(NameId, FVarId, TermId, TermId)> with Alloc {
    let mut other = Vec::<(NameId, FVarId, TermId, TermId)>::new();
    for oi in 0usize..param_specs.len() {
        if skip_pi != Option::Some(oi) {
            let (fvo, ot) = ctx.fresh_fvar();
            other.push((param_specs[oi].1, fvo, ot, param_specs[oi].4));
            locs.push(AstLocal { name: param_specs[oi].0.clone(), fvar: fvo, term: ot, ty: param_specs[oi].4 });
        }
    }
    other
}

fn rec_wrap_other_lams(
    ctx: &mut SpecElabCtx,
    other: &[(NameId, FVarId, TermId, TermId)],
    mut body: TermId,
) -> TermId with Alloc {
    let mut i = other.len();
    while i > 0usize decreases i {
        i -= 1usize;
        body = ctx.mk_lam_fv(other[i].0, BinderInfo::Default, other[i].3, other[i].1, body);
    }
    body
}

fn rec_apply_other_args(
    ctx: &mut SpecElabCtx,
    param_specs: &[(String, NameId, FVarId, TermId, TermId)],
    skip_pi: Option<usize>,
    mut res: TermId,
) -> TermId with Alloc {
    for oi in 0usize..param_specs.len() {
        if skip_pi != Option::Some(oi) {
            res = ctx.arena.app(res, param_specs[oi].3);
        }
    }
    res
}

/// Lossless multi-file specification & law elaborator entrypoint.
/// Executable functions and machine-safety obligations run strictly over `Core0` (`compiler::model::core_safety`).
pub fn elaborate_ast_crate(
    ctx: &mut SpecElabCtx,
    srcs: &[String],
    files: &[AstFile],
    ast: &AstArena,
    hir: &HirArena,
    core_out: &CoreElabOutput,
) -> Result<SpecElabReport, SpecElabErr> with Alloc + div {
    elaborate_ast_crate_impl(ctx, srcs, files, ast, Option::Some((hir, core_out)), &[], &[])
}

/// Filtered `--file` spec-bundle elaborator (executable `ensures` run strictly through `Core0`).
pub fn elaborate_ast_crate_spec_only(
    ctx: &mut SpecElabCtx,
    srcs: &[String],
    files: &[AstFile],
    ast: &AstArena,
    hirs: &[HirArena],
    core_outs: &[CoreElabOutput],
) -> Result<SpecElabReport, SpecElabErr> with Alloc + div {
    elaborate_ast_crate_impl(ctx, srcs, files, ast, Option::None, hirs, core_outs)
}
