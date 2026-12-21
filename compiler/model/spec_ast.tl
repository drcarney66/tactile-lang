//! Lossless Multi-File AST-to-CIC Specification & Law Elaborator (`compiler/model/spec_ast.tl`).
//!
//! Operates directly over parsed `(srcs, files, ast)` to preserve multi-file `Span.file` text,
//! generic type arguments (`Seq<T>`, `Option<T>`, `Map<K, V>`, `Set<T>`), enum variant paths,
//! tuple/struct patterns, and inherent method calls, while emitting 100% genuine Lean 4
//! `InductiveBlock`, `Def`, and `Thm` declarations onto `SpecElabCtx` with ZERO placeholders,
//! ZERO `sorry`, ZERO custom axioms, and ZERO hardcoded law/module names.

use compiler::elab::core_build::CoreElabOutput;
use compiler::elab::law_scope::{LawScope, ResolvedTrait, member_key, text_has_suffix_ident, type_key};
use compiler::front::hir::HirArena;
use compiler::front::lex::{IntLitData, Span};
use compiler::front::lower_hir::record_field_order;
use compiler::front::spec_src::{
    SrcBind, SrcIndex, SrcTy, block_mentions_fn, decl_ident_str, expr_is_lit, expr_mentions_fn,
    find_ast_arm, find_ast_bool_arm, find_ast_tuple2_arm, fn_param_type, forwards_want, is_list_tail_expr,
    is_nat_pred_expr, item_has_attr, lit_is, machine_int, names_value, spec_arms_refusal,
    pat_ident_name, path_seg_str, span_to_string, str_eq, sub_operands,
    src_within, type_path_last, type_path_segs, seq_or, unquote_str_lit, fn_item_of, has_ensures,
    law_unchecked, contract_binding, span_within, unchecked_at,
};
use compiler::front::parse::{
    ArgAst, ArmBody, AssertBy, AstArena, AstFile, BinOp, BlockId, CallJ, ClauseKind, ClosureBody,
    DeclIdent, ExprId, ExprKind, ExprPathOrQual, FieldDeclAst, FieldInitAst, FieldPatAst, FnItem,
    GenericArgAst, GenericParamAst, ImplMemberKind, Item, ItemKind, JArgAst, LawBody, LawItem,
    LitAst, MatchArm, OpenAst, PatElem, PatId, PatKind, PathSegKind, QuantBinder, RetTypeAst,
    StmtKind, StructBodyAst, TraitMemberKind, TypeId, TypeKind, TypePathAst, UnOp,
};
use compiler::model::core_safety::{
    elaborate_core_exec_ensures_funs, elaborate_core_exec_fn_by_name, elaborate_core_trait_method, elaborate_linked_ensures_funs, elaborate_linked_exec_fn_by_name, push_u64_dec_cs,
    unpack_prod_ty_cs, unpack_prod_val_cs,
};
use compiler::model::spec_ob::{
    AstLocal, CmpSide, ObCtx, arith_type, bound_prop, carrier, cast_signed, cast_to, coerce, coerce_nat, eq_sides, fill_slot, in_decl, int_arith, int_lit,
    is_math_arith, is_wrap_method, machine_method, max_lit, nat_arith, neg_type, not_type, order_cmp, pow_fits, range_ob, rec_apply_other_args, rec_ho_ty, shift_at, side_to_int,
    method_any_width, machine_arith, machine_neg, of_nat, pow2_lit, src_env, src_named, src_self, sub_is_nat, term_ty, to_bits, to_int, unfold_without_proofs, word_range,
    wrap_obligations,
};
use compiler::model::spec_forms::{is_int_lit_expr, peel_value, contract_fvar, imported_law};
use compiler::model::spec_family::FamilyState;
use compiler::model::proof_diag::NO_OFFSET;
use compiler::model::spec_elab::{
    BlockMember, CtorFieldMeta, CtorMeta, DefMeta, FnEnsuresMeta, KernelFnMeta, LawMeta, ProofState, SpecElabCtx,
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

/// Names of `#[kernel]` specs and of functions with bodies, including inline modules.
fn collect_fn_names(srcs: &[String], ast: &AstArena, items: IdRange<Item>, kernel: &mut Vec<String>, other: &mut Vec<String>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    for ii in 0u32..items.len() {
        let it = (&ast.items.as_slice()[(items.at(ii)).as_usize()]);
        match &it.kind {
            ItemKind::Fn(f) => {
                let name = decl_ident_str(srcs, f.name);
                if f.body.is_some() {
                    other.push(name);
                } else if it.mods.ghost_span.is_some() && item_has_attr(srcs, ast, it, "kernel") {
                    kernel.push(name);
                }
            }
            ItemKind::Mod(m) => {
                if let Option::Some(body) = &m.inline_body {
                    collect_fn_names(srcs, ast, body.items, kernel, other, fuel - 1u32);
                }
            }
            _ => {}
        }
    }
}

/// The identity-named methods found in the program, for `AstCrateState::index_own_identity`.
struct IdentityScan {
    /// (self type, method) of a method that may not return its receiver; the type "" for a
    /// trait's declaration.
    own: Vec<(String, String)>,
    /// (trait, method) of a default body that may not return its receiver.
    defaults: Vec<(String, String)>,
    /// (trait, self type, methods written) of each trait `impl`.
    impls: Vec<(String, String, Vec<String>)>,
}

fn identity_named(name: &str) -> bool {
    str_eq(name, "view") || str_eq(name, "clone") || str_eq(name, "copy") || str_eq(name, "as_slice") || str_eq(name, "as_str")
}

/// The name a type is declared under, through references; "" for one that is not named.
fn nominal_type_name(srcs: &[String], ast: &AstArena, ty: TypeId) -> String with Alloc {
    let mut cur = ty;
    for _ in 0usize..8usize {
        match &ast.types.as_slice()[(cur).as_usize()].kind {
            TypeKind::Ref { inner, .. } => cur = *inner,
            TypeKind::Path { path, .. } => return type_path_last(srcs, path),
            _ => return String::new(),
        }
    }
    String::new()
}

/// The text at `sp`, without blanks.
fn unspaced(srcs: &[String], sp: Span) -> String with Alloc {
    let s = span_to_string(srcs, sp);
    let b = s.as_bytes();
    let mut out = String::new();
    for i in 0usize..b.len() {
        if b[i] != b' ' && b[i] != b'\n' && b[i] != b'\t' && b[i] != b'\r' { out.push(b[i] as char); }
    }
    out
}

/// Whether `f` returns its receiver: its body is `self` or `*self`, or it `ensures` that its
/// result is `*self`.
fn returns_receiver(srcs: &[String], ast: &AstArena, f: &FnItem) -> bool with Alloc {
    if let Option::Some(bid) = f.body {
        let blk = (&ast.blocks.as_slice()[(bid).as_usize()]);
        if blk.stmts.len() == 0u32 {
            if let Option::Some(t) = blk.tail {
                let text = unspaced(srcs, ast.exprs.as_slice()[(t).as_usize()].span);
                if str_eq(text.as_str(), "self") || str_eq(text.as_str(), "*self") { return true; }
            }
        }
    }
    let Option::Some(RetTypeAst::Named(names, _)) = &f.tail.ret else { return false; };
    if names.len() != 1usize { return false; }
    let r = span_to_string(srcs, names[0usize].name);
    let mut want = r.clone();
    want.push_str("==*self");
    let mut flipped = String::from_str("*self==");
    flipped.push_str(r.as_str());
    for ci in 0u32..f.tail.clauses.len() {
        let cl = &ast.clauses.as_slice()[(f.tail.clauses.at(ci)).as_usize()];
        if cl.kind != ClauseKind::Ensures { continue; }
        let text = unspaced(srcs, ast.exprs.as_slice()[(cl.expr).as_usize()].span);
        if str_eq(text.as_str(), want.as_str()) || str_eq(text.as_str(), flipped.as_str()) { return true; }
    }
    false
}

fn scan_identity_items(srcs: &[String], ast: &AstArena, items: IdRange<Item>, scan: &mut IdentityScan, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    for ii in 0u32..items.len() {
        let it = (&ast.items.as_slice()[(items.at(ii)).as_usize()]);
        match &it.kind {
            ItemKind::Mod(m) => {
                if let Option::Some(body) = &m.inline_body {
                    scan_identity_items(srcs, ast, body.items, scan, fuel - 1u32);
                }
            }
            _ => scan_identity_item(srcs, ast, it, scan),
        }
    }
}

fn scan_identity_item(srcs: &[String], ast: &AstArena, it: &Item, scan: &mut IdentityScan) with Alloc {
    match &it.kind {
        ItemKind::Impl(imp) => {
            let ty = nominal_type_name(srcs, ast, imp.self_ty);
            // Of a type without a name, the type checker refuses such a method.
            if ty.is_empty() { return; }
            let mut names: Vec<String> = Vec::new();
            for mi in 0usize..imp.members.len() {
                let ImplMemberKind::Fn(f) = &imp.members[mi].kind else { continue; };
                let name = decl_ident_str(srcs, f.name);
                if identity_named(name.as_str()) && !returns_receiver(srcs, ast, f) {
                    scan.own.push((ty.clone(), name.clone()));
                }
                names.push(name);
            }
            if let Option::Some(tt) = imp.trait_ty {
                let tr = nominal_type_name(srcs, ast, tt);
                scan.impls.push((tr, ty, names));
            }
        }
        ItemKind::Trait(tr) => {
            let trait_name = decl_ident_str(srcs, tr.name);
            for mi in 0usize..tr.members.len() {
                let TraitMemberKind::Fn(f) = &tr.members[mi].kind else { continue; };
                let name = decl_ident_str(srcs, f.name);
                if !identity_named(name.as_str()) || returns_receiver(srcs, ast, f) { continue; }
                scan.own.push((String::new(), name.clone()));
                if f.body.is_some() { scan.defaults.push((trait_name.clone(), name)); }
            }
        }
        _ => {}
    }
}

/// The field types of a struct or variant body.
fn body_field_types(body: &StructBodyAst, out: &mut Vec<TypeId>) with Alloc {
    match body {
        StructBodyAst::Record(fields) => {
            for i in 0usize..fields.len() {
                if let FieldDeclAst::Field { ty, .. } = &fields[i] { out.push(*ty); }
            }
        }
        StructBodyAst::Tuple(fields) => {
            for i in 0usize..fields.len() { out.push(fields[i].ty); }
        }
        StructBodyAst::Unit => {}
    }
}

fn generic_type_names(srcs: &[String], generics: &[GenericParamAst], out: &mut Vec<String>) with Alloc {
    for i in 0usize..generics.len() {
        if let GenericParamAst::Type { name, .. } = &generics[i] { out.push(span_to_string(srcs, *name)); }
    }
}

/// The names `lower_type` reads as built-in before it looks for a declared type.
pub(crate) fn is_builtin_type_name(n: &str) -> bool {
    str_eq(n, "Nat") || str_eq(n, "u8") || str_eq(n, "u16") || str_eq(n, "u32") || str_eq(n, "u64")
        || str_eq(n, "u128") || str_eq(n, "usize") || str_eq(n, "Int") || str_eq(n, "i8") || str_eq(n, "i16")
        || str_eq(n, "i32") || str_eq(n, "i64") || str_eq(n, "isize") || str_eq(n, "bool") || str_eq(n, "Prop")
        || str_eq(n, "char") || str_eq(n, "String") || str_eq(n, "str") || str_eq(n, "Ordering")
        || str_eq(n, "Seq") || str_eq(n, "Vec") || str_eq(n, "List") || str_eq(n, "Option")
        || str_eq(n, "Map") || str_eq(n, "HashMap") || str_eq(n, "Set") || str_eq(n, "Box") || str_eq(n, "Ghost")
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
    /// The trait item and member stating a trait `impl`'s law.
    trait_law: Option<(u32, usize)>,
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
            trait_law: _,
        } = self;
        let _ = (full_name, short_name, self_type_name);
    }
}

/// Higher-order recursion context active while lowering a recursive `open ghost fn` body.
pub(crate) struct AstRecCtx {
    fn_full_name: String,
    fn_short_name: String,
    rec_param_idx: usize,
    rec_param_name: String,
    /// `(field_value, ih_term)` where `ih_term : other_param_tys -> ret_ty`.
    ih_by_var: Vec<(TermId, TermId)>,
    /// Optional `List` structural recursion info (`param_name`, `head_t`, `tail_t`, `elem_ty`, `ih_t`, `is_nil`).
    list_rec: Option<(String, TermId, TermId, TermId, TermId, bool)>,
    /// Optional `Nat` structural recursion info (`param_name`, `pred_t`, `ih_t`, `is_zero`).
    nat_rec: Option<(String, TermId, TermId, bool)>,
    /// Optional fuel-bounded `Nat.rec` IH term (`P0 -> ... -> Pn -> ret_ty`) for general `decreases <nat>` recursion.
    fuel_rec: Option<TermId>,
    /// With `fuel_rec`: the measure of this invocation, the same over the parameters `fvs`, and
    /// those. The fuel is one more than the measure, so it suffices only if every recursive call
    /// has a smaller one.
    measure: Option<(TermId, TermId, Vec<FVarId>)>,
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
            measure,
        } = self;
        let _ = (fn_full_name, fn_short_name, rec_param_name, ih_by_var, list_rec, nat_rec, measure);
    }
}

/// Active law induction hypothesis binding for recursive law calls inside a `match` arm.
pub(crate) struct LawIhBind {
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

pub(crate) struct AstProofEnv {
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

pub(crate) struct AstCrateState {
    types: Vec<AstTypeEntry>,
    type_by_name: HashMap<String, usize>,
    type_aliases: HashMap<String, TypeId>,
    fns: Vec<AstFnEntry>,
    fn_by_full: HashMap<String, usize>,
    methods_by_short: HashMap<String, Vec<usize>>,
    kernel_fns: Vec<AstKernelFnEntry>,
    kernel_fn_by_name: HashMap<String, usize>,
    /// `#[kernel]` spec names that also name another function or spec in this crate.
    ambiguous_kernel: Vec<String>,
    /// Which declaration each name refers to here.
    scope: LawScope,
    laws: Vec<AstLawEntry>,
    law_by_name: HashMap<String, u32>,
    next_key: u32,
    generic_ty_stack: Vec<(String, TermId)>,
    /// The other types of the mutual block being elaborated, by name.
    block_heads: Vec<(String, TermId)>,
    ix: SrcIndex,
    ob: ObCtx,
    /// The next function value is only applied to arguments already checked against its parameters.
    fn_checked: bool,
    /// Source type the next closure body must fill when nothing else declares its result.
    fn_ret_want: SrcTy,
    /// Source types of the arguments the next closure is applied to, for its unannotated
    /// parameters.
    fn_args: (SrcTy, SrcTy),
    /// Locals bound to a function value (by local term), with the expression that built it and the
    /// number of bindings it saw.
    fn_locals: Vec<(TermId, ExprId, usize)>,
    /// Unannotated locals bound to a built compound value (by local term), with its initializer and
    /// the number of bindings it saw.
    built_locals: Vec<(TermId, ExprId, usize)>,
    /// The last lowered term, when it was built from parts checked against the expected type.
    built_term: Option<TermId>,
    /// The last lowered term, when it is within a machine type by construction.
    ranged_term: Option<(TermId, u32, bool)>,
    /// The trait `impl` whose law is being elaborated, and whether its statement is being lowered.
    trait_impl: Option<u32>,
    trait_stmt: bool,
    /// The `requires` of the law being proven, over its parameters, for its recursive calls.
    law_reqs: Vec<TermId>,
    law_req_params: Vec<FVarId>,
    /// The calls in the law's proof whose `requires` are owed or proven (`law_call_unchecked`).
    law_calls: Vec<usize>,
    /// Definitions of an `impl`'s own trait methods: impl item, method, definition, return type.
    trait_defs: Vec<(u32, String, NameId, TermId)>,
    /// The `view`, `clone`, `copy`, `as_slice` and `as_str` methods the program declares that may
    /// not return their receiver: (self type, method), the type "" for a trait's declaration.
    own_identity: Vec<(String, String)>,
    /// The definition name of a method whose name another method of its type has.
    cic_leaf: HashMap<u32, String>,
    /// Indexed families of propositions.
    fam: FamilyState,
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
            ambiguous_kernel,
            scope,
            laws,
            law_by_name,
            next_key: _,
            generic_ty_stack,
            block_heads,
            ix,
            ob,
            fn_checked: _,
            fn_ret_want: _,
            fn_args: _,
            fn_locals,
            built_locals,
            built_term: _,
            ranged_term: _,
            trait_impl: _,
            trait_stmt: _,
            law_reqs,
            law_req_params,
            law_calls,
            trait_defs,
            own_identity,
            cic_leaf,
            fam,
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
            ambiguous_kernel,
            scope,
            laws,
            law_by_name,
            generic_ty_stack,
            block_heads,
            ix,
            ob,
            fn_locals,
            built_locals,
            law_reqs,
            law_req_params,
            law_calls,
            trait_defs,
            own_identity,
            cic_leaf,
            fam,
        );
    }
}

impl AstCrateState {
    fn new() -> AstCrateState with Alloc {
        AstCrateState {
            types: Vec::new(),
            type_by_name: HashMap::new(),
            type_aliases: HashMap::new(),
            fns: Vec::new(),
            fn_by_full: HashMap::new(),
            methods_by_short: HashMap::new(),
            kernel_fns: Vec::new(),
            kernel_fn_by_name: HashMap::new(),
            ambiguous_kernel: Vec::new(),
            scope: LawScope::new(),
            laws: Vec::new(),
            law_by_name: HashMap::new(),
            next_key: 1u32,
            generic_ty_stack: Vec::new(),
            block_heads: Vec::new(),
            ix: SrcIndex::empty(),
            ob: ObCtx::new(),
            fn_checked: false,
            fn_ret_want: SrcTy::Unknown,
            fn_args: (SrcTy::Unknown, SrcTy::Unknown),
            fn_locals: Vec::new(),
            built_locals: Vec::new(),
            built_term: Option::None,
            ranged_term: Option::None,
            trait_impl: Option::None,
            trait_stmt: false,
            law_reqs: Vec::new(),
            law_req_params: Vec::new(),
            law_calls: Vec::new(),
            trait_defs: Vec::new(),
            own_identity: Vec::new(),
            cic_leaf: HashMap::new(),
            fam: FamilyState::new(),
        }
    }

    fn built(&mut self, t: TermId) -> Result<TermId, SpecElabErr> {
        self.built_term = Option::Some(t);
        Result::Ok(t)
    }

    fn ensure_kernel_fn_lowered(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        kidx: usize,
    ) -> Result<(TermId, Vec<TermId>, TermId), SpecElabErr> with Alloc + div {
        let outer_file = self.scope.cur_file;
        self.scope.cur_file = (&ast.items.as_slice()[(Id::from_raw(self.kernel_fns[kidx].item_id)).as_usize()]).span.file.0;
        let res = self.lower_kernel_fn_in_scope(ctx, srcs, ast, kidx);
        self.scope.cur_file = outer_file;
        res
    }

    fn lower_kernel_fn_in_scope(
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
        let (fv, ft, is_const) = contract_fvar(ctx, srcs, ast, &ast.items.as_slice()[(Id::from_raw(item_id)).as_usize()]);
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
        if !is_const { ctx.kernel_fn_fvars.push(KernelFnMeta {
            name: self.kernel_fns[kidx].name.clone(),
            ext_raw: 0u64,
            fvar: fv,
            fvar_term: ft,
            fn_ty,
            ret_ty: rty,
        }); }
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
    ) -> Result<(), SpecElabErr> with Alloc + div {
        let hints = if is_rec { DefHints::Regular(1u32) } else { DefHints::Abbrev };
        // The kernel checks `val` together with its definedness proofs; unfolding sees `val` itself.
        let obs = self.ob.pending();
        let checked = wrap_obligations(ctx, obs.as_slice(), val)?;
        ctx.record_def(def_cic_name, Vec::new(), ty, checked, hints);
        if checked != val {
            unfold_without_proofs(ctx, def_cic_name, checked, val);
        }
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
        Result::Ok(())
    }

    pub(crate) fn require_unique(&self, key: &str) -> Result<(), SpecElabErr> with Alloc {
        match self.scope.ambiguity(key) {
            Option::Some(m) => Result::Err(SpecElabErr::UnsupportedExpr(m)),
            Option::None => Result::Ok(()),
        }
    }

    /// Refuses a path whose last `tail` segments alone do not determine what it names: one
    /// through a type (`S::Out`, `T::Out::A`), or one from outside this crate to a name this run
    /// also declares as a type (`std::os::time::Duration`).
    fn require_plain_path(&self, segs: &[String], tail: usize) -> Result<(), SpecElabErr> with Alloc {
        if segs.len() <= tail { return Result::Ok(()); }
        let at = segs.len() - tail;
        let mut plain = true;
        for i in 0usize..at {
            let q = segs[i].as_str();
            if str_eq(q, "Self") || self.scope.names_type(&segs[i]) || self.lookup_generic(q).is_some() { plain = false; }
        }
        if !is_builtin_type_name(segs[at].as_str()) && self.scope.names_type(&segs[at])
            && !self.scope.last_segment_may_name(&segs[0usize..at + 1usize])
        {
            plain = false;
        }
        if plain { return Result::Ok(()); }
        let mut msg = String::from_str("unsupported path in a specification: ");
        for i in 0usize..segs.len() {
            if i > 0usize { msg.push_str("::"); }
            msg.push_str(segs[i].as_str());
        }
        Result::Err(SpecElabErr::UnsupportedExpr(msg))
    }

    /// Collects all top-level Struct, Enum, TypeAlias, Const, Fn, Law, and inherent Impl items
    /// across all files in source order.
    fn index_files(&mut self, srcs: &[String], files: &[AstFile], lib: &[AstFile], ast: &AstArena) with Alloc {
        let mut kernel_names = Vec::<String>::new();
        let mut fn_names = Vec::<String>::new();
        for fi in 0usize..files.len() {
            collect_fn_names(srcs, ast, files[fi].items, &mut kernel_names, &mut fn_names, 16u32);
        }
        for ki in 0usize..kernel_names.len() {
            let name = kernel_names[ki].as_str();
            let mut clash = false;
            for j in 0usize..kernel_names.len() {
                if j != ki && str_eq(kernel_names[j].as_str(), name) { clash = true; }
            }
            for j in 0usize..fn_names.len() {
                if str_eq(fn_names[j].as_str(), name) { clash = true; }
            }
            if clash { self.ambiguous_kernel.push(String::from_str(name)); }
        }
        self.scope.scan(srcs, files, ast);
        self.scope.check_skipped_laws(srcs, &mut kernel_names);
        let duties = self.scope.trait_law_duties(srcs, files, lib, ast);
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
                        if !it.mods.family { self.register_type_entry(name, item_id.index(), false); }
                    }
                    ItemKind::TypeAlias(ta) => {
                        if let Option::Some(aliased) = ta.aliased {
                            // A generic alias is refused where it is used (`SrcIndex`).
                            let name = decl_ident_str(srcs, ta.name);
                            if ta.generics.len() == 0usize { let _ = self.type_aliases.insert(name, aliased); }
                        }
                    }
                    ItemKind::Const(c) => {
                        let name = decl_ident_str(srcs, c.name);
                        if is_ghost && self.fn_by_full.contains_key(&name) { self.scope.note_shadowed(ast, Option::None, it.span, name.as_str()); }
                        self.register_free_fn_entry(name, item_id.index(), true, is_ghost, true);
                    }
                    ItemKind::Fn(f) => {
                        let name = decl_ident_str(srcs, f.name);
                        if f.body.is_some() || it.mods.family {
                            if is_ghost && self.fn_by_full.contains_key(&name) { self.scope.note_shadowed(ast, Option::Some(f), it.span, name.as_str()); }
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
                                trait_law: Option::None,
                            });
                        }
                    }
                    ItemKind::Impl(imp) => {
                        // The laws a trait `impl` owes, at its place among the other laws.
                        for di in 0usize..duties.len() {
                            if duties[di].impl_item != item_id.index() { continue; }
                            let ItemKind::Trait(tr) = &ast.items.as_slice()[(Id::from_raw(duties[di].trait_item)).as_usize()].kind else { continue; };
                            let TraitMemberKind::Law(l) = &tr.members[duties[di].trait_member].kind else { continue; };
                            let sname = decl_ident_str(srcs, l.name);
                            let mut full = duties[di].self_ty.clone();
                            full.push_str("::");
                            full.push_str(sname.as_str());
                            let key_id = self.alloc_key();
                            self.laws.push(AstLawEntry {
                                key_id,
                                full_name: full,
                                short_name: sname,
                                self_type_name: Option::Some(duties[di].self_ty.clone()),
                                item_id: item_id.index(),
                                impl_member_idx: Option::Some(duties[di].member),
                                trait_law: Option::Some((duties[di].trait_item, duties[di].trait_member)),
                            });
                        }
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
                                                if (is_ghost || m_ghost) && self.fn_by_full.contains_key(&full) { self.scope.note_shadowed(ast, Option::Some(f), mem.span, full.as_str()); }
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
                                                    trait_law: Option::None,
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

    /// Records the identity-named methods of the program's `impl`s and traits that may not return
    /// their receiver (`may_have_own`); `more` holds the files of the program a `--file` run leaves
    /// out.
    fn index_own_identity(&mut self, srcs: &[String], files: &[AstFile], more: &[AstFile], ast: &AstArena) with Alloc {
        let mut scan = IdentityScan { own: Vec::new(), defaults: Vec::new(), impls: Vec::new() };
        for fi in 0usize..files.len() { scan_identity_items(srcs, ast, files[fi].items, &mut scan, 16u32); }
        for fi in 0usize..more.len() { scan_identity_items(srcs, ast, more[fi].items, &mut scan, 16u32); }
        // An `impl` written in a function body.
        for si in 0usize..ast.stmts.len() {
            let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(si))) else { continue; };
            let StmtKind::LocalItem(iid) = &st.kind else { continue; };
            let Option::Some(it) = ast.items.get(*iid) else { continue; };
            scan_identity_item(srcs, ast, it, &mut scan);
        }
        for i in 0usize..scan.impls.len() {
            let (tr, ty, names) = (&scan.impls[i].0, &scan.impls[i].1, &scan.impls[i].2);
            for d in 0usize..scan.defaults.len() {
                if !str_eq(scan.defaults[d].0.as_str(), tr.as_str()) { continue; }
                let m = scan.defaults[d].1.as_str();
                let mut written = false;
                for k in 0usize..names.len() {
                    if str_eq(names[k].as_str(), m) { written = true; }
                }
                if !written { scan.own.push((ty.clone(), String::from_str(m))); }
            }
        }
        for i in 0usize..scan.own.len() {
            self.own_identity.push((scan.own[i].0.clone(), scan.own[i].1.clone()));
        }
    }

    /// Whether a receiver of model type `recv_ty` may have a method `mname` of the program's own
    /// that is not the receiver itself.
    fn may_have_own(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, mname: &str, recv_ty: TermId) -> bool with Alloc {
        let (head, _) = ctx.unfold_app_head(recv_ty);
        let (head_name, generic) = match ctx.arena.term_node(head) {
            TermNode::Const { name, .. } => (Option::Some(name), false),
            TermNode::FVar(_) => (Option::None, true),
            _ => (Option::None, false),
        };
        for i in 0usize..self.own_identity.len() {
            if !str_eq(self.own_identity[i].1.as_str(), mname) { continue; }
            // A generic receiver may be of any type that has the method.
            if generic { return true; }
            let Option::Some(h) = head_name else { continue; };
            let mut name = self.own_identity[i].0.clone();
            for _ in 0usize..8usize {
                let Option::Some(al) = self.type_aliases.get(&name) else { break; };
                let next = nominal_type_name(srcs, ast, *al);
                if next.is_empty() { break; }
                name = next;
            }
            if !name.is_empty() && ctx.unit_child_name(name.as_str()) == h { return true; }
        }
        false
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
            TypeKind::RawPtr { .. } => Result::Ok(ctx.raw_ptr_ty()),
            TypeKind::Ref { inner, .. } => {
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
                let segs = self.scope.expr_path_segs(srcs, path);
                self.require_plain_path(segs.as_slice(), 1usize)?;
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
                        if segs.len() > 1usize { self.require_unique(type_key(rname).as_str())?; }
                        return Result::Ok(rt);
                    }
                }
                // A path never names a type parameter.
                let parameter = if segs.len() == 1usize { self.lookup_generic(last.as_str()) } else { Option::None };
                if let Option::Some(gt) = parameter {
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
                if self.ix.generic_aliases.contains_key(&last) {
                    let mut msg = String::from_str("unsupported generic type alias: ");
                    msg.push_str(last.as_str());
                    return Result::Err(SpecElabErr::UnsupportedType(msg));
                }
                if let Option::Some(aliased) = self.type_aliases.get(&last) {
                    let aliased_id = *aliased;
                    self.require_unique(type_key(last.as_str()).as_str())?;
                    return self.lower_type(ctx, srcs, ast, aliased_id, self_ty_opt, self_rec, next);
                }
                for i in 0usize..self.block_heads.len() {
                    if str_eq(last.as_str(), self.block_heads[i].0.as_str()) {
                        self.require_unique(type_key(last.as_str()).as_str())?;
                        return Result::Ok(self.block_heads[i].1);
                    }
                }
                if let Option::Some(tidx) = self.type_by_name.get(&last) {
                    let tidx_val = *tidx;
                    self.require_unique(type_key(last.as_str()).as_str())?;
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
                // Same order as HIR items, which Core0 field indices refer to.
                let order = record_field_order(fields);
                for oi in 0usize..order.len() {
                    let fi = order[oi];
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
        let outer_file = self.scope.cur_file;
        self.scope.cur_file = (&ast.items.as_slice()[(Id::from_raw(self.types[tidx].item_id)).as_usize()]).span.file.0;
        let res = self.elaborate_type_in_scope(ctx, srcs, ast, tidx);
        self.scope.cur_file = outer_file;
        res
    }

    fn elaborate_type_in_scope(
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
            return Result::Err(SpecElabErr::UnsupportedType(String::from_str("cyclic type definition not supported")));
        }
        let tname = self.types[tidx].name.clone();
        let ind_name = ctx.unit_child_name(tname.as_str());
        let cycle = self.type_cycle(srcs, ast, tidx);
        if cycle.len() > 1usize {
            self.elaborate_type_cycle(ctx, srcs, ast, cycle.as_slice())?;
            return Result::Ok(ind_name);
        }
        self.types[tidx].in_progress = true;

        if !self.uniform_params(srcs, ast, tidx, cycle.as_slice()) {
            self.types[tidx].in_progress = false;
            return Result::Err(SpecElabErr::UnsupportedType(String::from_str("non-uniform parameter in a recursive type")));
        }
        let rec_name = ctx.arena.name_str(ind_name, "rec");
        let g_mark = self.generic_ty_stack.len();
        let mut param_binds = Vec::<(NameId, FVarId, TermId)>::new();
        let mut ind_applied = ctx.arena.const_term(ind_name, &[]);
        let mut any_rec = false;
        let no_shared = Vec::<(NameId, FVarId, TermId)>::new();
        let res = self.type_ctor_metas(ctx, srcs, ast, tidx, ind_name, &mut param_binds, &mut ind_applied, &mut any_rec, no_shared.as_slice());
        let ctor_metas = match res {
            Result::Ok(m) => m,
            Result::Err(e) => {
                self.truncate_generics(g_mark);
                self.types[tidx].in_progress = false;
                return Result::Err(e);
            }
        };
        let is_struct = self.types[tidx].is_struct;

        if ctx.has_nested_field(ind_name, ctor_metas.as_slice()) {
            let mut members = Vec::<BlockMember>::with_capacity(1usize);
            members.push(BlockMember { key_id, ind_name, applied: ind_applied, is_struct, ctors: ctor_metas });
            if let Result::Err(e) = ctx.emit_nested_block(param_binds.as_slice(), members) {
                self.truncate_generics(g_mark);
                self.types[tidx].in_progress = false;
                return Result::Err(e);
            }
        } else {
            ctx.emit_inductive_from_metas(key_id, ind_name, rec_name, param_binds.as_slice(), ind_applied, is_struct, any_rec, ctor_metas);
        }
        let _ = ctx.induct_by_short.insert(tname.clone(), key_id);
        self.truncate_generics(g_mark);
        self.types[tidx].in_progress = false;
        self.types[tidx].emitted = true;
        Result::Ok(ind_name)
    }

    /// Lowers the constructors of type `tidx`, declared as `ind_name`, pushing its generics.
    fn type_ctor_metas(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        tidx: usize,
        ind_name: NameId,
        param_binds: &mut Vec<(NameId, FVarId, TermId)>,
        ind_applied: &mut TermId,
        any_rec: &mut bool,
        shared: &[(NameId, FVarId, TermId)],
    ) -> Result<Vec<CtorMeta>, SpecElabErr> with Alloc + div {
        let tname = self.types[tidx].name.clone();
        let item_id = self.types[tidx].item_id;
        let it = (&ast.items.as_slice()[(Id::from_raw(item_id)).as_usize()]);
        let mut ctor_metas = Vec::<CtorMeta>::new();
        match &it.kind {
            ItemKind::Struct(s) => {
                self.bind_ind_generics(ctx, srcs, s.generics.as_slice(), shared, param_binds, ind_applied);
                let mk_nm = ctx.arena.name_str(ind_name, "mk");
                let (fmetas, fnames) = self.lower_struct_body_fields(ctx, srcs, ast, &s.body, *ind_applied, tname.as_str(), any_rec)?;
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
                self.bind_ind_generics(ctx, srcs, e.generics.as_slice(), shared, param_binds, ind_applied);
                for vi in 0usize..e.variants.len() {
                    let var = &e.variants[vi];
                    let vstr = decl_ident_str(srcs, var.name);
                    let cnm = ctx.arena.name_str(ind_name, vstr.as_str());
                    let (fmetas, fnames) = self.lower_struct_body_fields(ctx, srcs, ast, &var.body, *ind_applied, tname.as_str(), any_rec)?;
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
            _ => return Result::Err(SpecElabErr::UnsupportedType(String::from_str("expected struct or enum"))),
        }
        Result::Ok(ctor_metas)
    }

    /// `tidx` and the types it is mutually recursive with, in declaration order.
    fn type_cycle(&self, srcs: &[String], ast: &AstArena, tidx: usize) -> Vec<usize> with Alloc + div {
        let reach = self.type_reach(srcs, ast, tidx);
        let mut out = Vec::<usize>::new();
        for t in 0usize..self.types.len() {
            let mut reached = false;
            for k in 0usize..reach.len() { if reach[k] == t { reached = true; } }
            if !reached { continue; }
            let back = self.type_reach(srcs, ast, t);
            let mut returns = false;
            for k in 0usize..back.len() { if back[k] == tidx { returns = true; } }
            if returns { out.push(t); }
        }
        out
    }

    /// `from` and the types its fields name, transitively.
    fn type_reach(&self, srcs: &[String], ast: &AstArena, from: usize) -> Vec<usize> with Alloc + div {
        let mut seen = Vec::<usize>::new();
        seen.push(from);
        let mut k: usize = 0usize;
        while k < seen.len() {
            self.field_type_refs(srcs, ast, seen[k], &mut seen);
            k += 1usize;
        }
        seen
    }

    /// Every type written in the fields of type `tidx`, arguments and alias expansions included.
    fn field_type_nodes(&self, srcs: &[String], ast: &AstArena, tidx: usize) -> Vec<TypeId> with Alloc + div {
        let it = (&ast.items.as_slice()[(Id::from_raw(self.types[tidx].item_id)).as_usize()]);
        let mut tys = Vec::<TypeId>::new();
        match &it.kind {
            ItemKind::Struct(s) => body_field_types(&s.body, &mut tys),
            ItemKind::Enum(e) => {
                for vi in 0usize..e.variants.len() { body_field_types(&e.variants[vi].body, &mut tys); }
            }
            _ => {}
        }
        let mut i: usize = 0usize;
        // The bound ends a cycle of type aliases.
        while i < tys.len() && i < 4096usize {
            let ty = (&ast.types.as_slice()[(tys[i]).as_usize()]);
            i += 1usize;
            match &ty.kind {
                TypeKind::Ref { inner, .. } => tys.push(*inner),
                TypeKind::Slice(elem) | TypeKind::Array(elem, _) => tys.push(*elem),
                TypeKind::Tuple(elems) => {
                    for j in 0usize..elems.len() { tys.push(elems[j]); }
                }
                TypeKind::GhostFn { params, ret } => {
                    for j in 0usize..params.len() { tys.push(params[j]); }
                    tys.push(*ret);
                }
                TypeKind::Path { path, .. } => {
                    if !path.segs.is_empty() {
                        if let Option::Some(arg_list) = &path.segs[path.segs.len() - 1usize].args {
                            for ai in 0usize..arg_list.len() {
                                if let GenericArgAst::TypeOrRow(ts, _) = &arg_list[ai] {
                                    if ts.len() == 1usize { tys.push(ts[0usize]); }
                                }
                            }
                        }
                    }
                    let last = type_path_last(srcs, path);
                    if let Option::Some(aliased) = self.type_aliases.get(&last) { tys.push(*aliased); }
                }
                _ => {}
            }
        }
        tys
    }

    /// Appends to `out` the types that the fields of type `tidx` name.
    fn field_type_refs(&self, srcs: &[String], ast: &AstArena, tidx: usize, out: &mut Vec<usize>) with Alloc + div {
        let it = (&ast.items.as_slice()[(Id::from_raw(self.types[tidx].item_id)).as_usize()]);
        let mut generics = Vec::<String>::new();
        match &it.kind {
            ItemKind::Struct(s) => generic_type_names(srcs, s.generics.as_slice(), &mut generics),
            ItemKind::Enum(e) => generic_type_names(srcs, e.generics.as_slice(), &mut generics),
            _ => {}
        }
        let tys = self.field_type_nodes(srcs, ast, tidx);
        for i in 0usize..tys.len() {
            if let TypeKind::Path { path, .. } = &ast.types.as_slice()[(tys[i]).as_usize()].kind {
                let last = type_path_last(srcs, path);
                let mut shadowed = is_builtin_type_name(last.as_str());
                for g in 0usize..generics.len() { if str_eq(generics[g].as_str(), last.as_str()) { shadowed = true; } }
                if shadowed { continue; }
                if let Option::Some(t) = self.type_by_name.get(&last) {
                    let mut have = false;
                    for k in 0usize..out.len() { if out[k] == *t { have = true; } }
                    if !have { out.push(*t); }
                }
            }
        }
    }

    /// The names of the type parameters of type `tidx`.
    fn type_param_names(&self, srcs: &[String], ast: &AstArena, tidx: usize) -> Vec<String> with Alloc {
        let it = (&ast.items.as_slice()[(Id::from_raw(self.types[tidx].item_id)).as_usize()]);
        let mut out = Vec::<String>::new();
        match &it.kind {
            ItemKind::Struct(s) => generic_type_names(srcs, s.generics.as_slice(), &mut out),
            ItemKind::Enum(e) => generic_type_names(srcs, e.generics.as_slice(), &mut out),
            _ => {}
        }
        out
    }

    /// Whether every `J<..>` in the fields of `I`, for `J` in `I`'s block, passes `I`'s type
    /// parameters in order, as Lean requires.
    fn uniform_params(&self, srcs: &[String], ast: &AstArena, tidx: usize, block: &[usize]) -> bool with Alloc + div {
        let params = self.type_param_names(srcs, ast, tidx);
        if params.is_empty() { return true; }
        let tys = self.field_type_nodes(srcs, ast, tidx);
        for i in 0usize..tys.len() {
            if let TypeKind::Path { path, .. } = &ast.types.as_slice()[(tys[i]).as_usize()].kind {
                let last = type_path_last(srcs, path);
                let mut of_block = false;
                for k in 0usize..block.len() { if str_eq(last.as_str(), self.types[block[k]].name.as_str()) { of_block = true; } }
                if !of_block || path.segs.is_empty() { continue; }
                if let Option::Some(arg_list) = &path.segs[path.segs.len() - 1usize].args {
                    // Type parameters come first, so the arguments line up by position.
                    for ai in 0usize..arg_list.len() {
                        if ai >= params.len() { break; }
                        let mut same = false;
                        if let GenericArgAst::TypeOrRow(ts, _) = &arg_list[ai] {
                            if ts.len() == 1usize {
                                if let TypeKind::Path { path: arg, .. } = &ast.types.as_slice()[(ts[0usize]).as_usize()].kind {
                                    same = str_eq(type_path_last(srcs, arg).as_str(), params[ai].as_str());
                                }
                            }
                        }
                        if !same { return false; }
                    }
                }
            }
        }
        true
    }

    /// Binds a declaration's type parameters: to `shared`, in order, inside a mutual block.
    fn bind_ind_generics(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        generics: &[GenericParamAst],
        shared: &[(NameId, FVarId, TermId)],
        param_binds: &mut Vec<(NameId, FVarId, TermId)>,
        ind_applied: &mut TermId,
    ) with Alloc {
        if shared.is_empty() {
            *ind_applied = self.push_ind_generics(ctx, srcs, generics, param_binds, *ind_applied);
            return;
        }
        let mut names = Vec::<String>::new();
        generic_type_names(srcs, generics, &mut names);
        for i in 0usize..names.len() {
            if i < shared.len() { self.generic_ty_stack.push((names[i].clone(), shared[i].2)); }
        }
    }

    /// Elaborates the mutually recursive types `cycle` as one inductive block.
    fn elaborate_type_cycle(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        cycle: &[usize],
    ) -> Result<(), SpecElabErr> with Alloc + div {
        // Lean gives a mutual block one parameter list.
        let arity = self.type_param_names(srcs, ast, cycle[0usize]).len();
        for k in 0usize..cycle.len() {
            let t = cycle[k];
            if self.types[t].in_progress {
                return Result::Err(SpecElabErr::UnsupportedType(String::from_str("cyclic type definition not supported")));
            }
            if self.type_param_names(srcs, ast, t).len() != arity {
                return Result::Err(SpecElabErr::UnsupportedType(String::from_str("mutually recursive types with different parameters")));
            }
            if !self.uniform_params(srcs, ast, t, cycle) {
                return Result::Err(SpecElabErr::UnsupportedType(String::from_str("non-uniform parameter in a recursive type")));
            }
        }
        let mark = self.block_heads.len();
        let g_mark = self.generic_ty_stack.len();
        let mut shared = Vec::<(NameId, FVarId, TermId)>::new();
        let first = (&ast.items.as_slice()[(Id::from_raw(self.types[cycle[0usize]].item_id)).as_usize()]);
        let unit = ctx.base.unit_ty;
        match &first.kind {
            ItemKind::Struct(s) => { let _ = self.push_ind_generics(ctx, srcs, s.generics.as_slice(), &mut shared, unit); }
            ItemKind::Enum(e) => { let _ = self.push_ind_generics(ctx, srcs, e.generics.as_slice(), &mut shared, unit); }
            _ => {}
        }
        self.truncate_generics(g_mark);
        for k in 0usize..cycle.len() {
            let t = cycle[k];
            let tname = self.types[t].name.clone();
            let ind_name = ctx.unit_child_name(tname.as_str());
            let mut head = ctx.arena.const_term(ind_name, &[]);
            for p in 0usize..shared.len() { head = ctx.arena.app(head, shared[p].2); }
            self.block_heads.push((tname, head));
            self.types[t].in_progress = true;
        }
        let res = self.type_cycle_members(ctx, srcs, ast, cycle, mark, shared.as_slice());
        while self.block_heads.len() > mark decreases self.block_heads.len() {
            let _ = self.block_heads.pop();
        }
        for k in 0usize..cycle.len() { self.types[cycle[k]].in_progress = false; }
        let members = res?;
        ctx.emit_nested_block(shared.as_slice(), members)?;
        for k in 0usize..cycle.len() {
            let t = cycle[k];
            let _ = ctx.induct_by_short.insert(self.types[t].name.clone(), self.types[t].key_id);
            self.types[t].emitted = true;
        }
        Result::Ok(())
    }

    fn type_cycle_members(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        cycle: &[usize],
        mark: usize,
        shared: &[(NameId, FVarId, TermId)],
    ) -> Result<Vec<BlockMember>, SpecElabErr> with Alloc + div {
        let mut members = Vec::<BlockMember>::with_capacity(cycle.len());
        for k in 0usize..cycle.len() {
            let t = cycle[k];
            let ind_name = ctx.unit_child_name(self.types[t].name.as_str());
            let outer_file = self.scope.cur_file;
            self.scope.cur_file = (&ast.items.as_slice()[(Id::from_raw(self.types[t].item_id)).as_usize()]).span.file.0;
            let g_mark = self.generic_ty_stack.len();
            let mut param_binds = Vec::<(NameId, FVarId, TermId)>::new();
            let mut ind_applied = self.block_heads[mark + k].1;
            let mut any_rec = false;
            let res = self.type_ctor_metas(ctx, srcs, ast, t, ind_name, &mut param_binds, &mut ind_applied, &mut any_rec, shared);
            self.truncate_generics(g_mark);
            self.scope.cur_file = outer_file;
            let ctors = res?;
            members.push(BlockMember { key_id: self.types[t].key_id, ind_name, applied: ind_applied, is_struct: self.types[t].is_struct, ctors });
        }
        Result::Ok(members)
    }

    // ---- Pass 2: Function & Const Definition Elaboration --------------------------------------------

    fn elaborate_fn_idx(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        fidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        let frame = self.ob.enter();
        // A function met while lowering a trait law is read as anywhere else.
        let (law_impl, law_stmt, stmt_file) = (self.trait_impl, self.trait_stmt, self.scope.stmt_file);
        self.trait_impl = Option::None;
        self.trait_stmt = false;
        self.scope.stmt_file = Option::None;
        let r = self.elaborate_fn_decl(ctx, srcs, ast, fidx);
        self.trait_impl = law_impl;
        self.trait_stmt = law_stmt;
        self.scope.stmt_file = stmt_file;
        self.ob.leave(frame);
        in_decl(r, self.fns[fidx].full_name.as_str())
    }

    fn elaborate_fn_decl(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        fidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        let self_ty = match &self.fns[fidx].self_type_name { Option::Some(s) => s.clone(), Option::None => String::new() };
        let file = (&ast.items.as_slice()[(Id::from_raw(self.fns[fidx].item_id)).as_usize()]).span.file.0;
        let (outer, outer_file) = self.set_scope(self_ty, file);
        let res = self.elaborate_fn_in_scope(ctx, srcs, ast, fidx);
        let _ = self.set_scope(outer, outer_file);
        res
    }

    fn elaborate_fn_in_scope(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        fidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        if self.is_family_fn(ast, fidx) { return self.family_ref(ctx, srcs, ast, fidx); }
        let key_id = self.fns[fidx].key_id;
        // Executable functions are NEVER elaborated from AstArena — strictly delegated to Core0 (`core_safety`).
        if !self.fns[fidx].is_ghost && !self.fns[fidx].is_const {
            if let Option::Some(n) = ctx.def_by_path.get(&self.fns[fidx].full_name) {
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
                let leaf = match self.cic_leaf.get(&u32::truncate(fidx)) { Option::Some(l) => l.clone(), Option::None => short_name.clone() };
                ctx.arena.name_str(st_nm, leaf.as_str())
            }
            Option::None => ctx.unit_child_name(short_name.as_str()),
        };

        let self_ty_cic = match &self_ty_name_opt {
            Option::Some(stn) => {
                if let Option::Some(tidx) = self.type_by_name.get(stn) {
                    let tidx_v = *tidx;
                    self.require_unique(type_key(stn.as_str()).as_str())?;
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
                self.ob.want = self.type_src(srcs, ast, c.ty, locs.as_slice());
                let cval = self.lower_expr(ctx, srcs, ast, c.value, as_prop, Option::Some(cty), &mut locs, Option::None, 48u32)?;
                self.finish_fn_def_record(ctx, fidx, key_id, def_cic_name, full_name, short_name, Vec::new(), cty, cty, cval, false)?;
                return Result::Ok(def_cic_name);
            }
        }

        // Extract FnItem (free or impl member).
        let mut dec_expr: Option<ExprId> = Option::None;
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
            for ci in 0u32..fn_ref.tail.clauses.len() {
                let cl = &ast.clauses.as_slice()[(fn_ref.tail.clauses.at(ci)).as_usize()];
                if cl.kind == ClauseKind::Decreases { dec_expr = Option::Some(cl.expr); }
            }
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
        let is_self_rec = block_mentions_fn(srcs, ast, fn_body_id, full_name.as_str(), short_name.as_str(), is_method_fn, self_ty_is_rec, 48u32);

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
                dec_expr,
            )
        } else {
            let mut locs = Vec::<AstLocal>::with_capacity(param_specs.len());
            for i in 0usize..param_specs.len() {
                locs.push(AstLocal {
                    name: param_specs[i].0.clone(),
                    fvar: param_specs[i].2,
                    term: param_specs[i].3,
                    ty: param_specs[i].4, src: self.ix.param_src(srcs, ast, &full_name, i),
                });
            }
            let hm = self.assume_pre(ctx, srcs, ast, &full_name, &mut locs);
            self.ob.expect(self.ix.result_src(srcs, ast, &full_name), SrcTy::Unknown);
            let r = self.lower_block_expr(ctx, srcs, ast, fn_body_id, as_prop, Option::Some(ret_ty_cic), &mut locs, Option::None, 48u32);
            self.ob.pop_hyps(hm);
            r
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
            def_val = self.bind_lam(ctx, param_specs[pi2].1, param_specs[pi2].4, param_specs[pi2].2, def_val);
        }
        let mut gi2 = gen_binds.len();
        while gi2 > 0usize decreases gi2 {
            gi2 -= 1usize;
            def_val = self.bind_lam(ctx, gen_binds[gi2].0, ctx.base.type0_ty, gen_binds[gi2].1, def_val);
        }

        // A generic fn has no theorem, but its clauses owe their calls' preconditions all the same.
        if !gen_binds.is_empty() {
            if let Option::Some(f) = fn_item_of(&ast.items.as_slice()[(Id::from_raw(item_id_raw)).as_usize()], mem_idx_opt) {
                let mut locs = Vec::<AstLocal>::with_capacity(param_specs.len());
                for i in 0usize..param_specs.len() {
                    locs.push(AstLocal { name: param_specs[i].0.clone(), fvar: param_specs[i].2, term: param_specs[i].3, ty: param_specs[i].4, src: self.ix.param_src(srcs, ast, &full_name, i) });
                }
                let frame = self.ob.enter();
                let mut ignored: Vec<TermId> = Vec::new();
                self.assume_ranges(ctx, srcs, ast, locs.as_slice(), &mut ignored, false);
                let r = self.lower_fn_pre(ctx, srcs, ast, &full_name, f, &mut locs);
                self.ob.leave(frame);
                if let Result::Err(e) = r {
                    self.truncate_generics(self.generic_ty_stack.len().saturating_sub(gen_binds.len()));
                    self.fns[fidx].in_progress = false;
                    return Result::Err(e);
                }
            }
        }

        self.truncate_generics(self.generic_ty_stack.len().saturating_sub(gen_binds.len()));

        let mut ptys = Vec::<TermId>::with_capacity(gen_binds.len() + param_specs.len());
        for _ in 0usize..gen_binds.len() {
            ptys.push(ctx.base.type0_ty);
        }
        for i in 0usize..param_specs.len() {
            ptys.push(param_specs[i].4);
        }
        self.finish_fn_def_record(ctx, fidx, key_id, def_cic_name, full_name.clone(), short_name, ptys, ret_ty_cic, def_ty, def_val, is_self_rec)?;
        if gen_binds.is_empty() {
            let frame = self.ob.enter();
            let r = self.prove_fn_ensures(ctx, srcs, ast, &full_name, item_id_raw, mem_idx_opt, def_cic_name, param_specs.as_slice(), ret_ty_cic, is_self_rec);
            self.ob.leave(frame);
            r?;
        } else if self.entry_has_ensures(ast, fidx) {
            return Result::Err(ghost_ensures_err(&full_name, "`ensures` on a generic ghost fn is not verified"));
        }
        Result::Ok(def_cic_name)
    }

    /// Whether the `fn` behind entry `fidx` has a call, an index, arithmetic or a cast, which owe
    /// obligations. One holding an `assert`, `calc` or `induction` is refused by the driver.
    fn entry_owes(&self, ast: &AstArena, fidx: usize) -> bool {
        let it = &ast.items.as_slice()[(Id::from_raw(self.fns[fidx].item_id)).as_usize()];
        let sp = match (&it.kind, self.fns[fidx].impl_member_idx) {
            (ItemKind::Impl(imp), Option::Some(mi)) => imp.members[mi].span,
            _ => it.span,
        };
        let stmts = ast.stmts.as_slice();
        for i in 0usize..stmts.len() {
            let s = stmts[i].span;
            if s.file == sp.file && s.lo >= sp.lo && s.hi <= sp.hi {
                if let StmtKind::Assert { .. } = &stmts[i].kind { return false; }
            }
        }
        let mut owes = false;
        let exprs = ast.exprs.as_slice();
        for i in 0usize..exprs.len() {
            let e = exprs[i].span;
            if e.file != sp.file || e.lo < sp.lo || e.hi > sp.hi { continue; }
            match &exprs[i].kind {
                ExprKind::Calc { .. } | ExprKind::Induction { .. } => return false,
                ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::Index { .. }
                | ExprKind::Cast { .. } => owes = true,
                ExprKind::Unary { op, .. } => {
                    if let UnOp::Neg = op { owes = true; }
                }
                ExprKind::Binary { op, .. } => {
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                        | BinOp::Shl | BinOp::Shr => owes = true,
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        owes
    }

    /// Whether the `fn` behind entry `fidx` declares an `ensures`, which must then be proved.
    fn entry_has_ensures(&self, ast: &AstArena, fidx: usize) -> bool {
        match fn_item_of(&ast.items.as_slice()[(Id::from_raw(self.fns[fidx].item_id)).as_usize()], self.fns[fidx].impl_member_idx) {
            Option::Some(f) => has_ensures(ast, f),
            Option::None => false,
        }
    }

    /// Lowers the `requires` clauses of `f` in order, the calls in each owing their preconditions
    /// under the earlier ones, and then its `decreases`, whose calls owe theirs under all of them.
    /// Assumes the clauses and returns the variable, term and proposition of each.
    fn lower_fn_pre(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        full: &String,
        f: &FnItem,
        locals: &mut Vec<AstLocal>,
    ) -> Result<Vec<(FVarId, TermId, TermId)>, SpecElabErr> with Alloc + div {
        let mut req_binds = Vec::<(FVarId, TermId, TermId)>::new();
        for ci in 0u32..f.tail.clauses.len() {
            let cl = &ast.clauses.as_slice()[(f.tail.clauses.at(ci)).as_usize()];
            if cl.kind != ClauseKind::Requires { continue; }
            let p = match self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), locals, Option::None, 36u32) {
                Result::Ok(p) => p,
                Result::Err(SpecElabErr::Obligation(m)) => return Result::Err(SpecElabErr::Obligation(m)),
                Result::Err(_) => return Result::Err(ghost_ensures_err(full, "ghost fn contract clause cannot be expressed")),
            };
            let (fh, ht) = ctx.fresh_fvar();
            req_binds.push((fh, ht, p));
            self.ob.assume_bound(fh, ht, p);
        }
        for ci in 0u32..f.tail.clauses.len() {
            let cl = &ast.clauses.as_slice()[(f.tail.clauses.at(ci)).as_usize()];
            if cl.kind != ClauseKind::Decreases { continue; }
            // The measure may be any number, so its arithmetic owes nothing.
            let (lenient, proof_steps) = (self.ob.lenient, self.ob.proof_steps);
            self.ob.lenient = true;
            self.ob.proof_steps = true;
            self.ob.calls_only = true;
            let m = self.lower_expr(ctx, srcs, ast, cl.expr, false, Option::None, locals, Option::None, 36u32);
            self.ob.lenient = lenient;
            self.ob.proof_steps = proof_steps;
            self.ob.calls_only = false;
            match m {
                Result::Ok(_) => {}
                Result::Err(SpecElabErr::Obligation(m)) => return Result::Err(SpecElabErr::Obligation(m)),
                Result::Err(_) => return Result::Err(ghost_ensures_err(full, "ghost fn `decreases` cannot be expressed")),
            }
        }
        Result::Ok(req_binds)
    }

    /// Proves the clauses of a ghost `fn`: the preconditions of the calls in its `requires` and
    /// `decreases`, and `<fn>.ensures` (strictly zero-axiom, by `List.rec`/`Nat.rec`/`prove_goal`).
    /// A clause that cannot be expressed or proved is an error: nothing else checks it.
    fn prove_fn_ensures(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        full: &String,
        item_id_raw: u32,
        mem_idx_opt: Option<usize>,
        def_cic_name: NameId,
        param_specs: &[(String, NameId, FVarId, TermId, TermId)],
        ret_ty: TermId,
        is_self_rec: bool,
    ) -> Result<(), SpecElabErr> with Alloc + div {
        let Option::Some(fn_ref) = fn_item_of(&ast.items.as_slice()[(Id::from_raw(item_id_raw)).as_usize()], mem_idx_opt) else { return Result::Ok(()); };
        if fn_ref.tail.clauses.len() == 0u32 { return Result::Ok(()); }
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
            locals.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fv, term: ft, ty: param_specs[pi].4, src: self.ix.param_src(srcs, ast, full, pi) });
            st.vars.push(VarBind { fvar: fv, term: ft, ty: param_specs[pi].4 });
            fn_call = ctx.arena.app(fn_call, ft);
        }
        if let Option::Some(rname) = ret_name_opt {
            let (rfv, _) = ctx.fresh_fvar();
            locals.push(AstLocal { name: rname, fvar: rfv, term: fn_call, ty: ret_ty, src: self.ix.result_src(srcs, ast, full) });
        }

        let mut ranges = Vec::<TermId>::new();
        self.assume_ranges(ctx, srcs, ast, locals.as_slice(), &mut ranges, true);
        let mut req_binds = self.lower_fn_pre(ctx, srcs, ast, full, fn_ref, &mut locals)?;
        for i in 0usize..req_binds.len() {
            ctx.assume_hyp(&mut st, req_binds[i].1, req_binds[i].2, 4u32);
        }
        let mut ens_props = Vec::<TermId>::new();
        for ci in 0u32..fn_ref.tail.clauses.len() {
            let cl = &ast.clauses.as_slice()[(fn_ref.tail.clauses.at(ci)).as_usize()];
            if cl.kind != ClauseKind::Ensures { continue; }
            let p = match self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut locals, Option::None, 36u32) {
                Result::Ok(p) => p,
                Result::Err(SpecElabErr::Obligation(m)) => return Result::Err(SpecElabErr::Obligation(m)),
                Result::Err(_) => return Result::Err(ghost_ensures_err(full, "ghost fn contract clause cannot be expressed")),
            };
            ens_props.push(p);
            let _ = self.ob.assume(ctx, p);
        }
        if ens_props.is_empty() {
            // Nothing to conclude, but the kernels still check the preconditions' proofs.
            if self.ob.pending().is_empty() { return Result::Ok(()); }
            let mut full_ty = ctx.base.true_ty;
            let mut pf = ctx.base.true_intro;
            let mut pi = pbinds.len();
            while pi > 0usize decreases pi {
                pi -= 1usize;
                full_ty = ctx.mk_forall_fv(pbinds[pi].1, BinderInfo::Default, pbinds[pi].4, pbinds[pi].2, full_ty);
                pf = self.bind_lam(ctx, pbinds[pi].1, pbinds[pi].4, pbinds[pi].2, pf);
            }
            let obs = self.ob.pending();
            pf = wrap_obligations(ctx, obs.as_slice(), pf)?;
            let wf_nm = ctx.arena.name_str(def_cic_name, "precondition_wf");
            ctx.record_thm(wf_nm, Vec::new(), full_ty, pf, true);
            return Result::Ok(());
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
            // A nested conjunction can exhaust the search depth: then prove each conjunct on its own.
            let mut st_whole = st.clone_state();
            pf_opt = match ctx.prove_goal(&mut st_whole, goal, 8u32) {
                Result::Ok(p) => Option::Some(p),
                Result::Err(_) => match self.prove_ind_step_conj(ctx, &mut st, goal, Option::None, 24u32) { Result::Ok(p) => Option::Some(p), Result::Err(_) => Option::None },
            };
        }
        if pf_opt.is_none() && !ranges.is_empty() {
            // The `ensures` may rest on the parameters' ranges: state them as premises.
            for i in 0usize..ranges.len() {
                let (fh, ht) = ctx.fresh_fvar();
                req_binds.push((fh, ht, ranges[i]));
                ctx.assume_hyp(&mut st, ht, ranges[i], 4u32);
            }
            pf_opt = match self.prove_ind_step_conj(ctx, &mut st, goal, Option::None, 24u32) { Result::Ok(p) => Option::Some(p), Result::Err(_) => Option::None };
        }
        let Option::Some(mut pf) = pf_opt else {
            name_locals(ctx, &locals);
            let mut notes = String::from_str("  in ");
            let place = ctx.diag.place(full.as_str(), NO_OFFSET);
            notes.push_str(place.as_str());
            notes.push_str("\n    goal: ");
            let text = ctx.goal_text(goal);
            notes.push_str(text.as_str());
            notes.push_str("\n");
            let more = ctx.diag.report(full.as_str());
            notes.push_str(more.as_str());
            let mut name = full.clone();
            name.push_str(".ensures");
            return Result::Err(SpecElabErr::ProofFailed { law_name: name, detail: String::from_str("unable to prove ghost fn `ensures`"), notes });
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
            pf = self.bind_lam(ctx, pbinds[pi].1, pbinds[pi].4, pbinds[pi].2, pf);
        }
        let obs = self.ob.pending();
        pf = wrap_obligations(ctx, obs.as_slice(), pf)?;
        let ens_nm = ctx.arena.name_str(def_cic_name, "ensures");
        ctx.record_thm(ens_nm, Vec::new(), full_ty, pf, true);
        ctx.register_fn_ensures(FnEnsuresMeta { fn_cic: def_cic_name, thm_name: ens_nm, thm_ty: full_ty, param_count: pbinds.len(), req_count: req_binds.len() });
        Result::Ok(())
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
        dec_expr: Option<ExprId>,
    ) -> Result<TermId, SpecElabErr> with Alloc + div {
        let blk = (&ast.blocks.as_slice()[(body_id).as_usize()]);
        let tail_id = match blk.tail {
            Option::Some(t) => t,
            Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("recursive fn missing tail expr"))),
        };
        let tail_expr = (&ast.exprs.as_slice()[(tail_id).as_usize()]);
        if let ExprKind::Match { arms, .. } = &tail_expr.kind {
            if let Option::Some(why) = spec_arms_refusal(srcs, ast, *arms) {
                return Result::Err(SpecElabErr::UnsupportedExpr(why));
            }
        }
        let full_s = String::from_str(full_name);
        let mut psrcs = Vec::<SrcTy>::with_capacity(param_specs.len());
        for i in 0usize..param_specs.len() {
            psrcs.push(self.ix.param_src(srcs, ast, &full_s, i));
        }
        // Every branch value must fit the declared result, which recursive calls are trusted to have.
        let rsrc = self.ix.result_src(srcs, ast, &full_s);

        // Cases 1, 1b and 3 lower the tail alone, so nothing may come before it.
        let bare = blk.stmts.len() == 0u32;
        if bare {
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

                            let decl = self.ind_decl(ikey);
                            for ci in 0usize..num_ctors {
                                let mut c_short = String::new();
                                let mut c_cic = NameId::ANONYMOUS;
                                let mut c_fields = Vec::<CtorFieldMeta>::new();
                                let mut c_fnames = Vec::<String>::new();
                                if let Option::Some(im) = ctx.inducts.get(&ikey) {
                                    c_short = im.ctors[ci].short_name.clone();
                                    c_cic = im.ctors[ci].cic_name;
                                    for fi in 0usize..im.ctors[ci].fields.len() {
                                        c_fields.push(im.ctors[ci].fields[fi].copy());
                                        c_fnames.push(im.ctors[ci].field_names[fi].clone());
                                    }
                                }
                                let (arm_expr, pat_names) = match find_ast_arm(srcs, ast, *arms, c_short.as_str(), c_fnames.as_slice()) {
                                    Option::Some(v) => v,
                                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive match in recursive fn"))),
                                };
                                // Fresh binders for constructor fields + IHs + other parameters!
                                let mut f_binds = Vec::<(NameId, FVarId, TermId, TermId, String)>::with_capacity(c_fields.len());
                                for fi in 0usize..c_fields.len() {
                                    let (fv, ft) = ctx.fresh_fvar();
                                    let vname = if fi < pat_names.len() { pat_names[fi].clone() } else { String::from_str("_") };
                                    f_binds.push((c_fields[fi].name, fv, ft, c_fields[fi].ty, vname));
                                }
                                let mut ih_binds = Vec::<(FVarId, TermId)>::new();
                                let mut ih_map = Vec::<(TermId, TermId)>::new();
                                let mut ih_locals = Vec::<AstLocal>::new();
                                for fi in 0usize..c_fields.len() {
                                    if c_fields[fi].is_rec {
                                        let (fv_ih, ih_t) = ctx.fresh_fvar();
                                        ih_binds.push((fv_ih, ho_ty));
                                        ih_map.push((f_binds[fi].2, ih_t));
                                        ih_locals.push(AstLocal { name: String::from_str("_ind_ih"), fvar: fv_ih, term: ih_t, ty: ho_ty, src: SrcTy::Unknown });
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
                                        ty: f_binds[fi].3, src: self.field_src(srcs, ast, decl, c_short.as_str(), fi),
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
                                            ty: param_specs[oi2].4, src: psrcs[oi2],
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
                                    measure: Option::None,
                                };
                                // `requires` holds on this arm, with the matched parameter replaced by the constructor.
                                let mut cval = ctx.arena.const_term(c_cic, &[]);
                                for pi in 0usize..num_params {
                                    if pi < sargs.len() {
                                        cval = ctx.arena.app(cval, sargs[pi]);
                                    }
                                }
                                for fi in 0usize..f_binds.len() {
                                    cval = ctx.arena.app(cval, f_binds[fi].2);
                                }
                                let (dfv, _) = ctx.fresh_fvar();
                                locs.push(AstLocal { name: param_specs[rec_pidx].0.clone(), fvar: dfv, term: cval, ty: scrut_ty, src: psrcs[rec_pidx] });
                                let hm = self.assume_pre(ctx, srcs, ast, &full_s, &mut locs);
                                let _ = locs.pop();
                                self.ob.expect(rsrc, SrcTy::Unknown);
                                let mut minor = self.lower_expr(ctx, srcs, ast, arm_expr, as_prop, Option::Some(ret_ty), &mut locs, Option::Some(&rctx), 44u32)?;
                                self.ob.pop_hyps(hm);
                                let mut oi3 = other_binds.len();
                                while oi3 > 0usize decreases oi3 {
                                    oi3 -= 1usize;
                                    minor = self.bind_lam(ctx, other_binds[oi3].0, other_binds[oi3].3, other_binds[oi3].1, minor);
                                }
                                let mut ii = ih_binds.len();
                                while ii > 0usize decreases ii {
                                    ii -= 1usize;
                                    minor = self.bind_lam(ctx, ctx.base.nm_ih, ih_binds[ii].1, ih_binds[ii].0, minor);
                                }
                                let mut fi2 = f_binds.len();
                                while fi2 > 0usize decreases fi2 {
                                    fi2 -= 1usize;
                                    minor = self.bind_lam(ctx, f_binds[fi2].0, f_binds[fi2].3, f_binds[fi2].1, minor);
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
                                        let (d0, d1) = (self.ind_decl(k0), self.ind_decl(k1));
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
                                                let mut fn1 = Vec::<String>::new();
                                                if let Option::Some(im) = ctx.inducts.get(&k1) {
                                                    s1 = im.ctors[c1].short_name.clone();
                                                    for fi in 0usize..im.ctors[c1].fields.len() { f1.push(im.ctors[c1].fields[fi].copy()); fn1.push(im.ctors[c1].field_names[fi].clone()); }
                                                }
                                                let (arm_e, p0_names, p1_names) = match find_ast_tuple2_arm(srcs, ast, *arms, s0.as_str(), s1.as_str(), fn0.as_slice(), fn1.as_slice()) {
                                                    Option::Some(v) => v,
                                                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive tuple match in recursive fn"))),
                                                };
                                                let mut locs = Vec::<AstLocal>::new();
                                                let mut ih_map = Vec::<(TermId, TermId)>::new();
                                                for fi in 0usize..fb0.len() {
                                                    let vn = if fi < p0_names.len() { p0_names[fi].clone() } else { String::from_str("_") };
                                                    locs.push(AstLocal { name: vn.clone(), fvar: fb0[fi].1, term: fb0[fi].2, ty: fb0[fi].3, src: self.field_src(srcs, ast, d0, s0.as_str(), fi) });
                                                    for k in 0usize..ih_by_fidx.len() {
                                                        if ih_by_fidx[k].0 == fi {
                                                            ih_map.push((fb0[fi].2, ih_by_fidx[k].1));
                                                        }
                                                    }
                                                }
                                                for oi2 in 0usize..other_binds.len() {
                                                    let idx_o = other_binds[oi2].0;
                                                    locs.push(AstLocal {
                                                        name: param_specs[idx_o].0.clone(),
                                                        fvar: other_binds[oi2].2,
                                                        term: other_binds[oi2].3,
                                                        ty: other_binds[oi2].4, src: psrcs[idx_o],
                                                    });
                                                }
                                                let mut fb1 = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(f1.len());
                                                for fi in 0usize..f1.len() {
                                                    let (fv, ft) = ctx.fresh_fvar();
                                                    fb1.push((f1[fi].name, fv, ft, f1[fi].ty));
                                                    if fi < p1_names.len() && !str_eq(p1_names[fi].as_str(), "_") {
                                                        locs.push(AstLocal { name: p1_names[fi].clone(), fvar: fv, term: ft, ty: f1[fi].ty, src: self.field_src(srcs, ast, d1, s1.as_str(), fi) });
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
                                                    measure: Option::None,
                                                };
                                                let hm = self.assume_pre(ctx, srcs, ast, &full_s, &mut locs);
                                                self.ob.expect(rsrc, SrcTy::Unknown);
                                                let mut body = self.lower_expr(ctx, srcs, ast, arm_e, as_prop, Option::Some(ret_ty), &mut locs, Option::Some(&rctx), 44u32)?;
                                                self.ob.pop_hyps(hm);
                                                for fi in 0usize..f1.len() {
                                                    if f1[fi].is_rec {
                                                        let (fih, _) = ctx.fresh_fvar();
                                                        body = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ret_ty, fih, body);
                                                    }
                                                }
                                                let mut fi2 = fb1.len();
                                                while fi2 > 0usize decreases fi2 {
                                                    fi2 -= 1usize;
                                                    body = self.bind_lam(ctx, fb1[fi2].0, fb1[fi2].3, fb1[fi2].1, body);
                                                }
                                                inner = ctx.arena.app(inner, body);
                                            }
                                            let mut m0 = ctx.arena.app(inner, p1_term);
                                            let mut oi3 = other_binds.len();
                                            while oi3 > 0usize decreases oi3 {
                                                oi3 -= 1usize;
                                                m0 = self.bind_lam(ctx, other_binds[oi3].1, other_binds[oi3].4, other_binds[oi3].2, m0);
                                            }
                                            let mut ii = ih_binds.len();
                                            while ii > 0usize decreases ii {
                                                ii -= 1usize;
                                                m0 = self.bind_lam(ctx, ctx.base.nm_ih, ih_binds[ii].1, ih_binds[ii].0, m0);
                                            }
                                            let mut fi2 = fb0.len();
                                            while fi2 > 0usize decreases fi2 {
                                                fi2 -= 1usize;
                                                m0 = self.bind_lam(ctx, fb0[fi2].0, fb0[fi2].3, fb0[fi2].1, m0);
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
                nil_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fm, term: nil_val, ty: list_ty, src: psrcs[pi] });
                let nil_other = rec_push_other_params(ctx, param_specs, psrcs.as_slice(), Option::Some(pi), &mut nil_locs);
                let nil_rctx = AstRecCtx {
                    fn_full_name: String::from_str(full_name),
                    fn_short_name: String::from_str(short_name),
                    rec_param_idx: pi,
                    rec_param_name: param_specs[pi].0.clone(),
                    ih_by_var: Vec::new(),
                    list_rec: Option::Some((param_specs[pi].0.clone(), nil_val, nil_val, elem_ty, nil_val, true)),
                    nat_rec: Option::None,
                    fuel_rec: Option::None,
                    measure: Option::None,
                };
                let snap = self.ob.snapshot();
                let hn = self.assume_pre(ctx, srcs, ast, &full_s, &mut nil_locs);
                self.ob.expect(rsrc, SrcTy::Unknown);
                match self.lower_block_expr(ctx, srcs, ast, body_id, as_prop, Option::Some(ret_ty), &mut nil_locs, Option::Some(&nil_rctx), 44u32) {
                    Result::Err(e) => {
                        self.ob.restore(snap);
                        last_list_err = Option::Some(e);
                    }
                    Result::Ok(nil_br_raw) => {
                        self.ob.pop_hyps(hn);
                        let nil_br = rec_wrap_other_lams(&mut self.ob, ctx, nil_other.as_slice(), nil_br_raw);
                        let (fh, h_t) = ctx.fresh_fvar();
                        let (ft, tl_t) = ctx.fresh_fvar();
                        let (fih, ih_t) = ctx.fresh_fvar();
                        let cons_val = ctx.mk_app3(ctx.base.list_cons_0, elem_ty, h_t, tl_t);
                        let mut cons_locs = Vec::<AstLocal>::new();
                        let hsrc = match psrcs[pi] {
                            SrcTy::Seq(t, _) => self.type_src(srcs, ast, t, nil_locs.as_slice()),
                            _ => SrcTy::Unknown,
                        };
                        cons_locs.push(AstLocal { name: String::from_str("_list_h"), fvar: fh, term: h_t, ty: elem_ty, src: hsrc });
                        cons_locs.push(AstLocal { name: String::from_str("_list_tl"), fvar: ft, term: tl_t, ty: list_ty, src: psrcs[pi] });
                        cons_locs.push(AstLocal { name: String::from_str("_list_ih"), fvar: fih, term: ih_t, ty: ho_ty, src: SrcTy::Unknown });
                        cons_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: ft, term: cons_val, ty: list_ty, src: psrcs[pi] });
                        let cons_other = rec_push_other_params(ctx, param_specs, psrcs.as_slice(), Option::Some(pi), &mut cons_locs);
                        let cons_rctx = AstRecCtx {
                            fn_full_name: String::from_str(full_name),
                            fn_short_name: String::from_str(short_name),
                            rec_param_idx: pi,
                            rec_param_name: param_specs[pi].0.clone(),
                            ih_by_var: Vec::new(),
                            list_rec: Option::Some((param_specs[pi].0.clone(), h_t, tl_t, elem_ty, ih_t, false)),
                            nat_rec: Option::None,
                            fuel_rec: Option::None,
                            measure: Option::None,
                        };
                        let hc = self.assume_pre(ctx, srcs, ast, &full_s, &mut cons_locs);
                        self.ob.expect(rsrc, SrcTy::Unknown);
                        match self.lower_block_expr(ctx, srcs, ast, body_id, as_prop, Option::Some(ret_ty), &mut cons_locs, Option::Some(&cons_rctx), 44u32) {
                            Result::Err(e) => {
                                self.ob.restore(snap);
                                last_list_err = Option::Some(e);
                            }
                            Result::Ok(cons_br_raw) => {
                                self.ob.pop_hyps(hc);
                                let mut cons_br = rec_wrap_other_lams(&mut self.ob, ctx, cons_other.as_slice(), cons_br_raw);
                                cons_br = self.bind_lam(ctx, ctx.base.nm_ih, ho_ty, fih, cons_br);
                                cons_br = self.bind_lam(ctx, ctx.base.nm_t, list_ty, ft, cons_br);
                                cons_br = self.bind_lam(ctx, ctx.base.nm_x, elem_ty, fh, cons_br);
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
                    ExprKind::Lit(LitAst::Int { neg: false, data }) => lit_is(srcs, *data, 0u64),
                    _ => false,
                };
                if rhs_is_zero && bare {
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
                                z_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fm, term: ctx.arena.nat_lit(0u64), ty: nat, src: psrcs[pi] });
                                let z_other = rec_push_other_params(ctx, param_specs, psrcs.as_slice(), Option::Some(pi), &mut z_locs);
                                let hz = self.assume_pre(ctx, srcs, ast, &full_s, &mut z_locs);
                                self.ob.expect(rsrc, SrcTy::Unknown);
                                let z_br_raw = self.lower_block_expr(ctx, srcs, ast, *then_block, as_prop, Option::Some(ret_ty), &mut z_locs, Option::None, 44u32)?;
                                self.ob.pop_hyps(hz);
                                let z_br = rec_wrap_other_lams(&mut self.ob, ctx, z_other.as_slice(), z_br_raw);
                                let (fk, k_t) = ctx.fresh_fvar();
                                let (fih, ih_t) = ctx.fresh_fvar();
                                let sk_t = ctx.arena.app(ctx.base.nat_succ, k_t);
                                let mut s_locs = Vec::<AstLocal>::new();
                                s_locs.push(AstLocal { name: String::from_str("_nat_k"), fvar: fk, term: k_t, ty: nat, src: SrcTy::Nat });
                                s_locs.push(AstLocal { name: String::from_str("_nat_ih"), fvar: fih, term: ih_t, ty: ho_ty, src: SrcTy::Unknown });
                                s_locs.push(AstLocal { name: param_specs[pi].0.clone(), fvar: fk, term: sk_t, ty: nat, src: psrcs[pi] });
                                let s_other = rec_push_other_params(ctx, param_specs, psrcs.as_slice(), Option::Some(pi), &mut s_locs);
                                let rctx = AstRecCtx {
                                    fn_full_name: String::from_str(full_name),
                                    fn_short_name: String::from_str(short_name),
                                    rec_param_idx: pi,
                                    rec_param_name: param_specs[pi].0.clone(),
                                    ih_by_var: Vec::new(),
                                    list_rec: Option::None,
                                    nat_rec: Option::Some((param_specs[pi].0.clone(), k_t, ih_t, false)),
                                    fuel_rec: Option::None,
                                    measure: Option::None,
                                };
                                let hs = self.assume_pre(ctx, srcs, ast, &full_s, &mut s_locs);
                                self.ob.expect(rsrc, SrcTy::Unknown);
                                let s_br_raw = self.lower_expr(ctx, srcs, ast, *else_eid, as_prop, Option::Some(ret_ty), &mut s_locs, Option::Some(&rctx), 44u32)?;
                                self.ob.pop_hyps(hs);
                                let mut s_br = rec_wrap_other_lams(&mut self.ob, ctx, s_other.as_slice(), s_br_raw);
                                s_br = self.bind_lam(ctx, ctx.base.nm_ih, ho_ty, fih, s_br);
                                s_br = self.bind_lam(ctx, ctx.base.nm_x, nat, fk, s_br);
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
            // The measure is the `decreases` expression where there is one.
            let mut meas_opt: Option<TermId> = Option::None;
            if let Option::Some(d) = dec_expr {
                let mut d_locs = Vec::<AstLocal>::with_capacity(param_specs.len());
                for i in 0usize..param_specs.len() {
                    d_locs.push(AstLocal { name: param_specs[i].0.clone(), fvar: param_specs[i].2, term: param_specs[i].3, ty: param_specs[i].4, src: psrcs[i] });
                }
                // Any natural number will do: the calls are what must be shown to lower it.
                let (lenient, proof_steps) = (self.ob.lenient, self.ob.proof_steps);
                self.ob.lenient = true;
                self.ob.proof_steps = true;
                let m = self.lower_expr(ctx, srcs, ast, d, false, Option::Some(nat), &mut d_locs, Option::None, 44u32);
                self.ob.lenient = lenient;
                self.ob.proof_steps = proof_steps;
                let mt = m?;
                if self.infer_ast_term_ty(ctx, mt, d_locs.as_slice()) != nat {
                    return Result::Err(SpecElabErr::Obligation(String::from_str("a recursive ghost fn needs a `decreases` that is a natural number")));
                }
                meas_opt = Option::Some(mt);
                fuel_t_opt = Option::Some(ctx.mk_app2(ctx.base.nat_add, ctx.arena.nat_lit(1u64), mt));
            }
            // Else the last `Nat` parameter (e.g. `denote_level(nodes, id)`), else sum of all `List` parameter lengths!
            // Use `Nat.add 1 p` (not `Nat.succ p`) so symbolic `p` stays compact in WHNF while concrete `p` evaluates in O(1)!
            let mut pi = param_specs.len();
            while meas_opt.is_none() && pi > 0usize decreases pi {
                pi -= 1usize;
                if param_specs[pi].4 == nat {
                    meas_opt = Option::Some(param_specs[pi].3);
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
                    meas_opt = Option::Some(s);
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
                    s_locs.push(AstLocal { name: String::from_str("_fuel"), fvar: ffuel, term: fuel_fv_t, ty: nat, src: SrcTy::Unknown });
                    s_locs.push(AstLocal { name: String::from_str("_fuel_ih"), fvar: fih, term: ih_t, ty: ho_ty, src: SrcTy::Unknown });
                    let s_params = rec_push_other_params(ctx, param_specs, psrcs.as_slice(), Option::None, &mut s_locs);
                    let measure = match meas_opt {
                        Option::Some(m) => {
                            let mut here = m;
                            let mut fvs = Vec::<FVarId>::with_capacity(param_specs.len());
                            for i in 0usize..param_specs.len() {
                                here = ctx.subst_fvar(here, param_specs[i].2, s_locs[i + 2usize].term);
                                fvs.push(param_specs[i].2);
                            }
                            Option::Some((here, m, fvs))
                        }
                        Option::None => Option::None,
                    };
                    let rctx = AstRecCtx {
                        fn_full_name: String::from_str(full_name),
                        fn_short_name: String::from_str(short_name),
                        rec_param_idx: 0usize,
                        rec_param_name: String::new(),
                        ih_by_var: Vec::new(),
                        list_rec: Option::None,
                        nat_rec: Option::None,
                        fuel_rec: Option::Some(ih_t),
                        measure,
                    };
                    let snap = self.ob.snapshot();
                    let hs = self.assume_pre(ctx, srcs, ast, &full_s, &mut s_locs);
                    self.ob.expect(rsrc, SrcTy::Unknown);
                    match self.lower_block_expr(ctx, srcs, ast, body_id, as_prop, Option::Some(ret_ty), &mut s_locs, Option::Some(&rctx), 44u32) {
                        Result::Ok(s_br_raw) => {
                            self.ob.pop_hyps(hs);
                            let mut s_br = rec_wrap_other_lams(&mut self.ob, ctx, s_params.as_slice(), s_br_raw);
                            s_br = self.bind_lam(ctx, ctx.base.nm_ih, ho_ty, fih, s_br);
                            s_br = self.bind_lam(ctx, ctx.base.nm_x, nat, ffuel, s_br);
                            let res = ctx.mk_app4(ctx.base.nat_rec_1, mot, z_br, s_br, fuel_t);
                            return Result::Ok(rec_apply_other_args(ctx, param_specs, Option::None, res));
                        }
                        Result::Err(SpecElabErr::Obligation(m)) => return Result::Err(SpecElabErr::Obligation(m)),
                        Result::Err(_) => self.ob.restore(snap),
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
            vars.push(VarBind { fvar: locals[i].fvar, term: locals[i].term, ty: locals[i].ty });
        }
        term_ty(ctx, t, vars.as_slice())
    }

    /// Source type of `eid` under the source types of `locals`.
    fn src_ty(&self, srcs: &[String], ast: &AstArena, eid: ExprId, locals: &[AstLocal]) -> SrcTy with Alloc + div {
        let mut env = src_env(locals);
        self.ix.expr_src(srcs, ast, eid, &mut env, src_self(locals), 32u32)
    }

    fn type_src(&self, srcs: &[String], ast: &AstArena, tid: TypeId, locals: &[AstLocal]) -> SrcTy with Alloc + div {
        self.ix.src_of_type(srcs, ast, tid, src_self(locals), 32u32)
    }

    /// Source declaration behind the emitted inductive `ikey`.
    fn ind_decl(&self, ikey: u32) -> Option<usize> with Alloc {
        for t in 0usize..self.types.len() {
            if self.types[t].key_id == ikey {
                return self.ix.decl_of(self.types[t].name.as_str());
            }
        }
        Option::None
    }

    fn field_src(&self, srcs: &[String], ast: &AstArena, decl: Option<usize>, ctor: &str, i: usize) -> SrcTy with Alloc + div {
        match decl {
            Option::Some(d) => self.ix.ctor_field_src(srcs, ast, d, ctor, i),
            Option::None => SrcTy::Unknown,
        }
    }

    /// A value flowing into a machine-typed slot must be representable in it.
    fn range_check(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        t: TermId,
        locals: &[AstLocal],
        bits: u32,
        signed: bool,
    ) -> Result<(), SpecElabErr> with Alloc + div {
        let t_ty = self.infer_ast_term_ty(ctx, t, locals);
        if t_ty != ctx.base.nat_ty && t_ty != ctx.base.int_ty {
            return Result::Ok(());
        }
        let mut env = src_env(locals);
        if self.ix.fits(srcs, ast, eid, bits, signed, &mut env, src_self(locals), 32u32) {
            // By-construction bounds cover magnitudes: an `Int` quotient or remainder may still be
            // negative, which an unsigned slot does not admit.
            if !signed && t_ty == ctx.base.int_ty {
                let _ = coerce_nat(&mut self.ob, ctx, t)?;
            }
            return Result::Ok(());
        }
        range_ob(&mut self.ob, ctx, t, t_ty == ctx.base.int_ty, bits, signed)
    }

    /// Lowers `eid` under the additional path condition `cond`.
    fn lower_under(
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
        cond: TermId,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        let mark = self.ob.assume(ctx, cond);
        let r = self.lower_expr(ctx, srcs, ast, eid, as_prop, expected_ty, locals, rec_ctx, limit);
        self.ob.pop_hyps(mark);
        r
    }

    /// The `Nat.rec` predecessor for `k - 1` on the recursion variable `k`.
    fn rec_pred(&self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, lhs: ExprId, rhs: ExprId, locals: &[AstLocal], rec_ctx: Option<&AstRecCtx>) -> Option<TermId> with Alloc {
        if let Option::Some(rc) = rec_ctx {
            if let Option::Some((kname, pred_t, _, _)) = &rc.nat_rec {
                if let ExprKind::Path(lp) = &ast.exprs.as_slice()[(lhs).as_usize()].kind {
                    let whole = ctx.arena.app(ctx.base.nat_succ, *pred_t);
                    if str_eq(type_path_last(srcs, lp).as_str(), kname.as_str()) && expr_is_lit(srcs, ast, rhs, 1u64)
                        && names_term(locals, kname.as_str(), whole) {
                        return Option::Some(*pred_t);
                    }
                }
            }
        }
        Option::None
    }

    /// A comparison operand: a `Nat` subtraction that may be negative stays a difference, so the
    /// comparison is stated exactly over the integers.
    fn lower_side(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        expected_ty: Option<TermId>,
        hint: SrcTy,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<(CmpSide, TermId), SpecElabErr> with Alloc + div
        decreases limit
    {
        if let Option::Some((a, b)) = sub_operands(ast, eid) {
            // A machine subtraction is the machine operation, never a mathematical difference.
            let la = self.src_ty(srcs, ast, a, locals.as_slice());
            let lb = self.src_ty(srcs, ast, b, locals.as_slice());
            if is_math_arith(la, lb, hint) && self.rec_pred(ctx, srcs, ast, a, b, locals.as_slice(), rec_ctx).is_none() {
                let want_int = expected_ty == Option::Some(ctx.base.int_ty);
                let exp = if want_int { expected_ty } else { Option::None };
                self.ob.hint = hint;
                let x = self.lower_expr(ctx, srcs, ast, a, false, exp, locals, rec_ctx, limit)?;
                let xt = self.infer_ast_term_ty(ctx, x, locals.as_slice());
                self.ob.hint = hint;
                let y = self.lower_expr(ctx, srcs, ast, b, false, exp, locals, rec_ctx, limit)?;
                let yt = self.infer_ast_term_ty(ctx, y, locals.as_slice());
                if !want_int && xt != ctx.base.int_ty && yt != ctx.base.int_ty {
                    if sub_is_nat(&mut self.ob, ctx, x, y) {
                        return Result::Ok((CmpSide::Val(ctx.mk_app2(ctx.base.nat_sub, x, y)), ctx.base.nat_ty));
                    }
                    return Result::Ok((CmpSide::Diff(x, y), ctx.base.nat_ty));
                }
                let xi = to_int(ctx, x, xt == ctx.base.int_ty);
                let yi = to_int(ctx, y, yt == ctx.base.int_ty);
                ctx.ensure_int_arith_helpers();
                return Result::Ok((CmpSide::Val(ctx.mk_app2(ctx.helpers.int_sub_def, xi, yi)), ctx.base.int_ty));
            }
        }
        self.ob.hint = hint;
        let t = self.lower_expr(ctx, srcs, ast, eid, false, expected_ty, locals, rec_ctx, limit)?;
        let ty = self.infer_ast_term_ty(ctx, t, locals.as_slice());
        Result::Ok((CmpSide::Val(t), ty))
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
        let (want, hint) = self.ob.take();
        // Only the function value itself is told that its applications are checked.
        let checked = self.fn_checked;
        self.fn_checked = checked && names_value(ast, eid);
        if !names_value(ast, eid) {
            self.fn_args = (SrcTy::Unknown, SrcTy::Unknown);
        }
        self.built_term = Option::None;
        self.ranged_term = Option::None;
        let t = self.lower_expr_raw(ctx, srcs, ast, eid, as_prop, expected_ty, locals, rec_ctx, limit, want, hint)?;
        if self.ob.collect {
            if let ExprKind::Call { .. } | ExprKind::MethodCall { .. } = &ast.exprs.as_slice()[(eid).as_usize()].kind {
                self.law_calls.push(eid.as_usize());
            }
        }
        // Forwarding forms convert at their leaves, under the leaf's path condition.
        if as_prop || forwards_want(ast, eid) {
            return Result::Ok(t);
        }
        let ranged = match self.ranged_term {
            Option::Some((r, bits, signed)) => if r == t { Option::Some(SrcTy::Word(bits, signed)) } else { Option::None },
            Option::None => Option::None,
        };
        let t_ty = self.infer_ast_term_ty(ctx, t, locals.as_slice());
        let t = coerce(&mut self.ob, ctx, t, t_ty, expected_ty)?;
        let built_term = self.built_term;
        if let SrcTy::Word(bits, signed) = want {
            let within = match ranged { Option::Some(s) => src_within(s, bits, signed), Option::None => false };
            if !within {
                self.range_check(ctx, srcs, ast, eid, t, locals.as_slice(), bits, signed)?;
            }
        } else {
            self.compound_check(ctx, srcs, ast, eid, t, locals.as_slice(), want, rec_ctx, limit)?;
        }
        if !checked && !self.ob.lenient {
            self.check_fn_escape(srcs, ast, eid, locals.as_slice(), want)?;
        }
        self.built_term = built_term;
        Result::Ok(t)
    }

    fn lower_expr_raw(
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
        want: SrcTy,
        hint: SrcTy,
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
            ExprKind::Lit(LitAst::Int { neg, data }) => int_lit(ctx, srcs, *neg, *data, expected_ty),
            ExprKind::Lit(LitAst::Str(sp)) => {
                let s = unquote_str_lit(srcs, *sp);
                Result::Ok(ctx.arena.str_lit(s.as_str()))
            }
            ExprKind::Block(bid) => {
                self.ob.expect(want, hint);
                self.lower_block_expr(ctx, srcs, ast, *bid, as_prop, expected_ty, locals, rec_ctx, next)
            }
            ExprKind::Cast { expr, target } => {
                let mut segs = Vec::<String>::with_capacity(target.segs.len());
                for i in 0usize..target.segs.len() { segs.push(path_seg_str(srcs, target.segs[i])); }
                self.require_plain_path(segs.as_slice(), 1usize)?;
                let to = self.ix.cast_target(srcs, ast, target);
                self.lower_cast(ctx, srcs, ast, *expr, to, false, locals, rec_ctx, next)
            }
            ExprKind::Path(p) => {
                let checked = self.fn_checked;
                self.fn_checked = false;
                if let Option::Some(fe) = self.path_fn_value(srcs, ast, eid, p, locals.as_slice()) {
                    // A function value of an executable function would skip its boundary conversion.
                    if let Option::Some(i) = self.fn_item_of_path(srcs, p) {
                        if fe == eid {
                            let (bits, ret_bits) = self.exec_boundary(srcs, ast, i)?;
                            let mut signed = ret_bits != 0u32;
                            for k in 0usize..bits.len() {
                                signed = signed || bits[k] != 0u32;
                            }
                            if signed {
                                return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("executable function with signed values used as a value")));
                            }
                        }
                    }
                    let scope = self.scope_of(srcs, ast, eid, locals.as_slice());
                    self.check_fn_value(srcs, ast, fe, want, checked, locals.as_slice(), scope)?;
                }
                self.lower_path_expr(ctx, srcs, ast, p, as_prop, expected_ty, locals.as_slice())
            }
            ExprKind::Array(elems) => {
                let mut elem_ty_opt: Option<TermId> = match expected_ty {
                    Option::Some(et) => {
                        let (eh, ea) = ctx.unfold_app_head(et);
                        if eh == ctx.base.list_0 && ea.len() == 1usize { Option::Some(ea[0usize]) } else { Option::None }
                    }
                    Option::None => Option::None,
                };
                let elem_src = self.ix.elem_src(srcs, ast, want, src_self(locals.as_slice()));
                let mut vals = Vec::<TermId>::with_capacity(elems.len());
                for ei in 0usize..elems.len() {
                    self.ob.want = elem_src;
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
                    self.ob.expect(want, hint);
                    return self.lower_expr(ctx, srcs, ast, args[0usize].expr, as_prop, expected_ty, locals, rec_ctx, next);
                }
                ctx.ensure_prod_inductive();
                let mut vals = Vec::<TermId>::with_capacity(args.len());
                let mut tys = Vec::<TermId>::with_capacity(args.len());
                for i in 0usize..args.len() {
                    // Without an expected type the element is checked against its own: projections
                    // rely on it.
                    let mut ew = self.ix.tup_elem(srcs, ast, want, i);
                    if ew == SrcTy::Unknown {
                        ew = self.relied_src(srcs, ast, args[i].expr, locals.as_slice());
                    }
                    self.ob.want = ew;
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
                self.ob.want = self.relied_src(srcs, ast, *base, locals.as_slice());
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
                self.ob.want = self.relied_src(srcs, ast, *base, locals.as_slice());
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
                let ty_name = self.types[tidx].name.clone();
                self.require_unique(type_key(ty_name.as_str()).as_str())?;
                let ind_nm = self.elaborate_type_idx(ctx, srcs, ast, tidx)?;
                let ikey = self.types[tidx].key_id;
                let decl = self.ind_decl(ikey);
                let base_t_opt = match base {
                    Option::Some(be) => {
                        self.ob.want = match decl {
                            Option::Some(d) => SrcTy::Named(d),
                            Option::None => SrcTy::Unknown,
                        };
                        Option::Some(self.lower_expr(ctx, srcs, ast, *be, false, Option::None, locals, rec_ctx, next)?)
                    }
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
                                    Option::Some(ve) => {
                                        self.ob.want = self.field_src(srcs, ast, decl, tname.as_str(), fi);
                                        self.lower_expr(ctx, srcs, ast, *ve, false, Option::Some(ftys[fi]), locals, rec_ctx, next)?
                                    }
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
                                            Option::Some(t) => {
                                                let t_ty = self.infer_ast_term_ty(ctx, t, locals.as_slice());
                                                let slot = self.field_src(srcs, ast, decl, tname.as_str(), fi);
                                                let src = src_named(locals.as_slice(), sn.as_str());
                                                // A compound binding was checked where it was built.
                                                let word = if let SrcTy::Word(_, _) = slot { true } else { false };
                                                if let Option::Some(fe) = self.fn_local(t) {
                                                    self.check_fn_value(srcs, ast, fe, slot, false, locals.as_slice(), self.fn_scope(t, locals.len()))?;
                                                }
                                                if !word && !self.ob.lenient && !self.ix.src_compat(srcs, ast, src, slot, 32u32) {
                                                    if !self.recheck_built(ctx, srcs, ast, t, locals.as_slice(), slot, rec_ctx, next)? {
                                                        return Result::Err(SpecElabErr::Obligation(String::from_str("value may not fit its machine integer type")));
                                                    }
                                                }
                                                fill_slot(&mut self.ob, ctx, t, t_ty, ftys[fi], slot, src)?
                                            }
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
                        self.ob.expect(want, hint);
                        self.lower_expr(ctx, srcs, ast, *operand, as_prop, expected_ty, locals, rec_ctx, next)
                    }
                    UnOp::RefMut => {
                        Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("mut ref in spec expr")))
                    }
                    UnOp::Not => {
                        if as_prop {
                            let p = self.lower_expr(ctx, srcs, ast, *operand, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
                            return Result::Ok(ctx.arena.app(ctx.base.not_c, p));
                        }
                        // `!x` is the bitwise complement: `MAX - x` unsigned, `-x - 1` signed.
                        let os = self.src_ty(srcs, ast, *operand, locals.as_slice());
                        match not_type(os, want, hint)? {
                            Option::Some((bits, signed)) => {
                                // The complement relies on the operand being in range.
                                self.ob.want = SrcTy::Word(bits, signed);
                                if signed {
                                    let x = self.lower_expr(ctx, srcs, ast, *operand, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, next)?;
                                    ctx.ensure_int_arith_helpers();
                                    let neg = ctx.arena.app(ctx.base.int_neg, x);
                                    let one = ctx.arena.nat_lit(1u64);
                                    let one_i = of_nat(ctx, one);
                                    return Result::Ok(ctx.mk_app2(ctx.helpers.int_sub_def, neg, one_i));
                                }
                                let x = self.lower_expr(ctx, srcs, ast, *operand, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                                let m = max_lit(ctx, bits);
                                Result::Ok(ctx.mk_app2(ctx.base.nat_sub, m, x))
                            }
                            Option::None => {
                                let b = self.lower_expr(ctx, srcs, ast, *operand, false, Option::Some(ctx.base.bool_ty), locals, rec_ctx, next)?;
                                Result::Ok(ctx.arena.app(ctx.base.bool_not, b))
                            }
                        }
                    }
                    UnOp::Neg => {
                        if let ExprKind::Lit(LitAst::Int { neg, data }) = &ast.exprs.as_slice()[(*operand).as_usize()].kind {
                            return int_lit(ctx, srcs, !*neg, *data, expected_ty);
                        }
                        let os = self.src_ty(srcs, ast, *operand, locals.as_slice());
                        if let Option::Some((w, signed)) = neg_type(os, want, hint)? {
                            let ws = SrcTy::Word(w, signed);
                            self.ob.expect(ws, ws);
                            let cty = carrier(ctx, ws);
                            let v = self.lower_expr(ctx, srcs, ast, *operand, false, cty, locals, rec_ctx, next)?;
                            return machine_neg(&mut self.ob, ctx, v, w, signed);
                        }
                        let v = self.lower_expr(ctx, srcs, ast, *operand, false, Option::Some(ctx.base.int_ty), locals, rec_ctx, next)?;
                        Result::Ok(ctx.arena.app(ctx.base.int_neg, v))
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                self.lower_binary_expr(ctx, srcs, ast, *op, *lhs, *rhs, as_prop, expected_ty, locals, rec_ctx, next, want, hint)
            }
            ExprKind::If { cond, then_block, else_expr } => {
                // Short-circuit `p.len() == 0` inside `List.rec` nil/cons branches so dead recursive branches are not lowered!
                if let Option::Some(rc) = rec_ctx {
                    if let Option::Some((lname, _, _, _, _, is_nil)) = &rc.list_rec {
                        if let ExprKind::Binary { op: BinOp::Eq, lhs, rhs } = &ast.exprs.as_slice()[(*cond).as_usize()].kind {
                            if expr_is_lit(srcs, ast, *rhs, 0u64) {
                                if let ExprKind::MethodCall { receiver, method, args, .. } = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                                    if str_eq(span_to_string(srcs, *method).as_str(), "len") && args.is_empty() {
                                        if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                                            if str_eq(type_path_last(srcs, rp).as_str(), lname.as_str()) {
                                                self.ob.expect(want, hint);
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
                let not_c = ctx.arena.app(ctx.base.not_c, c_prop);
                let mark = self.ob.assume(ctx, c_prop);
                self.ob.expect(want, hint);
                let t_res = self.lower_block_expr(ctx, srcs, ast, *then_block, as_prop, expected_ty, locals, rec_ctx, next);
                self.ob.pop_hyps(mark);
                let mut t_val = t_res?;
                let mut e_val = match else_expr {
                    Option::Some(ee) => {
                        self.ob.expect(want, hint);
                        self.lower_under(ctx, srcs, ast, *ee, as_prop, expected_ty, locals, rec_ctx, next, not_c)?
                    }
                    Option::None => if as_prop { ctx.base.true_ty } else { ctx.base.unit_val },
                };
                if as_prop {
                    let br_t = ctx.mk_arrow(c_prop, t_val);
                    let br_e = ctx.mk_arrow(not_c, e_val);
                    return Result::Ok(ctx.mk_app2(ctx.base.and_c, br_t, br_e));
                }
                let mut res_ty = match expected_ty {
                    Option::Some(t) => t,
                    Option::None => self.infer_ast_term_ty(ctx, t_val, locals.as_slice()),
                };
                if expected_ty.is_none() {
                    let ety = self.infer_ast_term_ty(ctx, e_val, locals.as_slice());
                    if res_ty == ctx.base.nat_ty && ety == ctx.base.int_ty {
                        t_val = to_int(ctx, t_val, false);
                        res_ty = ety;
                    } else if res_ty == ctx.base.int_ty && ety == ctx.base.nat_ty {
                        e_val = to_int(ctx, e_val, false);
                    }
                }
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
                self.lower_call_expr(ctx, srcs, ast, *callee, args.as_slice(), as_prop, expected_ty, locals, rec_ctx, next, want)
            }
            ExprKind::MethodCall { receiver, method, args, .. } => {
                self.lower_method_call_expr(ctx, srcs, ast, *receiver, *method, args.as_slice(), as_prop, expected_ty, locals, rec_ctx, next, want, hint)
            }
            ExprKind::Match { scrutinee, arms } => {
                self.ob.expect(want, hint);
                self.lower_match_expr(ctx, srcs, ast, *scrutinee, *arms, as_prop, expected_ty, locals, rec_ctx, next)
            }
            ExprKind::Index { base, index } => {
                self.ob.want = self.relied_src(srcs, ast, *base, locals.as_slice());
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
                let checked = self.fn_checked;
                self.fn_checked = false;
                let ret_want = self.fn_ret_want;
                self.fn_ret_want = SrcTy::Unknown;
                let args = self.fn_args;
                self.fn_args = (SrcTy::Unknown, SrcTy::Unknown);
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
                    let psrc = match params[pi].ty {
                        Option::Some(tid) => {
                            // A machine type is only relied on when every application is checked
                            // against it, here or through the expected function type.
                            let s = self.type_src(srcs, ast, tid, locals.as_slice());
                            let applied = self.ix.fn_param_src(srcs, ast, want, pi, SrcTy::Unknown);
                            if checked || !self.ix.src_holds_machine(srcs, ast, s) || self.ix.src_compat(srcs, ast, applied, s, 32u32) {
                                s
                            } else {
                                SrcTy::Unknown
                            }
                        }
                        // Without an annotation: what the applications pass, checked where they
                        // are made.
                        Option::None => {
                            let passed = if pi == 0usize { args.0 } else if pi == 1usize { args.1 } else { SrcTy::Unknown };
                            if passed != SrcTy::Unknown { passed } else { self.ix.fn_param_src(srcs, ast, want, pi, SrcTy::Unknown) }
                        }
                    };
                    let (fv, ft) = ctx.fresh_fvar();
                    p_binds.push((pnm, fv, pty));
                    locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: pty, src: psrc });
                }
                let declared = self.ix.closure_result_src(srcs, ast, body, want, src_self(locals.as_slice()));
                // A declared result type must fit the one the closure's use expects.
                let expected = self.ix.fn_ret_src(srcs, ast, want, src_self(locals.as_slice()));
                if expected != SrcTy::Unknown && !self.ob.lenient && !self.ix.src_compat(srcs, ast, declared, expected, 32u32) {
                    return Result::Err(SpecElabErr::Obligation(String::from_str("value may not fit its machine integer type")));
                }
                // A body no result type is known for is checked against what it claims to be.
                self.ob.want = if declared != SrcTy::Unknown {
                    declared
                } else if ret_want != SrcTy::Unknown {
                    ret_want
                } else if let ClosureBody::Expr(be) = body {
                    self.relied_src(srcs, ast, *be, locals.as_slice())
                } else {
                    SrcTy::Unknown
                };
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
                    b_t = self.bind_lam(ctx, p_binds[pi].0, p_binds[pi].2, p_binds[pi].1, b_t);
                }
                Result::Ok(b_t)
            }
            _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported AST expression form"))),
        }
    }

    /// `fun (x : ty) => body`, also closing the pending obligations over `x`.
    fn bind_lam(&mut self, ctx: &mut SpecElabCtx, nm: NameId, ty: TermId, fv: FVarId, body: TermId) -> TermId with Alloc {
        self.ob.bind(ctx, nm, ty, fv);
        ctx.mk_lam_fv(nm, BinderInfo::Default, ty, fv, body)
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
        let segs = self.scope.expr_path_segs(srcs, p);
        if segs.is_empty() {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("empty path")));
        }
        self.require_plain_path(segs.as_slice(), 2usize)?;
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
                self.require_unique(name)?;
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
                self.require_unique(type_key(name).as_str())?;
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
        // Built-in `MIN`, `MAX`, `BITS`: signed values are `Int`, unsigned ones `Nat`.
        if let Option::Some((bits, signed)) = machine_int(prev) {
            if bits <= 64u32 {
                if str_eq(last, "BITS") {
                    return Result::Ok(ctx.arena.nat_lit(bits as u64));
                }
                if str_eq(last, "MAX") {
                    let m = max_lit(ctx, if signed { bits - 1u32 } else { bits });
                    return Result::Ok(if signed { of_nat(ctx, m) } else { m });
                }
                if str_eq(last, "MIN") {
                    if !signed {
                        return Result::Ok(ctx.arena.nat_lit(0u64));
                    }
                    let half = pow2_lit(ctx, bits - 1u32);
                    let half_i = of_nat(ctx, half);
                    return Result::Ok(ctx.arena.app(ctx.base.int_neg, half_i));
                }
            }
        }
        let prev_s = String::from_str(prev);
        if let Option::Some(tidx) = self.type_by_name.get(&prev_s) {
            let tidx_v = *tidx;
            self.require_unique(type_key(prev).as_str())?;
            let _ = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
            let ikey = self.types[tidx_v].key_id;
            // A struct's constructor is written as a literal, never `S::mk`.
            if let Option::Some(im) = ctx.inducts.get(&ikey) {
                for ci in 0usize..im.ctors.len() {
                    if !self.types[tidx_v].is_struct && str_eq(im.ctors[ci].short_name.as_str(), last) {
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
            self.require_unique(full.as_str())?;
            let nm = self.elaborate_fn_idx(ctx, srcs, ast, fidx_v)?;
            return Result::Ok(ctx.arena.const_term(nm, &[]));
        }
        if self.scope.last_segment_may_name(segs.as_slice()) {
            if let Option::Some(fidx) = self.fn_by_full.get(&String::from_str(last)) {
                let fidx_v = *fidx;
                self.require_unique(last)?;
                let nm = self.elaborate_fn_idx(ctx, srcs, ast, fidx_v)?;
                return Result::Ok(ctx.arena.const_term(nm, &[]));
            }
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
        want: SrcTy,
        hint: SrcTy,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("binary depth limit")));
        }
        let next = limit - 1u32;
        let int_ty = ctx.base.int_ty;
        let ls = self.src_ty(srcs, ast, lhs_id, locals.as_slice());
        let rs = self.src_ty(srcs, ast, rhs_id, locals.as_slice());
        // The machine type the context asks for (types a literal left operand of a shift).
        let outer = match hint { SrcTy::Word(_, _) => hint, _ => want };
        match op {
            BinOp::Implies | BinOp::Iff | BinOp::And | BinOp::Or => {
                // `==>`, `&&` and `||` reach their right operand only when the left one decides nothing.
                let prop = as_prop || op == BinOp::Implies || op == BinOp::Iff;
                let bty = if prop { ctx.base.prop_ty } else { ctx.base.bool_ty };
                let a = self.lower_expr(ctx, srcs, ast, lhs_id, prop, Option::Some(bty), locals, rec_ctx, next)?;
                let b = if op == BinOp::Iff {
                    self.lower_expr(ctx, srcs, ast, rhs_id, prop, Option::Some(bty), locals, rec_ctx, next)?
                } else {
                    let cond = if !prop {
                        let v = if op == BinOp::Or { ctx.base.bool_false } else { ctx.base.bool_true };
                        ctx.mk_eq(ctx.base.bool_ty, a, v)
                    } else if op == BinOp::Or {
                        ctx.arena.app(ctx.base.not_c, a)
                    } else {
                        a
                    };
                    self.lower_under(ctx, srcs, ast, rhs_id, prop, Option::Some(bty), locals, rec_ctx, next, cond)?
                };
                Result::Ok(match op {
                    BinOp::Implies => ctx.mk_arrow(a, b),
                    BinOp::Iff => ctx.mk_app2(ctx.base.iff_c, a, b),
                    BinOp::And => ctx.mk_app2(if prop { ctx.base.and_c } else { ctx.base.bool_and }, a, b),
                    _ => ctx.mk_app2(if prop { ctx.base.or_c } else { ctx.base.bool_or }, a, b),
                })
            }
            BinOp::Eq | BinOp::Ne => {
                let (l, lty0) = self.lower_side(ctx, srcs, ast, lhs_id, Option::None, rs, locals, rec_ctx, next)?;
                let rexp = if lty0 == ctx.base.nat_ty { Option::None } else { Option::Some(lty0) };
                let (r, rty) = self.lower_side(ctx, srcs, ast, rhs_id, rexp, ls, locals, rec_ctx, next)?;
                let mut lty = lty0;
                let (x, y) = if lty0 == int_ty || rty == int_ty {
                    lty = int_ty;
                    (side_to_int(ctx, l, lty0 == int_ty), side_to_int(ctx, r, rty == int_ty))
                } else {
                    eq_sides(ctx, l, r)
                };
                let eq_p = ctx.mk_eq(lty, x, y);
                let p = if op == BinOp::Eq { eq_p } else { ctx.arena.app(ctx.base.not_c, eq_p) };
                if as_prop {
                    return Result::Ok(p);
                }
                if lty == ctx.base.nat_ty {
                    let b = ctx.mk_app2(ctx.base.nat_beq, x, y);
                    return Result::Ok(if op == BinOp::Eq { b } else { ctx.arena.app(ctx.base.bool_not, b) });
                }
                match ctx.build_decidable(p, 8u32) {
                    Option::Some(dec) => Result::Ok(ctx.mk_app2(ctx.base.decidable_decide, p, dec)),
                    Option::None => Result::Ok(p),
                }
            }
            BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt => {
                let (mut l, lty) = self.lower_side(ctx, srcs, ast, lhs_id, Option::None, rs, locals, rec_ctx, next)?;
                let rexp = if lty == int_ty { Option::Some(int_ty) } else { Option::None };
                let (mut r, rty) = self.lower_side(ctx, srcs, ast, rhs_id, rexp, ls, locals, rec_ctx, next)?;
                if lty != int_ty && rty != int_ty {
                    return order_cmp(ctx, op, l, r, as_prop);
                }
                if lty != int_ty {
                    l = self.lower_side(ctx, srcs, ast, lhs_id, Option::Some(int_ty), rs, locals, rec_ctx, next)?.0;
                }
                if rty != int_ty {
                    r = self.lower_side(ctx, srcs, ast, rhs_id, Option::Some(int_ty), ls, locals, rec_ctx, next)?.0;
                }
                let x = side_to_int(ctx, l, true);
                let y = side_to_int(ctx, r, true);
                ctx.ensure_int_arith_helpers();
                let (a, b) = if op == BinOp::Ge || op == BinOp::Gt { (y, x) } else { (x, y) };
                let f = if op == BinOp::Le || op == BinOp::Ge { ctx.helpers.int_le_def } else { ctx.helpers.int_lt_def };
                Result::Ok(ctx.mk_app2(f, a, b))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                // `k - 1` on the recursion variable inside `Nat.rec` is its predecessor.
                if op == BinOp::Sub {
                    if let Option::Some(pred) = self.rec_pred(ctx, srcs, ast, lhs_id, rhs_id, locals.as_slice(), rec_ctx) {
                        return Result::Ok(pred);
                    }
                }
                // Machine operands: the machine operation, in the operands' own carrier whatever
                // the context expects (the result is converted afterwards).
                if let Option::Some((w, signed)) = arith_type(ls, rs, outer)? {
                    let ws = SrcTy::Word(w, signed);
                    let cty = carrier(ctx, ws);
                    self.ob.expect(ws, ws);
                    let a = self.lower_expr(ctx, srcs, ast, lhs_id, false, cty, locals, rec_ctx, next)?;
                    self.ob.expect(ws, ws);
                    let b = self.lower_expr(ctx, srcs, ast, rhs_id, false, cty, locals, rec_ctx, next)?;
                    return machine_arith(&mut self.ob, ctx, op, w, signed, a, b);
                }
                // Only an `Int` expectation reaches the operands: a `Nat` one applies to the result.
                let int_exp = if expected_ty == Option::Some(int_ty) { expected_ty } else { Option::None };
                self.ob.hint = outer;
                let mut a = self.lower_expr(ctx, srcs, ast, lhs_id, false, int_exp, locals, rec_ctx, next)?;
                let aty = self.infer_ast_term_ty(ctx, a, locals.as_slice());
                self.ob.hint = outer;
                let bexp = if aty == int_ty { Option::Some(int_ty) } else { int_exp };
                let mut b = self.lower_expr(ctx, srcs, ast, rhs_id, false, bexp, locals, rec_ctx, next)?;
                let bty = self.infer_ast_term_ty(ctx, b, locals.as_slice());
                if aty != int_ty && bty != int_ty && int_exp.is_none() {
                    return nat_arith(&mut self.ob, ctx, op, a, b);
                }
                if aty != int_ty {
                    self.ob.hint = outer;
                    a = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::Some(int_ty), locals, rec_ctx, next)?;
                }
                if bty != int_ty {
                    self.ob.hint = outer;
                    b = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(int_ty), locals, rec_ctx, next)?;
                }
                int_arith(&mut self.ob, ctx, op, a, b)
            }
            BinOp::Shl | BinOp::Shr => {
                // A literal left operand takes the machine type the context asks for.
                let ws = match (ls, outer) {
                    (SrcTy::Lit, SrcTy::Word(_, _)) => outer,
                    _ => ls,
                };
                if let SrcTy::Word(_, _) = ws {
                    self.ob.want = ws;
                }
                let x = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::None, locals, rec_ctx, next)?;
                let x_int = self.infer_ast_term_ty(ctx, x, locals.as_slice()) == int_ty;
                let k = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                shift_at(&mut self.ob, ctx, op == BinOp::Shl, x, x_int, k, ws)
            }
            BinOp::BitAnd => {
                // A literal operand takes the machine type of the other one, else of the context.
                let ws = match (ls, rs) {
                    (SrcTy::Word(_, _), _) => ls,
                    (_, SrcTy::Word(_, _)) => rs,
                    _ => outer,
                };
                self.ob.hint = ws;
                let x = self.lower_expr(ctx, srcs, ast, lhs_id, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                self.ob.hint = ws;
                let m = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                if let Option::Some(v) = ctx.try_nat_lit(ctx.reduce_whnf(m, 8u32)) {
                    if v < 18446744073709551615u64 && ((v + 1u64) & v) == 0u64 {
                        return Result::Ok(ctx.mk_app2(ctx.base.nat_mod, x, ctx.arena.nat_lit(v + 1u64)));
                    }
                }
                Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("BitAnd mask")))
            }
            BinOp::Append => {
                // The result is typed like the left operand, so both operands are checked
                // against the expected type, else against that.
                let seq = if self.ix.src_holds_machine(srcs, ast, want) { want } else { self.relied_src(srcs, ast, lhs_id, locals.as_slice()) };
                self.ob.want = seq;
                let lt = self.lower_expr(ctx, srcs, ast, lhs_id, false, expected_ty, locals, rec_ctx, next)?;
                let lty = self.infer_ast_term_ty(ctx, lt, locals.as_slice());
                self.ob.want = seq;
                let rt = self.lower_expr(ctx, srcs, ast, rhs_id, false, Option::Some(lty), locals, rec_ctx, next)?;
                let (_, la) = ctx.unfold_app_head(lty);
                let elem_ty = if la.len() == 1usize { la[0usize] } else { ctx.base.nat_ty };
                Result::Ok(ctx.mk_app3(ctx.base.list_append_0, elem_ty, lt, rt))
            }
            _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
        }
    }

    /// Lowers argument `ai` of the function `full`, converting and range-checking it for the parameter.
    fn lower_arg(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        full: &String,
        ai: usize,
        eid: ExprId,
        expected_ty: Option<TermId>,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        let ps = self.ix.param_src(srcs, ast, full, ai);
        if ps != SrcTy::Unknown {
            self.ob.want = ps;
        }
        let exp = match expected_ty {
            Option::Some(e) => Option::Some(e),
            Option::None => carrier(ctx, ps),
        };
        self.lower_expr(ctx, srcs, ast, eid, false, exp, locals, rec_ctx, limit)
    }

    /// `eid` converted to `target`: `as` requires the value to fit, `M::truncate` (`wraps`) keeps
    /// the low bits (two's complement).
    fn lower_cast(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        target: SrcTy,
        wraps: bool,
        locals: &mut Vec<AstLocal>,
        rec_ctx: Option<&AstRecCtx>,
        limit: u32,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        let lossless = match target {
            SrcTy::Word(bits, signed) => {
                let mut env = src_env(locals.as_slice());
                self.ix.fits(srcs, ast, eid, bits, signed, &mut env, src_self(locals.as_slice()), 32u32)
            }
            _ => false,
        };
        let t = self.lower_expr(ctx, srcs, ast, eid, false, Option::None, locals, rec_ctx, limit)?;
        let t_ty = self.infer_ast_term_ty(ctx, t, locals.as_slice());
        cast_to(&mut self.ob, ctx, t, t_ty, target, lossless, wraps)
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
        want: SrcTy,
    ) -> Result<TermId, SpecElabErr> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("call depth limit")));
        }
        let next = limit - 1u32;

        // A local shadows any function, type or recursive call of the same name: it is applied as
        // the value it holds (path 5).
        let named = match &ast.exprs.as_slice()[(callee_id).as_usize()].kind {
            ExprKind::Path(p) if self.local_named(srcs, ast, callee_id, locals.as_slice()).is_none() => Option::Some(p),
            _ => Option::None,
        };
        if let Option::Some(p) = named {
            let segs = self.scope.expr_path_segs(srcs, p);
            self.require_plain_path(segs.as_slice(), 2usize)?;
            let last = if segs.is_empty() { "" } else { segs[segs.len() - 1usize].as_str() };
            let prev = if segs.len() >= 2usize { segs[segs.len() - 2usize].as_str() } else { "" };

            // 1. Check recursive self-call inside `rec_ctx`!
            if let Option::Some(rc) = rec_ctx {
                let full_match = segs.len() >= 2usize && {
                    let mut full = String::from_str(prev);
                    full.push_str("::");
                    full.push_str(last);
                    str_eq(full.as_str(), rc.fn_full_name.as_str())
                };
                // A method is only `Type::m`; a free function is its name, however module-qualified.
                let matches_rec = !segs.is_empty() && (full_match
                    || (str_eq(rc.fn_full_name.as_str(), rc.fn_short_name.as_str())
                        && str_eq(last, rc.fn_short_name.as_str())
                        && self.scope.last_segment_may_name(segs.as_slice())));
                if matches_rec {
                    if let Option::Some(ih_t) = rc.fuel_rec {
                        let mut cur = ih_t;
                        let mut actuals = Vec::<TermId>::with_capacity(args.len());
                        for ai in 0usize..args.len() {
                            let av = self.lower_arg(ctx, srcs, ast, &rc.fn_full_name, ai, args[ai].expr, Option::None, locals, rec_ctx, next)?;
                            actuals.push(av);
                            cur = ctx.arena.app(cur, av);
                        }
                        self.require_pre(ctx, srcs, ast, &rc.fn_full_name, actuals.as_slice(), locals.as_slice(), next)?;
                        let Option::Some((here, m, fvs)) = &rc.measure else {
                            return Result::Err(SpecElabErr::Obligation(String::from_str("a recursive ghost call without a measure")));
                        };
                        if fvs.len() != actuals.len() {
                            return Result::Err(SpecElabErr::Obligation(String::from_str("a recursive ghost call whose measure cannot be stated")));
                        }
                        let mut there = *m;
                        for i in 0usize..fvs.len() {
                            there = ctx.subst_fvar(there, fvs[i], actuals[i]);
                        }
                        let goal = ctx.mk_app2(ctx.base.nat_lt, there, *here);
                        self.ob.require(ctx, goal, "a recursive ghost call may not lower the `decreases` measure")?;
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
                    if let Option::Some(at) = rec_arg_term {
                        for ii in 0usize..rc.ih_by_var.len() {
                            if rc.ih_by_var[ii].0 == at {
                                ih_head = Option::Some(rc.ih_by_var[ii].1);
                                break;
                            }
                        }
                    }
                    if ih_head.is_none() {
                        if let Option::Some((lname, h_t, tl_t, elem_ty, ih_t, is_nil)) = &rc.list_rec {
                            let whole = ctx.mk_app3(ctx.base.list_cons_0, *elem_ty, *h_t, *tl_t);
                            if !*is_nil && ((is_list_tail_expr(srcs, ast, rec_arg_e, lname.as_str()) && names_term(locals.as_slice(), lname.as_str(), whole)) || rec_arg_term == Option::Some(*tl_t)) {
                                ih_head = Option::Some(*ih_t);
                            }
                        }
                    }
                    if ih_head.is_none() {
                        if let Option::Some((kname, pred_t, ih_t, is_zero)) = &rc.nat_rec {
                            let whole = ctx.arena.app(ctx.base.nat_succ, *pred_t);
                            if !*is_zero && ((is_nat_pred_expr(srcs, ast, rec_arg_e, kname.as_str()) && names_term(locals.as_slice(), kname.as_str(), whole)) || rec_arg_term == Option::Some(*pred_t)) {
                                ih_head = Option::Some(*ih_t);
                            }
                        }
                    }
                    if let Option::Some(mut cur) = ih_head {
                        let (_, reqs) = self.spec_pre(srcs, ast, &rc.fn_full_name);
                        let mut actuals = Vec::<TermId>::with_capacity(args.len());
                        for ai in 0usize..args.len() {
                            if ai != rc.rec_param_idx || !reqs.is_empty() {
                                let av = self.lower_arg(ctx, srcs, ast, &rc.fn_full_name, ai, args[ai].expr, Option::None, locals, rec_ctx, next)?;
                                actuals.push(av);
                                if ai != rc.rec_param_idx {
                                    cur = ctx.arena.app(cur, av);
                                }
                            }
                        }
                        self.require_pre(ctx, srcs, ast, &rc.fn_full_name, actuals.as_slice(), locals.as_slice(), next)?;
                        return Result::Ok(cur);
                    }
                }
            }

            // 2. Built-in container constructors: `Seq::empty`, `Seq::singleton`, `Seq::cons`, `Option::Some`, `Map::empty`, `Set::empty`, `Nat::pow`.
            if (str_eq(last, "truncate") || str_eq(last, "narrow")) && args.len() == 1usize {
                if let Option::Some((bits, signed)) = machine_int(prev) {
                    let target = SrcTy::Word(bits, signed);
                    if str_eq(last, "truncate") {
                        return self.lower_cast(ctx, srcs, ast, args[0usize].expr, target, true, locals, rec_ctx, next);
                    }
                    // `M::narrow(e)` requires `e` to be representable in `M`.
                    self.ob.want = target;
                    let cty = carrier(ctx, target);
                    return self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, cty, locals, rec_ctx, next);
                }
            }
            if prev.is_empty() {
                let ts = String::from_str(last);
                if let Option::Some(tidx) = self.type_by_name.get(&ts) {
                    let tidx_v = *tidx;
                    self.require_unique(type_key(last).as_str())?;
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
                            let decl = self.ix.decl_of(last);
                            for ai in 0usize..args.len() {
                                self.ob.want = self.field_src(srcs, ast, decl, last, ai);
                                let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, Option::Some(ftys[ai]), locals, rec_ctx, next)?;
                                cur = ctx.arena.app(cur, av);
                            }
                            return self.built(cur);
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
                    let nil_e = ctx.arena.app(ctx.base.list_nil_0, match elem_ty_opt { Option::Some(t) => t, Option::None => ctx.base.nat_ty });
                    return self.built(nil_e);
                }
                if str_eq(last, "singleton") && args.len() == 1usize {
                    self.ob.want = self.ix.elem_src(srcs, ast, want, src_self(locals.as_slice()));
                    let x = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                    let ety = self.infer_ast_term_ty(ctx, x, locals.as_slice());
                    let nil_e = ctx.arena.app(ctx.base.list_nil_0, ety);
                    let one = ctx.mk_app3(ctx.base.list_cons_0, ety, x, nil_e);
                    return self.built(one);
                }
                if str_eq(last, "cons") && args.len() == 2usize {
                    self.ob.want = self.ix.elem_src(srcs, ast, want, src_self(locals.as_slice()));
                    let h = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                    let ety = self.infer_ast_term_ty(ctx, h, locals.as_slice());
                    let list_e = ctx.arena.app(ctx.base.list_0, ety);
                    self.ob.want = want;
                    let tl = self.lower_expr(ctx, srcs, ast, args[1usize].expr, false, Option::Some(list_e), locals, rec_ctx, next)?;
                    let all = ctx.mk_app3(ctx.base.list_cons_0, ety, h, tl);
                    return self.built(all);
                }
                if str_eq(last, "from") && args.len() == 1usize {
                    self.ob.want = want;
                    let all = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, expected_ty, locals, rec_ctx, next)?;
                    return self.built(all);
                }
            }
            if str_eq(prev, "Option") && str_eq(last, "Some") && args.len() == 1usize {
                ctx.ensure_option_inductive();
                self.ob.want = self.ix.opt_elem(srcs, ast, want);
                let x = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                let ety = self.infer_ast_term_ty(ctx, x, locals.as_slice());
                let some_v = ctx.mk_app2(ctx.helpers.opt_some_0, ety, x);
                return self.built(some_v);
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
                let empty_map = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, k_ty, fk, none_v);
                return self.built(empty_map);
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
                let empty_set = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, e_ty, fx, ctx.base.false_ty);
                return self.built(empty_set);
            }
            if str_eq(prev, "String") && str_eq(last, "from_str") && args.len() == 1usize {
                let text = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.string_ty), locals, rec_ctx, next)?;
                return self.built(text);
            }

            // 3. Enum variant constructor call `EnumType::Variant(a1, ...)`.
            if !prev.is_empty() {
                let prev_s = String::from_str(prev);
                if let Option::Some(tidx) = self.type_by_name.get(&prev_s) {
                    let tidx_v = *tidx;
                    self.require_unique(type_key(prev).as_str())?;
                    let _ = self.elaborate_type_idx(ctx, srcs, ast, tidx_v)?;
                    let ikey = self.types[tidx_v].key_id;
                    let mut cinfo: Option<(NameId, Vec<TermId>)> = Option::None;
                    if let Option::Some(im) = ctx.inducts.get(&ikey) {
                        for ci in 0usize..im.ctors.len() {
                            if !self.types[tidx_v].is_struct && str_eq(im.ctors[ci].short_name.as_str(), last) {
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
                        let decl = self.ix.decl_of(prev);
                        for ai in 0usize..args.len() {
                            let exp_a = if ai < ftys.len() { Option::Some(ftys[ai]) } else { Option::None };
                            self.ob.want = self.field_src(srcs, ast, decl, last, ai);
                            let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, exp_a, locals, rec_ctx, next)?;
                            cur = ctx.arena.app(cur, av);
                        }
                        return self.built(cur);
                    }
                }
            }

            // A name shared with a `#[kernel]` spec cannot be resolved here: refuse, never guess.
            for ai in 0usize..self.ambiguous_kernel.len() {
                if str_eq(self.ambiguous_kernel[ai].as_str(), last) {
                    let mut m = String::from_str("ambiguous name shared by a #[kernel] spec: ");
                    m.push_str(last);
                    return Result::Err(SpecElabErr::UnsupportedExpr(m));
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
            let by_last = !segs.is_empty() && self.scope.last_segment_may_name(segs.as_slice());
            let (fidx_opt, found_key) = match self.fn_by_full.get(&lookup_key) {
                Option::Some(i) => (Option::Some(*i), lookup_key.clone()),
                Option::None => match self.fn_by_full.get(&String::from_str(last)) {
                    Option::Some(i) if by_last => (Option::Some(*i), String::from_str(last)),
                    _ => (Option::None, String::new()),
                },
            };
            if let Option::Some(fidx) = fidx_opt {
                self.require_unique(found_key.as_str())?;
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
                let full = self.fns[fidx].full_name.clone();
                // An executable model takes and returns bit patterns.
                let (bits, ret_bits) = self.exec_boundary(srcs, ast, fidx)?;
                // Generic type parameters lead `ptys`.
                let skip = ptys.len().saturating_sub(args.len());
                let mut actuals = Vec::<TermId>::with_capacity(args.len());
                for ai in 0usize..args.len() {
                    let exp_a = if skip + ai < ptys.len() { Option::Some(ptys[skip + ai]) } else { Option::None };
                    // The element of `Seq::filled(n, x)` has the element type of the sequence it builds.
                    let mut slot = SrcTy::Unknown;
                    if ai == 1usize && str_eq(prev, "Seq") && str_eq(last, "filled") {
                        slot = self.ix.elem_src(srcs, ast, want, src_self(locals.as_slice()));
                    }
                    let av = if ai < bits.len() && bits[ai] != 0u32 {
                        self.lower_bits_arg(ctx, srcs, ast, args[ai].expr, bits[ai], locals, rec_ctx, next)?
                    } else if slot == SrcTy::Unknown {
                        self.lower_arg(ctx, srcs, ast, &full, ai, args[ai].expr, exp_a, locals, rec_ctx, next)?
                    } else {
                        self.ob.want = slot;
                        let exp = match carrier(ctx, slot) { Option::Some(c) => Option::Some(c), Option::None => exp_a };
                        self.lower_expr(ctx, srcs, ast, args[ai].expr, false, exp, locals, rec_ctx, next)?
                    };
                    actuals.push(av);
                    cur = ctx.arena.app(cur, av);
                }
                self.require_pre(ctx, srcs, ast, &full, actuals.as_slice(), locals.as_slice(), next)?;
                if ret_bits != 0u32 {
                    cur = cast_signed(ctx, cur, ret_bits)?;
                }
                if as_prop && rty == ctx.base.bool_ty {
                    return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
                }
                return Result::Ok(cur);
            }

            // 4b. Bodiless `#[kernel("...")]` external Lean spec ghost function (universally quantified, ZERO custom axioms).
            let full = String::from_str(last);
            let kidx_opt = match self.kernel_fn_by_name.get(&full) {
                Option::Some(i) if by_last => Option::Some(*i),
                _ => Option::None,
            };
            if let Option::Some(kidx) = kidx_opt {
                self.require_unique(last)?;
                let (ft, ptys, rty) = self.ensure_kernel_fn_lowered(ctx, srcs, ast, kidx)?;
                let mut cur = ft;
                let mut actuals = Vec::<TermId>::with_capacity(args.len());
                for ai in 0usize..args.len() {
                    let exp_a = if ai < ptys.len() { Option::Some(ptys[ai]) } else { Option::None };
                    let av = self.lower_arg(ctx, srcs, ast, &full, ai, args[ai].expr, exp_a, locals, rec_ctx, next)?;
                    actuals.push(av);
                    cur = ctx.arena.app(cur, av);
                }
                self.require_pre(ctx, srcs, ast, &full, actuals.as_slice(), locals.as_slice(), next)?;
                if as_prop && rty == ctx.base.bool_ty {
                    return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
                }
                return Result::Ok(cur);
            }
        }

        // 5. Higher-order function value call `f(a1, ...)`. Arguments are checked against the
        // parameters of the closure or function that is applied, else of its function type.
        let params = match self.callee_param_tys(srcs, ast, callee_id, locals.as_slice()) {
            Option::Some(p) => p,
            Option::None => Vec::<Option<TypeId>>::new(),
        };
        self.fn_checked = !params.is_empty();
        let callee_t = self.lower_expr(ctx, srcs, ast, callee_id, false, Option::None, locals, rec_ctx, next)?;
        self.fn_checked = false;
        let mut cur = callee_t;
        for ai in 0usize..args.len() {
            let mut ps = SrcTy::Unknown;
            if ai < params.len() {
                ps = self.opt_type_src(srcs, ast, params[ai]);
            }
            if ps != SrcTy::Unknown {
                self.ob.want = ps;
            }
            let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, carrier(ctx, ps), locals, rec_ctx, next)?;
            cur = ctx.arena.app(cur, av);
        }
        let rty = self.infer_ast_term_ty(ctx, cur, locals.as_slice());
        if as_prop && rty == ctx.base.bool_ty {
            return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
        }
        Result::Ok(cur)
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
        want: SrcTy,
        hint: SrcTy,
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
                    let mut rterm: Option<TermId> = Option::None;
                    let mut li = locals.len();
                    while li > 0usize decreases li {
                        li -= 1usize;
                        if str_eq(locals[li].name.as_str(), rname.as_str()) {
                            rterm = Option::Some(locals[li].term);
                            break;
                        }
                    }
                    for ii in 0usize..rc.ih_by_var.len() {
                        if rterm == Option::Some(rc.ih_by_var[ii].0) {
                            let mut cur = rc.ih_by_var[ii].1;
                            let (_, reqs) = self.spec_pre(srcs, ast, &rc.fn_full_name);
                            let mut actuals = Vec::<TermId>::with_capacity(args.len() + 1usize);
                            if !reqs.is_empty() {
                                actuals.push(self.lower_expr(ctx, srcs, ast, recv_id, false, Option::None, locals, rec_ctx, next)?);
                            }
                            for ai in 0usize..args.len() {
                                let av = self.lower_arg(ctx, srcs, ast, &rc.fn_full_name, ai + 1usize, args[ai].expr, Option::None, locals, rec_ctx, next)?;
                                actuals.push(av);
                                cur = ctx.arena.app(cur, av);
                            }
                            self.require_pre(ctx, srcs, ast, &rc.fn_full_name, actuals.as_slice(), locals.as_slice(), next)?;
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
                                    if lit_is(srcs, *data, 0u64) {
                                        return Result::Ok(*h_t);
                                    }
                                }
                            }
                            if str_eq(mname.as_str(), "subrange") && args.len() == 2usize {
                                if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(args[0usize].expr).as_usize()].kind {
                                    if lit_is(srcs, *data, 1u64) {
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
                                if lit_is(srcs, *data, 1u64) {
                                    return Result::Ok(*pred_t);
                                }
                            }
                        }
                    }
                }
            }
        }

        // The receiver's source type is relied on (its parts are read or passed on), so it is
        // checked as built; a result made from the receiver must also fit the expected type.
        let recv_src = self.src_ty(srcs, ast, recv_id, locals.as_slice());
        let named = if let SrcTy::Named(_) = recv_src { true } else { false };
        let relied = self.relied_src(srcs, ast, recv_id, locals.as_slice());
        let makes = self.ix.src_holds_machine(srcs, ast, want);

        // 2. Identity methods `.copy()`, `.clone()`, `.as_slice()`, `.as_str()`, and `.view()` (String -> UTF-8 bytes!).
        // A method of the program's own of the name is a call, lowered below or not at all.
        if (str_eq(mname.as_str(), "copy") || str_eq(mname.as_str(), "clone")
            || str_eq(mname.as_str(), "as_slice") || str_eq(mname.as_str(), "as_str")) && args.is_empty()
        {
            self.ob.want = if makes { want } else { relied };
            self.ob.hint = hint;
            let rv = self.lower_expr(ctx, srcs, ast, recv_id, as_prop, expected_ty, locals, rec_ctx, next)?;
            let rt = self.infer_ast_term_ty(ctx, rv, locals.as_slice());
            if !self.may_have_own(ctx, srcs, ast, mname.as_str(), rt) {
                return self.built(rv);
            }
        }
        if str_eq(mname.as_str(), "view") && args.is_empty() {
            self.ob.want = relied;
            let rv = self.lower_expr(ctx, srcs, ast, recv_id, as_prop, expected_ty, locals, rec_ctx, next)?;
            let rt = self.infer_ast_term_ty(ctx, rv, locals.as_slice());
            if !self.may_have_own(ctx, srcs, ast, "view", rt) {
                if rt == ctx.base.string_ty {
                    ctx.ensure_string_bytes_helper();
                    return Result::Ok(ctx.arena.app(ctx.helpers.string_bytes_def, rv));
                }
                if makes {
                    self.ob.want = want;
                    let again = self.lower_expr(ctx, srcs, ast, recv_id, as_prop, expected_ty, locals, rec_ctx, next)?;
                    return self.built(again);
                }
                return Result::Ok(rv);
            }
        }

        // Propagate list element type into receiver for `Seq::push` chains (`Seq::empty().push(x)...`).
        let recv_exp_ty: Option<TermId> = if str_eq(mname.as_str(), "push") && args.len() == 1usize {
            match expected_ty {
                Option::Some(et) => Option::Some(et),
                Option::None => {
                    self.fn_checked = true;
                    let probe_v = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::None, locals, rec_ctx, next)?;
                    self.fn_checked = false;
                    let probe_ty = self.infer_ast_term_ty(ctx, probe_v, locals.as_slice());
                    Option::Some(ctx.arena.app(ctx.base.list_0, probe_ty))
                }
            }
        } else {
            Option::None
        };

        // A map or set `insert` into a collection (or function) slot updates one built for it.
        let into_coll = match want {
            SrcTy::Map(_, _) | SrcTy::Set(_) | SrcTy::Fn(_) => str_eq(mname.as_str(), "insert"),
            _ => false,
        };
        let keeps = into_coll || str_eq(mname.as_str(), "push") || str_eq(mname.as_str(), "set") || str_eq(mname.as_str(), "swap")
            || str_eq(mname.as_str(), "subrange") || str_eq(mname.as_str(), "truncate") || str_eq(mname.as_str(), "append");
        self.ob.want = if keeps && makes && !named { want } else { relied };
        self.ob.hint = hint;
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
                let seq = if let SrcTy::Seq(_, _) = want { want } else { seq_or(recv_src, want) };
                self.ob.want = self.ix.elem_src(srcs, ast, seq, src_self(locals.as_slice()));
                let v = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(elem_ty), locals, rec_ctx, next)?;
                let pushed = ctx.mk_app3(ctx.helpers.list_snoc_def, elem_ty, recv_t, v);
                return self.built(pushed);
            }
            if str_eq(mname.as_str(), "truncate") && args.len() == 1usize {
                ctx.ensure_list_take_helpers();
                let n_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let taken = ctx.mk_app3(ctx.helpers.list_take_def, elem_ty, n_t, recv_t);
                return self.built(taken);
            }
            if str_eq(mname.as_str(), "subrange") && args.len() == 2usize {
                let lo_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let hi_t = self.lower_expr(ctx, srcs, ast, args[1usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let dropped = ctx.mk_app3(ctx.helpers.list_drop_def, elem_ty, lo_t, recv_t);
                let recv_len = ctx.mk_app2(ctx.helpers.list_len_def, elem_ty, recv_t);
                if hi_t == recv_len {
                    return self.built(dropped);
                }
                let len_sub = ctx.mk_app2(ctx.base.nat_sub, hi_t, lo_t);
                let part = ctx.mk_app3(ctx.helpers.list_take_def, elem_ty, len_sub, dropped);
                return self.built(part);
            }
            if str_eq(mname.as_str(), "is_empty") && args.is_empty() {
                let len_t = ctx.mk_app2(ctx.helpers.list_len_def, elem_ty, recv_t);
                let eq_z = ctx.mk_eq(ctx.base.nat_ty, len_t, ctx.arena.nat_lit(0u64));
                return Result::Ok(if as_prop { eq_z } else { ctx.mk_app2(ctx.base.nat_beq, len_t, ctx.arena.nat_lit(0u64)) });
            }
            if str_eq(mname.as_str(), "map") && args.len() == 1usize {
                let fa = args[0usize].expr;
                let fparams = self.callee_param_tys(srcs, ast, fa, locals.as_slice());
                self.check_elems(ctx, srcs, ast, recv_id, recv_exp_ty, &fparams, 0usize, locals, rec_ctx, next)?;
                let elem_want = self.ix.elem_src(srcs, ast, want, src_self(locals.as_slice()));
                // The receiver is checked against `relied`, so its elements have that type.
                let args_src = (self.ix.elem_src(srcs, ast, relied, src_self(locals.as_slice())), SrcTy::Unknown);
                self.check_results(srcs, ast, fa, elem_want, args_src, locals.as_slice())?;
                self.fn_checked = fparams.is_some();
                self.fn_ret_want = elem_want;
                self.fn_args = args_src;
                let f_t = self.lower_expr(ctx, srcs, ast, fa, false, Option::None, locals, rec_ctx, next)?;
                self.fn_checked = false;
                self.fn_ret_want = SrcTy::Unknown;
                self.fn_args = (SrcTy::Unknown, SrcTy::Unknown);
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
                let mapped = ctx.mk_app4(ctx.helpers.list_map_def, elem_ty, b_ty, f_t, recv_t);
                return self.built(mapped);
            }
            if str_eq(mname.as_str(), "fold") && args.len() == 2usize {
                let fa = args[1usize].expr;
                let fparams = self.callee_param_tys(srcs, ast, fa, locals.as_slice());
                self.check_elems(ctx, srcs, ast, recv_id, recv_exp_ty, &fparams, 1usize, locals, rec_ctx, next)?;
                // The initial value and every result are passed back in as the accumulator.
                let mut acc_src = self.fold_acc_src(srcs, ast, &fparams, args[0usize].expr, locals.as_slice());
                // A `Word` result is range-checked as a whole; a compound one through the accumulator.
                let compound = makes && (if let SrcTy::Word(_, _) = want { false } else { true });
                if !self.ix.src_holds_machine(srcs, ast, acc_src) {
                    acc_src = if compound { want } else { SrcTy::Unknown };
                } else if compound && !self.ix.src_compat(srcs, ast, acc_src, want, 32u32) {
                    return Result::Err(SpecElabErr::Obligation(String::from_str("value may not fit its machine integer type")));
                }
                // The accumulator has the type the initial value and every result are checked
                // against; the elements that of the checked receiver.
                let args_src = (acc_src, self.ix.elem_src(srcs, ast, relied, src_self(locals.as_slice())));
                self.check_results(srcs, ast, fa, acc_src, args_src, locals.as_slice())?;
                self.ob.want = acc_src;
                let init_t = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, expected_ty, locals, rec_ctx, next)?;
                let acc_ty = match expected_ty {
                    Option::Some(et) => et,
                    Option::None => self.infer_ast_term_ty(ctx, init_t, locals.as_slice()),
                };
                let fn_exp = ctx.mk_arrow(acc_ty, ctx.mk_arrow(elem_ty, acc_ty));
                self.fn_checked = fparams.is_some();
                self.fn_ret_want = acc_src;
                self.fn_args = args_src;
                let f_t = self.lower_expr(ctx, srcs, ast, fa, false, Option::Some(fn_exp), locals, rec_ctx, next)?;
                self.fn_checked = false;
                self.fn_ret_want = SrcTy::Unknown;
                self.fn_args = (SrcTy::Unknown, SrcTy::Unknown);
                let folded = ctx.mk_app5(ctx.helpers.list_foldl_def, elem_ty, acc_ty, f_t, init_t, recv_t);
                // By induction: the initial value and every result are of the accumulator's type.
                if let SrcTy::Word(abits, asigned) = acc_src {
                    if self.results_checked(srcs, ast, fa, locals.as_slice()) {
                        self.ranged_term = Option::Some((folded, abits, asigned));
                    }
                }
                return self.built(folded);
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

        // 4. Built-in `Map` and `Set` methods.
        if let Option::Some(t) = self.lower_coll_method(ctx, srcs, ast, mname.as_str(), args, recv_t, recv_ty, recv_src, want, locals, rec_ctx, next)? {
            return Result::Ok(t);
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

        // 6. Built-in machine, `Nat` & `Int` methods; width and signedness come from the source type.
        let m = mname.as_str();
        let numeric = recv_ty == ctx.base.nat_ty || recv_ty == ctx.base.int_ty;
        // `min` / `max` may return the argument, which then has the receiver's machine type.
        if numeric && args.len() == 1usize && (str_eq(m, "min") || str_eq(m, "max")) {
            if let SrcTy::Word(bits, signed) = recv_src {
                let target = SrcTy::Word(bits, signed);
                self.ob.want = target;
                let cty = carrier(ctx, target);
                let _ = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, cty, locals, rec_ctx, next)?;
            }
        }
        let is_cast = str_eq(m, "cast_unsigned") || str_eq(m, "cast_signed");
        let arity: usize = if is_cast || str_eq(m, "wrapping_neg") { 0usize } else { 1usize };
        if numeric && (is_cast || is_wrap_method(m)) && args.len() == arity {
            let mut rs = recv_src;
            let is_shift = str_eq(m, "wrapping_shl") || str_eq(m, "wrapping_shr");
            if rs == SrcTy::Lit || rs == SrcTy::Unknown {
                // A literal receiver takes the type of the argument. Any other untyped receiver
                // has a width the context does not determine (mixed widths compare).
                if arity == 1usize && !is_shift && is_int_lit_expr(ast, recv_id) {
                    rs = self.src_ty(srcs, ast, args[0usize].expr, locals.as_slice());
                    if let SrcTy::Word(w, signed) = rs {
                        range_ob(&mut self.ob, ctx, recv_t, recv_ty == ctx.base.int_ty, w, signed)?;
                    }
                }
                if let SrcTy::Word(_, _) = rs {} else {
                    let mut y = ctx.arena.nat_lit(0u64);
                    if arity == 1usize {
                        y = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                    }
                    return method_any_width(&mut self.ob, ctx, m, recv_t, recv_ty == ctx.base.int_ty, y);
                }
            }
            let mut y = ctx.arena.nat_lit(0u64);
            if arity == 1usize {
                let mut ycarrier = ctx.base.nat_ty;
                if let SrcTy::Word(w, signed) = rs {
                    let (ybits, ysigned) = if is_shift { (32u32, false) } else { (w, signed) };
                    self.ob.want = SrcTy::Word(ybits, ysigned);
                    if ysigned {
                        ycarrier = ctx.base.int_ty;
                    }
                }
                y = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ycarrier), locals, rec_ctx, next)?;
            }
            return machine_method(&mut self.ob, ctx, m, recv_t, recv_ty == ctx.base.int_ty, rs, y);
        }
        if recv_ty == ctx.base.nat_ty {
            if str_eq(mname.as_str(), "max") && args.len() == 1usize {
                ctx.ensure_foundational_helpers();
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                return Result::Ok(ctx.mk_app2(ctx.helpers.nat_max_def, recv_t, b));
            }
            if str_eq(mname.as_str(), "pow") && args.len() == 1usize {
                let b = self.lower_expr(ctx, srcs, ast, args[0usize].expr, false, Option::Some(ctx.base.nat_ty), locals, rec_ctx, next)?;
                let r = ctx.mk_app2(ctx.base.nat_pow, recv_t, b);
                return pow_fits(&mut self.ob, ctx, r, recv_src, want, hint);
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
        }

        // A method on `Self` in a trait law's statement is the `impl`'s own trait method.
        if let Option::Some(impl_item) = self.trait_impl {
            let self_cic = ctx.unit_child_name(self.scope.cur_self_ty.as_str());
            if let TermNode::Const { name: r_cic, .. } = ctx.arena.term_node(rhead) {
                if r_cic == self_cic {
                    for ti in 0usize..self.trait_defs.len() {
                        if self.trait_defs[ti].0 != impl_item || !str_eq(self.trait_defs[ti].1.as_str(), mname.as_str()) { continue; }
                        let (f_cic, ret) = (self.trait_defs[ti].2, self.trait_defs[ti].3);
                        let mut cur = ctx.arena.app(ctx.arena.const_term(f_cic, &[]), recv_t);
                        for ai in 0usize..args.len() {
                            let av = self.lower_expr(ctx, srcs, ast, args[ai].expr, false, Option::None, locals, rec_ctx, next)?;
                            cur = ctx.arena.app(cur, av);
                        }
                        if as_prop && ret == ctx.base.bool_ty {
                            return Result::Ok(ctx.mk_eq(ctx.base.bool_ty, cur, ctx.base.bool_true));
                        }
                        return Result::Ok(cur);
                    }
                    // An inherent method of the same name is not what the statement says.
                    if self.trait_stmt {
                        let mut msg = String::from_str("a trait law calls a method the `impl` does not define: ");
                        msg.push_str(mname.as_str());
                        return Result::Err(SpecElabErr::UnsupportedExpr(msg));
                    }
                }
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
                            self.require_unique(type_key(stn.as_str()).as_str())?;
                            target_fidx = Option::Some(fidx);
                            break;
                        }
                    }
                }
            }
        }
        if let Option::Some(fidx) = target_fidx {
            self.require_unique(self.fns[fidx].full_name.as_str())?;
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
            let full = self.fns[fidx].full_name.clone();
            // An executable model takes and returns bit patterns.
            let (bits, ret_bits) = self.exec_boundary(srcs, ast, fidx)?;
            let mut self_t = recv_t;
            if bits.len() > 0usize && bits[0usize] != 0u32 {
                let is_int = recv_ty == ctx.base.int_ty;
                range_ob(&mut self.ob, ctx, recv_t, is_int, bits[0usize], true)?;
                let x = to_int(ctx, recv_t, is_int);
                self_t = to_bits(ctx, x, bits[0usize]);
            }
            let skip = ptys.len().saturating_sub(args.len() + 1usize);
            let mut cur = ctx.arena.app(ctx.arena.const_term(f_cic, &[]), self_t);
            let mut actuals = Vec::<TermId>::with_capacity(args.len() + 1usize);
            actuals.push(self_t);
            for ai in 0usize..args.len() {
                let pi = skip + ai + 1usize;
                let exp_a = if pi < ptys.len() { Option::Some(ptys[pi]) } else { Option::None };
                // Elements written into a sequence have its element type, not the generic `T`.
                let mut slot = SrcTy::Unknown;
                if rhead == ctx.base.list_0 {
                    let seq = if let SrcTy::Seq(_, _) = want { want } else { seq_or(recv_src, want) };
                    if ai == 1usize && str_eq(mname.as_str(), "set") {
                        slot = self.ix.elem_src(srcs, ast, seq, src_self(locals.as_slice()));
                    } else if ai == 0usize && str_eq(mname.as_str(), "append") {
                        slot = seq;
                    }
                }
                let av = if ai + 1usize < bits.len() && bits[ai + 1usize] != 0u32 {
                    self.lower_bits_arg(ctx, srcs, ast, args[ai].expr, bits[ai + 1usize], locals, rec_ctx, next)?
                } else if slot == SrcTy::Unknown {
                    self.lower_arg(ctx, srcs, ast, &full, ai + 1usize, args[ai].expr, exp_a, locals, rec_ctx, next)?
                } else {
                    self.ob.want = slot;
                    let exp = match carrier(ctx, slot) { Option::Some(c) => Option::Some(c), Option::None => exp_a };
                    self.lower_expr(ctx, srcs, ast, args[ai].expr, false, exp, locals, rec_ctx, next)?
                };
                actuals.push(av);
                cur = ctx.arena.app(cur, av);
            }
            self.require_pre(ctx, srcs, ast, &full, actuals.as_slice(), locals.as_slice(), next)?;
            if ret_bits != 0u32 {
                cur = cast_signed(ctx, cur, ret_bits)?;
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
        if let Option::Some(why) = spec_arms_refusal(srcs, ast, arms) {
            return Result::Err(SpecElabErr::UnsupportedExpr(why));
        }
        let next = limit - 1u32;
        let (want, hint) = self.ob.take();
        let scrut_src = self.src_ty(srcs, ast, scrut_id, locals.as_slice());
        // Pattern bindings take their types from the scrutinee's, so it is checked against it.
        self.ob.want = self.relied_src(srcs, ast, scrut_id, locals.as_slice());
        let scrut_t = self.lower_expr(ctx, srcs, ast, scrut_id, false, Option::None, locals, rec_ctx, next)?;
        let scrut_ty = self.infer_ast_term_ty(ctx, scrut_t, locals.as_slice());
        let (shead, sargs) = ctx.unfold_app_head(scrut_ty);

        // Option match -> `<unit_ns>.Option.rec`!
        if ctx.helpers.opt_emitted && shead == ctx.helpers.opt_0 && sargs.len() == 1usize {
            let elem_ty = sargs[0usize];
            let none_arm = find_ast_arm(srcs, ast, arms, "None", &[]);
            let payload = Vec::from([String::from_str("0")]);
            let some_arm = find_ast_arm(srcs, ast, arms, "Some", payload.as_slice());
            let none_e = match none_arm {
                Option::Some((be, _)) => be,
                Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing Option::None arm"))),
            };
            let (some_e, some_pnames) = match some_arm {
                Option::Some(v) => v,
                Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing Option::Some arm"))),
            };
            self.ob.expect(want, hint);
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
            let vname = if !some_pnames.is_empty() { some_pnames[0usize].clone() } else { String::from_str("_") };
            let mark = locals.len();
            let esrc = self.ix.opt_elem(srcs, ast, scrut_src);
            locals.push(AstLocal { name: vname, fvar: fx, term: x_t, ty: elem_ty, src: esrc });
            self.ob.expect(want, hint);
            let some_body = self.lower_expr(ctx, srcs, ast, some_e, as_prop, Option::Some(res_ty), locals, rec_ctx, next)?;
            while locals.len() > mark decreases locals.len() { let _ = locals.pop(); }
            let some_val = self.bind_lam(ctx, ctx.base.nm_x, elem_ty, fx, some_body);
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
            // Each arm runs under what the scrutinee says about it.
            let c = self.lower_expr(ctx, srcs, ast, scrut_id, true, Option::Some(ctx.base.prop_ty), locals, rec_ctx, next)?;
            let not_c = ctx.arena.app(ctx.base.not_c, c);
            self.ob.expect(want, hint);
            let f_v = self.lower_under(ctx, srcs, ast, f_e, as_prop, expected_ty, locals, rec_ctx, next, not_c)?;
            let res_ty = if as_prop {
                ctx.base.prop_ty
            } else {
                match expected_ty {
                    Option::Some(t) => t,
                    Option::None => self.infer_ast_term_ty(ctx, f_v, locals.as_slice()),
                }
            };
            self.ob.expect(want, hint);
            let t_v = self.lower_under(ctx, srcs, ast, t_e, as_prop, Option::Some(res_ty), locals, rec_ctx, next, c)?;
            let (fm, _) = ctx.fresh_fvar();
            let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, ctx.base.bool_ty, fm, res_ty);
            return Result::Ok(ctx.mk_app4(ctx.base.bool_rec_1, mot, f_v, t_v, scrut_t));
        }

        // Tuple match `match (a, b) { ... }` (2-tuple of inductives!).
        if let ExprKind::Tuple(targs) = &ast.exprs.as_slice()[(scrut_id).as_usize()].kind {
            if targs.len() == 2usize {
                self.ob.expect(want, hint);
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
                let decl = self.ind_decl(k);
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
                    let matched = find_ast_arm(srcs, ast, arms, c_short.as_str(), c_fnames.as_slice());
                    let (arm_e, pat_names) = match matched {
                        Option::Some(v) => v,
                        Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive match"))),
                    };
                    let mark = locals.len();
                    let mut f_binds = Vec::<(NameId, FVarId, TermId)>::with_capacity(c_fields.len());
                    for fi in 0usize..c_fields.len() {
                        let (fv, ft) = ctx.fresh_fvar();
                        let vname = if fi < pat_names.len() { pat_names[fi].clone() } else { String::from_str("_") };
                        f_binds.push((c_fields[fi].name, fv, c_fields[fi].ty));
                        let fsrc = self.field_src(srcs, ast, decl, c_short.as_str(), fi);
                        locals.push(AstLocal { name: vname, fvar: fv, term: ft, ty: c_fields[fi].ty, src: fsrc });
                    }
                    self.ob.expect(want, hint);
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
                        m_body = self.bind_lam(ctx, f_binds[fi2].0, f_binds[fi2].2, f_binds[fi2].1, m_body);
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
        let (want, hint) = self.ob.take();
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
        let (d0, d1) = (self.ind_decl(k0), self.ind_decl(k1));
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
            let mut fn0 = Vec::<String>::new();
            if let Option::Some(im) = ctx.inducts.get(&k0) {
                s0 = im.ctors[c0].short_name.clone();
                for fi in 0usize..im.ctors[c0].fields.len() { f0.push(im.ctors[c0].fields[fi].copy()); fn0.push(im.ctors[c0].field_names[fi].clone()); }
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
                let mut fn1 = Vec::<String>::new();
                if let Option::Some(im) = ctx.inducts.get(&k1) {
                    s1 = im.ctors[c1].short_name.clone();
                    for fi in 0usize..im.ctors[c1].fields.len() { f1.push(im.ctors[c1].fields[fi].copy()); fn1.push(im.ctors[c1].field_names[fi].clone()); }
                }
                let matched = find_ast_tuple2_arm(srcs, ast, arms, s0.as_str(), s1.as_str(), fn0.as_slice(), fn1.as_slice());
                let (arm_e, p0_names, p1_names) = match matched {
                    Option::Some(v) => v,
                    Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-exhaustive tuple match"))),
                };
                let mark1 = locals.len();
                for fi in 0usize..fb0.len() {
                    if fi < p0_names.len() && !str_eq(p0_names[fi].as_str(), "_") {
                        locals.push(AstLocal { name: p0_names[fi].clone(), fvar: fb0[fi].1, term: fb0[fi].2, ty: fb0[fi].3, src: self.field_src(srcs, ast, d0, s0.as_str(), fi) });
                    }
                }
                let mut fb1 = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(f1.len());
                for fi in 0usize..f1.len() {
                    let (fv, ft) = ctx.fresh_fvar();
                    fb1.push((f1[fi].name, fv, ft, f1[fi].ty));
                    if fi < p1_names.len() && !str_eq(p1_names[fi].as_str(), "_") {
                        locals.push(AstLocal { name: p1_names[fi].clone(), fvar: fv, term: ft, ty: f1[fi].ty, src: self.field_src(srcs, ast, d1, s1.as_str(), fi) });
                    }
                }
                self.ob.expect(want, hint);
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
                    body = self.bind_lam(ctx, fb1[fi2].0, fb1[fi2].3, fb1[fi2].1, body);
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
                m0 = self.bind_lam(ctx, fb0[fi2].0, fb0[fi2].3, fb0[fi2].1, m0);
            }
            outer = ctx.arena.app(outer, m0);
        }
        Result::Ok(ctx.arena.app(outer, t0))
    }

    // ---- Pass 3: Law Elaboration & Genuine CIC Proof Synthesis --------------------------------------

    fn method_name_taken(&self, full: &String) -> bool {
        if self.fn_by_full.contains_key(full) { return true; }
        for i in 0usize..self.fns.len() {
            if str_eq(self.fns[i].full_name.as_str(), full.as_str()) { return true; }
        }
        false
    }

    /// Lowers the ghost method `mi` of the trait `impl` `impl_item` from its source, which checks the
    /// obligations of its body and proves its `ensures`. Gives the definition and its result type.
    fn define_ghost_method(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, impl_item: u32, self_ty: &String, mi: usize) -> Result<(NameId, TermId), SpecElabErr> with Alloc + div {
        let it = (&ast.items.as_slice()[(Id::from_raw(impl_item)).as_usize()]);
        let ItemKind::Impl(imp) = &it.kind else { return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing impl"))); };
        let mem = &imp.members[mi];
        let ImplMemberKind::Fn(f) = &mem.kind else { return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("missing impl fn"))); };
        let sname = decl_ident_str(srcs, f.name);
        let mut full = self_ty.clone();
        full.push_str("::");
        full.push_str(sname.as_str());
        // Another method of the type may have the name: a definition of its own is needed. An
        // inherent method keeps its name, under which its signature is already known.
        let taken = self.method_name_taken(&full);
        let mut leaf = sname.clone();
        if taken {
            let mut tag = String::from_str("#impl");
            crate::proof_diag::push_dec(&mut tag, impl_item as u64);
            if imp.trait_ty.is_some() { full.push_str(tag.as_str()); }
            leaf.push_str(tag.as_str());
        }
        self.scope.check_method_generics(srcs, &f.generics);
        if !self.scope.refusal.is_empty() {
            return Result::Err(SpecElabErr::UnsupportedExpr(self.scope.refusal.clone()));
        }
        let self_decl = self.ix.decl_of(self_ty.as_str());
        self.ix.add_trait_method(full.clone(), self_decl, f);
        let fidx = self.fns.len();
        let key_id = self.alloc_key();
        if taken { let _ = self.cic_leaf.insert(u32::truncate(fidx), leaf); }
        self.fns.push(AstFnEntry {
            key_id,
            full_name: full.clone(),
            short_name: sname,
            self_type_name: Option::Some(self_ty.clone()),
            item_id: impl_item,
            impl_member_idx: Option::Some(mi),
            is_const: false,
            is_ghost: true,
            is_open: true,
            emitted: false,
            in_progress: false,
        });
        // Its own `requires` are found by its name.
        let named = !self.fn_by_full.contains_key(&full);
        if named { let _ = self.fn_by_full.insert(full.clone(), fidx); }
        let cic = self.elaborate_fn_idx(ctx, srcs, ast, fidx);
        if named { let _ = self.fn_by_full.remove(&full); }
        let cic = cic?;
        let Option::Some(dm) = ctx.defs.get(&key_id) else { return Result::Err(SpecElabErr::UnsupportedExpr(full)); };
        let ret = dm.ret_ty;
        ctx.checked_bodies.push(((mem.span.file.0 as u64) << 32u32) | (mem.span.lo as u64));
        Result::Ok((cic, ret))
    }

    /// Checks the ghost methods that nothing else reads as ghost: those of trait `impl`s that no law
    /// statement has defined, and unmarked ones of a ghost type's or `ghost` inherent `impl`.
    fn check_other_ghost_methods(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], files: &[AstFile], ast: &AstArena) -> Result<(), SpecElabErr> with Alloc + div {
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for ii in 0u32..items.len() {
                let impl_item = items.at(ii).index();
                let it = (&ast.items.as_slice()[(items.at(ii)).as_usize()]);
                let ItemKind::Impl(imp) = &it.kind else { continue; };
                let self_ty = match &ast.types.as_slice()[(imp.self_ty).as_usize()].kind {
                    TypeKind::Path { path, .. } => type_path_last(srcs, path),
                    _ => { continue; }
                };
                let ghost_self = match self.type_by_name.get(&self_ty) {
                    Option::Some(tidx) => ast.items.as_slice()[(Id::from_raw(self.types[*tidx].item_id)).as_usize()].mods.ghost_span.is_some(),
                    Option::None => false,
                };
                for mi in 0usize..imp.members.len() {
                    let mem = &imp.members[mi];
                    let ImplMemberKind::Fn(f) = &mem.kind else { continue; };
                    let marked = mem.mods.ghost_span.is_some();
                    if f.body.is_none() || !(it.mods.ghost_span.is_some() || marked || ghost_self) { continue; }
                    if imp.trait_ty.is_none() && marked { continue; }
                    let sname = decl_ident_str(srcs, f.name);
                    let mut known = false;
                    for i in 0usize..self.trait_defs.len() {
                        if self.trait_defs[i].0 == impl_item && str_eq(self.trait_defs[i].1.as_str(), sname.as_str()) { known = true; }
                    }
                    if !known { let _ = self.define_ghost_method(ctx, srcs, ast, impl_item, &self_ty, mi)?; }
                }
            }
        }
        Result::Ok(())
    }

    /// Defines the methods of its own `impl` that the statement of the trait law `lidx` calls: the
    /// `Core₀` function of an executable one, the source body of one of a ghost type.
    fn define_trait_methods(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, lidx: usize, core: Option<(&HirArena, &CoreElabOutput)>) -> Result<(), SpecElabErr> with Alloc + div {
        let Option::Some((trait_item, trait_member)) = self.laws[lidx].trait_law else { return Result::Ok(()); };
        let impl_item = self.laws[lidx].item_id;
        let self_ty = match &self.laws[lidx].self_type_name { Option::Some(s) => s.clone(), Option::None => String::new() };
        let it = (&ast.items.as_slice()[(Id::from_raw(impl_item)).as_usize()]);
        let ItemKind::Impl(imp) = &it.kind else { return Result::Ok(()); };
        let ItemKind::Trait(tr) = &ast.items.as_slice()[(Id::from_raw(trait_item)).as_usize()].kind else { return Result::Ok(()); };
        let stmt = span_to_string(srcs, tr.members[trait_member].span);
        let ghost_self = match self.type_by_name.get(&self_ty) {
            Option::Some(tidx) => ast.items.as_slice()[(Id::from_raw(self.types[*tidx].item_id)).as_usize()].mods.ghost_span.is_some(),
            Option::None => false,
        };
        for mi in 0usize..imp.members.len() {
            let mem = &imp.members[mi];
            let ImplMemberKind::Fn(f) = &mem.kind else { continue; };
            let sname = decl_ident_str(srcs, f.name);
            let mut call = String::from_str(".");
            call.push_str(sname.as_str());
            if !text_has_suffix_ident(stmt.as_str(), call.as_str()) { continue; }
            let mut known = false;
            for i in 0usize..self.trait_defs.len() {
                if self.trait_defs[i].0 == impl_item && str_eq(self.trait_defs[i].1.as_str(), sname.as_str()) { known = true; }
            }
            if known { continue; }
            let mut full = self_ty.clone();
            full.push_str("::");
            full.push_str(sname.as_str());
            let mut why = String::from_str("cannot state the trait's law about ");
            why.push_str(full.as_str());
            // A law over all values says nothing of a method that demands more of them.
            for ci in 0u32..f.tail.clauses.len() {
                if ast.clauses.as_slice()[(f.tail.clauses.at(ci)).as_usize()].kind == ClauseKind::Requires {
                    why.push_str(": the method has a `requires` clause");
                    return Result::Err(SpecElabErr::UnsupportedExpr(why));
                }
            }
            // An exec method is its Core0 model; a ghost one, or one on a ghost type that has
            // none, is lowered from its source.
            let ghost_fn = it.mods.ghost_span.is_some() || mem.mods.ghost_span.is_some();
            let modeled = match core {
                Option::Some((hir, core_out)) => {
                    if ghost_fn { Option::None } else { elaborate_core_trait_method(ctx, hir, core_out, sname.as_str(), mem.span.lo, mem.span.hi) }
                }
                Option::None => Option::None,
            };
            let (cic, ret) = match modeled {
                Option::Some(r) => {
                    let cic = r?;
                    let Option::Some(ret) = ctx.def_ret_by_cic.get(&cic.index()) else { return Result::Err(SpecElabErr::UnsupportedExpr(why)); };
                    (cic, *ret)
                }
                Option::None => {
                    if !ghost_fn && !ghost_self {
                        why.push_str(": no one Core0 function models it");
                        return Result::Err(SpecElabErr::UnsupportedExpr(why));
                    }
                    // Calls in the statement are typed by the name, so it must mean this method.
                    if self.method_name_taken(&full) {
                        why.push_str(": another method of the type has its name");
                        return Result::Err(SpecElabErr::UnsupportedExpr(why));
                    }
                    self.define_ghost_method(ctx, srcs, ast, impl_item, &self_ty, mi)?
                }
            };
            self.trait_defs.push((impl_item, sname, cic, ret));
        }
        Result::Ok(())
    }

    fn elaborate_law_idx(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        lidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        if let Option::Some(n) = self.family_rule_law(ctx, lidx) { return Result::Ok(n); }
        let frame = self.ob.enter();
        self.fam.begin_law();
        let r = self.elaborate_law_decl(ctx, srcs, ast, lidx);
        self.ob.leave(frame);
        in_decl(r, self.laws[lidx].full_name.as_str())
    }

    fn elaborate_law_decl(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        lidx: usize,
    ) -> Result<NameId, SpecElabErr> with Alloc + div {
        let self_ty = match &self.laws[lidx].self_type_name { Option::Some(s) => s.clone(), Option::None => String::new() };
        let file = (&ast.items.as_slice()[(Id::from_raw(self.laws[lidx].item_id)).as_usize()]).span.file.0;
        let (outer, outer_file) = self.set_scope(self_ty, file);
        if self.laws[lidx].trait_law.is_some() { self.trait_impl = Option::Some(self.laws[lidx].item_id); }
        let res = self.elaborate_law_in_scope(ctx, srcs, ast, lidx);
        self.trait_impl = Option::None;
        self.scope.stmt_file = Option::None;
        let _ = self.set_scope(outer, outer_file);
        res
    }

    fn elaborate_law_in_scope(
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
                    self.require_unique(type_key(stn.as_str()).as_str())?;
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
                _ => return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing impl law"), notes: String::new() }),
            },
            _ => return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing law item"), notes: String::new() }),
        };
        // A trait `impl`'s law proves the trait's statement; its own item only names the parameters.
        let stmt_ref: &LawItem = match self.laws[lidx].trait_law {
            Option::Some((ti, tm)) => match &ast.items.as_slice()[(Id::from_raw(ti)).as_usize()].kind {
                ItemKind::Trait(tr) => match &tr.members[tm].kind {
                    TraitMemberKind::Law(l) => l,
                    _ => return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing trait law") }),
                },
                _ => return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing trait") }),
            },
            Option::None => law_ref,
        };

        // The statement's names are also checked where the trait writes them.
        if let Option::Some((ti, _)) = self.laws[lidx].trait_law {
            self.scope.stmt_file = Option::Some((&ast.items.as_slice()[(Id::from_raw(ti)).as_usize()]).span.file.0);
        }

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
        let mut uint_param_bounds = Vec::<(TermId, u32)>::new();
        if law_ref.params.self_param.is_some() {
            let st_t = match self_ty_cic {
                Option::Some(t) => t,
                Option::None => {
                    self.truncate_generics(g_mark);
                    return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: String::from_str("missing Self type in law"), notes: String::new() });
                }
            };
            let (fv, ft) = ctx.fresh_fvar();
            let nm = ctx.arena.intern_name(&Name::str1("self"));
            param_binds.push((String::from_str("self"), nm, fv, ft, st_t));
            env.st.vars.push(VarBind { fvar: fv, term: ft, ty: st_t });
            let ssrc = match &self_ty_name_opt {
                Option::Some(stn) => match self.ix.decl_of(stn.as_str()) {
                    Option::Some(d) => SrcTy::Named(d),
                    Option::None => SrcTy::Unknown,
                },
                Option::None => SrcTy::Unknown,
            };
            env.locals.push(AstLocal { name: String::from_str("self"), fvar: fv, term: ft, ty: st_t, src: ssrc });
            env.law_param_names.push(String::from_str("self"));
        }
        for pi in 0usize..stmt_ref.params.params.len() {
            let vp = &stmt_ref.params.params[pi];
            let pstr = pat_ident_name(srcs, ast, law_ref.params.params[pi].pat);
            let pnm = ctx.arena.intern_name(&Name::str1(pstr.as_str()));
            let pty = match self.lower_type(ctx, srcs, ast, vp.ty, self_ty_cic, Option::None, 32u32) {
                Result::Ok(t) => t,
                Result::Err(e) => {
                    self.truncate_generics(g_mark);
                    return Result::Err(e);
                }
            };
            let (fv, ft) = ctx.fresh_fvar();
            let psrc = self.type_src(srcs, ast, vp.ty, env.locals.as_slice());
            if let SrcTy::Word(w, false) = psrc {
                if w <= 64u32 {
                    uint_param_bounds.push((ft, w));
                }
            }
            param_binds.push((pstr.clone(), pnm, fv, ft, pty));
            env.st.vars.push(VarBind { fvar: fv, term: ft, ty: pty });
            env.locals.push(AstLocal { name: pstr.clone(), fvar: fv, term: ft, ty: pty, src: psrc });
            env.law_param_names.push(pstr);
        }

        // A machine parameter lies in its type's range.
        let mut compound = Vec::<TermId>::new();
        self.assume_ranges(ctx, srcs, ast, env.locals.as_slice(), &mut compound, false);

        // 2. Lower EXACT `requires` and `ensures` clauses!
        self.ob.owed.clear();
        self.ob.defer_exec = true;
        let mut req_binds = Vec::<(FVarId, TermId, TermId)>::new();
        let mut ens_props = Vec::<TermId>::new();
        // The statement is written with the trait's parameter names.
        let impl_locals = env.locals.len();
        if self.laws[lidx].trait_law.is_some() {
            for pi in 0usize..stmt_ref.params.params.len() {
                let tname = pat_ident_name(srcs, ast, stmt_ref.params.params[pi].pat);
                let (fv, ft, pty) = (param_binds[pi].2, param_binds[pi].3, param_binds[pi].4);
                let src = env.locals[pi].src;
                env.locals.push(AstLocal { name: tname, fvar: fv, term: ft, ty: pty, src });
            }
            self.trait_stmt = true;
        }
        for ci in 0u32..stmt_ref.clauses.len() {
            let cl = (&ast.clauses.as_slice()[(stmt_ref.clauses.at(ci)).as_usize()]);
            if cl.kind == ClauseKind::Requires {
                let rp = match self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 44u32) {
                    Result::Ok(t) => t,
                    Result::Err(e) => {
                        self.truncate_generics(g_mark);
                        return Result::Err(e);
                    }
                };
                let (fh, ht) = ctx.fresh_fvar();
                req_binds.push((fh, ht, rp));
                self.fam.label(srcs, cl.label, ht, rp);
                ctx.assume_hyp(&mut env.st, ht, rp, 12u32);
                self.ob.assume_bound(fh, ht, rp);
            } else if cl.kind == ClauseKind::Ensures {
                // Earlier clauses may justify the definedness of later ones.
                let mark = self.ob.hyps.len();
                for ei in 0usize..ens_props.len() {
                    let _ = self.ob.assume(ctx, ens_props[ei]);
                }
                let ep_res = self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 44u32);
                self.ob.pop_hyps(mark);
                let ep = match ep_res {
                    Result::Ok(t) => t,
                    Result::Err(e) => {
                        self.truncate_generics(g_mark);
                        return Result::Err(e);
                    }
                };
                if let Option::Some(cj) = &cl.by_call {
                    let (lenient, proof_steps) = (self.ob.lenient, self.ob.proof_steps);
                    self.ob.lenient = true;
                    self.ob.proof_steps = true;
                    self.assume_callj_law_hints(ctx, srcs, ast, cj, &mut env.st);
                    self.ob.lenient = lenient;
                    self.ob.proof_steps = proof_steps;
                }
                ens_props.push(ep);
            }
        }

        self.ob.defer_exec = false;
        self.trait_stmt = false;
        self.scope.stmt_file = Option::None;
        while env.locals.len() > impl_locals decreases env.locals.len() { let _ = env.locals.pop(); }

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
        if let Option::Some(goal) = self.ob.discharge_owed(ctx, &env.st) {
            self.truncate_generics(g_mark);
            note_law_goal(ctx, &env, it.span.lo, "this call's `requires` was not proved", goal);
            return Result::Err(SpecElabErr::Obligation(String::from_str("precondition of an executable function call in a law's statement may not hold")));
        }

        // 4. Synthesize GENUINE CIC proof term guided by the law's body!
        // Terms lowered inside the body are proof steps checked by the kernel, not part of the statement.
        self.ob.lenient = true;
        self.ob.proof_steps = true;
        self.ob.collect = true;
        self.ob.owed.clear();
        self.law_reqs.clear();
        self.law_req_params.clear();
        for i in 0usize..req_binds.len() { self.law_reqs.push(req_binds[i].2); }
        for i in 0usize..param_binds.len() { self.law_req_params.push(param_binds[i].2); }
        self.law_calls.clear();
        let mut checked_mark = ctx.model_proofs.checked_asserts().len();
        let mut pf_res = match &law_ref.body {
            LawBody::Block(bid) => self.prove_with_ast_block(ctx, srcs, ast, *bid, &mut env, goal_prop, 64u32),
            LawBody::ByCall(cj) => {
                self.assume_callj_law_hints(ctx, srcs, ast, cj, &mut env.st);
                ctx.prove_goal(&mut env.st, goal_prop, 10u32)
            }
            LawBody::None => match imported_law(ctx, srcs, ast, it, gen_binds.len(), param_binds.as_slice(), req_binds.as_slice()) { Option::Some(p) => Result::Ok(p), Option::None => ctx.prove_goal(&mut env.st, goal_prop, 10u32) },
        };
        if pf_res.is_err() && (!uint_param_bounds.is_empty() || !compound.is_empty()) {
            for ci in 0usize..compound.len() {
                let (fh, ht) = ctx.fresh_fvar();
                req_binds.push((fh, ht, compound[ci]));
                ctx.assume_hyp(&mut env.st, ht, compound[ci], 4u32);
            }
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
            checked_mark = ctx.model_proofs.checked_asserts().len();
            self.ob.owed.clear();
            self.law_calls.clear();
            pf_res = match &law_ref.body {
                LawBody::Block(bid) => self.prove_with_ast_block(ctx, srcs, ast, *bid, &mut env, goal_prop, 64u32),
                LawBody::ByCall(_) | LawBody::None => ctx.prove_goal(&mut env.st, goal_prop, 10u32),
            };
        }
        if pf_res.is_ok() {
            let at = it.span.lo;
            if let Result::Err(m) = self.check_owed(ctx, &mut env, at) { pf_res = Result::Err(m); }
        }
        self.ob.lenient = false;
        self.ob.proof_steps = false;
        self.ob.collect = false;
        self.ob.owed.clear();
        // The walk above skips what it does not reach: such an `assert` or effect is unchecked.
        if pf_res.is_ok() {
            if let Option::Some(m) = law_unchecked(srcs, ast, it, mem_idx_opt, ctx.model_proofs.checked_asserts(), checked_mark) { pf_res = Result::Err(m); }
        }
        if pf_res.is_ok() {
            if let LawBody::Block(bid) = &law_ref.body {
                if let Option::Some(m) = self.law_call_unchecked(srcs, ast, *bid, env.law_name.as_str()) { pf_res = Result::Err(m); }
            }
        }
        let mut pf = match pf_res {
            Result::Ok(p) => p,
            Result::Err(reason) => {
                self.truncate_generics(g_mark);
                name_locals(ctx, &env.locals);
                let mut notes = String::from_str("  in ");
                let place = ctx.diag.place(full_name.as_str(), it.span.lo);
                notes.push_str(place.as_str());
                notes.push_str("\n    law goal: ");
                let goal = ctx.goal_text(goal_prop);
                notes.push_str(goal.as_str());
                notes.push_str("\n");
                let more = ctx.diag.report(full_name.as_str());
                notes.push_str(more.as_str());
                return Result::Err(SpecElabErr::ProofFailed { law_name: full_name, detail: reason, notes });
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
            self.ob.bind(ctx, param_binds[pi2].1, param_binds[pi2].4, param_binds[pi2].2);
            pf = ctx.mk_lam_fv(param_binds[pi2].1, BinderInfo::Default, param_binds[pi2].4, param_binds[pi2].2, pf);
        }
        let mut gi2 = gen_binds.len();
        while gi2 > 0usize decreases gi2 {
            gi2 -= 1usize;
            full_ty = ctx.mk_forall_fv(gen_binds[gi2].0, BinderInfo::Default, ctx.base.type0_ty, gen_binds[gi2].1, full_ty);
            self.ob.bind(ctx, gen_binds[gi2].0, ctx.base.type0_ty, gen_binds[gi2].1);
            pf = ctx.mk_lam_fv(gen_binds[gi2].0, BinderInfo::Default, ctx.base.type0_ty, gen_binds[gi2].1, pf);
        }

        self.truncate_generics(g_mark);
        let obs = self.ob.pending();
        pf = wrap_obligations(ctx, obs.as_slice(), pf)?;
        ctx.record_thm(law_cic_name, Vec::new(), full_ty, pf, false);
        let _ = ctx.laws.insert(key_id, LawMeta {
            cic_name: law_cic_name,
            prop_ty: full_ty,
            param_count: gen_binds.len() + param_binds.len(),
            req_count: req_binds.len(),
        });
        // A trait `impl`'s law is named by its type: many `impl`s share the short name.
        if self.laws[lidx].trait_law.is_none() { let _ = self.law_by_name.insert(short_name, key_id); }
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
                        ExprKind::Match { .. } | ExprKind::If { .. } | ExprKind::Induction { .. } | ExprKind::Quant { is_forall: true, .. } => {
                            if si + 1u32 == blk.stmts.len() && blk.tail.is_none() {
                                let pf = self.prove_with_ast_expr(ctx, srcs, ast, *expr, env, goal, next)?;
                                return Result::Ok(wrap_lets(ctx, let_wraps.as_slice(), pf));
                            }
                            // Non-final `if cond { lemma_call(); }` splits the remaining block via `Decidable.byCases`!
                            if let ExprKind::If { cond, then_block, else_expr } = ek {
                                let lowered = self.lower_expr(ctx, srcs, ast, *cond, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32);
                                self.check_owed(ctx, env, st.span.lo)?;
                                if let Result::Ok(c_prop) = lowered {
                                    if let Option::Some(dec) = ctx.build_decidable(c_prop, 12u32) {
                                        let (fh_t, ht) = ctx.fresh_fvar();
                                        let mut env_t = env.clone_env();
                                        ctx.assume_hyp(&mut env_t.st, ht, c_prop, 4u32);
                                        let ck_t = self.exec_stmt_block_effects(ctx, srcs, ast, *then_block, &mut env_t)?;
                                        let pf_t = self.prove_with_ast_block_from(ctx, srcs, ast, bid, si + 1u32, &mut env_t, goal, next)?;
                                        let pf_t = wrap_lets(ctx, ck_t.as_slice(), pf_t);

                                        let not_c = ctx.arena.app(ctx.base.not_c, c_prop);
                                        let (fh_f, hf) = ctx.fresh_fvar();
                                        let mut env_f = env.clone_env();
                                        ctx.assume_hyp(&mut env_f.st, hf, not_c, 4u32);
                                        let mut ck_f = Vec::<(FVarId, TermId, TermId)>::new();
                                        if let Option::Some(ee) = else_expr {
                                            if let ExprKind::Block(eb) = &ast.exprs.as_slice()[(*ee).as_usize()].kind {
                                                ck_f = self.exec_stmt_block_effects(ctx, srcs, ast, *eb, &mut env_f)?;
                                            }
                                        }
                                        let pf_f = self.prove_with_ast_block_from(ctx, srcs, ast, bid, si + 1u32, &mut env_f, goal, next)?;
                                        let pf_f = wrap_lets(ctx, ck_f.as_slice(), pf_f);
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
                    self.check_owed(ctx, env, st.span.lo)?;
                }
                StmtKind::Assert { pred, by_just, .. } => {
                    let Result::Ok(p_t) = self.lower_expr(ctx, srcs, ast, *pred, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32) else {
                        ctx.diag.note(env.law_name.as_str(), st.span.lo, String::from_str("this `assert` cannot be expressed"));
                        return Result::Err(String::from_str("`assert` cannot be expressed"));
                    };
                    self.check_owed(ctx, env, st.span.lo)?;
                    let p_pf = match self.prove_assert_pred(ctx, srcs, ast, p_t, by_just, env, next) {
                        Result::Ok(p) => p,
                        Result::Err(why) => {
                            note_law_goal(ctx, env, st.span.lo, "this `assert` was not proved", p_t);
                            return Result::Err(why);
                        }
                    };
                    ctx.assume_hyp(&mut env.st, p_pf, p_t, 4u32);
                    let_wraps.push(ctx.model_proofs.checked_assert(blk.stmts.at(si).as_usize(), p_t, p_pf));
                }
                StmtKind::Let { pat, ty, init, .. } => {
                    let exp_t = match ty {
                        Option::Some(tid) => match self.lower_type(ctx, srcs, ast, *tid, Option::None, Option::None, 24u32) {
                            Result::Ok(t) => Option::Some(t),
                            Result::Err(_) => Option::None,
                        },
                        Option::None => Option::None,
                    };
                    let lsrc = match ty {
                        Option::Some(tid) => self.type_src(srcs, ast, *tid, env.locals.as_slice()),
                        Option::None => self.src_ty(srcs, ast, *init, env.locals.as_slice()),
                    };
                    let lowered = self.lower_expr(ctx, srcs, ast, *init, false, exp_t, &mut env.locals, Option::None, 32u32);
                    self.check_owed(ctx, env, st.span.lo)?;
                    if let Result::Ok(val_t) = lowered {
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
                            env.locals.push(AstLocal { name: pname, fvar: bfv, term: bound_t, ty: val_ty, src: lsrc });
                        } else {
                            let (fv, _) = ctx.fresh_fvar();
                            let_wraps.push((fv, val_ty, bound_t));
                            env.locals.push(AstLocal { name: pname, fvar: fv, term: bound_t, ty: val_ty, src: lsrc });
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

    /// Proves the preconditions of the calls lowered since the last check, in the proof state where
    /// they stand.
    fn check_owed(&mut self, ctx: &mut SpecElabCtx, env: &mut AstProofEnv, at: u32) -> Result<(), String> with Alloc + div {
        if self.ob.owed.len() == 0usize { return Result::Ok(()); }
        match self.ob.discharge_owed(ctx, &env.st) {
            Option::None => Result::Ok(()),
            Option::Some(goal) => {
                note_law_goal(ctx, env, at, "this call's `requires` was not proved", goal);
                Result::Err(String::from_str("the `requires` of a call in this proof was not proved"))
            }
        }
    }

    fn exec_stmt_block_effects(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        bid: BlockId,
        env: &mut AstProofEnv,
    ) -> Result<Vec<(FVarId, TermId, TermId)>, String> with Alloc + div {
        let blk = (&ast.blocks.as_slice()[(bid).as_usize()]);
        let mut checks = Vec::<(FVarId, TermId, TermId)>::new();
        for si in 0u32..blk.stmts.len() {
            let st = (&ast.stmts.as_slice()[(blk.stmts.at(si)).as_usize()]);
            match &st.kind {
                StmtKind::Expr { expr, .. } | StmtKind::GhostBlock(expr) | StmtKind::GhostExpr { expr, .. } => {
                    self.try_apply_lemma_stmt(ctx, srcs, ast, *expr, env);
                    self.check_owed(ctx, env, st.span.lo)?;
                }
                StmtKind::Assert { pred, by_just, .. } => {
                    let Result::Ok(p_t) = self.lower_expr(ctx, srcs, ast, *pred, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32) else {
                        ctx.diag.note(env.law_name.as_str(), st.span.lo, String::from_str("this `assert` cannot be expressed"));
                        return Result::Err(String::from_str("`assert` cannot be expressed"));
                    };
                    self.check_owed(ctx, env, st.span.lo)?;
                    let p_pf = match self.prove_assert_pred(ctx, srcs, ast, p_t, by_just, env, 8u32) {
                        Result::Ok(p) => p,
                        Result::Err(why) => {
                            note_law_goal(ctx, env, st.span.lo, "this `assert` was not proved", p_t);
                            return Result::Err(why);
                        }
                    };
                    ctx.assume_hyp(&mut env.st, p_pf, p_t, 4u32);
                    checks.push(ctx.model_proofs.checked_assert(blk.stmts.at(si).as_usize(), p_t, p_pf));
                }
                _ => {}
            }
        }
        if let Option::Some(tid) = blk.tail {
            self.try_apply_lemma_stmt(ctx, srcs, ast, tid, env);
            let at = (&ast.exprs.as_slice()[(tid).as_usize()]).span.lo;
            self.check_owed(ctx, env, at)?;
        }
        Result::Ok(checks)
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
        let site = (&ast.exprs.as_slice()[(eid).as_usize()]);
        let src_at = site.span.lo;
        let mut rule: Option<u32> = Option::None;
        let (callee_name, call_args) = match &site.kind {
            ExprKind::Call { callee, args } => match &ast.exprs.as_slice()[(*callee).as_usize()].kind {
                ExprKind::Path(p) => { rule = self.family_rule_called(srcs, p); (type_path_last(srcs, p), args.as_slice()) }
                _ => {
                    ctx.note_dropped(env.law_name.as_str(), src_at, "?", "the callee is not a plain name", 0usize);
                    return;
                }
            },
            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block(_) => {
                ctx.diag.note(env.law_name.as_str(), src_at, String::from_str("proof step dropped: an `if`, `match` or block here adds no facts"));
                return;
            }
            ExprKind::MethodCall { method, .. } => {
                let name = span_to_string(srcs, *method);
                self.owe_dropped_call(ctx, srcs, ast, eid, env, name.as_str());
                return;
            }
            _ => return,
        };
        let recursive = rule.is_none() && str_eq(callee_name.as_str(), env.law_name.as_str());

        // 1. Recursive call to the CURRENT law -> instantiate matching structural IH from `env.law_ihs`!
        if recursive {
            let mut lowered_args = Vec::<TermId>::with_capacity(call_args.len());
            for ai in 0usize..call_args.len() {
                match self.lower_expr(ctx, srcs, ast, call_args[ai].expr, false, Option::None, &mut env.locals, Option::None, 24u32) {
                    Result::Ok(t) => lowered_args.push(t),
                    Result::Err(_) => {
                        ctx.note_dropped(env.law_name.as_str(), src_at, callee_name.as_str(), "cannot be expressed", ai + 1usize);
                        return;
                    }
                }
            }
            let reqs_owed = self.owe_law_reqs(ctx, lowered_args.as_slice());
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
                                if let Result::Ok(req_pf) = ctx.prove_premise(&mut env.st, dom) {
                                    cur_pf = ctx.arena.app(cur_pf, req_pf);
                                    cur_ty = body;
                                    continue;
                                }
                            }
                        }
                        break;
                    }
                    if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) {
                        if ctx.arena.loose_bvar_bound(body) == 0u32 {
                            note_law_goal(ctx, env, src_at, "induction hypothesis: hypothesis not proved, so its conclusion is known only under it", dom);
                        }
                    }
                    ctx.assume_hyp(&mut env.st, cur_pf, cur_ty, 4u32);
                    if reqs_owed { self.law_calls.push(eid.as_usize()); }
                    return;
                }
            }
            if self.family_ih_call(ctx, env, lowered_args.as_slice()) {
                if reqs_owed { self.law_calls.push(eid.as_usize()); }
                return;
            }
        }

        // 2. Call to an earlier proved law in `self.law_by_name`!
        let law_key = match rule { Option::Some(k) => Option::Some(k), Option::None => match self.law_by_name.get(&callee_name) { Option::Some(k) => Option::Some(*k), Option::None => Option::None } };
        let lm_opt = match law_key {
            Option::Some(lk) => match ctx.laws.get(&lk) {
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
                                Result::Err(_) => {
                                    ctx.note_dropped(env.law_name.as_str(), src_at, callee_name.as_str(), "cannot be substituted into its theorem", ai + 1usize);
                                    ok = false;
                                    break;
                                }
                            };
                        }
                        Result::Err(_) => {
                            ctx.note_dropped(env.law_name.as_str(), src_at, callee_name.as_str(), "cannot be expressed", ai + 1usize);
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if ok {
                for _ in 0usize..lm.req_count {
                    if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur_ty) {
                        if let Result::Ok(req_pf) = ctx.prove_premise(&mut env.st, dom) {
                            cur_pf = ctx.arena.app(cur_pf, req_pf);
                            cur_ty = body;
                        } else {
                            let mut what = String::from_str("lemma call `");
                            what.push_str(callee_name.as_str());
                            what.push_str("` dropped: hypothesis not proved");
                            note_law_goal(ctx, env, src_at, what.as_str(), dom);
                            // The call owes it: `check_owed` tries again and refuses the law.
                            self.ob.owe(ctx, dom);
                            self.law_calls.push(eid.as_usize());
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if ok {
                ctx.assume_hyp(&mut env.st, cur_pf, cur_ty, 4u32);
                self.law_calls.push(eid.as_usize());
            }
        } else {
            let why = if recursive {
                "no induction hypothesis matches its arguments"
            } else {
                "it is not a `law` proved before this one"
            };
            ctx.note_dropped(env.law_name.as_str(), src_at, callee_name.as_str(), why, 0usize);
            if !recursive { self.owe_dropped_call(ctx, srcs, ast, eid, env, callee_name.as_str()); }
        }
    }

    /// Owes the `requires` of the law being proven at the arguments `args` of a recursive call.
    /// `false` when they cannot be stated.
    fn owe_law_reqs(&mut self, ctx: &mut SpecElabCtx, args: &[TermId]) -> bool with Alloc + div {
        if self.law_reqs.len() == 0usize { return true; }
        if args.len() != self.law_req_params.len() { return false; }
        // Through fresh variables, so that an argument that reads a parameter is not substituted.
        let mut tmps = Vec::<(FVarId, TermId)>::with_capacity(args.len());
        for i in 0usize..args.len() { tmps.push(ctx.fresh_fvar()); }
        for ri in 0usize..self.law_reqs.len() {
            let mut g = self.law_reqs[ri];
            for i in 0usize..args.len() { g = ctx.subst_fvar(g, self.law_req_params[i], tmps[i].1); }
            for i in 0usize..args.len() { g = ctx.subst_fvar(g, tmps[i].0, args[i]); }
            self.ob.owe(ctx, g);
        }
        true
    }

    /// The first call in the law's proof `bid` that the proof does not check and that has a
    /// `requires`, or that recurses into the law: a proof step that walks past one drops it.
    fn law_call_unchecked(&self, srcs: &[String], ast: &AstArena, bid: BlockId, law_name: &str) -> Option<String> with Alloc + div {
        let sp = ast.blocks.as_slice()[(bid).as_usize()].span;
        let exprs = ast.exprs.as_slice();
        // A justification's arguments are hints to the prover, not calls: nothing is taken from them.
        let mut hints = Vec::<Span>::new();
        for i in 0usize..exprs.len() {
            if !span_within(exprs[i].span, sp) { continue; }
            if let ExprKind::ByExpr(cj) = &exprs[i].kind { hints.push(cj.span); }
        }
        let stmts = ast.stmts.as_slice();
        for i in 0usize..stmts.len() {
            if !span_within(stmts[i].span, sp) { continue; }
            if let StmtKind::Assert { by_just: Option::Some(AssertBy::Call(cj)), .. } = &stmts[i].kind { hints.push(cj.span); }
        }
        for i in 0usize..exprs.len() {
            if !span_within(exprs[i].span, sp) { continue; }
            let mut hinted = false;
            for k in 0usize..hints.len() { hinted = hinted || span_within(exprs[i].span, hints[k]); }
            if hinted { continue; }
            let (name, recursive) = match &exprs[i].kind {
                ExprKind::Call { callee, .. } => match &exprs[(*callee).as_usize()].kind {
                    ExprKind::Path(p) => {
                        let n = type_path_last(srcs, p);
                        let r = str_eq(n.as_str(), law_name);
                        (n, r)
                    }
                    _ => (String::from_str("?"), false),
                },
                ExprKind::MethodCall { method, .. } => (span_to_string(srcs, *method), false),
                _ => continue,
            };
            let mut seen = false;
            for k in 0usize..self.law_calls.len() {
                if self.law_calls[k] == i { seen = true; break; }
            }
            if seen { continue; }
            let mut why = String::new();
            if recursive {
                why.push_str("a recursive call applies no induction hypothesis, so its measure may not go down, at line ");
            } else if self.law_has_requires(ast, name.as_str()) {
                why.push_str("the `requires` of `");
                why.push_str(name.as_str());
                why.push_str("` is not checked: only a `law` proven before this one is applied, as a step of the proof, at line ");
            } else if self.fn_has_requires(srcs, ast, name.as_str()) {
                why.push_str("the `requires` of `");
                why.push_str(name.as_str());
                why.push_str("` is not checked: the proof does not reach this call, at line ");
            } else {
                continue;
            }
            return Option::Some(unchecked_at(srcs, why.as_str(), exprs[i].span));
        }
        Option::None
    }

    /// A call of `name` that applies no lemma still owes its callee's `requires`: a function's are
    /// collected by lowering the call.
    fn owe_dropped_call(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, eid: ExprId, env: &mut AstProofEnv, name: &str) with Alloc + div {
        if self.fn_has_requires(srcs, ast, name)
            && self.lower_expr(ctx, srcs, ast, eid, false, Option::None, &mut env.locals, Option::None, 24u32).is_err() {
            ctx.note_dropped(env.law_name.as_str(), ast.exprs.as_slice()[(eid).as_usize()].span.lo, name, "cannot be expressed", 0usize);
        }
    }

    /// Whether some `law` named `name` has a `requires`.
    fn law_has_requires(&self, ast: &AstArena, name: &str) -> bool {
        for li in 0usize..self.laws.len() {
            if !str_eq(self.laws[li].short_name.as_str(), name) && !str_eq(self.laws[li].full_name.as_str(), name) { continue; }
            let stmt: &LawItem = match self.laws[li].trait_law {
                Option::Some((ti, tm)) => match &ast.items.as_slice()[(Id::from_raw(ti)).as_usize()].kind {
                    ItemKind::Trait(tr) => match &tr.members[tm].kind { TraitMemberKind::Law(l) => l, _ => return true },
                    _ => return true,
                },
                Option::None => match (&ast.items.as_slice()[(Id::from_raw(self.laws[li].item_id)).as_usize()].kind, self.laws[li].impl_member_idx) {
                    (ItemKind::Law(l), Option::None) => l,
                    (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind { ImplMemberKind::Law(l) => l, _ => return true },
                    _ => return true,
                },
            };
            for ci in 0u32..stmt.clauses.len() {
                if ast.clauses.as_slice()[(stmt.clauses.at(ci)).as_usize()].kind == ClauseKind::Requires { return true; }
            }
        }
        false
    }

    /// Whether some function or method named `name` has a `requires`.
    fn fn_has_requires(&self, srcs: &[String], ast: &AstArena, name: &str) -> bool with Alloc {
        let key = String::from_str(name);
        let (_, reqs) = self.spec_pre(srcs, ast, &key);
        if !reqs.is_empty() { return true; }
        if let Option::Some(cands) = self.methods_by_short.get(&key) {
            for i in 0usize..cands.len() {
                let (_, mreqs) = self.spec_pre(srcs, ast, &self.fns[cands[i]].full_name);
                if !mreqs.is_empty() { return true; }
            }
        }
        false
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
                self.check_owed(ctx, env, e.span.lo)?;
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
                        let bsrc = match &binders[bi] {
                            QuantBinder::Typed { ty, .. } => self.type_src(srcs, ast, *ty, env2.locals.as_slice()),
                            QuantBinder::Bounded { .. } => if dom == ctx.base.nat_ty { SrcTy::Nat } else { SrcTy::Unknown },
                        };
                        env2.locals.push(AstLocal { name: pname, fvar: fv, term: ft, ty: dom, src: bsrc });
                        self.instantiate_univ_hyps_for_var(ctx, &mut env2.st, ft, dom);
                        cur_goal = opened;
                    }
                    if bi + 1usize < binders.len() {
                        self.intro_binder_range(ctx, srcs, ast, &binders[bi + 1usize], &mut cur_goal, &mut env2.st, &mut intro_binds);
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
                            ExprKind::Lit(LitAst::Int { neg: false, data }) => lit_is(srcs, *data, 0u64),
                            _ => false,
                        };
                        if rhs_is_zero {
                            // An induction tried and discarded leaves no record and owes nothing.
                            self.check_owed(ctx, env, e.span.lo)?;
                            let calls_mark = self.law_calls.len();
                            let checked_len = ctx.model_proofs.checked_asserts().len();
                            // Strategy A: `if k == 0 { ... } else { ... }` -> `Nat.rec.{0}` on `k: Nat`!
                            if let ExprKind::Path(kp) = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                                let kname = type_path_last(srcs, kp);
                                if let Option::Some((kfv, kt, kty)) = env.lookup_local(kname.as_str()) {
                                    if kty == ctx.base.nat_ty && kt == ctx.arena.fvar(kfv) {
                                        match self.prove_with_ast_nat_ind(ctx, srcs, ast, kname.as_str(), kfv, kt, *then_block, *else_eid, env, goal, next) {
                                            Result::Ok(pf) => return Result::Ok(pf),
                                            Result::Err(e) => {
                                                if expr_mentions_fn(srcs, ast, *else_eid, env.law_name.as_str(), env.law_name.as_str(), false, false, 32u32) {
                                                    return Result::Err(e);
                                                }
                                                self.law_calls.truncate(calls_mark);
                                                ctx.model_proofs.truncate_checked(checked_len);
                                                self.ob.owed.clear();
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
                                                        if expr_mentions_fn(srcs, ast, *else_eid, env.law_name.as_str(), env.law_name.as_str(), false, false, 32u32) {
                                                            return Result::Err(e);
                                                        }
                                                        self.law_calls.truncate(calls_mark);
                                                        ctx.model_proofs.truncate_checked(checked_len);
                                                        self.ob.owed.clear();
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
                let lowered = self.lower_expr(ctx, srcs, ast, *cond, true, Option::Some(ctx.base.prop_ty), &mut env.locals, Option::None, 32u32);
                self.check_owed(ctx, env, e.span.lo)?;
                if let Result::Ok(c_prop) = lowered {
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
            ExprKind::Induction { target, principle, arms } => {
                return self.prove_family_induction(ctx, srcs, ast, eid, *target, principle, *arms, env, goal, next);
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
        gen_vars: &[(String, FVarId, TermId, TermId, SrcTy)],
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
            br_env.locals.push(AstLocal { name: gen_vars[g].0.clone(), fvar: nfv, term: nft, ty: gen_vars[g].3, src: gen_vars[g].4 });
            branch_goal = ctx.subst_fvar(branch_goal, gen_vars[g].1, nft);
        }
        for di in 0usize..derived_locals.len() {
            let mut dterm = ctx.subst_fvar(derived_locals[di].term, ind_fv, ind_val);
            for g in 0usize..gen_vars.len() { dterm = ctx.subst_fvar(dterm, gen_vars[g].1, reintro_vars[g].2); }
            let (fdl, _) = ctx.fresh_fvar();
            br_env.locals.push(AstLocal { name: derived_locals[di].name.clone(), fvar: fdl, term: dterm, ty: derived_locals[di].ty, src: derived_locals[di].src });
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
    ) -> (TermId, Vec<(String, FVarId, TermId, TermId, SrcTy)>, Vec<AstLocal>, Vec<AstLocal>, Vec<(TermId, TermId)>, Vec<(TermId, TermId)>) with Alloc + div {
        let mut gen_vars = Vec::<(String, FVarId, TermId, TermId, SrcTy)>::new();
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
                        gen_vars.push((env.locals[li].name.clone(), lf, env.locals[li].term, env.locals[li].ty, env.locals[li].src));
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
            br_env.locals.push(AstLocal { name: String::from_str(k_name), fvar: fk0, term: zero, ty: nat, src: src_named(env.locals.as_slice(), k_name) });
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
            br_env.locals.push(AstLocal { name: String::from_str(k_name), fvar: fn_, term: sn_t, ty: nat, src: src_named(env.locals.as_slice(), k_name) });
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
            br_env.locals.push(AstLocal { name: String::from_str(s_name), fvar: fs0, term: nil_val, ty: list_ty, src: src_named(env.locals.as_slice(), s_name) });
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
            br_env.locals.push(AstLocal { name: String::from_str(s_name), fvar: fcs, term: cons_val, ty: list_ty, src: src_named(env.locals.as_slice(), s_name) });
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
        let lowered = self.lower_expr(ctx, srcs, ast, scrut_id, false, Option::None, &mut env.locals, Option::None, 32u32);
        let at = (&ast.exprs.as_slice()[(scrut_id).as_usize()]).span.lo;
        self.check_owed(ctx, env, at)?;
        let scrut_t = match lowered {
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
                Vec::<(String, FVarId, TermId, TermId, SrcTy)>::new(),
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
            let matched = find_ast_arm(srcs, ast, arms, c_short.as_str(), c_fnames.as_slice());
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
                br_env.locals.push(AstLocal { name: vname, fvar: fv, term: ft, ty: c_fields[fi].ty, src: self.field_src(srcs, ast, self.ind_decl(ind_key), c_short.as_str(), fi) });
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
                    br_env.locals.push(AstLocal { name: gen_vars[g].0.clone(), fvar: nfv, term: nft, ty: gen_vars[g].3, src: gen_vars[g].4 });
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
            // The arm still names a variable scrutinee, now the constructor value.
            if let (Option::Some(_), ExprKind::Path(p)) = (&scrut_fv_opt, &ast.exprs.as_slice()[(scrut_id).as_usize()].kind) {
                let name = type_path_last(srcs, p);
                let (fvar, _) = ctx.fresh_fvar();
                let mut bound = false;
                for i in 0usize..pat_names.len() { if str_eq(pat_names[i].as_str(), name.as_str()) { bound = true; } }
                let src = src_named(env.locals.as_slice(), name.as_str());
                if !bound { br_env.locals.push(AstLocal { name, fvar, term: ctor_val, ty: scrut_ty, src }); }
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
        if lets[i].0 == FVarId::from_raw(u32::MAX) { // a `ModelProofs::checked_assert` entry
            let (h, _) = ctx.fresh_fvar();
            let lam = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, lets[i].1, h, pf);
            pf = ctx.arena.app(lam, lets[i].2);
        } else {
            pf = ctx.subst_fvar(pf, lets[i].0, lets[i].2);
        }
    }
    pf
}

fn ghost_ensures_err(full: &String, why: &str) -> SpecElabErr with Alloc {
    let mut name = full.clone();
    name.push_str(".ensures");
    SpecElabErr::ProofFailed { law_name: name, detail: String::from_str(why), notes: String::new() }
}

/// Lets failure messages print the proof's locals by name.
fn name_locals(ctx: &mut SpecElabCtx, locals: &Vec<AstLocal>) with Alloc {
    for i in 0usize..locals.len() {
        ctx.diag.name_fvar(locals[i].fvar, locals[i].name.as_str());
    }
}

/// Records that `what` happened at `at` of the law being proved, with the goal in question.
fn note_law_goal(ctx: &mut SpecElabCtx, env: &AstProofEnv, at: u32, what: &str, goal: TermId) with Alloc + div {
    name_locals(ctx, &env.locals);
    ctx.note_goal(env.law_name.as_str(), at, what, goal);
}

// ---- Public Entrypoint ------------------------------------------------------------------------------

/// Internal implementation shared by full-verification and spec-only bundle entrypoints.
/// Machine-safety verification now runs strictly over `Core0` (`compiler::model::core_safety`).
fn elaborate_ast_crate_impl(
    ctx: &mut SpecElabCtx,
    srcs: &[String],
    files: &[AstFile],
    lib: &[AstFile],
    unseen: &[AstFile],
    ast: &AstArena,
    traits: Vec<ResolvedTrait>,
    one_core: Option<(&HirArena, &CoreElabOutput)>,
    many_hirs: &[HirArena],
    many_cores: &[CoreElabOutput],
) -> Result<SpecElabReport, SpecElabErr> with Alloc + div {
    let mut state = AstCrateState::new();
    state.scope.resolved_traits = traits;
    state.index_files(srcs, files, lib, ast);
    state.index_own_identity(srcs, files, unseen, ast);
    state.ix = SrcIndex::build(srcs, files, ast);
    if !state.scope.refusal.is_empty() {
        return Result::Err(SpecElabErr::UnsupportedExpr(state.scope.refusal.clone()));
    }

    // Where each function and law is, for failure messages.
    ctx.diag.set_sources(srcs);
    for fi in 0usize..state.fns.len() {
        let at = (&ast.items.as_slice()[(Id::from_raw(state.fns[fi].item_id)).as_usize()]).span;
        ctx.diag.set_owner(state.fns[fi].full_name.as_str(), at.file.0, at.lo);
    }
    for li in 0usize..state.laws.len() {
        let at = (&ast.items.as_slice()[(Id::from_raw(state.laws[li].item_id)).as_usize()]).span;
        ctx.diag.set_owner(state.laws[li].full_name.as_str(), at.file.0, at.lo);
    }

    // Pass 1: Elaborate all Struct / Enum types.
    for ti in 0usize..state.types.len() {
        let _ = state.elaborate_type_idx(ctx, srcs, ast, ti)?;
    }

    // Pass 2: Elaborate all `#[kernel("...")]` items, `const`s and ghost fns: a ghost fn's body and
    // clauses owe obligations (a call's preconditions, say) whether or not anything calls it.
    for ki in 0usize..state.kernel_fns.len() {
        let _ = state.ensure_kernel_fn_lowered(ctx, srcs, ast, ki)?;
    }
    for fi in 0usize..state.fns.len() {
        let ghost_owes = state.fns[fi].is_ghost && !state.is_family_fn(ast, fi)
            && (state.fns[fi].is_open || state.entry_has_ensures(ast, fi) || state.entry_owes(ast, fi));
        if ghost_owes || state.fns[fi].is_const {
            // One elaborated only for what its body owes, over a type the specification cannot
            // state (an opaque `ghost type`), states nothing a proof can use.
            let only_owes = !state.fns[fi].is_const && !state.fns[fi].is_open && !state.entry_has_ensures(ast, fi);
            let nm = match state.elaborate_fn_idx(ctx, srcs, ast, fi) {
                Result::Ok(n) => n,
                Result::Err(SpecElabErr::UnsupportedType(m)) => {
                    if only_owes { continue; }
                    return Result::Err(SpecElabErr::UnsupportedType(m));
                }
                Result::Err(e) => return Result::Err(e),
            };
            // `core_safety` binds these by name, which must not pick one of several.
            let full = state.fns[fi].full_name.clone();
            if state.scope.declared_twice(full.as_str()) { let _ = ctx.ambiguous_defs.insert(nm.index(), true); }
        }
    }

    state.elaborate_families(ctx, srcs, ast)?;

    // Pass 2a: a `contract` law is a theorem of the proof base and uses no function of this
    // crate, and an `assert` in a function may call it, so these come before the functions.
    let mut imported = Vec::<bool>::new();
    for li in 0usize..state.laws.len() {
        let lit = &ast.items.as_slice()[(Id::from_raw(state.laws[li].item_id)).as_usize()];
        let free = state.laws[li].impl_member_idx.is_none() && state.laws[li].self_type_name.is_none();
        let early = free && contract_binding(srcs, ast, lit).is_some();
        imported.push(early);
        if early { let _ = state.elaborate_law_idx(ctx, srcs, ast, li)?; }
    }

    // Pass 2b (Pure-Core₀): Elaborate and strictly prove ALL monomorphic executable `ensures`
    // functions directly from `CoreElabOutput.prog.funs` (ZERO `AstArena` reading!).
    let n_many = if many_hirs.len() < many_cores.len() { many_hirs.len() } else { many_cores.len() };
    if let Option::Some((h, co)) = one_core {
        elaborate_core_exec_ensures_funs(ctx, h, co)?;
    } else {
        for ci in 0usize..n_many {
            elaborate_linked_ensures_funs(ctx, many_hirs, many_cores, ci)?;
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
                    // Once `m` names a definition, only `.m`, `Type::m` or `Self::m` cite the method.
                    let precise = ctx.def_by_path.contains_key(&state.fns[fi].short_name);
                    if let (true, Option::Some(ty)) = (precise, &state.fns[fi].self_type_name) {
                        let mut dot = String::from_str(".");
                        dot.push_str(sname);
                        let own = match &state.laws[li].self_type_name { Option::Some(t) => str_eq(t.as_str(), ty.as_str()), Option::None => false };
                        let mut self_form = String::from_str("Self::");
                        self_form.push_str(sname);
                        cited = text_has_suffix_ident(ltxt.as_str(), dot.as_str())
                            || text_has_suffix_ident(ltxt.as_str(), state.fns[fi].full_name.as_str())
                            || (own && text_has_suffix_ident(ltxt.as_str(), self_form.as_str()));
                        if cited { break; }
                        continue;
                    }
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
                        let _ = elaborate_core_exec_fn_by_name(ctx, h, co, state.fns[fi].full_name.as_str());
                    } else {
                        for ci in 0usize..n_many {
                            if elaborate_linked_exec_fn_by_name(ctx, many_hirs, many_cores, ci, state.fns[fi].full_name.as_str()).is_ok() {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // The methods of a trait `impl` that its laws' statements call.
    for li in 0usize..state.laws.len() {
        if state.laws[li].trait_law.is_none() { continue; }
        let file = (&ast.items.as_slice()[(Id::from_raw(state.laws[li].item_id)).as_usize()]).span.file.0;
        let mut core = one_core;
        if core.is_none() {
            for ci in 0usize..n_many {
                if ci < files.len() && files[ci].file.0 == file { core = Option::Some((&many_hirs[ci], &many_cores[ci])); }
            }
        }
        state.define_trait_methods(ctx, srcs, ast, li, core)?;
    }

    // Pass 3: Elaborate and genuinely prove every `law` item!
    for li in 0usize..state.laws.len() {
        if !imported[li] { let _ = state.elaborate_law_idx(ctx, srcs, ast, li)?; }
    }

    state.check_other_ghost_methods(ctx, srcs, files, ast)?;

    if !state.scope.unproven.is_empty() {
        return Result::Err(SpecElabErr::UnsupportedExpr(state.scope.unproven.clone()));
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

/// Whether the innermost local named `name` still stands for `term`.
fn names_term(locals: &[AstLocal], name: &str, term: TermId) -> bool {
    let mut i = locals.len();
    while i > 0usize decreases i {
        i -= 1usize;
        if str_eq(locals[i].name.as_str(), name) {
            return locals[i].term == term;
        }
    }
    false
}

fn rec_push_other_params(
    ctx: &mut SpecElabCtx,
    param_specs: &[(String, NameId, FVarId, TermId, TermId)],
    psrcs: &[SrcTy],
    skip_pi: Option<usize>,
    locs: &mut Vec<AstLocal>,
) -> Vec<(NameId, FVarId, TermId, TermId)> with Alloc {
    let mut other = Vec::<(NameId, FVarId, TermId, TermId)>::new();
    for oi in 0usize..param_specs.len() {
        if skip_pi != Option::Some(oi) {
            let (fvo, ot) = ctx.fresh_fvar();
            other.push((param_specs[oi].1, fvo, ot, param_specs[oi].4));
            locs.push(AstLocal { name: param_specs[oi].0.clone(), fvar: fvo, term: ot, ty: param_specs[oi].4, src: psrcs[oi] });
        }
    }
    other
}

fn rec_wrap_other_lams(
    ob: &mut ObCtx,
    ctx: &mut SpecElabCtx,
    other: &[(NameId, FVarId, TermId, TermId)],
    mut body: TermId,
) -> TermId with Alloc {
    let mut i = other.len();
    while i > 0usize decreases i {
        i -= 1usize;
        ob.bind(ctx, other[i].0, other[i].3, other[i].1);
        body = ctx.mk_lam_fv(other[i].0, BinderInfo::Default, other[i].3, other[i].1, body);
    }
    body
}

/// Lossless multi-file specification & law elaborator entrypoint.
/// Executable functions and machine-safety obligations run strictly over `Core0` (`compiler::model::core_safety`).
/// `lib` holds other crates' files that declare the traits this unit implements, `traits` the trait
/// the compiler gives each of the unit's `impl`s.
pub fn elaborate_ast_crate(
    ctx: &mut SpecElabCtx,
    srcs: &[String],
    files: &[AstFile],
    lib: &[AstFile],
    ast: &AstArena,
    traits: Vec<ResolvedTrait>,
    hir: &HirArena,
    core_out: &CoreElabOutput,
) -> Result<SpecElabReport, SpecElabErr> with Alloc + div {
    elaborate_ast_crate_impl(ctx, srcs, files, lib, &[], ast, traits, Option::Some((hir, core_out)), &[], &[])
}

/// Filtered `--file` spec-bundle elaborator (executable `ensures` run strictly through `Core0`).
/// `unseen` holds the crate's files the run leaves out, whose methods are still the program's.
pub fn elaborate_ast_crate_spec_only(
    ctx: &mut SpecElabCtx,
    srcs: &[String],
    files: &[AstFile],
    lib: &[AstFile],
    unseen: &[AstFile],
    ast: &AstArena,
    traits: Vec<ResolvedTrait>,
    hirs: &[HirArena],
    core_outs: &[CoreElabOutput],
) -> Result<SpecElabReport, SpecElabErr> with Alloc + div {
    elaborate_ast_crate_impl(ctx, srcs, files, lib, unseen, ast, traits, Option::None, hirs, core_outs)
}
