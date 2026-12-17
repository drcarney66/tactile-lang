//! Typed AST-to-HIR lowering (`compiler/front/lower_hir.tl`).
//!
//! Lowers parsed `AstFile`/`AstArena`, resolved `ResolveMap`, and inferred `TypeTable`
//! into a well-formed `HirArena` ready for `check8::run_check8`, `elab::core_build`,
//! `ghost::emit`, and `model::{shape,dom,slice,obligations,emit}`.

use crate::hir::{
    AddsMask, BuiltinAttrKind, ClauseKind as HirClauseKind, EffectAtom as HirEffectAtom, HirArena,
    HirAttrId, HirAttrKind, HirBinOp, HirBodyId, HirByArg, HirByStep, HirClauseId, HirEffectRow,
    HirExprId, HirExprKind, HirFieldId, HirGenericId, HirGenericKind, HirHygieneMark, HirItemId,
    HirItemKind, HirLocalId, HirLoopId, HirMatchArm, HirMode, HirModId, HirPatId, HirPatKind,
    HirQuantBinder, HirRetPart, HirRowId, HirStmtId, HirStmtKind, HirTyId, HirType, HirUnOp,
    HirVariantId, IntKind, Linearity, LoanSetId, OpenScope as HirOpenScope, TryLowerKind,
    Visibility,
};
use crate::lex::{FileId, IntLitData, IntSuffix, LexOutput, Span};
use crate::parse::{
    ArgAst, AssertBy, AssignOp, AstArena, AstFile, AttrAst, BinOp, BlockId, BoundAst, CallJ,
    Clause as AstClause, ClauseKind as AstClauseKind, ClosureBody, DeclIdent, EffectRefAst, ExprId,
    ExprKind, FieldDeclAst, FieldInitAst, FieldPatAst, FnItem, GenericArgAst, GenericParamAst,
    GhostBy, ImplItem, ImplMemberKind, ItemId, ItemKind, ItemMods, JArgAst, LawBody, LawItem,
    LitAst, OpenAst, PatElem, PatId, PatKind, PathSegKind, QuantBinder, RetTypeAst, RowAst,
    StmtId, StmtKind, StructBodyAst, TypeId, TypeKind, TypePathAst, UnOp, UseTree, UseTreeKind, VisAst,
};
use crate::resolve::{
    BuiltinAttr, DefId, DefKind, LocalId, OpenScope as ResOpenScope, PrimTyName, Resolution,
    ResolveMap,
};
use crate::types::{IntTy, PrimTy, TyId, TyKind, TypeTable};
use door::types::{DeclHash, Hint, HintKind, SourceSpan};
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::IdRange;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::tools::blake3::Digest;
use term::arena::TermId;
use term::names::{Name, NameComponent};

/// Cross-file / cross-crate `open(..)` visibility metadata for an external symbol,
/// enabling `check8` Gate 7 to check plain unfolding hints (`f` / `f::eq`) in O(1).
pub struct ExternOpenEntry {
    pub open_scope: HirOpenScope,
    pub same_crate: bool,
    pub is_ghost: bool,
}

impl Copy for ExternOpenEntry {
    open(pub) fn copy(&self) -> (r: ExternOpenEntry) ensures r == *self {
        ExternOpenEntry {
            open_scope: self.open_scope.copy(),
            same_crate: self.same_crate,
            is_ghost: self.is_ghost,
        }
    }
}

impl Clone for ExternOpenEntry {
    open(pub) fn clone(&self) -> (c: ExternOpenEntry) ensures c == *self {
        self.copy()
    }
}

/// O(1) lookup table mapping external `DefId`s and qualified paths to their `open(..)` scope.
pub struct ExternOpenMap {
    pub by_def: HashMap<DefId, ExternOpenEntry>,
    pub by_path: HashMap<String, ExternOpenEntry>,
}

impl Drop for ExternOpenMap {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExternOpenMap { by_def, by_path } = self;
        let _ = (by_def, by_path);
    }
}

impl ExternOpenMap {
    /// Creates an empty cross-file / cross-crate `open(..)` table.
    pub fn new() -> ExternOpenMap {
        ExternOpenMap {
            by_def: HashMap::new(),
            by_path: HashMap::new(),
        }
    }

    /// Registers an external symbol's `open(..)` metadata by `DefId`.
    pub fn insert_def(
        &mut self,
        def: DefId,
        open_scope: HirOpenScope,
        same_crate: bool,
        is_ghost: bool,
    ) with Alloc {
        let _ = self.by_def.insert(def, ExternOpenEntry { open_scope, same_crate, is_ghost });
    }

    /// Registers an external symbol's `open(..)` metadata by qualified path (e.g. `"mod::f"` or `"Type::m"`).
    pub fn insert_path(
        &mut self,
        path: String,
        open_scope: HirOpenScope,
        same_crate: bool,
        is_ghost: bool,
    ) with Alloc {
        let _ = self.by_path.insert(path, ExternOpenEntry { open_scope, same_crate, is_ghost });
    }

    /// Looks up external `open(..)` metadata by `DefId`.
    pub fn lookup_def(&self, def: &DefId) -> Option<ExternOpenEntry> {
        match self.by_def.get(def) {
            Option::Some(e) => Option::Some(*e),
            Option::None => Option::None,
        }
    }

    /// Looks up external `open(..)` metadata by qualified path.
    pub fn lookup_path(&self, path: &String) -> Option<ExternOpenEntry> {
        match self.by_path.get(path) {
            Option::Some(e) => Option::Some(*e),
            Option::None => Option::None,
        }
    }
}

/// Stateful AST -> HIR lowerer preserving module hierarchy, `open(..)` scopes,
/// contracts, `by` justification hints (`f` vs `f::body`), and typed bodies.
struct HirLowerer {
    src: Vec<u8>,
    hir: HirArena,
    current_file_ids: Vec<FileId>,
    def_info_idx: HashMap<DefId, usize>,
    def_names: HashMap<DefId, String>,
    import_paths: HashMap<String, String>,
    def_to_item: HashMap<DefId, HirItemId>,
    variant_info: HashMap<DefId, (DefId, u32)>,
    ext_enum_by_name: HashMap<String, HirItemId>,
    ext_struct_items: HashMap<String, HirItemId>,
    name_to_item: HashMap<String, HirItemId>,
    tactic_name_to_item: HashMap<String, HirItemId>,
    method_to_item: HashMap<String, HirItemId>,
    trait_method_to_item: HashMap<String, HirItemId>,
    item_to_type_key: HashMap<HirItemId, String>,
    impl_member_items: HashMap<u64, HirItemId>,
    ghost_type_names: HashMap<String, bool>,
    extern_stub_items: HashMap<String, HirItemId>,
    local_elem_ty: HashMap<u32, HirTyId>,
    fn_ret_elem_ty: HashMap<u32, HirTyId>,
    field_elem_ty: HashMap<u64, HirTyId>,
    unique_field_items_scanned: usize,
    unique_exec_fields: HashMap<String, (u32, usize)>,
    unique_any_fields: HashMap<String, (u32, usize, bool)>,
    local_map: HashMap<LocalId, HirLocalId>,
    name_locals: HashMap<String, HirLocalId>,
    local_undo: Vec<(String, Option<HirLocalId>)>,
    effect_params: HashMap<String, HirGenericId>,
    type_params: HashMap<String, HirGenericId>,
    type_param_list: Vec<HirGenericId>,
    copy_trait_name: Option<String>,
    copy_trait_item: Option<HirItemId>,
    current_impl_key: String,
    current_impl_self_ty: Option<HirTyId>,
    current_impl_members: HashMap<String, HirItemId>,
    next_loop_id: u32,
    ty_unit: HirTyId,
    ty_bool: HirTyId,
    ty_prop: HirTyId,
    ty_nat: HirTyId,
    ty_int: HirTyId,
    ty_u64: HirTyId,
    ty_usize: HirTyId,
    ty_error: HirTyId,
}

impl HirLowerer {
    fn new(crate_name: String, crate_hash: Digest, src: &[u8]) -> HirLowerer with Alloc {
        let mut hir = HirArena::new(crate_name, crate_hash);
        let _ = hir.alloc_mod(Option::None, Name::str1("crate"), Visibility::Pub, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 });
        let ty_unit = hir.alloc_ty(HirType::Unit);
        let ty_bool = hir.alloc_ty(HirType::Bool);
        let ty_prop = hir.alloc_ty(HirType::Prop);
        let ty_nat = hir.alloc_int_ty(IntKind::Nat);
        let ty_int = hir.alloc_int_ty(IntKind::Int);
        let ty_u64 = hir.alloc_int_ty(IntKind::U64);
        let ty_usize = hir.alloc_int_ty(IntKind::Usize);
        let ty_error = hir.alloc_ty(HirType::Error);
        let mut src_copy: Vec<u8> = Vec::with_capacity(src.len());
        src_copy.extend_from_slice(src);
        let mut lowerer = HirLowerer {
            src: src_copy,
            hir,
            current_file_ids: Vec::new(),
            def_info_idx: HashMap::new(),
            def_names: HashMap::new(),
            import_paths: HashMap::new(),
            def_to_item: HashMap::new(),
            variant_info: HashMap::new(),
            ext_enum_by_name: HashMap::new(),
            ext_struct_items: HashMap::new(),
            name_to_item: HashMap::new(),
            tactic_name_to_item: HashMap::new(),
            method_to_item: HashMap::new(),
            trait_method_to_item: HashMap::new(),
            item_to_type_key: HashMap::new(),
            impl_member_items: HashMap::new(),
            ghost_type_names: HashMap::new(),
            extern_stub_items: HashMap::new(),
            local_elem_ty: HashMap::new(),
            fn_ret_elem_ty: HashMap::new(),
            field_elem_ty: HashMap::new(),
            unique_field_items_scanned: 0usize,
            unique_exec_fields: HashMap::new(),
            unique_any_fields: HashMap::new(),
            local_map: HashMap::new(),
            name_locals: HashMap::new(),
            local_undo: Vec::new(),
            effect_params: HashMap::new(),
            type_params: HashMap::new(),
            type_param_list: Vec::new(),
            copy_trait_name: Option::None,
            copy_trait_item: Option::None,
            current_impl_key: String::new(),
            current_impl_self_ty: Option::None,
            current_impl_members: HashMap::new(),
            next_loop_id: 0u32,
            ty_unit,
            ty_bool,
            ty_prop,
            ty_nat,
            ty_int,
            ty_u64,
            ty_usize,
            ty_error,
        };
        // Pre-register standard prelude tactic heads in `tactic_name_to_item` (used only for `by`
        // tactic heads so they never shadow executable functions like `decide`/`eval`/`split`).
        let prelude_tactics: [&str; 13usize] = [
            "crush", "lia", "bv", "ring", "cc", "simp", "decide",
            "eval", "calc", "induction", "split", "cases", "auto",
        ];
        for ti in 0usize..prelude_tactics.len() {
            let tname = prelude_tactics[ti];
            let tid = lowerer.hir.alloc_item(
                HirModId(0u32),
                Name::str1(tname),
                Visibility::Pub,
                Vec::new(),
                Vec::new(),
                HirItemKind::Fn {
                    mode: HirMode::Ghost,
                    is_asm: false,
                    open_scope: HirOpenScope::Pub,
                    had_bare_open_on_ghost: false,
                    is_local: false,
                    params: Vec::new(),
                    ret_parts: Vec::new(),
                    ret_ty: ty_unit,
                    exec_ret_ty: ty_unit,
                    row: HirRowId::EMPTY,
                    clauses: Vec::new(),
                    body: Option::None,
                    parent_impl: Option::None,
                },
                HirHygieneMark::ROOT,
                SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 },
            );
            let _ = lowerer.tactic_name_to_item.insert(String::from_str(tname), tid);
        }
        lowerer
    }

    fn is_local_file(&self, fid: FileId) -> bool {
        for i in 0usize..self.current_file_ids.len() {
            if self.current_file_ids[i] == fid {
                return true;
            }
        }
        false
    }

    /// O(1) exact `DefId -> res_map.defs` index lookup (safe across multi-group `Resolver` runs
    /// where `res_map.defs[i].id.index != i`).
    fn lookup_def_info_idx(&self, did: DefId) -> Option<usize> {
        match self.def_info_idx.get(&did) {
            Option::Some(idx) => Option::Some(*idx),
            Option::None => Option::None,
        }
    }

    fn get_or_alloc_copy_trait_item(&mut self) -> HirItemId with Alloc {
        if let Option::Some(cid) = self.copy_trait_item {
            return cid;
        }
        let sp = SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 };
        let attr_id = self.hir.alloc_attr(
            HirAttrKind::Builtin {
                kind: BuiltinAttrKind::Lang,
                key: Option::Some(String::from_str("copy")),
                adds: AddsMask::NONE,
            },
            false,
            sp.copy(),
        );
        let mut attrs: Vec<HirAttrId> = Vec::with_capacity(1usize);
        attrs.push(attr_id);
        let tname = match &self.copy_trait_name {
            Option::Some(s) => Name::str1(s.as_str()),
            Option::None => Name::str1("lang_copy"),
        };
        let cid = self.hir.alloc_item(
            HirModId(u32::MAX),
            tname,
            Visibility::Pub,
            Vec::new(),
            attrs,
            HirItemKind::Trait {
                is_ghost: false,
                supertraits: Vec::new(),
                members: Vec::new(),
            },
            HirHygieneMark::ROOT,
            sp,
        );
        self.copy_trait_item = Option::Some(cid);
        cid
    }

    fn bounds_have_copy_lang_trait(&self, bounds: &Vec<BoundAst>) -> bool with Alloc {
        let cname = match &self.copy_trait_name {
            Option::Some(s) => s.as_str(),
            Option::None => return false,
        };
        for bi in 0usize..bounds.len() {
            if let BoundAst::Trait { path, .. } = &bounds[bi] {
                if path.segs.len() > 0usize {
                    let last = self.seg_text(&path.segs[path.segs.len() - 1usize]);
                    if last.as_str() == cname {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn clear_generic_params(&mut self) with Alloc {
        self.effect_params.clear();
        self.type_params.clear();
        self.type_param_list.clear();
    }

    fn generic_param_has_copy_bound(&self, gid: HirGenericId) -> bool {
        let Some(copy_tid) = self.copy_trait_item else {
            return false;
        };
        if (gid.index() as usize) >= self.hir.generics.len() {
            return false;
        }
        match &self.hir.generics[gid.index() as usize].kind {
            HirGenericKind::Type { trait_bounds, .. } => {
                for i in 0usize..trait_bounds.len() {
                    if trait_bounds[i].eq(&copy_tid) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn register_type_and_effect_generics(
        &mut self,
        generics: &Vec<GenericParamAst>,
        out_ids: &mut Vec<HirGenericId>,
    ) with Alloc {
        for gi in 0usize..generics.len() {
            match &generics[gi] {
                GenericParamAst::Effect { name, span } => {
                    let s = self.span_text(*name);
                    if !s.is_empty() && !self.effect_params.contains_key(&s) {
                        let gid = self.hir.alloc_generic(
                            Name::str1(s.as_str()),
                            HirGenericKind::Effect,
                            HirLowerer::to_src_span(*span),
                        );
                        let _ = self.effect_params.insert(s, gid);
                        out_ids.push(gid);
                    }
                }
                GenericParamAst::Type { name, bounds, span, .. } => {
                    let s = self.span_text(*name);
                    if !s.is_empty() && !self.type_params.contains_key(&s) {
                        let mut trait_bounds: Vec<HirItemId> = Vec::new();
                        if self.bounds_have_copy_lang_trait(bounds) {
                            let copy_tid = self.get_or_alloc_copy_trait_item();
                            trait_bounds.push(copy_tid);
                        }
                        let gid = self.hir.alloc_generic(
                            Name::str1(s.as_str()),
                            HirGenericKind::Type {
                                is_sized: true,
                                is_discard: true,
                                trait_bounds,
                            },
                            HirLowerer::to_src_span(*span),
                        );
                        let _ = self.type_params.insert(s, gid);
                        self.type_param_list.push(gid);
                        out_ids.push(gid);
                    }
                }
                GenericParamAst::Const { .. }
                | GenericParamAst::Label(_)
                | GenericParamAst::Splice(_) => {}
            }
        }
    }

    fn impl_member_key(impl_iid: ItemId, member_idx: usize) -> u64 {
        ((impl_iid.index() as u64) << 32u32) | (member_idx as u64)
    }

    fn push_local_name(&mut self, name: String, hl: HirLocalId) with Alloc {
        if !name.is_empty() {
            let prev = self.name_locals.insert(name.clone(), hl);
            self.local_undo.push((name, prev));
        }
    }

    fn restore_local_names(&mut self, mark: usize) with Alloc {
        while self.local_undo.len() > mark
            decreases self.local_undo.len()
        {
            match self.local_undo.pop() {
                Option::Some((nm, Option::Some(prev))) => {
                    let _ = self.name_locals.insert(nm, prev);
                }
                Option::Some((nm, Option::None)) => {
                    let _ = self.name_locals.remove(&nm);
                }
                Option::None => break,
            }
        }
    }

    fn clear_local_names(&mut self) with Alloc {
        self.name_locals.clear();
        self.local_undo.clear();
    }

    fn bind_existing_item_generics(&mut self, hir_id: HirItemId) with Alloc {
        if (hir_id.index() as usize) >= self.hir.items.len() {
            return;
        }
        let mut gids: Vec<HirGenericId> = Vec::new();
        let src_gs = &self.hir.item(hir_id).generics;
        for i in 0usize..src_gs.len() {
            gids.push(src_gs[i]);
        }
        for i in 0usize..gids.len() {
            let gid = gids[i];
            if (gid.index() as usize) < self.hir.generics.len() {
                let gp = &self.hir.generics[gid.index() as usize];
                let cs = gp.name.components();
                let mut gname = String::new();
                if cs.len() > 0usize {
                    if let NameComponent::Str(s) = &cs[cs.len() - 1usize] {
                        gname = s.clone();
                    }
                }
                if !gname.is_empty() {
                    match &gp.kind {
                        HirGenericKind::Effect => {
                            let _ = self.effect_params.insert(gname, gid);
                        }
                        HirGenericKind::Type { .. } => {
                            let _ = self.type_params.insert(gname, gid);
                            self.type_param_list.push(gid);
                        }
                        HirGenericKind::Const { .. } => {}
                    }
                }
            }
        }
    }

    fn match_param_ty_for_generics(
        &self,
        param_ty: HirTyId,
        actual_ty: HirTyId,
        callee_tparams: &Vec<HirGenericId>,
        out: &mut Vec<HirTyId>,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 || param_ty == self.ty_error || actual_ty == self.ty_error {
            return;
        }
        let next = limit - 1u32;
        match self.hir.get_ty(param_ty) {
            Option::Some(HirType::GenericParam(gid)) => {
                for i in 0usize..callee_tparams.len() {
                    if callee_tparams[i].eq(gid) && i < out.len() && out[i] == self.ty_error {
                        out.update(i, |slot| { *slot = actual_ty; });
                        break;
                    }
                }
            }
            Option::Some(HirType::Array { elem: pe, .. }) => {
                if let Option::Some(HirType::Array { elem: ae, .. }) = self.hir.get_ty(actual_ty) {
                    self.match_param_ty_for_generics(*pe, *ae, callee_tparams, out, next);
                }
            }
            Option::Some(HirType::Slice(pe)) => {
                if let Option::Some(HirType::Slice(ae)) = self.hir.get_ty(actual_ty) {
                    self.match_param_ty_for_generics(*pe, *ae, callee_tparams, out, next);
                }
            }
            Option::Some(HirType::Ref { inner: pi, .. }) => {
                if let Option::Some(HirType::Ref { inner: ai, .. }) = self.hir.get_ty(actual_ty) {
                    self.match_param_ty_for_generics(*pi, *ai, callee_tparams, out, next);
                }
            }
            Option::Some(HirType::MutRef(pi)) => {
                if let Option::Some(HirType::MutRef(ai)) = self.hir.get_ty(actual_ty) {
                    self.match_param_ty_for_generics(*pi, *ai, callee_tparams, out, next);
                }
            }
            _ => {}
        }
    }

    fn collect_call_ty_args(
        &mut self,
        callee: HirItemId,
        tp: &TypePathAst,
        hargs: &Vec<(HirExprId, bool)>,
        ast: &AstArena,
    ) -> Vec<HirTyId> with Alloc {
        if (callee.index() as usize) >= self.hir.items.len() {
            return Vec::new();
        }
        let mut callee_tparams: Vec<HirGenericId> = Vec::new();
        let cgs = &self.hir.item(callee).generics;
        for i in 0usize..cgs.len() {
            let gid = cgs[i];
            if (gid.index() as usize) < self.hir.generics.len() {
                if let HirGenericKind::Type { .. } = &self.hir.generics[gid.index() as usize].kind {
                    callee_tparams.push(gid);
                }
            }
        }
        if callee_tparams.len() == 0usize {
            return Vec::new();
        }
        let mut out: Vec<HirTyId> = Vec::with_capacity(callee_tparams.len());
        for _ in 0usize..callee_tparams.len() {
            out.push(self.ty_error);
        }
        // 1. Explicit turbofish type arguments on the final path segment.
        if tp.segs.len() > 0usize {
            let last_seg = &tp.segs[tp.segs.len() - 1usize];
            if let Option::Some(gargs) = &last_seg.args {
                let mut ti = 0usize;
                for ai in 0usize..gargs.len() {
                    if ti >= out.len() {
                        break;
                    }
                    if let GenericArgAst::TypeOrRow(tys, _) = &gargs[ai] {
                        if tys.len() == 1usize {
                            let lowered = self.lower_type_from_ast(tys[0usize], ast, 12u32);
                            if lowered != self.ty_error {
                                out.update(ti, |slot| { *slot = lowered; });
                            }
                            ti += 1usize;
                        }
                    }
                }
            }
        }
        // 2. Structural inference from callee parameter types vs actual argument types.
        let mut param_tys: Vec<HirTyId> = Vec::new();
        if let HirItemKind::Fn { params, .. } = &self.hir.item(callee).kind {
            for pi in 0usize..params.len() {
                let pl = params[pi];
                if (pl.index() as usize) < self.hir.locals.len() {
                    param_tys.push(self.hir.local(pl).ty);
                }
            }
        }
        let n_match = if param_tys.len() < hargs.len() { param_tys.len() } else { hargs.len() };
        for i in 0usize..n_match {
            let arg_e = hargs[i].0;
            if (arg_e.index() as usize) < self.hir.exprs.len() {
                let aty = self.hir.expr(arg_e).ty;
                self.match_param_ty_for_generics(param_tys[i], aty, &callee_tparams, &mut out, 8u32);
            }
        }
        out
    }

    fn register_effect_generics(&mut self, generics: &Vec<GenericParamAst>) with Alloc {
        for gi in 0usize..generics.len() {
            if let GenericParamAst::Effect { name, span } = &generics[gi] {
                let s = self.span_text(*name);
                if !s.is_empty() && !self.effect_params.contains_key(&s) {
                    let gid = self.hir.alloc_generic(
                        Name::str1(s.as_str()),
                        HirGenericKind::Effect,
                        HirLowerer::to_src_span(*span),
                    );
                    let _ = self.effect_params.insert(s, gid);
                }
            }
        }
    }

    fn has_kernel_or_prim_attr(
        &self,
        attrs: IdRange<AttrAst>,
        ast: &AstArena,
        res_map: &ResolveMap,
    ) -> bool with Alloc {
        for i in 0u32..attrs.len() {
            let aid = attrs.at(i);
            if let Option::Some(Resolution::BuiltinAttr(ba)) = res_map.attr_res.get(&aid) {
                match ba {
                    BuiltinAttr::Kernel | BuiltinAttr::Prim => return true,
                    _ => {}
                }
            }
            if let Option::Some(a) = ast.attrs.get(aid) {
                if a.path.segs.len() == 1usize {
                    let s = self.path_seg_text(&a.path.segs[0usize]);
                    if s.as_str() == "kernel" || s.as_str() == "prim" {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn type_key_from_ast(&self, tid: TypeId, ast: &AstArena, limit: u32) -> String with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return String::new();
        }
        match ast.types.get(tid) {
            Option::None => String::new(),
            Option::Some(t) => match &t.kind {
                TypeKind::Path { path: tp, .. } => {
                    if tp.segs.len() > 0usize {
                        self.seg_text(&tp.segs[tp.segs.len() - 1usize])
                    } else {
                        String::new()
                    }
                }
                TypeKind::Slice(_) => String::from_str("[T]"),
                TypeKind::Array(_, _) => String::from_str("[T; N]"),
                TypeKind::RawPtr { is_mut, .. } => {
                    if *is_mut { String::from_str("*mut T") } else { String::from_str("*const T") }
                }
                TypeKind::Ref { is_mut, .. } => {
                    if *is_mut { String::from_str("&mut T") } else { String::from_str("&T") }
                }
                TypeKind::Tuple(_) => String::from_str("()"),
                _ => String::new(),
            },
        }
    }

    fn prim_ty_key(p: PrimTy) -> String with Alloc {
        match p {
            PrimTy::Int(IntTy::U8) => String::from_str("u8"),
            PrimTy::Int(IntTy::U16) => String::from_str("u16"),
            PrimTy::Int(IntTy::U32) => String::from_str("u32"),
            PrimTy::Int(IntTy::U64) => String::from_str("u64"),
            PrimTy::Int(IntTy::Usize) => String::from_str("usize"),
            PrimTy::Int(IntTy::I8) => String::from_str("i8"),
            PrimTy::Int(IntTy::I16) => String::from_str("i16"),
            PrimTy::Int(IntTy::I32) => String::from_str("i32"),
            PrimTy::Int(IntTy::I64) => String::from_str("i64"),
            PrimTy::Int(IntTy::Isize) => String::from_str("isize"),
            PrimTy::Bool => String::from_str("bool"),
            PrimTy::Char => String::from_str("char"),
            PrimTy::Str => String::from_str("str"),
            PrimTy::Nat => String::from_str("Nat"),
            PrimTy::GhostInt => String::from_str("Int"),
            PrimTy::Prop => String::from_str("Prop"),
            PrimTy::Never => String::from_str("!"),
        }
    }

    fn int_kind_key(k: IntKind) -> String with Alloc {
        match k {
            IntKind::U8 => String::from_str("u8"),
            IntKind::U16 => String::from_str("u16"),
            IntKind::U32 => String::from_str("u32"),
            IntKind::U64 => String::from_str("u64"),
            IntKind::Usize => String::from_str("usize"),
            IntKind::I8 => String::from_str("i8"),
            IntKind::I16 => String::from_str("i16"),
            IntKind::I32 => String::from_str("i32"),
            IntKind::I64 => String::from_str("i64"),
            IntKind::Isize => String::from_str("isize"),
            IntKind::Nat => String::from_str("Nat"),
            IntKind::Int => String::from_str("Int"),
        }
    }

    fn is_type_ghost_ast(
        &self,
        tid: TypeId,
        ast: &AstArena,
        res_map: &ResolveMap,
        extern_open: &ExternOpenMap,
    ) -> bool with Alloc {
        if let Option::Some(res) = res_map.type_res.get(&tid) {
            match res {
                Resolution::Def(_, did) => {
                    // Authoritative resolution:
                    // - If `did` is in the current group's `res_map.defs`, `info.is_ghost` is exact
                    //   (never consult `extern_open.lookup_def(did)` on a current-group `Resolver`
                    //   DefId whose index space differs from `ws.exports`).
                    // - Otherwise `did` is an earlier-group or cross-crate `ws.exports` DefId,
                    //   where `extern_open.lookup_def(did)` is exact.
                    if let Option::Some(idx) = self.lookup_def_info_idx(*did) {
                        return res_map.defs[idx].is_ghost;
                    }
                    return match extern_open.lookup_def(did) {
                        Option::Some(ext) => ext.is_ghost,
                        Option::None => false,
                    };
                }
                Resolution::PrimTy(pt) => {
                    return match pt {
                        PrimTyName::Nat | PrimTyName::Int | PrimTyName::Seq | PrimTyName::Prop => true,
                        _ => false,
                    };
                }
                _ => {}
            }
        }
        if let Option::Some(t) = ast.types.get(tid) {
            if let TypeKind::Path { path: tp, .. } = &t.kind {
                if tp.segs.len() > 0usize {
                    let last = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                    let ls = last.as_str();
                    if ls == "Nat" || ls == "Int" || ls == "Prop" {
                        return true;
                    }
                    if self.ghost_type_names.contains_key(&last) {
                        return true;
                    }
                    let full = self.build_path_str(tp, 0usize, tp.segs.len(), false);
                    if let Option::Some(ext) = extern_open.lookup_path(&full) {
                        if ext.is_ghost {
                            return true;
                        }
                    }
                    if let Option::Some(ext) = extern_open.lookup_path(&last) {
                        if ext.is_ghost {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn is_impl_ghost(
        &self,
        mods: &ItemMods,
        imp: &ImplItem,
        ast: &AstArena,
        res_map: &ResolveMap,
        extern_open: &ExternOpenMap,
    ) -> bool with Alloc {
        if mods.ghost_span.is_some() {
            return true;
        }
        if self.is_type_ghost_ast(imp.self_ty, ast, res_map, extern_open) {
            return true;
        }
        if let Option::Some(tty) = imp.trait_ty {
            if self.is_type_ghost_ast(tty, ast, res_map, extern_open) {
                return true;
            }
        }
        false
    }

    fn lower_res_open_scope(os: ResOpenScope, same_crate: bool) -> HirOpenScope {
        match os {
            ResOpenScope::Pub => HirOpenScope::Pub,
            ResOpenScope::Crate(_) => {
                if same_crate { HirOpenScope::Crate } else { HirOpenScope::Closed }
            }
            ResOpenScope::Mod(_) | ResOpenScope::Closed => HirOpenScope::Closed,
        }
    }

    fn alloc_or_get_extern_stub(
        &mut self,
        key: String,
        effective_open: HirOpenScope,
        is_ghost: bool,
        sp: SourceSpan,
    ) -> HirItemId with Alloc {
        if let Option::Some(existing) = self.extern_stub_items.get(&key) {
            return *existing;
        }
        let nm = if key.is_empty() { Name::str1("ext_item") } else { Name::str1(key.as_str()) };
        let mode = if is_ghost { HirMode::Ghost } else { HirMode::Exec };
        let stub_id = self.hir.alloc_item(
            HirModId(u32::MAX),
            nm,
            Visibility::Pub,
            Vec::new(),
            Vec::new(),
            HirItemKind::Fn {
                mode,
                is_asm: false,
                open_scope: effective_open,
                had_bare_open_on_ghost: false,
                is_local: false,
                params: Vec::new(),
                ret_parts: Vec::new(),
                ret_ty: self.ty_error,
                exec_ret_ty: self.ty_error,
                row: HirRowId::EMPTY,
                clauses: Vec::new(),
                body: Option::None,
                parent_impl: Option::None,
            },
            HirHygieneMark::ROOT,
            sp,
        );
        let _ = self.extern_stub_items.insert(key, stub_id);
        stub_id
    }

    fn span_eq_str(&self, sp: Span, s: &str) -> bool {
        let lo = sp.lo as usize;
        let hi = sp.hi as usize;
        let bs = s.as_bytes();
        if lo > hi || hi > self.src.len() || (hi - lo) != bs.len() {
            return false;
        }
        for i in 0usize..bs.len() {
            if self.src[lo + i] != bs[i] {
                return false;
            }
        }
        true
    }

    fn field_matches_span(&self, sfid: HirFieldId, sp: Span) -> bool {
        if (sfid.index() as usize) >= self.hir.fields.len() {
            return false;
        }
        if let Option::Some(fnm) = &self.hir.field(sfid).name {
            let cs = fnm.components();
            if cs.len() == 1usize {
                if let NameComponent::Str(cs_s) = &cs[0usize] {
                    return self.span_eq_str(sp, cs_s.as_str());
                }
            }
        }
        false
    }

    fn span_text(&self, sp: Span) -> String with Alloc {
        let lo = sp.lo as usize;
        let hi = sp.hi as usize;
        if lo <= hi && hi <= self.src.len() {
            let mut v: Vec<u8> = Vec::with_capacity(hi - lo);
            v.extend_from_slice(self.src.as_slice().sub_slice(lo, hi));
            match String::from_utf8(v) {
                lang::result::Result::Ok(s) => s,
                lang::result::Result::Err(_) => String::new(),
            }
        } else {
            String::new()
        }
    }

    fn path_seg_text(&self, kind: &crate::parse::PathSegKind) -> String with Alloc {
        match kind {
            crate::parse::PathSegKind::Ident(sp) => self.span_text(*sp),
            crate::parse::PathSegKind::SelfLower(_) => String::from_str("self"),
            crate::parse::PathSegKind::SelfUpper(_) => String::from_str("Self"),
            crate::parse::PathSegKind::Crate(_) => String::from_str("crate"),
            crate::parse::PathSegKind::Super(_) => String::from_str("super"),
            crate::parse::PathSegKind::Label(sp) => self.span_text(*sp),
        }
    }

    fn seg_text(&self, seg: &crate::parse::GenericPathSeg) -> String with Alloc {
        self.path_seg_text(&seg.kind)
    }

    fn to_src_span(sp: Span) -> SourceSpan {
        SourceSpan {
            file: Digest::ZERO,
            line: 1u32,
            col: sp.lo,
            len: sp.hi.saturating_sub(sp.lo),
        }
    }

    fn decl_name(&self, di: &DeclIdent) -> (Name, String, SourceSpan) with Alloc {
        match di {
            DeclIdent::Ident(sp) => {
                let s = self.span_text(*sp);
                let n = if s.is_empty() {
                    Name::str1("_")
                } else {
                    Name::str1(s.as_str())
                };
                (n, s, HirLowerer::to_src_span(*sp))
            }
            DeclIdent::Splice(_) => (Name::str1("_splice"), String::from_str("_splice"), SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 }),
        }
    }

    fn lower_vis(v: VisAst) -> Visibility {
        match v {
            VisAst::Private => Visibility::Private,
            VisAst::PubCrate(_) => Visibility::Crate,
            VisAst::Pub(_) => Visibility::Pub,
            VisAst::PubSuper(_) | VisAst::PubIn(_, _) => Visibility::Private,
        }
    }

    fn lower_open(o: OpenAst, is_ghost: bool) -> (HirOpenScope, bool) {
        match o {
            OpenAst::None => {
                if is_ghost {
                    (HirOpenScope::Module, false)
                } else {
                    (HirOpenScope::Closed, false)
                }
            }
            OpenAst::Bare(_) => {
                if is_ghost {
                    (HirOpenScope::Module, true)
                } else {
                    (HirOpenScope::Module, false)
                }
            }
            OpenAst::Crate(_) => (HirOpenScope::Crate, false),
            OpenAst::Pub(_) => (HirOpenScope::Pub, false),
        }
    }

    fn lower_clause_kind(k: AstClauseKind) -> HirClauseKind {
        match k {
            AstClauseKind::Requires => HirClauseKind::Requires,
            AstClauseKind::OkIf => HirClauseKind::OkIf,
            AstClauseKind::Ensures => HirClauseKind::Ensures,
            AstClauseKind::Exits => HirClauseKind::Exits,
            AstClauseKind::Decreases => HirClauseKind::Decreases,
            AstClauseKind::Invariant => HirClauseKind::Invariant,
        }
    }

    fn lower_int_ty(it: IntTy) -> IntKind {
        match it {
            IntTy::U8 => IntKind::U8,
            IntTy::U16 => IntKind::U16,
            IntTy::U32 => IntKind::U32,
            IntTy::U64 => IntKind::U64,
            IntTy::Usize => IntKind::Usize,
            IntTy::I8 => IntKind::I8,
            IntTy::I16 => IntKind::I16,
            IntTy::I32 => IntKind::I32,
            IntTy::I64 => IntKind::I64,
            IntTy::Isize => IntKind::Isize,
        }
    }

    fn lower_prim_ty(&mut self, p: PrimTy) -> HirTyId with Alloc {
        match p {
            PrimTy::Int(it) => self.hir.alloc_int_ty(HirLowerer::lower_int_ty(it)),
            PrimTy::Nat => self.ty_nat,
            PrimTy::GhostInt => self.ty_int,
            PrimTy::Bool => self.ty_bool,
            PrimTy::Prop => self.ty_prop,
            PrimTy::Char => self.hir.alloc_ty(HirType::Char),
            PrimTy::Str => self.hir.alloc_ty(HirType::Str),
            PrimTy::Never => self.hir.alloc_ty(HirType::Never),
        }
    }

    /// Extracts the single lowered type argument `<T>` from an unresolved 1-arg generic container
    /// AST type (peeling `&`/`&mut`), used solely when standalone mode lacks an external `Index` impl.
    fn ast_type_single_arg(&mut self, tid: TypeId, ast: &AstArena, limit: u32) -> Option<HirTyId> with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return Option::None;
        }
        match ast.types.get(tid) {
            Option::None => Option::None,
            Option::Some(t) => match &t.kind {
                TypeKind::Ref { inner, .. } => self.ast_type_single_arg(*inner, ast, limit - 1u32),
                TypeKind::Path { path: tp, .. } => {
                    if tp.segs.len() == 0usize {
                        return Option::None;
                    }
                    let last_seg = &tp.segs[tp.segs.len() - 1usize];
                    if let Option::Some(gargs) = &last_seg.args {
                        if gargs.len() == 1usize {
                            if let GenericArgAst::TypeOrRow(ts, _) = &gargs[0usize] {
                                if ts.len() == 1usize {
                                    let lt = self.lower_type_from_ast(ts[0usize], ast, 8u32);
                                    if lt != self.ty_error {
                                        return Option::Some(lt);
                                    }
                                }
                            }
                        }
                    }
                    Option::None
                }
                _ => Option::None,
            },
        }
    }

    fn lower_path_generic_args(&mut self, tp: &TypePathAst, ast: &AstArena, next: u32) -> Vec<HirTyId> with Alloc
        decreases next
    {
        let mut args: Vec<HirTyId> = Vec::new();
        if tp.segs.len() > 0usize {
            if let Option::Some(gargs) = &tp.segs[tp.segs.len() - 1usize].args {
                for gi in 0usize..gargs.len() {
                    if let GenericArgAst::TypeOrRow(ts, _) = &gargs[gi] {
                        if ts.len() == 1usize {
                            let at = self.lower_type_from_ast(ts[0usize], ast, next);
                            let is_gp = match self.hir.ty(at) { HirType::GenericParam(_) => true, _ => false };
                            if !is_gp { args.push(at); }
                        }
                    }
                }
            }
        }
        args
    }

    fn lower_type_from_ast(&mut self, tid: TypeId, ast: &AstArena, limit: u32) -> HirTyId with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.ty_error;
        }
        let next = limit - 1u32;
        match ast.types.get(tid) {
            Option::None => self.ty_error,
            Option::Some(t) => match &t.kind {
                TypeKind::Never => self.hir.alloc_ty(HirType::Never),
                TypeKind::Path { path: tp, .. } => {
                    if tp.segs.len() > 0usize {
                        let last = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                        let ls = last.as_str();
                        if ls == "u8" { return self.hir.alloc_int_ty(IntKind::U8); }
                        if ls == "u16" { return self.hir.alloc_int_ty(IntKind::U16); }
                        if ls == "u32" { return self.hir.alloc_int_ty(IntKind::U32); }
                        if ls == "u64" { return self.ty_u64; }
                        if ls == "usize" { return self.ty_usize; }
                        if ls == "i8" { return self.hir.alloc_int_ty(IntKind::I8); }
                        if ls == "i16" { return self.hir.alloc_int_ty(IntKind::I16); }
                        if ls == "i32" { return self.hir.alloc_int_ty(IntKind::I32); }
                        if ls == "i64" { return self.hir.alloc_int_ty(IntKind::I64); }
                        if ls == "isize" { return self.hir.alloc_int_ty(IntKind::Isize); }
                        if ls == "bool" { return self.ty_bool; }
                        if ls == "Prop" { return self.ty_prop; }
                        if ls == "Nat" { return self.ty_nat; }
                        if ls == "Int" { return self.ty_int; }
                        if ls == "char" { return self.hir.alloc_ty(HirType::Char); }
                        if ls == "str" { return self.hir.alloc_ty(HirType::Str); }
                        if tp.segs.len() == 1usize {
                            if let Option::Some(gid) = self.type_params.get(&last) {
                                return self.hir.alloc_ty(HirType::GenericParam(*gid));
                            }
                        }
                        if let Option::Some(iid_ref) = self.name_to_item.get(&last) {
                            let iid = *iid_ref;
                            let args = self.lower_path_generic_args(tp, ast, next);
                            return self.hir.alloc_ty(HirType::Adt { item: iid, args });
                        }
                        if let Option::Some(eiid_ref) = self.ext_enum_by_name.get(&last) {
                            let eiid = *eiid_ref;
                            let args = self.lower_path_generic_args(tp, ast, next);
                            return self.hir.alloc_ty(HirType::Adt { item: eiid, args });
                        }
                        if let Option::Some(qpath) = self.import_paths.get(&last) {
                            let qp = String::from_str(qpath.as_str());
                            let siid = self.ensure_ext_struct_by_path(qp.as_str());
                            let args = self.lower_path_generic_args(tp, ast, next);
                            return self.hir.alloc_ty(HirType::Adt { item: siid, args });
                        }
                    }
                    self.ty_error
                }
                TypeKind::Ref { is_mut, inner, .. } => {
                    let inn = self.lower_type_from_ast(*inner, ast, next);
                    if *is_mut {
                        self.hir.alloc_ty(HirType::MutRef(inn))
                    } else {
                        self.hir.alloc_ty(HirType::Ref { inner: inn, loan_set: LoanSetId(0u32) })
                    }
                }
                TypeKind::RawPtr { is_mut, inner } => {
                    let inn = self.lower_type_from_ast(*inner, ast, next);
                    self.hir.alloc_ty(HirType::RawPtr { mutable: *is_mut, inner: inn })
                }
                TypeKind::Slice(elem) => {
                    let e = self.lower_type_from_ast(*elem, ast, next);
                    self.hir.alloc_ty(HirType::Slice(e))
                }
                TypeKind::Array(elem, len_expr) => {
                    let e = self.lower_type_from_ast(*elem, ast, next);
                    let n = Self::eval_ast_const_u64(ast, *len_expr, 8u32);
                    self.hir.alloc_ty(HirType::Array { elem: e, len: n })
                }
                TypeKind::Tuple(elems) => {
                    if elems.len() == 0usize {
                        return self.ty_unit;
                    }
                    let mut out: Vec<HirTyId> = Vec::with_capacity(elems.len());
                    for i in 0usize..elems.len() {
                        out.push(self.lower_type_from_ast(elems[i], ast, next));
                    }
                    self.hir.alloc_ty(HirType::Tuple(out))
                }
                _ => self.ty_error,
            },
        }
    }

    fn lower_enum_field_sem_ty(&mut self, ty_id: TyId, types: &TypeTable, enum_generics: &[HirGenericId]) -> HirTyId with Alloc {
        if let Option::Some(t) = types.arena.tys.get(ty_id) {
            match &t.kind {
                TyKind::Prim(p) => { return self.lower_prim_ty(*p); }
                TyKind::Tuple(elems) => {
                    if elems.len() == 0usize { return self.ty_unit; }
                    return self.ty_u64;
                }
                TyKind::Param { index, .. } => {
                    let idx = *index as usize;
                    if idx < enum_generics.len() {
                        return self.hir.alloc_ty(HirType::GenericParam(enum_generics[idx]));
                    }
                    return self.ty_u64;
                }
                TyKind::Slice(el) => {
                    let mut hel = self.ty_u64;
                    if let Option::Some(et) = types.arena.tys.get(*el) {
                        if let TyKind::Prim(ep) = &et.kind {
                            hel = self.lower_prim_ty(*ep);
                        }
                    }
                    return self.hir.alloc_ty(HirType::Slice(hel));
                }
                TyKind::Adt { def, .. } => {
                    if let Option::Some(iid) = self.def_to_item.get(def) {
                        return self.hir.alloc_ty(HirType::Adt { item: *iid, args: Vec::new() });
                    }
                    return self.ty_u64;
                }
                TyKind::Ref { inner, .. } => {
                    if let Option::Some(it) = types.arena.tys.get(*inner) {
                        match &it.kind {
                            TyKind::Slice(el) => {
                                let mut hel = self.ty_u64;
                                if let Option::Some(et) = types.arena.tys.get(*el) {
                                    if let TyKind::Prim(ep) = &et.kind {
                                        hel = self.lower_prim_ty(*ep);
                                    }
                                }
                                let sl = self.hir.alloc_ty(HirType::Slice(hel));
                                return self.hir.alloc_ty(HirType::Ref { inner: sl, loan_set: LoanSetId(0u32) });
                            }
                            TyKind::Adt { def, .. } => {
                                if let Option::Some(iid) = self.def_to_item.get(def) {
                                    let adt = self.hir.alloc_ty(HirType::Adt { item: *iid, args: Vec::new() });
                                    return self.hir.alloc_ty(HirType::Ref { inner: adt, loan_set: LoanSetId(0u32) });
                                }
                            }
                            _ => {}
                        }
                    }
                    return self.ty_u64;
                }
                _ => { return self.ty_u64; }
            }
        }
        self.ty_u64
    }

    fn enum_expr_hir_ty(&mut self, eiid: HirItemId, hty: HirTyId) -> HirTyId with Alloc {
        if (hty.index() as usize) < self.hir.types.len() {
            if let HirType::Adt { item, args } = self.hir.ty(hty) {
                if *item == eiid && !args.is_empty() {
                    return hty;
                }
            }
        }
        self.hir.alloc_ty(HirType::Adt { item: eiid, args: Vec::new() })
    }

    fn ensure_enum_hir_item(&mut self, edid: DefId, types: &TypeTable) -> HirItemId with Alloc {
        if let Option::Some(iid) = self.def_to_item.get(&edid) {
            return *iid;
        }
        let mut hvars: Vec<HirVariantId> = Vec::new();
        let zero_sp = SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 };
        let mut max_g: usize = match types.adt_arity.get(&edid) {
            Option::Some(a) => *a,
            Option::None => 0usize,
        };
        if let Option::Some(vs) = types.enum_variants.get(&edid) {
            for vi in 0usize..vs.len() {
                let vdid = vs[vi];
                if let Option::Some(fts) = types.variant_tuple_fields.get(&vdid) {
                    for fi in 0usize..fts.len() {
                        if let Option::Some(t) = types.arena.tys.get(fts[fi]) {
                            if let TyKind::Param { index, .. } = &t.kind {
                                if (*index as usize) + 1usize > max_g {
                                    max_g = (*index as usize) + 1usize;
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut enum_generics: Vec<HirGenericId> = Vec::with_capacity(max_g);
        for _ in 0usize..max_g {
            let gid = self.hir.alloc_generic(
                Name::str1("T"),
                HirGenericKind::Type { is_sized: true, is_discard: true, trait_bounds: Vec::new() },
                zero_sp.copy(),
            );
            enum_generics.push(gid);
        }
        if let Option::Some(vs) = types.enum_variants.get(&edid) {
            for vi in 0usize..vs.len() {
                let vdid = vs[vi];
                let mut vfields: Vec<HirFieldId> = Vec::new();
                if let Option::Some(fts) = types.variant_tuple_fields.get(&vdid) {
                    for fi in 0usize..fts.len() {
                        let hfty = self.lower_enum_field_sem_ty(fts[fi], types, enum_generics.as_slice());
                        let fid = self.hir.alloc_field(
                            Option::None,
                            fi,
                            hfty,
                            Visibility::Pub,
                            HirMode::Exec,
                            Linearity::Discardable,
                            zero_sp.copy(),
                        );
                        vfields.push(fid);
                    }
                } else if let Option::Some(sfs) = types.adt_fields.get(&vdid) {
                    for fi in 0usize..sfs.len() {
                        let hfty = self.lower_enum_field_sem_ty(sfs[fi], types, enum_generics.as_slice());
                        let fid = self.hir.alloc_field(
                            Option::None,
                            fi,
                            hfty,
                            Visibility::Pub,
                            HirMode::Exec,
                            Linearity::Discardable,
                            zero_sp.copy(),
                        );
                        vfields.push(fid);
                    }
                }
                let vname = match self.def_names.get(&vdid) {
                    Option::Some(s) => Name::str1(s.as_str()),
                    Option::None => Name::str1("v"),
                };
                let vid = self.hir.alloc_variant(vname, vfields, zero_sp.copy());
                hvars.push(vid);
            }
        }
        let ename = match self.def_names.get(&edid) {
            Option::Some(s) => Name::str1(s.as_str()),
            Option::None => Name::str1("Enum"),
        };
        let iid = self.hir.alloc_item(
            HirModId(0u32),
            ename,
            Visibility::Pub,
            enum_generics,
            Vec::new(),
            HirItemKind::Enum { variants: hvars, is_ghost: false, is_linear: false },
            HirHygieneMark::ROOT,
            zero_sp,
        );
        let _ = self.def_to_item.insert(edid, iid);
        iid
    }

    fn lower_unresolved_ghost_path(&mut self, tp: &TypePathAst, hty: HirTyId, mode: HirMode, sp: SourceSpan) -> HirExprId with Alloc {
        if mode == HirMode::Ghost && tp.segs.len() >= 1usize {
            let mut full_s = String::new();
            for si in 0usize..tp.segs.len() {
                if si > 0usize { full_s.push_str("::"); }
                let seg_s = self.seg_text(&tp.segs[si]);
                full_s.push_str(seg_s.as_str());
            }
            let unit_e = self.hir.alloc_expr(HirExprKind::TupleLit(Vec::new()), self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy());
            return self.hir.alloc_expr(
                HirExprKind::Field {
                    base: unit_e,
                    field_index: 0usize,
                    field_name: Option::Some(Name::str1(full_s.as_str())),
                    field_is_ghost: false,
                },
                hty,
                mode,
                HirHygieneMark::ROOT,
                sp,
            );
        }
        self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: false }, hty, mode, HirHygieneMark::ROOT, sp)
    }

    fn ensure_ext_struct_by_path(&mut self, full_path: &str) -> HirItemId with Alloc {
        let key = String::from_str(full_path);
        if let Option::Some(iid) = self.ext_struct_items.get(&key) {
            return *iid;
        }
        let zero_sp = SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 };
        let iid = self.hir.alloc_item(
            HirModId(0u32),
            Name::str1(full_path),
            Visibility::Pub,
            Vec::new(),
            Vec::new(),
            HirItemKind::Struct { fields: Vec::new(), invariants: Vec::new(), is_ghost: false, is_linear: false, all_fields_private: false },
            HirHygieneMark::ROOT,
            zero_sp,
        );
        let _ = self.ext_struct_items.insert(key, iid);
        iid
    }

    fn collect_use_tree_imports(&mut self, ut: &UseTree, prefix: &str, fuel: u32) with Alloc decreases fuel {
        if fuel == 0u32 { return; }
        let mut cur = String::from_str(prefix);
        for i in 0usize..ut.prefix.segs.len() {
            let seg = self.path_seg_text(&ut.prefix.segs[i]);
            if !seg.is_empty() {
                if !cur.is_empty() { cur.push_str("::"); }
                cur.push_str(seg.as_str());
            }
        }
        match &ut.kind {
            UseTreeKind::Simple => {
                if !cur.is_empty() {
                    let bs = cur.as_bytes();
                    let mut start: usize = 0usize;
                    let mut i: usize = 0usize;
                    while i + 1usize < bs.len() decreases bs.len() - i {
                        if bs[i] == b':' && bs[i + 1usize] == b':' { start = i + 2usize; i += 2usize; } else { i += 1usize; }
                    }
                    let mut short = String::with_capacity(bs.len() - start);
                    for j in start..bs.len() { short.push(bs[j] as char); }
                    if !short.is_empty() && short.as_str() != "self" {
                        let _ = self.import_paths.insert(short, cur);
                    }
                }
            }
            UseTreeKind::Alias { alias: al_sp, .. } => {
                let al = self.span_text(*al_sp);
                if !cur.is_empty() && !al.is_empty() {
                    let _ = self.import_paths.insert(al, cur);
                }
            }
            UseTreeKind::Group(children) => {
                for ci in 0usize..children.len() {
                    self.collect_use_tree_imports(&children[ci], cur.as_str(), fuel - 1u32);
                }
            }
            UseTreeKind::Glob => {}
        }
    }

    fn populate_ext_names_and_enums(
        &mut self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
    ) with Alloc {
        for di in 0usize..res_map.defs.len() {
            let d = &res_map.defs[di];
            if !d.name.is_empty() {
                match d.kind {
                    DefKind::Enum | DefKind::Variant => {
                        let _ = self.def_names.insert(d.id, d.name.clone());
                    }
                    _ => {}
                }
            }
        }
        let mut local_enum_defs: HashMap<DefId, bool> = HashMap::new();
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for ii in 0u32..items.len() {
                let iid = items.at(ii);
                if let Option::Some(it) = ast.items.get(iid) {
                    match &it.kind {
                        ItemKind::Enum(_) => {
                            if let Option::Some(d) = res_map.item_defs.get(&iid) {
                                let _ = local_enum_defs.insert(*d, true);
                            }
                        }
                        ItemKind::Use(ut) => {
                            if self.is_local_file(it.span.file) {
                                self.collect_use_tree_imports(ut, "", 16u32);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut ext_enums: Vec<DefId> = Vec::new();
        let mut has_unnamed_enum = false;
        let mut has_unnamed_var = false;
        for ei in 0usize..types.enum_variant_keys.len() {
            let edid = types.enum_variant_keys[ei];
            if !local_enum_defs.contains_key(&edid) {
                ext_enums.push(edid);
                if !self.def_names.contains_key(&edid) {
                    has_unnamed_enum = true;
                }
                if let Option::Some(vdefs) = types.enum_variants.get(&edid) {
                    for vi in 0usize..vdefs.len() {
                        if !self.def_names.contains_key(&vdefs[vi]) {
                            has_unnamed_var = true;
                        }
                    }
                }
            }
        }
        if ext_enums.is_empty() {
            return;
        }
        if has_unnamed_enum {
            for ti in 0usize..ast.types.len() {
                let tid = TypeId::from_raw(u32::truncate(ti));
                if let Option::Some(res) = res_map.type_res.get(&tid) {
                    if let Resolution::Def(dk, edid) = res {
                        if *dk == DefKind::Enum && !self.def_names.contains_key(edid) {
                            if let Option::Some(t) = ast.types.get(tid) {
                                if self.is_local_file(t.span.file) {
                                    if let TypeKind::Path { path: tp, .. } = &t.kind {
                                        if tp.segs.len() > 0usize {
                                            let nm = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                                            if !nm.is_empty() { let _ = self.def_names.insert(*edid, nm); }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if has_unnamed_var {
            for ei in 0usize..ast.exprs.len() {
                let eid = ExprId::from_raw(u32::truncate(ei));
                if let Option::Some(Resolution::Def(DefKind::Variant, vdid)) = res_map.expr_res.get(&eid) {
                    if !self.def_names.contains_key(vdid) {
                        if let Option::Some(ex) = ast.exprs.get(eid) {
                            if self.is_local_file(ex.span.file) {
                                if let ExprKind::Path(tp) = &ex.kind {
                                    if tp.segs.len() > 0usize {
                                        let nm = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                                        if !nm.is_empty() { let _ = self.def_names.insert(*vdid, nm); }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for i in 0usize..ext_enums.len() {
            let edid = ext_enums[i];
            let eiid = self.ensure_enum_hir_item(edid, types);
            if let Option::Some(nm) = self.def_names.get(&edid) {
                let ncopy = String::from_str(nm.as_str());
                let _ = self.ext_enum_by_name.insert(ncopy, eiid);
            }
        }
    }

    fn lower_sem_ty(&mut self, ty_id: TyId, types: &TypeTable, limit: u32) -> HirTyId with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.ty_error;
        }
        let next = limit - 1u32;
        match types.arena.tys.get(ty_id) {
            Option::None => self.ty_error,
            Option::Some(t) => match &t.kind {
                TyKind::Prim(p) => self.lower_prim_ty(*p),
                TyKind::IntInfer { is_ghost, .. } => {
                    if *is_ghost { self.ty_int } else { self.ty_error }
                }
                TyKind::Ref { is_mut, inner, .. } => {
                    let inn = self.lower_sem_ty(*inner, types, next);
                    if *is_mut {
                        self.hir.alloc_ty(HirType::MutRef(inn))
                    } else {
                        self.hir.alloc_ty(HirType::Ref { inner: inn, loan_set: LoanSetId(0u32) })
                    }
                }
                TyKind::RawPtr { is_mut, inner } => {
                    let inn = self.lower_sem_ty(*inner, types, next);
                    self.hir.alloc_ty(HirType::RawPtr { mutable: *is_mut, inner: inn })
                }
                TyKind::Slice(elem) => {
                    let e = self.lower_sem_ty(*elem, types, next);
                    self.hir.alloc_ty(HirType::Slice(e))
                }
                TyKind::Array { elem, len } => {
                    let e = self.lower_sem_ty(*elem, types, next);
                    let n = match len {
                        crate::types::ConstVal::U64(v) => *v,
                        crate::types::ConstVal::I64(v) => if *v >= 0i64 { v.cast_unsigned() } else { 0u64 },
                        _ => 0u64,
                    };
                    self.hir.alloc_ty(HirType::Array { elem: e, len: n })
                }
                TyKind::Tuple(elems) => {
                    if elems.len() == 0usize {
                        return self.ty_unit;
                    }
                    let mut out: Vec<HirTyId> = Vec::with_capacity(elems.len());
                    for i in 0usize..elems.len() {
                        out.push(self.lower_sem_ty(elems[i], types, next));
                    }
                    self.hir.alloc_ty(HirType::Tuple(out))
                }
                TyKind::Adt { def, args } => {
                    let mut hargs: Vec<HirTyId> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() {
                        if let crate::types::GenericArgTy::Type(at) = &args[ai] {
                            hargs.push(self.lower_sem_ty(*at, types, next));
                        }
                    }
                    match self.def_to_item.get(def) {
                        Option::Some(iid) => self.hir.alloc_ty(HirType::Adt { item: *iid, args: hargs }),
                        Option::None => {
                            if types.enum_variants.contains_key(def) {
                                let eiid = self.ensure_enum_hir_item(*def, types);
                                self.hir.alloc_ty(HirType::Adt { item: eiid, args: hargs })
                            } else {
                                self.ty_error
                            }
                        }
                    }
                }
                TyKind::Proof { .. } => self.hir.alloc_ty(HirType::Proof(HirExprId(0u32))),
                TyKind::Param { index, .. } => {
                    let idx = *index as usize;
                    if idx < self.type_param_list.len() {
                        self.hir.alloc_ty(HirType::GenericParam(self.type_param_list[idx]))
                    } else {
                        self.ty_error
                    }
                }
                _ => self.ty_error,
            },
        }
    }

    fn lower_binop(op: BinOp) -> HirBinOp {
        match op {
            BinOp::Add => HirBinOp::Add,
            BinOp::Sub => HirBinOp::Sub,
            BinOp::Mul => HirBinOp::Mul,
            BinOp::Div => HirBinOp::Div,
            BinOp::Rem => HirBinOp::Rem,
            BinOp::Shl => HirBinOp::Shl,
            BinOp::Shr => HirBinOp::Shr,
            BinOp::BitAnd => HirBinOp::BitAnd,
            BinOp::BitOr => HirBinOp::BitOr,
            BinOp::BitXor => HirBinOp::BitXor,
            BinOp::Eq => HirBinOp::Eq,
            BinOp::Ne => HirBinOp::Ne,
            BinOp::Lt => HirBinOp::Lt,
            BinOp::Le => HirBinOp::Le,
            BinOp::Gt => HirBinOp::Gt,
            BinOp::Ge => HirBinOp::Ge,
            BinOp::And => HirBinOp::And,
            BinOp::Or => HirBinOp::Or,
            BinOp::Implies => HirBinOp::Implies,
            BinOp::Iff => HirBinOp::Iff,
            BinOp::Append => HirBinOp::Append,
            BinOp::Returns => HirBinOp::Eq,
        }
    }

    fn lower_assign_op(op: AssignOp) -> Option<HirBinOp> {
        match op {
            AssignOp::Assign => Option::None,
            AssignOp::AddAssign => Option::Some(HirBinOp::Add),
            AssignOp::SubAssign => Option::Some(HirBinOp::Sub),
            AssignOp::MulAssign => Option::Some(HirBinOp::Mul),
            AssignOp::DivAssign => Option::Some(HirBinOp::Div),
            AssignOp::RemAssign => Option::Some(HirBinOp::Rem),
            AssignOp::ShlAssign => Option::Some(HirBinOp::Shl),
            AssignOp::ShrAssign => Option::Some(HirBinOp::Shr),
            AssignOp::BitAndAssign => Option::Some(HirBinOp::BitAnd),
            AssignOp::BitOrAssign => Option::Some(HirBinOp::BitOr),
            AssignOp::BitXorAssign => Option::Some(HirBinOp::BitXor),
        }
    }

    fn lookup_method_by_key(&self, tk: &str, mtext: &str, prefix_mod: &str) -> Option<HirItemId> with Alloc {
        if tk.is_empty() || mtext.is_empty() {
            return Option::None;
        }
        if !prefix_mod.is_empty() {
            let mut q = String::from_str(prefix_mod);
            q.push_str("::");
            q.push_str(tk);
            q.push_str("::");
            q.push_str(mtext);
            if let Option::Some(iid) = self.method_to_item.get(&q) {
                return Option::Some(*iid);
            }
            if let Option::Some(iid) = self.trait_method_to_item.get(&q) {
                return Option::Some(*iid);
            }
        }
        let mut k = String::from_str(tk);
        k.push_str("::");
        k.push_str(mtext);
        if let Option::Some(iid) = self.method_to_item.get(&k) {
            return Option::Some(*iid);
        }
        match self.trait_method_to_item.get(&k) {
            Option::Some(iid) => Option::Some(*iid),
            Option::None => Option::None,
        }
    }

    fn peel_sem_ref(ty_id: TyId, types: &TypeTable, limit: u32) -> TyId
        decreases limit
    {
        if limit == 0u32 {
            return ty_id;
        }
        match types.arena.tys.get(ty_id) {
            Option::Some(t) => match &t.kind {
                TyKind::Ref { inner, .. } => HirLowerer::peel_sem_ref(*inner, types, limit - 1u32),
                _ => ty_id,
            },
            Option::None => ty_id,
        }
    }

    fn peel_hir_ref(&self, ty_id: HirTyId, limit: u32) -> HirTyId
        decreases limit
    {
        if limit == 0u32 {
            return ty_id;
        }
        match self.hir.get_ty(ty_id) {
            Option::Some(HirType::Ref { inner, .. }) => self.peel_hir_ref(*inner, limit - 1u32),
            Option::Some(HirType::MutRef(inner)) => self.peel_hir_ref(*inner, limit - 1u32),
            _ => ty_id,
        }
    }

    fn expr_is_bare_self(&self, eid: ExprId, ast: &AstArena) -> bool with Alloc {
        match ast.exprs.get(eid) {
            Option::Some(e) => match &e.kind {
                ExprKind::Path(tp) => {
                    tp.segs.len() == 1usize && match &tp.segs[0usize].kind {
                        PathSegKind::SelfLower(_) => true,
                        PathSegKind::Ident(sp) => self.span_text(*sp).as_str() == "self",
                        _ => false,
                    }
                }
                ExprKind::Unary { op: UnOp::Deref, operand } => match ast.exprs.get(*operand) {
                    Option::Some(ie) => match &ie.kind {
                        ExprKind::Path(tp) => {
                            tp.segs.len() == 1usize && match &tp.segs[0usize].kind {
                                PathSegKind::SelfLower(_) => true,
                                PathSegKind::Ident(sp) => self.span_text(*sp).as_str() == "self",
                                _ => false,
                            }
                        }
                        _ => false,
                    },
                    Option::None => false,
                },
                _ => false,
            },
            Option::None => false,
        }
    }

    fn resolve_method_callee(
        &self,
        receiver: ExprId,
        hrecv: HirExprId,
        mtext: &str,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
    ) -> Option<HirItemId> with Alloc {
        if mtext.is_empty() {
            return Option::None;
        }
        let mut sem_known = false;
        if let Option::Some(raw_tid) = types.expr_tys.get(&receiver) {
            let tid = HirLowerer::peel_sem_ref(*raw_tid, types, 4u32);
            if let Option::Some(t) = types.arena.tys.get(tid) {
                match &t.kind {
                    TyKind::Adt { def, .. } => {
                        sem_known = true;
                        if let Option::Some(adt_item) = self.def_to_item.get(def) {
                            if let Option::Some(tk) = self.item_to_type_key.get(adt_item) {
                                return self.lookup_method_by_key(tk.as_str(), mtext, prefix_mod);
                            }
                        } else if let Option::Some(idx) = self.lookup_def_info_idx(*def) {
                            return self.lookup_method_by_key(res_map.defs[idx].name.as_str(), mtext, prefix_mod);
                        } else if !self.current_impl_key.is_empty() && self.expr_is_bare_self(receiver, ast) {
                            return self.lookup_method_by_key(self.current_impl_key.as_str(), mtext, prefix_mod);
                        }
                        return Option::None;
                    }
                    TyKind::Prim(p) => {
                        sem_known = true;
                        let tk = HirLowerer::prim_ty_key(*p);
                        return self.lookup_method_by_key(tk.as_str(), mtext, prefix_mod);
                    }
                    TyKind::Slice(_) => {
                        sem_known = true;
                        return self.lookup_method_by_key("[T]", mtext, prefix_mod);
                    }
                    TyKind::Array { .. } => {
                        sem_known = true;
                        return self.lookup_method_by_key("[T; N]", mtext, prefix_mod);
                    }
                    TyKind::RawPtr { is_mut, .. } => {
                        sem_known = true;
                        let tk = if *is_mut { "*mut T" } else { "*const T" };
                        return self.lookup_method_by_key(tk, mtext, prefix_mod);
                    }
                    TyKind::Param { .. }
                    | TyKind::Tuple(_)
                    | TyKind::GhostFn { .. }
                    | TyKind::Closure { .. }
                    | TyKind::Proof { .. } => {
                        sem_known = true;
                        return Option::None;
                    }
                    _ => {}
                }
            }
        }
        if !sem_known {
            let hty = self.peel_hir_ref(self.hir.expr(hrecv).ty, 4u32);
            match self.hir.get_ty(hty) {
                Option::Some(HirType::Adt { item, .. }) => {
                    if let Option::Some(tk) = self.item_to_type_key.get(item) {
                        if let Option::Some(res) = self.lookup_method_by_key(tk.as_str(), mtext, prefix_mod) {
                            return Option::Some(res);
                        }
                    }
                }
                Option::Some(HirType::Slice(_)) => {
                    return self.lookup_method_by_key("[T]", mtext, prefix_mod);
                }
                Option::Some(HirType::Array { .. }) => {
                    return self.lookup_method_by_key("[T; N]", mtext, prefix_mod);
                }
                Option::Some(HirType::RawPtr { mutable, .. }) => {
                    let tk = if *mutable { "*mut T" } else { "*const T" };
                    return self.lookup_method_by_key(tk, mtext, prefix_mod);
                }
                Option::Some(HirType::Int(k)) => {
                    let tk = HirLowerer::int_kind_key(*k);
                    return self.lookup_method_by_key(tk.as_str(), mtext, prefix_mod);
                }
                Option::Some(HirType::Bool) => {
                    return self.lookup_method_by_key("bool", mtext, prefix_mod);
                }
                Option::Some(HirType::Char) => {
                    return self.lookup_method_by_key("char", mtext, prefix_mod);
                }
                Option::Some(HirType::Str) => {
                    return self.lookup_method_by_key("str", mtext, prefix_mod);
                }
                _ => {}
            }
            if !self.current_impl_key.is_empty() && self.expr_is_bare_self(receiver, ast) {
                return self.lookup_method_by_key(self.current_impl_key.as_str(), mtext, prefix_mod);
            }
        }
        Option::None
    }

    fn build_path_str(&self, tp: &TypePathAst, start_idx: usize, end_idx: usize, subst_self: bool) -> String with Alloc {
        let mut full = String::new();
        for i in start_idx..end_idx {
            if i > start_idx {
                full.push_str("::");
            }
            if i == 0usize && subst_self && !self.current_impl_key.is_empty() {
                if let PathSegKind::SelfUpper(_) = &tp.segs[0usize].kind {
                    full.push_str(self.current_impl_key.as_str());
                    continue;
                }
            }
            let seg = self.seg_text(&tp.segs[i]);
            full.push_str(seg.as_str());
        }
        full
    }

    fn lookup_path_item_range(
        &self,
        tp: &TypePathAst,
        end_idx: usize,
        prefix_mod: &str,
        include_trait_methods: bool,
    ) -> Option<HirItemId> with Alloc {
        if end_idx == 0usize || end_idx > tp.segs.len() {
            return Option::None;
        }
        if end_idx == 2usize {
            if let PathSegKind::SelfUpper(_) = &tp.segs[0usize].kind {
                let mname = self.seg_text(&tp.segs[1usize]);
                if let Option::Some(iid) = self.current_impl_members.get(&mname) {
                    return Option::Some(*iid);
                }
            }
        }
        let full = self.build_path_str(tp, 0usize, end_idx, true);
        if !prefix_mod.is_empty() {
            let mut qual = String::from_str(prefix_mod);
            qual.push_str("::");
            qual.push_str(full.as_str());
            if let Option::Some(iid) = self.name_to_item.get(&qual) {
                return Option::Some(*iid);
            }
            if let Option::Some(iid) = self.method_to_item.get(&qual) {
                return Option::Some(*iid);
            }
            if include_trait_methods {
                if let Option::Some(iid) = self.trait_method_to_item.get(&qual) {
                    return Option::Some(*iid);
                }
            }
        }
        if let Option::Some(iid) = self.name_to_item.get(&full) {
            return Option::Some(*iid);
        }
        if let Option::Some(iid) = self.method_to_item.get(&full) {
            return Option::Some(*iid);
        }
        if include_trait_methods {
            if let Option::Some(iid) = self.trait_method_to_item.get(&full) {
                return Option::Some(*iid);
            }
        }
        if end_idx >= 2usize {
            let strip_leading = match &tp.segs[0usize].kind {
                PathSegKind::Crate(_) | PathSegKind::SelfLower(_) => true,
                _ => false,
            };
            if strip_leading {
                let stripped = self.build_path_str(tp, 1usize, end_idx, false);
                if let Option::Some(iid) = self.name_to_item.get(&stripped) {
                    return Option::Some(*iid);
                }
                if let Option::Some(iid) = self.method_to_item.get(&stripped) {
                    return Option::Some(*iid);
                }
                if include_trait_methods {
                    if let Option::Some(iid) = self.trait_method_to_item.get(&stripped) {
                        return Option::Some(*iid);
                    }
                }
            }
        }
        Option::None
    }

    fn lookup_path_item(&self, tp: &TypePathAst, prefix_mod: &str) -> (Option<HirItemId>, bool) with Alloc {
        let n = tp.segs.len();
        if n == 0usize {
            return (Option::None, false);
        }
        let last_s = self.seg_text(&tp.segs[n - 1usize]);
        let is_body = last_s.as_str() == "body" && n >= 2usize;
        let end_idx = if is_body { n - 1usize } else { n };
        (self.lookup_path_item_range(tp, end_idx, prefix_mod, false), is_body)
    }

    fn lookup_path_item_hint(&self, tp: &TypePathAst, prefix_mod: &str) -> (Option<HirItemId>, bool) with Alloc {
        let n = tp.segs.len();
        if n == 0usize {
            return (Option::None, false);
        }
        let last_s = self.seg_text(&tp.segs[n - 1usize]);
        let is_body = last_s.as_str() == "body" && n >= 2usize;
        let end_idx = if is_body { n - 1usize } else { n };
        (self.lookup_path_item_range(tp, end_idx, prefix_mod, true), is_body)
    }

    fn lower_call_j(
        &mut self,
        cj: &CallJ,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) -> HirByStep with Alloc
        decreases limit
    {
        let sp = HirLowerer::to_src_span(cj.span);
        let mut head_opt: Option<HirItemId> = Option::None;
        if cj.head.segs.len() == 1usize {
            let htxt = self.seg_text(&cj.head.segs[0usize]);
            if let Option::Some(tid) = self.tactic_name_to_item.get(&htxt) {
                head_opt = Option::Some(*tid);
            }
        }
        if head_opt.is_none() {
            let (h, _) = self.lookup_path_item(&cj.head, prefix_mod);
            head_opt = h;
        }
        if let Option::None = head_opt {
            // Check local hypothesis reference (`by step`, `by h1`, `by same`).
            if cj.head.segs.len() == 1usize {
                let htxt = self.seg_text(&cj.head.segs[0usize]);
                if let Option::Some(lid) = self.name_locals.get(&htxt) {
                    return HirByStep::HypRef {
                        local: *lid,
                        args: Vec::new(),
                        proj: Option::None,
                        span: sp,
                    };
                }
            }
            // External or trait law citation (`by Seq::take_succ(...)`, `by G::assoc`, `by perm_swap(...)`).
            let mut arg_exprs: Vec<Option<HirExprId>> = Vec::new();
            let mut bare = true;
            if let Option::Some(args) = &cj.args {
                bare = false;
                for i in 0usize..args.len() {
                    match &args[i] {
                        JArgAst::Hole(_) => arg_exprs.push(Option::None),
                        JArgAst::Expr(eid) => {
                            let he = self.lower_expr(*eid, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, if limit > 0u32 { limit - 1u32 } else { 0u32 });
                            arg_exprs.push(Option::Some(he));
                        }
                    }
                }
            }
            let mut stub_params: Vec<HirLocalId> = Vec::with_capacity(arg_exprs.len());
            for pi in 0usize..arg_exprs.len() {
                let pl = self.hir.alloc_local(
                    Name::str1("_p"),
                    self.ty_prop,
                    HirMode::Ghost,
                    Linearity::Discardable,
                    false,
                    true,
                    false,
                    HirHygieneMark::ROOT,
                    sp.copy(),
                );
                let _ = pi;
                stub_params.push(pl);
            }
            let lnm = if cj.head.segs.len() > 0usize {
                let last = self.seg_text(&cj.head.segs[cj.head.segs.len() - 1usize]);
                if last.is_empty() { Name::str1("ext_law") } else { Name::str1(last.as_str()) }
            } else {
                Name::str1("ext_law")
            };
            let ext_id = self.hir.alloc_item(
                HirModId(0u32),
                lnm,
                Visibility::Pub,
                Vec::new(),
                Vec::new(),
                HirItemKind::Law {
                    params: stub_params,
                    row: HirRowId::EMPTY,
                    clauses: Vec::new(),
                    body: Option::None,
                    is_trait_member: false,
                    is_kernel_bound: true,
                    body_dep_targets: Vec::new(),
                },
                HirHygieneMark::ROOT,
                sp.copy(),
            );
            return HirByStep::LawCall {
                law_item: ext_id,
                args: arg_exprs,
                bare_path: bare,
                proj: Option::None,
                span: sp,
            };
        }
        let head_item = match head_opt {
            Option::Some(h) => h,
            Option::None => HirItemId(u32::MAX),
        };
        let mut hir_args: Vec<HirByArg> = Vec::new();
        let mut had_empty = false;
        if let Option::Some(args) = &cj.args {
            if args.len() == 0usize {
                had_empty = true;
            }
            for i in 0usize..args.len() {
                match &args[i] {
                    JArgAst::Hole(_) => {}
                    JArgAst::Expr(eid) => {
                        self.collect_hint_args_from_expr(*eid, prefix_mod, ast, res_map, types, extern_open, &mut hir_args, limit);
                    }
                }
            }
        }
        HirByStep::TacticCall {
            head: head_item,
            args: hir_args,
            had_empty_call_form: had_empty,
            span: sp,
        }
    }

    fn collect_hint_args_from_expr(
        &mut self,
        eid: ExprId,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        out: &mut Vec<HirByArg>,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let next = limit - 1u32;
        if let Option::Some(e) = ast.exprs.get(eid) {
            let sp = HirLowerer::to_src_span(e.span);
            match &e.kind {
                ExprKind::Array(elems) => {
                    for i in 0usize..elems.len() {
                        self.collect_hint_args_from_expr(elems[i], prefix_mod, ast, res_map, types, extern_open, out, next);
                    }
                }
                ExprKind::Path(tp) => {
                    let n = tp.segs.len();
                    if n >= 2usize {
                        let last_s = self.seg_text(&tp.segs[n - 1usize]);
                        let ls = last_s.as_str();
                        if ls == "ensures" || ls == "ok_if" || ls == "exits" || ls == "induct" {
                            out.push(HirByArg::HintArg {
                                hint: Hint::new(HintKind::FnEqs(DeclHash::ZERO), TermId::from_raw(0u32), TermId::from_raw(0u32)),
                                is_body_hint: false,
                                target_item: Option::None,
                                span: sp,
                            });
                            return;
                        }
                    }
                    let is_body = n >= 2usize && self.seg_text(&tp.segs[n - 1usize]).as_str() == "body";
                    let is_eq_suffix = n >= 2usize && self.seg_text(&tp.segs[n - 1usize]).as_str() == "eq";
                    let mut target_opt: Option<HirItemId> = Option::None;
                    let mut resolved_extern_non_fn = false;
                    let end_idx = if is_body && n >= 2usize { n - 1usize } else { n };
                    // Exact `Self::method` lookup inside an active `impl` block (handles `open`
                    // and `open(pub)` impl methods directly without hitting `resolve.tl`'s
                    // closed-default `DefInfo` stub, while keeping truly closed `fn` methods
                    // strictly `HirOpenScope::Closed`).
                    if end_idx == 2usize {
                        if let PathSegKind::SelfUpper(_) = &tp.segs[0usize].kind {
                            let mname = self.seg_text(&tp.segs[1usize]);
                            if let Option::Some(iid) = self.current_impl_members.get(&mname) {
                                target_opt = Option::Some(*iid);
                            }
                        }
                    }
                    if target_opt.is_none() {
                        if let Option::Some(res) = res_map.expr_res.get(&eid) {
                            match res {
                                Resolution::Def(dk, did) => {
                                    if let Option::Some(local_iid) = self.def_to_item.get(did) {
                                        target_opt = Option::Some(*local_iid);
                                    } else if *dk == DefKind::Fn {
                                        if let Option::Some(idx) = self.lookup_def_info_idx(*did) {
                                            // Current-group `Fn` not in `def_to_item`: either a
                                            // same-file impl method (resolve to its true HIR item!)
                                            // or another file in this group. Never consult
                                            // `extern_open.lookup_def(did)` on a local `Resolver` DefId!
                                            let info = &res_map.defs[idx];
                                            if self.is_local_file(info.span.file) {
                                                let (lit_opt, _) = self.lookup_path_item_hint(tp, prefix_mod);
                                                target_opt = lit_opt;
                                            }
                                            if target_opt.is_none() && info.kind == DefKind::Fn {
                                                let mut eff_open = HirLowerer::lower_res_open_scope(info.open_scope, true);
                                                let mut is_g = info.is_ghost;
                                                let pkey = self.build_path_str(tp, 0usize, end_idx, true);
                                                if eff_open == HirOpenScope::Closed {
                                                    if let Option::Some(ext) = extern_open.lookup_path(&pkey) {
                                                        let path_open = match ext.open_scope {
                                                            HirOpenScope::Pub => HirOpenScope::Pub,
                                                            HirOpenScope::Crate => {
                                                                if ext.same_crate { HirOpenScope::Crate } else { HirOpenScope::Closed }
                                                            }
                                                            _ => HirOpenScope::Closed,
                                                        };
                                                        if path_open != HirOpenScope::Closed {
                                                            eff_open = path_open;
                                                            is_g = is_g || ext.is_ghost;
                                                        }
                                                    }
                                                }
                                                let stub = self.alloc_or_get_extern_stub(pkey, eff_open, is_g, sp.copy());
                                                target_opt = Option::Some(stub);
                                            }
                                        } else {
                                            // Earlier-group or cross-crate `ws.exports` `Fn`: check
                                            // `extern_open.lookup_def` first, then `extern_open.lookup_path`
                                            // when `def` carried `Closed` (impl methods whose `DefInfo`
                                            // defaulted to `Closed` in `resolve.tl`).
                                            let pkey = self.build_path_str(tp, 0usize, end_idx, true);
                                            let mut eff_open = HirOpenScope::Closed;
                                            let mut is_g = false;
                                            let mut found_ext = false;
                                            if let Option::Some(ext) = extern_open.lookup_def(did) {
                                                found_ext = true;
                                                is_g = ext.is_ghost;
                                                eff_open = match ext.open_scope {
                                                    HirOpenScope::Pub => HirOpenScope::Pub,
                                                    HirOpenScope::Crate => {
                                                        if ext.same_crate { HirOpenScope::Crate } else { HirOpenScope::Closed }
                                                    }
                                                    _ => HirOpenScope::Closed,
                                                };
                                            }
                                            if eff_open == HirOpenScope::Closed {
                                                if let Option::Some(ext) = extern_open.lookup_path(&pkey) {
                                                    let path_open = match ext.open_scope {
                                                        HirOpenScope::Pub => HirOpenScope::Pub,
                                                        HirOpenScope::Crate => {
                                                            if ext.same_crate { HirOpenScope::Crate } else { HirOpenScope::Closed }
                                                        }
                                                        _ => HirOpenScope::Closed,
                                                    };
                                                    if path_open != HirOpenScope::Closed {
                                                        eff_open = path_open;
                                                        is_g = is_g || ext.is_ghost;
                                                        found_ext = true;
                                                    }
                                                }
                                            }
                                            if found_ext {
                                                let stub = self.alloc_or_get_extern_stub(pkey, eff_open, is_g, sp.copy());
                                                target_opt = Option::Some(stub);
                                            } else {
                                                resolved_extern_non_fn = true;
                                            }
                                        }
                                    } else if self.lookup_def_info_idx(*did).is_none() {
                                        resolved_extern_non_fn = true;
                                    }
                                }
                                Resolution::Generated(did, _) => {
                                    if let Option::Some(local_iid) = self.def_to_item.get(did) {
                                        target_opt = Option::Some(*local_iid);
                                    } else if let Option::Some(idx) = self.lookup_def_info_idx(*did) {
                                        let info = &res_map.defs[idx];
                                        if info.kind == DefKind::Fn {
                                            let eff_open = HirLowerer::lower_res_open_scope(info.open_scope, true);
                                            let pkey = self.build_path_str(tp, 0usize, end_idx, true);
                                            let stub = self.alloc_or_get_extern_stub(pkey, eff_open, info.is_ghost, sp.copy());
                                            target_opt = Option::Some(stub);
                                        }
                                    } else if let Option::Some(ext) = extern_open.lookup_def(did) {
                                        let eff_open = match ext.open_scope {
                                            HirOpenScope::Pub => HirOpenScope::Pub,
                                            HirOpenScope::Crate => {
                                                if ext.same_crate { HirOpenScope::Crate } else { HirOpenScope::Closed }
                                            }
                                            _ => HirOpenScope::Closed,
                                        };
                                        let pkey = self.build_path_str(tp, 0usize, end_idx, true);
                                        let stub = self.alloc_or_get_extern_stub(pkey, eff_open, ext.is_ghost, sp.copy());
                                        target_opt = Option::Some(stub);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    if target_opt.is_none() && !resolved_extern_non_fn {
                        let (lit_opt, _) = self.lookup_path_item_hint(tp, prefix_mod);
                        target_opt = lit_opt;
                        if target_opt.is_none() && is_eq_suffix {
                            target_opt = self.lookup_path_item_range(tp, n - 1usize, prefix_mod, true);
                        }
                    }
                    if target_opt.is_none() && end_idx > 0usize {
                        let pkey = self.build_path_str(tp, 0usize, end_idx, true);
                        let ext_opt = match extern_open.lookup_path(&pkey) {
                            Option::Some(ext) => Option::Some(ext),
                            Option::None => {
                                if is_eq_suffix && n >= 2usize {
                                    let pkey_no_eq = self.build_path_str(tp, 0usize, n - 1usize, true);
                                    extern_open.lookup_path(&pkey_no_eq)
                                } else {
                                    Option::None
                                }
                            }
                        };
                        if let Option::Some(ext) = ext_opt {
                            let eff_open = match ext.open_scope {
                                HirOpenScope::Pub => HirOpenScope::Pub,
                                HirOpenScope::Crate => {
                                    if ext.same_crate { HirOpenScope::Crate } else { HirOpenScope::Closed }
                                }
                                _ => HirOpenScope::Closed,
                            };
                            let stub = self.alloc_or_get_extern_stub(pkey, eff_open, ext.is_ghost, sp.copy());
                            target_opt = Option::Some(stub);
                        }
                    }
                    let hk = if is_body { HintKind::FnBody(DeclHash::ZERO) } else { HintKind::FnEqs(DeclHash::ZERO) };
                    out.push(HirByArg::HintArg {
                        hint: Hint::new(hk, TermId::from_raw(0u32), TermId::from_raw(0u32)),
                        is_body_hint: is_body,
                        target_item: target_opt,
                        span: sp,
                    });
                }
                ExprKind::Call { callee, .. } => {
                    self.collect_hint_args_from_expr(*callee, prefix_mod, ast, res_map, types, extern_open, out, next);
                }
                _ => {
                    let he = self.lower_expr(eid, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                    out.push(HirByArg::TermArg(he));
                }
            }
        }
    }

    fn pat_hir_ty(&mut self, pid: PatId, fallback: HirTyId, types: &TypeTable) -> HirTyId with Alloc {
        match types.pat_tys.get(&pid) {
            Option::Some(tid) => {
                let lowered = self.lower_sem_ty(*tid, types, 12u32);
                if lowered == self.ty_error { fallback } else { lowered }
            }
            Option::None => fallback,
        }
    }

    fn lookup_bare_enum_variant(&self, ty: HirTyId, vname: &str) -> Option<(HirItemId, u32)> with Alloc {
        if vname.is_empty() || (ty.index() as usize) >= self.hir.types.len() {
            return Option::None;
        }
        if let HirType::Adt { item: eiid, .. } = self.hir.ty(ty) {
            if (eiid.index() as usize) < self.hir.items.len() {
                if let HirItemKind::Enum { variants, .. } = &self.hir.item(*eiid).kind {
                    for vi in 0usize..variants.len() {
                        let vid = variants[vi];
                        if (vid.index() as usize) < self.hir.variants.len() {
                            let cs = self.hir.variant(vid).name.components();
                            if cs.len() > 0usize {
                                if let NameComponent::Str(vs) = &cs[cs.len() - 1usize] {
                                    if vs.as_str() == vname {
                                        return Option::Some((*eiid, u32::truncate(vi)));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Option::None
    }

    fn lower_pat(
        &mut self,
        pid: PatId,
        mode: HirMode,
        ty: HirTyId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        limit: u32,
    ) -> HirPatId with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.hir.alloc_pat(HirPatKind::Wild, ty, mode, false, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 });
        }
        let next = limit - 1u32;
        match ast.pats.get(pid) {
            Option::None => self.hir.alloc_pat(HirPatKind::Wild, ty, mode, false, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 }),
            Option::Some(p) => {
                let sp = HirLowerer::to_src_span(p.span);
                let pty = self.pat_hir_ty(pid, ty, types);
                match &p.kind {
                    PatKind::Wild => self.hir.alloc_pat(HirPatKind::Wild, pty, mode, false, sp),
                    PatKind::Ident { is_mut, name, subpat } => {
                        if !(*is_mut) && subpat.is_none() {
                            if let Option::Some(Resolution::Def(DefKind::Variant, vdid)) = res_map.pat_res.get(&pid) {
                                if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                                    let ed = *edid;
                                    let dc = *discr;
                                    let eiid = self.ensure_enum_hir_item(ed, types);
                                    return self.hir.alloc_pat(
                                        HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: Vec::new() },
                                        pty,
                                        mode,
                                        true,
                                        sp,
                                    );
                                }
                            }
                            let bvs = self.span_text(*name);
                            if let Option::Some((eiid, dc)) = self.lookup_bare_enum_variant(pty, bvs.as_str()) {
                                return self.hir.alloc_pat(
                                    HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: Vec::new() },
                                    pty,
                                    mode,
                                    true,
                                    sp,
                                );
                            }
                        }
                        let s = self.span_text(*name);
                        let nm = if s.is_empty() { Name::str1("_") } else { Name::str1(s.as_str()) };
                        let hl = self.hir.alloc_local(
                            nm,
                            pty,
                            mode,
                            Linearity::Discardable,
                            *is_mut,
                            false,
                            false,
                            HirHygieneMark::ROOT,
                            sp.copy(),
                        );
                        self.push_local_name(s, hl);
                        if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&pid) {
                            let _ = self.local_map.insert(*lid, hl);
                        }
                        let hsub = match subpat {
                            Option::Some(sub) => Option::Some(self.lower_pat(*sub, mode, pty, ast, res_map, types, next)),
                            Option::None => Option::None,
                        };
                        self.hir.alloc_pat(
                            HirPatKind::Binding { local: hl, is_mut: *is_mut, is_ghost: mode == HirMode::Ghost, subpat: hsub },
                            pty,
                            mode,
                            false,
                            sp,
                        )
                    }
                    PatKind::Ref { inner, .. } => {
                        let inner_ty = self.peel_hir_ref(pty, 1u32);
                        let hi = self.lower_pat(*inner, mode, inner_ty, ast, res_map, types, next);
                        self.hir.alloc_pat(HirPatKind::Ref(hi), pty, mode, false, sp)
                    }
                    PatKind::Tuple(elems) => {
                        let mut ps: Vec<HirPatId> = Vec::with_capacity(elems.len());
                        for ei in 0usize..elems.len() {
                            let elem_fb = match self.hir.get_ty(pty) {
                                Option::Some(HirType::Tuple(ts)) => {
                                    if ei < ts.len() { ts[ei] } else { self.ty_error }
                                }
                                _ => self.ty_error,
                            };
                            match &elems[ei] {
                                PatElem::Pat { is_ghost, pat: ep } => {
                                    let emode = if *is_ghost { HirMode::Ghost } else { mode };
                                    ps.push(self.lower_pat(*ep, emode, elem_fb, ast, res_map, types, next));
                                }
                                PatElem::Rest { binding, span: rsp } => {
                                    if let Option::Some(bsp) = binding {
                                        let bs = self.span_text(*bsp);
                                        let bnm = if bs.is_empty() { Name::str1("_") } else { Name::str1(bs.as_str()) };
                                        let hl = self.hir.alloc_local(
                                            bnm,
                                            self.ty_error,
                                            mode,
                                            Linearity::Discardable,
                                            false,
                                            false,
                                            false,
                                            HirHygieneMark::ROOT,
                                            HirLowerer::to_src_span(*rsp),
                                        );
                                        self.push_local_name(bs, hl);
                                        ps.push(self.hir.alloc_pat(
                                            HirPatKind::Binding { local: hl, is_mut: false, is_ghost: mode == HirMode::Ghost, subpat: Option::None },
                                            self.ty_error,
                                            mode,
                                            false,
                                            HirLowerer::to_src_span(*rsp),
                                        ));
                                    }
                                }
                            }
                        }
                        self.hir.alloc_pat(HirPatKind::Tuple(ps), pty, mode, false, sp)
                    }
                    PatKind::TupleStruct { path, elems } => {
                        let mut ps: Vec<HirPatId> = Vec::with_capacity(elems.len());
                        for ei in 0usize..elems.len() {
                            match &elems[ei] {
                                PatElem::Pat { is_ghost, pat: ep } => {
                                    let emode = if *is_ghost { HirMode::Ghost } else { mode };
                                    ps.push(self.lower_pat(*ep, emode, self.ty_error, ast, res_map, types, next));
                                }
                                PatElem::Rest { binding, span: rsp } => {
                                    if let Option::Some(bsp) = binding {
                                        let bs = self.span_text(*bsp);
                                        let bnm = if bs.is_empty() { Name::str1("_") } else { Name::str1(bs.as_str()) };
                                        let hl = self.hir.alloc_local(
                                            bnm,
                                            self.ty_error,
                                            mode,
                                            Linearity::Discardable,
                                            false,
                                            false,
                                            false,
                                            HirHygieneMark::ROOT,
                                            HirLowerer::to_src_span(*rsp),
                                        );
                                        self.push_local_name(bs, hl);
                                        ps.push(self.hir.alloc_pat(
                                            HirPatKind::Binding { local: hl, is_mut: false, is_ghost: mode == HirMode::Ghost, subpat: Option::None },
                                            self.ty_error,
                                            mode,
                                            false,
                                            HirLowerer::to_src_span(*rsp),
                                        ));
                                    }
                                }
                            }
                        }
                        if let Option::Some(Resolution::Def(DefKind::Variant, vdid)) = res_map.pat_res.get(&pid) {
                            if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                                let ed = *edid;
                                let dc = *discr;
                                let eiid = self.ensure_enum_hir_item(ed, types);
                                return self.hir.alloc_pat(
                                    HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: ps },
                                    pty,
                                    mode,
                                    true,
                                    sp,
                                );
                            }
                        }
                        if let crate::parse::ExprPathOrQual::Path(tp) = path {
                            if tp.segs.len() == 1usize {
                                let bvs = self.seg_text(&tp.segs[0usize]);
                                if let Option::Some((eiid, dc)) = self.lookup_bare_enum_variant(pty, bvs.as_str()) {
                                    return self.hir.alloc_pat(
                                        HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: ps },
                                        pty,
                                        mode,
                                        true,
                                        sp,
                                    );
                                }
                            }
                        }
                        self.hir.alloc_pat(HirPatKind::Tuple(ps), pty, mode, true, sp)
                    }
                    PatKind::Struct { path, fields, has_rest } => {
                        let var_match_opt: Option<(DefId, u32)> =
                            if let Option::Some(Resolution::Def(DefKind::Variant, vdid)) = res_map.pat_res.get(&pid) {
                                match self.variant_info.get(vdid) {
                                    Option::Some((edid, discr)) => Option::Some((*edid, *discr)),
                                    Option::None => Option::None,
                                }
                            } else {
                                Option::None
                            };
                        let mut bare_var_opt: Option<(HirItemId, u32)> = Option::None;
                        if var_match_opt.is_none() {
                            if let crate::parse::ExprPathOrQual::Path(tp) = path {
                                if tp.segs.len() == 1usize {
                                    let bvs = self.seg_text(&tp.segs[0usize]);
                                    bare_var_opt = self.lookup_bare_enum_variant(pty, bvs.as_str());
                                }
                            }
                        }
                        let mut hfs: Vec<(usize, HirPatId)> = Vec::with_capacity(fields.len());
                        let mut fnames: Vec<Span> = Vec::with_capacity(fields.len());
                        for fi in 0usize..fields.len() {
                            if let FieldPatAst::Field { is_ghost, is_mut, field_name, pat: fpat, span: fsp, .. } = &fields[fi] {
                                let fmode = if *is_ghost { HirMode::Ghost } else { mode };
                                fnames.push(*field_name);
                                match fpat {
                                    Option::Some(fp) => {
                                        let hp = self.lower_pat(*fp, fmode, self.ty_error, ast, res_map, types, next);
                                        hfs.push((fi, hp));
                                    }
                                    Option::None => {
                                        let fs = self.span_text(*field_name);
                                        let fnm = if fs.is_empty() { Name::str1("_") } else { Name::str1(fs.as_str()) };
                                        let hl = self.hir.alloc_local(
                                            fnm,
                                            self.ty_error,
                                            fmode,
                                            Linearity::Discardable,
                                            *is_mut,
                                            false,
                                            false,
                                            HirHygieneMark::ROOT,
                                            HirLowerer::to_src_span(*fsp),
                                        );
                                        self.push_local_name(fs, hl);
                                        let hp = self.hir.alloc_pat(
                                            HirPatKind::Binding { local: hl, is_mut: *is_mut, is_ghost: fmode == HirMode::Ghost, subpat: Option::None },
                                            self.ty_error,
                                            fmode,
                                            false,
                                            HirLowerer::to_src_span(*fsp),
                                        );
                                        hfs.push((fi, hp));
                                    }
                                }
                            }
                        }
                        let resolved_var_hir: Option<(HirItemId, u32)> = match var_match_opt {
                            Option::Some((ed, dc)) => Option::Some((self.ensure_enum_hir_item(ed, types), dc)),
                            Option::None => bare_var_opt,
                        };
                        if let Option::Some((eiid, dc)) = resolved_var_hir {
                            let mut vfield_ids: Vec<HirFieldId> = Vec::new();
                            if (eiid.index() as usize) < self.hir.items.len() {
                                if let HirItemKind::Enum { variants, .. } = &self.hir.item(eiid).kind {
                                    if (dc as usize) < variants.len() {
                                        let vid = variants[dc as usize];
                                        if (vid.index() as usize) < self.hir.variants.len() {
                                            vfield_ids = self.hir.variant(vid).fields.clone();
                                        }
                                    }
                                }
                            }
                            let n_decl = if vfield_ids.len() > hfs.len() { vfield_ids.len() } else { hfs.len() };
                            let mut ordered: Vec<HirPatId> = Vec::with_capacity(n_decl);
                            for _ in 0usize..n_decl {
                                let wp = self.hir.alloc_pat(HirPatKind::Wild, self.ty_error, mode, false, sp.copy());
                                ordered.push(wp);
                            }
                            for fi in 0usize..hfs.len() {
                                let mut slot = fi;
                                if fi < fnames.len() && vfield_ids.len() > 0usize {
                                    for vi in 0usize..vfield_ids.len() {
                                        if self.field_matches_span(vfield_ids[vi], fnames[fi]) {
                                            slot = vi;
                                            break;
                                        }
                                    }
                                }
                                if slot < ordered.len() {
                                    ordered.update(slot, |x| *x = hfs[fi].1);
                                }
                            }
                            return self.hir.alloc_pat(
                                HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: ordered },
                                pty,
                                mode,
                                true,
                                sp,
                            );
                        }
                        self.hir.alloc_pat(
                            HirPatKind::Struct { item: HirItemId(u32::MAX), fields: hfs, has_rest: *has_rest },
                            pty,
                            mode,
                            true,
                            sp,
                        )
                    }
                    PatKind::Slice(elems) => {
                        let mut prefix: Vec<HirPatId> = Vec::with_capacity(elems.len());
                        let mut rest_pat: Option<HirPatId> = Option::None;
                        for ei in 0usize..elems.len() {
                            match &elems[ei] {
                                PatElem::Pat { is_ghost, pat: ep } => {
                                    let emode = if *is_ghost { HirMode::Ghost } else { mode };
                                    prefix.push(self.lower_pat(*ep, emode, self.ty_error, ast, res_map, types, next));
                                }
                                PatElem::Rest { binding, span: rsp } => {
                                    if let Option::Some(bsp) = binding {
                                        let bs = self.span_text(*bsp);
                                        let bnm = if bs.is_empty() { Name::str1("_") } else { Name::str1(bs.as_str()) };
                                        let hl = self.hir.alloc_local(
                                            bnm,
                                            self.ty_error,
                                            mode,
                                            Linearity::Discardable,
                                            false,
                                            false,
                                            false,
                                            HirHygieneMark::ROOT,
                                            HirLowerer::to_src_span(*rsp),
                                        );
                                        self.push_local_name(bs, hl);
                                        rest_pat = Option::Some(self.hir.alloc_pat(
                                            HirPatKind::Binding { local: hl, is_mut: false, is_ghost: mode == HirMode::Ghost, subpat: Option::None },
                                            self.ty_error,
                                            mode,
                                            false,
                                            HirLowerer::to_src_span(*rsp),
                                        ));
                                    }
                                }
                            }
                        }
                        self.hir.alloc_pat(
                            HirPatKind::Slice { prefix, rest: rest_pat, suffix: Vec::new() },
                            pty,
                            mode,
                            true,
                            sp,
                        )
                    }
                    PatKind::Or(pats) => {
                        let mut ps: Vec<HirPatId> = Vec::with_capacity(pats.len());
                        for oi in 0usize..pats.len() {
                            ps.push(self.lower_pat(pats[oi], mode, pty, ast, res_map, types, next));
                        }
                        self.hir.alloc_pat(HirPatKind::Or(ps), pty, mode, true, sp)
                    }
                    PatKind::Path(_) => {
                        if let Option::Some(Resolution::Def(DefKind::Variant, vdid)) = res_map.pat_res.get(&pid) {
                            if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                                let ed = *edid;
                                let dc = *discr;
                                let eiid = self.ensure_enum_hir_item(ed, types);
                                return self.hir.alloc_pat(
                                    HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: Vec::new() },
                                    pty,
                                    mode,
                                    true,
                                    sp,
                                );
                            }
                        }
                        self.hir.alloc_pat(HirPatKind::Wild, pty, mode, true, sp)
                    }
                    _ => self.hir.alloc_pat(HirPatKind::Wild, pty, mode, true, sp),
                }
            }
        }
    }

    fn expr_hir_ty(&mut self, eid: ExprId, types: &TypeTable) -> HirTyId with Alloc {
        match types.expr_tys.get(&eid) {
            Option::Some(tid) => self.lower_sem_ty(*tid, types, 12u32),
            Option::None => self.ty_error,
        }
    }

    fn lower_block_expr(
        &mut self,
        bid: BlockId,
        mode: HirMode,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) -> HirExprId with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.hir.alloc_expr(HirExprKind::Error, self.ty_unit, mode, HirHygieneMark::ROOT, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 });
        }
        let next = limit - 1u32;
        match ast.blocks.get(bid) {
            Option::None => self.hir.alloc_expr(HirExprKind::Error, self.ty_unit, mode, HirHygieneMark::ROOT, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 }),
            Option::Some(blk) => {
                let sp = HirLowerer::to_src_span(blk.span);
                let mark = self.local_undo.len();
                let mut hstmts: Vec<HirStmtId> = Vec::with_capacity(blk.stmts.len() as usize);
                for i in 0u32..blk.stmts.len() {
                    let sid = blk.stmts.at(i);
                    if let Option::Some(st) = ast.stmts.get(sid) {
                        let ssp = HirLowerer::to_src_span(st.span);
                        match &st.kind {
                            StmtKind::Empty => {}
                            StmtKind::Let { is_ghost, pat, ty, init, else_block } => {
                                let smode = if *is_ghost { HirMode::Ghost } else { mode };
                                let hinit = self.lower_expr(*init, smode, prefix_mod, ast, res_map, types, extern_open, next);
                                let hty = match ty {
                                    Option::Some(t) => self.lower_type_from_ast(*t, ast, 12u32),
                                    Option::None => self.hir.expr(hinit).ty,
                                };
                                let helse = match else_block {
                                    Option::Some(eb) => Option::Some(self.lower_block_expr(*eb, smode, prefix_mod, ast, res_map, types, extern_open, next)),
                                    Option::None => Option::None,
                                };
                                let hpat = self.lower_pat(*pat, smode, hty, ast, res_map, types, next);
                                {
                                    let mut let_el: Option<HirTyId> = Option::None;
                                    if let Option::Some(t) = ty {
                                        let_el = self.ast_type_single_arg(*t, ast, 4u32);
                                    }
                                    if let_el.is_none() {
                                        if let HirExprKind::Call { callee, .. } = &self.hir.expr(hinit).kind {
                                            if let Option::Some(ret_el) = self.fn_ret_elem_ty.get(&callee.index()) {
                                                let_el = Option::Some(*ret_el);
                                            }
                                        }
                                    }
                                    if let Option::Some(el_ty) = let_el {
                                        if let HirPatKind::Binding { local, .. } = &self.hir.pat(hpat).kind {
                                            let _ = self.local_elem_ty.insert(local.index(), el_ty);
                                        }
                                    }
                                }
                                let hs = self.hir.alloc_stmt(
                                    HirStmtKind::Let {
                                        pat: hpat,
                                        ascribed_ty: Option::Some(hty),
                                        init: hinit,
                                        is_ghost: *is_ghost,
                                        is_mut: false,
                                        else_block: helse,
                                    },
                                    smode,
                                    ssp,
                                );
                                hstmts.push(hs);
                            }
                            StmtKind::Assert { label, pred, by_just } => {
                                let hpred = self.lower_expr(*pred, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                let lbl = match label {
                                    Option::Some(lsp) => {
                                        let ls = self.span_text(*lsp);
                                        if ls.is_empty() {
                                            Option::None
                                        } else {
                                            let nm = Name::str1(ls.as_str());
                                            let hlid = self.hir.alloc_local(
                                                nm.clone(),
                                                self.ty_prop,
                                                HirMode::Ghost,
                                                Linearity::Discardable,
                                                false,
                                                false,
                                                false,
                                                HirHygieneMark::ROOT,
                                                ssp.copy(),
                                            );
                                            self.push_local_name(ls, hlid);
                                            Option::Some(nm)
                                        }
                                    }
                                    Option::None => Option::None,
                                };
                                let bstep = match by_just {
                                    Option::Some(AssertBy::Call(cj)) => Option::Some(self.lower_call_j(cj, prefix_mod, ast, res_map, types, extern_open, next)),
                                    Option::Some(AssertBy::Block(bb)) => {
                                        let be = self.lower_block_expr(*bb, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                        Option::Some(HirByStep::ProofExpr(be))
                                    }
                                    Option::Some(AssertBy::Calc(eid)) | Option::Some(AssertBy::Quant(eid)) => {
                                        let be = self.lower_expr(*eid, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                        Option::Some(HirByStep::ProofExpr(be))
                                    }
                                    Option::None => Option::None,
                                };
                                let hs = self.hir.alloc_stmt(
                                    HirStmtKind::Assert { label: lbl, prop: hpred, by_step: bstep },
                                    HirMode::Ghost,
                                    ssp,
                                );
                                hstmts.push(hs);
                            }
                            StmtKind::Assign { lhs, op, rhs } => {
                                let hlhs = self.lower_expr(*lhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                let hrhs = self.lower_expr(*rhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                let aexpr = self.hir.alloc_expr(
                                    HirExprKind::Assign { lhs: hlhs, rhs: hrhs, compound: HirLowerer::lower_assign_op(*op) },
                                    self.ty_unit,
                                    mode,
                                    HirHygieneMark::ROOT,
                                    ssp.copy(),
                                );
                                let hs = self.hir.alloc_stmt(HirStmtKind::Expr { expr: aexpr, has_semi: true }, mode, ssp);
                                hstmts.push(hs);
                            }
                            StmtKind::GhostAssign { lhs, op, rhs } => {
                                let hlhs = self.lower_expr(*lhs, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                let hrhs = self.lower_expr(*rhs, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                let aexpr = self.hir.alloc_expr(
                                    HirExprKind::Assign { lhs: hlhs, rhs: hrhs, compound: HirLowerer::lower_assign_op(*op) },
                                    self.ty_unit,
                                    HirMode::Ghost,
                                    HirHygieneMark::ROOT,
                                    ssp.copy(),
                                );
                                let hs = self.hir.alloc_stmt(HirStmtKind::GhostStmt(aexpr), HirMode::Ghost, ssp);
                                hstmts.push(hs);
                            }
                            StmtKind::Expr { expr: e, has_semi, .. } => {
                                let he = self.lower_expr(*e, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                let hs = self.hir.alloc_stmt(HirStmtKind::Expr { expr: he, has_semi: *has_semi }, mode, ssp);
                                hstmts.push(hs);
                            }
                            StmtKind::GhostBlock(e) | StmtKind::GhostExpr { expr: e, .. } => {
                                let he = self.lower_expr(*e, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                let hs = self.hir.alloc_stmt(HirStmtKind::GhostStmt(he), HirMode::Ghost, ssp);
                                hstmts.push(hs);
                            }
                            StmtKind::Defer(db) => {
                                let hd = self.lower_block_expr(*db, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                let hs = self.hir.alloc_stmt(HirStmtKind::Defer(hd), mode, ssp);
                                hstmts.push(hs);
                            }
                            _ => {}
                        }
                    }
                }
                let htail = match blk.tail {
                    Option::Some(te) => Option::Some(self.lower_expr(te, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                    Option::None => Option::None,
                };
                self.restore_local_names(mark);
                let bty = match htail {
                    Option::Some(t) => self.hir.expr(t).ty,
                    Option::None => self.ty_unit,
                };
                self.hir.alloc_expr(HirExprKind::Block { stmts: hstmts, tail: htail }, bty, mode, HirHygieneMark::ROOT, sp)
            }
        }
    }

    fn lower_clauses(
        &mut self,
        range: IdRange<AstClause>,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) -> Vec<HirClauseId> with Alloc
        decreases limit
    {
        let mut out: Vec<HirClauseId> = Vec::with_capacity(range.len() as usize);
        if limit == 0u32 {
            return out;
        }
        let next = limit - 1u32;
        for i in 0u32..range.len() {
            let cid = range.at(i);
            if let Option::Some(cl) = ast.clauses.get(cid) {
                let kind = HirLowerer::lower_clause_kind(cl.kind);
                let lbl = match cl.label {
                    Option::Some(lsp) => {
                        let ls = self.span_text(lsp);
                        if ls.is_empty() {
                            Option::None
                        } else {
                            let nm = Name::str1(ls.as_str());
                            let hlid = self.hir.alloc_local(
                                nm.clone(),
                                self.ty_prop,
                                HirMode::Ghost,
                                Linearity::Discardable,
                                false,
                                false,
                                false,
                                HirHygieneMark::ROOT,
                                HirLowerer::to_src_span(cl.span),
                            );
                            self.push_local_name(ls, hlid);
                            Option::Some(nm)
                        }
                    }
                    Option::None => Option::None,
                };
                let hexpr = self.lower_expr(cl.expr, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                let hby = match &cl.by_call {
                    Option::Some(cj) => Option::Some(self.lower_call_j(cj, prefix_mod, ast, res_map, types, extern_open, next)),
                    Option::None => Option::None,
                };
                let hc = self.hir.alloc_clause(kind, lbl, hexpr, hby, HirLowerer::to_src_span(cl.span));
                out.push(hc);
            }
        }
        out
    }

    fn eval_ast_const_u64(ast: &AstArena, eid: ExprId, depth: u32) -> u64
        decreases depth
    {
        if depth == 0u32 {
            return 0u64;
        }
        match ast.exprs.get(eid) {
            Option::None => 0u64,
            Option::Some(e) => match &e.kind {
                ExprKind::Lit(LitAst::Int { neg: false, data }) => match data.value_u64 {
                    Option::Some(v) => v,
                    Option::None => 0u64,
                },
                ExprKind::Binary { op, lhs, rhs } => {
                    let a = Self::eval_ast_const_u64(ast, *lhs, depth - 1u32);
                    let b = Self::eval_ast_const_u64(ast, *rhs, depth - 1u32);
                    match op {
                        BinOp::Add => a.wrapping_add(b),
                        BinOp::Sub => a.wrapping_sub(b),
                        BinOp::Mul => a.wrapping_mul(b),
                        _ => 0u64,
                    }
                }
                _ => 0u64,
            },
        }
    }

    fn parse_int_lit_val(neg: bool, lit: IntLitData) -> (i64, bool, bool) {
        let raw = match lit.value_u64 {
            Option::Some(v) => v,
            Option::None => 0u64,
        };
        let signed_val = if neg {
            0i64.wrapping_sub(raw.cast_signed())
        } else {
            raw.cast_signed()
        };
        let suffixed = match lit.suffix {
            IntSuffix::None => false,
            _ => true,
        };
        let unsigned = if neg {
            false
        } else {
            match lit.suffix {
                IntSuffix::I8 | IntSuffix::I16 | IntSuffix::I32 | IntSuffix::I64 | IntSuffix::Isize => false,
                _ => true,
            }
        };
        (signed_val, unsigned, suffixed)
    }

    fn lower_expr(
        &mut self,
        eid: ExprId,
        mode: HirMode,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) -> HirExprId with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.hir.alloc_expr(HirExprKind::Error, self.ty_error, mode, HirHygieneMark::ROOT, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 });
        }
        let next = limit - 1u32;
        match ast.exprs.get(eid) {
            Option::None => self.hir.alloc_expr(HirExprKind::Error, self.ty_error, mode, HirHygieneMark::ROOT, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 }),
            Option::Some(e) => {
                let sp = HirLowerer::to_src_span(e.span);
                let hty = self.expr_hir_ty(eid, types);
                match &e.kind {
                    ExprKind::Lit(LitAst::Int { neg, data: il }) => {
                        let (v, uns, suf) = HirLowerer::parse_int_lit_val(*neg, *il);
                        let ity = match il.suffix {
                            IntSuffix::U8 => self.hir.alloc_int_ty(IntKind::U8),
                            IntSuffix::U16 => self.hir.alloc_int_ty(IntKind::U16),
                            IntSuffix::U32 => self.hir.alloc_int_ty(IntKind::U32),
                            IntSuffix::U64 => self.ty_u64,
                            IntSuffix::Usize => self.ty_usize,
                            IntSuffix::I8 => self.hir.alloc_int_ty(IntKind::I8),
                            IntSuffix::I16 => self.hir.alloc_int_ty(IntKind::I16),
                            IntSuffix::I32 => self.hir.alloc_int_ty(IntKind::I32),
                            IntSuffix::I64 => self.hir.alloc_int_ty(IntKind::I64),
                            IntSuffix::Isize => self.hir.alloc_int_ty(IntKind::Isize),
                            IntSuffix::None => if mode == HirMode::Ghost { self.ty_int } else { hty },
                        };
                        self.hir.alloc_expr(HirExprKind::LitInt { value: v, unsigned: uns, suffixed: suf }, ity, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Lit(LitAst::Bool(b)) => {
                        self.hir.alloc_expr(HirExprKind::LitBool(*b), self.ty_bool, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Lit(LitAst::Char(c)) => {
                        let tc = self.hir.alloc_ty(HirType::Char);
                        self.hir.alloc_expr(HirExprKind::LitChar(*c), tc, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Path(tp) => {
                        let mut skip_local_item_lookup = false;
                        if let Option::Some(res) = res_map.expr_res.get(&eid) {
                            match res {
                                Resolution::Local(lid) => {
                                    if let Option::Some(hl) = self.local_map.get(lid) {
                                        let lty = self.hir.local(*hl).ty;
                                        return self.hir.alloc_expr(HirExprKind::Local(*hl), lty, mode, HirHygieneMark::ROOT, sp);
                                    }
                                }
                                Resolution::Def(dk, did) => {
                                    if *dk == DefKind::Variant {
                                        if let Option::Some((edid, discr)) = self.variant_info.get(did) {
                                            let ed = *edid;
                                            let dc = *discr;
                                            let eiid = self.ensure_enum_hir_item(ed, types);
                                            let ety = self.enum_expr_hir_ty(eiid, hty);
                                            let tag_e = self.hir.alloc_expr(
                                                HirExprKind::LitInt { value: dc as i64, unsigned: true, suffixed: true },
                                                self.ty_u64,
                                                mode,
                                                HirHygieneMark::ROOT,
                                                sp.copy(),
                                            );
                                            let mut efs: Vec<(usize, HirExprId)> = Vec::with_capacity(1usize);
                                            efs.push((dc as usize, tag_e));
                                            return self.hir.alloc_expr(
                                                HirExprKind::StructLit { item: eiid, fields: efs },
                                                ety,
                                                mode,
                                                HirHygieneMark::ROOT,
                                                sp,
                                            );
                                        }
                                    }
                                    if let Option::Some(iid) = self.def_to_item.get(did) {
                                        let item_ty = match self.hir.get_item(*iid) {
                                            Option::Some(it) => match &it.kind {
                                                HirItemKind::Const { ty, .. } => *ty,
                                                _ => hty,
                                            },
                                            Option::None => hty,
                                        };
                                        return self.hir.alloc_expr(HirExprKind::ItemRef { item: *iid, ty_args: Vec::new() }, item_ty, mode, HirHygieneMark::ROOT, sp);
                                    }
                                    match self.lookup_def_info_idx(*did) {
                                        Option::Some(idx) => {
                                            if !self.is_local_file(res_map.defs[idx].span.file) {
                                                skip_local_item_lookup = true;
                                            }
                                        }
                                        Option::None => {
                                            skip_local_item_lookup = true;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        if tp.segs.len() == 1usize {
                            let s = self.seg_text(&tp.segs[0usize]);
                            if let Option::Some(hl) = self.name_locals.get(&s) {
                                let lty = self.hir.local(*hl).ty;
                                return self.hir.alloc_expr(HirExprKind::Local(*hl), lty, mode, HirHygieneMark::ROOT, sp);
                            }
                        }
                        if tp.segs.len() == 2usize {
                            let tnm = self.seg_text(&tp.segs[0usize]);
                            let cnm = self.seg_text(&tp.segs[1usize]);
                            let ts = tnm.as_str();
                            let cs = cnm.as_str();
                            if cs == "MAX" {
                                if ts == "u8" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 255i64, unsigned: true, suffixed: true }, self.hir.alloc_int_ty(IntKind::U8), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "u16" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 65535i64, unsigned: true, suffixed: true }, self.hir.alloc_int_ty(IntKind::U16), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "u32" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 4294967295i64, unsigned: true, suffixed: true }, self.hir.alloc_int_ty(IntKind::U32), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "u64" { return self.hir.alloc_expr(HirExprKind::LitInt { value: -1i64, unsigned: true, suffixed: true }, self.ty_u64, mode, HirHygieneMark::ROOT, sp); }
                                if ts == "usize" { return self.hir.alloc_expr(HirExprKind::LitInt { value: -1i64, unsigned: true, suffixed: true }, self.ty_usize, mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i8" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 127i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I8), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i16" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 32767i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I16), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i32" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 2147483647i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I32), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i64" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 9223372036854775807i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I64), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "isize" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 9223372036854775807i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::Isize), mode, HirHygieneMark::ROOT, sp); }
                            } else if cs == "MIN" {
                                if ts == "u8" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: true }, self.hir.alloc_int_ty(IntKind::U8), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "u16" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: true }, self.hir.alloc_int_ty(IntKind::U16), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "u32" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: true }, self.hir.alloc_int_ty(IntKind::U32), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "u64" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: true }, self.ty_u64, mode, HirHygieneMark::ROOT, sp); }
                                if ts == "usize" { return self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: true }, self.ty_usize, mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i8" { return self.hir.alloc_expr(HirExprKind::LitInt { value: -128i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I8), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i16" { return self.hir.alloc_expr(HirExprKind::LitInt { value: -32768i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I16), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i32" { return self.hir.alloc_expr(HirExprKind::LitInt { value: -2147483648i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I32), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "i64" { return self.hir.alloc_expr(HirExprKind::LitInt { value: -9223372036854775807i64 - 1i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::I64), mode, HirHygieneMark::ROOT, sp); }
                                if ts == "isize" { return self.hir.alloc_expr(HirExprKind::LitInt { value: -9223372036854775807i64 - 1i64, unsigned: false, suffixed: true }, self.hir.alloc_int_ty(IntKind::Isize), mode, HirHygieneMark::ROOT, sp); }
                            }
                        }
                        if skip_local_item_lookup {
                            return self.lower_unresolved_ghost_path(tp, hty, mode, sp);
                        }
                        let (it_opt, _) = self.lookup_path_item(tp, prefix_mod);
                        match it_opt {
                            Option::Some(iid) => {
                                let item_ty = match self.hir.get_item(iid) {
                                    Option::Some(it) => match &it.kind {
                                        HirItemKind::Const { ty, .. } => *ty,
                                        _ => hty,
                                    },
                                    Option::None => hty,
                                };
                                self.hir.alloc_expr(HirExprKind::ItemRef { item: iid, ty_args: Vec::new() }, item_ty, mode, HirHygieneMark::ROOT, sp)
                            }
                            Option::None => self.lower_unresolved_ghost_path(tp, hty, mode, sp),
                        }
                    }
                    ExprKind::Binary { op, lhs, rhs } => {
                        let hl = self.lower_expr(*lhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let hr = self.lower_expr(*rhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        if *op == BinOp::Returns {
                            let is_prop = match &self.hir.expr(hl).kind {
                                HirExprKind::Call { callee, .. } => match self.hir.get_item(*callee) {
                                    Option::Some(cit) => match &cit.kind {
                                        HirItemKind::Fn { row, .. } => {
                                            (row.index() as usize) < self.hir.rows.len()
                                                && self.hir.row(*row).has_div()
                                        }
                                        _ => false,
                                    },
                                    Option::None => false,
                                },
                                _ => false,
                            };
                            let rty = if is_prop { self.ty_prop } else { self.ty_bool };
                            return self.hir.alloc_expr(
                                HirExprKind::Returns { call: hl, expected: hr, is_prop },
                                rty,
                                HirMode::Ghost,
                                HirHygieneMark::ROOT,
                                sp,
                            );
                        }
                        let hop = HirLowerer::lower_binop(*op);
                        let lt = self.hir.expr(hl).ty;
                        let rt = self.hir.expr(hr).ty;
                        let res_ty = match hop {
                            HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le
                            | HirBinOp::Gt | HirBinOp::Ge => self.ty_bool,
                            HirBinOp::And | HirBinOp::Or | HirBinOp::Implies | HirBinOp::Iff => {
                                if lt == self.ty_prop || rt == self.ty_prop {
                                    self.ty_prop
                                } else {
                                    self.ty_bool
                                }
                            }
                            HirBinOp::Shl | HirBinOp::Shr => {
                                if hty != self.ty_error {
                                    hty
                                } else {
                                    lt
                                }
                            }
                            _ => {
                                if lt != self.ty_error {
                                    lt
                                } else if hty != self.ty_error {
                                    hty
                                } else {
                                    rt
                                }
                            }
                        };
                        self.hir.alloc_expr(HirExprKind::Binary { op: hop, lhs: hl, rhs: hr, surf_tag: Option::None }, res_ty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Unary { op, operand } => {
                        let ho = self.lower_expr(*operand, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let hop = match *op {
                            UnOp::Neg => HirUnOp::Neg,
                            UnOp::Not => HirUnOp::Not,
                            UnOp::Deref => HirUnOp::Deref,
                            UnOp::Ref => HirUnOp::Ref,
                            UnOp::RefMut => HirUnOp::MutRef,
                        };
                        let uty = if hty != self.ty_error {
                            hty
                        } else {
                            let ot = self.hir.expr(ho).ty;
                            match op {
                                UnOp::Not => {
                                    if ot == self.ty_prop { self.ty_prop } else if ot == self.ty_bool { self.ty_bool } else { ot }
                                }
                                UnOp::Neg => ot,
                                _ => hty,
                            }
                        };
                        self.hir.alloc_expr(HirExprKind::Unary { op: hop, operand: ho, surf_tag: Option::None }, uty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Index { base, index } => {
                        let hb = self.lower_expr(*base, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let hi = self.lower_expr(*index, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let mut idx_ty = hty;
                        if idx_ty == self.ty_error {
                            let mut cur_bty = self.hir.expr(hb).ty;
                            for _peel in 0u32..4u32 {
                                if (cur_bty.index() as usize) >= self.hir.types.len() { break; }
                                match self.hir.ty(cur_bty) {
                                    HirType::Ref { inner, .. } => { cur_bty = *inner; }
                                    HirType::MutRef(inner) => { cur_bty = *inner; }
                                    _ => { break; }
                                }
                            }
                            let mut inferred_el: Option<HirTyId> = Option::None;
                            if (cur_bty.index() as usize) < self.hir.types.len() {
                                match self.hir.ty(cur_bty) {
                                    HirType::Slice(el) => { inferred_el = Option::Some(*el); }
                                    HirType::Array { elem, .. } => { inferred_el = Option::Some(*elem); }
                                    HirType::Adt { args, .. } => {
                                        if args.len() == 1usize {
                                            inferred_el = Option::Some(args[0usize]);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if inferred_el.is_none() {
                                match &self.hir.expr(hb).kind {
                                    HirExprKind::Local(lid) => {
                                        if let Option::Some(el_ty) = self.local_elem_ty.get(&lid.index()) {
                                            inferred_el = Option::Some(*el_ty);
                                        }
                                    }
                                    HirExprKind::Field { base: fb, field_index, .. } => {
                                        let mut f_bty = self.hir.expr(*fb).ty;
                                        for _p2 in 0u32..4u32 {
                                            if (f_bty.index() as usize) >= self.hir.types.len() { break; }
                                            match self.hir.ty(f_bty) {
                                                HirType::Ref { inner, .. } => { f_bty = *inner; }
                                                HirType::MutRef(inner) => { f_bty = *inner; }
                                                _ => { break; }
                                            }
                                        }
                                        if (f_bty.index() as usize) < self.hir.types.len() {
                                            if let HirType::Adt { item: s_item, .. } = self.hir.ty(f_bty) {
                                                let fk = ((s_item.index() as u64) << 32u32) | (*field_index as u64);
                                                if let Option::Some(el_ty) = self.field_elem_ty.get(&fk) {
                                                    inferred_el = Option::Some(*el_ty);
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if let Option::Some(el_ty) = inferred_el {
                                if el_ty != self.ty_error {
                                    idx_ty = el_ty;
                                }
                            }
                        }
                        self.hir.alloc_expr(HirExprKind::Index { base: hb, index: hi }, idx_ty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Try(inner) => {
                        let hi = self.lower_expr(*inner, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        self.hir.alloc_expr(
                            HirExprKind::TryOp { expr: hi, lower: TryLowerKind::EarlyReturn { residual_ty: self.ty_error } },
                            hty,
                            mode,
                            HirHygieneMark::ROOT,
                            sp,
                        )
                    }
                    ExprKind::Cast { expr: inner, target } => {
                        let hi = self.lower_expr(*inner, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let mut tgt_ty = hty;
                        if target.segs.len() > 0usize {
                            let last = self.path_seg_text(&target.segs[target.segs.len() - 1usize]);
                            let ls = last.as_str();
                            if ls == "Nat" { tgt_ty = self.ty_nat; }
                            else if ls == "Int" { tgt_ty = self.ty_int; }
                            else if ls == "u64" { tgt_ty = self.ty_u64; }
                            else if ls == "usize" { tgt_ty = self.ty_usize; }
                            else if ls == "u8" { tgt_ty = self.hir.alloc_int_ty(IntKind::U8); }
                            else if ls == "u16" { tgt_ty = self.hir.alloc_int_ty(IntKind::U16); }
                            else if ls == "u32" { tgt_ty = self.hir.alloc_int_ty(IntKind::U32); }
                            else if ls == "i8" { tgt_ty = self.hir.alloc_int_ty(IntKind::I8); }
                            else if ls == "i16" { tgt_ty = self.hir.alloc_int_ty(IntKind::I16); }
                            else if ls == "i32" { tgt_ty = self.hir.alloc_int_ty(IntKind::I32); }
                            else if ls == "i64" { tgt_ty = self.hir.alloc_int_ty(IntKind::I64); }
                            else if ls == "isize" { tgt_ty = self.hir.alloc_int_ty(IntKind::Isize); }
                        }
                        self.hir.alloc_expr(HirExprKind::Cast { expr: hi, target: tgt_ty, lossless: true }, tgt_ty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Call { callee, args } => {
                        let mut hargs: Vec<(HirExprId, bool)> = Vec::with_capacity(args.len());
                        for i in 0usize..args.len() {
                            let am = if args[i].is_ghost { HirMode::Ghost } else { mode };
                            let ha = self.lower_expr(args[i].expr, am, prefix_mod, ast, res_map, types, extern_open, next);
                            hargs.push((ha, args[i].is_ghost));
                        }
                        // Check `T::narrow(e)` -> `HirExprKind::Narrow` and resolved local/same-crate calls.
                        if let Option::Some(ce) = ast.exprs.get(*callee) {
                            if let ExprKind::Path(tp) = &ce.kind {
                                if tp.segs.len() == 2usize && hargs.len() == 1usize {
                                    let mname = self.seg_text(&tp.segs[1usize]);
                                    if mname.as_str() == "narrow" || mname.as_str() == "truncate" {
                                        let tname = self.seg_text(&tp.segs[0usize]);
                                        let ts = tname.as_str();
                                        let nty = if ts == "u8" { self.hir.alloc_int_ty(IntKind::U8) }
                                            else if ts == "u16" { self.hir.alloc_int_ty(IntKind::U16) }
                                            else if ts == "u32" { self.hir.alloc_int_ty(IntKind::U32) }
                                            else if ts == "u64" { self.ty_u64 }
                                            else if ts == "i8" { self.hir.alloc_int_ty(IntKind::I8) }
                                            else if ts == "i16" { self.hir.alloc_int_ty(IntKind::I16) }
                                            else if ts == "i32" { self.hir.alloc_int_ty(IntKind::I32) }
                                            else if ts == "i64" { self.hir.alloc_int_ty(IntKind::I64) }
                                            else if ts == "usize" { self.ty_usize }
                                            else if ts == "isize" { self.hir.alloc_int_ty(IntKind::Isize) }
                                            else { hty };
                                        if mname.as_str() == "narrow" {
                                            return self.hir.alloc_expr(HirExprKind::Narrow { expr: hargs[0usize].0, target: nty }, nty, mode, HirHygieneMark::ROOT, sp);
                                        } else {
                                            return self.hir.alloc_expr(HirExprKind::Cast { expr: hargs[0usize].0, target: nty, lossless: false }, nty, mode, HirHygieneMark::ROOT, sp);
                                        }
                                    }
                                }
                                let mut resolved_callee: Option<HirItemId> = Option::None;
                                let mut disallow_fallback = false;
                                let mut is_extern_law = false;
                                if let Option::Some(res) = res_map.expr_res.get(callee) {
                                    match res {
                                        Resolution::Local(_) => {
                                            disallow_fallback = true;
                                        }
                                        Resolution::Def(dk, did) => {
                                            if *dk == DefKind::Variant {
                                                if let Option::Some((edid, discr)) = self.variant_info.get(did) {
                                                    let ed = *edid;
                                                    let dc = *discr;
                                                    let eiid = self.ensure_enum_hir_item(ed, types);
                                                    let ety = self.enum_expr_hir_ty(eiid, hty);
                                                    let tag_e = self.hir.alloc_expr(
                                                        HirExprKind::LitInt { value: dc as i64, unsigned: true, suffixed: true },
                                                        self.ty_u64,
                                                        mode,
                                                        HirHygieneMark::ROOT,
                                                        sp.copy(),
                                                    );
                                                    let mut efs: Vec<(usize, HirExprId)> = Vec::with_capacity(1usize + hargs.len());
                                                    efs.push((dc as usize, tag_e));
                                                    for ai in 0usize..hargs.len() {
                                                        if !hargs[ai].1 {
                                                            efs.push((ai + 1usize, hargs[ai].0));
                                                        }
                                                    }
                                                    return self.hir.alloc_expr(
                                                        HirExprKind::StructLit { item: eiid, fields: efs },
                                                        ety,
                                                        mode,
                                                        HirHygieneMark::ROOT,
                                                        sp,
                                                    );
                                                }
                                            }
                                            if *dk == DefKind::Law {
                                                is_extern_law = true;
                                            } else if let Option::Some(sig) = types.fn_sigs.get(did) {
                                                if sig.is_law {
                                                    is_extern_law = true;
                                                }
                                            }
                                            if let Option::Some(iid) = self.def_to_item.get(did) {
                                                resolved_callee = Option::Some(*iid);
                                            } else {
                                                match self.lookup_def_info_idx(*did) {
                                                    Option::Some(idx) => {
                                                        if !self.is_local_file(res_map.defs[idx].span.file) {
                                                            disallow_fallback = true;
                                                        }
                                                    }
                                                    Option::None => {
                                                        disallow_fallback = true;
                                                    }
                                                }
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                if resolved_callee.is_none() && !disallow_fallback {
                                    let is_local_var = tp.segs.len() == 1usize
                                        && self.name_locals.contains_key(&self.seg_text(&tp.segs[0usize]));
                                    if !is_local_var {
                                        let (it_opt, _) = self.lookup_path_item(tp, prefix_mod);
                                        resolved_callee = it_opt;
                                    }
                                }
                                if let Option::Some(iid) = resolved_callee {
                                    let is_tuple_struct = match self.hir.get_item(iid) {
                                        Option::Some(it) => match &it.kind { HirItemKind::Struct { .. } => true, _ => false },
                                        Option::None => false,
                                    };
                                    if is_tuple_struct {
                                        let mut sfs: Vec<(usize, HirExprId)> = Vec::with_capacity(hargs.len());
                                        for ai in 0usize..hargs.len() { sfs.push((ai, hargs[ai].0)); }
                                        let sty = if hty == self.ty_error { self.hir.alloc_ty(HirType::Adt { item: iid, args: Vec::new() }) } else { hty };
                                        return self.hir.alloc_expr(HirExprKind::StructLit { item: iid, fields: sfs }, sty, mode, HirHygieneMark::ROOT, sp);
                                    }
                                    let call_ty = match self.hir.get_item(iid) {
                                        Option::Some(it) => match &it.kind {
                                            HirItemKind::Law { .. } => self.ty_unit,
                                            HirItemKind::Fn { ret_ty, .. } => {
                                                if hty == self.ty_error { *ret_ty } else { hty }
                                            }
                                            _ => hty,
                                        },
                                        Option::None => hty,
                                    };
                                    let call_ty_args = self.collect_call_ty_args(iid, tp, &hargs, ast);
                                    return self.hir.alloc_expr(
                                        HirExprKind::Call { callee: iid, ty_args: call_ty_args, args: hargs, has_token_index_arg: false },
                                        call_ty,
                                        mode,
                                        HirHygieneMark::ROOT,
                                        sp,
                                    );
                                }
                                if is_extern_law {
                                    let hcallee = self.lower_expr(*callee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                    return self.hir.alloc_expr(
                                        HirExprKind::CallValue { callee_expr: hcallee, args: hargs },
                                        self.ty_unit,
                                        mode,
                                        HirHygieneMark::ROOT,
                                        sp,
                                    );
                                }
                                // Preserve unresolved external path name (e.g. `Vec::filled`, `Vec::new`)
                                // on `CallValue` so Core0 `extern_paths` records the exact callee path.
                                if tp.segs.len() >= 1usize {
                                    let mut full_s = String::new();
                                    for si in 0usize..tp.segs.len() {
                                        if si > 0usize {
                                            full_s.push_str("::");
                                        }
                                        let seg_s = self.seg_text(&tp.segs[si]);
                                        full_s.push_str(seg_s.as_str());
                                    }
                                    let full_nm = Name::str1(full_s.as_str());
                                    let unit_e = self.hir.alloc_expr(HirExprKind::TupleLit(Vec::new()), self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy());
                                    let hcallee = self.hir.alloc_expr(
                                        HirExprKind::Field {
                                            base: unit_e,
                                            field_index: 0usize,
                                            field_name: Option::Some(full_nm),
                                            field_is_ghost: false,
                                        },
                                        self.ty_error,
                                        mode,
                                        HirHygieneMark::ROOT,
                                        sp.copy(),
                                    );
                                    return self.hir.alloc_expr(HirExprKind::CallValue { callee_expr: hcallee, args: hargs }, hty, mode, HirHygieneMark::ROOT, sp);
                                }
                            }
                        }
                        let hcallee = self.lower_expr(*callee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        self.hir.alloc_expr(HirExprKind::CallValue { callee_expr: hcallee, args: hargs }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::MethodCall { receiver, method, args, .. } => {
                        let hrecv = self.lower_expr(*receiver, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let mtext = self.span_text(*method);
                        let mut hargs: Vec<(HirExprId, bool)> = Vec::with_capacity(args.len() + 1usize);
                        hargs.push((hrecv, false));
                        for i in 0usize..args.len() {
                            let am = if args[i].is_ghost { HirMode::Ghost } else { mode };
                            let ha = self.lower_expr(args[i].expr, am, prefix_mod, ast, res_map, types, extern_open, next);
                            hargs.push((ha, args[i].is_ghost));
                        }
                        if let Option::Some(iid) = self.resolve_method_callee(*receiver, hrecv, mtext.as_str(), prefix_mod, ast, res_map, types) {
                            let call_ty = match self.hir.get_item(iid) {
                                Option::Some(it) => match &it.kind {
                                    HirItemKind::Law { .. } => self.ty_unit,
                                    HirItemKind::Fn { ret_ty, .. } => {
                                        if hty == self.ty_error { *ret_ty } else { hty }
                                    }
                                    _ => hty,
                                },
                                Option::None => hty,
                            };
                            self.hir.alloc_expr(
                                HirExprKind::Call { callee: iid, ty_args: Vec::new(), args: hargs, has_token_index_arg: false },
                                call_ty,
                                mode,
                                HirHygieneMark::ROOT,
                                sp,
                            )
                        } else {
                            let fn_nm = if mtext.is_empty() { Name::str1("method") } else { Name::str1(mtext.as_str()) };
                            let fexpr = self.hir.alloc_expr(
                                HirExprKind::Field { base: hrecv, field_index: 0usize, field_name: Option::Some(fn_nm), field_is_ghost: mode == HirMode::Ghost },
                                hty,
                                mode,
                                HirHygieneMark::ROOT,
                                sp.copy(),
                            );
                            self.hir.alloc_expr(HirExprKind::CallValue { callee_expr: fexpr, args: hargs }, hty, mode, HirHygieneMark::ROOT, sp)
                        }
                    }
                    ExprKind::Field { base, member, .. } => {
                        let hb = self.lower_expr(*base, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let ms = self.span_text(*member);
                        let fnm = if ms.is_empty() { Option::None } else { Option::Some(Name::str1(ms.as_str())) };
                        let mut fidx: usize = 0usize;
                        let mut fghost: bool = false;
                        let mut bty = self.hir.expr(hb).ty;
                        if (bty.index() as usize) < self.hir.types.len() {
                            match self.hir.ty(bty) {
                                HirType::Ref { inner, .. } | HirType::MutRef(inner) => { bty = *inner; }
                                _ => {}
                            }
                        }
                        let mut resolved_struct = false;
                        if (bty.index() as usize) < self.hir.types.len() {
                            if let HirType::Adt { .. } = self.hir.ty(bty) { resolved_struct = true; }
                        }
                        if !resolved_struct {
                            // Unwrap 1-2 chained generic method calls (e.g. `v.view().index_at(i).field`)
                            // to recover the single type argument of the underlying container ADT.
                            let mut cur_e = hb;
                            for _hop in 0u32..3u32 {
                                if (cur_e.index() as usize) >= self.hir.exprs.len() { break; }
                                let mut cty = self.hir.expr(cur_e).ty;
                                if (cty.index() as usize) < self.hir.types.len() {
                                    match self.hir.ty(cty) {
                                        HirType::Ref { inner, .. } | HirType::MutRef(inner) => { cty = *inner; }
                                        _ => {}
                                    }
                                }
                                if (cty.index() as usize) < self.hir.types.len() {
                                    if let HirType::Adt { args, .. } = self.hir.ty(cty) {
                                        if args.len() == 1usize {
                                            bty = args[0usize];
                                            resolved_struct = true;
                                            break;
                                        }
                                    }
                                }
                                match &self.hir.expr(cur_e).kind {
                                    HirExprKind::CallValue { args, .. } | HirExprKind::Call { args, .. } => {
                                        if !args.is_empty() { cur_e = args[0usize].0; } else { break; }
                                    }
                                    _ => { break; }
                                }
                            }
                        }
                        let mut found_field = false;
                        if (bty.index() as usize) < self.hir.types.len() {
                            if let HirType::Adt { item, .. } = self.hir.ty(bty) {
                                let sitem = *item;
                                if (sitem.index() as usize) < self.hir.items.len() {
                                    if let HirItemKind::Struct { fields, .. } = &self.hir.item(sitem).kind {
                                        let mut ng_ix: usize = 0usize;
                                        for fi in 0usize..fields.len() {
                                            let fl = self.hir.field(fields[fi]);
                                            let mut matched = false;
                                            if let Option::Some(fln) = &fl.name {
                                                if fln.eq(&Name::str1(ms.as_str())) {
                                                    matched = true;
                                                }
                                            }
                                            if matched {
                                                fidx = ng_ix;
                                                fghost = fl.mode == HirMode::Ghost;
                                                found_field = true;
                                                break;
                                            }
                                            if fl.mode != HirMode::Ghost {
                                                ng_ix += 1usize;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if !found_field && !ms.is_empty() {
                            while self.unique_field_items_scanned < self.hir.items.len()
                                decreases self.hir.items.len() - self.unique_field_items_scanned
                            {
                                let si = self.unique_field_items_scanned;
                                self.unique_field_items_scanned += 1usize;
                                let mut sfields: Vec<(String, usize, bool)> = Vec::new();
                                if let HirItemKind::Struct { fields, .. } = &self.hir.items[si].kind {
                                    let mut ng_ix: usize = 0usize;
                                    for fi in 0usize..fields.len() {
                                        let fl = self.hir.field(fields[fi]);
                                        if let Option::Some(fln) = &fl.name {
                                            let comps = fln.components();
                                            if comps.len() == 1usize {
                                                if let NameComponent::Str(seg) = &comps[0usize] {
                                                    sfields.push((seg.clone(), ng_ix, fl.mode == HirMode::Ghost));
                                                }
                                            }
                                        }
                                        if fl.mode != HirMode::Ghost { ng_ix += 1usize; }
                                    }
                                }
                                for sfi in 0usize..sfields.len() {
                                    let (fk, ix, is_g) = (&sfields[sfi].0, sfields[sfi].1, sfields[sfi].2);
                                    let cur_a = match self.unique_any_fields.get(fk) {
                                        Option::Some((c, _, _)) => *c,
                                        Option::None => 0u32,
                                    };
                                    if cur_a < 2u32 {
                                        let _ = self.unique_any_fields.insert(fk.clone(), (cur_a + 1u32, ix, is_g));
                                    }
                                    if !is_g {
                                        let cur_e = match self.unique_exec_fields.get(fk) {
                                            Option::Some((c, _)) => *c,
                                            Option::None => 0u32,
                                        };
                                        if cur_e < 2u32 {
                                            let _ = self.unique_exec_fields.insert(fk.clone(), (cur_e + 1u32, ix));
                                        }
                                    }
                                }
                            }
                            if mode == HirMode::Ghost {
                                if let Option::Some((c, ix, is_g)) = self.unique_any_fields.get(&ms) {
                                    if *c == 1u32 {
                                        fidx = *ix;
                                        fghost = *is_g;
                                    }
                                }
                            } else if let Option::Some((c, ix)) = self.unique_exec_fields.get(&ms) {
                                if *c == 1u32 {
                                    fidx = *ix;
                                    fghost = false;
                                }
                            }
                        }
                        self.hir.alloc_expr(HirExprKind::Field { base: hb, field_index: fidx, field_name: fnm, field_is_ghost: fghost }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::TupleIndex { base, index, .. } => {
                        let hb = self.lower_expr(*base, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        self.hir.alloc_expr(HirExprKind::Field { base: hb, field_index: *index as usize, field_name: Option::None, field_is_ghost: false }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Tuple(elems) => {
                        let mut es: Vec<HirExprId> = Vec::with_capacity(elems.len());
                        for i in 0usize..elems.len() {
                            if elems[i].is_ghost && mode == HirMode::Exec {
                                let inner = self.lower_expr(elems[i].expr, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                let inner_ty = self.hir.expr(inner).ty;
                                let gsp = HirLowerer::to_src_span(elems[i].span);
                                es.push(self.hir.alloc_expr(HirExprKind::GhostBlock(inner), inner_ty, HirMode::Exec, HirHygieneMark::ROOT, gsp));
                            } else {
                                let em = if elems[i].is_ghost { HirMode::Ghost } else { mode };
                                es.push(self.lower_expr(elems[i].expr, em, prefix_mod, ast, res_map, types, extern_open, next));
                            }
                        }
                        self.hir.alloc_expr(HirExprKind::TupleLit(es), hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Array(elems) => {
                        let mut es: Vec<HirExprId> = Vec::with_capacity(elems.len());
                        for i in 0usize..elems.len() {
                            es.push(self.lower_expr(elems[i], mode, prefix_mod, ast, res_map, types, extern_open, next));
                        }
                        self.hir.alloc_expr(HirExprKind::ArrayLit(es), hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Repeat { elem, count } => {
                        let he = self.lower_expr(*elem, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let n = Self::eval_ast_const_u64(ast, *count, 8u32);
                        let elem_hty = if (he.index() as usize) < self.hir.exprs.len() {
                            self.hir.expr(he).ty
                        } else {
                            self.ty_u64
                        };
                        let arr_hty = self.hir.alloc_ty(HirType::Array { elem: elem_hty, len: n });
                        self.hir.alloc_expr(HirExprKind::Repeat { elem: he, count: n }, arr_hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::StructLit { path, fields, base } => {
                        if let Option::Some(Resolution::Def(DefKind::Variant, vdid)) = res_map.expr_res.get(&eid) {
                            if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                                let ed = *edid;
                                let dc = *discr;
                                let eiid = self.ensure_enum_hir_item(ed, types);
                                let mut vfield_ids: Vec<HirFieldId> = Vec::new();
                                if (eiid.index() as usize) < self.hir.items.len() {
                                    if let HirItemKind::Enum { variants, .. } = &self.hir.item(eiid).kind {
                                        if (dc as usize) < variants.len() {
                                            let vid = variants[dc as usize];
                                            if (vid.index() as usize) < self.hir.variants.len() {
                                                vfield_ids = self.hir.variant(vid).fields.clone();
                                            }
                                        }
                                    }
                                }
                                let n_decl = if vfield_ids.len() > fields.len() { vfield_ids.len() } else { fields.len() };
                                let zero_e = self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: false }, self.ty_u64, mode, HirHygieneMark::ROOT, sp.copy());
                                let mut ordered_es: Vec<HirExprId> = Vec::with_capacity(n_decl);
                                for _ in 0usize..n_decl { ordered_es.push(zero_e); }
                                for fi in 0usize..fields.len() {
                                    if let FieldInitAst::Field { is_ghost, name, value, span: fsp, .. } = &fields[fi] {
                                        let fsrc = HirLowerer::to_src_span(*fsp);
                                        let mut slot = fi;
                                        for vi in 0usize..vfield_ids.len() {
                                            if self.field_matches_span(vfield_ids[vi], *name) {
                                                slot = vi;
                                                break;
                                            }
                                        }
                                        let fexpr = match value {
                                            Option::Some(ve) => {
                                                if *is_ghost && mode == HirMode::Exec {
                                                    let inner = self.lower_expr(*ve, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                                    let inner_ty = self.hir.expr(inner).ty;
                                                    self.hir.alloc_expr(HirExprKind::GhostBlock(inner), inner_ty, HirMode::Exec, HirHygieneMark::ROOT, fsrc)
                                                } else {
                                                    let fm = if *is_ghost { HirMode::Ghost } else { mode };
                                                    self.lower_expr(*ve, fm, prefix_mod, ast, res_map, types, extern_open, next)
                                                }
                                            }
                                            Option::None => {
                                                let ns = self.span_text(*name);
                                                let fm = if *is_ghost { HirMode::Ghost } else { mode };
                                                let inner = match self.name_locals.get(&ns) {
                                                    Option::Some(hl) => {
                                                        let lty = self.hir.local(*hl).ty;
                                                        self.hir.alloc_expr(HirExprKind::Local(*hl), lty, fm, HirHygieneMark::ROOT, fsrc.copy())
                                                    }
                                                    Option::None => zero_e,
                                                };
                                                if *is_ghost && mode == HirMode::Exec {
                                                    let inner_ty = self.hir.expr(inner).ty;
                                                    self.hir.alloc_expr(HirExprKind::GhostBlock(inner), inner_ty, HirMode::Exec, HirHygieneMark::ROOT, fsrc)
                                                } else {
                                                    inner
                                                }
                                            }
                                        };
                                        if slot < ordered_es.len() {
                                            ordered_es.update(slot, |x| *x = fexpr);
                                        }
                                    }
                                }
                                let tag_e = self.hir.alloc_expr(
                                    HirExprKind::LitInt { value: dc as i64, unsigned: true, suffixed: true },
                                    self.ty_u64,
                                    mode,
                                    HirHygieneMark::ROOT,
                                    sp.copy(),
                                );
                                let mut efs: Vec<(usize, HirExprId)> = Vec::with_capacity(1usize + ordered_es.len());
                                efs.push((dc as usize, tag_e));
                                for oi in 0usize..ordered_es.len() {
                                    efs.push((oi + 1usize, ordered_es[oi]));
                                }
                                let ety = self.enum_expr_hir_ty(eiid, hty);
                                return self.hir.alloc_expr(
                                    HirExprKind::StructLit { item: eiid, fields: efs },
                                    ety,
                                    mode,
                                    HirHygieneMark::ROOT,
                                    sp,
                                );
                            }
                        }
                        let (it_opt, _) = self.lookup_path_item(path, prefix_mod);
                        let mut sitem = match it_opt {
                            Option::Some(iid) => iid,
                            Option::None => HirItemId(0u32),
                        };
                        let has_local_struct = if it_opt.is_some()
                            && (sitem.index() as usize) < self.hir.items.len()
                        {
                            match &self.hir.item(sitem).kind {
                                HirItemKind::Struct { .. } => true,
                                _ => false,
                            }
                        } else {
                            false
                        };
                        let mut stub_fields: Vec<HirFieldId> = if !has_local_struct {
                            Vec::with_capacity(fields.len())
                        } else {
                            Vec::new()
                        };
                        let mut hfields: Vec<(usize, HirExprId)> = Vec::with_capacity(fields.len());
                        for fi in 0usize..fields.len() {
                            if let FieldInitAst::Field { is_ghost, name, value, span: fsp, .. } = &fields[fi] {
                                let fsrc = HirLowerer::to_src_span(*fsp);
                                let mut decl_idx = fi;
                                if has_local_struct {
                                    if name.lo < name.hi {
                                        if let HirItemKind::Struct { fields: sfields, .. } = &self.hir.item(sitem).kind {
                                            if fi < sfields.len() && self.field_matches_span(sfields[fi], *name) {
                                                decl_idx = fi;
                                            } else {
                                                for sfi in 0usize..sfields.len() {
                                                    if sfi != fi && self.field_matches_span(sfields[sfi], *name) {
                                                        decl_idx = sfi;
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                } else {
                                    let fn_txt = self.span_text(*name);
                                    let fnm_opt = if fn_txt.is_empty() {
                                        Option::None
                                    } else {
                                        Option::Some(Name::str1(fn_txt.as_str()))
                                    };
                                    let sf_idx = stub_fields.len();
                                    let fmode = if *is_ghost { HirMode::Ghost } else { mode };
                                    let sfid = self.hir.alloc_field(
                                        fnm_opt,
                                        sf_idx,
                                        self.ty_error,
                                        Visibility::Pub,
                                        fmode,
                                        Linearity::Discardable,
                                        fsrc.copy(),
                                    );
                                    stub_fields.push(sfid);
                                    decl_idx = sf_idx;
                                }
                                let fexpr = match value {
                                    Option::Some(ve) => {
                                        if *is_ghost && mode == HirMode::Exec {
                                            let inner = self.lower_expr(*ve, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                            let inner_ty = self.hir.expr(inner).ty;
                                            self.hir.alloc_expr(HirExprKind::GhostBlock(inner), inner_ty, HirMode::Exec, HirHygieneMark::ROOT, fsrc)
                                        } else {
                                            let fm = if *is_ghost { HirMode::Ghost } else { mode };
                                            self.lower_expr(*ve, fm, prefix_mod, ast, res_map, types, extern_open, next)
                                        }
                                    }
                                    Option::None => {
                                        let ns = self.span_text(*name);
                                        let fm = if *is_ghost { HirMode::Ghost } else { mode };
                                        let inner = match self.name_locals.get(&ns) {
                                            Option::Some(hl) => {
                                                let lty = self.hir.local(*hl).ty;
                                                self.hir.alloc_expr(HirExprKind::Local(*hl), lty, fm, HirHygieneMark::ROOT, fsrc.copy())
                                            }
                                            Option::None => self.hir.alloc_expr(HirExprKind::LitBool(true), self.ty_error, fm, HirHygieneMark::ROOT, fsrc.copy()),
                                        };
                                        if *is_ghost && mode == HirMode::Exec {
                                            let inner_ty = self.hir.expr(inner).ty;
                                            self.hir.alloc_expr(HirExprKind::GhostBlock(inner), inner_ty, HirMode::Exec, HirHygieneMark::ROOT, fsrc)
                                        } else {
                                            inner
                                        }
                                    }
                                };
                                hfields.push((decl_idx, fexpr));
                            }
                        }
                        if !has_local_struct && stub_fields.len() > 0usize {
                            sitem = self.hir.alloc_item(
                                HirModId(u32::MAX),
                                Name::str1("ext_struct"),
                                Visibility::Pub,
                                Vec::new(),
                                Vec::new(),
                                HirItemKind::Struct {
                                    fields: stub_fields,
                                    invariants: Vec::new(),
                                    is_ghost: mode == HirMode::Ghost,
                                    is_linear: false,
                                    all_fields_private: false,
                                },
                                HirHygieneMark::ROOT,
                                sp.copy(),
                            );
                        }
                        if let Option::Some(be) = base {
                            let hbase = self.lower_expr(*be, mode, prefix_mod, ast, res_map, types, extern_open, next);
                            if has_local_struct {
                                let mut sfields_copy: Vec<HirFieldId> = Vec::new();
                                if let HirItemKind::Struct { fields: sfields, .. } = &self.hir.item(sitem).kind {
                                    for sfi in 0usize..sfields.len() { sfields_copy.push(sfields[sfi]); }
                                }
                                let mut full_fields: Vec<(usize, HirExprId)> = Vec::with_capacity(sfields_copy.len());
                                for sfi in 0usize..sfields_copy.len() {
                                    let mut found: Option<HirExprId> = Option::None;
                                    for hi in 0usize..hfields.len() {
                                        if hfields[hi].0 == sfi { found = Option::Some(hfields[hi].1); break; }
                                    }
                                    match found {
                                        Option::Some(fe) => full_fields.push((sfi, fe)),
                                        Option::None => {
                                            let fid = sfields_copy[sfi];
                                            let fty = self.hir.field(fid).ty;
                                            let fname = match &self.hir.field(fid).name {
                                                Option::Some(n) => Option::Some(n.clone()),
                                                Option::None => Option::None,
                                            };
                                            let fis_ghost = self.hir.field(fid).mode == HirMode::Ghost;
                                            let fmode = if fis_ghost { HirMode::Ghost } else { mode };
                                            let fproj0 = self.hir.alloc_expr(
                                                HirExprKind::Field { base: hbase, field_index: sfi, field_name: fname, field_is_ghost: fis_ghost },
                                                fty,
                                                fmode,
                                                HirHygieneMark::ROOT,
                                                sp.copy(),
                                            );
                                            let fproj = if fis_ghost && mode == HirMode::Exec {
                                                self.hir.alloc_expr(HirExprKind::GhostBlock(fproj0), fty, HirMode::Exec, HirHygieneMark::ROOT, sp.copy())
                                            } else {
                                                fproj0
                                            };
                                            full_fields.push((sfi, fproj));
                                        }
                                    }
                                }
                                hfields = full_fields;
                            } else {
                                hfields.push((fields.len(), hbase));
                            }
                        }
                        self.hir.alloc_expr(HirExprKind::StructLit { item: sitem, fields: hfields }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Block(bid) => self.lower_block_expr(*bid, mode, prefix_mod, ast, res_map, types, extern_open, next),
                    ExprKind::CondLet { pat, scrutinee } => {
                        let hs = self.lower_expr(*scrutinee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let hp = self.lower_pat(*pat, mode, self.hir.expr(hs).ty, ast, res_map, types, next);
                        let ht = self.hir.alloc_expr(HirExprKind::LitBool(true), self.ty_bool, mode, HirHygieneMark::ROOT, sp.copy());
                        let hw = self.hir.alloc_pat(HirPatKind::Wild, self.hir.expr(hs).ty, mode, sp.copy());
                        let hf = self.hir.alloc_expr(HirExprKind::LitBool(false), self.ty_bool, mode, HirHygieneMark::ROOT, sp.copy());
                        let mut harms: Vec<HirMatchArm> = Vec::with_capacity(2usize);
                        harms.push(HirMatchArm { pat: hp, guard: Option::None, body: ht, span: sp.copy() });
                        harms.push(HirMatchArm { pat: hw, guard: Option::None, body: hf, span: sp.copy() });
                        self.hir.alloc_expr(HirExprKind::Match { scrutinee: hs, arms: harms }, self.ty_bool, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::If { cond, then_block, else_expr } => {
                        let cond_node_opt = ast.exprs.get(*cond);
                        let mut handled_let = false;
                        let mut out_eid = HirExprId(0u32);
                        if let Option::Some(cn) = cond_node_opt {
                            match &cn.kind {
                                ExprKind::CondLet { pat, scrutinee } => {
                                    let hs = self.lower_expr(*scrutinee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                    let mark = self.local_undo.len();
                                    let hp = self.lower_pat(*pat, mode, self.hir.expr(hs).ty, ast, res_map, types, next);
                                    let ht = self.lower_block_expr(*then_block, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                    self.restore_local_names(mark);
                                    let he = match else_expr {
                                        Option::Some(ee) => self.lower_expr(*ee, mode, prefix_mod, ast, res_map, types, extern_open, next),
                                        Option::None => self.hir.alloc_expr(HirExprKind::TupleLit(Vec::new()), self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy()),
                                    };
                                    let hw = self.hir.alloc_pat(HirPatKind::Wild, self.hir.expr(hs).ty, mode, sp.copy());
                                    let mut harms: Vec<HirMatchArm> = Vec::with_capacity(2usize);
                                    harms.push(HirMatchArm { pat: hp, guard: Option::None, body: ht, span: sp.copy() });
                                    harms.push(HirMatchArm { pat: hw, guard: Option::None, body: he, span: sp.copy() });
                                    out_eid = self.hir.alloc_expr(HirExprKind::Match { scrutinee: hs, arms: harms }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                                    handled_let = true;
                                }
                                ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
                                    let rhs_is_cl = match ast.exprs.get(*rhs) {
                                        Option::Some(rn) => match &rn.kind { ExprKind::CondLet { .. } => true, _ => false },
                                        Option::None => false,
                                    };
                                    let lhs_is_cl = match ast.exprs.get(*lhs) {
                                        Option::Some(ln) => match &ln.kind { ExprKind::CondLet { .. } => true, _ => false },
                                        Option::None => false,
                                    };
                                    if rhs_is_cl && !lhs_is_cl {
                                        if let Option::Some(rn) = ast.exprs.get(*rhs) {
                                            if let ExprKind::CondLet { pat, scrutinee } = &rn.kind {
                                                let hl = self.lower_expr(*lhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                                let hs = self.lower_expr(*scrutinee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                                let mark = self.local_undo.len();
                                                let hp = self.lower_pat(*pat, mode, self.hir.expr(hs).ty, ast, res_map, types, next);
                                                let ht = self.lower_block_expr(*then_block, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                                self.restore_local_names(mark);
                                                let he_inner = match else_expr {
                                                    Option::Some(ee) => self.lower_expr(*ee, mode, prefix_mod, ast, res_map, types, extern_open, next),
                                                    Option::None => self.hir.alloc_expr(HirExprKind::TupleLit(Vec::new()), self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy()),
                                                };
                                                let he_outer = match else_expr {
                                                    Option::Some(ee) => Option::Some(self.lower_expr(*ee, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                                                    Option::None => Option::None,
                                                };
                                                let hw = self.hir.alloc_pat(HirPatKind::Wild, self.hir.expr(hs).ty, mode, sp.copy());
                                                let mut harms: Vec<HirMatchArm> = Vec::with_capacity(2usize);
                                                harms.push(HirMatchArm { pat: hp, guard: Option::None, body: ht, span: sp.copy() });
                                                harms.push(HirMatchArm { pat: hw, guard: Option::None, body: he_inner, span: sp.copy() });
                                                let inner_m = self.hir.alloc_expr(HirExprKind::Match { scrutinee: hs, arms: harms }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                                                out_eid = self.hir.alloc_expr(HirExprKind::If { cond: hl, then_branch: inner_m, else_branch: he_outer }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                                                handled_let = true;
                                            }
                                        }
                                    } else if lhs_is_cl && !rhs_is_cl {
                                        if let Option::Some(ln) = ast.exprs.get(*lhs) {
                                            if let ExprKind::CondLet { pat, scrutinee } = &ln.kind {
                                                let hs = self.lower_expr(*scrutinee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                                let mark = self.local_undo.len();
                                                let hp = self.lower_pat(*pat, mode, self.hir.expr(hs).ty, ast, res_map, types, next);
                                                let hr = self.lower_expr(*rhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                                let ht = self.lower_block_expr(*then_block, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                                self.restore_local_names(mark);
                                                let he_inner = match else_expr {
                                                    Option::Some(ee) => Option::Some(self.lower_expr(*ee, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                                                    Option::None => Option::None,
                                                };
                                                let he_outer = match else_expr {
                                                    Option::Some(ee) => self.lower_expr(*ee, mode, prefix_mod, ast, res_map, types, extern_open, next),
                                                    Option::None => self.hir.alloc_expr(HirExprKind::TupleLit(Vec::new()), self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy()),
                                                };
                                                let inner_if = self.hir.alloc_expr(HirExprKind::If { cond: hr, then_branch: ht, else_branch: he_inner }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                                                let hw = self.hir.alloc_pat(HirPatKind::Wild, self.hir.expr(hs).ty, mode, sp.copy());
                                                let mut harms: Vec<HirMatchArm> = Vec::with_capacity(2usize);
                                                harms.push(HirMatchArm { pat: hp, guard: Option::None, body: inner_if, span: sp.copy() });
                                                harms.push(HirMatchArm { pat: hw, guard: Option::None, body: he_outer, span: sp.copy() });
                                                out_eid = self.hir.alloc_expr(HirExprKind::Match { scrutinee: hs, arms: harms }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                                                handled_let = true;
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        if handled_let {
                            out_eid
                        } else {
                            let mark = self.local_undo.len();
                            let hc = self.lower_expr(*cond, mode, prefix_mod, ast, res_map, types, extern_open, next);
                            let ht = self.lower_block_expr(*then_block, mode, prefix_mod, ast, res_map, types, extern_open, next);
                            self.restore_local_names(mark);
                            let he = match else_expr {
                                Option::Some(ee) => Option::Some(self.lower_expr(*ee, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                                Option::None => Option::None,
                            };
                            self.hir.alloc_expr(HirExprKind::If { cond: hc, then_branch: ht, else_branch: he }, hty, mode, HirHygieneMark::ROOT, sp)
                        }
                    }
                    ExprKind::Labeled { label, body } => {
                        let lbl_s = self.span_text(*label);
                        let lbl_nm = if lbl_s.is_empty() { Option::None } else { Option::Some(Name::str1(lbl_s.as_str())) };
                        let inner = self.lower_expr(*body, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        if let Option::Some(nm) = lbl_nm {
                            let idx = inner.index() as usize;
                            if idx < self.hir.exprs.len() {
                                self.hir.exprs.update(idx, |ex| {
                                    match &mut ex.kind {
                                        HirExprKind::While { label: l, .. }
                                        | HirExprKind::For { label: l, .. }
                                        | HirExprKind::Loop { label: l, .. } => {
                                            *l = Option::Some(nm.clone());
                                        }
                                        _ => {}
                                    }
                                });
                            }
                        }
                        inner
                    }
                    ExprKind::Loop { clauses, body } => {
                        let lid = HirLoopId(self.next_loop_id);
                        self.next_loop_id += 1u32;
                        let mark = self.local_undo.len();
                        let hcls = self.lower_clauses(*clauses, prefix_mod, ast, res_map, types, extern_open, next);
                        let mut invs: Vec<HirClauseId> = Vec::new();
                        let mut dec: Option<HirClauseId> = Option::None;
                        for ci in 0usize..hcls.len() {
                            if self.hir.clause(hcls[ci]).kind == HirClauseKind::Decreases {
                                dec = Option::Some(hcls[ci]);
                            } else {
                                invs.push(hcls[ci]);
                            }
                        }
                        let hb = self.lower_block_expr(*body, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        self.restore_local_names(mark);
                        self.hir.alloc_expr(HirExprKind::Loop { loop_id: lid, label: Option::None, invariants: invs, decreases: dec, body: hb }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::While { cond, clauses, body } => {
                        let lid = HirLoopId(self.next_loop_id);
                        self.next_loop_id += 1u32;
                        let mark = self.local_undo.len();
                        let hc = self.lower_expr(*cond, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let hcls = self.lower_clauses(*clauses, prefix_mod, ast, res_map, types, extern_open, next);
                        let mut invs: Vec<HirClauseId> = Vec::new();
                        let mut dec: Option<HirClauseId> = Option::None;
                        for ci in 0usize..hcls.len() {
                            if self.hir.clause(hcls[ci]).kind == HirClauseKind::Decreases {
                                dec = Option::Some(hcls[ci]);
                            } else {
                                invs.push(hcls[ci]);
                            }
                        }
                        let hb = self.lower_block_expr(*body, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        self.restore_local_names(mark);
                        self.hir.alloc_expr(HirExprKind::While { loop_id: lid, label: Option::None, cond: hc, invariants: invs, decreases: dec, body: hb }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::For { pat, iter_expr, clauses, body, .. } => {
                        let lid = HirLoopId(self.next_loop_id);
                        self.next_loop_id += 1u32;
                        let hiter = self.lower_expr(*iter_expr, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let mark = self.local_undo.len();
                        let hpat = self.lower_pat(*pat, mode, self.ty_usize, ast, res_map, types, next);
                        let hcls = self.lower_clauses(*clauses, prefix_mod, ast, res_map, types, extern_open, next);
                        let mut invs: Vec<HirClauseId> = Vec::new();
                        let mut dec: Option<HirClauseId> = Option::None;
                        for ci in 0usize..hcls.len() {
                            if self.hir.clause(hcls[ci]).kind == HirClauseKind::Decreases {
                                dec = Option::Some(hcls[ci]);
                            } else {
                                invs.push(hcls[ci]);
                            }
                        }
                        let hb = self.lower_block_expr(*body, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        self.restore_local_names(mark);
                        self.hir.alloc_expr(HirExprKind::For { loop_id: lid, label: Option::None, pat: hpat, iter_expr: hiter, invariants: invs, decreases: dec, body: hb }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Match { scrutinee, arms } => {
                        let hs = self.lower_expr(*scrutinee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let mut harms: Vec<HirMatchArm> = Vec::with_capacity(arms.len() as usize);
                        for ai in 0u32..arms.len() {
                            if let Option::Some(crate::parse::MatchArm::Arm { pat, guard, body, span: asp, .. }) = ast.arms.get(arms.at(ai)) {
                                let mark = self.local_undo.len();
                                let hp = self.lower_pat(*pat, mode, self.hir.expr(hs).ty, ast, res_map, types, next);
                                let hguard = match guard {
                                    Option::Some(ge) => Option::Some(self.lower_expr(*ge, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                                    Option::None => Option::None,
                                };
                                let hbody = match body {
                                    crate::parse::ArmBody::Expr(ae) => self.lower_expr(*ae, mode, prefix_mod, ast, res_map, types, extern_open, next),
                                    crate::parse::ArmBody::Assign { lhs, op, rhs } => {
                                        let hl = self.lower_expr(*lhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                        let hr = self.lower_expr(*rhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                        self.hir.alloc_expr(HirExprKind::Assign { lhs: hl, rhs: hr, compound: HirLowerer::lower_assign_op(*op) }, self.ty_unit, mode, HirHygieneMark::ROOT, HirLowerer::to_src_span(*asp))
                                    }
                                };
                                self.restore_local_names(mark);
                                harms.push(HirMatchArm { pat: hp, guard: hguard, body: hbody, span: HirLowerer::to_src_span(*asp) });
                            }
                        }
                        self.hir.alloc_expr(HirExprKind::Match { scrutinee: hs, arms: harms }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Closure { is_move, params, body } => {
                        let mark = self.local_undo.len();
                        let mut cparams: Vec<HirLocalId> = Vec::with_capacity(params.len());
                        for pi in 0usize..params.len() {
                            let cp = &params[pi];
                            let pmode = if cp.is_ghost { HirMode::Ghost } else { mode };
                            let pty = match cp.ty {
                                Option::Some(tid) => self.lower_type_from_ast(tid, ast, 12u32),
                                Option::None => self.ty_error,
                            };
                            let hpat = self.lower_pat(cp.pat, pmode, pty, ast, res_map, types, next);
                            if let HirPatKind::Binding { local, .. } = &self.hir.pat(hpat).kind {
                                cparams.push(*local);
                            }
                        }
                        let mut written_ret: Option<HirTyId> = Option::None;
                        let mut hrow = HirRowId::EMPTY;
                        let mut hclauses: Vec<HirClauseId> = Vec::new();
                        let hroot = match body {
                            ClosureBody::TypedBlock { ret, row, clauses, body: bid } => {
                                let rty = self.lower_ret_ty_from_ast(&Option::Some(match ret {
                                    RetTypeAst::Unnamed(tid) => RetTypeAst::Unnamed(*tid),
                                    RetTypeAst::Named(ps, rsp) => {
                                        let mut cp_ps: Vec<crate::parse::ResultNameAst> = Vec::with_capacity(ps.len());
                                        for ri in 0usize..ps.len() {
                                            cp_ps.push(ps[ri]);
                                        }
                                        RetTypeAst::Named(cp_ps, *rsp)
                                    }
                                }), ast);
                                written_ret = Option::Some(rty);
                                hrow = self.lower_row(row, prefix_mod);
                                hclauses = self.lower_clauses(*clauses, prefix_mod, ast, res_map, types, extern_open, next);
                                self.lower_block_expr(*bid, mode, prefix_mod, ast, res_map, types, extern_open, next)
                            }
                            ClosureBody::Expr(ce) => self.lower_expr(*ce, mode, prefix_mod, ast, res_map, types, extern_open, next),
                            ClosureBody::Assign { lhs, op, rhs } => {
                                let hl = self.lower_expr(*lhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                let hr = self.lower_expr(*rhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                self.hir.alloc_expr(HirExprKind::Assign { lhs: hl, rhs: hr, compound: HirLowerer::lower_assign_op(*op) }, self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy())
                            }
                        };
                        self.restore_local_names(mark);
                        let bid = self.hir.alloc_body(HirItemId(0u32), cparams, hroot, mode, sp.copy());
                        self.hir.alloc_expr(
                            HirExprKind::Closure { body: bid, is_move: *is_move, written_ret, row: hrow, clauses: hclauses },
                            hty,
                            mode,
                            HirHygieneMark::ROOT,
                            sp,
                        )
                    }
                    ExprKind::Return(opt) => {
                        let hv = match opt {
                            Option::Some(v) => Option::Some(self.lower_expr(*v, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                            Option::None => Option::None,
                        };
                        self.hir.alloc_expr(HirExprKind::Return { value: hv }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Break { value, .. } => {
                        let hv = match value {
                            Option::Some(v) => Option::Some(self.lower_expr(*v, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                            Option::None => Option::None,
                        };
                        self.hir.alloc_expr(HirExprKind::Break { target: Option::None, value: hv }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Continue { .. } => {
                        self.hir.alloc_expr(HirExprKind::Continue { target: Option::None }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Resume(opt) => {
                        let hv = match opt {
                            Option::Some(v) => Option::Some(self.lower_expr(*v, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                            Option::None => Option::None,
                        };
                        self.hir.alloc_expr(HirExprKind::Resume { value: hv }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Range { lo, hi, inclusive } => {
                        let hlo = match lo {
                            Option::Some(le) => Option::Some(self.lower_expr(*le, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                            Option::None => Option::None,
                        };
                        let hhi = match hi {
                            Option::Some(he) => Option::Some(self.lower_expr(*he, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                            Option::None => Option::None,
                        };
                        let dummy_base = self.hir.alloc_expr(HirExprKind::LitBool(true), self.ty_error, mode, HirHygieneMark::ROOT, sp.copy());
                        self.hir.alloc_expr(HirExprKind::Slice { base: dummy_base, lo: hlo, hi: hhi, inclusive: *inclusive }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Quant { is_forall, binders, body } => {
                        let mark = self.local_undo.len();
                        let mut hbinders: Vec<HirQuantBinder> = Vec::new();
                        let mut all_bounded = true;
                        for bi in 0usize..binders.len() {
                            match &binders[bi] {
                                QuantBinder::Bounded { pat, domain, .. } => {
                                    let is_finite = match ast.exprs.get(*domain) {
                                        Option::Some(de) => match &de.kind {
                                            ExprKind::Range { hi: Option::None, .. } => false,
                                            _ => true,
                                        },
                                        Option::None => true,
                                    };
                                    let hd = self.lower_expr(*domain, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                    let hp = self.lower_pat(*pat, mode, self.ty_usize, ast, res_map, types, next);
                                    hbinders.push(HirQuantBinder::Bounded { pat: hp, domain: hd, domain_is_finite: is_finite });
                                }
                                QuantBinder::Typed { pat, ty, .. } => {
                                    all_bounded = false;
                                    let bty = self.lower_type_from_ast(*ty, ast, 12u32);
                                    let hp = self.lower_pat(*pat, HirMode::Ghost, bty, ast, res_map, types, next);
                                    hbinders.push(HirQuantBinder::Typed { pat: hp, ty: bty });
                                }
                            }
                        }
                        let qmode = if all_bounded { mode } else { HirMode::Ghost };
                        let hb = self.lower_block_expr(*body, qmode, prefix_mod, ast, res_map, types, extern_open, next);
                        self.restore_local_names(mark);
                        let qty = if all_bounded && self.hir.expr(hb).ty != self.ty_prop {
                            self.ty_bool
                        } else {
                            self.ty_prop
                        };
                        self.hir.alloc_expr(HirExprKind::Quant { is_forall: *is_forall, binders: hbinders, body: hb, is_bounded: all_bounded }, qty, qmode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::ByExpr(cj) => {
                        let step = self.lower_call_j(cj, prefix_mod, ast, res_map, types, extern_open, next);
                        self.hir.alloc_expr(HirExprKind::ByExpr(step), self.ty_unit, HirMode::Ghost, HirHygieneMark::ROOT, sp)
                    }
                    _ => self.hir.alloc_expr(HirExprKind::LitBool(true), hty, mode, HirHygieneMark::ROOT, sp),
                }
            }
        }
    }

    fn lower_ret_ty_from_ast(&mut self, ret: &Option<RetTypeAst>, ast: &AstArena) -> HirTyId with Alloc {
        match ret {
            Option::None => self.ty_unit,
            Option::Some(RetTypeAst::Unnamed(tid)) => self.lower_type_from_ast(*tid, ast, 12u32),
            Option::Some(RetTypeAst::Named(parts, _)) => {
                if parts.len() == 0usize {
                    self.ty_unit
                } else if parts.len() == 1usize {
                    self.lower_type_from_ast(parts[0usize].ty, ast, 12u32)
                } else {
                    let mut tys: Vec<HirTyId> = Vec::with_capacity(parts.len());
                    for ri in 0usize..parts.len() {
                        tys.push(self.lower_type_from_ast(parts[ri].ty, ast, 12u32));
                    }
                    self.hir.alloc_ty(HirType::Tuple(tys))
                }
            }
        }
    }

    fn pre_scan_ghost_types(
        &mut self,
        items: IdRange<crate::parse::Item>,
        prefix_mod: &str,
        ast: &AstArena,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let next = limit - 1u32;
        for i in 0u32..items.len() {
            let iid = items.at(i);
            let Option::Some(it) = ast.items.get(iid) else { continue; };
            let is_ghost = it.mods.ghost_span.is_some();
            match &it.kind {
                ItemKind::Mod(m) => {
                    let (_, s, _) = self.decl_name(&m.name);
                    let mut sub_prefix = String::new();
                    if !prefix_mod.is_empty() {
                        sub_prefix.push_str(prefix_mod);
                        sub_prefix.push_str("::");
                    }
                    sub_prefix.push_str(s.as_str());
                    if let Option::Some(ib) = &m.inline_body {
                        self.pre_scan_ghost_types(ib.items, sub_prefix.as_str(), ast, next);
                    }
                }
                ItemKind::Struct(st) => {
                    if is_ghost {
                        let (_, s, _) = self.decl_name(&st.name);
                        if !s.is_empty() {
                            if !prefix_mod.is_empty() {
                                let mut full = String::from_str(prefix_mod);
                                full.push_str("::");
                                full.push_str(s.as_str());
                                let _ = self.ghost_type_names.insert(full, true);
                            }
                            let _ = self.ghost_type_names.insert(s, true);
                        }
                    }
                }
                ItemKind::Enum(en) => {
                    if is_ghost {
                        let (_, s, _) = self.decl_name(&en.name);
                        if !s.is_empty() {
                            if !prefix_mod.is_empty() {
                                let mut full = String::from_str(prefix_mod);
                                full.push_str("::");
                                full.push_str(s.as_str());
                                let _ = self.ghost_type_names.insert(full, true);
                            }
                            let _ = self.ghost_type_names.insert(s, true);
                        }
                    }
                }
                ItemKind::Trait(tr) => {
                    if is_ghost {
                        let (_, s, _) = self.decl_name(&tr.name);
                        if !s.is_empty() {
                            if !prefix_mod.is_empty() {
                                let mut full = String::from_str(prefix_mod);
                                full.push_str("::");
                                full.push_str(s.as_str());
                                let _ = self.ghost_type_names.insert(full, true);
                            }
                            let _ = self.ghost_type_names.insert(s, true);
                        }
                    }
                }
                ItemKind::TypeAlias(ta) => {
                    if is_ghost {
                        let (_, s, _) = self.decl_name(&ta.name);
                        if !s.is_empty() {
                            if !prefix_mod.is_empty() {
                                let mut full = String::from_str(prefix_mod);
                                full.push_str("::");
                                full.push_str(s.as_str());
                                let _ = self.ghost_type_names.insert(full, true);
                            }
                            let _ = self.ghost_type_names.insert(s, true);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn pre_register_items(
        &mut self,
        items: IdRange<crate::parse::Item>,
        parent_mod: HirModId,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let next = limit - 1u32;
        for i in 0u32..items.len() {
            let iid = items.at(i);
            let Option::Some(it) = ast.items.get(iid) else { continue; };
            let vis = HirLowerer::lower_vis(it.mods.vis);
            let is_ghost = it.mods.ghost_span.is_some();
            let sp = HirLowerer::to_src_span(it.span);
            let def_opt = res_map.def_for_item(iid);
            match &it.kind {
                ItemKind::Mod(m) => {
                    let (nm, s, msp) = self.decl_name(&m.name);
                    let child_mod = self.hir.alloc_mod(Option::Some(parent_mod), nm.clone(), vis, msp.copy());
                    let hir_id = self.hir.alloc_item(
                        parent_mod,
                        nm,
                        vis,
                        Vec::new(),
                        Vec::new(),
                        HirItemKind::Mod { mod_id: child_mod, items: Vec::new() },
                        HirHygieneMark::ROOT,
                        sp,
                    );
                    self.hir.register_item_in_mod(parent_mod, hir_id);
                    if let Option::Some(d) = def_opt { let _ = self.def_to_item.insert(d, hir_id); }
                    let mut sub_prefix = String::new();
                    if !prefix_mod.is_empty() {
                        sub_prefix.push_str(prefix_mod);
                        sub_prefix.push_str("::");
                    }
                    sub_prefix.push_str(s.as_str());
                    if let Option::Some(ib) = &m.inline_body {
                        self.pre_register_items_raw_range(ib.items, child_mod, sub_prefix.as_str(), ast, res_map, extern_open, next);
                    }
                }
                ItemKind::Fn(f) => {
                    let (nm, s, _) = self.decl_name(&f.name);
                    let (open_scope, had_bare) = HirLowerer::lower_open(it.mods.open_mod, is_ghost);
                    let mode = if is_ghost { HirMode::Ghost } else { HirMode::Exec };
                    self.clear_generic_params();
                    let mut fn_generics: Vec<HirGenericId> = Vec::new();
                    self.register_type_and_effect_generics(&f.generics, &mut fn_generics);
                    let pre_row = self.lower_row(&f.tail.row, prefix_mod);
                    let pre_ret = self.lower_ret_ty_from_ast(&f.tail.ret, ast);
                    self.clear_generic_params();
                    let hir_id = self.hir.alloc_item(
                        parent_mod,
                        nm,
                        vis,
                        fn_generics,
                        Vec::new(),
                        HirItemKind::Fn {
                            mode,
                            is_asm: false,
                            open_scope,
                            had_bare_open_on_ghost: had_bare,
                            is_local: false,
                            params: Vec::new(),
                            ret_parts: Vec::new(),
                            ret_ty: pre_ret,
                            exec_ret_ty: pre_ret,
                            row: pre_row,
                            clauses: Vec::new(),
                            body: Option::None,
                            parent_impl: Option::None,
                        },
                        HirHygieneMark::ROOT,
                        sp,
                    );
                    self.hir.register_item_in_mod(parent_mod, hir_id);
                    {
                        let mut ret_el: Option<HirTyId> = Option::None;
                        match &f.tail.ret {
                            Option::Some(RetTypeAst::Unnamed(rtid)) => {
                                ret_el = self.ast_type_single_arg(*rtid, ast, 4u32);
                            }
                            Option::Some(RetTypeAst::Named(parts, _)) => {
                                if parts.len() == 1usize {
                                    ret_el = self.ast_type_single_arg(parts[0usize].ty, ast, 4u32);
                                }
                            }
                            Option::None => {}
                        }
                        if let Option::Some(el_ty) = ret_el {
                            let _ = self.fn_ret_elem_ty.insert(hir_id.index(), el_ty);
                        }
                    }
                    if let Option::Some(d) = def_opt { let _ = self.def_to_item.insert(d, hir_id); }
                    self.record_item_name(prefix_mod, s.as_str(), hir_id);
                }
                ItemKind::Law(l) => {
                    let (nm, s, _) = self.decl_name(&l.name);
                    let is_kb = self.has_kernel_or_prim_attr(it.meta.attrs, ast, res_map);
                    let hir_id = self.hir.alloc_item(
                        parent_mod,
                        nm,
                        vis,
                        Vec::new(),
                        Vec::new(),
                        HirItemKind::Law {
                            params: Vec::new(),
                            row: HirRowId::EMPTY,
                            clauses: Vec::new(),
                            body: Option::None,
                            is_trait_member: false,
                            is_kernel_bound: is_kb,
                            body_dep_targets: Vec::new(),
                        },
                        HirHygieneMark::ROOT,
                        sp,
                    );
                    self.hir.register_item_in_mod(parent_mod, hir_id);
                    if let Option::Some(d) = def_opt { let _ = self.def_to_item.insert(d, hir_id); }
                    self.record_item_name(prefix_mod, s.as_str(), hir_id);
                }
                ItemKind::Struct(st) => {
                    let (nm, s, _) = self.decl_name(&st.name);
                    self.clear_generic_params();
                    let mut st_generics: Vec<HirGenericId> = Vec::new();
                    self.register_type_and_effect_generics(&st.generics, &mut st_generics);
                    let mut all_priv = true;
                    let mut pending_field_els: Vec<(usize, HirTyId)> = Vec::new();
                    let hfields: Vec<HirFieldId> = match &st.body {
                        StructBodyAst::Record(fs) => {
                            let mut hf: Vec<HirFieldId> = Vec::with_capacity(fs.len());
                            for fi in 0usize..fs.len() {
                                if let FieldDeclAst::Field {
                                    vis: fvis,
                                    is_ghost: fghost,
                                    name: fname,
                                    ty: fty,
                                    span: fsp,
                                    ..
                                } = &fs[fi]
                                {
                                    let (fnm, _, _) = self.decl_name(fname);
                                    let fv = HirLowerer::lower_vis(*fvis);
                                    if fv != Visibility::Private {
                                        all_priv = false;
                                    }
                                    let fmode = if *fghost || is_ghost {
                                        HirMode::Ghost
                                    } else {
                                        HirMode::Exec
                                    };
                                    let hfty = self.lower_type_from_ast(*fty, ast, 12u32);
                                    let fpos = hf.len();
                                    if let Option::Some(el_ty) = self.ast_type_single_arg(*fty, ast, 4u32) {
                                        pending_field_els.push((fpos, el_ty));
                                    }
                                    let fid = self.hir.alloc_field(
                                        Option::Some(fnm),
                                        fpos,
                                        hfty,
                                        fv,
                                        fmode,
                                        Linearity::Discardable,
                                        HirLowerer::to_src_span(*fsp),
                                    );
                                    hf.push(fid);
                                }
                            }
                            hf
                        }
                        StructBodyAst::Tuple(fs) => {
                            let mut hf: Vec<HirFieldId> = Vec::with_capacity(fs.len());
                            for fi in 0usize..fs.len() {
                                let tf = &fs[fi];
                                let fv = HirLowerer::lower_vis(tf.vis);
                                if fv != Visibility::Private {
                                    all_priv = false;
                                }
                                let fmode = if tf.is_ghost || is_ghost {
                                    HirMode::Ghost
                                } else {
                                    HirMode::Exec
                                };
                                let hfty = self.lower_type_from_ast(tf.ty, ast, 12u32);
                                let fid = self.hir.alloc_field(
                                    Option::None,
                                    hf.len(),
                                    hfty,
                                    fv,
                                    fmode,
                                    Linearity::Discardable,
                                    HirLowerer::to_src_span(tf.span),
                                );
                                hf.push(fid);
                            }
                            hf
                        }
                        StructBodyAst::Unit => Vec::new(),
                    };
                    self.clear_generic_params();
                    let hir_id = self.hir.alloc_item(
                        parent_mod,
                        nm,
                        vis,
                        st_generics,
                        Vec::new(),
                        HirItemKind::Struct {
                            fields: hfields,
                            invariants: Vec::new(),
                            is_ghost,
                            is_linear: it.mods.linear_span.is_some(),
                            all_fields_private: all_priv,
                        },
                        HirHygieneMark::ROOT,
                        sp,
                    );
                    self.hir.register_item_in_mod(parent_mod, hir_id);
                    for pfi in 0usize..pending_field_els.len() {
                        let fk = ((hir_id.index() as u64) << 32u32) | (pending_field_els[pfi].0 as u64);
                        let _ = self.field_elem_ty.insert(fk, pending_field_els[pfi].1);
                    }
                    if let Option::Some(d) = def_opt { let _ = self.def_to_item.insert(d, hir_id); }
                    if !s.is_empty() {
                        let _ = self.item_to_type_key.insert(hir_id, s.clone());
                    }
                    self.record_item_name(prefix_mod, s.as_str(), hir_id);
                }
                ItemKind::Enum(en) => {
                    let (nm, s, _) = self.decl_name(&en.name);
                    self.clear_generic_params();
                    let mut en_generics: Vec<HirGenericId> = Vec::new();
                    self.register_type_and_effect_generics(&en.generics, &mut en_generics);
                    let mut hvars: Vec<HirVariantId> = Vec::with_capacity(en.variants.len());
                    for vi in 0usize..en.variants.len() {
                        let va = &en.variants[vi];
                        let (vnm, _, _) = self.decl_name(&va.name);
                        let vsp = HirLowerer::to_src_span(va.span);
                        let mut vfields: Vec<HirFieldId> = Vec::new();
                        match &va.body {
                            StructBodyAst::Tuple(fs) => {
                                for fi in 0usize..fs.len() {
                                    let tf = &fs[fi];
                                    let fmode = if tf.is_ghost || is_ghost { HirMode::Ghost } else { HirMode::Exec };
                                    let hfty = self.lower_type_from_ast(tf.ty, ast, 12u32);
                                    let fid = self.hir.alloc_field(
                                        Option::None,
                                        vfields.len(),
                                        hfty,
                                        Visibility::Pub,
                                        fmode,
                                        Linearity::Discardable,
                                        HirLowerer::to_src_span(tf.span),
                                    );
                                    vfields.push(fid);
                                }
                            }
                            StructBodyAst::Record(fs) => {
                                for fi in 0usize..fs.len() {
                                    if let FieldDeclAst::Field { is_ghost: fg, name: fn_sp, ty: fty, span: fsp, .. } = &fs[fi] {
                                        let fns = self.span_text(*fn_sp);
                                        let fnm = if fns.is_empty() { Option::None } else { Option::Some(Name::str1(fns.as_str())) };
                                        let fmode = if *fg || is_ghost { HirMode::Ghost } else { HirMode::Exec };
                                        let hfty = self.lower_type_from_ast(*fty, ast, 12u32);
                                        let fid = self.hir.alloc_field(
                                            fnm,
                                            vfields.len(),
                                            hfty,
                                            Visibility::Pub,
                                            fmode,
                                            Linearity::Discardable,
                                            HirLowerer::to_src_span(*fsp),
                                        );
                                        vfields.push(fid);
                                    }
                                }
                            }
                            StructBodyAst::Unit => {}
                        }
                        let vid = self.hir.alloc_variant(vnm, vfields, vsp);
                        hvars.push(vid);
                    }
                    self.clear_generic_params();
                    let hir_id = self.hir.alloc_item(
                        parent_mod,
                        nm,
                        vis,
                        en_generics,
                        Vec::new(),
                        HirItemKind::Enum {
                            variants: hvars,
                            is_ghost,
                            is_linear: it.mods.linear_span.is_some(),
                        },
                        HirHygieneMark::ROOT,
                        sp,
                    );
                    self.hir.register_item_in_mod(parent_mod, hir_id);
                    if let Option::Some(d) = def_opt { let _ = self.def_to_item.insert(d, hir_id); }
                    if !s.is_empty() {
                        let _ = self.item_to_type_key.insert(hir_id, s.clone());
                    }
                    self.record_item_name(prefix_mod, s.as_str(), hir_id);
                }
                ItemKind::Effect(ef) => {
                    let (nm, s, _) = self.decl_name(&ef.name);
                    let hir_id = self.hir.alloc_item(
                        parent_mod,
                        nm,
                        vis,
                        Vec::new(),
                        Vec::new(),
                        HirItemKind::Effect {
                            ops: Vec::new(),
                            ghost_helpers: Vec::new(),
                        },
                        HirHygieneMark::ROOT,
                        sp,
                    );
                    self.hir.register_item_in_mod(parent_mod, hir_id);
                    if let Option::Some(d) = def_opt { let _ = self.def_to_item.insert(d, hir_id); }
                    self.record_item_name(prefix_mod, s.as_str(), hir_id);
                }
                ItemKind::Impl(imp) => {
                    let self_key = self.type_key_from_ast(imp.self_ty, ast, 8u32);
                    let impl_is_ghost = self.is_impl_ghost(&it.mods, imp, ast, res_map, extern_open);
                    let impl_is_kb = self.has_kernel_or_prim_attr(it.meta.attrs, ast, res_map);
                    for mi in 0usize..imp.members.len() {
                        let mem = &imp.members[mi];
                        let mvis = if imp.trait_ty.is_some() {
                            Visibility::Pub
                        } else {
                            HirLowerer::lower_vis(mem.mods.vis)
                        };
                        let mg = mem.mods.ghost_span.is_some() || impl_is_ghost;
                        let msp = HirLowerer::to_src_span(mem.span);
                        match &mem.kind {
                            ImplMemberKind::Fn(f) => {
                                let (nm, s, _) = self.decl_name(&f.name);
                                let (open_scope, had_bare) = HirLowerer::lower_open(mem.mods.open_mod, mg);
                                let mode = if mg { HirMode::Ghost } else { HirMode::Exec };
                                self.clear_generic_params();
                                let mut mem_generics: Vec<HirGenericId> = Vec::new();
                                self.register_type_and_effect_generics(&imp.generics, &mut mem_generics);
                                self.register_type_and_effect_generics(&f.generics, &mut mem_generics);
                                let pre_row = self.lower_row(&f.tail.row, prefix_mod);
                                let pre_ret = self.lower_ret_ty_from_ast(&f.tail.ret, ast);
                                self.clear_generic_params();
                                let hir_id = self.hir.alloc_item(
                                    parent_mod,
                                    nm,
                                    mvis,
                                    mem_generics,
                                    Vec::new(),
                                    HirItemKind::Fn {
                                        mode,
                                        is_asm: false,
                                        open_scope,
                                        had_bare_open_on_ghost: had_bare,
                                        is_local: false,
                                        params: Vec::new(),
                                        ret_parts: Vec::new(),
                                        ret_ty: pre_ret,
                                        exec_ret_ty: pre_ret,
                                        row: pre_row,
                                        clauses: Vec::new(),
                                        body: Option::None,
                                        parent_impl: Option::None,
                                    },
                                    HirHygieneMark::ROOT,
                                    msp,
                                );
                                self.hir.register_item_in_mod(parent_mod, hir_id);
                                let _ = self.impl_member_items.insert(HirLowerer::impl_member_key(iid, mi), hir_id);
                                if imp.trait_ty.is_some() {
                                    self.hir.impl_self_names.push((hir_id, String::from_str("__trait__")));
                                } else if !self_key.is_empty() {
                                    self.hir.impl_self_names.push((hir_id, self_key.clone()));
                                }
                                self.record_method_name(prefix_mod, self_key.as_str(), s.as_str(), hir_id, imp.trait_ty.is_some());
                            }
                            ImplMemberKind::Law(l) => {
                                let (nm, s, _) = self.decl_name(&l.name);
                                let is_kb = impl_is_kb || self.has_kernel_or_prim_attr(mem.meta.attrs, ast, res_map);
                                let hir_id = self.hir.alloc_item(
                                    parent_mod,
                                    nm,
                                    mvis,
                                    Vec::new(),
                                    Vec::new(),
                                    HirItemKind::Law {
                                        params: Vec::new(),
                                        row: HirRowId::EMPTY,
                                        clauses: Vec::new(),
                                        body: Option::None,
                                        is_trait_member: false,
                                        is_kernel_bound: is_kb,
                                        body_dep_targets: Vec::new(),
                                    },
                                    HirHygieneMark::ROOT,
                                    msp,
                                );
                                self.hir.register_item_in_mod(parent_mod, hir_id);
                                let _ = self.impl_member_items.insert(HirLowerer::impl_member_key(iid, mi), hir_id);
                                if imp.trait_ty.is_some() {
                                    self.hir.impl_self_names.push((hir_id, String::from_str("__trait__")));
                                } else if !self_key.is_empty() {
                                    self.hir.impl_self_names.push((hir_id, self_key.clone()));
                                }
                                self.record_method_name(prefix_mod, self_key.as_str(), s.as_str(), hir_id, imp.trait_ty.is_some());
                            }
                            _ => {}
                        }
                    }
                }
                ItemKind::Const(c) => {
                    let (nm, s, _) = self.decl_name(&c.name);
                    let cty = self.lower_type_from_ast(c.ty, ast, 12u32);
                    let hir_id = self.hir.alloc_item(
                        parent_mod,
                        nm,
                        vis,
                        Vec::new(),
                        Vec::new(),
                        HirItemKind::Const {
                            mode: if is_ghost { HirMode::Ghost } else { HirMode::Exec },
                            ty: cty,
                            body: Option::None,
                        },
                        HirHygieneMark::ROOT,
                        sp,
                    );
                    self.hir.register_item_in_mod(parent_mod, hir_id);
                    if let Option::Some(d) = def_opt { let _ = self.def_to_item.insert(d, hir_id); }
                    self.record_item_name(prefix_mod, s.as_str(), hir_id);
                }
                _ => {}
            }
        }
    }

    fn pre_register_items_raw(
        &mut self,
        items: &[ItemId],
        parent_mod: HirModId,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        for i in 0usize..items.len() {
            let iid = items[i];
            let range: IdRange<crate::parse::Item> =
                IdRange { start: iid.index(), len: 1u32 };
            self.pre_register_items(range, parent_mod, prefix_mod, ast, res_map, extern_open, limit - 1u32);
        }
    }

    fn pre_register_items_raw_range(
        &mut self,
        items: IdRange<crate::parse::Item>,
        parent_mod: HirModId,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        let next = limit - 1u32;
        for i in 0u32..items.len() {
            let iid = items.at(i);
            let range: IdRange<crate::parse::Item> =
                IdRange { start: iid.index(), len: 1u32 };
            self.pre_register_items(range, parent_mod, prefix_mod, ast, res_map, extern_open, next);
        }
    }

    fn record_item_name(&mut self, prefix_mod: &str, name: &str, id: HirItemId) with Alloc {
        if !name.is_empty() {
            let mut full = String::new();
            if !prefix_mod.is_empty() {
                full.push_str(prefix_mod);
                full.push_str("::");
            }
            full.push_str(name);
            let _ = self.name_to_item.insert(full, id);
            if !self.name_to_item.contains_key(&String::from_str(name)) {
                let _ = self.name_to_item.insert(String::from_str(name), id);
            }
        }
    }

    fn record_method_name(
        &mut self,
        prefix_mod: &str,
        self_key: &str,
        name: &str,
        id: HirItemId,
        is_trait_impl: bool,
    ) with Alloc {
        if self_key.is_empty() || name.is_empty() {
            return;
        }
        let mut short_k = String::from_str(self_key);
        short_k.push_str("::");
        short_k.push_str(name);
        if is_trait_impl {
            if !prefix_mod.is_empty() {
                let mut full_k = String::from_str(prefix_mod);
                full_k.push_str("::");
                full_k.push_str(short_k.as_str());
                let _ = self.trait_method_to_item.insert(full_k, id);
            }
            if !self.trait_method_to_item.contains_key(&short_k) {
                let _ = self.trait_method_to_item.insert(short_k, id);
            }
        } else {
            if !prefix_mod.is_empty() {
                let mut full_k = String::from_str(prefix_mod);
                full_k.push_str("::");
                full_k.push_str(short_k.as_str());
                let _ = self.method_to_item.insert(full_k, id);
            }
            if !self.method_to_item.contains_key(&short_k) {
                let _ = self.method_to_item.insert(short_k, id);
            }
        }
    }

    fn lower_items(
        &mut self,
        items: IdRange<crate::parse::Item>,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        let next = limit - 1u32;
        for i in 0u32..items.len() {
            let iid = items.at(i);
            self.lower_one_item(iid, prefix_mod, ast, res_map, types, extern_open, next);
        }
    }

    fn lower_one_item(
        &mut self,
        iid: ItemId,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        let next = limit - 1u32;
        let Option::Some(it) = ast.items.get(iid) else { return; };
        let is_ghost = it.mods.ghost_span.is_some();
        let def_opt = res_map.def_for_item(iid);
        let hir_id_opt = match def_opt {
            Option::Some(d) => match self.def_to_item.get(&d) {
                Option::Some(h) => Option::Some(*h),
                Option::None => Option::None,
            },
            Option::None => Option::None,
        };
        match &it.kind {
            ItemKind::Mod(m) => {
                let (_, s, _) = self.decl_name(&m.name);
                let mut sub_prefix = String::new();
                if !prefix_mod.is_empty() {
                    sub_prefix.push_str(prefix_mod);
                    sub_prefix.push_str("::");
                }
                sub_prefix.push_str(s.as_str());
                if let Option::Some(ib) = &m.inline_body {
                    self.lower_items(ib.items, sub_prefix.as_str(), ast, res_map, types, extern_open, next);
                }
            }
            ItemKind::Impl(imp) => {
                let self_key = self.type_key_from_ast(imp.self_ty, ast, 8u32);
                let self_ty = self.lower_type_from_ast(imp.self_ty, ast, 12u32);
                let impl_is_ghost = self.is_impl_ghost(&it.mods, imp, ast, res_map, extern_open);
                let saved_key = self.current_impl_key.clone();
                let saved_ty = self.current_impl_self_ty;
                self.current_impl_key = self_key;
                self.current_impl_self_ty = Option::Some(self_ty);
                self.current_impl_members.clear();
                for mi in 0usize..imp.members.len() {
                    let mem = &imp.members[mi];
                    let mkey = HirLowerer::impl_member_key(iid, mi);
                    if let Option::Some(hir_id) = self.impl_member_items.get(&mkey) {
                        let hid = *hir_id;
                        match &mem.kind {
                            ImplMemberKind::Fn(f) => {
                                let (_, s, _) = self.decl_name(&f.name);
                                if !s.is_empty() {
                                    let _ = self.current_impl_members.insert(s, hid);
                                }
                            }
                            ImplMemberKind::Law(l) => {
                                let (_, s, _) = self.decl_name(&l.name);
                                if !s.is_empty() {
                                    let _ = self.current_impl_members.insert(s, hid);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                for mi in 0usize..imp.members.len() {
                    let mem = &imp.members[mi];
                    let mg = mem.mods.ghost_span.is_some() || impl_is_ghost;
                    let mkey = HirLowerer::impl_member_key(iid, mi);
                    let hid_opt = match self.impl_member_items.get(&mkey) {
                        Option::Some(h) => Option::Some(*h),
                        Option::None => Option::None,
                    };
                    if let Option::Some(hir_id) = hid_opt {
                        self.clear_generic_params();
                        match &mem.kind {
                            ImplMemberKind::Fn(f) => {
                                self.bind_existing_item_generics(hir_id);
                                self.lower_fn_body_into(hir_id, f, mg, HirLowerer::to_src_span(mem.span), prefix_mod, ast, res_map, types, extern_open, next);
                            }
                            ImplMemberKind::Law(l) => {
                                self.register_effect_generics(&imp.generics);
                                self.lower_law_body_into(hir_id, l, HirLowerer::to_src_span(mem.span), prefix_mod, ast, res_map, types, extern_open, next);
                            }
                            _ => {}
                        }
                        self.clear_generic_params();
                    }
                }
                self.current_impl_members.clear();
                self.current_impl_key = saved_key;
                self.current_impl_self_ty = saved_ty;
            }
            ItemKind::Fn(f) => {
                let Option::Some(hir_id) = hir_id_opt else { return; };
                self.clear_generic_params();
                self.bind_existing_item_generics(hir_id);
                self.lower_fn_body_into(hir_id, f, is_ghost, HirLowerer::to_src_span(it.span), prefix_mod, ast, res_map, types, extern_open, next);
                self.clear_generic_params();
            }
            ItemKind::Law(l) => {
                let Option::Some(hir_id) = hir_id_opt else { return; };
                self.clear_generic_params();
                self.lower_law_body_into(hir_id, l, HirLowerer::to_src_span(it.span), prefix_mod, ast, res_map, types, extern_open, next);
                self.clear_generic_params();
            }
            ItemKind::Struct(st) => {
                let Option::Some(hir_id) = hir_id_opt else { return; };
                let mut hinvs: Vec<HirClauseId> = Vec::with_capacity(st.invariants.len());
                for ii in 0usize..st.invariants.len() {
                    let inv = &st.invariants[ii];
                    let lbl = match inv.label {
                        Option::Some(lsp) => {
                            let ls = self.span_text(lsp);
                            if ls.is_empty() { Option::None } else { Option::Some(Name::str1(ls.as_str())) }
                        }
                        Option::None => Option::None,
                    };
                    let hexpr = self.lower_block_expr(inv.body, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                    hinvs.push(self.hir.alloc_clause(HirClauseKind::Invariant, lbl, hexpr, Option::None, HirLowerer::to_src_span(inv.span)));
                }
                let mut all_priv = true;
                if let StructBodyAst::Record(fs) = &st.body {
                    for fi in 0usize..fs.len() {
                        if let FieldDeclAst::Field { vis, .. } = &fs[fi] {
                            match vis {
                                VisAst::Private => {}
                                _ => { all_priv = false; }
                            }
                        }
                    }
                }
                let idx = hir_id.index() as usize;
                self.hir.items.update(idx, |slot| {
                    if let HirItemKind::Struct { invariants, all_fields_private, .. } = &mut slot.kind {
                        *invariants = hinvs;
                        *all_fields_private = all_priv;
                    }
                });
            }
            ItemKind::Const(c) => {
                let Option::Some(hir_id) = hir_id_opt else { return; };
                let cmode = if is_ghost { HirMode::Ghost } else { HirMode::Exec };
                self.local_map.clear();
                let root = self.lower_expr(c.value, cmode, prefix_mod, ast, res_map, types, extern_open, 48u32);
                let bid = self.hir.alloc_body(hir_id, Vec::new(), root, cmode, HirLowerer::to_src_span(it.span));
                let idx = hir_id.index() as usize;
                self.hir.items.update(idx, |slot| {
                    if let HirItemKind::Const { body, .. } = &mut slot.kind {
                        *body = Option::Some(bid);
                    }
                });
            }
            _ => {}
        }
    }

    fn lower_row(&mut self, row_opt: &Option<RowAst>, prefix_mod: &str) -> HirRowId with Alloc {
        match row_opt {
            Option::None => HirRowId::EMPTY,
            Option::Some(ra) => {
                let mut atoms: Vec<HirEffectAtom> = Vec::with_capacity(ra.effects.len());
                for i in 0usize..ra.effects.len() {
                    match &ra.effects[i] {
                        EffectRefAst::Path(tp) => {
                            if tp.segs.len() > 0usize {
                                let last = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                                let ls = last.as_str();
                                if ls == "div" {
                                    atoms.push(HirEffectAtom::Div);
                                } else if ls == "trap" {
                                    atoms.push(HirEffectAtom::Trap);
                                } else if tp.segs.len() >= 2usize && ls == "Drop" {
                                    let base_name = self.seg_text(&tp.segs[0usize]);
                                    if tp.segs.len() == 2usize && self.type_params.contains_key(&base_name) {
                                        if let Option::Some(gid) = self.type_params.get(&base_name) {
                                            let g = *gid;
                                            if !self.generic_param_has_copy_bound(g) {
                                                let gty = self.hir.alloc_ty(HirType::GenericParam(g));
                                                atoms.push(HirEffectAtom::DropOf(gty));
                                            }
                                        }
                                    } else {
                                        atoms.push(HirEffectAtom::DropOf(self.ty_u64));
                                    }
                                } else if tp.segs.len() == 1usize && self.effect_params.contains_key(&last) {
                                    if let Option::Some(gid) = self.effect_params.get(&last) {
                                        atoms.push(HirEffectAtom::RowVar(*gid));
                                    }
                                } else {
                                    let (it_opt, _) = self.lookup_path_item(tp, prefix_mod);
                                    let eff_id = match it_opt {
                                        Option::Some(iid) => iid,
                                        Option::None => {
                                            let nm = if last.is_empty() { Name::str1("Effect") } else { Name::str1(ls) };
                                            let nid = self.hir.alloc_item(
                                                HirModId(0u32),
                                                nm,
                                                Visibility::Pub,
                                                Vec::new(),
                                                Vec::new(),
                                                HirItemKind::Effect {
                                                    ops: Vec::new(),
                                                    ghost_helpers: Vec::new(),
                                                },
                                                HirHygieneMark::ROOT,
                                                HirLowerer::to_src_span(ra.span),
                                            );
                                            if !last.is_empty() {
                                                let _ = self.name_to_item.insert(last, nid);
                                            }
                                            nid
                                        }
                                    };
                                    atoms.push(HirEffectAtom::Named {
                                        effect_id: eff_id,
                                        args: Vec::new(),
                                    });
                                }
                            }
                        }
                        EffectRefAst::QualPath(_) => {
                            atoms.push(HirEffectAtom::AssocEffect {
                                self_ty: self.ty_u64,
                                trait_id: HirItemId(0u32),
                                assoc: Name::str1("E"),
                            });
                        }
                    }
                }
                self.hir.alloc_canonical_row(HirEffectRow {
                    atoms,
                    explicit_empty: ra.explicit_empty,
                    written_span: Option::Some(HirLowerer::to_src_span(ra.span)),
                    is_inferred: false,
                })
            }
        }
    }

    fn lower_fn_body_into(
        &mut self,
        hir_id: HirItemId,
        f: &FnItem,
        is_ghost: bool,
        item_span: SourceSpan,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        let next = limit - 1u32;
        let mode = if is_ghost { HirMode::Ghost } else { HirMode::Exec };
        self.clear_local_names();
        self.register_effect_generics(&f.generics);
        let mut hparams: Vec<HirLocalId> = Vec::with_capacity(f.params.params.len() + 1usize);
        if let Option::Some(sp_ast) = f.params.self_param {
            let base_ty = match self.current_impl_self_ty {
                Option::Some(st) => st,
                Option::None => self.ty_error,
            };
            let sty = if sp_ast.is_ref {
                if sp_ast.is_mut {
                    self.hir.alloc_ty(HirType::MutRef(base_ty))
                } else {
                    self.hir.alloc_ty(HirType::Ref { inner: base_ty, loan_set: LoanSetId(0u32) })
                }
            } else {
                base_ty
            };
            let smode = if is_ghost || sp_ast.is_ghost { HirMode::Ghost } else { HirMode::Exec };
            let hl = self.hir.alloc_local(
                Name::str1("self"),
                sty,
                smode,
                Linearity::Discardable,
                sp_ast.is_mut,
                true,
                false,
                HirHygieneMark::ROOT,
                HirLowerer::to_src_span(sp_ast.span),
            );
            self.push_local_name(String::from_str("self"), hl);
            hparams.push(hl);
        }
        for pi in 0usize..f.params.params.len() {
            let vp = &f.params.params[pi];
            let pty = self.lower_type_from_ast(vp.ty, ast, 12u32);
            let pmode = if is_ghost || vp.is_ghost { HirMode::Ghost } else { HirMode::Exec };
            let pname_str = match ast.pats.get(vp.pat) {
                Option::Some(p) => match &p.kind {
                    PatKind::Ident { name, .. } => self.span_text(*name),
                    _ => String::from_str("_"),
                },
                Option::None => String::from_str("_"),
            };
            let pnm = if pname_str.is_empty() { Name::str1("_") } else { Name::str1(pname_str.as_str()) };
            let hl = self.hir.alloc_local(
                pnm,
                pty,
                pmode,
                Linearity::Discardable,
                false,
                true,
                false,
                HirHygieneMark::ROOT,
                HirLowerer::to_src_span(vp.span),
            );
            if !pname_str.is_empty() && pname_str.as_str() != "_" {
                self.push_local_name(pname_str, hl);
            } else {
                let _ = self.lower_pat(vp.pat, pmode, pty, ast, res_map, types, next);
            }
            if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&vp.pat) {
                let _ = self.local_map.insert(*lid, hl);
            }
            if let Option::Some(el_ty) = self.ast_type_single_arg(vp.ty, ast, 4u32) {
                let _ = self.local_elem_ty.insert(hl.index(), el_ty);
            }
            hparams.push(hl);
        }
        let mut ret_parts: Vec<HirRetPart> = Vec::new();
        let ret_ty = match &f.tail.ret {
            Option::None => self.ty_unit,
            Option::Some(RetTypeAst::Unnamed(tid)) => self.lower_type_from_ast(*tid, ast, 12u32),
            Option::Some(RetTypeAst::Named(parts, _)) => {
                let mut part_tys: Vec<HirTyId> = Vec::with_capacity(parts.len());
                for ri in 0usize..parts.len() {
                    let rty = self.lower_type_from_ast(parts[ri].ty, ast, 12u32);
                    part_tys.push(rty);
                    let rname = self.span_text(parts[ri].name);
                    let rnm = if rname.is_empty() { Name::str1("res") } else { Name::str1(rname.as_str()) };
                    let rl = self.hir.alloc_local(
                        rnm,
                        rty,
                        if parts[ri].is_ghost { HirMode::Ghost } else { mode },
                        Linearity::Discardable,
                        false,
                        false,
                        true,
                        HirHygieneMark::ROOT,
                        HirLowerer::to_src_span(parts[ri].span),
                    );
                    if !rname.is_empty() {
                        self.push_local_name(rname, rl);
                    }
                    ret_parts.push(HirRetPart {
                        binder: Option::Some(rl),
                        ty: rty,
                        mode: if parts[ri].is_ghost { HirMode::Ghost } else { mode },
                    });
                }
                if part_tys.len() == 0usize {
                    self.ty_unit
                } else if part_tys.len() == 1usize {
                    part_tys[0usize]
                } else {
                    self.hir.alloc_ty(HirType::Tuple(part_tys))
                }
            }
        };
        let hrow = self.lower_row(&f.tail.row, prefix_mod);
        let hclauses = self.lower_clauses(f.tail.clauses, prefix_mod, ast, res_map, types, extern_open, next);
        let hbody = match f.body {
            Option::Some(bid) => {
                let root = self.lower_block_expr(bid, mode, prefix_mod, ast, res_map, types, extern_open, next);
                let mut bparams: Vec<HirLocalId> = Vec::with_capacity(hparams.len());
                for pi in 0usize..hparams.len() { bparams.push(hparams[pi]); }
                Option::Some(self.hir.alloc_body(hir_id, bparams, root, mode, item_span))
            }
            Option::None => Option::None,
        };
        let idx = hir_id.index() as usize;
        self.hir.items.update(idx, |slot| {
            if let HirItemKind::Fn { params, ret_parts: rps, ret_ty: rt, exec_ret_ty: ert, row, clauses, body, .. } = &mut slot.kind {
                *params = hparams;
                *rps = ret_parts;
                *rt = ret_ty;
                *ert = ret_ty;
                *row = hrow;
                *clauses = hclauses;
                *body = hbody;
            }
        });
    }

    fn lower_law_body_into(
        &mut self,
        hir_id: HirItemId,
        l: &LawItem,
        item_span: SourceSpan,
        prefix_mod: &str,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        extern_open: &ExternOpenMap,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        let next = limit - 1u32;
        self.clear_local_names();
        self.register_effect_generics(&l.generics);
        let mut hparams: Vec<HirLocalId> = Vec::with_capacity(l.params.params.len() + 1usize);
        if let Option::Some(sp_ast) = l.params.self_param {
            let base_ty = match self.current_impl_self_ty {
                Option::Some(st) => st,
                Option::None => self.ty_error,
            };
            let sty = if sp_ast.is_ref {
                if sp_ast.is_mut {
                    self.hir.alloc_ty(HirType::MutRef(base_ty))
                } else {
                    self.hir.alloc_ty(HirType::Ref { inner: base_ty, loan_set: LoanSetId(0u32) })
                }
            } else {
                base_ty
            };
            let hl = self.hir.alloc_local(
                Name::str1("self"),
                sty,
                HirMode::Ghost,
                Linearity::Discardable,
                sp_ast.is_mut,
                true,
                false,
                HirHygieneMark::ROOT,
                HirLowerer::to_src_span(sp_ast.span),
            );
            self.push_local_name(String::from_str("self"), hl);
            hparams.push(hl);
        }
        for pi in 0usize..l.params.params.len() {
            let vp = &l.params.params[pi];
            let pty = self.lower_type_from_ast(vp.ty, ast, 12u32);
            let pname_str = match ast.pats.get(vp.pat) {
                Option::Some(p) => match &p.kind {
                    PatKind::Ident { name, .. } => self.span_text(*name),
                    _ => String::from_str("_"),
                },
                Option::None => String::from_str("_"),
            };
            let pnm = if pname_str.is_empty() { Name::str1("_") } else { Name::str1(pname_str.as_str()) };
            let hl = self.hir.alloc_local(
                pnm,
                pty,
                HirMode::Ghost,
                Linearity::Discardable,
                false,
                true,
                false,
                HirHygieneMark::ROOT,
                HirLowerer::to_src_span(vp.span),
            );
            if !pname_str.is_empty() && pname_str.as_str() != "_" {
                self.push_local_name(pname_str, hl);
            } else {
                let _ = self.lower_pat(vp.pat, HirMode::Ghost, pty, ast, res_map, types, next);
            }
            if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&vp.pat) {
                let _ = self.local_map.insert(*lid, hl);
            }
            if let Option::Some(el_ty) = self.ast_type_single_arg(vp.ty, ast, 4u32) {
                let _ = self.local_elem_ty.insert(hl.index(), el_ty);
            }
            hparams.push(hl);
        }
        let hrow = self.lower_row(&l.row, prefix_mod);
        let hclauses = self.lower_clauses(l.clauses, prefix_mod, ast, res_map, types, extern_open, next);
        let hbody = match &l.body {
            LawBody::Block(bid) => {
                let root = self.lower_block_expr(*bid, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                let mut bparams: Vec<HirLocalId> = Vec::with_capacity(hparams.len());
                for pi in 0usize..hparams.len() { bparams.push(hparams[pi]); }
                Option::Some(self.hir.alloc_body(hir_id, bparams, root, HirMode::Ghost, item_span))
            }
            LawBody::ByCall(cj) => {
                let step = self.lower_call_j(cj, prefix_mod, ast, res_map, types, extern_open, next);
                let root = self.hir.alloc_expr(HirExprKind::ByExpr(step), self.ty_unit, HirMode::Ghost, HirHygieneMark::ROOT, HirLowerer::to_src_span(cj.span));
                let mut bparams: Vec<HirLocalId> = Vec::with_capacity(hparams.len());
                for pi in 0usize..hparams.len() { bparams.push(hparams[pi]); }
                Option::Some(self.hir.alloc_body(hir_id, bparams, root, HirMode::Ghost, item_span))
            }
            LawBody::None => Option::None,
        };
        let idx = hir_id.index() as usize;
        self.hir.items.update(idx, |slot| {
            if let HirItemKind::Law { params, row, clauses, body, .. } = &mut slot.kind {
                *params = hparams;
                *row = hrow;
                *clauses = hclauses;
                *body = hbody;
            }
        });
    }
}

/// Lowers parsed `files` + `ast` + `res_map` + `types` (with UTF-8 source bytes `src`)
/// into a complete `HirArena` ready for `check8::run_check8`, `elab::core_build`, and `model::*`,
/// using `extern_open` for O(1) cross-file / cross-crate `open(..)` and ghost-type visibility.
pub fn lower_crate_to_hir_with_extern(
    crate_name: String,
    crate_hash: Digest,
    src: &[u8],
    files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    extern_open: &ExternOpenMap,
) -> (hir: HirArena) with Alloc
    ensures hir.mods.len() >= 1usize
{
    let mut lowerer = HirLowerer::new(crate_name, crate_hash, src);
    for fi in 0usize..files.len() {
        lowerer.current_file_ids.push(files[fi].file);
    }
    for di in 0usize..res_map.defs.len() {
        let _ = lowerer.def_info_idx.insert(res_map.defs[di].id, di);
    }
    for ei in 0usize..types.enum_variant_keys.len() {
        let edid = types.enum_variant_keys[ei];
        if let Option::Some(vs) = types.enum_variants.get(&edid) {
            for vi in 0usize..vs.len() {
                let _ = lowerer.variant_info.insert(vs[vi], (edid, u32::truncate(vi)));
            }
        }
    }
    lowerer.populate_ext_names_and_enums(files, ast, res_map, types);
    if let Option::Some(copy_def) = res_map.lang_item("copy") {
        if let Option::Some(idx) = lowerer.lookup_def_info_idx(copy_def) {
            if !res_map.defs[idx].name.is_empty() {
                lowerer.copy_trait_name = Option::Some(res_map.defs[idx].name.clone());
            }
        }
        if lowerer.copy_trait_name.is_none() {
            for fi in 0usize..files.len() {
                let items = files[fi].items;
                for ii in 0u32..items.len() {
                    if let Option::Some(it) = ast.items.get(items.at(ii)) {
                        if let ItemKind::Impl(imp) = &it.kind {
                            if let Option::Some(tty) = imp.trait_ty {
                                if let Option::Some(Resolution::Def(_, d)) = res_map.type_res.get(&tty) {
                                    if *d == copy_def {
                                        if let Option::Some(t) = ast.types.get(tty) {
                                            if let TypeKind::Path { path: tp, .. } = &t.kind {
                                                if tp.segs.len() > 0usize {
                                                    let nm = lowerer.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                                                    if !nm.is_empty() {
                                                        lowerer.copy_trait_name = Option::Some(nm);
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
                }
                if lowerer.copy_trait_name.is_some() {
                    break;
                }
            }
        }
    }
    let root_mod = HirModId(0u32);
    for fi in 0usize..files.len() {
        lowerer.pre_scan_ghost_types(files[fi].items, "", ast, 32u32);
    }
    for fi in 0usize..files.len() {
        lowerer.pre_register_items_raw_range(files[fi].items, root_mod, "", ast, res_map, extern_open, 32u32);
    }
    for fi in 0usize..files.len() {
        lowerer.lower_items(files[fi].items, "", ast, res_map, types, extern_open, 48u32);
    }
    lowerer.hir
}

/// Lowers parsed `files` + `ast` + `res_map` + `types` (with UTF-8 source bytes `src`)
/// into a complete `HirArena` ready for `check8::run_check8`, `elab::core_build`, and `model::*`.
pub fn lower_crate_to_hir(
    crate_name: String,
    crate_hash: Digest,
    src: &[u8],
    files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
) -> (hir: HirArena) with Alloc
    ensures hir.mods.len() >= 1usize
{
    let extern_open = ExternOpenMap::new();
    lower_crate_to_hir_with_extern(crate_name, crate_hash, src, files, ast, res_map, types, &extern_open)
}

/// Lowers a multi-file crate (`files[i]` paired with its UTF-8 source `file_srcs[i]` and relative
/// module path `mod_paths[i]`) into one unified `HirArena`, swapping the active source slice per
/// file so every file's spans decode accurately (`tools::live_queries`, `codedb`, `policy`, `lsp`).
pub fn lower_crate_files_to_hir(
    crate_name: String,
    crate_hash: Digest,
    file_srcs: &[String],
    mod_paths: &[String],
    files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    extern_open: &ExternOpenMap,
) -> (hir: HirArena) with Alloc
    ensures hir.mods.len() >= 1usize
{
    let empty_src: &[u8] = b"";
    let mut lowerer = HirLowerer::new(crate_name, crate_hash, empty_src);
    let n = files.len();
    for fi in 0usize..n {
        lowerer.current_file_ids.push(files[fi].file);
    }
    for di in 0usize..res_map.defs.len() {
        let _ = lowerer.def_info_idx.insert(res_map.defs[di].id, di);
    }
    for ei in 0usize..types.enum_variant_keys.len() {
        let edid = types.enum_variant_keys[ei];
        if let Option::Some(vs) = types.enum_variants.get(&edid) {
            for vi in 0usize..vs.len() {
                let _ = lowerer.variant_info.insert(vs[vi], (edid, u32::truncate(vi)));
            }
        }
    }
    lowerer.populate_ext_names_and_enums(files, ast, res_map, types);
    if let Option::Some(copy_def) = res_map.lang_item("copy") {
        if let Option::Some(idx) = lowerer.lookup_def_info_idx(copy_def) {
            if !res_map.defs[idx].name.is_empty() {
                lowerer.copy_trait_name = Option::Some(res_map.defs[idx].name.clone());
            }
        }
    }
    let root_mod = HirModId(0u32);
    let mut file_mods: Vec<HirModId> = Vec::with_capacity(n);
    for fi in 0usize..n {
        let mp = if fi < mod_paths.len() { mod_paths[fi].as_str() } else { "" };
        if mp.is_empty() {
            file_mods.push(root_mod);
        } else {
            let mid = lowerer.hir.alloc_mod(
                Option::Some(root_mod),
                Name::str1(mp),
                Visibility::Pub,
                SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 },
            );
            file_mods.push(mid);
        }
    }
    for fi in 0usize..n {
        lowerer.src.clear();
        if fi < file_srcs.len() {
            lowerer.src.extend_from_slice(file_srcs[fi].as_bytes());
        }
        lowerer.pre_scan_ghost_types(files[fi].items, "", ast, 32u32);
    }
    for fi in 0usize..n {
        lowerer.src.clear();
        if fi < file_srcs.len() {
            lowerer.src.extend_from_slice(file_srcs[fi].as_bytes());
        }
        let mp = if fi < mod_paths.len() { mod_paths[fi].as_str() } else { "" };
        lowerer.pre_register_items_raw_range(
            files[fi].items,
            file_mods[fi],
            mp,
            ast,
            res_map,
            extern_open,
            32u32,
        );
    }
    for fi in 0usize..n {
        lowerer.src.clear();
        if fi < file_srcs.len() {
            lowerer.src.extend_from_slice(file_srcs[fi].as_bytes());
        }
        let mp = if fi < mod_paths.len() { mod_paths[fi].as_str() } else { "" };
        lowerer.lower_items(files[fi].items, mp, ast, res_map, types, extern_open, 48u32);
    }
    lowerer.hir
}

pub struct ExternEnsuresOut {
    pub arity: u32,
    pub clauses: IdRange<AstClause>,
    pub hir: HirArena,
    pub ens_exprs: Vec<HirExprId>,
    pub param_lids: Vec<HirLocalId>,
    pub pnames: Vec<String>,
    pub ret_nm: String,
    pub ret_lid: Option<HirLocalId>,
    pub has_signed_sig: bool,
    pub ty_u64: HirTyId,
    pub ty_bool: HirTyId,
    pub ty_unit: HirTyId,
}

impl Drop for ExternEnsuresOut {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExternEnsuresOut { arity: _, clauses: _, hir, ens_exprs, param_lids, pnames, ret_nm, ret_lid: _, has_signed_sig: _, ty_u64: _, ty_bool: _, ty_unit: _ } = self;
        let _ = (hir, ens_exprs, param_lids, pnames, ret_nm);
    }
}

impl ExternEnsuresOut {
    pub fn new() -> ExternEnsuresOut with Alloc {
        let mut hir = HirArena::new(String::from_str("extern_sig"), Digest::ZERO);
        let ty_u64 = hir.alloc_int_ty(IntKind::U64);
        let ty_bool = hir.alloc_ty(HirType::Bool);
        let ty_unit = hir.alloc_ty(HirType::Unit);
        ExternEnsuresOut {
            arity: 0u32,
            clauses: IdRange::empty(),
            hir,
            ens_exprs: Vec::new(),
            param_lids: Vec::new(),
            pnames: Vec::new(),
            ret_nm: String::new(),
            ret_lid: Option::None,
            has_signed_sig: false,
            ty_u64,
            ty_bool,
            ty_unit,
        }
    }
}

fn ast_ty_is_signed_or_unsupported(src: &[u8], ast: &AstArena, tid: TypeId, fuel: u32) -> bool with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return true;
    }
    let Option::Some(ty) = ast.types.get(tid) else { return true; };
    let next = fuel - 1u32;
    match &ty.kind {
        TypeKind::Path { path, .. } => {
            if path.segs.len() > 0usize {
                let last = &path.segs[path.segs.len() - 1usize];
                if let PathSegKind::Ident(isp) = &last.kind {
                    let s = span_slice_str(src, *isp);
                    let ss = s.as_str();
                    if ss == "i8" || ss == "i16" || ss == "i32" || ss == "i64" || ss == "i128" || ss == "isize" || ss == "Int" {
                        return true;
                    }
                }
                for si in 0usize..path.segs.len() {
                    if let Option::Some(gargs) = &path.segs[si].args {
                        for gi in 0usize..gargs.len() {
                            match &gargs[gi] {
                                GenericArgAst::TypeOrRow(ts, _) => {
                                    for ti in 0usize..ts.len() {
                                        if ast_ty_is_signed_or_unsupported(src, ast, ts[ti], next) {
                                            return true;
                                        }
                                    }
                                }
                                GenericArgAst::Assoc { rhs, .. } => {
                                    for ti in 0usize..rhs.len() {
                                        if ast_ty_is_signed_or_unsupported(src, ast, rhs[ti], next) {
                                            return true;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            false
        }
        TypeKind::Ref { inner, .. } | TypeKind::RawPtr { inner, .. } | TypeKind::Slice(inner) => {
            ast_ty_is_signed_or_unsupported(src, ast, *inner, next)
        }
        TypeKind::Array(elem, _) => ast_ty_is_signed_or_unsupported(src, ast, *elem, next),
        TypeKind::Tuple(elems) => {
            for ei in 0usize..elems.len() {
                if ast_ty_is_signed_or_unsupported(src, ast, elems[ei], next) {
                    return true;
                }
            }
            false
        }
        TypeKind::QualPath(_) | TypeKind::Splice(_) | TypeKind::Error => true,
        _ => false,
    }
}

fn match_ast_fn_in_file(
    src: &Vec<u8>,
    af: &AstFile,
    ast: &AstArena,
    type_name: &String,
    method_name: &String,
    out: &mut ExternEnsuresOut,
) -> bool with Alloc {
    let items = af.items;
    let src_sl = src.as_slice();
    for ii in 0u32..items.len() {
        let Option::Some(it) = ast.items.get(items.at(ii)) else { continue; };
        match &it.kind {
            ItemKind::Fn(f) => {
                if type_name.is_empty() && f.tail.where_preds.len() == 0usize {
                    if let DeclIdent::Ident(nsp) = &f.name {
                        let nm = span_slice_str(src_sl, *nsp);
                        if nm.as_str() == method_name.as_str() {
                            extract_fn_sig_ensures_meta(src_sl, ast, f, out);
                            return true;
                        }
                    }
                }
            }
            ItemKind::Impl(im) => {
                if !type_name.is_empty() && im.trait_ty.is_none() && im.where_preds.len() == 0usize {
                    let mut ty_matches = false;
                    if let Option::Some(st) = ast.types.get(im.self_ty) {
                        if let TypeKind::Path { path: tp, .. } = &st.kind {
                            if tp.segs.len() > 0usize {
                                let last_seg = &tp.segs[tp.segs.len() - 1usize];
                                if let PathSegKind::Ident(isp) = &last_seg.kind {
                                    if span_slice_str(src_sl, *isp).as_str() == type_name.as_str() {
                                        ty_matches = true;
                                    }
                                }
                            }
                        }
                    }
                    if ty_matches {
                        if ast_ty_is_signed_or_unsupported(src_sl, ast, im.self_ty, 16u32) {
                            continue;
                        }
                        for mi in 0usize..im.members.len() {
                            if let ImplMemberKind::Fn(f) = &im.members[mi].kind {
                                if f.tail.where_preds.len() > 0usize { continue; }
                                if let DeclIdent::Ident(nsp) = &f.name {
                                    if span_slice_str(src_sl, *nsp).as_str() == method_name.as_str() {
                                        extract_fn_sig_ensures_meta(src_sl, ast, f, out);
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn span_slice_str(src: &[u8], sp: Span) -> String with Alloc {
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo < hi && hi <= src.len() {
        let mut v: Vec<u8> = Vec::with_capacity(hi - lo);
        v.extend_from_slice(src.sub_slice(lo, hi));
        match String::from_utf8(v) {
            lang::result::Result::Ok(s) => s,
            lang::result::Result::Err(_) => String::new(),
        }
    } else {
        String::new()
    }
}

fn extract_fn_sig_ensures_meta(
    src: &[u8],
    ast: &AstArena,
    f: &FnItem,
    out: &mut ExternEnsuresOut,
) with Alloc {
    if f.params.self_param.is_some() {
        out.pnames.push(String::from_str("self"));
    }
    for pi in 0usize..f.params.params.len() {
        let vp = &f.params.params[pi];
        if vp.is_ghost { continue; }
        if ast_ty_is_signed_or_unsupported(src, ast, vp.ty, 16u32) {
            out.has_signed_sig = true;
        }
        let mut pnm = String::new();
        if let Option::Some(pat) = ast.pats.get(vp.pat) {
            if let PatKind::Ident { name, .. } = &pat.kind {
                pnm = span_slice_str(src, *name);
            }
        }
        out.pnames.push(pnm);
    }
    if let Option::Some(ret_ast) = &f.tail.ret {
        match ret_ast {
            RetTypeAst::Unnamed(rt) => {
                if ast_ty_is_signed_or_unsupported(src, ast, *rt, 16u32) {
                    out.has_signed_sig = true;
                }
            }
            RetTypeAst::Named(parts, _) => {
                for ri in 0usize..parts.len() {
                    if !parts[ri].is_ghost {
                        if ast_ty_is_signed_or_unsupported(src, ast, parts[ri].ty, 16u32) {
                            out.has_signed_sig = true;
                        }
                        if out.ret_nm.is_empty() {
                            let rn = span_slice_str(src, parts[ri].name);
                            if !rn.is_empty() {
                                out.ret_nm = rn;
                            }
                        }
                    }
                }
            }
        }
    }
    out.arity = u32::truncate(out.pnames.len());
    out.clauses = f.tail.clauses;
}

/// Splits ONLY top-level positive `BinOp::And` spines of an `ensures` clause (never recursing
/// into `Not`, `Implies`, `Eq`, `Ne`, or `Or`) so dropping an unlowerable conjunct is strictly
/// monotone weakening.
fn collect_top_pos_conjuncts(ast: &AstArena, eid: ExprId, out: &mut Vec<ExprId>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        out.push(eid);
        return;
    }
    if let Option::Some(ex) = ast.exprs.get(eid) {
        if let ExprKind::Binary { op: BinOp::And, lhs, rhs } = &ex.kind {
            collect_top_pos_conjuncts(ast, *lhs, out, fuel - 1u32);
            collect_top_pos_conjuncts(ast, *rhs, out, fuel - 1u32);
            return;
        }
    }
    out.push(eid);
}

/// Strictly all-or-nothing lowering of a single unsigned extern `ensures` expression.
fn lower_ext_ast_expr_simple(
    src: &Vec<u8>,
    ast: &AstArena,
    eid: ExprId,
    out: &mut ExternEnsuresOut,
    fuel: u32,
) -> Option<HirExprId> with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return Option::None;
    }
    let Option::Some(ex) = ast.exprs.get(eid) else { return Option::None; };
    let sp = HirLowerer::to_src_span(ex.span);
    let next = fuel - 1u32;
    let src_sl = src.as_slice();
    match &ex.kind {
        ExprKind::Lit(lit) => {
            match lit {
                LitAst::Bool(b) => {
                    return Option::Some(out.hir.alloc_expr(HirExprKind::LitBool(*b), out.ty_bool, HirMode::Ghost, HirHygieneMark::ROOT, sp));
                }
                LitAst::Int { neg, data } => {
                    if *neg {
                        return Option::None;
                    }
                    match data.suffix {
                        IntSuffix::I8 | IntSuffix::I16 | IntSuffix::I32 | IntSuffix::I64 | IntSuffix::Isize => {
                            return Option::None;
                        }
                        _ => {}
                    }
                    let (v, uns, suf) = HirLowerer::parse_int_lit_val(*neg, *data);
                    return Option::Some(out.hir.alloc_expr(HirExprKind::LitInt { value: v, unsigned: uns, suffixed: suf }, out.ty_u64, HirMode::Ghost, HirHygieneMark::ROOT, sp));
                }
                _ => {
                    return Option::None;
                }
            }
        }
        ExprKind::Path(tp) => {
            if tp.segs.len() == 1usize {
                if let PathSegKind::Ident(isp) = &tp.segs[0usize].kind {
                    let s = span_slice_str(src_sl, *isp);
                    if !out.ret_nm.is_empty() && s.as_str() == out.ret_nm.as_str() {
                        if let Option::Some(rl) = out.ret_lid {
                            return Option::Some(out.hir.alloc_expr(HirExprKind::Local(rl), out.ty_u64, HirMode::Ghost, HirHygieneMark::ROOT, sp));
                        }
                    }
                    for pi in 0usize..out.pnames.len() {
                        if pi < out.param_lids.len() && out.pnames[pi].as_str() == s.as_str() {
                            return Option::Some(out.hir.alloc_expr(HirExprKind::Local(out.param_lids[pi]), out.ty_u64, HirMode::Ghost, HirHygieneMark::ROOT, sp));
                        }
                    }
                }
            }
            return Option::None;
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            let Option::Some(hrecv) = lower_ext_ast_expr_simple(src, ast, *receiver, out, next) else {
                return Option::None;
            };
            let mname = span_slice_str(src_sl, *method);
            let mut hargs: Vec<(HirExprId, bool)> = Vec::with_capacity(args.len() + 1usize);
            hargs.push((hrecv, false));
            for ai in 0usize..args.len() {
                let Option::Some(ha) = lower_ext_ast_expr_simple(src, ast, args[ai].expr, out, next) else {
                    return Option::None;
                };
                hargs.push((ha, args[ai].is_ghost));
            }
            let hcallee = out.hir.alloc_expr(
                HirExprKind::Field {
                    base: hrecv,
                    field_index: 0usize,
                    field_name: Option::Some(Name::str1(mname.as_str())),
                    field_is_ghost: false,
                },
                out.ty_u64,
                HirMode::Ghost,
                HirHygieneMark::ROOT,
                sp.copy(),
            );
            return Option::Some(out.hir.alloc_expr(HirExprKind::CallValue { callee_expr: hcallee, args: hargs }, out.ty_u64, HirMode::Ghost, HirHygieneMark::ROOT, sp));
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let Option::Some(hl) = lower_ext_ast_expr_simple(src, ast, *lhs, out, next) else {
                return Option::None;
            };
            let Option::Some(hr) = lower_ext_ast_expr_simple(src, ast, *rhs, out, next) else {
                return Option::None;
            };
            let hop = match *op {
                BinOp::Add => HirBinOp::Add,
                BinOp::Sub => HirBinOp::Sub,
                BinOp::Mul => HirBinOp::Mul,
                BinOp::Eq => HirBinOp::Eq,
                BinOp::Ne => HirBinOp::Ne,
                BinOp::Lt => HirBinOp::Lt,
                BinOp::Le => HirBinOp::Le,
                BinOp::Gt => HirBinOp::Gt,
                BinOp::Ge => HirBinOp::Ge,
                BinOp::And => HirBinOp::And,
                BinOp::Or => HirBinOp::Or,
                BinOp::Implies => HirBinOp::Implies,
                _ => return Option::None,
            };
            return Option::Some(out.hir.alloc_expr(HirExprKind::Binary { op: hop, lhs: hl, rhs: hr, surf_tag: Option::None }, out.ty_bool, HirMode::Ghost, HirHygieneMark::ROOT, sp));
        }
        ExprKind::Unary { op, operand } => {
            if *op == UnOp::Not {
                let Option::Some(hi) = lower_ext_ast_expr_simple(src, ast, *operand, out, next) else {
                    return Option::None;
                };
                return Option::Some(out.hir.alloc_expr(HirExprKind::Unary { op: HirUnOp::Not, operand: hi, surf_tag: Option::None }, out.ty_bool, HirMode::Ghost, HirHygieneMark::ROOT, sp));
            }
            return Option::None;
        }
        _ => {
            return Option::None;
        }
    }
}

/// Lowers the declared `ensures` clauses of a single imported function/method signature from a
/// parsed dependency `.tl` file into `out` (`0` hardcoded library names, 6 single-word pointer args!).
pub fn lower_imported_extern_ensures_into(
    src: &Vec<u8>,
    af: &AstFile,
    ast: &AstArena,
    type_name: &String,
    method_name: &String,
    out: &mut ExternEnsuresOut,
) -> u8 with Alloc {
    if !match_ast_fn_in_file(src, af, ast, type_name, method_name, out) {
        return 1u8;
    }
    if out.has_signed_sig {
        return 3u8;
    }
    let clauses = out.clauses;
    if clauses.len() == 0u32 {
        return 2u8;
    }
    let dummy_sp = SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 };
    for pi in 0usize..out.pnames.len() {
        let nm = if out.pnames[pi].is_empty() { Name::str1("_") } else { Name::str1(out.pnames[pi].as_str()) };
        let lid = out.hir.alloc_local(
            nm,
            out.ty_u64,
            HirMode::Exec,
            Linearity::Discardable,
            false,
            false,
            false,
            HirHygieneMark::ROOT,
            dummy_sp.copy(),
        );
        out.param_lids.push(lid);
    }
    if !out.ret_nm.is_empty() {
        let rlid = out.hir.alloc_local(
            Name::str1(out.ret_nm.as_str()),
            out.ty_u64,
            HirMode::Exec,
            Linearity::Discardable,
            false,
            false,
            true,
            HirHygieneMark::ROOT,
            dummy_sp.copy(),
        );
        out.ret_lid = Option::Some(rlid);
    }
    for ci in 0u32..clauses.len() {
        if let Option::Some(c) = ast.clauses.get(clauses.at(ci)) {
            if c.kind == AstClauseKind::Ensures {
                let mut pos_cjs: Vec<ExprId> = Vec::new();
                collect_top_pos_conjuncts(ast, c.expr, &mut pos_cjs, 16u32);
                for ji in 0usize..pos_cjs.len() {
                    if let Option::Some(he) = lower_ext_ast_expr_simple(src, ast, pos_cjs[ji], out, 24u32) {
                        out.ens_exprs.push(he);
                    }
                }
            }
        }
    }
    if out.ens_exprs.len() > 0usize { 4u8 } else { 3u8 }
}
