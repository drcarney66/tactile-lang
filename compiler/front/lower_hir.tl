//! Typed AST-to-HIR lowering (`compiler/front/lower_hir.tl`).
//!
//! Lowers parsed `AstFile`/`AstArena`, resolved `ResolveMap`, and inferred `TypeTable`
//! into a well-formed `HirArena` ready for `check8::run_check8`, `elab::core_build`,
//! `ghost::emit`, and `model::{shape,dom,slice,obligations,emit}`.

use crate::hir::{
    ARRAY_LEN_UNKNOWN, AddsMask, FIELD_UNRESOLVED, BuiltinAttrKind, ClauseKind as HirClauseKind, EffectAtom as HirEffectAtom, HirArena,
    HirAttrId, HirAttrKind, HirBinOp, HirBodyId, HirByArg, HirByStep, HirClauseId, HirEffectRow,
    HirExprId, HirExprKind, HirFieldId, HirGenericId, HirGenericKind, HirHygieneMark, HirItemId,
    HirItemKind, HirLocalId, HirLoopId, HirMatchArm, HirMode, HirModId, HirPatId, HirPatKind,
    HirQuantBinder, HirRetPart, HirRowId, HirStmtId, HirStmtKind, HirTyId, HirType, HirUnOp,
    HirUnsupported, HirVariantId, IntKind, Linearity, LoanSetId, OpenScope as HirOpenScope, TryLowerKind,
    Visibility,
};
use crate::lex::{FileId, IntLitData, IntSuffix, LexOutput, Span, decode_str_literal};
use crate::parse::{
    ArgAst, AssertBy, AssignOp, AstArena, AstFile, AttrArgAst, AttrAst, BinOp, BlockId, BoundAst, CallJ,
    Clause as AstClause, ClauseKind as AstClauseKind, ClosureBody, DeclIdent, EffectMemberKind, EffectRefAst, ExprId,
    ExprKind, FieldDeclAst, FieldInitAst, FieldPatAst, FnItem, GenericArgAst, GenericParamAst,
    GhostBy, ImplItem, ImplMemberKind, ItemId, ItemKind, ItemMods, JArgAst, LawBody, LawItem,
    LitAst, OpenAst, PatElem, PatId, PatKind, PathSegKind, QuantBinder, RangeEndAst, RetTypeAst, RowAst,
    StmtId, StmtKind, StructBodyAst, TraitMemberKind, TupleFieldAst, TypeId, TypeKind, TypePathAst, UnOp, UseTree,
    UseTreeKind, VisAst,
};
use crate::resolve::{
    BuiltinAttr, DefId, DefKind, LocalId, OpenScope as ResOpenScope, PrimTyName, Resolution,
    ResolveMap,
};
use crate::types::{EffectAtom as RowAtom, GenericArgTy, IntTy, PrimTy, TyId, TyKind, TypeTable};
use derive::copy::derive;
use door::types::{DeclHash, Hint, HintKind, SourceSpan};
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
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
    /// `crate::..` paths of integer-typed consts and fns, for specifications lowered one file at a time.
    pub int_sigs: HashMap<String, IntKind>,
    /// `crate::..` paths of fns whose result is a `std` or `lang` type, whose methods are never the
    /// program's own.
    pub std_sigs: HashMap<String, bool>,
}

impl Drop for ExternOpenMap {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExternOpenMap { by_def, by_path, int_sigs, std_sigs } = self;
        let _ = (by_def, by_path, int_sigs, std_sigs);
    }
}

impl ExternOpenMap {
    /// Creates an empty cross-file / cross-crate `open(..)` table.
    pub fn new() -> ExternOpenMap {
        ExternOpenMap {
            by_def: HashMap::new(),
            by_path: HashMap::new(),
            int_sigs: HashMap::new(),
            std_sigs: HashMap::new(),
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

/// What a type path names, where its last segment alone would say something else.
#[derive(Copy, Clone)]
enum TypeUse {
    /// The struct or enum of this crate.
    Local(DefId),
    /// A definition of another crate: no item of this one.
    External,
    /// A type parameter.
    Param,
    /// A type alias of this crate without parameters: its body.
    Alias(TypeId),
    /// An associated type, or an alias with parameters: the lowering does not state these.
    Opaque,
}

/// Stateful AST -> HIR lowerer preserving module hierarchy, `open(..)` scopes,
/// contracts, `by` justification hints (`f` vs `f::body`), and typed bodies.
struct HirLowerer {
    src: Vec<u8>,
    hir: HirArena,
    current_file_ids: Vec<FileId>,
    def_info_idx: HashMap<DefId, usize>,
    /// Each definition by the span of the name it declares.
    span_defs: HashMap<(u32, u32, u32), DefId>,
    /// Expressions whose value a function body returns as it builds it.
    returned: HashMap<ExprId, bool>,
    /// The function whose body is being lowered.
    current_fn: Option<HirItemId>,
    /// Functions that give the library values of their type parameters' types.
    handing_out: Vec<HirItemId>,
    /// Calls of the unit's generic functions: the call, its caller and callee, the unit types the
    /// callee is instantiated with, and whether type parameters of the caller are among them.
    generic_calls: Vec<(HirExprId, HirItemId, HirItemId, Vec<String>, bool)>,
    def_names: HashMap<DefId, String>,
    /// The resolver's meaning of each type path, so that same-named items are told apart.
    type_res: HashMap<TypeId, Resolution>,
    import_paths: HashMap<String, String>,
    def_to_item: HashMap<DefId, HirItemId>,
    type_uses: HashMap<TypeId, TypeUse>,
    /// External enums whose items are being built, innermost last.
    enums_in_progress: Vec<DefId>,
    variant_info: HashMap<DefId, (DefId, u32)>,
    ext_enum_by_name: HashMap<String, HirItemId>,
    ext_struct_items: HashMap<String, HirItemId>,
    name_to_item: HashMap<String, HirItemId>,
    /// `TypeTable.effect_aliases`: a row naming one names its members.
    effect_aliases: Vec<(String, Vec<String>)>,
    /// `TypeTable::impl_trait_rows`.
    impl_trait_rows: Vec<(u32, String, bool, bool)>,
    /// `TypeTable.shared_effects`: names a row from elsewhere cannot be told by.
    shared_effects: Vec<String>,
    /// The `effect E = ..` members of the `impl` being lowered, for `Self::E` in its rows.
    impl_effects: Vec<(String, Vec<String>)>,
    /// The item standing for each effect that rows name but these files do not declare.
    effect_names: HashMap<String, HirItemId>,
    tactic_name_to_item: HashMap<String, HirItemId>,
    method_to_item: HashMap<String, HirItemId>,
    trait_method_to_item: HashMap<String, HirItemId>,
    item_to_type_key: HashMap<HirItemId, String>,
    impl_member_items: HashMap<u64, HirItemId>,
    /// The inherent methods of the unit by definition.
    method_defs: HashMap<DefId, HirItemId>,
    ghost_type_names: HashMap<String, bool>,
    /// Traits declared by the unit: a call through one by path has no code.
    local_trait_names: HashMap<String, bool>,
    /// Structs, enums and type aliases of the unit and the default methods of its traits: a call
    /// by path on such a type that resolves to no item has no code either.
    local_type_names: HashMap<String, bool>,
    local_default_names: HashMap<String, bool>,
    /// `(trait, method, div, trap)` rows of the traits declared in the files being lowered.
    trait_rows: Vec<(String, String, bool, bool)>,
    /// Methods of blanket trait `impl`s, which a call on any type may reach.
    blanket_methods: HashMap<String, bool>,
    /// Each trait `impl` method of this unit with the name of the type it is implemented for.
    impl_methods_by_self: Vec<(String, String, HirItemId)>,
    /// By item index, the `Self` of each method of `impl_methods_by_self`.
    method_self_defs: HashMap<u32, DefId>,
    /// How many closure bodies enclose the expression being lowered.
    closure_depth: u32,
    /// The type parameters of the impl being lowered that are proper parts of its `Self`, and
    /// whether that `Self` is a reference.
    shrink_params: Vec<HirGenericId>,
    shrink_self_is_ref: bool,
    /// The unit has `comptime` items, whose names are not resolved.
    unit_has_expansions: bool,
    /// Structs and enums of the unit that derive or implement `Copy` or `Clone`.
    local_copy_names: HashMap<String, bool>,
    extern_stub_items: HashMap<String, HirItemId>,
    local_elem_ty: HashMap<u32, HirTyId>,
    fn_ret_elem_ty: HashMap<u32, HirTyId>,
    field_elem_ty: HashMap<u64, HirTyId>,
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
    /// AST clauses some item kept (`record_unchecked_contracts` handles the rest).
    lowered_clauses: HashMap<u32, bool>,
    /// While lowering later or-pattern alternatives: first local id of the first alternative
    /// (`u32::MAX` when not inside one).
    or_reuse_floor: u32,
    /// Enclosing labels and the loop ids they name (`u32::MAX` for a labeled block).
    label_stack: Vec<(String, u32)>,
    /// Lowering the body of a `ghost fn` or `law` item (see `HirUnsupported::ghost_item`).
    in_ghost_item: bool,
    /// `TypeTable::array_len_vals`: evaluated array lengths by length expression.
    array_len_vals: HashMap<ExprId, u64>,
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
            span_defs: HashMap::new(),
            returned: HashMap::new(),
            current_fn: Option::None,
            handing_out: Vec::new(),
            generic_calls: Vec::new(),
            def_names: HashMap::new(),
            type_res: HashMap::new(),
            import_paths: HashMap::new(),
            def_to_item: HashMap::new(),
            type_uses: HashMap::new(),
            enums_in_progress: Vec::new(),
            variant_info: HashMap::new(),
            ext_enum_by_name: HashMap::new(),
            ext_struct_items: HashMap::new(),
            name_to_item: HashMap::new(),
            effect_aliases: Vec::new(),
            impl_trait_rows: Vec::new(),
            shared_effects: Vec::new(),
            impl_effects: Vec::new(),
            effect_names: HashMap::new(),
            tactic_name_to_item: HashMap::new(),
            method_to_item: HashMap::new(),
            trait_method_to_item: HashMap::new(),
            item_to_type_key: HashMap::new(),
            impl_member_items: HashMap::new(),
            method_defs: HashMap::new(),
            ghost_type_names: HashMap::new(),
            local_trait_names: HashMap::new(),
            local_type_names: HashMap::new(),
            local_default_names: HashMap::new(),
            trait_rows: Vec::new(),
            blanket_methods: HashMap::new(),
            impl_methods_by_self: Vec::new(),
            method_self_defs: HashMap::new(),
            closure_depth: 0u32,
            shrink_params: Vec::new(),
            shrink_self_is_ref: false,
            unit_has_expansions: false,
            local_copy_names: HashMap::new(),
            extern_stub_items: HashMap::new(),
            local_elem_ty: HashMap::new(),
            fn_ret_elem_ty: HashMap::new(),
            field_elem_ty: HashMap::new(),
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
            lowered_clauses: HashMap::new(),
            or_reuse_floor: u32::MAX,
            label_stack: Vec::new(),
            in_ghost_item: false,
            array_len_vals: HashMap::new(),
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
                members: Vec::new(),
                assoc_effects: Vec::new(),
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

    /// The first `#[kernel]` attribute in `attrs`.
    fn kernel_attr(&self, attrs: IdRange<AttrAst>, ast: &AstArena, res_map: &ResolveMap) -> Option<Id<AttrAst>> with Alloc {
        for i in 0u32..attrs.len() {
            let aid = attrs.at(i);
            let Option::Some(a) = ast.attrs.get(aid) else { continue; };
            let builtin = match res_map.attr_res.get(&aid) {
                Option::Some(Resolution::BuiltinAttr(ba)) => match ba {
                    BuiltinAttr::Kernel => true,
                    _ => false,
                },
                _ => false,
            };
            let named = a.path.segs.len() >= 1usize
                && self.path_seg_text(&a.path.segs[a.path.segs.len() - 1usize]).as_str() == "kernel";
            if builtin || named {
                return Option::Some(aid);
            }
        }
        Option::None
    }

    /// Records a `#[kernel]` bodiless `ghost fn` in `HirArena::kernel_items`, or, with a second
    /// argument `contract`, in `HirArena::lean_items`.
    fn record_kernel_item(
        &mut self,
        hir_id: HirItemId,
        attrs: IdRange<AttrAst>,
        ast: &AstArena,
        res_map: &ResolveMap,
    ) with Alloc {
        let Option::Some(lean_name) = self.kernel_lean_name(attrs, ast, res_map) else { return; };
        if self.kernel_is_contract(attrs, ast, res_map) {
            self.hir.lean_items.push((hir_id, lean_name));
        } else {
            self.hir.kernel_items.push((hir_id, lean_name));
        }
    }

    /// Whether the `#[kernel]` attribute's second argument is the word `contract`.
    fn kernel_is_contract(&self, attrs: IdRange<AttrAst>, ast: &AstArena, res_map: &ResolveMap) -> bool with Alloc {
        let Option::Some(aid) = self.kernel_attr(attrs, ast, res_map) else { return false; };
        let Option::Some(a) = ast.attrs.get(aid) else { return false; };
        let Option::Some(args) = &a.args else { return false; };
        if args.len() != 2usize { return false; }
        let AttrArgAst::Pos(eid) = &args[1usize] else { return false; };
        let Option::Some(ex) = ast.exprs.get(*eid) else { return false; };
        self.span_text(ex.span).as_str() == "contract"
    }

    /// The Lean name of the `#[kernel]` attribute in `attrs`, if there is one: the literal text
    /// between the quotes (empty without a string argument). It is validated before any use
    /// (`driver::kernel_cert`).
    fn kernel_lean_name(&self, attrs: IdRange<AttrAst>, ast: &AstArena, res_map: &ResolveMap) -> Option<String> with Alloc {
        let Option::Some(aid) = self.kernel_attr(attrs, ast, res_map) else { return Option::None; };
        let Option::Some(a) = ast.attrs.get(aid) else { return Option::None; };
        let mut lean_name = String::new();
        if let Option::Some(args) = &a.args {
            if args.len() >= 1usize {
                if let AttrArgAst::Pos(eid) = &args[0usize] {
                    if let Option::Some(ex) = ast.exprs.get(*eid) {
                        let lit_span = match &ex.kind {
                            ExprKind::Lit(LitAst::Str(sp)) => Option::Some(*sp),
                            ExprKind::Lit(LitAst::RawStr { span, .. }) => Option::Some(*span),
                            _ => Option::None,
                        };
                        if let Option::Some(sp) = lit_span {
                            // The text between the quotes, taken verbatim (`"x"` or `r#"x"#`);
                            // escapes are not Lean identifiers and are rejected by name validation.
                            let raw = self.span_text(sp);
                            let bs = raw.as_bytes();
                            let n = bs.len();
                            let mut lo = 0usize;
                            let mut hi = n;
                            while lo < hi && bs[lo] != b'"' decreases hi - lo { lo += 1usize; }
                            while hi > lo && bs[hi - 1usize] != b'"' decreases hi - lo { hi -= 1usize; }
                            if hi >= lo + 2usize {
                                for k in (lo + 1usize)..(hi - 1usize) {
                                    lean_name.push(bs[k] as char);
                                }
                            } else {
                                lean_name = raw.clone();
                            }
                        }
                    }
                }
            }
        }
        Option::Some(lean_name)
    }

    /// Records a `#[kernel]` spec declared as `name` in `scope` (a trait, or nothing for a function
    /// body), where it never becomes an item and so cannot be bound.
    fn record_unbound_kernel_spec(
        &mut self,
        scope: &str,
        name: &DeclIdent,
        attrs: IdRange<AttrAst>,
        ast: &AstArena,
        res_map: &ResolveMap,
    ) with Alloc {
        let Option::Some(lean_name) = self.kernel_lean_name(attrs, ast, res_map) else { return; };
        let (_, s, _) = self.decl_name(name);
        let mut full = String::from_str(scope);
        if !scope.is_empty() { full.push_str("::"); }
        full.push_str(s.as_str());
        self.hir.unbound_kernel_specs.push((full, lean_name));
    }

    /// Records what lowering drops, for verification to refuse: contract clauses (other than
    /// `requires`) that no item keeps (trait members, local items, `asm fn`, effect operations,
    /// handlers), and `#[kernel]` specs declared where they never become items. Nothing checks any
    /// of these. `file_srcs` pairs with `current_file_ids`; empty when `src` covers every file.
    fn record_unchecked_contracts(
        &mut self,
        file_srcs: &[String],
        ast: &AstArena,
        res_map: &ResolveMap,
    ) with Alloc {
        let mut root: HashMap<u32, usize> = HashMap::new();
        for fi in 0usize..self.current_file_ids.len() {
            let _ = root.insert(self.current_file_ids[fi].0, fi);
        }
        // Spans whose clauses are not this program's claims: trait law members (proven through the
        // implementations' laws).
        let mut skip: Vec<Span> = Vec::new();
        for ii in 0usize..ast.items.len() {
            let iid: ItemId = Id::from_raw(u32::truncate(ii));
            let Option::Some(it) = ast.items.get(iid) else { continue; };
            let ItemKind::Trait(tr) = &it.kind else { continue; };
            if !root.contains_key(&it.span.file.0) { continue; }
            let (_, trait_name, _) = self.decl_name(&tr.name);
            for mi in 0usize..tr.members.len() {
                let mem = &tr.members[mi];
                match &mem.kind {
                    TraitMemberKind::Law(_) => { skip.push(mem.span); }
                    TraitMemberKind::Fn(f) => {
                        if f.body.is_none() {
                            self.record_unbound_kernel_spec(trait_name.as_str(), &f.name, mem.meta.attrs, ast, res_map);
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut unchecked: Vec<Span> = Vec::new();
        for si in 0usize..ast.stmts.len() {
            let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(si))) else { continue; };
            let StmtKind::LocalItem(iid) = &st.kind else { continue; };
            if !root.contains_key(&st.span.file.0) { continue; }
            if let Option::Some(name) = res_map.shadowing_items.get(iid) {
                let what = "an item declared in a function body is not resolved, so a use would mean the other declaration of";
                self.note_unsupported_name(what, name.as_str(), HirLowerer::to_src_span(st.span));
            }
            let Option::Some(it) = ast.items.get(*iid) else { continue; };
            match &it.kind {
                ItemKind::Fn(f) => {
                    if f.body.is_none() {
                        self.record_unbound_kernel_spec("", &f.name, it.meta.attrs, ast, res_map);
                    }
                }
                ItemKind::Struct(s) => {
                    for i in 0usize..s.invariants.len() { unchecked.push(s.invariants[i].span); }
                }
                _ => {}
            }
        }
        // Closure clauses, `ok_if` and `exits` are lowered but nothing proves them.
        let mut closure_clauses: HashMap<u32, bool> = HashMap::new();
        for ei in 0usize..ast.exprs.len() {
            let Option::Some(ex) = ast.exprs.get(Id::from_raw(u32::truncate(ei))) else { continue; };
            let ExprKind::Closure { body, .. } = &ex.kind else { continue; };
            let ClosureBody::TypedBlock { clauses, .. } = body else { continue; };
            for i in 0u32..clauses.len() {
                let _ = closure_clauses.insert(clauses.at(i).index(), true);
            }
        }
        for ci in 0usize..ast.clauses.len() {
            let ri = u32::truncate(ci);
            let Option::Some(cl) = ast.clauses.get(Id::from_raw(ri)) else { continue; };
            if let AstClauseKind::Requires = cl.kind { continue; }
            let never_proven = match cl.kind {
                AstClauseKind::OkIf => true,
                AstClauseKind::Exits => true,
                _ => closure_clauses.contains_key(&ri),
            };
            if !never_proven && self.lowered_clauses.contains_key(&ri) { continue; }
            if !root.contains_key(&cl.span.file.0) { continue; }
            let mut skipped = false;
            for k in 0usize..skip.len() {
                if skip[k].file.0 == cl.span.file.0 && skip[k].lo <= cl.span.lo && cl.span.hi <= skip[k].hi {
                    skipped = true;
                }
            }
            if !skipped { unchecked.push(cl.span); }
        }
        let mut cur_file = usize::MAX;
        for i in 0usize..unchecked.len() {
            let sp = unchecked[i];
            let Option::Some(fi) = root.get(&sp.file.0) else { continue; };
            self.switch_source(file_srcs, *fi, &mut cur_file);
            let line = self.line_of(sp);
            self.hir.unchecked_contracts.push(line);
        }
    }

    /// Records the line of each body that may owe an obligation and that no verifier reaches: a
    /// trait default, a local `fn`, an effect helper, and ghost code other than the `fn`s and
    /// `const`s at the top of a file and the methods of an inherent `impl` there.
    fn record_unverified_bodies(
        &mut self,
        file_srcs: &[String],
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        extern_open: &ExternOpenMap,
    ) with Alloc {
        let mut root: HashMap<u32, usize> = HashMap::new();
        for fi in 0usize..self.current_file_ids.len() {
            let _ = root.insert(self.current_file_ids[fi].0, fi);
        }
        let mut top: HashMap<u32, bool> = HashMap::new();
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for ii in 0u32..items.len() { let _ = top.insert(items.at(ii).index(), true); }
        }
        let mut ghost_mods: Vec<Span> = Vec::new();
        for ii in 0usize..ast.items.len() {
            let iid: ItemId = Id::from_raw(u32::truncate(ii));
            let Option::Some(it) = ast.items.get(iid) else { continue; };
            if let ItemKind::Mod(_) = &it.kind {
                if it.mods.ghost_span.is_some() { ghost_mods.push(it.span); }
            }
        }
        // Each body with whether it declares an `ensures`.
        let mut bodies: Vec<(Span, bool)> = Vec::new();
        for ii in 0usize..ast.items.len() {
            let iid: ItemId = Id::from_raw(u32::truncate(ii));
            let Option::Some(it) = ast.items.get(iid) else { continue; };
            if !root.contains_key(&it.span.file.0) { continue; }
            let at_top = top.contains_key(&iid.index());
            let in_ghost = it.mods.ghost_span.is_some() || span_in_any(it.span, &ghost_mods);
            match &it.kind {
                ItemKind::Fn(f) => { if in_ghost && !at_top && f.body.is_some() { bodies.push((it.span, declares_ensures(ast, f))); } }
                ItemKind::Const(_) => { if in_ghost && !at_top { bodies.push((it.span, false)); } }
                ItemKind::Trait(tr) => {
                    for mi in 0usize..tr.members.len() {
                        match &tr.members[mi].kind {
                            TraitMemberKind::Fn(f) => { if f.body.is_some() { bodies.push((tr.members[mi].span, declares_ensures(ast, f))); } }
                            TraitMemberKind::AssocConst { default_val, .. } => {
                                if default_val.is_some() { bodies.push((tr.members[mi].span, false)); }
                            }
                            _ => {}
                        }
                    }
                }
                ItemKind::Impl(imp) => {
                    let by_path = match ast.types.get(imp.self_ty) {
                        Option::Some(t) => match &t.kind { TypeKind::Path { .. } => true, _ => false },
                        Option::None => false,
                    };
                    let elaborated = at_top && imp.trait_ty.is_none() && by_path;
                    let impl_ghost = in_ghost || self.is_impl_ghost(&it.mods, imp, ast, res_map, extern_open);
                    for mi in 0usize..imp.members.len() {
                        let mem = &imp.members[mi];
                        let mem_ghost = impl_ghost || mem.mods.ghost_span.is_some();
                        match &mem.kind {
                            ImplMemberKind::Fn(f) => {
                                // The specification path reads only a method marked `ghost` as one.
                                let read = elaborated && mem.mods.ghost_span.is_some();
                                if mem_ghost && !read && f.body.is_some() { bodies.push((mem.span, declares_ensures(ast, f))); }
                            }
                            ImplMemberKind::AssocConstDef { .. } => { if mem_ghost { bodies.push((mem.span, false)); } }
                            _ => {}
                        }
                    }
                }
                ItemKind::Effect(ef) => {
                    for mi in 0usize..ef.members.len() {
                        if let EffectMemberKind::GhostFn { func, .. } = &ef.members[mi].kind {
                            if func.body.is_some() { bodies.push((ef.members[mi].span, declares_ensures(ast, func))); }
                        }
                    }
                }
                _ => {}
            }
        }
        // Core0 lowers only items, so a local `fn` is never walked either.
        for si in 0usize..ast.stmts.len() {
            let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(si))) else { continue; };
            let StmtKind::LocalItem(iid) = &st.kind else { continue; };
            if !root.contains_key(&st.span.file.0) { continue; }
            let Option::Some(it) = ast.items.get(*iid) else { continue; };
            if let ItemKind::Fn(f) = &it.kind {
                if f.body.is_some() { bodies.push((it.span, declares_ensures(ast, f))); }
            }
        }
        let mut cur_file = usize::MAX;
        for i in 0usize..bodies.len() {
            let (sp, ensured) = bodies[i];
            let Option::Some(fi) = root.get(&sp.file.0) else { continue; };
            if !(ensured || may_owe(ast, sp)) { continue; }
            self.switch_source(file_srcs, *fi, &mut cur_file);
            let line = self.line_of(sp);
            self.hir.unverified_bodies.push((line, ((sp.file.0 as u64) << 32u32) | (sp.lo as u64)));
        }
    }

    /// Makes `src` the source of root file `fi`, when the files have separate sources.
    fn switch_source(&mut self, file_srcs: &[String], fi: usize, cur_file: &mut usize) with Alloc {
        if fi < file_srcs.len() && fi != *cur_file {
            self.src.clear();
            self.src.extend_from_slice(file_srcs[fi].as_bytes());
            *cur_file = fi;
        }
    }

    /// 1-based line of `sp` in the current source (`SourceSpan::line` is not filled by lowering).
    fn line_of(&self, sp: Span) -> u32 {
        let mut line = 1u32;
        let end = if (sp.lo as usize) < self.src.len() { sp.lo as usize } else { self.src.len() };
        for i in 0usize..end {
            if self.src[i] == b'\n' { line = line.wrapping_add(1u32); }
        }
        line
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

    fn is_int_type_name(name: &str) -> bool {
        name == "u8" || name == "u16" || name == "u32" || name == "u64" || name == "usize"
            || name == "i8" || name == "i16" || name == "i32" || name == "i64" || name == "isize"
    }

    /// Integer methods the back ends implement directly.
    fn is_int_method_name(name: &str) -> bool {
        name == "wrapping_add" || name == "wrapping_sub" || name == "wrapping_mul" || name == "wrapping_div"
            || name == "wrapping_rem" || name == "wrapping_neg" || name == "wrapping_shl" || name == "wrapping_shr"
            || name == "saturating_add" || name == "saturating_sub" || name == "cast_signed" || name == "cast_unsigned"
            || name == "eq" || name == "ne" || name == "copy" || name == "clone"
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

    /// Records that the items added since the last call come from file `fi`.
    fn note_item_files(&mut self, fi: usize) with Alloc {
        while self.hir.item_files.len() < self.hir.items.len()
            decreases self.hir.items.len() - self.hir.item_files.len()
        {
            self.hir.item_files.push(u32::truncate(fi));
        }
        while self.hir.unsupported_files.len() < self.hir.unsupported.len()
            decreases self.hir.unsupported.len() - self.hir.unsupported_files.len()
        {
            self.hir.unsupported_files.push(u32::truncate(fi));
        }
    }

    /// Records where function item `id` is named, by which a `--file` run links calls to it.
    fn note_fn_name_site(&mut self, di: &DeclIdent, id: HirItemId) with Alloc {
        if let DeclIdent::Ident(sp) = di { self.hir.fn_name_sites.push((sp.lo, id)); }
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

    fn lower_vis(v: &VisAst) -> Visibility {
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

    /// The type arguments of the last segment, which consumers bind to the item's parameters by
    /// position. Arguments that are all type parameters of the caller are left out (the value's
    /// type says nothing about them); beside one that is not, they keep their places.
    fn lower_path_generic_args(&mut self, tp: &TypePathAst, ast: &AstArena, next: u32) -> Vec<HirTyId> with Alloc
        decreases next
    {
        let mut args: Vec<HirTyId> = Vec::new();
        let mut known: Vec<HirTyId> = Vec::new();
        let mut positional = false;
        if tp.segs.len() > 0usize {
            if let Option::Some(gargs) = &tp.segs[tp.segs.len() - 1usize].args {
                for gi in 0usize..gargs.len() {
                    if let GenericArgAst::TypeOrRow(ts, _) = &gargs[gi] {
                        if ts.len() == 1usize {
                            let at = self.lower_type_from_ast(ts[0usize], ast, next);
                            args.push(at);
                            let is_gp = match self.hir.ty(at) { HirType::GenericParam(_) => true, _ => false };
                            if !is_gp {
                                known.push(at);
                                if at != self.ty_error { positional = true; }
                            }
                        }
                    }
                }
            }
        }
        if positional { args } else { known }
    }

    fn is_extern_stub(&self, iid: HirItemId) -> bool {
        (iid.index() as usize) < self.hir.items.len() && self.hir.items[iid.index() as usize].parent_mod.0 == u32::MAX
    }

    /// The type aliases of `items` and their `#[prim]`/`#[kernel]` types, which paths name as
    /// written (`Option::None`).
    fn collect_type_decls(
        &self, items: IdRange<crate::parse::Item>, ast: &AstArena, res_map: &ResolveMap,
        out: &mut HashMap<DefId, Option<TypeUse>>, limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        for i in 0u32..items.len() {
            let iid = items.at(i);
            let Option::Some(it) = ast.items.get(iid) else { continue; };
            if let ItemKind::Mod(m) = &it.kind {
                if let Option::Some(ib) = &m.inline_body { self.collect_type_decls(ib.items, ast, res_map, out, limit - 1u32); }
                continue;
            }
            let Option::Some(d) = res_map.def_for_item(iid) else { continue; };
            match &it.kind {
                ItemKind::TypeAlias(ta) => {
                    let mut u: Option<TypeUse> = Option::None;
                    if !self.has_kernel_or_prim_attr(it.meta.attrs, ast, res_map) {
                        if let Option::Some(body) = ta.aliased {
                            u = Option::Some(if ta.generics.len() == 0usize { TypeUse::Alias(body) } else { TypeUse::Opaque });
                        }
                    }
                    let _ = out.insert(d, u);
                }
                ItemKind::Struct(_) | ItemKind::Enum(_) => {
                    if self.has_kernel_or_prim_attr(it.meta.attrs, ast, res_map) { let _ = out.insert(d, Option::None); }
                }
                _ => {}
            }
        }
    }

    /// Records, for each type path its resolution tells more about than its last segment does,
    /// what it names.
    fn record_type_uses(&mut self, files: &[AstFile], ast: &AstArena, res_map: &ResolveMap) with Alloc {
        let mut decls = HashMap::<DefId, Option<TypeUse>>::new();
        for fi in 0usize..files.len() {
            self.collect_type_decls(files[fi].items, ast, res_map, &mut decls, 32u32);
        }
        for ti in 0usize..ast.types.len() {
            let tid = TypeId::from_raw(u32::truncate(ti));
            let Option::Some(res) = res_map.type_res.get(&tid) else { continue; };
            let Resolution::Def(dk, did) = res else {
                // A path through a type (`S::Out`, `Self::Out`) that the resolver does not follow
                // names no item: its last segment alone would name an unrelated one.
                if *res == Resolution::Err {
                    if let Option::Some(t) = ast.types.get(tid) {
                        if let TypeKind::Path { path: tp, .. } = &t.kind {
                            if tp.segs.len() > 1usize { let _ = self.type_uses.insert(tid, TypeUse::Opaque); }
                        }
                    }
                }
                continue;
            };
            let local = match self.lookup_def_info_idx(*did) {
                Option::Some(i) => self.is_local_file(res_map.defs[i].span.file),
                Option::None => false,
            };
            let u = match *dk {
                DefKind::GenericTypeParam => TypeUse::Param,
                DefKind::AssocType => TypeUse::Opaque,
                k => if !local {
                    TypeUse::External
                } else {
                    match decls.get(did) {
                        Option::Some(Option::Some(u)) => *u,
                        Option::Some(Option::None) => continue,
                        Option::None => if k == DefKind::Struct || k == DefKind::Enum { TypeUse::Local(*did) } else { continue },
                    }
                },
            };
            let _ = self.type_uses.insert(tid, u);
        }
    }

    /// Whether `t` has a part the lowering could not state.
    fn ty_has_error(&self, t: HirTyId, fuel: u32) -> bool with Alloc decreases fuel {
        if fuel == 0u32 || (t.index() as usize) >= self.hir.types.len() { return false; }
        let next = fuel - 1u32;
        match self.hir.ty(t) {
            HirType::Error => true,
            HirType::Slice(e) | HirType::Array { elem: e, .. } | HirType::Ref { inner: e, .. } | HirType::MutRef(e)
            | HirType::RawPtr { inner: e, .. } => self.ty_has_error(*e, next),
            HirType::Tuple(ts) | HirType::Adt { args: ts, .. } => {
                let mut found = false;
                for i in 0usize..ts.len() {
                    if self.ty_has_error(ts[i], next) { found = true; }
                }
                found
            }
            _ => false,
        }
    }

    /// Binds the parameter names of `generics` to `ids`, as `register_type_and_effect_generics`
    /// allotted them.
    fn rebind_generics(&mut self, generics: &Vec<GenericParamAst>, ids: &Vec<HirGenericId>) with Alloc {
        let mut k = 0usize;
        for gi in 0usize..generics.len() {
            match &generics[gi] {
                GenericParamAst::Effect { name, .. } => {
                    let s = self.span_text(*name);
                    if !s.is_empty() && !self.effect_params.contains_key(&s) && k < ids.len() {
                        let _ = self.effect_params.insert(s, ids[k]);
                        k += 1usize;
                    }
                }
                GenericParamAst::Type { name, .. } => {
                    let s = self.span_text(*name);
                    if !s.is_empty() && !self.type_params.contains_key(&s) && k < ids.len() {
                        let _ = self.type_params.insert(s, ids[k]);
                        self.type_param_list.push(ids[k]);
                        k += 1usize;
                    }
                }
                GenericParamAst::Const { .. } | GenericParamAst::Label(_) | GenericParamAst::Splice(_) => {}
            }
        }
    }

    /// Lowers again each struct or variant field of `items` whose type the first pass could not
    /// state, now that every type has its item.
    fn relower_forward_fields(
        &mut self, items: IdRange<crate::parse::Item>, ast: &AstArena, res_map: &ResolveMap, limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        for i in 0u32..items.len() {
            let iid = items.at(i);
            let Option::Some(it) = ast.items.get(iid) else { continue; };
            if let ItemKind::Mod(m) = &it.kind {
                if let Option::Some(ib) = &m.inline_body { self.relower_forward_fields(ib.items, ast, res_map, limit - 1u32); }
                continue;
            }
            let Option::Some(d) = res_map.def_for_item(iid) else { continue; };
            let Option::Some(hid_ref) = self.def_to_item.get(&d) else { continue; };
            let hid = *hid_ref;
            if (hid.index() as usize) >= self.hir.items.len() { continue; }
            let ids = self.hir.items[hid.index() as usize].generics.clone();
            match &it.kind {
                ItemKind::Struct(st) => {
                    let Option::Some(fids) = self.struct_field_ids(hid) else { continue; };
                    self.clear_generic_params();
                    self.rebind_generics(&st.generics, &ids);
                    let tys = body_field_tys(&st.body);
                    let record = match &st.body { StructBodyAst::Record(_) => true, _ => false };
                    for k in 0usize..fids.len() {
                        if k >= tys.len() { break; }
                        if self.relower_field(fids[k], tys[k], ast) && record {
                            if let Option::Some(el) = self.ast_type_single_arg(tys[k], ast, 4u32) {
                                let _ = self.field_elem_ty.insert(((hid.index() as u64) << 32u32) | (k as u64), el);
                            }
                        }
                    }
                    self.clear_generic_params();
                }
                ItemKind::Enum(en) => {
                    self.clear_generic_params();
                    self.rebind_generics(&en.generics, &ids);
                    for vi in 0usize..en.variants.len() {
                        let fids = self.variant_field_ids(hid, u32::truncate(vi));
                        let tys = body_field_tys(&en.variants[vi].body);
                        for k in 0usize..fids.len() {
                            if k >= tys.len() { break; }
                            let _ = self.relower_field(fids[k], tys[k], ast);
                        }
                    }
                    self.clear_generic_params();
                }
                _ => {}
            }
        }
    }

    /// Lowers the field `fid` again from `ty` if its type has a part not stated.
    fn relower_field(&mut self, fid: HirFieldId, ty: TypeId, ast: &AstArena) -> bool with Alloc {
        if (fid.index() as usize) >= self.hir.fields.len() || !self.ty_has_error(self.hir.fields[fid.index() as usize].ty, 16u32) {
            return false;
        }
        let t = self.lower_type_from_ast(ty, ast, 12u32);
        self.hir.fields[fid.index() as usize].ty = t;
        true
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
                    let mut external = false;
                    let type_use = match self.type_uses.get(&tid) {
                        Option::Some(u) => Option::Some(*u),
                        Option::None => Option::None,
                    };
                    if let Option::Some(u) = type_use {
                        match u {
                            TypeUse::Alias(body) => return self.lower_type_from_ast(body, ast, next),
                            TypeUse::Opaque => return self.ty_error,
                            TypeUse::Local(did) => {
                                // One declared later is lowered again once every type has its item.
                                let Option::Some(iid_ref) = self.def_to_item.get(&did) else { return self.ty_error; };
                                let iid = *iid_ref;
                                let args = self.lower_path_generic_args(tp, ast, next);
                                return self.hir.alloc_ty(HirType::Adt { item: iid, args });
                            }
                            TypeUse::Param => {
                                if tp.segs.len() == 1usize {
                                    let nm = self.seg_text(&tp.segs[0usize]);
                                    if let Option::Some(gid) = self.type_params.get(&nm) {
                                        return self.hir.alloc_ty(HirType::GenericParam(*gid));
                                    }
                                }
                                return self.ty_error;
                            }
                            TypeUse::External => external = true,
                        }
                    }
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
                        if tp.segs.len() == 1usize && !external {
                            if let Option::Some(gid) = self.type_params.get(&last) {
                                return self.hir.alloc_ty(HirType::GenericParam(*gid));
                            }
                        }
                        // The declaration the resolver chose: names alone would take the first
                        // of several same-named items.
                        let mut elsewhere = false;
                        if let Option::Some(Resolution::Def(DefKind::Struct | DefKind::Enum | DefKind::TypeAlias | DefKind::AssocType, d)) = self.type_res.get(&tid) {
                            if let Option::Some(iid_ref) = self.def_to_item.get(d) {
                                let iid = *iid_ref;
                                let args = self.lower_path_generic_args(tp, ast, next);
                                return self.hir.alloc_ty(HirType::Adt { item: iid, args });
                            }
                            if self.def_info_idx.contains_key(d) {
                                return self.ty_error;
                            }
                            elsewhere = true;
                        }
                        if !elsewhere && !(tp.segs.len() == 1usize && self.import_paths.contains_key(&last)) {
                            if let Option::Some(iid_ref) = self.name_to_item.get(&last) {
                                let iid = *iid_ref;
                                // Another crate's type is never an item of this one, however it is named.
                                if !external || self.is_extern_stub(iid) {
                                    let args = self.lower_path_generic_args(tp, ast, next);
                                    return self.hir.alloc_ty(HirType::Adt { item: iid, args });
                                }
                            }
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
                    let n = self.array_len(*len_expr, ast);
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

    /// The type of a payload of an enum declared in another crate; `depth` bounds how many
    /// further enums it may bring in.
    fn lower_enum_field_sem_ty(&mut self, ty_id: TyId, types: &TypeTable, enum_generics: &[HirGenericId], depth: u32) -> HirTyId with Alloc
        decreases (depth, 1u32, 0u32)
    {
        self.lower_enum_payload_ty(ty_id, types, enum_generics, depth, 12u32)
    }

    /// Tuples, arrays, slices, references and other enums keep their structure, so that the
    /// payload has the layout its declaring crate gives it; a type whose layout is not imported
    /// (an external struct, an associated type) is one opaque word.
    fn lower_enum_payload_ty(&mut self, ty_id: TyId, types: &TypeTable, enum_generics: &[HirGenericId], depth: u32, limit: u32) -> HirTyId with Alloc
        decreases (depth, 0u32, limit)
    {
        let Option::Some(t) = types.arena.tys.get(ty_id) else {
            return self.ty_u64;
        };
        if limit == 0u32 {
            return self.ty_u64;
        }
        let next = limit - 1u32;
        match &t.kind {
            TyKind::Prim(p) => self.lower_prim_ty(*p),
            TyKind::Param { index, .. } => {
                let idx = *index as usize;
                if idx < enum_generics.len() {
                    self.hir.alloc_ty(HirType::GenericParam(enum_generics[idx]))
                } else {
                    self.ty_u64
                }
            }
            TyKind::Tuple(elems) => {
                if elems.len() == 0usize {
                    return self.ty_unit;
                }
                let mut out: Vec<HirTyId> = Vec::with_capacity(elems.len());
                for i in 0usize..elems.len() {
                    out.push(self.lower_enum_payload_ty(elems[i], types, enum_generics, depth, next));
                }
                self.hir.alloc_ty(HirType::Tuple(out))
            }
            TyKind::Slice(el) => {
                let e = self.lower_enum_payload_ty(*el, types, enum_generics, depth, next);
                self.hir.alloc_ty(HirType::Slice(e))
            }
            TyKind::Array { elem, len } => {
                let e = self.lower_enum_payload_ty(*elem, types, enum_generics, depth, next);
                let n = match len {
                    crate::types::ConstVal::U64(v) => *v,
                    crate::types::ConstVal::I64(v) => if *v >= 0i64 { v.cast_unsigned() } else { ARRAY_LEN_UNKNOWN },
                    _ => ARRAY_LEN_UNKNOWN,
                };
                self.hir.alloc_ty(HirType::Array { elem: e, len: n })
            }
            TyKind::Ref { is_mut, inner, .. } => {
                let inn = self.lower_enum_payload_ty(*inner, types, enum_generics, depth, next);
                if *is_mut {
                    self.hir.alloc_ty(HirType::MutRef(inn))
                } else {
                    self.hir.alloc_ty(HirType::Ref { inner: inn, loan_set: LoanSetId(0u32) })
                }
            }
            TyKind::Adt { def, args } => {
                let item = match self.def_to_item.get(def) {
                    Option::Some(iid) => *iid,
                    Option::None => {
                        if depth == 0u32 || !types.enum_variants.contains_key(def) || self.enum_in_progress(*def) {
                            return self.ty_u64;
                        }
                        self.ensure_enum_hir_item_at(*def, types, depth - 1u32)
                    }
                };
                let mut hargs: Vec<HirTyId> = Vec::with_capacity(args.len());
                for ai in 0usize..args.len() {
                    if let crate::types::GenericArgTy::Type(at) = &args[ai] {
                        hargs.push(self.lower_enum_payload_ty(*at, types, enum_generics, depth, next));
                    }
                }
                self.hir.alloc_ty(HirType::Adt { item, args: hargs })
            }
            _ => self.ty_u64,
        }
    }

    fn enum_in_progress(&self, d: DefId) -> bool {
        for i in 0usize..self.enums_in_progress.len() {
            if self.enums_in_progress[i] == d {
                return true;
            }
        }
        false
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
        self.ensure_enum_hir_item_at(edid, types, 8u32)
    }

    fn ensure_enum_hir_item_at(&mut self, edid: DefId, types: &TypeTable, depth: u32) -> HirItemId with Alloc
        decreases (depth, 2u32, 0u32)
    {
        if let Option::Some(iid) = self.def_to_item.get(&edid) {
            return *iid;
        }
        self.enums_in_progress.push(edid);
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
                        let hfty = self.lower_enum_field_sem_ty(fts[fi], types, enum_generics.as_slice(), depth);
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
                        let hfty = self.lower_enum_field_sem_ty(sfs[fi], types, enum_generics.as_slice(), depth);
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
                } else {
                    // A record variant: its fields by name, in declaration order, so that
                    // literals and patterns place them as the back end does.
                    for ki in 0usize..types.adt_named_field_keys.len() {
                        let k = &types.adt_named_field_keys[ki];
                        if k.0 != vdid { continue; }
                        let hfty = match types.adt_named_fields.get(k) {
                            Option::Some(t) => self.lower_enum_field_sem_ty(*t, types, enum_generics.as_slice(), depth),
                            Option::None => self.ty_error,
                        };
                        let fid = self.hir.alloc_field(
                            Option::Some(Name::str1(k.1.as_str())),
                            vfields.len(),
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
        let _ = self.enums_in_progress.pop();
        iid
    }

    /// The `crate::..` path that `full_s` names, through the file's imports.
    fn extern_path(&self, full_s: &String) -> Option<String> with Alloc {
        let bs = full_s.as_bytes();
        let mut head = String::new();
        let mut i: usize = 0usize;
        while i < bs.len() && bs[i] != b':' decreases bs.len() - i {
            head.push(bs[i] as char);
            i += 1usize;
        }
        let mut path = String::new();
        if head.as_str() == "crate" {
            path.push_str(full_s.as_str());
        } else {
            let Option::Some(imported) = self.import_paths.get(&head) else { return Option::None; };
            path.push_str(imported.as_str());
            for j in i..bs.len() { path.push(bs[j] as char); }
        }
        Option::Some(path)
    }

    /// The type of an integer-typed const or fn of another module of the crate, named by `full_s`
    /// (`crate::..`, or through a `use`). Contracts need its signedness and width.
    fn extern_int_ty(&mut self, full_s: &String, extern_open: &ExternOpenMap) -> Option<HirTyId> with Alloc {
        let Option::Some(path) = self.extern_path(full_s) else { return Option::None; };
        match extern_open.int_sigs.get(&path) {
            Option::Some(k) => {
                let kind = *k;
                Option::Some(self.hir.alloc_int_ty(kind))
            }
            Option::None => Option::None,
        }
    }

    fn lower_unresolved_ghost_path(&mut self, tp: &TypePathAst, hty: HirTyId, mode: HirMode, sp: SourceSpan, extern_open: &ExternOpenMap) -> HirExprId with Alloc {
        if mode == HirMode::Ghost && tp.segs.len() >= 1usize {
            let mut full_s = String::new();
            for si in 0usize..tp.segs.len() {
                if si > 0usize { full_s.push_str("::"); }
                let seg_s = self.seg_text(&tp.segs[si]);
                full_s.push_str(seg_s.as_str());
            }
            let mut hty = hty;
            if self.is_error_ty(hty) {
                if let Option::Some(t) = self.extern_int_ty(&full_s, extern_open) { hty = t; }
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
        self.note_unsupported_name("unresolved name in executable code:", self.path_text(tp).as_str(), sp.copy());
        let zero = self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: false }, hty, mode, HirHygieneMark::ROOT, sp);
        self.hir.unresolved_paths.push(zero);
        zero
    }

    /// Expression for a constant's value, typed as the reference.
    fn const_value_expr(&mut self, cv: crate::types::ConstVal, hty: HirTyId, mode: HirMode, sp: SourceSpan) -> Option<HirExprId> with Alloc {
        let ty = if hty == self.ty_error { self.ty_u64 } else { hty };
        let kind = match cv {
            crate::types::ConstVal::U64(v) => HirExprKind::LitInt { value: v.cast_signed(), unsigned: !self.hir_ty_is_signed(ty), suffixed: true },
            crate::types::ConstVal::I64(v) => HirExprKind::LitInt { value: v, unsigned: false, suffixed: true },
            crate::types::ConstVal::Bool(b) => HirExprKind::LitBool(b),
            _ => return Option::None,
        };
        let e = self.hir.alloc_expr(kind, ty, mode, HirHygieneMark::ROOT, sp);
        match cv {
            crate::types::ConstVal::I64(v) => self.note_signed_const(e, ty, mode, v.cast_unsigned()),
            crate::types::ConstVal::U64(v) => self.note_signed_const(e, ty, mode, v),
            _ => {}
        }
        Option::Some(e)
    }

    /// In ghost code, records that `e` is a signed machine constant with the value `bits`: what a
    /// machine operation on it takes.
    fn note_signed_const(&mut self, e: HirExprId, ty: HirTyId, mode: HirMode, bits: u64) with Alloc {
        let signed_word = match self.hir.get_ty(self.peel_hir_ref(ty, 4u32)) {
            Option::Some(HirType::Int(k)) => match *k {
                IntKind::I8 | IntKind::I16 | IntKind::I32 | IntKind::I64 | IntKind::Isize => true,
                _ => false,
            },
            _ => false,
        };
        if mode == HirMode::Ghost && signed_word {
            self.hir.signed_const_refs.push((e, bits));
        }
    }

    /// A path to item `iid`.
    fn alloc_item_ref(&mut self, iid: HirItemId, ty: HirTyId, mode: HirMode, value: Option<crate::types::ConstVal>, sp: SourceSpan) -> HirExprId with Alloc {
        let e = self.hir.alloc_expr(HirExprKind::ItemRef { item: iid, ty_args: Vec::new() }, ty, mode, HirHygieneMark::ROOT, sp);
        match value {
            Option::Some(crate::types::ConstVal::I64(v)) => self.note_signed_const(e, ty, mode, v.cast_unsigned()),
            Option::Some(crate::types::ConstVal::U64(v)) => self.note_signed_const(e, ty, mode, v),
            _ => {}
        }
        e
    }

    /// Whether `ty` names no type parameter, projection or unknown type.
    fn hir_ty_is_concrete(&self, ty: HirTyId, fuel: u32) -> bool
        decreases fuel
    {
        if fuel == 0u32 || (ty.index() as usize) >= self.hir.types.len() {
            return false;
        }
        match self.hir.ty(ty) {
            HirType::GenericParam(_) | HirType::AssocType { .. } | HirType::Error => false,
            HirType::Ref { inner, .. } => self.hir_ty_is_concrete(*inner, fuel - 1u32),
            HirType::MutRef(inner) | HirType::Slice(inner) => self.hir_ty_is_concrete(*inner, fuel - 1u32),
            HirType::Array { elem, .. } => self.hir_ty_is_concrete(*elem, fuel - 1u32),
            HirType::Tuple(elems) | HirType::Adt { args: elems, .. } => {
                let mut all = true;
                for i in 0usize..elems.len() {
                    if !self.hir_ty_is_concrete(elems[i], fuel - 1u32) { all = false; }
                }
                all
            }
            _ => true,
        }
    }

    /// The type of a field of `item` seen through a value of type `owner`: the item's own type
    /// parameters replaced by the owner's arguments, and unknown where there is no argument.
    fn instantiate_field_ty(&self, fty: HirTyId, item: HirItemId, owner: HirTyId) -> HirTyId {
        if (fty.index() as usize) >= self.hir.types.len() || (item.index() as usize) >= self.hir.items.len() {
            return fty;
        }
        let gid = match self.hir.ty(fty) {
            HirType::GenericParam(g) => *g,
            _ => return fty,
        };
        let gens = &self.hir.item(item).generics;
        let mut pos: Option<usize> = Option::None;
        for i in 0usize..gens.len() {
            if gens[i].index() == gid.index() { pos = Option::Some(i); }
        }
        let k = match pos {
            Option::Some(k) => k,
            Option::None => return fty,
        };
        let mut ot = owner;
        for _peel in 0u32..4u32 {
            if (ot.index() as usize) >= self.hir.types.len() { break; }
            match self.hir.ty(ot) {
                HirType::Ref { inner, .. } => { ot = *inner; }
                HirType::MutRef(inner) => { ot = *inner; }
                _ => { break; }
            }
        }
        if (ot.index() as usize) < self.hir.types.len() {
            if let HirType::Adt { args, .. } = self.hir.ty(ot) {
                if k < args.len() {
                    return args[k];
                }
            }
        }
        self.ty_error
    }

    /// Lowers `if <parts joined by &&> { then } else { otherwise }` where some part binds with
    /// `let`: each binding is a `match` and each other run of parts an `if`, all with their own
    /// copy of the `else`.  With `break_to`, the `else` leaves that loop (`while let`).
    fn lower_let_chain(
        &mut self,
        parts: &Vec<ExprId>,
        then_block: BlockId,
        else_expr: Option<ExprId>,
        break_to: Option<HirLoopId>,
        hty: HirTyId,
        sp: SourceSpan,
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
            return self.unsupported_expr("condition nested too deeply", mode, sp);
        }
        let next = limit - 1u32;
        // The `else` copies are lowered first: they see none of the bindings.
        let mut groups = 0usize;
        let mut in_run = false;
        for i in 0usize..parts.len() {
            if is_cond_let(ast, parts[i]) {
                groups += 1usize;
                in_run = false;
            } else if !in_run {
                groups += 1usize;
                in_run = true;
            }
        }
        let mut elses: Vec<HirExprId> = Vec::with_capacity(groups);
        for _g in 0usize..groups {
            let he = if let Option::Some(lid) = break_to {
                self.hir.alloc_expr(HirExprKind::Break { target: Option::Some(lid), value: Option::None }, self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy())
            } else {
                match else_expr {
                    Option::Some(ee) => self.lower_expr(ee, mode, prefix_mod, ast, res_map, types, extern_open, next),
                    Option::None => self.hir.alloc_expr(HirExprKind::TupleLit(Vec::new()), self.ty_unit, mode, HirHygieneMark::ROOT, sp.copy()),
                }
            };
            elses.push(he);
        }
        // Each group is a condition, or a scrutinee with its pattern.
        let mark = self.local_undo.len();
        let mut heads: Vec<(HirExprId, Option<HirPatId>)> = Vec::with_capacity(groups);
        let mut i = 0usize;
        while i < parts.len()
            decreases parts.len() - i
        {
            let mut let_parts: Option<(PatId, ExprId)> = Option::None;
            if let Option::Some(n) = ast.exprs.get(parts[i]) {
                if let ExprKind::CondLet { pat, scrutinee } = &n.kind {
                    let_parts = Option::Some((*pat, *scrutinee));
                }
            }
            if let Option::Some((pat, scrutinee)) = let_parts {
                let hs = self.lower_expr(scrutinee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                let hp = self.lower_pat(pat, mode, self.hir.expr(hs).ty, ast, res_map, types, next);
                heads.push((hs, Option::Some(hp)));
                i += 1usize;
            } else {
                let mut hc = self.lower_expr(parts[i], mode, prefix_mod, ast, res_map, types, extern_open, next);
                i += 1usize;
                while i < parts.len() && !is_cond_let(ast, parts[i])
                    decreases parts.len() - i
                {
                    let hr = self.lower_expr(parts[i], mode, prefix_mod, ast, res_map, types, extern_open, next);
                    hc = self.hir.alloc_expr(HirExprKind::Binary { op: HirBinOp::And, lhs: hc, rhs: hr, surf_tag: Option::None }, self.ty_bool, mode, HirHygieneMark::ROOT, sp.copy());
                    i += 1usize;
                }
                heads.push((hc, Option::None));
            }
        }
        let mut inner = self.lower_block_expr(then_block, mode, prefix_mod, ast, res_map, types, extern_open, next);
        self.restore_local_names(mark);
        let mut k = heads.len();
        while k > 0usize
            decreases k
        {
            k -= 1usize;
            let (head, pat) = heads[k];
            let other = if k < elses.len() { elses[k] } else { inner };
            inner = if let Option::Some(hp) = pat {
                let hw = self.hir.alloc_pat(HirPatKind::Wild, self.hir.expr(head).ty, mode, false, sp.copy());
                let mut harms: Vec<HirMatchArm> = Vec::with_capacity(2usize);
                harms.push(HirMatchArm { pat: hp, guard: Option::None, body: inner, span: sp.copy() });
                harms.push(HirMatchArm { pat: hw, guard: Option::None, body: other, span: sp.copy() });
                self.hir.alloc_expr(HirExprKind::Match { scrutinee: head, arms: harms }, hty, mode, HirHygieneMark::ROOT, sp.copy())
            } else {
                self.hir.alloc_expr(HirExprKind::If { cond: head, then_branch: inner, else_branch: Option::Some(other) }, hty, mode, HirHygieneMark::ROOT, sp.copy())
            };
        }
        inner
    }

    /// The loop a `break`/`continue` label names (`None` for the innermost loop).
    fn label_target(&mut self, label: Option<Span>, sp: SourceSpan) -> Option<HirLoopId> with Alloc {
        let Option::Some(lsp) = label else {
            return Option::None;
        };
        let name = self.span_text(lsp);
        let mut i = self.label_stack.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            if self.label_stack[i].0.as_str() == name.as_str() {
                let t = self.label_stack[i].1;
                if t == u32::MAX {
                    self.note_unsupported("leaving a labeled block is not supported", sp.copy());
                }
                return Option::Some(HirLoopId(t));
            }
        }
        self.note_unsupported("unknown label", sp.copy());
        Option::Some(HirLoopId(u32::MAX))
    }

    fn item_is_fn(&self, iid: HirItemId) -> bool {
        if (iid.index() as usize) >= self.hir.items.len() {
            return false;
        }
        match &self.hir.item(iid).kind {
            HirItemKind::Fn { .. } => true,
            _ => false,
        }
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

    /// Replaces the import table with `file`'s own `use` items. Spans index into the file's source,
    /// so `src` must already hold it.
    fn collect_file_imports(&mut self, file: &AstFile, ast: &AstArena) with Alloc {
        self.import_paths = HashMap::new();
        let items = file.items;
        for ii in 0u32..items.len() {
            if let Option::Some(it) = ast.items.get(items.at(ii)) {
                if let ItemKind::Use(ut) = &it.kind {
                    self.collect_use_tree_imports(ut, "", 16u32);
                }
            }
        }
    }

    fn name_lang_enum(&mut self, res_map: &ResolveMap, types: &TypeTable, key: &str, ename: &str, first: &str, second: &str) with Alloc {
        let Option::Some(edid) = res_map.lang_item(key) else { return; };
        let Option::Some(vs) = types.enum_variants.get(&edid) else { return; };
        if vs.len() != 2usize { return; }
        let _ = self.def_names.insert(edid, String::from_str(ename));
        let _ = self.def_names.insert(vs[0usize], String::from_str(first));
        let _ = self.def_names.insert(vs[1usize], String::from_str(second));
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
        // `Option` and `Result` are fixed by the language, and patterns name their variants
        // without an import, so name them even where nothing else here does.
        self.name_lang_enum(res_map, types, "option", "Option", "None", "Some");
        self.name_lang_enum(res_map, types, "result", "Result", "Ok", "Err");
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
                        crate::types::ConstVal::I64(v) => if *v >= 0i64 { v.cast_unsigned() } else { ARRAY_LEN_UNKNOWN },
                        _ => ARRAY_LEN_UNKNOWN,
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

    /// Whether the value `eid` is a `ghost fn`, made where its contract is checked.
    fn is_ghost_fn_value(eid: ExprId, types: &TypeTable) -> bool {
        let Option::Some(t) = types.expr_tys.get(&eid) else { return false; };
        match types.arena.tys.get(HirLowerer::peel_sem_ref(*t, types, 4u32)) {
            Option::Some(ty) => match &ty.kind { TyKind::GhostFn { .. } => true, _ => false },
            Option::None => false,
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

    /// Whether `mtext` on `receiver` can only be code of this unit: the receiver is a tuple or a
    /// struct or enum of the unit, so a method without an item would be called as an undefined
    /// function.  `clone` and `copy` of a type that derives or implements `Copy` or `Clone` are
    /// excepted: the proof takes them to return the value itself.
    fn method_needs_unit_code(&self, receiver: ExprId, mtext: &str, res_map: &ResolveMap, types: &TypeTable) -> bool with Alloc {
        let Option::Some(raw) = types.expr_tys.get(&receiver) else { return false; };
        let Option::Some(t) = types.arena.tys.get(HirLowerer::peel_sem_ref(*raw, types, 4u32)) else { return false; };
        match &t.kind {
            TyKind::Adt { def, .. } => match self.lookup_def_info_idx(*def) {
                Option::Some(idx) => self.is_local_file(res_map.defs[idx].span.file)
                    && !((mtext == "clone" || mtext == "copy") && self.local_copy_names.contains_key(&res_map.defs[idx].name)),
                Option::None => false,
            },
            TyKind::Tuple(_) => true,
            _ => false,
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

    /// `lookup_path_item` for a value the resolver did not bind (a bare name of an enclosing
    /// module's item, an import from a crate it does not load). A name this module or an enclosing
    /// one declares means that item, and a `use`d first segment means the imported path. Beyond
    /// that, executable code keeps the fallback by name (an unbound path there compiles as `0`), but
    /// a proof expression must not guess: its bare name means a root item or nothing.
    fn lookup_value_path(&self, tp: &TypePathAst, prefix_mod: &str, mode: HirMode) -> Option<HirItemId> with Alloc {
        let (it_opt, is_body) = self.lookup_path_item(tp, prefix_mod);
        if it_opt.is_none() { return Option::None; }
        let end = if is_body { tp.segs.len() - 1usize } else { tp.segs.len() };
        let first = self.seg_text(&tp.segs[0usize]);
        if end == 1usize {
            let pb = prefix_mod.as_bytes();
            let mut len = pb.len();
            while len > 0usize decreases len {
                let mut own = String::with_capacity(len + 2usize);
                for i in 0usize..len { own.push(pb[i] as char); }
                own.push_str("::");
                own.push_str(first.as_str());
                if let Option::Some(x) = self.name_to_item.get(&own) { return Option::Some(*x); }
                while len > 0usize && pb[len - 1usize] != b':' decreases len { len -= 1usize; }
                while len > 0usize && pb[len - 1usize] == b':' decreases len { len -= 1usize; }
            }
        }
        if let Option::Some(target) = self.import_paths.get(&first) {
            let mut full = String::from_str(target.as_str());
            for i in 1usize..end {
                full.push_str("::");
                let seg = self.seg_text(&tp.segs[i]);
                full.push_str(seg.as_str());
            }
            let bs = full.as_bytes();
            let under_crate = bs.len() > 7usize && bs[0usize] == b'c' && bs[1usize] == b'r' && bs[2usize] == b'a'
                && bs[3usize] == b't' && bs[4usize] == b'e' && bs[5usize] == b':' && bs[6usize] == b':';
            let skip = if under_crate { 7usize } else { 0usize };
            let mut local = String::with_capacity(bs.len());
            for i in skip..bs.len() { local.push(bs[i] as char); }
            return match self.name_to_item.get(&local) {
                Option::Some(x) => Option::Some(*x),
                Option::None => match self.method_to_item.get(&local) {
                    Option::Some(x) => Option::Some(*x),
                    Option::None => Option::None,
                },
            };
        }
        if mode != HirMode::Ghost || end != 1usize { return it_opt; }
        let Option::Some(x) = self.name_to_item.get(&first) else { return Option::None; };
        match self.hir.get_item(*x) {
            Option::Some(it) => if it.parent_mod.0 == 0u32 { Option::Some(*x) } else { Option::None },
            Option::None => Option::None,
        }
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

    /// `Enum::Variant` by name, for a pattern the resolver recorded nothing for (a contract
    /// clause): the one enum of that name with that variant.
    fn lookup_path_variant(&self, tp: &TypePathAst, types: &TypeTable) -> Option<(DefId, u32)> with Alloc {
        let n = tp.segs.len();
        if n < 2usize { return Option::None; }
        let ename = self.seg_text(&tp.segs[n - 2usize]);
        let vname = self.seg_text(&tp.segs[n - 1usize]);
        let mut found: Option<(DefId, u32)> = Option::None;
        for ei in 0usize..types.enum_variant_keys.len() {
            let edid = types.enum_variant_keys[ei];
            let Option::Some(en) = self.def_names.get(&edid) else { continue; };
            if en.as_str() != ename.as_str() { continue; }
            let Option::Some(vs) = types.enum_variants.get(&edid) else { continue; };
            for vi in 0usize..vs.len() {
                let Option::Some(vn) = self.def_names.get(&vs[vi]) else { continue; };
                if vn.as_str() != vname.as_str() { continue; }
                if let Option::Some((prev, _)) = found {
                    if prev != edid { return Option::None; }
                }
                found = Option::Some((edid, u32::truncate(vi)));
            }
        }
        found
    }

    // ---- Patterns -----------------------------------------------------------------------------------
    // A surface pattern lowers to a HIR pattern with the same meaning, or is recorded in
    // `hir.unsupported` (rejected by Core0 elaboration).  Nothing falls back to a wildcard.

    /// Records a construct that cannot be lowered faithfully.
    fn note_unsupported(&mut self, msg: &str, sp: SourceSpan) with Alloc {
        self.hir.unsupported.push(HirUnsupported { ghost_item: self.in_ghost_item, span: sp, msg: String::from_str(msg) });
    }

    /// Records an unsupported construct naming `name`.
    fn note_unsupported_name(&mut self, msg: &str, name: &str, sp: SourceSpan) with Alloc {
        let mut m = String::from_str(msg);
        m.push_str(" `");
        m.push_str(name);
        m.push_str("`");
        self.hir.unsupported.push(HirUnsupported { ghost_item: self.in_ghost_item, span: sp, msg: m });
    }

    fn unsupported_pat(&mut self, msg: &str, pty: HirTyId, mode: HirMode, sp: SourceSpan) -> HirPatId with Alloc {
        self.note_unsupported(msg, sp.copy());
        self.hir.alloc_pat(HirPatKind::Error, pty, mode, true, sp)
    }

    fn unsupported_expr(&mut self, msg: &str, mode: HirMode, sp: SourceSpan) -> HirExprId with Alloc {
        self.note_unsupported(msg, sp.copy());
        self.hir.alloc_expr(HirExprKind::Error, self.ty_error, mode, HirHygieneMark::ROOT, sp)
    }

    /// `a::b::c` text of a path.
    fn path_text(&self, tp: &TypePathAst) -> String with Alloc {
        let mut full_s = String::new();
        for si in 0usize..tp.segs.len() {
            if si > 0usize { full_s.push_str("::"); }
            let seg_s = self.seg_text(&tp.segs[si]);
            full_s.push_str(seg_s.as_str());
        }
        full_s
    }

    /// Value of a primitive associated constant (`u8::MAX`, `i32::MIN`, `u64::BITS`, `char::MAX`)
    /// as `(two's-complement bits, is_unsigned, type, is_char)`.
    fn builtin_prim_const(&mut self, ty_name: &str, name: &str) -> Option<(i64, bool, HirTyId, bool)> with Alloc {
        if ty_name == "char" {
            let v: i64 = if name == "MAX" { 0x10ffffi64 } else if name == "REPLACEMENT_CHARACTER" { 0xfffdi64 } else { return Option::None; };
            let tc = self.hir.alloc_ty(HirType::Char);
            return Option::Some((v, true, tc, true));
        }
        let (kind, bits, signed): (IntKind, u32, bool) = if ty_name == "u8" { (IntKind::U8, 8u32, false) }
            else if ty_name == "u16" { (IntKind::U16, 16u32, false) }
            else if ty_name == "u32" { (IntKind::U32, 32u32, false) }
            else if ty_name == "u64" { (IntKind::U64, 64u32, false) }
            else if ty_name == "usize" { (IntKind::Usize, 64u32, false) }
            else if ty_name == "i8" { (IntKind::I8, 8u32, true) }
            else if ty_name == "i16" { (IntKind::I16, 16u32, true) }
            else if ty_name == "i32" { (IntKind::I32, 32u32, true) }
            else if ty_name == "i64" { (IntKind::I64, 64u32, true) }
            else if ty_name == "isize" { (IntKind::Isize, 64u32, true) }
            else { return Option::None; };
        if name == "BITS" {
            let t32 = self.hir.alloc_int_ty(IntKind::U32);
            return Option::Some((bits as i64, true, t32, false));
        }
        let max_u: u64 = if bits == 64u32 { 0xffff_ffff_ffff_ffffu64 } else { (1u64 << bits).wrapping_sub(1u64) };
        let v: i64 = if name == "MAX" {
            if signed { (max_u >> 1u32).cast_signed() } else { max_u.cast_signed() }
        } else if name == "MIN" {
            if signed { 0i64.wrapping_sub((max_u >> 1u32).cast_signed()).wrapping_sub(1i64) } else { 0i64 }
        } else {
            return Option::None;
        };
        let t = if kind == IntKind::U64 { self.ty_u64 } else if kind == IntKind::Usize { self.ty_usize } else { self.hir.alloc_int_ty(kind) };
        Option::Some((v, !signed, t, false))
    }

    fn hir_ty_is_signed(&self, ty: HirTyId) -> bool {
        let inner = self.peel_hir_ref(ty, 4u32);
        match self.hir.get_ty(inner) {
            Option::Some(HirType::Int(k)) => match *k {
                IntKind::I8 | IntKind::I16 | IntKind::I32 | IntKind::I64 | IntKind::Isize | IntKind::Int => true,
                _ => false,
            },
            _ => false,
        }
    }

    fn lower_lit_pat(&mut self, lit: &LitAst, pty: HirTyId, mode: HirMode, sp: SourceSpan) -> HirPatId with Alloc {
        match lit {
            LitAst::Int { neg, data } => match data.value_u64 {
                Option::Some(v) => {
                    if *neg && v > 0x8000_0000_0000_0000u64 {
                        return self.unsupported_pat("integer literal pattern is out of range", pty, mode, sp);
                    }
                    let (value, unsigned, _) = HirLowerer::parse_int_lit_val(*neg, *data);
                    self.hir.alloc_pat(HirPatKind::LitInt { value, unsigned }, pty, mode, true, sp)
                }
                Option::None => self.unsupported_pat("integer literal pattern does not fit in 64 bits", pty, mode, sp),
            },
            LitAst::Bool(b) => self.hir.alloc_pat(HirPatKind::LitBool(*b), pty, mode, true, sp),
            LitAst::Char(c) => self.hir.alloc_pat(HirPatKind::LitChar(*c), pty, mode, true, sp),
            LitAst::Byte(b) => self.hir.alloc_pat(HirPatKind::LitInt { value: (*b) as i64, unsigned: true }, pty, mode, true, sp),
            _ => self.unsupported_pat("string literal patterns are not supported", pty, mode, sp),
        }
    }

    /// Value of one bound of a range pattern.
    fn range_end_value(&mut self, end: &RangeEndAst, sp: SourceSpan) -> Option<i64> with Alloc {
        match end {
            RangeEndAst::Int { neg, lit, .. } => {
                if lit.value_u64.is_none() {
                    self.note_unsupported("range pattern bound does not fit in 64 bits", sp);
                    return Option::None;
                }
                let (value, _, _) = HirLowerer::parse_int_lit_val(*neg, *lit);
                Option::Some(value)
            }
            RangeEndAst::Char(c, _) => Option::Some((*c) as i64),
            RangeEndAst::Byte(b, _) => Option::Some((*b) as i64),
            RangeEndAst::Path(tp) => {
                if tp.segs.len() == 2usize {
                    let t = self.seg_text(&tp.segs[0usize]);
                    let n = self.seg_text(&tp.segs[1usize]);
                    if let Option::Some((v, _, _, _)) = self.builtin_prim_const(t.as_str(), n.as_str()) {
                        return Option::Some(v);
                    }
                }
                self.note_unsupported("named constants are not supported as range pattern bounds", sp);
                Option::None
            }
            RangeEndAst::QualPath(_) => {
                self.note_unsupported("qualified paths are not supported as range pattern bounds", sp);
                Option::None
            }
        }
    }

    /// Literal pattern matching the value of a named constant. Refused in executable code, where
    /// the C back end binds the name instead of comparing with the constant.
    fn lower_const_pat(&mut self, pid: PatId, pty: HirTyId, mode: HirMode, types: &TypeTable, sp: SourceSpan) -> HirPatId with Alloc {
        if mode != HirMode::Ghost {
            return self.unsupported_pat("constant patterns are not supported: the C back end binds the name instead of comparing", pty, mode, sp);
        }
        match types.pat_const_vals.get(&pid) {
            Option::Some(cv) => match *cv {
                crate::types::ConstVal::U64(v) => self.hir.alloc_pat(HirPatKind::LitInt { value: v.cast_signed(), unsigned: true }, pty, mode, true, sp),
                crate::types::ConstVal::I64(v) => self.hir.alloc_pat(HirPatKind::LitInt { value: v, unsigned: false }, pty, mode, true, sp),
                crate::types::ConstVal::Bool(b) => self.hir.alloc_pat(HirPatKind::LitBool(b), pty, mode, true, sp),
                _ => self.unsupported_pat("constant pattern whose value is not a known scalar", pty, mode, sp),
            },
            Option::None => self.unsupported_pat("constant pattern whose value is not known", pty, mode, sp),
        }
    }

    /// The variant a pattern names: the type checker's scrutinee-directed choice, else a bare
    /// variant name of the scrutinee enum.
    fn pat_bare_variant(&mut self, pid: PatId, pty: HirTyId, name: &str, types: &TypeTable) -> Option<(HirItemId, u32)> with Alloc {
        if let Option::Some(vdid) = types.resolved_pat_variants.get(&pid) {
            if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                let ed = *edid;
                let dc = *discr;
                let eiid = self.ensure_enum_hir_item(ed, types);
                return Option::Some((eiid, dc));
            }
        }
        let inner = self.peel_hir_ref(pty, 4u32);
        self.lookup_bare_enum_variant(inner, name)
    }

    /// Declared field ids of variant `dc` of enum item `eiid`.
    fn variant_field_ids(&self, eiid: HirItemId, dc: u32) -> Vec<HirFieldId> with Alloc {
        if (eiid.index() as usize) < self.hir.items.len() {
            if let HirItemKind::Enum { variants, .. } = &self.hir.item(eiid).kind {
                if (dc as usize) < variants.len() {
                    let vid = variants[dc as usize];
                    if (vid.index() as usize) < self.hir.variants.len() {
                        return self.hir.variant(vid).fields.clone();
                    }
                }
            }
        }
        Vec::new()
    }

    /// Shorthand field `S { x }`: the local `x`.
    fn shorthand_field(&mut self, name: Span, mode: HirMode, sp: SourceSpan) -> HirExprId with Alloc {
        let ns = self.span_text(name);
        match self.name_locals.get(&ns) {
            Option::Some(hl) => {
                let l = *hl;
                let lty = self.hir.local(l).ty;
                self.hir.alloc_expr(HirExprKind::Local(l), lty, mode, HirHygieneMark::ROOT, sp)
            }
            Option::None => {
                self.note_unsupported_name("unknown shorthand field", ns.as_str(), sp.copy());
                self.hir.alloc_expr(HirExprKind::LitBool(true), self.ty_error, mode, HirHygieneMark::ROOT, sp)
            }
        }
    }

    /// A ghost field value inside an executable literal is wrapped in a `GhostBlock`.
    fn ghost_field_value(&mut self, value: HirExprId, is_ghost: bool, mode: HirMode, sp: SourceSpan) -> HirExprId with Alloc {
        if is_ghost && mode == HirMode::Exec && (value.index() as usize) < self.hir.exprs.len() {
            let ty = self.hir.expr(value).ty;
            self.hir.alloc_expr(HirExprKind::GhostBlock(value), ty, HirMode::Exec, HirHygieneMark::ROOT, sp)
        } else {
            value
        }
    }

    /// The struct item whose field layout a field access on `base` uses: the HIR type of the
    /// lowered base, else the type checker's type, else the single type argument of a container
    /// reached through method calls (`v.view().index_at(i).field`).
    fn field_base_struct(&self, hb: HirExprId, base: ExprId, types: &TypeTable) -> Option<HirItemId> {
        if (hb.index() as usize) >= self.hir.exprs.len() {
            return Option::None;
        }
        if let Option::Some(iid) = self.struct_item_of_ty(self.hir.expr(hb).ty) {
            return Option::Some(iid);
        }
        if let Option::Some(sem) = types.expr_tys.get(&base) {
            let mut t = *sem;
            for _ in 0u32..4u32 {
                let Option::Some(info) = types.arena.tys.get(t) else { break; };
                match &info.kind {
                    TyKind::Ref { inner, .. } => { t = *inner; }
                    TyKind::Adt { def, .. } => {
                        if let Option::Some(iid) = self.def_to_item.get(def) {
                            return Option::Some(*iid);
                        }
                        return Option::None;
                    }
                    _ => { break; }
                }
            }
        }
        let mut cur_e = hb;
        for _ in 0u32..3u32 {
            if (cur_e.index() as usize) >= self.hir.exprs.len() {
                break;
            }
            let cty = self.peel_hir_ref(self.hir.expr(cur_e).ty, 1u32);
            if (cty.index() as usize) < self.hir.types.len() {
                if let HirType::Adt { args, .. } = self.hir.ty(cty) {
                    if args.len() == 1usize {
                        return self.struct_item_of_ty(args[0usize]);
                    }
                }
            }
            match &self.hir.expr(cur_e).kind {
                HirExprKind::CallValue { args, .. } | HirExprKind::Call { args, .. } => {
                    if args.is_empty() {
                        break;
                    }
                    cur_e = args[0usize].0;
                }
                _ => { break; }
            }
        }
        Option::None
    }

    /// The struct item of a type, looking through one reference.
    fn struct_item_of_ty(&self, ty: HirTyId) -> Option<HirItemId> {
        let inner = self.peel_hir_ref(ty, 1u32);
        if (inner.index() as usize) >= self.hir.types.len() {
            return Option::None;
        }
        if let HirType::Adt { item, .. } = self.hir.ty(inner) {
            if (item.index() as usize) < self.hir.items.len() {
                if let HirItemKind::Struct { .. } = &self.hir.item(*item).kind {
                    return Option::Some(*item);
                }
            }
        }
        Option::None
    }

    /// The declared position of field `name` of a struct declared in another file.
    fn external_field_position(&self, base: ExprId, name: &str, types: &TypeTable) -> Option<usize> with Alloc {
        let Option::Some(sem) = types.expr_tys.get(&base) else { return Option::None; };
        let mut t = *sem;
        for _ in 0u32..4u32 {
            let Option::Some(info) = types.arena.tys.get(t) else { break; };
            match &info.kind {
                TyKind::Ref { inner, .. } => { t = *inner; }
                TyKind::Adt { def, .. } => {
                    if self.def_to_item.get(def).is_some() {
                        return Option::None;
                    }
                    if let Option::Some(order) = types.struct_field_order.get(def) {
                        for i in 0usize..order.len() {
                            if order[i].as_str() == name {
                                return Option::Some(i);
                            }
                        }
                    }
                    return Option::None;
                }
                _ => { break; }
            }
        }
        Option::None
    }

    /// Whether a place reaches a field whose position is unknown.
    fn has_unresolved_field(&self, e: HirExprId, fuel: u32) -> bool
        decreases fuel
    {
        if fuel == 0u32 || (e.index() as usize) >= self.hir.exprs.len() {
            return false;
        }
        match &self.hir.expr(e).kind {
            HirExprKind::Field { base, field_index, .. } => {
                *field_index == FIELD_UNRESOLVED || self.has_unresolved_field(*base, fuel - 1u32)
            }
            HirExprKind::Index { base, .. } => self.has_unresolved_field(*base, fuel - 1u32),
            HirExprKind::Unary { operand, .. } => self.has_unresolved_field(*operand, fuel - 1u32),
            _ => false,
        }
    }

    /// A variable, or a field (or dereference) of one: reading it twice has no effect.
    fn is_pure_place(&self, e: HirExprId, fuel: u32) -> bool
        decreases fuel
    {
        if fuel == 0u32 || (e.index() as usize) >= self.hir.exprs.len() {
            return false;
        }
        match &self.hir.expr(e).kind {
            HirExprKind::Local(_) | HirExprKind::Old(_) => true,
            HirExprKind::Field { base, .. } => self.is_pure_place(*base, fuel - 1u32),
            HirExprKind::Unary { op, operand, .. } => *op == HirUnOp::Deref && self.is_pure_place(*operand, fuel - 1u32),
            _ => false,
        }
    }

    /// Declared field ids of a struct item, or `Option::None` if `iid` is not a struct.
    fn struct_field_ids(&self, iid: HirItemId) -> Option<Vec<HirFieldId>> with Alloc {
        if (iid.index() as usize) < self.hir.items.len() {
            if let HirItemKind::Struct { fields, .. } = &self.hir.item(iid).kind {
                return Option::Some(fields.clone());
            }
        }
        Option::None
    }

    /// Lowers positional sub-patterns, expanding `..` into wildcards up to `arity` positions.
    fn lower_positional_pats(
        &mut self,
        elems: &Vec<PatElem>,
        arity: Option<usize>,
        elem_tys: &Vec<HirTyId>,
        mode: HirMode,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        limit: u32,
        sp: SourceSpan,
    ) -> Vec<HirPatId> with Alloc
        decreases (limit, elems.len() + 1usize)
    {
        let mut n_fixed: usize = 0usize;
        let mut n_rest: usize = 0usize;
        for ei in 0usize..elems.len() {
            match &elems[ei] {
                PatElem::Pat { .. } => { n_fixed += 1usize; }
                PatElem::Rest { .. } => { n_rest += 1usize; }
            }
        }
        if n_rest > 1usize {
            self.note_unsupported("a pattern may contain `..` only once", sp.copy());
        }
        let mut ps: Vec<HirPatId> = Vec::with_capacity(elems.len());
        let mut seen_rest = false;
        for ei in 0usize..elems.len() {
            match &elems[ei] {
                PatElem::Pat { is_ghost, pat: ep } => {
                    let emode = if *is_ghost { HirMode::Ghost } else { mode };
                    // Some back ends stop at `..`, so no run-time element may follow it.
                    if seen_rest && emode != HirMode::Ghost {
                        self.note_unsupported("elements after `..` are not supported: the back ends bind by position from the front", sp.copy());
                    }
                    let ety = if ps.len() < elem_tys.len() { elem_tys[ps.len()] } else { self.ty_error };
                    ps.push(self.lower_pat(*ep, emode, ety, ast, res_map, types, limit));
                }
                PatElem::Rest { binding, span: rsp } => {
                    seen_rest = true;
                    if let Option::Some(bsp) = binding {
                        self.note_unsupported("`name @ ..` rest bindings are not supported", HirLowerer::to_src_span(*rsp));
                        let bs = self.span_text(*bsp);
                        let bnm = if bs.is_empty() { Name::str1("_") } else { Name::str1(bs.as_str()) };
                        let hl = self.hir.alloc_local(bnm, self.ty_error, mode, Linearity::Discardable, false, false, false, HirHygieneMark::ROOT, HirLowerer::to_src_span(*rsp));
                        self.push_local_name(bs, hl);
                        ps.push(self.hir.alloc_pat(
                            HirPatKind::Binding { local: hl, is_mut: false, is_ghost: mode == HirMode::Ghost, subpat: Option::None },
                            self.ty_error,
                            mode,
                            false,
                            HirLowerer::to_src_span(*rsp),
                        ));
                    } else {
                        match arity {
                            Option::Some(a) => {
                                if a >= n_fixed {
                                    for _ in 0usize..(a - n_fixed) {
                                        ps.push(self.hir.alloc_pat(HirPatKind::Wild, self.ty_error, mode, false, HirLowerer::to_src_span(*rsp)));
                                    }
                                }
                            }
                            Option::None => {
                                if ei + 1usize != elems.len() {
                                    self.note_unsupported("`..` before other fields needs a pattern of known arity", HirLowerer::to_src_span(*rsp));
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Option::Some(a) = arity {
            if n_rest == 0usize && ps.len() != a {
                self.note_unsupported("pattern has the wrong number of fields", sp);
            }
        }
        ps
    }

    /// A field-less variant used as a whole pattern (`Option::None`, `Less`).
    fn unit_variant_pat(&mut self, eiid: HirItemId, dc: u32, pty: HirTyId, mode: HirMode, sp: SourceSpan) -> HirPatId with Alloc {
        if self.variant_field_ids(eiid, dc).len() != 0usize {
            self.note_unsupported("variant pattern is missing its fields", sp.copy());
        }
        self.hir.alloc_pat(HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: Vec::new() }, pty, mode, true, sp)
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
        decreases (limit, 0usize)
    {
        if limit == 0u32 {
            return self.unsupported_pat("pattern is nested too deeply", ty, mode, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 });
        }
        let next = limit - 1u32;
        match ast.pats.get(pid) {
            Option::None => self.unsupported_pat("missing pattern", ty, mode, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 }),
            Option::Some(p) => {
                let sp = HirLowerer::to_src_span(p.span);
                let pty = self.pat_hir_ty(pid, ty, types);
                match &p.kind {
                    PatKind::Wild => self.hir.alloc_pat(HirPatKind::Wild, pty, mode, false, sp),
                    PatKind::Lit(lit) => self.lower_lit_pat(lit, pty, mode, sp),
                    PatKind::Range { lo, hi, inclusive } => {
                        if lo.is_none() && hi.is_none() {
                            return self.unsupported_pat("`..` is not a pattern on its own", pty, mode, sp);
                        }
                        let lo_v = match lo {
                            Option::Some(e) => self.range_end_value(e, sp.copy()),
                            Option::None => Option::None,
                        };
                        let hi_v = match hi {
                            Option::Some(e) => self.range_end_value(e, sp.copy()),
                            Option::None => Option::None,
                        };
                        let unsigned = !self.hir_ty_is_signed(pty);
                        self.hir.alloc_pat(HirPatKind::Range { lo: lo_v, hi: hi_v, inclusive: *inclusive, unsigned }, pty, mode, true, sp)
                    }
                    PatKind::Ident { is_mut, name, subpat } => {
                        if !(*is_mut) && subpat.is_none() {
                            let bvs = self.span_text(*name);
                            match res_map.pat_res.get(&pid) {
                                Option::Some(Resolution::Def(DefKind::Variant, vdid)) => {
                                    if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                                        let ed = *edid;
                                        let dc = *discr;
                                        let eiid = self.ensure_enum_hir_item(ed, types);
                                        return self.unit_variant_pat(eiid, dc, pty, mode, sp);
                                    }
                                    return self.unsupported_pat("unknown variant pattern", pty, mode, sp);
                                }
                                Option::Some(Resolution::Def(DefKind::Const | DefKind::AssocConst, _)) => {
                                    return self.lower_const_pat(pid, pty, mode, types, sp);
                                }
                                Option::Some(Resolution::Def(DefKind::Struct, _)) => {
                                    // A unit struct has exactly one value.
                                    return self.hir.alloc_pat(HirPatKind::Wild, pty, mode, false, sp);
                                }
                                Option::Some(Resolution::ScrutineeVariantPending(_)) => {
                                    if let Option::Some((eiid, dc)) = self.pat_bare_variant(pid, pty, bvs.as_str(), types) {
                                        return self.unit_variant_pat(eiid, dc, pty, mode, sp);
                                    }
                                    self.note_unsupported_name("unknown variant or constant in pattern", bvs.as_str(), sp.copy());
                                }
                                Option::Some(Resolution::Local(_)) => {}
                                _ => {
                                    if let Option::Some((eiid, dc)) = self.pat_bare_variant(pid, pty, bvs.as_str(), types) {
                                        return self.unit_variant_pat(eiid, dc, pty, mode, sp);
                                    }
                                }
                            }
                        }
                        let s = self.span_text(*name);
                        let nm = if s.is_empty() { Name::str1("_") } else { Name::str1(s.as_str()) };
                        // Or-pattern alternatives after the first reuse the first one's locals.
                        let mut reused: Option<HirLocalId> = Option::None;
                        if self.or_reuse_floor != u32::MAX {
                            if let Option::Some(prev) = self.name_locals.get(&s) {
                                if prev.index() >= self.or_reuse_floor {
                                    reused = Option::Some(*prev);
                                }
                            }
                            if reused.is_none() {
                                self.note_unsupported_name("or-pattern alternatives must bind the same names:", s.as_str(), sp.copy());
                            }
                        }
                        let hl = match reused {
                            Option::Some(h) => h,
                            Option::None => {
                                let fresh = self.hir.alloc_local(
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
                                self.push_local_name(s, fresh);
                                fresh
                            }
                        };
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
                        let mut elem_tys: Vec<HirTyId> = Vec::new();
                        let tty = self.peel_hir_ref(pty, 4u32);
                        let mut arity: Option<usize> = Option::None;
                        if let Option::Some(HirType::Tuple(ts)) = self.hir.get_ty(tty) {
                            arity = Option::Some(ts.len());
                            for i in 0usize..ts.len() { elem_tys.push(ts[i]); }
                        }
                        // `(ptr, ghost tok)` against a single exec result has no fixed exec arity.
                        for ei in 0usize..elems.len() {
                            if let PatElem::Pat { is_ghost, .. } = &elems[ei] {
                                if *is_ghost { arity = Option::None; }
                            }
                        }
                        let ps = self.lower_positional_pats(elems, arity, &elem_tys, mode, ast, res_map, types, next, sp.copy());
                        self.hir.alloc_pat(HirPatKind::Tuple(ps), pty, mode, false, sp)
                    }
                    PatKind::TupleStruct { path, elems } => {
                        let mut var_target: Option<(HirItemId, u32)> = Option::None;
                        let mut struct_target: Option<HirItemId> = Option::None;
                        match res_map.pat_res.get(&pid) {
                            Option::Some(Resolution::Def(DefKind::Variant, vdid)) => {
                                if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                                    let ed = *edid;
                                    let dc = *discr;
                                    let eiid = self.ensure_enum_hir_item(ed, types);
                                    var_target = Option::Some((eiid, dc));
                                }
                            }
                            Option::Some(Resolution::Def(DefKind::Struct, did) | Resolution::SelfType(did)) => {
                                if let Option::Some(iid) = self.def_to_item.get(did) {
                                    struct_target = Option::Some(*iid);
                                }
                            }
                            _ => {}
                        }
                        if var_target.is_none() && struct_target.is_none() {
                            if let crate::parse::ExprPathOrQual::Path(tp) = path {
                                if tp.segs.len() == 1usize {
                                    let bvs = self.seg_text(&tp.segs[0usize]);
                                    var_target = self.pat_bare_variant(pid, pty, bvs.as_str(), types);
                                }
                            }
                        }
                        // A contract clause pattern the resolver recorded nothing for.
                        if var_target.is_none() && struct_target.is_none() {
                            if let crate::parse::ExprPathOrQual::Path(tp) = path {
                                if let Option::Some((ed, dc)) = self.lookup_path_variant(tp, types) {
                                    let eiid = self.ensure_enum_hir_item(ed, types);
                                    var_target = Option::Some((eiid, dc));
                                }
                            }
                        }
                        let mut elem_tys: Vec<HirTyId> = Vec::new();
                        let mut arity: Option<usize> = Option::None;
                        if let Option::Some((eiid, dc)) = var_target {
                            let fids = self.variant_field_ids(eiid, dc);
                            arity = Option::Some(fids.len());
                            for i in 0usize..fids.len() { elem_tys.push(self.instantiate_field_ty(self.hir.field(fids[i]).ty, eiid, pty)); }
                        } else if let Option::Some(iid) = struct_target {
                            if let Option::Some(fids) = self.struct_field_ids(iid) {
                                arity = Option::Some(fids.len());
                                for i in 0usize..fids.len() { elem_tys.push(self.instantiate_field_ty(self.hir.field(fids[i]).ty, iid, pty)); }
                            }
                        }
                        let ps = self.lower_positional_pats(elems, arity, &elem_tys, mode, ast, res_map, types, next, sp.copy());
                        if let Option::Some((eiid, dc)) = var_target {
                            return self.hir.alloc_pat(HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: ps }, pty, mode, true, sp);
                        }
                        if struct_target.is_none() {
                            self.note_unsupported("unknown tuple variant or tuple struct in pattern", sp.copy());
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
                            } else if let crate::parse::ExprPathOrQual::Path(tp) = path {
                                self.lookup_path_variant(tp, types)
                            } else {
                                Option::None
                            };
                        let mut bare_var_opt: Option<(HirItemId, u32)> = Option::None;
                        let mut struct_target: Option<HirItemId> = Option::None;
                        if var_match_opt.is_none() {
                            match res_map.pat_res.get(&pid) {
                                Option::Some(Resolution::Def(DefKind::Struct, did) | Resolution::SelfType(did)) => {
                                    if let Option::Some(iid) = self.def_to_item.get(did) {
                                        struct_target = Option::Some(*iid);
                                    }
                                }
                                _ => {
                                    if let crate::parse::ExprPathOrQual::Path(tp) = path {
                                        if tp.segs.len() == 1usize {
                                            let bvs = self.seg_text(&tp.segs[0usize]);
                                            bare_var_opt = self.pat_bare_variant(pid, pty, bvs.as_str(), types);
                                        }
                                    }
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
                                        let mut reused: Option<HirLocalId> = Option::None;
                                        if self.or_reuse_floor != u32::MAX {
                                            if let Option::Some(prev) = self.name_locals.get(&fs) {
                                                if prev.index() >= self.or_reuse_floor {
                                                    reused = Option::Some(*prev);
                                                }
                                            }
                                        }
                                        let hl = match reused {
                                            Option::Some(h) => h,
                                            Option::None => {
                                                let fresh = self.hir.alloc_local(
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
                                                self.push_local_name(fs, fresh);
                                                fresh
                                            }
                                        };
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
                            let vfield_ids = self.variant_field_ids(eiid, dc);
                            let mut ordered: Vec<HirPatId> = Vec::with_capacity(vfield_ids.len());
                            let mut taken: Vec<bool> = Vec::with_capacity(vfield_ids.len());
                            for _ in 0usize..vfield_ids.len() {
                                ordered.push(self.hir.alloc_pat(HirPatKind::Wild, self.ty_error, mode, false, sp.copy()));
                                taken.push(false);
                            }
                            // Fields are matched by name, as the back end lays them out.
                            for fi in 0usize..hfs.len() {
                                let mut slot: Option<usize> = Option::None;
                                if fi < fnames.len() {
                                    for vi in 0usize..vfield_ids.len() {
                                        if self.field_matches_span(vfield_ids[vi], fnames[fi]) {
                                            slot = Option::Some(vi);
                                            break;
                                        }
                                    }
                                }
                                match slot {
                                    Option::Some(s) => {
                                        if s < ordered.len() && s < taken.len() && !taken[s] {
                                            let hp = hfs[fi].1;
                                            ordered.update(s, |x| *x = hp);
                                            taken.update(s, |t| *t = true);
                                        } else {
                                            self.note_unsupported("field bound twice in pattern", sp.copy());
                                        }
                                    }
                                    Option::None => {
                                        self.note_unsupported("unknown variant field in pattern", sp.copy());
                                    }
                                }
                            }
                            if !*has_rest && hfs.len() != vfield_ids.len() {
                                self.note_unsupported("variant pattern is missing fields (add `..`)", sp.copy());
                            }
                            return self.hir.alloc_pat(
                                HirPatKind::Variant { item: eiid, variant: HirVariantId(dc), fields: ordered },
                                pty,
                                mode,
                                true,
                                sp,
                            );
                        }
                        let mut sitem = HirItemId(u32::MAX);
                        let mut positional: Vec<(usize, HirPatId)> = Vec::with_capacity(hfs.len());
                        match struct_target {
                            Option::Some(iid) => {
                                sitem = iid;
                                let sfields = match self.struct_field_ids(iid) {
                                    Option::Some(f) => f,
                                    Option::None => {
                                        self.note_unsupported("struct pattern names a non-struct", sp.copy());
                                        Vec::new()
                                    }
                                };
                                for fi in 0usize..hfs.len() {
                                    let mut slot: Option<usize> = Option::None;
                                    if fi < fnames.len() {
                                        for si in 0usize..sfields.len() {
                                            if self.field_matches_span(sfields[si], fnames[fi]) {
                                                slot = Option::Some(si);
                                                break;
                                            }
                                        }
                                    }
                                    match slot {
                                        Option::Some(s) => positional.push((s, hfs[fi].1)),
                                        Option::None => {
                                            self.note_unsupported("unknown struct field in pattern", sp.copy());
                                            positional.push((fi, hfs[fi].1));
                                        }
                                    }
                                }
                                if !*has_rest && hfs.len() < sfields.len() {
                                    self.note_unsupported("struct pattern is missing fields (add `..`)", sp.copy());
                                }
                            }
                            Option::None => {
                                self.note_unsupported("field positions of this struct pattern are unknown (external or unresolved struct)", sp.copy());
                                for fi in 0usize..hfs.len() {
                                    positional.push((fi, hfs[fi].1));
                                }
                            }
                        }
                        self.hir.alloc_pat(
                            HirPatKind::Struct { item: sitem, fields: positional, has_rest: *has_rest },
                            pty,
                            mode,
                            true,
                            sp,
                        )
                    }
                    PatKind::Slice(elems) => {
                        // `[a, b]` or `[a, b, ..]`: the leading elements; `rest` records the `..`.
                        let mut prefix: Vec<HirPatId> = Vec::with_capacity(elems.len());
                        let mut rest: Option<HirPatId> = Option::None;
                        for ei in 0usize..elems.len() {
                            match &elems[ei] {
                                PatElem::Pat { is_ghost, pat: ep } => {
                                    if rest.is_some() {
                                        self.note_unsupported("elements after `..` in a slice pattern are not supported", sp.copy());
                                    }
                                    let emode = if *is_ghost { HirMode::Ghost } else { mode };
                                    prefix.push(self.lower_pat(*ep, emode, self.ty_error, ast, res_map, types, next));
                                }
                                PatElem::Rest { binding, span: rsp } => {
                                    if binding.is_some() || rest.is_some() {
                                        self.note_unsupported("only a plain trailing `..` is supported in a slice pattern", HirLowerer::to_src_span(*rsp));
                                    }
                                    rest = Option::Some(self.hir.alloc_pat(HirPatKind::Wild, pty, mode, false, HirLowerer::to_src_span(*rsp)));
                                }
                            }
                        }
                        self.hir.alloc_pat(
                            HirPatKind::Slice { prefix, rest, suffix: Vec::new() },
                            pty,
                            mode,
                            true,
                            sp,
                        )
                    }
                    PatKind::Or(pats) => {
                        let mut ps: Vec<HirPatId> = Vec::with_capacity(pats.len());
                        let outer_floor = self.or_reuse_floor;
                        let floor = u32::truncate(self.hir.locals.len());
                        for oi in 0usize..pats.len() {
                            if oi > 0usize {
                                self.or_reuse_floor = if outer_floor < floor { outer_floor } else { floor };
                            }
                            ps.push(self.lower_pat(pats[oi], mode, pty, ast, res_map, types, next));
                        }
                        self.or_reuse_floor = outer_floor;
                        self.hir.alloc_pat(HirPatKind::Or(ps), pty, mode, true, sp)
                    }
                    PatKind::Path(pq) => {
                        match res_map.pat_res.get(&pid) {
                            Option::Some(Resolution::Def(DefKind::Variant, vdid)) => {
                                if let Option::Some((edid, discr)) = self.variant_info.get(vdid) {
                                    let ed = *edid;
                                    let dc = *discr;
                                    let eiid = self.ensure_enum_hir_item(ed, types);
                                    return self.unit_variant_pat(eiid, dc, pty, mode, sp);
                                }
                            }
                            Option::Some(Resolution::Def(DefKind::Const | DefKind::AssocConst, _)) => {
                                return self.lower_const_pat(pid, pty, mode, types, sp);
                            }
                            Option::Some(Resolution::Def(DefKind::Struct, _)) => {
                                return self.hir.alloc_pat(HirPatKind::Wild, pty, mode, false, sp);
                            }
                            _ => {}
                        }
                        if let crate::parse::ExprPathOrQual::Path(tp) = pq {
                            if tp.segs.len() == 1usize {
                                let bvs = self.seg_text(&tp.segs[0usize]);
                                if let Option::Some((eiid, dc)) = self.pat_bare_variant(pid, pty, bvs.as_str(), types) {
                                    return self.unit_variant_pat(eiid, dc, pty, mode, sp);
                                }
                            }
                            if tp.segs.len() == 2usize {
                                let t = self.seg_text(&tp.segs[0usize]);
                                let n = self.seg_text(&tp.segs[1usize]);
                                if let Option::Some((v, unsigned, _, is_char)) = self.builtin_prim_const(t.as_str(), n.as_str()) {
                                    if mode != HirMode::Ghost {
                                        return self.unsupported_pat("constant patterns are not supported: the C back end binds the name instead of comparing", pty, mode, sp);
                                    }
                                    if is_char {
                                        let c = if v == 0x10ffffi64 { '\u{10ffff}' } else { '\u{fffd}' };
                                        return self.hir.alloc_pat(HirPatKind::LitChar(c), pty, mode, true, sp);
                                    }
                                    return self.hir.alloc_pat(HirPatKind::LitInt { value: v, unsigned }, pty, mode, true, sp);
                                }
                            }
                            // A contract clause pattern the resolver recorded nothing for.
                            if let Option::Some((ed, dc)) = self.lookup_path_variant(tp, types) {
                                let eiid = self.ensure_enum_hir_item(ed, types);
                                return self.unit_variant_pat(eiid, dc, pty, mode, sp);
                            }
                            let text = self.path_text(tp);
                            self.note_unsupported_name("unknown variant or constant in pattern", text.as_str(), sp.copy());
                            return self.hir.alloc_pat(HirPatKind::Error, pty, mode, true, sp);
                        }
                        self.unsupported_pat("qualified path patterns are not supported", pty, mode, sp)
                    }
                    PatKind::Splice(_) | PatKind::Error => self.unsupported_pat("unsupported pattern", pty, mode, sp),
                }
            }
        }
    }

    fn is_error_ty(&self, t: HirTyId) -> bool {
        if (t.index() as usize) >= self.hir.types.len() { return true; }
        match self.hir.ty(t) { HirType::Error => true, _ => false }
    }

    /// Type of a use of `hl`. Bindings declared without one (struct shorthand fields) take the type
    /// the checker gave the use, which contracts need to read the binding's signedness and width.
    fn local_use_ty(&mut self, hl: HirLocalId, eid: ExprId, types: &TypeTable) -> HirTyId with Alloc {
        let lty = self.hir.local(hl).ty;
        if self.is_error_ty(lty) { self.expr_hir_ty(eid, types) } else { lty }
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
                                if ty.is_none() {
                                    self.hir.inferred_inits.push(hinit);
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
                let _ = self.lowered_clauses.insert(cid.index(), true);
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

    /// Array length expression: the type checker's value, else a literal; `ARRAY_LEN_UNKNOWN`
    /// for a generic or otherwise unevaluated length.
    fn array_len(&self, eid: ExprId, ast: &AstArena) -> u64 {
        if let Option::Some(v) = self.array_len_vals.get(&eid) {
            return *v;
        }
        match ast.exprs.get(eid) {
            Option::Some(e) => match &e.kind {
                ExprKind::Lit(LitAst::Int { neg: false, data }) => match data.value_u64 {
                    Option::Some(v) => v,
                    Option::None => ARRAY_LEN_UNKNOWN,
                },
                _ => ARRAY_LEN_UNKNOWN,
            },
            Option::None => ARRAY_LEN_UNKNOWN,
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

    /// The `&mut` function parameter `e` names, if it is one.
    fn mut_param_named(&self, e: HirExprId) -> Option<HirLocalId> {
        let HirExprKind::Local(lid) = &self.hir.expr(e).kind else { return Option::None; };
        if (lid.index() as usize) >= self.hir.locals.len() { return Option::None; }
        let loc = self.hir.local(*lid);
        let is_mut_ref = match self.hir.get_ty(loc.ty) {
            Option::Some(t) => t.is_mut_ref(),
            Option::None => false,
        };
        if loc.is_param && is_mut_ref { Option::Some(*lid) } else { Option::None }
    }

    /// `lower_expr_node`, then what the concrete types of a call give its callee's `T::E`.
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
        let first = self.hir.exprs.len();
        let id = self.lower_expr_node(eid, mode, prefix_mod, ast, res_map, types, extern_open, limit);
        if mode == HirMode::Exec {
            if let Option::Some(names) = types.absorbed.get(&eid) {
                // The closure and the calls it makes.
                for x in first..self.hir.exprs.len() {
                    let mut handled: Vec<String> = Vec::with_capacity(names.len());
                    for i in 0usize..names.len() {
                        handled.push(names[i].clone());
                    }
                    self.hir.absorbed.push((HirExprId(u32::truncate(x)), handled));
                }
            }
            // A function named as a value: it does here what it declares.
            if let Option::Some(e) = ast.exprs.get(eid) {
                if let ExprKind::Path(_) = &e.kind {
                    if let Option::Some(row) = types.call_rows.get(&eid) {
                        self.note_row(id, row, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 });
                    }
                }
            }
            self.note_expr_drops(id, eid, ast, types);
            self.note_callbacks(id, eid, prefix_mod, ast, res_map, types);
            if let Option::Some(row) = types.assoc_call_rows.get(&eid) {
                let n = self.hir.extern_effects.len();
                // A call that leaves the files has its whole row already.
                if n == 0usize || self.hir.extern_effects[n - 1usize].0.index() != id.index() {
                    self.note_row(id, row, SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 });
                }
            }
        }
        id
    }

    fn lower_expr_node(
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
                        // Literals wider than 64 bits have no HIR form: emit an error node so that
                        // Core0 specification lowering fails closed instead of using 0.
                        if il.value_u64.is_none() {
                            return self.hir.alloc_expr(HirExprKind::Error, self.ty_error, mode, HirHygieneMark::ROOT, sp);
                        }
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
                        let lit = self.hir.alloc_expr(HirExprKind::LitInt { value: v, unsigned: uns, suffixed: suf }, ity, mode, HirHygieneMark::ROOT, sp);
                        if il.value_u64.is_none() {
                            self.hir.oversized_lits.push(lit);
                        }
                        lit
                    }
                    ExprKind::Lit(LitAst::Bool(b)) => {
                        self.hir.alloc_expr(HirExprKind::LitBool(*b), self.ty_bool, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Lit(LitAst::Char(c)) => {
                        let tc = self.hir.alloc_ty(HirType::Char);
                        self.hir.alloc_expr(HirExprKind::LitChar(*c), tc, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Path(tp) => {
                        // Constants with a known value lower to that value.
                        if mode == HirMode::Exec {
                            if let Option::Some(cv) = types.expr_const_vals.get(&eid) {
                                if let Option::Some(lit) = self.const_value_expr(*cv, hty, mode, sp.copy()) {
                                    return lit;
                                }
                            }
                        }
                        let mut skip_local_item_lookup = false;
                        if let Option::Some(res) = res_map.expr_res.get(&eid) {
                            match res {
                                Resolution::Local(lid) => {
                                    let known = match self.local_map.get(lid) {
                                        Option::Some(h) => Option::Some(*h),
                                        Option::None => Option::None,
                                    };
                                    if let Option::Some(hl) = known {
                                        let lty = self.local_use_ty(hl, eid, types);
                                        return self.hir.alloc_expr(HirExprKind::Local(hl), lty, mode, HirHygieneMark::ROOT, sp);
                                    }
                                }
                                Resolution::Def(dk, did) => {
                                    if *dk == DefKind::Variant {
                                        if let Option::Some((edid, discr)) = self.variant_info.get(did) {
                                            let ed = *edid;
                                            let dc = *discr;
                                            let eiid = self.ensure_enum_hir_item(ed, types);
                                            if mode == HirMode::Exec && self.variant_field_ids(eiid, dc).len() != 0usize {
                                                self.note_unsupported("a constructor with fields cannot be used as a value", sp.copy());
                                            }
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
                                    let item = match self.def_to_item.get(did) {
                                        Option::Some(i) => Option::Some(*i),
                                        Option::None => Option::None,
                                    };
                                    if let Option::Some(iid) = item {
                                        if mode == HirMode::Exec && self.item_is_fn(iid) {
                                            self.note_unsupported("a function cannot be used as a value", sp.copy());
                                        }
                                        let item_ty = match self.hir.get_item(iid) {
                                            Option::Some(it) => match &it.kind {
                                                HirItemKind::Const { ty, .. } => *ty,
                                                _ => hty,
                                            },
                                            Option::None => hty,
                                        };
                                        let cv = match types.expr_const_vals.get(&eid) { Option::Some(c) => Option::Some(*c), Option::None => Option::None };
                                        return self.alloc_item_ref(iid, item_ty, mode, cv, sp);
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
                            let named = match self.name_locals.get(&s) {
                                Option::Some(h) => Option::Some(*h),
                                Option::None => Option::None,
                            };
                            if let Option::Some(hl) = named {
                                let lty = self.local_use_ty(hl, eid, types);
                                return self.hir.alloc_expr(HirExprKind::Local(hl), lty, mode, HirHygieneMark::ROOT, sp);
                            }
                        }
                        if tp.segs.len() == 2usize {
                            let tnm = self.seg_text(&tp.segs[0usize]);
                            let cnm = self.seg_text(&tp.segs[1usize]);
                            if let Option::Some((v, unsigned, t, is_char)) = self.builtin_prim_const(tnm.as_str(), cnm.as_str()) {
                                if is_char {
                                    let c = if v == 0x10ffffi64 { '\u{10ffff}' } else { '\u{fffd}' };
                                    return self.hir.alloc_expr(HirExprKind::LitChar(c), t, mode, HirHygieneMark::ROOT, sp);
                                }
                                let lit = self.hir.alloc_expr(HirExprKind::LitInt { value: v, unsigned, suffixed: true }, t, mode, HirHygieneMark::ROOT, sp);
                                self.note_signed_const(lit, t, mode, v.cast_unsigned());
                                return lit;
                            }
                        }
                        if mode == HirMode::Exec {
                            if let Option::Some(Resolution::Def(DefKind::Law, _)) = res_map.expr_res.get(&eid) {
                                // A theorem handle (`law_ref`): the identifier the back ends give it.
                                let mut text = String::new();
                                for si in 0usize..tp.segs.len() {
                                    if si > 0usize {
                                        text.push_str("::");
                                    }
                                    let seg = self.seg_text(&tp.segs[si]);
                                    text.push_str(seg.as_str());
                                }
                                let id = law_handle_id(text.as_str()).cast_signed();
                                return self.hir.alloc_expr(HirExprKind::LitInt { value: id, unsigned: true, suffixed: true }, hty, mode, HirHygieneMark::ROOT, sp);
                            }
                        }
                        if res_map.generic_heads.contains_key(&eid) {
                            // A `const` parameter or `T::X`: no item or constant of that name is it.
                            return self.lower_unresolved_ghost_path(tp, hty, mode, sp, extern_open);
                        }
                        let it_opt = if skip_local_item_lookup {
                            Option::None
                        } else {
                            self.lookup_value_path(tp, prefix_mod, mode)
                        };
                        match it_opt {
                            Option::Some(iid) => {
                                if mode == HirMode::Exec && self.item_is_fn(iid) {
                                    self.note_unsupported("a function cannot be used as a value", sp.copy());
                                }
                                let item_ty = match self.hir.get_item(iid) {
                                    Option::Some(it) => match &it.kind {
                                        HirItemKind::Const { ty, .. } => *ty,
                                        _ => hty,
                                    },
                                    Option::None => hty,
                                };
                                let cv = match types.expr_const_vals.get(&eid) { Option::Some(c) => Option::Some(*c), Option::None => Option::None };
                                self.alloc_item_ref(iid, item_ty, mode, cv, sp)
                            }
                            Option::None => {
                                // A constant declared elsewhere with a known value.
                                if let Option::Some(cv) = types.expr_const_vals.get(&eid) {
                                    if let Option::Some(lit) = self.const_value_expr(*cv, hty, mode, sp.copy()) {
                                        return lit;
                                    }
                                }
                                if let Option::Some(Resolution::Def(DefKind::Const | DefKind::AssocConst, _)) = res_map.expr_res.get(&eid) {
                                    if mode == HirMode::Exec {
                                        let text = self.path_text(tp);
                                        self.note_unsupported_name("the value of this constant is not available:", text.as_str(), sp.copy());
                                        return self.hir.alloc_expr(HirExprKind::LitInt { value: 0i64, unsigned: true, suffixed: false }, hty, mode, HirHygieneMark::ROOT, sp);
                                    }
                                }
                                self.lower_unresolved_ghost_path(tp, hty, mode, sp, extern_open)
                            }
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
                        if hop == HirUnOp::MutRef && self.has_unresolved_field(ho, 32u32) {
                            self.note_unsupported("cannot borrow a field whose position is unknown", sp.copy());
                        }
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
                        // `x?` has the success payload's type (`T` of `Option<T>`/`Result<T, E>`).
                        let mut try_ty = hty;
                        if try_ty == self.ty_error {
                            let mut ity = self.hir.expr(hi).ty;
                            for _peel in 0u32..4u32 {
                                if (ity.index() as usize) >= self.hir.types.len() { break; }
                                match self.hir.ty(ity) {
                                    HirType::Ref { inner: r, .. } => { ity = *r; }
                                    HirType::MutRef(r) => { ity = *r; }
                                    _ => { break; }
                                }
                            }
                            if (ity.index() as usize) < self.hir.types.len() {
                                if let HirType::Adt { args, .. } = self.hir.ty(ity) {
                                    // An unsubstituted parameter of the enum itself (an external signature
                                    // that is not known here) says nothing about the payload.
                                    if args.len() > 0usize && self.hir_ty_is_concrete(args[0usize], 8u32) {
                                        try_ty = args[0usize];
                                    }
                                }
                            }
                        }
                        self.hir.alloc_expr(
                            HirExprKind::TryOp { expr: hi, lower: TryLowerKind::EarlyReturn { residual_ty: self.ty_error } },
                            try_ty,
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
                        // `old(x)`: the value of the `&mut` parameter `x` at function entry. Any
                        // other argument stays an unknown call, which no walk can claim.
                        if let Option::Some(Resolution::PreStateOld) = res_map.expr_res.get(callee) {
                            if hargs.len() == 1usize {
                                if let Option::Some(entry) = self.mut_param_named(hargs[0usize].0) {
                                    let ety = self.hir.expr(hargs[0usize].0).ty;
                                    return self.hir.alloc_expr(HirExprKind::Old(entry), ety, mode, HirHygieneMark::ROOT, sp);
                                }
                            }
                        }
                        // Check `T::narrow(e)` -> `HirExprKind::Narrow` and resolved local/same-crate calls.
                        if let Option::Some(ce) = ast.exprs.get(*callee) {
                            if let ExprKind::Path(tp) = &ce.kind {
                                if tp.segs.len() == 2usize && hargs.len() == 1usize {
                                    let mname = self.seg_text(&tp.segs[1usize]);
                                    if mname.as_str() == "narrow" || mname.as_str() == "truncate" {
                                        let tname = self.seg_text(&tp.segs[0usize]);
                                        let ts = tname.as_str();
                                        // A conversion only on a primitive or generic type: `S::truncate`
                                        // or `m::narrow` names a declared function.
                                        let conversion = ts == "u8" || ts == "u16" || ts == "u32" || ts == "u64" || ts == "usize"
                                            || ts == "i8" || ts == "i16" || ts == "i32" || ts == "i64" || ts == "isize"
                                            || ts == "char" || ts == "Self" || self.type_params.contains_key(&tname);
                                        if conversion {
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
                                                        } else if mode == HirMode::Exec {
                                                            let gty = self.hir.expr(hargs[ai].0).ty;
                                                            let gsp = sp.copy();
                                                            let gb = self.hir.alloc_expr(HirExprKind::GhostBlock(hargs[ai].0), gty, HirMode::Exec, HirHygieneMark::ROOT, gsp);
                                                            efs.push((ai + 1usize, gb));
                                                        } else {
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
                                let generic_head = res_map.generic_heads.contains_key(callee);
                                if generic_head {
                                    resolved_callee = Option::None;
                                    disallow_fallback = true;
                                }
                                if resolved_callee.is_none() && !disallow_fallback {
                                    let is_local_var = tp.segs.len() == 1usize
                                        && self.name_locals.contains_key(&self.seg_text(&tp.segs[0usize]));
                                    if !is_local_var {
                                        resolved_callee = self.lookup_value_path(tp, prefix_mod, mode);
                                    }
                                }
                                // A call by type path into another file, or a later `impl`, is a call:
                                // recursion through it must be seen.
                                let late_res = match res_map.expr_res.get(callee) {
                                    Option::Some(Resolution::Err) => res_map.late_fn_res.get(callee),
                                    r => r,
                                };
                                if resolved_callee.is_none() && mode == HirMode::Exec && !generic_head {
                                    if let Option::Some(Resolution::Def(DefKind::Fn, did)) = late_res {
                                        if let Option::Some(iid) = self.method_defs.get(did) { resolved_callee = Option::Some(*iid); }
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
                                    let mut written_ok = true;
                                    for si in 0usize..tp.segs.len() {
                                        if let Option::Some(gargs) = &tp.segs[si].args {
                                            if !self.passes_on_written(gargs, ast) { written_ok = false; }
                                        }
                                    }
                                    let call = self.hir.alloc_expr(
                                        HirExprKind::Call { callee: iid, ty_args: call_ty_args, args: hargs, has_token_index_arg: false },
                                        call_ty,
                                        mode,
                                        HirHygieneMark::ROOT,
                                        sp,
                                    );
                                    self.note_param_call(call, iid, eid, written_ok, types);
                                    return call;
                                }
                                if is_extern_law {
                                    let hcallee = self.lower_expr(*callee, HirMode::Ghost, prefix_mod, ast, res_map, types, extern_open, next);
                                    return self.hir.alloc_expr(
                                        HirExprKind::CallValue { callee_expr: hcallee, args: hargs },
                                        self.ty_unit,
                                        mode,
                                        HirHygieneMark::ROOT,
                                        sp,
                                    );
                                }
                                let mut calls_value = false;
                                if mode == HirMode::Exec && tp.segs.len() == 1usize {
                                    let is_local = match res_map.expr_res.get(callee) {
                                        Option::Some(Resolution::Local(_)) => true,
                                        _ => self.name_locals.contains_key(&self.seg_text(&tp.segs[0usize])),
                                    };
                                    if is_local {
                                        calls_value = true;
                                        self.note_unsupported("calling a closure or function value is not supported", sp.copy());
                                    }
                                }
                                // An unqualified variant would be called as an undefined function.
                                if mode == HirMode::Exec && tp.segs.len() == 1usize {
                                    let n = self.seg_text(&tp.segs[0usize]);
                                    let b = n.as_bytes();
                                    if b.len() > 0usize && b[0usize] >= b'A' && b[0usize] <= b'Z' {
                                        self.note_unsupported_name("unqualified constructors are not supported; qualify", n.as_str(), sp.copy());
                                    }
                                }
                                // A call through a trait of the unit by path would call an undefined symbol.
                                if mode == HirMode::Exec && tp.segs.len() == 2usize && self.local_trait_names.contains_key(&self.seg_text(&tp.segs[0usize])) {
                                    let n = self.seg_text(&tp.segs[0usize]);
                                    self.note_unsupported_name("calls through a trait path are not supported; call the method on the value:", n.as_str(), sp.copy());
                                }
                                if mode == HirMode::Exec && !generic_head && tp.segs.len() == 2usize && self.local_type_names.contains_key(&self.seg_text(&tp.segs[0usize])) {
                                    let n = self.seg_text(&tp.segs[1usize]);
                                    let what = if self.local_default_names.contains_key(&n) {
                                        "calls to trait default methods are not supported:"
                                    } else {
                                        "calls by type path that resolve to no code are not supported:"
                                    };
                                    self.note_unsupported_name(what, n.as_str(), sp.copy());
                                }
                                if mode == HirMode::Exec && self.unit_has_expansions && res_map.unknown_roots.contains_key(callee) {
                                    let n = self.seg_text(&tp.segs[0usize]);
                                    self.note_unsupported_name("calls of names that `comptime` may generate are not supported:", n.as_str(), sp.copy());
                                }
                                // `todo` is open proof debt: its `requires false` must not go unchecked.
                                if mode == HirMode::Exec && tp.segs.len() > 0usize && self.seg_text(&tp.segs[tp.segs.len() - 1usize]).as_str() == "todo" {
                                    self.note_unsupported("`todo()` is open proof debt", sp.copy());
                                }
                                // `u32::wrapping_add(a, b)` is `a.wrapping_add(b)`: an operation, not a call.
                                if tp.segs.len() == 2usize && hargs.len() > 0usize {
                                    let owner = self.seg_text(&tp.segs[0usize]);
                                    let member = self.seg_text(&tp.segs[1usize]);
                                    if HirLowerer::is_int_type_name(owner.as_str()) && HirLowerer::is_int_method_name(member.as_str()) {
                                        let fn_nm = Name::str1(member.as_str());
                                        let fexpr = self.hir.alloc_expr(
                                            HirExprKind::Field { base: hargs[0usize].0, field_index: 0usize, field_name: Option::Some(fn_nm), field_is_ghost: mode == HirMode::Ghost },
                                            self.ty_error,
                                            mode,
                                            HirHygieneMark::ROOT,
                                            sp.copy(),
                                        );
                                        let call = self.hir.alloc_expr(HirExprKind::CallValue { callee_expr: fexpr, args: hargs }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                                        self.note_extern_row(call, eid, mode, types, true, sp);
                                        return call;
                                    }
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
                                        if si == 0usize && generic_head {
                                            // Not a name any declaration or import can be matched with.
                                            full_s.push('<');
                                            full_s.push_str(seg_s.as_str());
                                            full_s.push('>');
                                        } else {
                                            full_s.push_str(seg_s.as_str());
                                        }
                                    }
                                    let full_nm = Name::str1(full_s.as_str());
                                    let mut rty = hty;
                                    if self.is_error_ty(rty) {
                                        if let Option::Some(t) = self.extern_int_ty(&full_s, extern_open) { rty = t; }
                                    }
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
                                    // `Trait::f(x, ..)` on a generic `x` dispatches as `x.f(..)` does.
                                    let mut on_generic = false;
                                    let mut arg_shrinks = false;
                                    if args.len() > 0usize && hargs.len() > 0usize {
                                        let a0 = args[0usize].expr;
                                        on_generic = self.receiver_is_generic(a0, hargs[0usize].0, types);
                                        arg_shrinks = on_generic && self.receiver_shrinks(a0, hargs[0usize].0, ast, types);
                                    }
                                    let call = self.hir.alloc_expr(HirExprKind::CallValue { callee_expr: hcallee, args: hargs }, rty, mode, HirHygieneMark::ROOT, sp.copy());
                                    if let Option::Some(path) = self.extern_path(&full_s) {
                                        if extern_open.std_sigs.contains_key(&path) { self.hir.std_results.push(call); }
                                    }
                                    if !generic_head && !calls_value {
                                        if let Option::Some(Resolution::Def(DefKind::Fn, did)) = late_res {
                                            self.hir.cross_calls.push((call, *did));
                                        }
                                    }
                                    // `f(..)` of a local is an application of what it holds.
                                    let held = match res_map.expr_res.get(callee) {
                                        Option::Some(Resolution::Local(_)) => true,
                                        _ => tp.segs.len() == 1usize && self.name_locals.contains_key(&self.seg_text(&tp.segs[0usize])),
                                    };
                                    if held && !HirLowerer::is_ghost_fn_value(*callee, types) { self.hir.unchecked_applies.push(call); }
                                    // A function value's effects are where it was made: a closure
                                    // written out or a function named.
                                    if !calls_value {
                                        self.note_extern_row(call, eid, mode, types, false, sp);
                                    }
                                    if tp.segs.len() >= 2usize {
                                        let first = self.seg_text(&tp.segs[0usize]);
                                        let last = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                                        let param = self.type_params.contains_key(&first);
                                        let shrinks = param && tp.segs.len() == 2usize && match self.type_params.get(&first) {
                                            Option::Some(g) => self.is_shrink_param(*g),
                                            Option::None => false,
                                        };
                                        let by_type = param || first.as_str() == "Self";
                                        let generic = by_type || on_generic;
                                        let smaller = if by_type { shrinks } else { arg_shrinks };
                                        self.note_dispatch(call, last.as_str(), generic, smaller);
                                        if !generic {
                                            let mut of: Vec<ExprId> = Vec::new();
                                            for i in 0usize..args.len() { of.push(args[i].expr); }
                                            self.note_external_dispatch(call, last.as_str(), &of, res_map, types);
                                        }
                                    }
                                    return call;
                                }
                            }
                        }
                        if mode == HirMode::Exec {
                            self.note_unsupported("calls through a computed value are not supported", sp.copy());
                        }
                        let hcallee = self.lower_expr(*callee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let call = self.hir.alloc_expr(HirExprKind::CallValue { callee_expr: hcallee, args: hargs }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                        let qualified = match ast.exprs.get(*callee) {
                            Option::Some(ce) => match &ce.kind { ExprKind::QualPath(_) => true, _ => false },
                            Option::None => false,
                        };
                        if !qualified && !HirLowerer::is_ghost_fn_value(*callee, types) { self.hir.unchecked_applies.push(call); }
                        if qualified {
                            self.note_extern_row(call, eid, mode, types, false, sp);
                        }
                        call
                    }
                    ExprKind::MethodCall { receiver, method, args, turbofish, .. } => {
                        let hrecv = self.lower_expr(*receiver, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let mtext = self.span_text(*method);
                        let mut hargs: Vec<(HirExprId, bool)> = Vec::with_capacity(args.len() + 1usize);
                        hargs.push((hrecv, false));
                        for i in 0usize..args.len() {
                            let am = if args[i].is_ghost { HirMode::Ghost } else { mode };
                            let ha = self.lower_expr(args[i].expr, am, prefix_mod, ast, res_map, types, extern_open, next);
                            hargs.push((ha, args[i].is_ghost));
                        }
                        let callee = self.resolve_method_callee(*receiver, hrecv, mtext.as_str(), prefix_mod, ast, res_map, types);
                        // Without an impl item, a default trait method has no code to call.
                        if callee.is_none() && mode == HirMode::Exec {
                            let default = match types.resolved_method_defs.get(&eid) {
                                Option::Some(d) => types.default_methods.contains_key(d),
                                Option::None => false,
                            };
                            if default {
                                self.note_unsupported_name("calls to trait default methods are not supported:", mtext.as_str(), sp.copy());
                            } else if self.method_needs_unit_code(*receiver, mtext.as_str(), res_map, types) {
                                self.note_unsupported_name("methods with no code in this unit are not supported:", mtext.as_str(), sp.copy());
                            }
                        }
                        if let Option::Some(iid) = callee {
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
                            let call = self.hir.alloc_expr(
                                HirExprKind::Call { callee: iid, ty_args: Vec::new(), args: hargs, has_token_index_arg: false },
                                call_ty,
                                mode,
                                HirHygieneMark::ROOT,
                                sp,
                            );
                            self.hir.method_syntax_calls.push(call);
                            let written_ok = match turbofish {
                                Option::Some(tf) => self.passes_on_written(tf, ast),
                                Option::None => true,
                            };
                            self.note_param_call(call, iid, eid, written_ok, types);
                            call
                        } else {
                            let fn_nm = if mtext.is_empty() { Name::str1("method") } else { Name::str1(mtext.as_str()) };
                            let fexpr = self.hir.alloc_expr(
                                HirExprKind::Field { base: hrecv, field_index: 0usize, field_name: Option::Some(fn_nm), field_is_ghost: mode == HirMode::Ghost },
                                hty,
                                mode,
                                HirHygieneMark::ROOT,
                                sp.copy(),
                            );
                            let call = self.hir.alloc_expr(HirExprKind::CallValue { callee_expr: fexpr, args: hargs }, hty, mode, HirHygieneMark::ROOT, sp.copy());
                            self.note_extern_row(call, eid, mode, types, false, sp);
                            let generic = self.receiver_is_generic(*receiver, hrecv, types);
                            let shrinks = generic && self.receiver_shrinks(*receiver, hrecv, ast, types);
                            self.note_dispatch(call, mtext.as_str(), generic, shrinks);
                            if !generic {
                                if let Option::Some(d) = types.resolved_method_defs.get(&eid) {
                                    self.hir.cross_calls.push((call, *d));
                                }
                            }
                            // The method may be declared in a file not lowered here, so its
                            // `&mut self` is noted from the call: the name alone does not say it
                            // only reads.
                            let by_mut = match types.method_self_passing.get(&eid) {
                                Option::Some(p) => *p == 3u8,
                                Option::None => false,
                            };
                            if by_mut {
                                self.hir.mut_methods.push(String::from_str(mtext.as_str()));
                            }
                            if !generic {
                                let mut of: Vec<ExprId> = Vec::new();
                                of.push(*receiver);
                                for i in 0usize..args.len() { of.push(args[i].expr); }
                                self.note_external_dispatch(call, mtext.as_str(), &of, res_map, types);
                            }
                            call
                        }
                    }
                    ExprKind::Field { base, member, .. } => {
                        let hb = self.lower_expr(*base, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let ms = self.span_text(*member);
                        let fnm = if ms.is_empty() { Option::None } else { Option::Some(Name::str1(ms.as_str())) };
                        let mut fidx: usize = FIELD_UNRESOLVED;
                        let mut fghost: bool = false;
                        let mut fty = hty;
                        if let Option::Some(sitem) = self.field_base_struct(hb, *base, types) {
                            let sfields = match self.struct_field_ids(sitem) {
                                Option::Some(f) => f,
                                Option::None => Vec::new(),
                            };
                            // The index is the position in the item's field list (ghost fields last).
                            for fi in 0usize..sfields.len() {
                                let fl = self.hir.field(sfields[fi]);
                                let mut matched = false;
                                if let Option::Some(fln) = &fl.name {
                                    if fln.eq(&Name::str1(ms.as_str())) {
                                        matched = true;
                                    }
                                }
                                if matched {
                                    fidx = fi;
                                    fghost = fl.mode == HirMode::Ghost;
                                    // The checker records no type for some contract expressions;
                                    // contracts need the declared one to read a field's signedness
                                    // and width.
                                    if self.is_error_ty(fty) && (fl.ty.index() as usize) < self.hir.types.len() {
                                        match self.hir.ty(fl.ty) {
                                            HirType::GenericParam(_) | HirType::AssocType { .. } => {}
                                            _ => { fty = fl.ty; }
                                        }
                                    }
                                    break;
                                }
                            }
                            if fidx == FIELD_UNRESOLVED && !sfields.is_empty() {
                                self.note_unsupported_name("struct has no field", ms.as_str(), sp.copy());
                            }
                        }
                        let ext_pos = if fidx == FIELD_UNRESOLVED {
                            self.external_field_position(*base, ms.as_str(), types)
                        } else {
                            Option::None
                        };
                        let fe = self.hir.alloc_expr(HirExprKind::Field { base: hb, field_index: fidx, field_name: fnm, field_is_ghost: fghost }, fty, mode, HirHygieneMark::ROOT, sp);
                        if let Option::Some(pos) = ext_pos {
                            self.hir.extern_field_reads.push((fe, u32::truncate(pos)));
                        }
                        fe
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
                        let n = self.array_len(*count, ast);
                        if n == ARRAY_LEN_UNKNOWN {
                            self.note_unsupported("repeat count is not a known constant", sp.copy());
                        }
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
                                let vfield_ids = self.variant_field_ids(eiid, dc);
                                if base.is_some() {
                                    self.note_unsupported("`..base` is not supported in enum variant literals", sp.copy());
                                }
                                let named = vfield_ids.is_empty()
                                    || (vfield_ids[0usize].index() as usize) >= self.hir.fields.len()
                                    || self.hir.field(vfield_ids[0usize]).name.is_some();
                                if !named && vfield_ids.len() > 1usize {
                                    self.note_unsupported("field names of this external enum variant are unknown", sp.copy());
                                }
                                let tag_e = self.hir.alloc_expr(
                                    HirExprKind::LitInt { value: dc as i64, unsigned: true, suffixed: true },
                                    self.ty_u64,
                                    mode,
                                    HirHygieneMark::ROOT,
                                    sp.copy(),
                                );
                                let mut efs: Vec<(usize, HirExprId)> = Vec::with_capacity(1usize + fields.len());
                                efs.push((dc as usize, tag_e));
                                let mut taken: Vec<bool> = Vec::with_capacity(vfield_ids.len());
                                for _ in 0usize..vfield_ids.len() {
                                    taken.push(false);
                                }
                                // Source order is evaluation order; the index of payload slot `k` is `k + 1`.
                                for fi in 0usize..fields.len() {
                                    if let FieldInitAst::Field { is_ghost, name, value, span: fsp, .. } = &fields[fi] {
                                        let fsrc = HirLowerer::to_src_span(*fsp);
                                        let mut slot: Option<usize> = Option::None;
                                        for vi in 0usize..vfield_ids.len() {
                                            if self.field_matches_span(vfield_ids[vi], *name) {
                                                slot = Option::Some(vi);
                                                break;
                                            }
                                        }
                                        if slot.is_none() && !named && vfield_ids.len() == 1usize {
                                            slot = Option::Some(0usize);
                                        }
                                        let slot_ix = match slot {
                                            Option::Some(s) => {
                                                if s < taken.len() {
                                                    if taken[s] {
                                                        self.note_unsupported("field specified twice", fsrc.copy());
                                                    }
                                                    taken.update(s, |t| *t = true);
                                                }
                                                s
                                            }
                                            Option::None => {
                                                let ns = self.span_text(*name);
                                                let why = if vfield_ids.is_empty() { "the fields of this external enum variant are unknown:" } else { "unknown variant field" };
                                                self.note_unsupported_name(why, ns.as_str(), fsrc.copy());
                                                fi
                                            }
                                        };
                                        let fm = if *is_ghost { HirMode::Ghost } else { mode };
                                        let inner = match value {
                                            Option::Some(ve) => self.lower_expr(*ve, fm, prefix_mod, ast, res_map, types, extern_open, next),
                                            Option::None => self.shorthand_field(*name, fm, fsrc.copy()),
                                        };
                                        let fexpr = self.ghost_field_value(inner, *is_ghost, mode, fsrc);
                                        efs.push((slot_ix.wrapping_add(1usize), fexpr));
                                    }
                                }
                                for vi in 0usize..taken.len() {
                                    if !taken[vi] {
                                        self.note_unsupported("variant literal is missing fields", sp.copy());
                                        break;
                                    }
                                }
                                let ety = self.enum_expr_hir_ty(eiid, hty);
                                let lit_e = self.hir.alloc_expr(
                                    HirExprKind::StructLit { item: eiid, fields: efs },
                                    ety,
                                    mode,
                                    HirHygieneMark::ROOT,
                                    sp,
                                );
                                return lit_e;
                            }
                        }
                        let resolved_item: Option<HirItemId> = match res_map.expr_res.get(&eid) {
                            Option::Some(Resolution::Def(DefKind::Struct, did) | Resolution::SelfType(did)) => {
                                match self.def_to_item.get(did) {
                                    Option::Some(iid) => Option::Some(*iid),
                                    Option::None => Option::None,
                                }
                            }
                            _ => Option::None,
                        };
                        let it_opt = match resolved_item {
                            Option::Some(iid) => Option::Some(iid),
                            Option::None => {
                                self.lookup_value_path(path, prefix_mod, mode)
                            }
                        };
                        let mut sitem = match it_opt {
                            Option::Some(iid) => iid,
                            Option::None => HirItemId(0u32),
                        };
                        let has_local_struct = it_opt.is_some() && self.struct_field_ids(sitem).is_some();
                        let sfields: Vec<HirFieldId> = match self.struct_field_ids(sitem) {
                            Option::Some(f) if has_local_struct => f,
                            _ => Vec::new(),
                        };
                        // The layout of a struct declared elsewhere comes from the type checker.
                        let ext_order: Vec<String> = if has_local_struct {
                            Vec::new()
                        } else {
                            match res_map.expr_res.get(&eid) {
                                Option::Some(Resolution::Def(_, did) | Resolution::SelfType(did)) => match types.struct_field_order.get(did) {
                                    Option::Some(order) => order.clone(),
                                    Option::None => Vec::new(),
                                },
                                _ => Vec::new(),
                            }
                        };
                        let known_order = !ext_order.is_empty();
                        if !has_local_struct {
                            if known_order && base.is_some() {
                                self.note_unsupported("`..base` is not supported for a struct declared in another file", sp.copy());
                            } else if !known_order && (fields.len() > 1usize || base.is_some()) {
                                self.note_unsupported("field positions of this external struct are unknown", sp.copy());
                            }
                        }
                        let mut stub_fields: Vec<HirFieldId> = if !has_local_struct {
                            Vec::with_capacity(fields.len())
                        } else {
                            Vec::new()
                        };
                        let slots = if has_local_struct { sfields.len() } else { ext_order.len() };
                        let mut taken: Vec<bool> = Vec::with_capacity(slots);
                        for _ in 0usize..slots {
                            taken.push(false);
                        }
                        // Ghost positions of an external struct, as written in this literal.
                        let mut ghost_slots: Vec<usize> = Vec::new();
                        // Source order is evaluation order; each entry carries its field index.
                        let mut hfields: Vec<(usize, HirExprId)> = Vec::with_capacity(fields.len());
                        for fi in 0usize..fields.len() {
                            if let FieldInitAst::Field { is_ghost, name, value, span: fsp, .. } = &fields[fi] {
                                let fsrc = HirLowerer::to_src_span(*fsp);
                                let mut decl_idx = fi;
                                if has_local_struct {
                                    let mut found = false;
                                    for sfi in 0usize..sfields.len() {
                                        if self.field_matches_span(sfields[sfi], *name) {
                                            decl_idx = sfi;
                                            found = true;
                                            break;
                                        }
                                    }
                                    if !found {
                                        let ns = self.span_text(*name);
                                        self.note_unsupported_name("unknown struct field", ns.as_str(), fsrc.copy());
                                    } else if decl_idx < taken.len() {
                                        if taken[decl_idx] {
                                            self.note_unsupported("field specified twice", fsrc.copy());
                                        }
                                        taken.update(decl_idx, |t| *t = true);
                                    }
                                } else if known_order {
                                    let ns = self.span_text(*name);
                                    let mut found = false;
                                    for oi in 0usize..ext_order.len() {
                                        if ext_order[oi].as_str() == ns.as_str() {
                                            decl_idx = oi;
                                            found = true;
                                            break;
                                        }
                                    }
                                    if !found {
                                        self.note_unsupported_name("unknown struct field", ns.as_str(), fsrc.copy());
                                    } else if decl_idx < taken.len() {
                                        if taken[decl_idx] {
                                            self.note_unsupported("field specified twice", fsrc.copy());
                                        }
                                        taken.update(decl_idx, |t| *t = true);
                                        if *is_ghost {
                                            ghost_slots.push(decl_idx);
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
                                let fm = if *is_ghost { HirMode::Ghost } else { mode };
                                let inner = match value {
                                    Option::Some(ve) => self.lower_expr(*ve, fm, prefix_mod, ast, res_map, types, extern_open, next),
                                    Option::None => self.shorthand_field(*name, fm, fsrc.copy()),
                                };
                                let fexpr = self.ghost_field_value(inner, *is_ghost, mode, fsrc);
                                hfields.push((decl_idx, fexpr));
                            }
                        }
                        // A stub for a known layout lists its fields by position.
                        if known_order {
                            for oi in 0usize..ext_order.len() {
                                let mut is_ghost_slot = false;
                                for gi in 0usize..ghost_slots.len() {
                                    if ghost_slots[gi] == oi {
                                        is_ghost_slot = true;
                                    }
                                }
                                let sfid = self.hir.alloc_field(
                                    Option::Some(Name::str1(ext_order[oi].as_str())),
                                    oi,
                                    self.ty_error,
                                    Visibility::Pub,
                                    if is_ghost_slot { HirMode::Ghost } else { mode },
                                    Linearity::Discardable,
                                    sp.copy(),
                                );
                                stub_fields.push(sfid);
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
                            // The base is read once per missing field below, so it must be a place.
                            if !self.is_pure_place(hbase, 32u32) {
                                self.note_unsupported("`..base` must be a variable or a field of one", sp.copy());
                            }
                            if has_local_struct {
                                for sfi in 0usize..sfields.len() {
                                    if sfi < taken.len() && !taken[sfi] {
                                        let fid = sfields[sfi];
                                        let fty = self.hir.field(fid).ty;
                                        let fname = match &self.hir.field(fid).name {
                                            Option::Some(n) => Option::Some(n.clone()),
                                            Option::None => Option::None,
                                        };
                                        let fis_ghost = self.hir.field(fid).mode == HirMode::Ghost;
                                        let fmode = if fis_ghost { HirMode::Ghost } else { mode };
                                        let fproj = self.hir.alloc_expr(
                                            HirExprKind::Field { base: hbase, field_index: sfi, field_name: fname, field_is_ghost: fis_ghost },
                                            fty,
                                            fmode,
                                            HirHygieneMark::ROOT,
                                            sp.copy(),
                                        );
                                        let fval = self.ghost_field_value(fproj, fis_ghost, mode, sp.copy());
                                        hfields.push((sfi, fval));
                                    }
                                }
                            } else {
                                hfields.push((fields.len(), hbase));
                            }
                        } else {
                            for sfi in 0usize..taken.len() {
                                if !taken[sfi] {
                                    self.note_unsupported("struct literal is missing fields", sp.copy());
                                    break;
                                }
                            }
                        }
                        let lit_e = self.hir.alloc_expr(HirExprKind::StructLit { item: sitem, fields: hfields }, hty, mode, HirHygieneMark::ROOT, sp);
                        lit_e
                    }
                    ExprKind::Block(bid) => self.lower_block_expr(*bid, mode, prefix_mod, ast, res_map, types, extern_open, next),
                    // A `let` outside an `if` or `while` head would lose its bindings.
                    ExprKind::CondLet { .. } => self.unsupported_expr("`let` in a condition of this form", mode, sp),
                    ExprKind::If { cond, then_block, else_expr } => {
                        let mut parts: Vec<ExprId> = Vec::new();
                        push_and_parts(ast, *cond, &mut parts, 256u32);
                        if chain_binds(ast, &parts) {
                            self.lower_let_chain(&parts, *then_block, *else_expr, Option::None, hty, sp, mode, prefix_mod, ast, res_map, types, extern_open, next)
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
                        // A loop takes the next loop id before lowering anything inside it.
                        let target = match ast.exprs.get(*body) {
                            Option::Some(b) => match &b.kind {
                                ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. } => self.next_loop_id,
                                _ => u32::MAX,
                            },
                            Option::None => u32::MAX,
                        };
                        self.label_stack.push((self.span_text(*label), target));
                        let inner = self.lower_expr(*body, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let _ = self.label_stack.pop();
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
                        let mut parts: Vec<ExprId> = Vec::new();
                        push_and_parts(ast, *cond, &mut parts, 256u32);
                        let binds = chain_binds(ast, &parts);
                        let hc = if binds {
                            HirExprId(0u32)
                        } else {
                            self.lower_expr(*cond, mode, prefix_mod, ast, res_map, types, extern_open, next)
                        };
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
                        if binds {
                            let hb = self.lower_let_chain(&parts, *body, Option::None, Option::Some(lid), self.ty_unit, sp.copy(), mode, prefix_mod, ast, res_map, types, extern_open, next);
                            self.restore_local_names(mark);
                            self.hir.alloc_expr(HirExprKind::Loop { loop_id: lid, label: Option::None, invariants: invs, decreases: dec, body: hb }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                        } else {
                            let hb = self.lower_block_expr(*body, mode, prefix_mod, ast, res_map, types, extern_open, next);
                            self.restore_local_names(mark);
                            self.hir.alloc_expr(HirExprKind::While { loop_id: lid, label: Option::None, cond: hc, invariants: invs, decreases: dec, body: hb }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                        }
                    }
                    ExprKind::For { pat, iter_expr, clauses, body, .. } => {
                        let lid = HirLoopId(self.next_loop_id);
                        self.next_loop_id += 1u32;
                        let hiter = self.lower_expr(*iter_expr, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        // A vector declared in `std` has no local item; give the iterator its type.
                        if let Option::Some(elem) = types.vec_for_iters.get(iter_expr) {
                            let helem = self.lower_sem_ty(*elem, types, 16u32);
                            let vec_item = self.ensure_ext_struct_by_path("std::alloc::vec::Vec");
                            let mut args: Vec<HirTyId> = Vec::with_capacity(1usize);
                            args.push(helem);
                            let vty = self.hir.alloc_ty(HirType::Adt { item: vec_item, args });
                            if (hiter.index() as usize) < self.hir.exprs.len() {
                                self.hir.exprs.update(hiter.index() as usize, |e| e.ty = vty);
                            }
                        }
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
                        self.closure_depth = self.closure_depth.wrapping_add(1u32);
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
                                let mut claims = false;
                                for ci in 0u32..clauses.len() {
                                    let Option::Some(cl) = ast.clauses.get(clauses.at(ci)) else { continue; };
                                    if let AstClauseKind::Requires = cl.kind { continue; }
                                    claims = true;
                                }
                                if claims && mode == HirMode::Exec {
                                    self.note_unsupported("a contract of a closure is never proven; nothing checks it", sp.copy());
                                }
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
                        self.closure_depth = self.closure_depth.wrapping_sub(1u32);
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
                    ExprKind::Break { label, value } => {
                        let hv = match value {
                            Option::Some(v) => Option::Some(self.lower_expr(*v, mode, prefix_mod, ast, res_map, types, extern_open, next)),
                            Option::None => Option::None,
                        };
                        let target = self.label_target(*label, sp.copy());
                        self.hir.alloc_expr(HirExprKind::Break { target, value: hv }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Continue { label } => {
                        let target = self.label_target(*label, sp.copy());
                        self.hir.alloc_expr(HirExprKind::Continue { target }, self.ty_unit, mode, HirHygieneMark::ROOT, sp)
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
                    ExprKind::Lit(LitAst::Byte(b)) => {
                        let ty = if hty == self.ty_error { self.hir.alloc_int_ty(IntKind::U8) } else { hty };
                        self.hir.alloc_expr(HirExprKind::LitInt { value: (*b) as i64, unsigned: true, suffixed: true }, ty, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::Lit(LitAst::Str(s) | LitAst::RawStr { span: s, .. }) => {
                        let text = match decode_str_literal(self.src.as_slice(), *s) {
                            Option::Some(bytes) => match String::from_utf8(bytes) {
                                lang::result::Result::Ok(t) => Option::Some(t),
                                lang::result::Result::Err(_) => Option::None,
                            },
                            Option::None => Option::None,
                        };
                        match text {
                            Option::Some(t) => self.hir.alloc_expr(HirExprKind::LitStr(t), hty, mode, HirHygieneMark::ROOT, sp),
                            Option::None => self.unsupported_expr("this string literal cannot be decoded", mode, sp),
                        }
                    }
                    ExprKind::Lit(LitAst::ByteStr(s)) => {
                        match decode_str_literal(self.src.as_slice(), *s) {
                            Option::Some(bytes) => {
                                let u8_ty = self.hir.alloc_int_ty(IntKind::U8);
                                let mut elems: Vec<HirExprId> = Vec::with_capacity(bytes.len());
                                for i in 0usize..bytes.len() {
                                    elems.push(self.hir.alloc_expr(HirExprKind::LitInt { value: bytes[i] as i64, unsigned: true, suffixed: true }, u8_ty, mode, HirHygieneMark::ROOT, sp.copy()));
                                }
                                self.hir.alloc_expr(HirExprKind::ArrayLit(elems), hty, mode, HirHygieneMark::ROOT, sp)
                            }
                            Option::None => self.unsupported_expr("this byte string literal cannot be decoded", mode, sp),
                        }
                    }
                    ExprKind::Lit(LitAst::FStr(_)) => self.unsupported_expr("format strings are not supported", mode, sp),
                    // Proof steps carry no value and do not run. Nothing checks their claims, so they
                    // stay in the tree as a proof node: a function holding one is refused.
                    ExprKind::Calc { .. } | ExprKind::Induction { .. } => {
                        let start = self.hir.alloc_expr(HirExprKind::LitBool(true), hty, mode, HirHygieneMark::ROOT, sp.copy());
                        self.hir.alloc_expr(HirExprKind::Calc { start, steps: Vec::new() }, hty, mode, HirHygieneMark::ROOT, sp)
                    }
                    // Refused, but what the scrutinee does, less what the arms handle, and what
                    // the arms do are still done here: a row must name it.
                    ExprKind::Handle { scrutinee, arms, .. } => {
                        self.note_unsupported("effect handlers (`handle`) are not supported", sp.copy());
                        let first = self.hir.exprs.len();
                        let hs = self.lower_expr(*scrutinee, mode, prefix_mod, ast, res_map, types, extern_open, next);
                        let after = self.hir.exprs.len();
                        let mut stmts: Vec<HirStmtId> = Vec::new();
                        let mut handled: Vec<String> = Vec::new();
                        for ai in 0u32..arms.len() {
                            let Option::Some(arm) = ast.handler_arms.get(arms.at(ai)) else { continue; };
                            let n = arm.op_path.segs.len();
                            if n >= 2usize {
                                let name = self.seg_text(&arm.op_path.segs[n - 2usize]);
                                handled.push(name);
                            }
                            let mark = self.local_undo.len();
                            for pi in 0usize..arm.params.len() {
                                let _ = self.lower_pat(arm.params[pi], mode, self.ty_error, ast, res_map, types, next);
                            }
                            match &arm.body {
                                crate::parse::ArmBody::Expr(be) => {
                                    let h = self.lower_expr(*be, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                    stmts.push(self.hir.alloc_stmt(HirStmtKind::Expr { expr: h, has_semi: true }, mode, sp.copy()));
                                }
                                crate::parse::ArmBody::Assign { lhs, rhs, .. } => {
                                    let h = self.lower_expr(*lhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                    stmts.push(self.hir.alloc_stmt(HirStmtKind::Expr { expr: h, has_semi: true }, mode, sp.copy()));
                                    let h = self.lower_expr(*rhs, mode, prefix_mod, ast, res_map, types, extern_open, next);
                                    stmts.push(self.hir.alloc_stmt(HirStmtKind::Expr { expr: h, has_semi: true }, mode, sp.copy()));
                                }
                            }
                            self.restore_local_names(mark);
                        }
                        // No arms: check8 removes the handled effects and asks nothing of them.
                        let he = self.hir.alloc_expr(
                            HirExprKind::Handle {
                                scrutinee: hs, invariants: Vec::new(), arms: Vec::new(), handled_effects: Vec::new(),
                                captured_locals: Vec::new(), is_ghost: mode == HirMode::Ghost,
                            },
                            self.ty_error, mode, HirHygieneMark::ROOT, sp.copy(),
                        );
                        // The arms handle these in the scrutinee, its calls included.
                        for i in first..after {
                            let mut names: Vec<String> = Vec::new();
                            for k in 0usize..handled.len() { names.push(handled[k].clone()); }
                            self.hir.absorbed.push((HirExprId(u32::truncate(i)), names));
                        }
                        self.hir.absorbed.push((he, handled));
                        stmts.push(self.hir.alloc_stmt(HirStmtKind::Expr { expr: he, has_semi: true }, mode, sp.copy()));
                        let refused = self.hir.alloc_expr(HirExprKind::Error, self.ty_error, mode, HirHygieneMark::ROOT, sp.copy());
                        self.hir.alloc_expr(HirExprKind::Block { stmts, tail: Option::Some(refused) }, self.ty_error, mode, HirHygieneMark::ROOT, sp)
                    }
                    ExprKind::QualPath(_) => self.unsupported_expr("qualified paths (`<T as Trait>::item`) are not supported", mode, sp),
                    ExprKind::Quote { .. } | ExprKind::Splice(_) => self.unsupported_expr("quotation is not supported", mode, sp),
                    _ => self.unsupported_expr("this expression is not supported", mode, sp),
                }
            }
        }
    }

    /// Whether `t`, behind any references, is a struct imported from `std` or `lang`.
    fn is_std_ty(&self, t: HirTyId) -> bool {
        let mut cur = t;
        for _ in 0usize..8usize {
            if (cur.index() as usize) >= self.hir.types.len() { return false; }
            match self.hir.ty(cur) {
                HirType::Ref { inner, .. } => { cur = *inner; }
                HirType::MutRef(inner) => { cur = *inner; }
                HirType::Adt { item, .. } => {
                    let Option::Some(it) = self.hir.get_item(*item) else { return false; };
                    let comps = it.name.components();
                    if comps.len() != 1usize { return false; }
                    let NameComponent::Str(s) = &comps[0usize] else { return false; };
                    return s.as_str().starts_with("std::") || s.as_str().starts_with("lang::");
                }
                _ => return false,
            }
        }
        false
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

    /// Whether `it` carries `#[derive(..)]` listing `Copy` or `Clone`.
    fn derives_copy_or_clone(&self, it: &crate::parse::Item, ast: &AstArena) -> bool with Alloc {
        for ai in 0u32..it.meta.attrs.len() {
            let Option::Some(a) = ast.attrs.get(it.meta.attrs.at(ai)) else { continue; };
            let last = a.path.segs.len();
            if last == 0usize || self.path_seg_text(&a.path.segs[last - 1usize]).as_str() != "derive" { continue; }
            let Option::Some(args) = &a.args else { continue; };
            for gi in 0usize..args.len() {
                let crate::parse::AttrArgAst::Pos(eid) = &args[gi] else { continue; };
                let Option::Some(ae) = ast.exprs.get(*eid) else { continue; };
                let ExprKind::Path(tp) = &ae.kind else { continue; };
                if tp.segs.len() > 0usize {
                    let n = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                    if n.as_str() == "Copy" || n.as_str() == "Clone" {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn note_mut_method(&mut self, f: &FnItem) with Alloc {
        if let Option::Some(sp) = f.params.self_param {
            if sp.is_ref && sp.is_mut {
                let (_, s, _) = self.decl_name(&f.name);
                self.hir.mut_methods.push(s);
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
                ItemKind::Comptime(_) | ItemKind::Splice(_) => {
                    self.unit_has_expansions = true;
                }
                ItemKind::Impl(imp) => {
                    if let Option::Some(tr) = imp.trait_ty {
                        let t = self.type_key_from_ast(tr, ast, 4u32);
                        if t.as_str() == "Copy" || t.as_str() == "Clone" {
                            let n = self.type_key_from_ast(imp.self_ty, ast, 4u32);
                            let _ = self.local_copy_names.insert(n, true);
                        }
                    }
                    for mi in 0usize..imp.members.len() {
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind { self.note_mut_method(f); }
                    }
                }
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
                    let (_, tname, _) = self.decl_name(&st.name);
                    if self.derives_copy_or_clone(it, ast) {
                        let _ = self.local_copy_names.insert(tname.clone(), true);
                    }
                    let _ = self.local_type_names.insert(tname, true);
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
                    let (_, tname, _) = self.decl_name(&en.name);
                    if self.derives_copy_or_clone(it, ast) {
                        let _ = self.local_copy_names.insert(tname.clone(), true);
                    }
                    let _ = self.local_type_names.insert(tname, true);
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
                    let (_, tname, _) = self.decl_name(&tr.name);
                    let _ = self.local_trait_names.insert(tname, true);
                    for mi in 0usize..tr.members.len() {
                        if let TraitMemberKind::Fn(f) = &tr.members[mi].kind {
                            self.note_mut_method(f);
                            let (_, tn, _) = self.decl_name(&tr.name);
                            let (_, mn, _) = self.decl_name(&f.name);
                            let (div, trap) = self.row_div_trap(&f.tail.row);
                            self.trait_rows.push((tn, mn, div, trap));
                            if f.body.is_some() {
                                let (_, mname, _) = self.decl_name(&f.name);
                                let _ = self.local_default_names.insert(mname, true);
                            }
                        }
                    }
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
                    let (_, tname, _) = self.decl_name(&ta.name);
                    let _ = self.local_type_names.insert(tname, true);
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
            let vis = HirLowerer::lower_vis(&it.mods.vis);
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
                    self.note_fn_name_site(&f.name, hir_id);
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
                            let order = record_field_order(fs);
                            for oi in 0usize..order.len() {
                                let fi = order[oi];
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
                                    let fv = HirLowerer::lower_vis(fvis);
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
                            if !is_ghost && tuple_ghost_before_exec(fs) {
                                self.note_unsupported("a `ghost` tuple field must follow all executable fields", sp.copy());
                            }
                            for fi in 0usize..fs.len() {
                                let tf = &fs[fi];
                                let fv = HirLowerer::lower_vis(&tf.vis);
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
                                if !is_ghost && tuple_ghost_before_exec(fs) {
                                    self.note_unsupported("a `ghost` tuple field must follow all executable fields", vsp.copy());
                                }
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
                                let order = record_field_order(fs);
                                for oi in 0usize..order.len() {
                                    let fi = order[oi];
                                    if let FieldDeclAst::Field { is_ghost: fg, name: fn_sp, ty: fty, span: fsp, .. } = &fs[fi] {
                                        let (vfnm, fns, _) = self.decl_name(fn_sp);
                                        let fnm = if fns.is_empty() { Option::None } else { Option::Some(vfnm) };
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
                    self.note_impl_effects(imp);
                    for mi in 0usize..imp.members.len() {
                        let mem = &imp.members[mi];
                        let mvis = if imp.trait_ty.is_some() {
                            Visibility::Pub
                        } else {
                            HirLowerer::lower_vis(&mem.mods.vis)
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
                                let impl_generics = mem_generics.len();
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
                                if imp.trait_ty.is_none() { self.note_fn_name_site(&f.name, hir_id); }
                                let _ = self.impl_member_items.insert(HirLowerer::impl_member_key(iid, mi), hir_id);
                                self.hir.method_impl_generics.push((hir_id, impl_generics));
                                if imp.trait_ty.is_some() {
                                    self.hir.impl_self_names.push((hir_id, String::from_str("__trait__")));
                                } else if !self_key.is_empty() {
                                    self.hir.impl_self_names.push((hir_id, self_key.clone()));
                                }
                                self.record_method_name(prefix_mod, self_key.as_str(), s.as_str(), hir_id, imp.trait_ty.is_some());
                                if let Option::Some(tr) = imp.trait_ty {
                                    self.note_trait_impl_method(hir_id, tr, imp, s.as_str(), &f.tail.row, ast, res_map);
                                } else if let DeclIdent::Ident(at) = &f.name {
                                    if let Option::Some(d) = self.span_defs.get(&(at.file.index(), at.lo, at.hi)) {
                                        let _ = self.method_defs.insert(*d, hir_id);
                                    }
                                }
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
                    self.impl_effects.clear();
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

    /// Records the type of an `impl` that writes its own `eq`, which the C back end calls for `==`
    /// whether or not the `impl` is of a trait.
    fn note_hand_written_eq(&mut self, imp: &ImplItem, self_ty: HirTyId) with Alloc {
        let mut defines_eq = false;
        for mi in 0usize..imp.members.len() {
            if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                let (_, s, _) = self.decl_name(&f.name);
                if s.as_str() == "eq" {
                    defines_eq = true;
                }
            }
        }
        if !defines_eq {
            return;
        }
        let mut t = self_ty;
        for _k in 0usize..8usize {
            if (t.index() as usize) >= self.hir.types.len() {
                return;
            }
            match self.hir.ty(t) {
                HirType::Ref { inner, .. } => {
                    t = *inner;
                }
                HirType::Adt { item, .. } => {
                    let item = *item;
                    self.hir.hand_eq_items.push(item);
                    return;
                }
                _ => return,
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

    /// Whether a written effect row names `div` / `trap`.
    fn row_div_trap(&self, row: &Option<RowAst>) -> (bool, bool) with Alloc {
        let mut div = false;
        let mut trap = false;
        if let Option::Some(ra) = row {
            for i in 0usize..ra.effects.len() {
                if let EffectRefAst::Path(tp) = &ra.effects[i] {
                    if tp.segs.len() > 0usize {
                        let last = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                        if last.as_str() == "div" { div = true; }
                        if last.as_str() == "trap" { trap = true; }
                    }
                }
            }
        }
        (div, trap)
    }

    /// The `div` / `trap` some declared trait method `method` carries, of `tr` when given.
    fn declared_trait_row(&self, tr: Option<&str>, method: &str) -> (bool, bool) {
        let mut div = false;
        let mut trap = false;
        for i in 0usize..self.trait_rows.len() {
            if self.trait_rows[i].1.as_str() != method { continue; }
            if let Option::Some(t) = tr {
                if self.trait_rows[i].0.as_str() != t { continue; }
            }
            if self.trait_rows[i].2 { div = true; }
            if self.trait_rows[i].3 { trap = true; }
        }
        (div, trap)
    }

    fn declares_trait_method(&self, tr: &str, method: &str) -> bool {
        for i in 0usize..self.trait_rows.len() {
            if self.trait_rows[i].0.as_str() == tr && self.trait_rows[i].1.as_str() == method {
                return true;
            }
        }
        false
    }

    /// Records a trait `impl` method for by-name dispatch, and notes one that declares `div` or
    /// `trap` beyond its trait method's row: a generic caller only sees the trait's. The lang
    /// `Attribute`, declared in `lang`, has both.
    fn note_trait_impl_method(
        &mut self,
        id: HirItemId,
        tr: TypeId,
        imp: &ImplItem,
        name: &str,
        row: &Option<RowAst>,
        ast: &AstArena,
        res_map: &ResolveMap,
    ) with Alloc {
        self.hir.trait_impl_methods.push((id, String::from_str(name)));
        if let Option::Some(Resolution::Def(_, sd)) = res_map.type_res.get(&imp.self_ty) {
            if let Option::Some(idx) = self.lookup_def_info_idx(*sd) {
                self.impl_methods_by_self.push((res_map.defs[idx].name.clone(), String::from_str(name), id));
                let _ = self.method_self_defs.insert(id.index(), *sd);
            }
        }
        if self.impl_is_blanket(imp, ast) {
            let _ = self.blanket_methods.insert(String::from_str(name), true);
        }
        let (div, trap) = self.row_div_trap(row);
        if !div && !trap {
            return;
        }
        if let Option::Some(attr) = res_map.lang_item("attribute") {
            if let Option::Some(Resolution::Def(_, d)) = res_map.type_res.get(&tr) {
                if *d == attr {
                    return;
                }
            }
        }
        // A trait another check declared is compared by the row the type checker found for it; one
        // declared here, by name.
        let mut imported: Option<(bool, bool)> = Option::None;
        for i in 0usize..self.impl_trait_rows.len() {
            if self.impl_trait_rows[i].0 == tr.index() && self.impl_trait_rows[i].1.as_str() == name {
                imported = Option::Some((self.impl_trait_rows[i].2, self.impl_trait_rows[i].3));
            }
        }
        let (tdiv, ttrap) = match imported {
            Option::Some(r) => r,
            Option::None => {
                let tname = self.type_key_from_ast(tr, ast, 4u32);
                if !self.declares_trait_method(tname.as_str(), name) {
                    self.hir.row_unseen.push(id);
                    return;
                }
                self.declared_trait_row(Option::Some(tname.as_str()), name)
            }
        };
        if (div && !tdiv) || (trap && !ttrap) {
            self.hir.row_overreach.push(id);
        }
    }

    /// Whether the impl's `Self` is one of its own type parameters.
    fn impl_is_blanket(&self, imp: &ImplItem, ast: &AstArena) -> bool with Alloc {
        let Option::Some(t) = ast.types.get(imp.self_ty) else { return false; };
        let text = self.span_text(t.span);
        for gi in 0usize..imp.generics.len() {
            if let GenericParamAst::Type { name, .. } = &imp.generics[gi] {
                if self.span_text(*name).as_str() == text.as_str() {
                    return true;
                }
            }
        }
        false
    }

    /// Notes the impl's type parameters that are proper parts of its `Self`: a call on one is a
    /// call on a smaller type.
    fn note_params_inside_self(&mut self, imp: &ImplItem, ast: &AstArena) with Alloc {
        self.shrink_params.clear();
        let Option::Some(t) = ast.types.get(imp.self_ty) else { return; };
        self.shrink_self_is_ref = match &t.kind { TypeKind::Ref { .. } => true, _ => false };
        let text = self.span_text(t.span);
        for gi in 0usize..imp.generics.len() {
            if let GenericParamAst::Type { name, .. } = &imp.generics[gi] {
                let n = self.span_text(*name);
                if text.as_str() == n.as_str() || !HirLowerer::mentions_ident(text.as_str(), n.as_str()) {
                    continue;
                }
                if let Option::Some(g) = self.type_params.get(&n) {
                    let gid = *g;
                    self.shrink_params.push(gid);
                }
            }
        }
    }

    /// A free function's type parameters that occur only inside compound parameter types
    /// (`&[T; N]`, not `T` or `&T`): a call on one is on a part of an argument.
    fn note_params_inside_args(&mut self, f: &FnItem, ast: &AstArena) with Alloc {
        self.shrink_params.clear();
        self.shrink_self_is_ref = false;
        for gi in 0usize..f.generics.len() {
            if let GenericParamAst::Type { name, .. } = &f.generics[gi] {
                let n = self.span_text(*name);
                let mut inside = false;
                let mut bare = false;
                for pi in 0usize..f.params.params.len() {
                    let Option::Some(t) = ast.types.get(f.params.params[pi].ty) else { continue; };
                    let referent = match &t.kind {
                        TypeKind::Ref { inner, .. } => match ast.types.get(*inner) {
                            Option::Some(i) => self.span_text(i.span),
                            Option::None => self.span_text(t.span),
                        },
                        _ => self.span_text(t.span),
                    };
                    if referent.as_str() == n.as_str() {
                        bare = true;
                    } else if HirLowerer::mentions_ident(referent.as_str(), n.as_str()) {
                        inside = true;
                    }
                }
                if inside && !bare {
                    if let Option::Some(g) = self.type_params.get(&n) {
                        let gid = *g;
                        self.shrink_params.push(gid);
                    }
                }
            }
        }
    }

    fn is_shrink_param(&self, g: HirGenericId) -> bool {
        for i in 0usize..self.shrink_params.len() {
            if self.shrink_params[i].index() == g.index() {
                return true;
            }
        }
        false
    }

    /// Whether a method call on `receiver` is on one of `shrink_params`. With a reference `Self`,
    /// auto-ref can turn a call on `self` back into one on `Self`, so the receiver must be a `*`.
    fn receiver_shrinks(&self, receiver: ExprId, hrecv: HirExprId, ast: &AstArena, types: &TypeTable) -> bool with Alloc {
        if self.shrink_self_is_ref {
            let deref = match ast.exprs.get(receiver) {
                Option::Some(e) => match &e.kind {
                    ExprKind::Unary { op: UnOp::Deref, .. } => true,
                    _ => false,
                },
                Option::None => false,
            };
            if !deref {
                return false;
            }
        }
        // A parameter's associated type is taken as the parameter itself is.
        if let Option::Some(raw) = types.expr_tys.get(&receiver) {
            if let Option::Some(t) = types.arena.tys.get(HirLowerer::peel_sem_ref(*raw, types, 4u32)) {
                if let TyKind::AssocProj { self_ty, .. } = &t.kind {
                    let Option::Some(st) = types.arena.tys.get(*self_ty) else { return false; };
                    let TyKind::Param { span, .. } = &st.kind else { return false; };
                    let name = self.span_text(*span);
                    let Option::Some(g) = self.type_params.get(&name) else { return false; };
                    return self.is_shrink_param(*g);
                }
            }
        }
        match self.hir.get_ty(self.peel_hir_ref(self.hir.expr(hrecv).ty, 4u32)) {
            Option::Some(HirType::GenericParam(g)) => self.is_shrink_param(*g),
            _ => false,
        }
    }

    /// Whether the identifier `name` occurs in the type text `text`.
    fn mentions_ident(text: &str, name: &str) -> bool with Alloc {
        let t = text.as_bytes();
        let n = name.as_bytes();
        if n.len() == 0usize || n.len() > t.len() {
            return false;
        }
        let mut at: usize = 0usize;
        while at <= t.len() - n.len()
            decreases t.len() - at
        {
            let mut same = true;
            for k in 0usize..n.len() {
                if t[at + k] != n[k] {
                    same = false;
                    break;
                }
            }
            if same
                && (at == 0usize || !HirLowerer::is_ident_byte(t[at - 1usize]))
                && (at + n.len() == t.len() || !HirLowerer::is_ident_byte(t[at + n.len()]))
            {
                return true;
            }
            at += 1usize;
        }
        false
    }

    fn is_ident_byte(b: u8) -> bool {
        b == b'_' || (b >= b'a' && b <= b'z') || (b >= b'A' && b <= b'Z') || (b >= b'0' && b <= b'9')
    }

    /// Whether the receiver's type is not fixed here (a type parameter or a projection of one).
    fn receiver_is_generic(&self, receiver: ExprId, hrecv: HirExprId, types: &TypeTable) -> bool with Alloc {
        if let Option::Some(raw) = types.expr_tys.get(&receiver) {
            if let Option::Some(t) = types.arena.tys.get(HirLowerer::peel_sem_ref(*raw, types, 4u32)) {
                match &t.kind {
                    TyKind::Param { .. } | TyKind::ImplTrait { .. } | TyKind::AssocProj { .. } => return true,
                    _ => {}
                }
            }
        }
        match self.hir.get_ty(self.peel_hir_ref(self.hir.expr(hrecv).ty, 4u32)) {
            Option::Some(HirType::GenericParam(_)) | Option::Some(HirType::AssocType { .. }) => true,
            _ => false,
        }
    }

    /// Records what the callee of the executable call `call` (source `eid`), which leaves these
    /// files, declares it may do. A `primitive` is an integer operation and has no callee.
    fn note_extern_row(&mut self, call: HirExprId, eid: ExprId, mode: HirMode, types: &TypeTable, primitive: bool, sp: SourceSpan) with Alloc {
        if mode != HirMode::Exec {
            return;
        }
        let Option::Some(row) = types.call_rows.get(&eid) else {
            if !primitive {
                self.hir.unknown_callees.push(call);
            }
            return;
        };
        self.note_row(call, row, sp);
    }

    /// Records that the call `call` may do what `row` names.
    fn note_row(&mut self, call: HirExprId, row: &crate::types::EffectRow, sp: SourceSpan) with Alloc {
        let mut atoms: Vec<HirEffectAtom> = Vec::with_capacity(row.atoms.len());
        let mut unknown = false;
        for i in 0usize..row.atoms.len() {
            match &row.atoms[i] {
                RowAtom::Div => atoms.push(HirEffectAtom::Div),
                RowAtom::Trap => atoms.push(HirEffectAtom::Trap),
                RowAtom::Written(n) => {
                    if n.as_str() == "?" || self.is_shared_effect(n.as_str()) {
                        unknown = true;
                    } else {
                        self.push_effect_name(&mut atoms, n.as_str(), sp.copy(), 8u32);
                    }
                }
                _ => unknown = true,
            }
        }
        if unknown {
            self.hir.unknown_callees.push(call);
        }
        if atoms.len() > 0usize {
            self.hir.extern_effects.push((call, atoms));
        }
    }

    /// The names of the types `ty` mentions, with `inside` only of those passed as type
    /// arguments; `param` is set if it mentions a type parameter.
    fn collect_mentions(&self, ty: TyId, inside: bool, res_map: &ResolveMap, types: &TypeTable, names: &mut Vec<String>, param: &mut bool, limit: u32) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        let next = limit - 1u32;
        let Option::Some(t) = types.arena.tys.get(ty) else { return; };
        match &t.kind {
            TyKind::Param { .. } => { *param = true; }
            TyKind::Ref { inner, .. } => self.collect_mentions(*inner, inside, res_map, types, names, param, next),
            TyKind::RawPtr { inner, .. } => self.collect_mentions(*inner, inside, res_map, types, names, param, next),
            TyKind::Array { elem, .. } => self.collect_mentions(*elem, false, res_map, types, names, param, next),
            TyKind::Slice(elem) => self.collect_mentions(*elem, false, res_map, types, names, param, next),
            TyKind::Tuple(es) => {
                for i in 0usize..es.len() { self.collect_mentions(es[i], false, res_map, types, names, param, next); }
            }
            TyKind::Closure { args, .. } => {
                for i in 0usize..args.len() {
                    if let GenericArgTy::Type(a) = &args[i] { self.collect_mentions(*a, false, res_map, types, names, param, next); }
                }
            }
            TyKind::Adt { def, args } => {
                if !inside {
                    if let Option::Some(idx) = self.lookup_def_info_idx(*def) { names.push(res_map.defs[idx].name.clone()); }
                }
                for i in 0usize..args.len() {
                    if let GenericArgTy::Type(a) = &args[i] { self.collect_mentions(*a, false, res_map, types, names, param, next); }
                }
            }
            _ => {}
        }
    }

    fn mention_expr(&self, eid: ExprId, inside: bool, res_map: &ResolveMap, types: &TypeTable, names: &mut Vec<String>, param: &mut bool) with Alloc {
        if let Option::Some(t) = types.expr_tys.get(&eid) {
            self.collect_mentions(*t, inside, res_map, types, names, param, 16u32);
        }
    }

    /// The function of the unit that the path call `callee` names, where the call was lowered by
    /// name.
    fn unit_callee(&self, callee: ExprId, prefix_mod: &str, ast: &AstArena, res_map: &ResolveMap) -> Option<HirItemId> with Alloc {
        if let Option::Some(Resolution::Def(_, d)) = res_map.expr_res.get(&callee) {
            if let Option::Some(iid) = self.def_to_item.get(d) { return Option::Some(*iid); }
        }
        let Option::Some(e) = ast.exprs.get(callee) else { return Option::None; };
        let ExprKind::Path(tp) = &e.kind else { return Option::None; };
        let n = tp.segs.len();
        if n < 2usize { return Option::None; }
        let mut tk = self.seg_text(&tp.segs[n - 2usize]);
        if tk.as_str() == "Self" { tk = self.current_impl_key.clone(); }
        let m = self.seg_text(&tp.segs[n - 1usize]);
        self.lookup_method_by_key(tk.as_str(), m.as_str(), prefix_mod)
    }

    /// The method being lowered, if it is the type `t`'s only `eq` (`ordering`: `cmp`): comparing
    /// two values of `t` in its own body is structural, not a call to itself.
    fn own_comparison(&self, t: TyId, ordering: bool, types: &TypeTable) -> Option<HirItemId> {
        if self.closure_depth != 0u32 { return Option::None; }
        let Option::Some(current) = self.current_fn else { return Option::None; };
        let Option::Some(ty) = types.arena.tys.get(t) else { return Option::None; };
        let TyKind::Adt { def, args } = &ty.kind else { return Option::None; };
        if args.len() != 0usize { return Option::None; }
        let want = if ordering { "cmp" } else { "eq" };
        let mut found = 0usize;
        let mut mine = false;
        for i in 0usize..self.impl_methods_by_self.len() {
            if self.impl_methods_by_self[i].1.as_str() != want { continue; }
            let id = self.impl_methods_by_self[i].2;
            let Option::Some(sd) = self.method_self_defs.get(&id.index()) else { continue; };
            if *sd != *def { continue; }
            found = found.wrapping_add(1usize);
            if id.index() == current.index() { mine = true; }
        }
        if mine && found == 1usize { Option::Some(current) } else { Option::None }
    }

    /// Adds to `hir.callbacks` at `at` the unit's trait `impl` methods for the types `names` that
    /// `ops` picks, but not `except`: for 1 those `==` may reach, for 2 those `<` may, else all
    /// but destructors, which drop rows cover.
    fn add_callbacks(&mut self, at: HirExprId, names: &Vec<String>, ops: u8, except: Option<HirItemId>) with Alloc {
        let key = at.index();
        let mut back: Vec<HirItemId> = match self.hir.callbacks.remove(&key) {
            Option::Some(had) => had,
            Option::None => Vec::new(),
        };
        for i in 0usize..self.impl_methods_by_self.len() {
            let method = self.impl_methods_by_self[i].1.as_str();
            let wanted = if ops == 1u8 {
                method == "eq" || method == "ne"
            } else if ops == 2u8 {
                method == "cmp" || method == "partial_cmp" || method == "lt" || method == "le"
                    || method == "gt" || method == "ge"
            } else {
                method != "drop"
            };
            if !wanted { continue; }
            if let Option::Some(x) = except {
                if x.index() == self.impl_methods_by_self[i].2.index() { continue; }
            }
            let mut named = false;
            for k in 0usize..names.len() {
                if names[k] == self.impl_methods_by_self[i].0 { named = true; }
            }
            if named { back.push(self.impl_methods_by_self[i].2); }
        }
        if back.len() > 0usize {
            let _ = self.hir.callbacks.insert(key, back);
        }
    }

    /// A function outside the unit may call any method of the traits bounding its type
    /// parameters, and an operator on a generic type calls the comparisons of its parts.
    /// Notes what evaluating `eid`, lowered to `at`, may reach that way.
    fn note_callbacks(&mut self, at: HirExprId, eid: ExprId, prefix_mod: &str, ast: &AstArena, res_map: &ResolveMap, types: &TypeTable) with Alloc {
        // `std` and `lang` are checked against their own calls only.
        let unit = self.hir.crate_name.as_str();
        if unit == "std" || unit == "lang" { return; }
        let mut direct: Option<HirItemId> = Option::None;
        let mut out_call = false;
        let mut comparing = false;
        let mut ordering = false;
        match &self.hir.expr(at).kind {
            HirExprKind::Call { callee, .. } => { direct = Option::Some(*callee); }
            HirExprKind::CallValue { .. } => { out_call = true; }
            HirExprKind::Binary { op, .. } => {
                comparing = match op {
                    HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le | HirBinOp::Gt | HirBinOp::Ge => true,
                    _ => false,
                };
                ordering = comparing && match op {
                    HirBinOp::Eq | HirBinOp::Ne => false,
                    _ => true,
                };
            }
            _ => {}
        }
        if direct.is_none() && !out_call && !comparing { return; }
        // A callee no trait bounds calls no method of what it is given.
        if out_call && types.unbounded_calls.contains_key(&eid) { return; }
        let Option::Some(e) = ast.exprs.get(eid) else { return; };
        if out_call {
            if let ExprKind::Call { callee, .. } = &e.kind {
                direct = self.unit_callee(*callee, prefix_mod, ast, res_map);
            }
        }
        // A callee of the unit gives the library only what it is instantiated with.
        let inside = direct.is_some();
        let mut names: Vec<String> = Vec::new();
        let mut param = false;
        match &e.kind {
            ExprKind::Call { args, .. } => {
                for i in 0usize..args.len() { self.mention_expr(args[i].expr, inside, res_map, types, &mut names, &mut param); }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.mention_expr(*receiver, inside, res_map, types, &mut names, &mut param);
                for i in 0usize..args.len() { self.mention_expr(args[i].expr, inside, res_map, types, &mut names, &mut param); }
            }
            ExprKind::Binary { lhs, rhs, .. } => {
                self.mention_expr(*lhs, false, res_map, types, &mut names, &mut param);
                self.mention_expr(*rhs, false, res_map, types, &mut names, &mut param);
            }
            _ => return,
        }
        if !comparing {
            if !inside { self.mention_expr(eid, false, res_map, types, &mut names, &mut param); }
            if let Option::Some(insts) = types.call_insts.get(&eid) {
                for i in 0usize..insts.len() { self.collect_mentions(insts[i], false, res_map, types, &mut names, &mut param, 16u32); }
            }
        }
        if names.len() == 0usize && !param { return; }
        match direct {
            Option::Some(callee) => {
                let Option::Some(caller) = self.current_fn else { return; };
                if self.item_has_type_param(callee) {
                    self.generic_calls.push((at, caller, callee, names, param));
                }
            }
            Option::None => {
                if param {
                    if let Option::Some(caller) = self.current_fn { self.handing_out.push(caller); }
                }
                let mut ops = 0u8;
                let mut own: Option<HirItemId> = Option::None;
                if comparing {
                    ops = if ordering { 2u8 } else { 1u8 };
                    if let ExprKind::Binary { lhs, .. } = &e.kind {
                        if let Option::Some(t) = types.expr_tys.get(lhs) { own = self.own_comparison(*t, ordering, types); }
                    }
                }
                self.add_callbacks(at, &names, ops, own);
            }
        }
    }

    fn item_has_type_param(&self, id: HirItemId) -> bool {
        let Option::Some(it) = self.hir.get_item(id) else { return false; };
        for i in 0usize..it.generics.len() {
            if let Option::Some(g) = self.hir.generics.get(it.generics[i].index() as usize) {
                if let HirGenericKind::Type { .. } = &g.kind { return true; }
            }
        }
        false
    }

    fn hands_out(&self, id: HirItemId) -> bool {
        for i in 0usize..self.handing_out.len() {
            if self.handing_out[i].index() == id.index() { return true; }
        }
        false
    }

    /// Once every body is lowered: a call of a unit generic function that gives the library its
    /// parameters' values may come back to the `impl`s of the types it is instantiated with.
    fn finish_callbacks(&mut self) with Alloc {
        // A round that adds nothing ends it, so as many rounds as calls always do.
        for _ in 0usize..self.generic_calls.len() {
            let mut grew = false;
            for i in 0usize..self.generic_calls.len() {
                let (_, caller, callee, _, param) = &self.generic_calls[i];
                let (caller, callee, param) = (*caller, *callee, *param);
                if param && self.hands_out(callee) && !self.hands_out(caller) {
                    self.handing_out.push(caller);
                    grew = true;
                }
            }
            if !grew { break; }
        }
        for i in 0usize..self.generic_calls.len() {
            let (at, _, callee, names, _) = &self.generic_calls[i];
            let (at, callee) = (*at, *callee);
            if self.hands_out(callee) {
                let mut of: Vec<String> = Vec::with_capacity(names.len());
                for k in 0usize..names.len() { of.push(names[k].clone()); }
                self.add_callbacks(at, &of, 0u8, Option::None);
            }
        }
    }

    /// Notes the destructors that evaluating `eid`, lowered to `at`, may run: that of the value it
    /// makes, unless it only names a place, and those a callee may run through `&mut`. Every owned
    /// value of a body is made by one of its expressions or is a parameter.
    fn note_expr_drops(&mut self, at: HirExprId, eid: ExprId, ast: &AstArena, types: &TypeTable) with Alloc {
        let place = match &self.hir.expr(at).kind {
            HirExprKind::Local(_) | HirExprKind::Field { .. } | HirExprKind::Index { .. } => true,
            HirExprKind::Unary { op: HirUnOp::Deref, .. } => true,
            _ => false,
        };
        if !place && !self.returned.contains_key(&eid) {
            if let Option::Some(t) = types.expr_tys.get(&eid) {
                self.note_drop_effects(at, *t, false, types);
            }
        }
        let Option::Some(e) = ast.exprs.get(eid) else { return; };
        match &e.kind {
            ExprKind::Call { args, .. } => {
                for i in 0usize..args.len() {
                    if let Option::Some(t) = types.expr_tys.get(&args[i].expr) {
                        self.note_drop_effects(at, *t, true, types);
                    }
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                // A `&mut self` receiver may be written as the value itself.
                if let Option::Some(t) = types.expr_tys.get(receiver) {
                    let by_mut = match types.method_self_passing.get(&eid) {
                        Option::Some(p) => *p == 3u8,
                        Option::None => false,
                    };
                    if by_mut { self.note_drop_effects(at, *t, false, types); }
                    self.note_drop_effects(at, *t, true, types);
                }
                for i in 0usize..args.len() {
                    if let Option::Some(t) = types.expr_tys.get(&args[i].expr) {
                        self.note_drop_effects(at, *t, true, types);
                    }
                }
            }
            _ => {}
        }
    }

    /// Notes on `at` the effects dropping a `ty` may have (`T::Drop`). With `through_mut` a `&mut X`
    /// stands for `X`, whose parts its holder may drop.
    fn note_drop_effects(&mut self, at: HirExprId, ty: TyId, through_mut: bool, types: &TypeTable) with Alloc {
        let mut dropped = ty;
        if through_mut {
            let Option::Some(t) = types.arena.tys.get(ty) else { return; };
            let TyKind::Ref { is_mut: true, inner, .. } = &t.kind else { return; };
            dropped = *inner;
        }
        let Option::Some(row) = types.drop_rows.get(&dropped) else { return; };
        let mut atoms: Vec<HirEffectAtom> = Vec::new();
        let mut unknown = false;
        for i in 0usize..row.atoms.len() {
            if let RowAtom::Written(n) = &row.atoms[i] {
                let nb = n.as_bytes();
                // An associated effect or a parameter of the destructor's impl cannot be told here.
                if nb.len() == 0usize || nb[0usize] == b':' || nb[0usize] == b'!' || nb[0usize] == b'?'
                    || self.is_shared_effect(n.as_str())
                {
                    unknown = true;
                } else {
                    let sp = SourceSpan { file: Digest::ZERO, line: 1u32, col: 0u32, len: 0u32 };
                    self.push_effect_name(&mut atoms, n.as_str(), sp, 8u32);
                }
            }
        }
        if unknown {
            self.hir.unknown_callees.push(at);
        }
        if atoms.len() == 0usize {
            return;
        }
        let key = at.index();
        match self.hir.drop_effects.remove(&key) {
            Option::Some(had) => {
                for i in 0usize..had.len() {
                    atoms.push(had[i].clone());
                }
            }
            Option::None => {}
        }
        let _ = self.hir.drop_effects.insert(key, atoms);
    }

    /// Marks the tail of block `bid` as returned: whoever receives a value so built drops it.
    fn mark_returned_block(&mut self, bid: BlockId, ast: &AstArena, res_map: &ResolveMap, limit: u32) with Alloc
        decreases (limit, 0u32)
    {
        let Option::Some(blk) = ast.blocks.get(bid) else { return; };
        if let Option::Some(t) = blk.tail {
            self.mark_returned(t, ast, res_map, limit);
        }
    }

    fn mark_returned(&mut self, eid: ExprId, ast: &AstArena, res_map: &ResolveMap, limit: u32) with Alloc
        decreases (limit, 1u32)
    {
        if limit == 0u32 { return; }
        let next = limit - 1u32;
        let Option::Some(e) = ast.exprs.get(eid) else { return; };
        let _ = self.returned.insert(eid, true);
        match &e.kind {
            ExprKind::Block(b) => self.mark_returned_block(*b, ast, res_map, next),
            ExprKind::If { then_block, else_expr, .. } => {
                self.mark_returned_block(*then_block, ast, res_map, next);
                if let Option::Some(el) = else_expr { self.mark_returned(*el, ast, res_map, next); }
            }
            ExprKind::Match { arms, .. } => {
                for i in 0u32..arms.len() {
                    if let Option::Some(crate::parse::MatchArm::Arm { body, .. }) = ast.arms.get(arms.at(i)) {
                        if let crate::parse::ArmBody::Expr(be) = body { self.mark_returned(*be, ast, res_map, next); }
                    }
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for i in 0usize..fields.len() {
                    if let FieldInitAst::Field { value: Option::Some(v), .. } = &fields[i] {
                        self.mark_returned(*v, ast, res_map, next);
                    }
                }
            }
            ExprKind::Tuple(args) => {
                for i in 0usize..args.len() { self.mark_returned(args[i].expr, ast, res_map, next); }
            }
            ExprKind::Array(elems) => {
                for i in 0usize..elems.len() { self.mark_returned(elems[i], ast, res_map, next); }
            }
            ExprKind::Call { callee, args } => {
                if let Option::Some(Resolution::Def(DefKind::Variant, _)) = res_map.expr_res.get(callee) {
                    for i in 0usize..args.len() { self.mark_returned(args[i].expr, ast, res_map, next); }
                }
            }
            _ => {}
        }
    }

    /// Notes on the body `root` of `name` the destructors its by-value parameters may run.
    fn note_param_drops(&mut self, root: HirExprId, name: &DeclIdent, types: &TypeTable) with Alloc {
        let DeclIdent::Ident(sp) = name else { return; };
        let def = match self.span_defs.get(&(sp.file.index(), sp.lo, sp.hi)) {
            Option::Some(d) => *d,
            Option::None => return,
        };
        let Option::Some(sig) = types.fn_sigs.get(&def) else { return; };
        if let Option::Some(st) = sig.self_param_ty {
            self.note_drop_effects(root, st, false, types);
        }
        for i in 0usize..sig.param_tys.len() {
            if i < sig.param_is_ghost.len() && !sig.param_is_ghost[i] {
                self.note_drop_effects(root, sig.param_tys[i], false, types);
            }
        }
    }

    fn take_type_res(&mut self, ast: &AstArena, res_map: &ResolveMap) with Alloc {
        for ti in 0usize..ast.types.len() {
            let tid = TypeId::from_raw(u32::truncate(ti));
            if let Option::Some(r) = res_map.type_res.get(&tid) {
                let _ = self.type_res.insert(tid, *r);
            }
        }
    }

    fn take_effect_aliases(&mut self, types: &TypeTable) with Alloc {
        for i in 0usize..types.effect_aliases.len() {
            let m = types.effect_aliases[i].1.len();
            let mut members: Vec<String> = Vec::with_capacity(m);
            for j in 0usize..m {
                if j < types.effect_aliases[i].1.len() {
                    members.push(types.effect_aliases[i].1[j].clone());
                }
            }
            self.effect_aliases.push((types.effect_aliases[i].0.clone(), members));
        }
        for i in 0usize..types.shared_effects.len() {
            self.shared_effects.push(types.shared_effects[i].clone());
        }
        for i in 0usize..types.assoc_names.len() {
            self.hir.assoc_names.push(types.assoc_names[i].clone());
        }
        for i in 0usize..types.impl_trait_rows.len() {
            let mut div = false;
            let mut trap = false;
            let row = &types.impl_trait_rows[i].2;
            for j in 0usize..row.atoms.len() {
                match &row.atoms[j] {
                    RowAtom::Div => div = true,
                    RowAtom::Trap => trap = true,
                    RowAtom::Written(n) => {
                        let (d, t) = self.name_div_trap(n.as_str(), 8u32);
                        if d { div = true; }
                        if t { trap = true; }
                    }
                    _ => {}
                }
            }
            self.impl_trait_rows.push((types.impl_trait_rows[i].0, types.impl_trait_rows[i].1.clone(), div, trap));
        }
    }

    /// The `div` / `trap` the row name `name` stands for. A name two declarations have gives neither.
    fn name_div_trap(&self, name: &str, fuel: u32) -> (bool, bool)
        decreases fuel
    {
        if name == "div" {
            return (true, false);
        }
        if name == "trap" {
            return (false, true);
        }
        let mut div = false;
        let mut trap = false;
        if fuel > 0u32 && !self.is_shared_effect(name) {
            if let Option::Some(i) = self.effect_alias_index(name) {
                for j in 0usize..self.effect_aliases[i].1.len() {
                    let (d, t) = self.name_div_trap(self.effect_aliases[i].1[j].as_str(), fuel - 1u32);
                    if d { div = true; }
                    if t { trap = true; }
                }
            }
        }
        (div, trap)
    }

    fn is_shared_effect(&self, name: &str) -> bool {
        for i in 0usize..self.shared_effects.len() {
            if self.shared_effects[i].as_str() == name {
                return true;
            }
        }
        false
    }

    fn note_impl_effects(&mut self, imp: &ImplItem) with Alloc {
        self.impl_effects.clear();
        for mi in 0usize..imp.members.len() {
            let ImplMemberKind::AssocEffDef { name, effects, .. } = &imp.members[mi].kind else { continue; };
            let (_, s, _) = self.decl_name(name);
            let mut members: Vec<String> = Vec::with_capacity(effects.len());
            for j in 0usize..effects.len() {
                if let EffectRefAst::Path(tp) = &effects[j] {
                    if tp.segs.len() > 0usize {
                        let last = self.seg_text(&tp.segs[tp.segs.len() - 1usize]);
                        if last.as_str() != "Drop" {
                            members.push(last);
                        }
                    }
                }
            }
            self.impl_effects.push((s, members));
        }
    }

    /// Pushes the members of `Self::name` where the `impl` being lowered defines it.
    fn push_self_effect(&mut self, atoms: &mut Vec<HirEffectAtom>, tp: &TypePathAst, span: SourceSpan) -> bool with Alloc {
        if tp.segs.len() != 2usize {
            return false;
        }
        let PathSegKind::SelfUpper(_) = &tp.segs[0usize].kind else { return false; };
        let name = self.seg_text(&tp.segs[1usize]);
        for i in 0usize..self.impl_effects.len() {
            if self.impl_effects[i].0.as_str() != name.as_str() {
                continue;
            }
            let n = self.impl_effects[i].1.len();
            for j in 0usize..n {
                if i < self.impl_effects.len() && j < self.impl_effects[i].1.len() {
                    let member = self.impl_effects[i].1[j].clone();
                    self.push_effect_name(atoms, member.as_str(), span.copy(), 8u32);
                }
            }
            return true;
        }
        false
    }

    fn effect_alias_index(&self, name: &str) -> Option<usize> {
        for i in 0usize..self.effect_aliases.len() {
            if self.effect_aliases[i].0.as_str() == name {
                return Option::Some(i);
            }
        }
        Option::None
    }

    /// Pushes what the row name `name` stands for: an alias stands for its members.
    fn push_effect_name(&mut self, atoms: &mut Vec<HirEffectAtom>, name: &str, span: SourceSpan, fuel: u32) with Alloc
        decreases fuel
    {
        if name == "div" {
            atoms.push(HirEffectAtom::Div);
            return;
        }
        if name == "trap" {
            atoms.push(HirEffectAtom::Trap);
            return;
        }
        if fuel > 0u32 {
            if let Option::Some(i) = self.effect_alias_index(name) {
                let n = self.effect_aliases[i].1.len();
                for j in 0usize..n {
                    if j < self.effect_aliases[i].1.len() {
                        let member = self.effect_aliases[i].1[j].clone();
                        self.push_effect_name(atoms, member.as_str(), span.copy(), fuel - 1u32);
                    }
                }
                return;
            }
        }
        let effect_id = self.effect_item_named(name, span);
        atoms.push(HirEffectAtom::Named { effect_id, args: Vec::new() });
    }

    /// The effect a row's `name` stands for in these files, as `lower_row` binds it.
    fn effect_item_named(&mut self, name: &str, span: SourceSpan) -> HirItemId with Alloc {
        let key = String::from_str(name);
        if let Option::Some(iid) = self.name_to_item.get(&key) {
            if let Option::Some(it) = self.hir.get_item(*iid) {
                match &it.kind {
                    HirItemKind::Effect { .. } | HirItemKind::EffectAlias { .. } => return *iid,
                    _ => {}
                }
            }
        }
        if let Option::Some(iid) = self.effect_names.get(&key) {
            return *iid;
        }
        let nid = self.hir.alloc_item(
            HirModId(0u32),
            Name::str1(name),
            Visibility::Pub,
            Vec::new(),
            Vec::new(),
            HirItemKind::Effect { ops: Vec::new(), ghost_helpers: Vec::new() },
            HirHygieneMark::ROOT,
            span,
        );
        let _ = self.effect_names.insert(key, nid);
        if !self.name_to_item.contains_key(&String::from_str(name)) {
            let _ = self.name_to_item.insert(String::from_str(name), nid);
        }
        nid
    }

    /// The names of this unit's types that `ty` passes as type arguments (`inside` one).
    fn collect_unit_types(&self, ty: TyId, inside: bool, res_map: &ResolveMap, types: &TypeTable, names: &mut Vec<String>, limit: u32) with Alloc
        decreases limit
    {
        if limit == 0u32 { return; }
        let Option::Some(t) = types.arena.tys.get(ty) else { return; };
        match &t.kind {
            TyKind::Ref { inner, .. } => self.collect_unit_types(*inner, inside, res_map, types, names, limit - 1u32),
            TyKind::RawPtr { inner, .. } => self.collect_unit_types(*inner, inside, res_map, types, names, limit - 1u32),
            TyKind::Array { elem, .. } => self.collect_unit_types(*elem, inside, res_map, types, names, limit - 1u32),
            TyKind::Slice(elem) => self.collect_unit_types(*elem, inside, res_map, types, names, limit - 1u32),
            TyKind::Tuple(es) => {
                for i in 0usize..es.len() { self.collect_unit_types(es[i], inside, res_map, types, names, limit - 1u32); }
            }
            TyKind::Adt { def, args } => {
                if inside {
                    if let Option::Some(idx) = self.lookup_def_info_idx(*def) { names.push(res_map.defs[idx].name.clone()); }
                }
                for i in 0usize..args.len() {
                    if let GenericArgTy::Type(a) = &args[i] { self.collect_unit_types(*a, true, res_map, types, names, limit - 1u32); }
                }
            }
            _ => {}
        }
    }

    /// A function outside this unit may call the unit's trait `impl`s back at any type the call is
    /// instantiated with, so the call may reach those methods.
    fn note_external_dispatch(&mut self, call: HirExprId, method: &str, exprs: &Vec<ExprId>, res_map: &ResolveMap, types: &TypeTable) with Alloc {
        if self.impl_methods_by_self.len() == 0usize { return; }
        let mut names: Vec<String> = Vec::new();
        for i in 0usize..exprs.len() {
            if let Option::Some(t) = types.expr_tys.get(&exprs[i]) {
                self.collect_unit_types(*t, false, res_map, types, &mut names, 16u32);
            }
        }
        for i in 0usize..self.impl_methods_by_self.len() {
            if self.impl_methods_by_self[i].1.as_str() != method { continue; }
            let mut reached = false;
            for k in 0usize..names.len() {
                if names[k] == self.impl_methods_by_self[i].0 { reached = true; }
            }
            if reached { self.hir.external_dispatch.push((call, self.impl_methods_by_self[i].2)); }
        }
    }

    /// Records a by-name call of `method` that may reach a trait `impl` of this unit.
    fn note_dispatch(&mut self, call: HirExprId, method: &str, generic: bool, shrinks: bool) with Alloc {
        if !generic && !self.blanket_methods.contains_key(&String::from_str(method)) {
            return;
        }
        let (div, trap) = self.declared_trait_row(Option::None, method);
        self.hir.dispatch_calls.push((call, String::from_str(method), div, trap, generic && shrinks));
    }

    /// Notes `call` (the source call `eid`) when it instantiates its callee only with type
    /// parameters a cycle through trait calls may pass on: in an `impl` method those inside
    /// its `Self`, in a free function any of its own. Both the checker's instantiation and
    /// the written type arguments must be such.
    fn note_param_call(&mut self, call: HirExprId, callee: HirItemId, eid: ExprId, written_ok: bool, types: &TypeTable) with Alloc {
        if !written_ok || (callee.index() as usize) >= self.hir.items.len() {
            return;
        }
        let mut need: usize = 0usize;
        let gs = &self.hir.item(callee).generics;
        for i in 0usize..gs.len() {
            let g = gs[i].index() as usize;
            if g < self.hir.generics.len() {
                if let HirGenericKind::Type { .. } = &self.hir.generics[g].kind {
                    need += 1usize;
                }
            }
        }
        let mut have: usize = 0usize;
        if let Option::Some(tys) = types.call_insts.get(&eid) {
            for i in 0usize..tys.len() {
                let Option::Some(t) = types.arena.tys.get(tys[i]) else { return; };
                let TyKind::Param { span, .. } = &t.kind else { return; };
                let name = self.span_text(*span);
                let Option::Some(g) = self.type_params.get(&name) else { return; };
                let gid = *g;
                if self.current_impl_self_ty.is_some() && !self.is_shrink_param(gid) {
                    return;
                }
                have += 1usize;
            }
        }
        if have >= need {
            self.hir.param_calls.push(call);
        }
    }

    /// Whether every written type argument is a parameter `note_param_call` accepts.
    fn passes_on_written(&mut self, gargs: &Vec<GenericArgAst>, ast: &AstArena) -> bool with Alloc {
        for i in 0usize..gargs.len() {
            let GenericArgAst::TypeOrRow(tys, _) = &gargs[i] else { continue; };
            for j in 0usize..tys.len() {
                let t = self.lower_type_from_ast(tys[j], ast, 12u32);
                if t == self.ty_error {
                    continue;
                }
                let HirType::GenericParam(g) = self.hir.ty(t) else { return false; };
                let gid = *g;
                if self.current_impl_self_ty.is_some() && !self.is_shrink_param(gid) {
                    return false;
                }
            }
        }
        true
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
        // A use looks a method up by `Type::name`, in either table: note the methods that share one.
        let mut clash: Option<HirItemId> = Option::None;
        if let Option::Some(other) = self.method_to_item.get(&short_k) {
            if (*other).index() != id.index() { clash = Option::Some(*other); }
        }
        if let Option::Some(other) = self.trait_method_to_item.get(&short_k) {
            if (*other).index() != id.index() { clash = Option::Some(*other); }
        }
        if let Option::Some(other) = clash {
            self.hir.ambiguous_methods.push(other);
            self.hir.ambiguous_methods.push(id);
        }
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
                self.note_hand_written_eq(imp, self_ty);
                let saved_key = self.current_impl_key.clone();
                let saved_ty = self.current_impl_self_ty;
                self.current_impl_key = self_key;
                self.current_impl_self_ty = Option::Some(self_ty);
                self.current_impl_members.clear();
                self.note_impl_effects(imp);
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
                                self.note_params_inside_self(imp, ast);
                                if !self.shrink_params.is_empty() {
                                    self.hir.compound_self_methods.push(hir_id);
                                }
                                self.lower_fn_body_into(hir_id, f, mg, HirLowerer::to_src_span(mem.span), prefix_mod, ast, res_map, types, extern_open, next);
                                self.shrink_params.clear();
                                if mg && f.body.is_none() {
                                    self.record_kernel_item(hir_id, mem.meta.attrs, ast, res_map);
                                }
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
                self.impl_effects.clear();
            }
            ItemKind::Fn(f) => {
                let Option::Some(hir_id) = hir_id_opt else { return; };
                self.clear_generic_params();
                self.bind_existing_item_generics(hir_id);
                self.note_params_inside_args(f, ast);
                self.lower_fn_body_into(hir_id, f, is_ghost, HirLowerer::to_src_span(it.span), prefix_mod, ast, res_map, types, extern_open, next);
                self.shrink_params.clear();
                if is_ghost && f.body.is_none() {
                    self.record_kernel_item(hir_id, it.meta.attrs, ast, res_map);
                }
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
                // `self` inside an `invariant` is the struct value being constrained.
                let self_mark = self.local_undo.len();
                if st.invariants.len() > 0usize {
                    let self_ty = self.hir.alloc_ty(HirType::Adt { item: hir_id, args: Vec::new() });
                    let self_local = self.hir.alloc_local(
                        Name::str1("self"),
                        self_ty,
                        HirMode::Ghost,
                        Linearity::Discardable,
                        false,
                        true,
                        false,
                        HirHygieneMark::ROOT,
                        HirLowerer::to_src_span(it.span),
                    );
                    self.push_local_name(String::from_str("self"), self_local);
                }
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
                self.restore_local_names(self_mark);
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
            ItemKind::Comptime(_) => {
                self.note_unsupported("`comptime` items are not expanded, so nothing checks their calls", HirLowerer::to_src_span(it.span));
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
                            if self.push_self_effect(&mut atoms, tp, HirLowerer::to_src_span(ra.span)) {
                                continue;
                            }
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
                                } else if self.effect_alias_index(ls).is_some() {
                                    let src = HirLowerer::to_src_span(ra.span);
                                    self.push_effect_name(&mut atoms, ls, src, 8u32);
                                } else {
                                    let (it_opt, _) = self.lookup_path_item(tp, prefix_mod);
                                    let eff_id = match it_opt {
                                        Option::Some(iid) => iid,
                                        Option::None => self.effect_item_named(ls, HirLowerer::to_src_span(ra.span)),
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
        self.in_ghost_item = is_ghost;
        self.current_fn = Option::Some(hir_id);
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
                let before = self.hir.locals.len();
                let _ = self.lower_pat(vp.pat, pmode, pty, ast, res_map, types, next);
                // Elaboration never takes a parameter apart, so a write through a binding is lost.
                if pmode == HirMode::Exec && self.hir.locals.len() > before {
                    self.note_unsupported(
                        "a parameter pattern that binds names is not elaborated: name the parameter and use its fields",
                        HirLowerer::to_src_span(vp.span),
                    );
                }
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
                self.mark_returned_block(bid, ast, res_map, 64u32);
                let root = self.lower_block_expr(bid, mode, prefix_mod, ast, res_map, types, extern_open, next);
                if mode == HirMode::Exec {
                    self.note_param_drops(root, &f.name, types);
                }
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
        self.current_fn = Option::None;
        self.in_ghost_item = false;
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
        self.in_ghost_item = true;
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
        self.in_ghost_item = false;
    }
}

/// The identifier of a `law_ref` naming `path`: 64-bit FNV-1a of the path as written, made odd,
/// as the C and AArch64 back ends compute it.
fn law_handle_id(path: &str) -> u64 {
    let bs = path.as_bytes();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
    for i in 0usize..bs.len() {
        h ^= bs[i] as u64;
        h = h.wrapping_mul(0x0100_0000_01b3u64);
    }
    h | 1u64
}

/// Order of record fields in HIR items and kernel inductives: executable fields first, then
/// `ghost` fields, each in declaration order, so that ghost fields (absent from Core0 aggregates
/// and machine code) never shift the index of an executable field.
pub fn record_field_order(fs: &Vec<FieldDeclAst>) -> Vec<usize> with Alloc {
    let mut order: Vec<usize> = Vec::with_capacity(fs.len());
    for pass in 0u32..2u32 {
        for fi in 0usize..fs.len() {
            let is_g = match &fs[fi] {
                FieldDeclAst::Field { is_ghost, .. } => *is_ghost,
                _ => false,
            };
            if is_g == (pass == 1u32) {
                order.push(fi);
            }
        }
    }
    order
}

/// The declared field types of a struct or variant body, in the order HIR keeps the fields.
fn body_field_tys(body: &StructBodyAst) -> Vec<TypeId> with Alloc {
    let mut out = Vec::<TypeId>::new();
    match body {
        StructBodyAst::Record(fs) => {
            let order = record_field_order(fs);
            for oi in 0usize..order.len() {
                if let FieldDeclAst::Field { ty, .. } = &fs[order[oi]] { out.push(*ty); }
            }
        }
        StructBodyAst::Tuple(fs) => {
            for fi in 0usize..fs.len() { out.push(fs[fi].ty); }
        }
        StructBodyAst::Unit => {}
    }
    out
}

/// Whether an executable tuple field follows a `ghost` one (positions would then differ between
/// the source type and its erased layout).
fn span_within(sp: Span, outer: Span) -> bool {
    sp.file.0 == outer.file.0 && outer.lo <= sp.lo && sp.hi <= outer.hi
}

fn span_in_any(sp: Span, outers: &Vec<Span>) -> bool {
    for i in 0usize..outers.len() {
        if span_within(sp, outers[i]) { return true; }
    }
    false
}

fn declares_ensures(ast: &AstArena, f: &FnItem) -> bool {
    for ci in 0u32..f.tail.clauses.len() {
        if let Option::Some(cl) = ast.clauses.get(f.tail.clauses.at(ci)) {
            if let AstClauseKind::Ensures = cl.kind { return true; }
        }
    }
    false
}

/// Whether anything within `sp` may owe an obligation (a call's `requires`, a bound, overflow, a
/// conversion, an invariant, termination or an `assert`): anything but the forms that owe none.
pub fn may_owe(ast: &AstArena, sp: Span) -> bool {
    for si in 0usize..ast.stmts.len() {
        let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(si))) else { continue; };
        if !span_within(st.span, sp) { continue; }
        match &st.kind {
            StmtKind::Empty | StmtKind::LocalItem(_) | StmtKind::Let { .. } | StmtKind::GhostBlock(_) => {}
            StmtKind::Expr { by_just, .. } => { if by_just.is_some() { return true; } }
            StmtKind::GhostExpr { by_just, .. } => { if by_just.is_some() { return true; } }
            _ => return true,
        }
    }
    for ei in 0usize..ast.exprs.len() {
        let Option::Some(ex) = ast.exprs.get(Id::from_raw(u32::truncate(ei))) else { continue; };
        if !span_within(ex.span, sp) { continue; }
        match &ex.kind {
            ExprKind::Lit(_) | ExprKind::Path(_) | ExprKind::QualPath(_) | ExprKind::Tuple(_) | ExprKind::Array(_)
            | ExprKind::Repeat { .. } | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Range { .. }
            | ExprKind::Return(_) | ExprKind::Break { .. } | ExprKind::Continue { .. } | ExprKind::Block(_)
            | ExprKind::Labeled { .. } | ExprKind::If { .. } | ExprKind::CondLet { .. } | ExprKind::Match { .. }
            | ExprKind::Quant { .. } => {}
            ExprKind::Unary { op, .. } => {
                match op { UnOp::Not | UnOp::Ref | UnOp::RefMut => {}, _ => return true }
            }
            ExprKind::Binary { op, .. } => {
                match op {
                    BinOp::BitAnd | BinOp::BitXor | BinOp::BitOr | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le
                    | BinOp::Gt | BinOp::Ge | BinOp::Returns | BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Iff
                    | BinOp::Append => {}
                    _ => return true,
                }
            }
            _ => return true,
        }
    }
    false
}

fn tuple_ghost_before_exec(fs: &Vec<TupleFieldAst>) -> bool {
    let mut seen_ghost = false;
    let mut bad = false;
    for fi in 0usize..fs.len() {
        if fs[fi].is_ghost {
            seen_ghost = true;
        } else if seen_ghost {
            bad = true;
        }
    }
    bad
}

/// Records the integer-typed consts and fns of module `mod_path` (empty for the crate root) in
/// `out.int_sigs`, and its fns with a `std` or `lang` result in `out.std_sigs`, so that lowering
/// another file alone can type references to them.
pub fn add_file_int_sigs(out: &mut ExternOpenMap, mod_path: &str, src: &[u8], file: &AstFile, ast: &AstArena) with Alloc {
    let mut lowerer = HirLowerer::new(String::new(), Digest::ZERO, src);
    lowerer.collect_file_imports(file, ast);
    let items = file.items;
    for ii in 0u32..items.len() {
        let Option::Some(it) = ast.items.get(items.at(ii)) else { continue; };
        let (name, ty) = match &it.kind {
            ItemKind::Const(c) => {
                let (_, s, _) = lowerer.decl_name(&c.name);
                (s, lowerer.lower_type_from_ast(c.ty, ast, 12u32))
            }
            ItemKind::Fn(f) => {
                let (_, s, _) = lowerer.decl_name(&f.name);
                (s, lowerer.lower_ret_ty_from_ast(&f.tail.ret, ast))
            }
            _ => { continue; }
        };
        let mut path = String::from_str("crate::");
        if !mod_path.is_empty() {
            path.push_str(mod_path);
            path.push_str("::");
        }
        path.push_str(name.as_str());
        if let HirType::Int(k) = lowerer.hir.ty(ty) {
            let _ = out.int_sigs.insert(path, *k);
        } else if lowerer.is_std_ty(ty) {
            let _ = out.std_sigs.insert(path, true);
        }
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
    lowerer.take_effect_aliases(types);
    lowerer.take_type_res(ast, res_map);
    for di in 0usize..res_map.defs.len() {
        let _ = lowerer.def_info_idx.insert(res_map.defs[di].id, di);
        let at = res_map.defs[di].span;
        let _ = lowerer.span_defs.insert((at.file.index(), at.lo, at.hi), res_map.defs[di].id);
    }
    for ei in 0usize..types.enum_variant_keys.len() {
        let edid = types.enum_variant_keys[ei];
        if let Option::Some(vs) = types.enum_variants.get(&edid) {
            for vi in 0usize..vs.len() {
                let _ = lowerer.variant_info.insert(vs[vi], (edid, u32::truncate(vi)));
            }
        }
    }
    for ki in 0usize..types.array_len_keys.len() {
        let k = types.array_len_keys[ki];
        if let Option::Some(v) = types.array_len_vals.get(&k) {
            let _ = lowerer.array_len_vals.insert(k, *v);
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
    lowerer.record_type_uses(files, ast, res_map);
    for fi in 0usize..files.len() {
        lowerer.pre_scan_ghost_types(files[fi].items, "", ast, 32u32);
    }
    for fi in 0usize..files.len() {
        lowerer.pre_register_items_raw_range(files[fi].items, root_mod, "", ast, res_map, extern_open, 32u32);
    }
    for fi in 0usize..files.len() {
        lowerer.relower_forward_fields(files[fi].items, ast, res_map, 32u32);
    }
    for fi in 0usize..files.len() {
        lowerer.lower_items(files[fi].items, "", ast, res_map, types, extern_open, 48u32);
    }
    lowerer.record_unchecked_contracts(&[], ast, res_map);
    lowerer.record_unverified_bodies(&[], files, ast, res_map, extern_open);
    lowerer.finish_callbacks();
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
    lowerer.take_effect_aliases(types);
    lowerer.take_type_res(ast, res_map);
    for di in 0usize..res_map.defs.len() {
        let _ = lowerer.def_info_idx.insert(res_map.defs[di].id, di);
        let at = res_map.defs[di].span;
        let _ = lowerer.span_defs.insert((at.file.index(), at.lo, at.hi), res_map.defs[di].id);
    }
    for ei in 0usize..types.enum_variant_keys.len() {
        let edid = types.enum_variant_keys[ei];
        if let Option::Some(vs) = types.enum_variants.get(&edid) {
            for vi in 0usize..vs.len() {
                let _ = lowerer.variant_info.insert(vs[vi], (edid, u32::truncate(vi)));
            }
        }
    }
    for ki in 0usize..types.array_len_keys.len() {
        let k = types.array_len_keys[ki];
        if let Option::Some(v) = types.array_len_vals.get(&k) {
            let _ = lowerer.array_len_vals.insert(k, *v);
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
    lowerer.record_type_uses(files, ast, res_map);
    for fi in 0usize..n {
        lowerer.src.clear();
        if fi < file_srcs.len() {
            lowerer.src.extend_from_slice(file_srcs[fi].as_bytes());
        }
        let mp = if fi < mod_paths.len() { mod_paths[fi].as_str() } else { "" };
        lowerer.collect_file_imports(&files[fi], ast);
        lowerer.pre_register_items_raw_range(
            files[fi].items,
            file_mods[fi],
            mp,
            ast,
            res_map,
            extern_open,
            32u32,
        );
        lowerer.note_item_files(fi);
    }
    for fi in 0usize..n {
        lowerer.src.clear();
        if fi < file_srcs.len() {
            lowerer.src.extend_from_slice(file_srcs[fi].as_bytes());
        }
        lowerer.collect_file_imports(&files[fi], ast);
        lowerer.relower_forward_fields(files[fi].items, ast, res_map, 32u32);
    }
    for fi in 0usize..n {
        lowerer.src.clear();
        if fi < file_srcs.len() {
            lowerer.src.extend_from_slice(file_srcs[fi].as_bytes());
        }
        let mp = if fi < mod_paths.len() { mod_paths[fi].as_str() } else { "" };
        lowerer.collect_file_imports(&files[fi], ast);
        lowerer.lower_items(files[fi].items, mp, ast, res_map, types, extern_open, 48u32);
        lowerer.note_item_files(fi);
    }
    lowerer.record_unchecked_contracts(file_srcs, ast, res_map);
    lowerer.record_unverified_bodies(file_srcs, files, ast, res_map, extern_open);
    lowerer.finish_callbacks();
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
    /// A type parameter may be instantiated signed, and parameters are lowered as `u64`.
    pub has_type_params: bool,
    pub ty_u64: HirTyId,
    pub ty_bool: HirTyId,
    pub ty_unit: HirTyId,
}

impl Drop for ExternEnsuresOut {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExternEnsuresOut { arity: _, clauses: _, hir, ens_exprs, param_lids, pnames, ret_nm, ret_lid: _, has_signed_sig: _, has_type_params: _, ty_u64: _, ty_bool: _, ty_unit: _ } = self;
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
            has_type_params: false,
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

/// The operands of an `&&` chain, left to right.
fn push_and_parts(ast: &AstArena, e: ExprId, out: &mut Vec<ExprId>, limit: u32) with Alloc
    decreases limit
{
    let mut split: Option<(ExprId, ExprId)> = Option::None;
    if let Option::Some(n) = ast.exprs.get(e) {
        if let ExprKind::Binary { op: BinOp::And, lhs, rhs } = &n.kind {
            split = Option::Some((*lhs, *rhs));
        }
    }
    match split {
        Option::Some((lhs, rhs)) if limit > 0u32 => {
            push_and_parts(ast, lhs, out, limit - 1u32);
            push_and_parts(ast, rhs, out, limit - 1u32);
        }
        _ => {
            out.push(e);
        }
    }
}

fn is_cond_let(ast: &AstArena, e: ExprId) -> bool {
    match ast.exprs.get(e) {
        Option::Some(n) => match &n.kind {
            ExprKind::CondLet { .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

fn chain_binds(ast: &AstArena, parts: &Vec<ExprId>) -> bool {
    for i in 0usize..parts.len() {
        if is_cond_let(ast, parts[i]) {
            return true;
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
    for gi in 0usize..f.generics.len() {
        if let GenericParamAst::Type { .. } = &f.generics[gi] { out.has_type_params = true; }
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

/// Whether `e` means the same for signed and unsigned operands: no order and no arithmetic.
fn reads_alike_signed(ast: &AstArena, e: ExprId, fuel: u32) -> bool
    decreases fuel
{
    if fuel == 0u32 {
        return false;
    }
    let Option::Some(n) = ast.exprs.get(e) else { return false; };
    let next = fuel - 1u32;
    match &n.kind {
        ExprKind::Lit(_) | ExprKind::Path(_) => true,
        ExprKind::MethodCall { receiver, args, .. } => args.len() == 0usize && reads_alike_signed(ast, *receiver, next),
        ExprKind::Binary { op, lhs, rhs } => match *op {
            BinOp::Eq | BinOp::Ne | BinOp::And | BinOp::Or | BinOp::Implies => reads_alike_signed(ast, *lhs, next) && reads_alike_signed(ast, *rhs, next),
            _ => false,
        },
        ExprKind::Unary { operand, .. } => reads_alike_signed(ast, *operand, next),
        _ => false,
    }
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
                    if *neg || data.value_u64.is_none() {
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
                    if out.has_type_params && !reads_alike_signed(ast, pos_cjs[ji], 24u32) { continue; }
                    if let Option::Some(he) = lower_ext_ast_expr_simple(src, ast, pos_cjs[ji], out, 24u32) {
                        out.ens_exprs.push(he);
                    }
                }
            }
        }
    }
    if out.ens_exprs.len() > 0usize { 4u8 } else { 3u8 }
}
