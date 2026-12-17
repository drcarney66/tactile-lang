//! Read-only HIR-to-`DeclInfo` reflection projection and worker-side reflection arena
//! (`compiler/expand/reflect.tl`).
//!
//! Backs `lang::reflect`'s zero-allocation opaque handles (`DeclInfo`, `Shape`, `FieldInfo`,
//! `VariantInfo`, `EffectOpInfo`, `LawDecl`, `FnDecl`, `TraitDecl`, `ImplDecl`, `ModDecl`,
//! `GenericParamInfo`, `WherePredInfo`, `QuotedExpr`, `QuotedType`, `QuotedArm`, `QuotedPat`,
//! `QuotedMember`, `Path`, `LawRef`, `ObName`) inside the sandboxed check-time expander worker.
//!
//! Strictly read-only over `&HirArena`: expanders inspect declarations without mutating HIR,
//! including full `Shape::Effect` projection for `#[derive(Recorder)]`.

use compiler::front::hir::{
    ClauseKind, EffectAtom, EffectClass, HirArena, HirAttrId, HirAttrKind, HirClauseId,
    HirEffectOp, HirExprId, HirExprKind, HirFieldId, HirGenericId, HirGenericKind, HirItemId,
    HirItemKind, HirLocalId, HirMode, HirTyId, HirVariantId, OpenScope, Visibility,
};
use door::types::SourceSpan;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::reflect::{AttrErr, PathKind};
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::blake3::{Digest, Hasher};
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Worker-Side Reflected Fragment Tables ----------------------------------------------------------

/// Opaque worker handle matching `lang::reflect::Quoted*` / `*Info` `id: u64` slots.
pub struct ReflectHandle(pub u64);

impl ReflectHandle {
    /// Raw 64-bit worker table index.
    pub open(pub) fn raw(self) -> (id: u64) ensures id == self.0 { self.0 }
}
impl Copy for ReflectHandle { open(pub) fn copy(&self) -> (r: ReflectHandle) ensures r == *self { ReflectHandle(self.0) } }
impl Clone for ReflectHandle { open(pub) fn clone(&self) -> (c: ReflectHandle) ensures c == *self { self.copy() } }
impl Eq for ReflectHandle {
    open(pub) fn eq(&self, other: &ReflectHandle) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([ReflectHandle::eq]);
}

/// Worker-side backing record for `lang::reflect::FieldInfo`.
pub struct FieldProjection {
    pub hdl: ReflectHandle,
    pub hir_field: HirFieldId,
    pub name: Option<String>,
    /// Spliceable member token handle (named field identifier or decimal tuple index for `self.$m`).
    pub member_handle: ReflectHandle,
    pub index: usize,
    pub ty_handle: ReflectHandle,
    pub is_ghost: bool,
    pub is_pub: bool,
}

impl Drop for FieldProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FieldProjection {
            hdl: _,
            hir_field: _,
            name,
            member_handle: _,
            index: _,
            ty_handle: _,
            is_ghost: _,
            is_pub: _,
        } = self;
        let _ = name;
    }
}

/// Worker-side backing record for `lang::reflect::VariantInfo`.
pub struct VariantProjection {
    pub hdl: ReflectHandle,
    pub hir_variant: HirVariantId,
    pub name: String,
    pub fields: Vec<FieldProjection>,
}

impl Drop for VariantProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let VariantProjection { hdl: _, hir_variant: _, name, fields } = self;
        let _ = (name, fields);
    }
}

/// Worker-side backing record for `lang::reflect::EffectOpInfo` (`Shape::Effect`).
pub struct EffectOpProjection {
    pub hdl: ReflectHandle,
    pub name: String,
    pub is_ctl: bool,
    pub param_tys: Vec<ReflectHandle>,
    pub ret_ty: ReflectHandle,
}

impl Drop for EffectOpProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let EffectOpProjection { hdl: _, name, is_ctl: _, param_tys, ret_ty: _ } = self;
        let _ = (name, param_tys);
    }
}

/// Worker-side structural shape mirroring `lang::reflect::Shape` (`Shape::Effect` included).
pub enum ShapeProjection {
    Struct(Vec<FieldProjection>),
    Enum(Vec<VariantProjection>),
    Effect(Vec<EffectOpProjection>),
    Trait { item: HirItemId },
    Impl { item: HirItemId },
    Fn { item: HirItemId, ret_ty: ReflectHandle, is_open: bool },
    Law { item: HirItemId, digest: Digest },
    TypeAlias { ty_handle: ReflectHandle },
    Const { ty_handle: ReflectHandle },
    Mod { item: HirItemId },
}

impl Drop for ShapeProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            ShapeProjection::Struct(fs) => { let _ = fs; }
            ShapeProjection::Enum(vs) => { let _ = vs; }
            ShapeProjection::Effect(ops) => { let _ = ops; }
            _ => {}
        }
    }
}

/// Worker-side backing record for `lang::reflect::DeclInfo` (`#[lang("decl_info")]`).
pub struct DeclProjection {
    pub hdl: ReflectHandle,
    pub item: HirItemId,
    pub path_kind: PathKind,
    pub name: String,
    pub canonical_path: String,
    pub shape: ShapeProjection,
    pub generics: Vec<ReflectHandle>,
    /// Number of type-parameter generics (used to synthesize `where_bounded(bound)`).
    pub type_param_count: usize,
    pub self_ty: ReflectHandle,
    pub where_preds: Vec<ReflectHandle>,
    pub is_ghost: bool,
    pub is_linear: bool,
    pub attr_paths: Vec<ReflectHandle>,
}

impl Drop for DeclProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let DeclProjection {
            hdl: _,
            item: _,
            path_kind: _,
            name,
            canonical_path,
            shape,
            generics,
            type_param_count: _,
            self_ty: _,
            where_preds,
            is_ghost: _,
            is_linear: _,
            attr_paths,
        } = self;
        let _ = (name, canonical_path, shape, generics, where_preds, attr_paths);
    }
}

/// Ghost invariant mirroring `lang::reflect::DeclInfo::shape`: an `Effect` declaration is never `linear`.
pub open(pub) ghost fn decl_projection_wf(d: &DeclProjection) -> bool {
    match &d.shape {
        ShapeProjection::Effect(_) => !d.is_linear && d.path_kind == PathKind::Effect,
        ShapeProjection::Struct(_) => d.path_kind == PathKind::Type,
        ShapeProjection::Enum(_) => d.path_kind == PathKind::Type,
        ShapeProjection::Trait { .. } => d.path_kind == PathKind::Trait,
        ShapeProjection::Fn { .. } => d.path_kind == PathKind::Fn,
        ShapeProjection::Law { .. } => d.path_kind == PathKind::Law,
        ShapeProjection::Const { .. } => d.path_kind == PathKind::Const,
        ShapeProjection::Mod { .. } => d.path_kind == PathKind::Mod,
        ShapeProjection::TypeAlias { .. } => d.path_kind == PathKind::Type,
        ShapeProjection::Impl { .. } => true,
    }
}

/// Maps an `HirItemKind` to its `lang::reflect::PathKind`.
pub open(pub) fn path_kind_of_item(kind: &HirItemKind) -> (pk: PathKind)
    ensures match kind {
        HirItemKind::Mod { .. } => pk == PathKind::Mod,
        HirItemKind::Struct { .. } | HirItemKind::Enum { .. } | HirItemKind::TypeAlias { .. } => {
            pk == PathKind::Type
        }
        HirItemKind::Trait { .. } => pk == PathKind::Trait,
        HirItemKind::Fn { .. } => pk == PathKind::Fn,
        HirItemKind::Effect { .. } | HirItemKind::EffectAlias { .. } => pk == PathKind::Effect,
        HirItemKind::Law { .. } => pk == PathKind::Law,
        HirItemKind::Const { .. } => pk == PathKind::Const,
        HirItemKind::Impl { .. } | HirItemKind::ComptimeCall { .. } => pk == PathKind::Mod,
    }
{
    match kind {
        HirItemKind::Mod { .. } => PathKind::Mod,
        HirItemKind::Struct { .. } | HirItemKind::Enum { .. } | HirItemKind::TypeAlias { .. } => {
            PathKind::Type
        }
        HirItemKind::Trait { .. } => PathKind::Trait,
        HirItemKind::Fn { .. } => PathKind::Fn,
        HirItemKind::Effect { .. } | HirItemKind::EffectAlias { .. } => PathKind::Effect,
        HirItemKind::Law { .. } => PathKind::Law,
        HirItemKind::Const { .. } => PathKind::Const,
        HirItemKind::Impl { .. } | HirItemKind::ComptimeCall { .. } => PathKind::Mod,
    }
}

// ---- `ReflectArena` (Read-Only Worker Snapshot of HIR) ----------------------------------------------

/// Target declaration category accepted by an inert `impl Attribute` validator (`type On = ..;`).
pub enum AttrTargetKind {
    DeclInfo,
    LawDecl,
    FnDecl,
    TraitDecl,
    ImplDecl,
    ModDecl,
}

impl Copy for AttrTargetKind {
    open(pub) fn copy(&self) -> (r: AttrTargetKind) ensures r == *self {
        match self {
            AttrTargetKind::DeclInfo => AttrTargetKind::DeclInfo,
            AttrTargetKind::LawDecl => AttrTargetKind::LawDecl,
            AttrTargetKind::FnDecl => AttrTargetKind::FnDecl,
            AttrTargetKind::TraitDecl => AttrTargetKind::TraitDecl,
            AttrTargetKind::ImplDecl => AttrTargetKind::ImplDecl,
            AttrTargetKind::ModDecl => AttrTargetKind::ModDecl,
        }
    }
}
impl Clone for AttrTargetKind { open(pub) fn clone(&self) -> (c: AttrTargetKind) ensures c == *self { self.copy() } }
impl Eq for AttrTargetKind {
    open(pub) fn eq(&self, other: &AttrTargetKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (AttrTargetKind::DeclInfo, AttrTargetKind::DeclInfo)
            | (AttrTargetKind::LawDecl, AttrTargetKind::LawDecl)
            | (AttrTargetKind::FnDecl, AttrTargetKind::FnDecl)
            | (AttrTargetKind::TraitDecl, AttrTargetKind::TraitDecl)
            | (AttrTargetKind::ImplDecl, AttrTargetKind::ImplDecl)
            | (AttrTargetKind::ModDecl, AttrTargetKind::ModDecl) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([AttrTargetKind::eq]);
}

/// Checks whether a `DeclProjection` is compatible with an inert attribute's `type On` target kind.
pub open(pub) fn decl_matches_attr_target(d: &DeclProjection, target: AttrTargetKind) -> (ok: bool)
    ensures (target == AttrTargetKind::DeclInfo) ==> ok
{
    match target {
        AttrTargetKind::DeclInfo => true,
        AttrTargetKind::LawDecl => match &d.shape { ShapeProjection::Law { .. } => true, _ => false },
        AttrTargetKind::FnDecl => match &d.shape { ShapeProjection::Fn { .. } => true, _ => false },
        AttrTargetKind::TraitDecl => match &d.shape { ShapeProjection::Trait { .. } => true, _ => false },
        AttrTargetKind::ImplDecl => match &d.shape { ShapeProjection::Impl { .. } => true, _ => false },
        AttrTargetKind::ModDecl => match &d.shape { ShapeProjection::Mod { .. } => true, _ => false },
    }
}

// ---- Worker-Side `AttrArg`, `AttrUse`, `FnDecl`, `LawDecl`, and Fragment Tables ---------------------

/// Worker-side backing record for `lang::reflect::AttrArgInfo` (`#[attr(k = v, Path, "lit")]`).
pub struct AttrArgProjection {
    pub key: Option<String>,
    pub path_item: Option<HirItemId>,
    pub path_kind: Option<PathKind>,
    pub lit: Option<String>,
}

impl Drop for AttrArgProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AttrArgProjection { key, path_item: _, path_kind: _, lit } = self;
        let _ = (key, lit);
    }
}

/// Worker-side backing record for `lang::reflect::AttrUseInfo`.
pub struct AttrUseProjection {
    pub hdl: ReflectHandle,
    pub attr_id: HirAttrId,
    pub attr_item: Option<HirItemId>,
    pub builtin_key: Option<String>,
    pub args: Vec<AttrArgProjection>,
}

impl Drop for AttrUseProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AttrUseProjection { hdl: _, attr_id: _, attr_item: _, builtin_key, args } = self;
        let _ = (builtin_key, args);
    }
}

/// Worker-side backing record for `lang::reflect::ParamInfo` on `FnDecl` and `LawDecl`.
pub struct ParamProjection {
    pub local: HirLocalId,
    pub name: String,
    pub ty_handle: ReflectHandle,
    pub is_ghost: bool,
}

impl Drop for ParamProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ParamProjection { local: _, name, ty_handle: _, is_ghost: _ } = self;
        let _ = name;
    }
}

/// Worker-side backing record for `lang::reflect::ClauseInfo` (`requires` / `ensures`).
pub struct ClauseProjection {
    pub clause_id: HirClauseId,
    pub kind: ClauseKind,
    pub label: Option<String>,
    pub expr: HirExprId,
}

impl Drop for ClauseProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ClauseProjection { clause_id: _, kind: _, label, expr: _ } = self;
        let _ = label;
    }
}

/// Worker-side backing record for `lang::reflect::FnDecl` (`type On = FnDecl;`).
pub struct FnDeclProjection {
    pub decl_handle: ReflectHandle,
    pub item: HirItemId,
    pub params: Vec<ParamProjection>,
    pub ret_ty: ReflectHandle,
    pub effect_row_items: Vec<HirItemId>,
    pub is_open: bool,
    pub open_scope: OpenScope,
    pub is_asm: bool,
    pub is_ghost: bool,
}

impl Drop for FnDeclProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FnDeclProjection {
            decl_handle: _,
            item: _,
            params,
            ret_ty: _,
            effect_row_items,
            is_open: _,
            open_scope: _,
            is_asm: _,
            is_ghost: _,
        } = self;
        let _ = (params, effect_row_items);
    }
}

/// Worker-side backing record for `lang::reflect::LawDecl` (`type On = LawDecl;`).
pub struct LawDeclProjection {
    pub decl_handle: ReflectHandle,
    pub item: HirItemId,
    pub digest: Digest,
    pub params: Vec<ParamProjection>,
    pub requires_clauses: Vec<ClauseProjection>,
    pub ensures_clauses: Vec<ClauseProjection>,
}

impl Drop for LawDeclProjection {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LawDeclProjection {
            decl_handle: _,
            item: _,
            digest: _,
            params,
            requires_clauses,
            ensures_clauses,
        } = self;
        let _ = (params, requires_clauses, ensures_clauses);
    }
}

/// Worker-hosted fragment payload indexed by a `ReflectHandle`.
pub enum ReflectedFragment {
    DeclRef(usize),
    Type(HirTyId),
    SelfType(HirItemId),
    MemberNamed(String),
    MemberIndex(usize),
    GenericParam(HirGenericId),
    WherePredTrait { generic: HirGenericId, trait_item: HirItemId },
    WherePredBound { decl_idx: usize, generic_ordinal: usize, bound: ReflectHandle },
    AttrPath(HirAttrId),
    FieldRef { decl_idx: usize, field_idx: usize },
    VariantRef { decl_idx: usize, variant_idx: usize },
    EffectOpRef { decl_idx: usize, op_idx: usize },
    VariantEqLhsPat { decl_idx: usize, variant_idx: usize, field_count: usize },
    VariantEqRhsPat { decl_idx: usize, variant_idx: usize, field_count: usize },
    VariantEqExpr { decl_idx: usize, variant_idx: usize, field_count: usize },
}

impl Drop for ReflectedFragment {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            ReflectedFragment::MemberNamed(s) => { let _ = s; }
            _ => {}
        }
    }
}

/// Handle-to-fragment entry stored in `ReflectArena.fragments`.
pub struct ReflectedFragmentEntry {
    pub hdl: ReflectHandle,
    pub kind: ReflectedFragment,
}

impl Drop for ReflectedFragmentEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ReflectedFragmentEntry { hdl: _, kind } = self;
        let _ = kind;
    }
}

// ---- Formatting & Reflection Projection Helpers -----------------------------------------------------

fn dec_digit_char(d: u64) -> char {
    match d {
        0u64 => '0',
        1u64 => '1',
        2u64 => '2',
        3u64 => '3',
        4u64 => '4',
        5u64 => '5',
        6u64 => '6',
        7u64 => '7',
        8u64 => '8',
        _ => '9',
    }
}

fn push_u64_dec(out: &mut String, n: u64) with Alloc {
    if n == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: Vec<char> = Vec::new();
    let mut cur = n;
    while cur > 0u64
        decreases cur
    {
        digits.push(dec_digit_char(cur % 10u64));
        cur = cur / 10u64;
    }
    let mut k = digits.len();
    while k > 0usize
        decreases k
    {
        k -= 1usize;
        out.push(digits[k]);
    }
}

fn push_i64_dec(out: &mut String, n: i64) with Alloc {
    if n < 0i64 {
        out.push('-');
        let mag: u64 = if n == i64::MIN {
            9_223_372_036_854_775_808u64
        } else {
            (-n).cast_unsigned()
        };
        push_u64_dec(out, mag);
    } else {
        push_u64_dec(out, n.cast_unsigned());
    }
}

fn name_to_string(n: &Name) -> (s: String) with Alloc
    ensures true
{
    let comps = n.components();
    let mut out = String::new();
    for i in 0usize..comps.len() {
        if i > 0usize {
            out.push_str("::");
        }
        match &comps[i] {
            NameComponent::Str(seg) => out.push_str(seg.as_str()),
            NameComponent::Num(num) => push_u64_dec(&mut out, *num),
        }
    }
    out
}

fn name_leaf_string(n: &Name) -> (s: String) with Alloc
    ensures true
{
    let comps = n.components();
    if comps.len() == 0usize {
        String::from_str("_")
    } else {
        match &comps[comps.len() - 1usize] {
            NameComponent::Str(seg) => seg.clone(),
            NameComponent::Num(num) => {
                let mut out = String::new();
                push_u64_dec(&mut out, *num);
                out
            }
        }
    }
}

fn build_canonical_path(hir: &HirArena, item: HirItemId) -> (path: String) with Alloc
    requires (item.index() as usize) < hir.items.len()
    ensures true
{
    let scope = hir.item_scope_names(item);
    let mut out = String::new();
    if !hir.crate_name.is_empty() {
        out.push_str(hir.crate_name.as_str());
    }
    for i in 0usize..scope.len() {
        let seg = name_to_string(&scope[i]);
        if !seg.is_empty() {
            if !out.is_empty() {
                out.push_str("::");
            }
            out.push_str(seg.as_str());
        }
    }
    if out.is_empty() {
        out.push_str("_");
    }
    out
}

fn compute_law_digest(
    hir: &HirArena,
    item: HirItemId,
    canonical_path: &str,
    params: &[HirLocalId],
    clauses: &[HirClauseId],
) -> (d: Digest)
    ensures true
{
    let mut h = Hasher::new();
    h.update("tactile.law\0".as_bytes());
    h.update_u32_le(item.index());
    h.update_u64_le(canonical_path.len() as u64);
    h.update(canonical_path.as_bytes());
    h.update_u64_le(params.len() as u64);
    for i in 0usize..params.len() {
        let pid = params[i];
        h.update_u32_le(pid.index());
        if (pid.index() as usize) < hir.locals.len() {
            h.update_u32_le(hir.locals[pid.index() as usize].ty.index());
        }
    }
    h.update_u64_le(clauses.len() as u64);
    for i in 0usize..clauses.len() {
        let cid = clauses[i];
        h.update_u32_le(cid.index());
        if (cid.index() as usize) < hir.clauses.len() {
            let cl = &hir.clauses[cid.index() as usize];
            let rank = cl.kind.copy().sig_order_rank();
            h.update_u32_le(rank as u32);
            h.update_u32_le(cl.expr.index());
        }
    }
    h.finalize()
}

/// Bounded recursive projection of a single HIR attribute argument expression.
fn project_attr_arg_expr_rec(
    hir: &HirArena,
    expr_id: HirExprId,
    limit: u32,
) -> (arg: AttrArgProjection) with Alloc
    decreases limit
{
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return AttrArgProjection {
            key: Option::None,
            path_item: Option::None,
            path_kind: Option::None,
            lit: Option::None,
        };
    }
    match &hir.exprs[expr_id.index() as usize].kind {
        HirExprKind::ItemRef { item, ty_args: _ } => {
            let pk = if (item.index() as usize) < hir.items.len() {
                Option::Some(path_kind_of_item(&hir.items[item.index() as usize].kind))
            } else {
                Option::None
            };
            AttrArgProjection {
                key: Option::None,
                path_item: Option::Some(*item),
                path_kind: pk,
                lit: Option::None,
            }
        }
        HirExprKind::LitStr(s) => AttrArgProjection {
            key: Option::None,
            path_item: Option::None,
            path_kind: Option::None,
            lit: Option::Some(s.clone()),
        },
        HirExprKind::LitBool(b) => AttrArgProjection {
            key: Option::None,
            path_item: Option::None,
            path_kind: Option::None,
            lit: Option::Some(String::from_str(if *b { "true" } else { "false" })),
        },
        HirExprKind::LitChar(c) => {
            let mut s = String::new();
            s.push(*c);
            AttrArgProjection {
                key: Option::None,
                path_item: Option::None,
                path_kind: Option::None,
                lit: Option::Some(s),
            }
        }
        HirExprKind::LitInt { value, unsigned, suffixed: _ } => {
            let mut s = String::new();
            if *unsigned {
                push_u64_dec(&mut s, (*value).cast_unsigned());
            } else {
                push_i64_dec(&mut s, *value);
            }
            AttrArgProjection {
                key: Option::None,
                path_item: Option::None,
                path_kind: Option::None,
                lit: Option::Some(s),
            }
        }
        HirExprKind::Assign { lhs, rhs, compound: _ } => {
            let key_opt = if (lhs.index() as usize) < hir.exprs.len() {
                match &hir.exprs[lhs.index() as usize].kind {
                    HirExprKind::LitStr(ks) => Option::Some(ks.clone()),
                    HirExprKind::Local(lid) => {
                        if (lid.index() as usize) < hir.locals.len() {
                            Option::Some(name_leaf_string(&hir.locals[lid.index() as usize].name))
                        } else {
                            Option::None
                        }
                    }
                    HirExprKind::ItemRef { item, .. } => {
                        if (item.index() as usize) < hir.items.len() {
                            Option::Some(name_leaf_string(&hir.items[item.index() as usize].name))
                        } else {
                            Option::None
                        }
                    }
                    _ => Option::None,
                }
            } else {
                Option::None
            };
            let mut rhs_proj = project_attr_arg_expr_rec(hir, *rhs, limit - 1u32);
            rhs_proj.key = key_opt;
            rhs_proj
        }
        _ => AttrArgProjection {
            key: Option::None,
            path_item: Option::None,
            path_kind: Option::None,
            lit: Option::None,
        },
    }
}

/// Projects a single HIR attribute argument expression into a read-only `AttrArgProjection`.
pub fn project_attr_arg_expr(hir: &HirArena, expr_id: HirExprId) -> (arg: AttrArgProjection) with Alloc
    ensures true
{
    project_attr_arg_expr_rec(hir, expr_id, 64u32)
}

/// Projects all parsed arguments of attribute `attr_id` in `hir` into `Vec<AttrArgProjection>`.
pub fn project_attr_args(hir: &HirArena, attr_id: HirAttrId) -> (args: Vec<AttrArgProjection>) with Alloc
    ensures true
{
    if (attr_id.index() as usize) >= hir.attrs.len() {
        return Vec::new();
    }
    match &hir.attrs[attr_id.index() as usize].kind {
        HirAttrKind::Builtin { kind: _, key, adds: _ } => {
            let mut out: Vec<AttrArgProjection> = Vec::new();
            match key {
                Option::Some(k) => out.push(AttrArgProjection {
                    key: Option::None,
                    path_item: Option::None,
                    path_kind: Option::None,
                    lit: Option::Some(k.clone()),
                }),
                Option::None => {}
            }
            out
        }
        HirAttrKind::Library { attr_item: _, args } => {
            let mut out: Vec<AttrArgProjection> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                out.push(project_attr_arg_expr(hir, args[i]));
            }
            out
        }
    }
}

/// Read-only reflection table hosted inside the check-time expander worker.
pub struct ReflectArena {
    pub decls: Vec<DeclProjection>,
    pub next_handle: u64,
    pub fragments: Vec<ReflectedFragmentEntry>,
    pub fn_decls: Vec<FnDeclProjection>,
    pub law_decls: Vec<LawDeclProjection>,
    pub attr_uses: Vec<AttrUseProjection>,
}

impl Drop for ReflectArena {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ReflectArena { decls, next_handle: _, fragments, fn_decls, law_decls, attr_uses } = self;
        let _ = (decls, fragments, fn_decls, law_decls, attr_uses);
    }
}

impl ReflectArena {
    /// Creates an empty `ReflectArena`.
    pub fn new() -> (a: ReflectArena) with Alloc
        ensures a.decls.len() == 0usize && a.next_handle == 1u64
    {
        ReflectArena {
            decls: Vec::new(),
            next_handle: 1u64,
            fragments: Vec::new(),
            fn_decls: Vec::new(),
            law_decls: Vec::new(),
            attr_uses: Vec::new(),
        }
    }

    /// Allocates one fresh non-zero worker `ReflectHandle` backed by `kind`.
    pub fn alloc_handle(&mut self, kind: ReflectedFragment) -> (h: ReflectHandle) with Alloc
        ensures h.raw() != 0u64 && self.decls.len() == old(self).decls.len()
    {
        let raw = if self.next_handle == 0u64 { 1u64 } else { self.next_handle };
        let h = ReflectHandle(raw);
        self.next_handle = if raw == u64::MAX { 1u64 } else { raw + 1u64 };
        self.fragments.push(ReflectedFragmentEntry { hdl: h, kind });
        h
    }

    /// Looks up the worker fragment backing `hdl`, if registered in `self`.
    pub fn fragment_of(&self, hdl: ReflectHandle) -> (frag: Option<&ReflectedFragment>)
        ensures true
    {
        for i in 0usize..self.fragments.len() {
            if self.fragments[i].hdl == hdl {
                return Option::Some(&self.fragments[i].kind);
            }
        }
        Option::None
    }

    /// Looks up the `decls` index of a projected item by `HirItemId` (backs `DeclInfo::lookup`).
    pub fn lookup_by_item(&self, item: HirItemId) -> (idx: Option<usize>)
        ensures match idx {
            Option::Some(i) => i < self.decls.len() && self.decls[i].item == item,
            Option::None => true,
        }
    {
        for i in 0usize..self.decls.len() {
            if self.decls[i].item == item {
                return Option::Some(i);
            }
        }
        Option::None
    }

    /// Looks up the `decls` index of a projected item by its `ReflectHandle`.
    pub fn lookup_by_handle(&self, hdl: ReflectHandle) -> (idx: Option<usize>)
        ensures match idx {
            Option::Some(i) => i < self.decls.len() && self.decls[i].hdl == hdl,
            Option::None => true,
        }
    {
        for i in 0usize..self.decls.len() {
            if self.decls[i].hdl == hdl {
                return Option::Some(i);
            }
        }
        Option::None
    }

    fn project_field_list(
        &mut self,
        hir: &HirArena,
        decl_idx: usize,
        field_ids: &[HirFieldId],
    ) -> (out: Vec<FieldProjection>) with Alloc + Steps
        ensures self.decls.len() == old(self).decls.len()
    {
        let mut out: Vec<FieldProjection> = Vec::with_capacity(field_ids.len());
        for i in 0usize..field_ids.len()
            invariant self.decls.len() == old(self).decls.len()
        {
            Steps::tick(1u64);
            let fid = field_ids[i];
            if (fid.index() as usize) < hir.fields.len() {
                let f = &hir.fields[fid.index() as usize];
                let field_handle = self.alloc_handle(ReflectedFragment::FieldRef {
                    decl_idx,
                    field_idx: out.len(),
                });
                let (name_opt, member_handle) = match &f.name {
                    Option::Some(nm) => {
                        let s = name_leaf_string(nm);
                        let mh = self.alloc_handle(ReflectedFragment::MemberNamed(s.clone()));
                        (Option::Some(s), mh)
                    }
                    Option::None => {
                        let mh = self.alloc_handle(ReflectedFragment::MemberIndex(f.index));
                        (Option::None, mh)
                    }
                };
                let ty_handle = self.alloc_handle(ReflectedFragment::Type(f.ty));
                out.push(FieldProjection {
                    hdl: field_handle,
                    hir_field: fid,
                    name: name_opt,
                    member_handle,
                    index: f.index,
                    ty_handle,
                    is_ghost: f.mode == HirMode::Ghost,
                    is_pub: f.vis == Visibility::Pub,
                });
            }
        }
        out
    }

    fn project_param_list(
        &mut self,
        hir: &HirArena,
        param_ids: &[HirLocalId],
    ) -> (out: Vec<ParamProjection>) with Alloc
        ensures self.decls.len() == old(self).decls.len()
    {
        let mut out: Vec<ParamProjection> = Vec::with_capacity(param_ids.len());
        for i in 0usize..param_ids.len()
            invariant self.decls.len() == old(self).decls.len()
        {
            let lid = param_ids[i];
            if (lid.index() as usize) < hir.locals.len() {
                let loc = &hir.locals[lid.index() as usize];
                let ty_handle = self.alloc_handle(ReflectedFragment::Type(loc.ty));
                out.push(ParamProjection {
                    local: lid,
                    name: name_leaf_string(&loc.name),
                    ty_handle,
                    is_ghost: loc.mode == HirMode::Ghost,
                });
            }
        }
        out
    }

    /// Projects `item` from immutable `hir` into a read-only `DeclProjection` (`Shape::Struct`,
    /// `Shape::Enum`, `Shape::Effect`, etc.), populating `FnDeclProjection`, `LawDeclProjection`,
    /// and `AttrUseProjection` tables, and returns its worker `ReflectHandle`.
    pub fn project_item(
        &mut self,
        hir: &HirArena,
        item: HirItemId,
    ) -> (hdl: ReflectHandle) with Alloc + Steps
        requires (item.index() as usize) < hir.items.len()
        ensures self.decls.len() == old(self).decls.len() + 1usize
            && decl_projection_wf(&self.decls[old(self).decls.len()])
    {
        Steps::tick(1u64);
        let decl_idx = self.decls.len();
        let it = &hir.items[item.index() as usize];
        let path_kind = path_kind_of_item(&it.kind);
        let name = name_leaf_string(&it.name);
        let canonical_path = build_canonical_path(hir, item);
        let decl_handle = self.alloc_handle(ReflectedFragment::DeclRef(decl_idx));
        let self_ty = self.alloc_handle(ReflectedFragment::SelfType(item));

        let mut generics: Vec<ReflectHandle> = Vec::with_capacity(it.generics.len());
        let mut where_preds: Vec<ReflectHandle> = Vec::new();
        let mut type_param_count: usize = 0usize;
        for i in 0usize..it.generics.len()
            invariant self.decls.len() == decl_idx
        {
            let gid = it.generics[i];
            generics.push(self.alloc_handle(ReflectedFragment::GenericParam(gid)));
            if (gid.index() as usize) < hir.generics.len() {
                match &hir.generics[gid.index() as usize].kind {
                    HirGenericKind::Type { is_sized: _, is_discard: _, trait_bounds } => {
                        type_param_count += 1usize;
                        for j in 0usize..trait_bounds.len()
                            invariant self.decls.len() == decl_idx
                        {
                            let wp = self.alloc_handle(ReflectedFragment::WherePredTrait {
                                generic: gid,
                                trait_item: trait_bounds[j],
                            });
                            where_preds.push(wp);
                        }
                    }
                    _ => {}
                }
            }
        }

        let mut attr_paths: Vec<ReflectHandle> = Vec::new();
        for i in 0usize..it.attrs.len()
            invariant self.decls.len() == decl_idx
        {
            let aid = it.attrs[i];
            if (aid.index() as usize) < hir.attrs.len() && !hir.attrs[aid.index() as usize].is_inner {
                let ah = self.alloc_handle(ReflectedFragment::AttrPath(aid));
                attr_paths.push(ah);
                let (attr_item_opt, builtin_key_opt) = match &hir.attrs[aid.index() as usize].kind {
                    HirAttrKind::Library { attr_item, args: _ } => (Option::Some(*attr_item), Option::None),
                    HirAttrKind::Builtin { kind: _, key, adds: _ } => (
                        Option::None,
                        match key {
                            Option::Some(k) => Option::Some(k.clone()),
                            Option::None => Option::None,
                        },
                    ),
                };
                let arg_projs = project_attr_args(hir, aid);
                self.attr_uses.push(AttrUseProjection {
                    hdl: ah,
                    attr_id: aid,
                    attr_item: attr_item_opt,
                    builtin_key: builtin_key_opt,
                    args: arg_projs,
                });
            }
        }

        let (shape, is_ghost, is_linear) = match &it.kind {
            HirItemKind::Struct { fields, invariants: _, is_ghost, is_linear, all_fields_private: _ } => {
                let field_projs = self.project_field_list(hir, decl_idx, fields.as_slice());
                (ShapeProjection::Struct(field_projs), *is_ghost, *is_linear)
            }
            HirItemKind::Enum { variants, is_ghost, is_linear } => {
                let mut var_projs: Vec<VariantProjection> = Vec::with_capacity(variants.len());
                for i in 0usize..variants.len()
                    invariant self.decls.len() == decl_idx
                {
                    Steps::tick(1u64);
                    let vid = variants[i];
                    if (vid.index() as usize) < hir.variants.len() {
                        let v = &hir.variants[vid.index() as usize];
                        let vh = self.alloc_handle(ReflectedFragment::VariantRef {
                            decl_idx,
                            variant_idx: var_projs.len(),
                        });
                        let vfields = self.project_field_list(hir, decl_idx, v.fields.as_slice());
                        var_projs.push(VariantProjection {
                            hdl: vh,
                            hir_variant: vid,
                            name: name_leaf_string(&v.name),
                            fields: vfields,
                        });
                    }
                }
                (ShapeProjection::Enum(var_projs), *is_ghost, *is_linear)
            }
            HirItemKind::Effect { ops, ghost_helpers: _ } => {
                let mut op_projs: Vec<EffectOpProjection> = Vec::with_capacity(ops.len());
                for i in 0usize..ops.len()
                    invariant self.decls.len() == decl_idx
                {
                    Steps::tick(1u64);
                    let op = &ops[i];
                    let oh = self.alloc_handle(ReflectedFragment::EffectOpRef {
                        decl_idx,
                        op_idx: op_projs.len(),
                    });
                    let mut param_tys: Vec<ReflectHandle> = Vec::with_capacity(op.params.len());
                    for j in 0usize..op.params.len()
                        invariant self.decls.len() == decl_idx
                    {
                        let pid = op.params[j];
                        if (pid.index() as usize) < hir.locals.len() {
                            let pty = hir.locals[pid.index() as usize].ty;
                            param_tys.push(self.alloc_handle(ReflectedFragment::Type(pty)));
                        }
                    }
                    let ret_ty = self.alloc_handle(ReflectedFragment::Type(op.ret_ty));
                    op_projs.push(EffectOpProjection {
                        hdl: oh,
                        name: name_leaf_string(&op.name),
                        is_ctl: op.class == EffectClass::Control,
                        param_tys,
                        ret_ty,
                    });
                }
                (ShapeProjection::Effect(op_projs), false, false)
            }
            HirItemKind::EffectAlias { rhs: _ } => {
                (ShapeProjection::Effect(Vec::new()), false, false)
            }
            HirItemKind::Trait { is_ghost, members: _, assoc_effects: _ } => {
                (ShapeProjection::Trait { item }, *is_ghost, false)
            }
            HirItemKind::Impl { .. } => {
                (ShapeProjection::Impl { item }, false, false)
            }
            HirItemKind::Fn {
                mode,
                is_asm,
                open_scope,
                params,
                ret_ty,
                row,
                ..
            } => {
                let ret_handle = self.alloc_handle(ReflectedFragment::Type(*ret_ty));
                let param_projs = self.project_param_list(hir, params.as_slice());
                let mut effect_row_items: Vec<HirItemId> = Vec::new();
                if (row.index() as usize) < hir.rows.len() {
                    let eff_row = &hir.rows[row.index() as usize];
                    for j in 0usize..eff_row.atoms.len() {
                        match &eff_row.atoms[j] {
                            EffectAtom::Named { effect_id, args: _ } => {
                                effect_row_items.push(*effect_id);
                            }
                            _ => {}
                        }
                    }
                }
                let is_open = *open_scope != OpenScope::Closed;
                self.fn_decls.push(FnDeclProjection {
                    decl_handle,
                    item,
                    params: param_projs,
                    ret_ty: ret_handle,
                    effect_row_items,
                    is_open,
                    open_scope: *open_scope,
                    is_asm: *is_asm,
                    is_ghost: *mode == HirMode::Ghost,
                });
                (
                    ShapeProjection::Fn { item, ret_ty: ret_handle, is_open },
                    *mode == HirMode::Ghost,
                    false,
                )
            }
            HirItemKind::Law { params, clauses, .. } => {
                let digest = compute_law_digest(
                    hir,
                    item,
                    canonical_path.as_str(),
                    params.as_slice(),
                    clauses.as_slice(),
                );
                let param_projs = self.project_param_list(hir, params.as_slice());
                let mut req_clauses: Vec<ClauseProjection> = Vec::new();
                let mut ens_clauses: Vec<ClauseProjection> = Vec::new();
                for j in 0usize..clauses.len() {
                    let cid = clauses[j];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = &hir.clauses[cid.index() as usize];
                        let lbl = match &cl.label {
                            Option::Some(n) => Option::Some(name_leaf_string(n)),
                            Option::None => Option::None,
                        };
                        let cp = ClauseProjection {
                            clause_id: cid,
                            kind: cl.kind,
                            label: lbl,
                            expr: cl.expr,
                        };
                        match cl.kind {
                            ClauseKind::Requires => req_clauses.push(cp),
                            ClauseKind::Ensures => ens_clauses.push(cp),
                            _ => {}
                        }
                    }
                }
                self.law_decls.push(LawDeclProjection {
                    decl_handle,
                    item,
                    digest: digest.copy(),
                    params: param_projs,
                    requires_clauses: req_clauses,
                    ensures_clauses: ens_clauses,
                });
                (ShapeProjection::Law { item, digest }, true, false)
            }
            HirItemKind::TypeAlias { mode, is_linear, rhs } => {
                let ty_handle = match rhs {
                    Option::Some(tid) => self.alloc_handle(ReflectedFragment::Type(*tid)),
                    Option::None => self_ty,
                };
                (ShapeProjection::TypeAlias { ty_handle }, *mode == HirMode::Ghost, *is_linear)
            }
            HirItemKind::Const { mode, ty, body: _ } => {
                let ty_handle = self.alloc_handle(ReflectedFragment::Type(*ty));
                (ShapeProjection::Const { ty_handle }, *mode == HirMode::Ghost, false)
            }
            HirItemKind::Mod { .. } | HirItemKind::ComptimeCall { .. } => {
                (ShapeProjection::Mod { item }, false, false)
            }
        };

        self.decls.push(DeclProjection {
            hdl: decl_handle,
            item,
            path_kind,
            name,
            canonical_path,
            shape,
            generics,
            type_param_count,
            self_ty,
            where_preds,
            is_ghost,
            is_linear,
            attr_paths,
        });
        decl_handle
    }

    /// Computes `d.where_bounded(bound)` by appending `Param: $bound` for each generic type
    /// parameter of `d` (matching `lang::reflect::DeclInfo::where_bounded`).
    pub fn where_bounded(
        &mut self,
        decl_idx: usize,
        bound_ty: ReflectHandle,
    ) -> (preds: Vec<ReflectHandle>) with Alloc
        requires decl_idx < self.decls.len()
        ensures self.decls.len() == old(self).decls.len()
            && preds.len() == self.decls[decl_idx].where_preds.len() + self.decls[decl_idx].type_param_count
    {
        let existing_len = self.decls[decl_idx].where_preds.len();
        let tp_count = self.decls[decl_idx].type_param_count;
        let mut preds: Vec<ReflectHandle> = Vec::with_capacity(existing_len + tp_count);
        for i in 0usize..existing_len
            invariant preds.len() == i
            invariant self.decls.len() == old(self).decls.len()
        {
            preds.push(self.decls[decl_idx].where_preds[i]);
        }
        for k in 0usize..tp_count
            invariant preds.len() == existing_len + k
            invariant self.decls.len() == old(self).decls.len()
        {
            let h = self.alloc_handle(ReflectedFragment::WherePredBound {
                decl_idx,
                generic_ordinal: k,
                bound: bound_ty,
            });
            preds.push(h);
        }
        preds
    }

    /// Synthesizes componentwise `(lhs_pat, rhs_pat, field_eq_expr)` handles for `VariantInfo::eq_pats`.
    pub fn synthesize_variant_eq_pats(
        &mut self,
        decl_idx: usize,
        variant_idx: usize,
    ) -> (pats: (ReflectHandle, ReflectHandle, ReflectHandle)) with Alloc
        requires decl_idx < self.decls.len()
        ensures pats.0.raw() != 0u64 && pats.1.raw() != 0u64 && pats.2.raw() != 0u64
    {
        let field_count = match &self.decls[decl_idx].shape {
            ShapeProjection::Enum(vs) => {
                if variant_idx < vs.len() {
                    vs[variant_idx].fields.len()
                } else {
                    0usize
                }
            }
            _ => 0usize,
        };
        let lhs_pat = self.alloc_handle(ReflectedFragment::VariantEqLhsPat {
            decl_idx,
            variant_idx,
            field_count,
        });
        let rhs_pat = self.alloc_handle(ReflectedFragment::VariantEqRhsPat {
            decl_idx,
            variant_idx,
            field_count,
        });
        let eq_expr = self.alloc_handle(ReflectedFragment::VariantEqExpr {
            decl_idx,
            variant_idx,
            field_count,
        });
        (lhs_pat, rhs_pat, eq_expr)
    }

    /// Validates an inert `#[attribute(name)]` attachment against `target` before invoking
    /// `Attribute::check(&self, d)` inside the worker.
    pub fn validate_attr_target(
        &self,
        decl_idx: usize,
        target: AttrTargetKind,
    ) -> (res: Result<(), AttrErr>) with Alloc
        requires decl_idx < self.decls.len()
        ensures match res {
            Result::Ok(()) => decl_matches_attr_target(&self.decls[decl_idx], target),
            Result::Err(_) => !decl_matches_attr_target(&self.decls[decl_idx], target),
        }
    {
        if decl_matches_attr_target(&self.decls[decl_idx], target) {
            Result::Ok(())
        } else {
            Result::Err(AttrErr::new("attribute attached to incompatible declaration kind"))
        }
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every well-formed `ShapeProjection::Effect` projection is non-linear and has `PathKind::Effect`
/// (matching `lang::reflect::DeclInfo::shape` postcondition).
pub law effect_projection_never_linear(d: &DeclProjection, ops: Vec<EffectOpProjection>)
    requires decl_projection_wf(d) && d.shape == ShapeProjection::Effect(ops)
    ensures !d.is_linear && d.path_kind == PathKind::Effect
    by crush([decl_projection_wf]);

/// `AttrTargetKind::DeclInfo` accepts every projected declaration kind.
#[simp]
pub law decl_info_target_accepts_all(d: &DeclProjection)
    ensures decl_matches_attr_target(d, AttrTargetKind::DeclInfo)
    by crush([decl_matches_attr_target]);
