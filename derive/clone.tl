//! Item-comptime `#[deriver(Clone)]` implementation (`derive/clone.tl`).
//!
//! Generates `impl<$g> Clone for $ty where $w` (`std::clone::Clone`) for non-linear `struct` and
//! `enum` declarations.
//!
//! Joins each non-ghost field's `Clone::E` effect row with partial-construction `Drop` rows when
//! multiple fields may perform effects, omitting `effect E;` (defaulting to `()`) when every field
//! clones purely.

use crate::copy::deriver;
use lang::bool::bool;
use lang::char::char;
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::reflect::{
    DeclInfo, FieldInfo, Items, MetaErr, QuotedArm, QuotedExpr, QuotedMember, QuotedPat, QuotedType,
    Shape, VariantInfo,
};
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Steps;
use std::fmt::{Display, Write};

/// Ghost predicate characterizing declarations eligible for `#[derive(Clone)]`: non-linear
/// `struct` and `enum` declarations only.
pub open(pub) ghost fn clone_shape_supported(d: &DeclInfo) -> bool {
    !d.is_linear() && match d.shape() {
        Shape::Struct(_) => true,
        Shape::Enum(_) => true,
        _ => false,
    }
}

/// Derives `std::clone::Clone` for a non-linear `struct` or `enum`.
///
/// Emits field-by-field `.clone()` calls (via `.member` splices `self.$m.clone()` on structs and
/// match-arm list splices on enums), joins field `Clone::E` and partial-drop rows into `effect E`,
/// and states `ensures c == *self`. Refuses `linear` types and non-data items (`Shape::Effect`,
/// traits, functions, laws, modules).
#[deriver(Clone)]
pub fn derive_clone(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => clone_shape_supported(d) && items.len() >= 1,
        Result::Err(_) => true,
    }
{
    if d.is_linear() {
        return Result::Err(MetaErr::at_path(
            d.path(),
            "cannot derive `Clone` for a `linear` type",
        ));
    }
    let body = match d.shape() {
        Shape::Struct(fields) => {
            let mut field_exprs: Vec<QuotedExpr> = Vec::new();
            for i in 0usize..fields.len()
                invariant field_exprs.len() == i
            {
                Steps::tick(1u64);
                let f = &fields[i];
                let m = f.member();
                let fe = if f.is_ghost() {
                    quote expr(self.$m)
                } else {
                    quote expr(self.$m.clone())
                };
                field_exprs.push(fe);
            }
            build_struct_clone_expr(d, fields, field_exprs.as_slice())
        }
        Shape::Enum(variants) => {
            let mut arms: Vec<QuotedArm> = Vec::new();
            for i in 0usize..variants.len()
                invariant arms.len() == i
            {
                Steps::tick(1u64);
                let v = &variants[i];
                let (pat, expr) = variant_clone_arm(d, v);
                arms.push(quote arm($pat => $expr));
            }
            quote expr(match self { $arms })
        }
        Shape::Effect(_) => return Result::Err(MetaErr::unsupported(d, "Clone")),
        _ => return Result::Err(MetaErr::unsupported(d, "Clone")),
    };
    let g = d.generics();
    let ty = d.self_ty();
    let w = d.where_bounded(quote type(Clone));
    let eff_terms = compute_clone_effect_row(d);
    let items = if eff_terms.len() == 0usize {
        quote {
            impl<$g> Clone for $ty where $w {
                open fn clone(&self) -> (c: Self)
                    ensures c == *self
                {
                    $body
                }
            }
        }
    } else if eff_terms.len() == 1usize {
        let e0 = eff_terms[0usize];
        quote {
            impl<$g> Clone for $ty where $w {
                effect E = $e0;

                fn clone(&self) -> (c: Self) with Self::E
                    ensures c == *self
                {
                    $body
                }
            }
        }
    } else if eff_terms.len() == 2usize {
        let e0 = eff_terms[0usize];
        let e1 = eff_terms[1usize];
        quote {
            impl<$g> Clone for $ty where $w {
                effect E = $e0 + $e1;

                fn clone(&self) -> (c: Self) with Self::E
                    ensures c == *self
                {
                    $body
                }
            }
        }
    } else if eff_terms.len() == 3usize {
        let e0 = eff_terms[0usize];
        let e1 = eff_terms[1usize];
        let e2 = eff_terms[2usize];
        quote {
            impl<$g> Clone for $ty where $w {
                effect E = $e0 + $e1 + $e2;

                fn clone(&self) -> (c: Self) with Self::E
                    ensures c == *self
                {
                    $body
                }
            }
        }
    } else {
        let eff_slice = eff_terms.as_slice();
        quote {
            impl<$g> Clone for $ty where $w {
                effect E = $eff_slice;

                fn clone(&self) -> (c: Self) with Self::E
                    ensures c == *self
                {
                    $body
                }
            }
        }
    };
    Result::Ok(items)
}

// ---- Private Worker-Backed Reflection Helpers -------------------------------------------------------

/// Builds a deterministic binder identifier `<prefix>_<idx>` within the active hygiene scope.
fn indexed_ident(prefix: &str, idx: usize) -> (s: String) with Alloc
    ensures !s.as_str().is_empty()
{
    let mut s = String::from_str(prefix);
    let _ = s.write_char('_');
    let _ = Display::fmt(&idx, &mut s);
    s
}

/// Returns `true` when `fty` is a primitive pure-`Copy` scalar whose `Clone::E` and `Drop` rows are
/// both empty `()`.
fn is_pure_prim_ty(fty: QuotedType) -> bool {
    fty == quote type(())
        || fty == quote type(bool)
        || fty == quote type(char)
        || fty == quote type(u8)
        || fty == quote type(u16)
        || fty == quote type(u32)
        || fty == quote type(u64)
        || fty == quote type(usize)
        || fty == quote type(i8)
        || fty == quote type(i16)
        || fty == quote type(i32)
        || fty == quote type(i64)
        || fty == quote type(isize)
}

/// Appends `ty` to `out` if an equal `QuotedType` is not already present.
fn push_unique_ty(out: &mut Vec<QuotedType>, ty: QuotedType) with Alloc {
    for i in 0usize..out.len() {
        if out[i] == ty {
            return;
        }
    }
    out.push(ty);
}

/// Collects deduplicated `<F as Clone>::E` and partial-unwind `<F>::Drop` effect terms for `fields`.
fn collect_fields_clone_effects(
    fields: &[FieldInfo],
    out: &mut Vec<QuotedType>,
) with Steps + Alloc {
    let mut has_impure: bool = false;
    let mut last_impure: usize = 0usize;
    for i in 0usize..fields.len() {
        Steps::tick(1u64);
        if !fields[i].is_ghost() && !is_pure_prim_ty(fields[i].ty()) {
            has_impure = true;
            last_impure = i;
        }
    }
    if !has_impure {
        return;
    }
    for i in 0usize..fields.len() {
        Steps::tick(1u64);
        if !fields[i].is_ghost() && !is_pure_prim_ty(fields[i].ty()) {
            let fty = fields[i].ty();
            push_unique_ty(out, quote type(<$fty as Clone>::E));
            if i < last_impure {
                push_unique_ty(out, quote type(<$fty>::Drop));
            }
        }
    }
}

/// Computes the composed `Clone::E` effect terms (joining field `Clone::E` rows and earlier-field
/// `Drop` rows when multiple fields clone), returning an empty vector when the resulting row is `()`.
fn compute_clone_effect_row(d: &DeclInfo) -> (row: Vec<QuotedType>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<QuotedType> = Vec::new();
    match d.shape() {
        Shape::Struct(fields) => {
            collect_fields_clone_effects(fields, &mut out);
        }
        Shape::Enum(variants) => {
            for i in 0usize..variants.len() {
                Steps::tick(1u64);
                collect_fields_clone_effects(variants[i].fields(), &mut out);
            }
        }
        _ => {}
    }
    out
}

/// Assembles a struct or tuple-struct constructor expression from per-field clone expressions.
fn build_struct_clone_expr(
    d: &DeclInfo,
    fields: &[FieldInfo],
    field_exprs: &[QuotedExpr],
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    requires fields.len() == field_exprs.len()
    ensures e == e
{
    let _ = d;
    if fields.len() == 0usize {
        return quote expr(Self {});
    }
    if fields[0usize].name().is_none() {
        return quote expr(Self($field_exprs));
    }
    let mut inits: Vec<(QuotedMember, QuotedExpr)> = Vec::new();
    for i in 0usize..fields.len()
        invariant inits.len() == i
    {
        Steps::tick(1u64);
        let m = fields[i].member();
        inits.push((m, field_exprs[i]));
    }
    quote expr(Self { $inits })
}

/// Builds `(match_pat, clone_ctor_expr)` for enum variant `v`, cloning every non-ghost payload.
fn variant_clone_arm(
    d: &DeclInfo,
    v: &VariantInfo,
) -> (arm: (QuotedPat, QuotedExpr)) with Steps + Alloc + div + trap
    ensures arm.0 == arm.0
{
    let _ = d;
    let vname = v.name();
    let fs = v.fields();
    if fs.len() == 0usize {
        return (quote pat(Self::$vname), quote expr(Self::$vname));
    }
    if fs[0usize].name().is_none() {
        let mut pats: Vec<QuotedPat> = Vec::new();
        let mut exprs: Vec<QuotedExpr> = Vec::new();
        for i in 0usize..fs.len()
            invariant pats.len() == i && exprs.len() == i
        {
            Steps::tick(1u64);
            let id_s = indexed_ident("v", i);
            let id = id_s.as_str();
            if fs[i].is_ghost() {
                pats.push(quote pat(ghost $id));
                exprs.push(quote expr($id));
            } else {
                pats.push(quote pat($id));
                exprs.push(quote expr($id.clone()));
            }
        }
        return (quote pat(Self::$vname($pats)), quote expr(Self::$vname($exprs)));
    }
    let mut fpats: Vec<(QuotedMember, QuotedPat)> = Vec::new();
    let mut inits: Vec<(QuotedMember, QuotedExpr)> = Vec::new();
    for i in 0usize..fs.len()
        invariant fpats.len() == i && inits.len() == i
    {
        Steps::tick(1u64);
        let m = fs[i].member();
        let id_s = indexed_ident("v", i);
        let id = id_s.as_str();
        if fs[i].is_ghost() {
            fpats.push((m, quote pat(ghost $id)));
            inits.push((m, quote expr($id)));
        } else {
            fpats.push((m, quote pat($id)));
            inits.push((m, quote expr($id.clone())));
        }
    }
    (
        quote pat(Self::$vname { $fpats }),
        quote expr(Self::$vname { $inits }),
    )
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `#[derive(Clone)]` never accepts a `linear` declaration.
pub law clone_rejects_linear(d: &DeclInfo)
    requires d.is_linear()
    ensures !clone_shape_supported(d)
    by crush([clone_shape_supported]);

/// `#[derive(Clone)]` never accepts an `effect` declaration (`Shape::Effect`).
pub law clone_rejects_effect(d: &DeclInfo)
    requires match d.shape() { Shape::Effect(_) => true, _ => false }
    ensures !clone_shape_supported(d)
    by crush([clone_shape_supported]);
