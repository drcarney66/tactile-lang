//! Item-comptime `#[deriver(Eq)]` implementation (`derive/eq.tl`).
//!
//! Generates structural `lang::cmp::Eq` implementations (`Eq::eq` plus `law eq_spec`) for `struct`
//! and `enum` declarations with zero ghost fields.
//!
//! Matches the normative the syntax rules structure: field `.member()` splices (`self.$m ==
//! other.$m`), `VariantInfo::eq_pats()` match-arm list splices (`match (self, other) { $arms }`),
//! and generic / `where` list splices (`impl<$g> Eq for $ty where $w`).

use crate::copy::deriver;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::int::{u64, usize};
use lang::reflect::{DeclInfo, FieldInfo, Items, MetaErr, QuotedArm, Shape, VariantInfo};
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::effect::Steps;

/// Ghost predicate holding when every field in `fields` is executable (non-`ghost`).
pub open(pub) ghost fn all_exec_fields(fields: &[FieldInfo]) -> bool {
    forall i in 0usize..fields.len() { !fields[i].is_ghost() }
}

/// Ghost predicate holding when every variant in `variants` has exclusively executable fields.
pub open(pub) ghost fn all_exec_variants(variants: &[VariantInfo]) -> bool {
    forall i in 0usize..variants.len() { all_exec_fields(variants[i].fields()) }
}

/// Ghost predicate characterizing declarations eligible for `#[derive(Eq)]`: `struct` and `enum`
/// declarations whose fields are all executable so structural `eq` decides kernel equality.
pub open(pub) ghost fn eq_shape_supported(d: &DeclInfo) -> bool {
    match d.shape() {
        Shape::Struct(fields) => all_exec_fields(fields),
        Shape::Enum(variants) => all_exec_variants(variants),
        _ => false,
    }
}

/// Checks at comptime whether `fields` contains zero `ghost` fields.
fn check_exec_fields(fields: &[FieldInfo]) -> (ok: bool) with Steps
    ensures ok <==> all_exec_fields(fields)
{
    let mut i: usize = 0usize;
    while i < fields.len()
        invariant i <= fields.len()
        invariant forall j in 0usize..i { !fields[j].is_ghost() }
        decreases fields.len() - i
    {
        Steps::tick(1u64);
        if fields[i].is_ghost() {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Derives structural `lang::cmp::Eq` (`Eq::eq` and `law eq_spec`) for a `struct` or `enum`.
///
/// Refuses types carrying `ghost` fields (whose exec comparison cannot observe erased ghost state
/// to prove `eq_spec`) as well as non-data items (`Shape::Effect`, traits, functions, laws,
/// modules).
#[deriver(Eq)]
pub fn derive_eq(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => eq_shape_supported(d) && items.len() >= 1,
        Result::Err(_) => true,
    }
{
    let body = match d.shape() {
        Shape::Struct(fields) => {
            if !check_exec_fields(fields) {
                return Result::Err(MetaErr::at_path(
                    d.path(),
                    "cannot derive `Eq` on a `struct` with `ghost` fields; implement `Eq` by hand",
                ));
            }
            let mut e = quote expr(true);
            for i in 0usize..fields.len() {
                Steps::tick(1u64);
                let m = fields[i].member();
                e = quote expr($e && self.$m == other.$m);
            }
            e
        }
        Shape::Enum(variants) => {
            let mut arms: Vec<QuotedArm> = Vec::new();
            let mut i: usize = 0usize;
            while i < variants.len()
                invariant i <= variants.len()
                invariant forall j in 0usize..i { all_exec_fields(variants[j].fields()) }
                decreases variants.len() - i
            {
                Steps::tick(1u64);
                let v = &variants[i];
                if !check_exec_fields(v.fields()) {
                    return Result::Err(MetaErr::at_path(
                        d.path(),
                        "cannot derive `Eq` on an `enum` variant with `ghost` fields; implement `Eq` by hand",
                    ));
                }
                let (p, q, same) = v.eq_pats();
                arms.push(quote arm(($p, $q) => $same));
                i += 1usize;
            }
            arms.push(quote arm(_ => false));
            quote expr(match (self, other) { $arms })
        }
        Shape::Effect(_) => return Result::Err(MetaErr::unsupported(d, "Eq")),
        _ => return Result::Err(MetaErr::unsupported(d, "Eq")),
    };
    let g = d.generics();
    let ty = d.self_ty();
    let w = d.where_bounded(quote type(Eq));
    let items = quote {
        impl<$g> Eq for $ty where $w {
            open fn eq(&self, other: &Self) -> (eq: bool)
                ensures eq <==> (*self == *other)
            {
                $body
            }
            law eq_spec(a, b) by crush([Self::eq]);
        }
    };
    Result::Ok(items)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `#[derive(Eq)]` never accepts an `effect` declaration (`Shape::Effect`).
pub law eq_rejects_effect(d: &DeclInfo)
    requires match d.shape() { Shape::Effect(_) => true, _ => false }
    ensures !eq_shape_supported(d)
    by crush([eq_shape_supported]);

/// A `struct` containing any `ghost` field fails `eq_shape_supported`.
pub law eq_rejects_struct_ghost_field(d: &DeclInfo, fields: &[FieldInfo], idx: usize)
    requires d.shape() == Shape::Struct(fields) && idx < fields.len() && fields[idx].is_ghost()
    ensures !eq_shape_supported(d)
    by crush([eq_shape_supported, all_exec_fields]);
