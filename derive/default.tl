//! Item-comptime `#[deriver(Default)]` implementation (`derive/default.tl`).
//!
//! Generates pure `std::default::Default` implementations (`fn default() -> Self` with empty
//! effect row) for non-linear `struct` declarations.
//!
//! Constructs each field using `<$fty as Default>::default()` so generic and tuple fields resolve
//! unambiguously. Refuses `linear` types, `enum` declarations (which have no implicit default
//! variant), and non-data items (`Shape::Effect`, traits, functions, laws, modules).

use crate::copy::deriver;
use lang::bool::bool;
use lang::int::{u64, usize};
use lang::reflect::{DeclInfo, FieldInfo, Items, MetaErr, QuotedExpr, QuotedMember, Shape};
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::default::Default;
use std::effect::Steps;

/// Ghost predicate characterizing declarations eligible for `#[derive(Default)]`: non-linear
/// `struct` declarations only.
pub open(pub) ghost fn default_shape_supported(d: &DeclInfo) -> bool {
    !d.is_linear() && match d.shape() {
        Shape::Struct(_) => true,
        _ => false,
    }
}

/// Derives pure `std::default::Default` for a non-linear `struct`.
///
/// Emits `<$fty as Default>::default()` for each field in declaration order and splices the
/// generic parameters and `where` predicates (`impl<$g> Default for $ty where $w`). Refuses
/// `linear` structs, `enum` declarations, and `Shape::Effect` / non-data items.
#[deriver(Default)]
pub fn derive_default(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => default_shape_supported(d) && items.len() >= 1,
        Result::Err(_) => true,
    }
{
    if d.is_linear() {
        return Result::Err(MetaErr::at_path(
            d.path(),
            "cannot derive `Default` for a `linear` type",
        ));
    }
    let body = match d.shape() {
        Shape::Struct(fields) => {
            let mut field_inits: Vec<QuotedExpr> = Vec::new();
            for i in 0usize..fields.len()
                invariant field_inits.len() == i
            {
                Steps::tick(1u64);
                let f = &fields[i];
                let fty = f.ty();
                field_inits.push(quote expr(<$fty as Default>::default()));
            }
            build_struct_default_expr(d, fields, field_inits.as_slice())
        }
        Shape::Enum(_) => {
            return Result::Err(MetaErr::at_path(
                d.path(),
                "cannot derive `Default` for an `enum` (no implicit default variant); implement `Default` by hand",
            ));
        }
        Shape::Effect(_) => return Result::Err(MetaErr::unsupported(d, "Default")),
        _ => return Result::Err(MetaErr::unsupported(d, "Default")),
    };
    let g = d.generics();
    let ty = d.self_ty();
    let w = d.where_bounded(quote type(Default));
    let items = quote {
        impl<$g> Default for $ty where $w {
            open fn default() -> Self {
                $body
            }
        }
    };
    Result::Ok(items)
}

// ---- Private Worker-Backed Reflection Helpers -------------------------------------------------------

/// Assembles a struct or tuple-struct literal expression from per-field default expressions.
fn build_struct_default_expr(
    d: &DeclInfo,
    fields: &[FieldInfo],
    field_inits: &[QuotedExpr],
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    requires fields.len() == field_inits.len()
    ensures e == e
{
    let _ = d;
    if fields.len() == 0usize {
        return quote expr(Self {});
    }
    if fields[0usize].name().is_none() {
        return quote expr(Self($field_inits));
    }
    let mut inits: Vec<(QuotedMember, QuotedExpr)> = Vec::new();
    for i in 0usize..fields.len()
        invariant inits.len() == i
    {
        Steps::tick(1u64);
        let m = fields[i].member();
        inits.push((m, field_inits[i]));
    }
    quote expr(Self { $inits })
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `#[derive(Default)]` never accepts a `linear` declaration.
pub law default_rejects_linear(d: &DeclInfo)
    requires d.is_linear()
    ensures !default_shape_supported(d)
    by crush([default_shape_supported]);

/// `#[derive(Default)]` never accepts an `enum` declaration.
pub law default_rejects_enum(d: &DeclInfo)
    requires match d.shape() { Shape::Enum(_) => true, _ => false }
    ensures !default_shape_supported(d)
    by crush([default_shape_supported]);

/// `#[derive(Default)]` never accepts an `effect` declaration (`Shape::Effect`).
pub law default_rejects_effect(d: &DeclInfo)
    requires match d.shape() { Shape::Effect(_) => true, _ => false }
    ensures !default_shape_supported(d)
    by crush([default_shape_supported]);
