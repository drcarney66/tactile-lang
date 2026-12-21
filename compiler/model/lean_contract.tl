//! The model side of `#[kernel("NAME", contract)]` bindings (`compiler/model/lean_contract.tl`).
//!
//! A contract that names such an item means the Lean constant `NAME` itself: the obligation is
//! proved by contracts and checked by a kernel against the proof base that declares `NAME` (the
//! binding's type is checked there, `driver/kernel_bind`). Nothing is left to a certificate.
//!
//! - a bodiless `ghost fn` denotes `NAME`;
//! - a bodiless `law` is a theorem of the base: its proof is `NAME` applied to the law's binders,
//!   so a kernel accepts it only if the law states what `NAME` proves.

use compiler::front::parse::{AstArena, Item};
use compiler::front::spec_src::contract_binding;
use crate::spec_elab::SpecElabCtx;
use lang::int::{u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use term::arena::{FVarId, TermId};
use term::build::Build;
use term::names::NameId;

/// `const NAME` for the dotted Lean name `dotted`, with no universe levels.
pub fn lean_const(ctx: &mut SpecElabCtx, dotted: &str) -> TermId with Alloc + div {
    let bs = dotted.as_bytes();
    let mut name = NameId::ANONYMOUS;
    let mut start: usize = 0usize;
    for i in 0usize..(bs.len() + 1usize) {
        if i < bs.len() && bs[i] != b'.' { continue; }
        let mut part: Vec<u8> = Vec::with_capacity(i - start);
        part.extend_from_slice(bs.sub_slice(start, i));
        if let Result::Ok(p) = String::from_utf8(part) {
            name = ctx.arena.intern_name_str(name, p.as_str());
        }
        start = i + 1usize;
    }
    ctx.arena.const_term(name, &[])
}

/// What a `#[kernel]` ghost fn stands for: under `contract` the base constant itself, else a
/// fresh variable (the flag says which).
pub fn contract_fvar(ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, it: &Item) -> (FVarId, TermId, bool) with Alloc + div {
    let (fv, ft) = ctx.fresh_fvar();
    match contract_binding(srcs, ast, it) {
        Option::Some(n) => (fv, lean_const(ctx, n.as_str()), true),
        Option::None => (fv, ft, false),
    }
}

/// The proof of a bodiless, non-generic `contract` law: `NAME` applied to the law's parameters,
/// then its hypotheses. `None` for any other law.
pub fn imported_law(
    ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, it: &Item, generics: usize,
    params: &[(String, NameId, FVarId, TermId, TermId)], reqs: &[(FVarId, TermId, TermId)],
) -> Option<TermId> with Alloc + div {
    if generics != 0usize { return Option::None; }
    let Option::Some(name) = contract_binding(srcs, ast, it) else { return Option::None; };
    let mut cur = lean_const(ctx, name.as_str());
    for i in 0usize..params.len() {
        cur = ctx.arena.app(cur, params[i].3);
    }
    for i in 0usize..reqs.len() {
        cur = ctx.arena.app(cur, reqs[i].1);
    }
    Option::Some(cur)
}
