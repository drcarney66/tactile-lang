//! `#[kernel("C")]` bindings of the root crate against a proof base: the base must declare
//! `C`, with a type definitionally equal to the Lean reading of the Tactile signature
//! (`fn(xs: &[u32]) -> u64` is `List UInt32 -> UInt64`). Declarations of the base are only
//! read here; the kernels check the base with the unit. Bindings are those of ghost functions,
//! in any file of the crate, in `impl` blocks too. A spec declared in a trait or a function body
//! cannot be bound and is refused by name; other `#[kernel]` items (types, laws) are not checked.

use crate::kernel_cert::hir_kernel_bindings;
use crate::prove_synth::{KernelFnBinding, name_to_string};
use compiler::elab::core_build::fun_id_for_hir_item;
use compiler::elab::kernel_contract::{item_path, lean_name_is_valid};
use compiler::front::hir::{HirArena, HirItemId, HirItemKind, HirTyId, HirType, IntKind};
use kernel::expr::{ConstantInfo, ExprNode, NAME_ANON, ParsedDecl, parse_ndjson_stream};
use kernel::level::LVL_ZERO;
use kernel::tc::KernelEnv;
use lang::int::{u8, u32, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;

/// The name id of the dotted name `s`.
fn dotted_name(env: &mut KernelEnv, s: &str) -> u32 with Alloc {
    let bs = s.as_bytes();
    let mut name = NAME_ANON;
    let mut start: usize = 0usize;
    for i in 0usize..(bs.len() + 1usize) {
        if i < bs.len() && bs[i] != b'.' { continue; }
        let mut part: Vec<u8> = Vec::with_capacity(i - start);
        part.extend_from_slice(bs.sub_slice(start, i));
        if let Result::Ok(p) = String::from_utf8(part) {
            name = env.names.mk_str(name, p.as_str());
        }
        start = i + 1usize;
    }
    name
}

fn lean_const(env: &mut KernelEnv, name: &str) -> u32 with Alloc {
    let n = env.names.mk_path1(name);
    env.exprs.mk_const(&env.lvls, n, Vec::new())
}

fn lean_list(env: &mut KernelEnv, elem: &str) -> u32 with Alloc {
    let n = env.names.mk_path1("List");
    let mut us: Vec<u32> = Vec::with_capacity(1usize);
    us.push(LVL_ZERO);
    let list = env.exprs.mk_const(&env.lvls, n, us);
    let e = lean_const(env, elem);
    env.exprs.mk_app(list, e)
}

/// The Lean type of the Tactile type `t` of a binding, for the types a binding may use.
/// A slice is read from either spelling a collector writes (`&[u32]`, `List UInt32`).
fn lean_type(env: &mut KernelEnv, t: &str) -> Option<u32> with Alloc {
    if t == "u8" { return Option::Some(lean_const(env, "UInt8")); }
    if t == "u16" { return Option::Some(lean_const(env, "UInt16")); }
    if t == "u32" { return Option::Some(lean_const(env, "UInt32")); }
    if t == "u64" { return Option::Some(lean_const(env, "UInt64")); }
    if t == "i32" { return Option::Some(lean_const(env, "Int32")); }
    if t == "i64" || t == "isize" { return Option::Some(lean_const(env, "Int64")); }
    if t == "usize" || t == "Nat" { return Option::Some(lean_const(env, "Nat")); }
    if t == "bool" { return Option::Some(lean_const(env, "Bool")); }
    if t == "()" { return Option::Some(lean_const(env, "Unit")); }
    if t == "&[u8]" || t == "List UInt8" { return Option::Some(lean_list(env, "UInt8")); }
    if t == "&[u32]" || t == "List UInt32" { return Option::Some(lean_list(env, "UInt32")); }
    if t == "&[u64]" || t == "List UInt64" { return Option::Some(lean_list(env, "UInt64")); }
    Option::None
}

/// The Lean type of a bound function: its parameters, then its result.
fn signature(env: &mut KernelEnv, b: &KernelFnBinding) -> Option<u32> with Alloc {
    let Option::Some(mut ty) = lean_type(env, b.ret_ty.as_str()) else { return Option::None; };
    let mut i = b.param_tys.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        let Option::Some(dom) = lean_type(env, b.param_tys[i].as_str()) else { return Option::None; };
        ty = env.exprs.mk_forall(NAME_ANON, dom, ty, 0u8);
    }
    Option::Some(ty)
}

/// Writes the constants, applications and arrows a binding type is made of.
fn show(env: &KernelEnv, e: u32, atom: bool, out: &mut String) with Alloc + div {
    match &env.exprs.nodes[e as usize] {
        ExprNode::Const(n, _) => out.push_str(env.names.format_name(*n).as_str()),
        ExprNode::App(f, a) => {
            if atom { out.push_str("("); }
            show(env, *f, false, out);
            out.push_str(" ");
            show(env, *a, true, out);
            if atom { out.push_str(")"); }
        }
        ExprNode::ForallE(_, d, b, _) => {
            if atom { out.push_str("("); }
            let arrow = match &env.exprs.nodes[*d as usize] {
                ExprNode::ForallE(_, _, _, _) => true,
                _ => false,
            };
            show(env, *d, arrow, out);
            out.push_str(" -> ");
            show(env, *b, false, out);
            if atom { out.push_str(")"); }
        }
        _ => out.push_str("_"),
    }
}

/// Makes the constants of the base known, so that types can be compared.
fn declare(env: &mut KernelEnv, d: ParsedDecl) with Alloc + div {
    match d {
        ParsedDecl::AxiomD(v) => { let n = v.name; let _ = env.decls.insert(n, ConstantInfo::Axiom(v)); }
        ParsedDecl::DefnD(v) => { let n = v.name; let _ = env.decls.insert(n, ConstantInfo::Defn(v)); }
        ParsedDecl::ThmD(v) => { let n = v.name; let _ = env.decls.insert(n, ConstantInfo::Thm(v)); }
        ParsedDecl::OpaqueD(v) => { let n = v.name; let _ = env.decls.insert(n, ConstantInfo::Opaque(v)); }
        ParsedDecl::QuotD(v) => { let n = v.name; let _ = env.decls.insert(n, ConstantInfo::Quot(v)); }
        ParsedDecl::InductBlock(mut types, mut ctors, mut recs) => {
            while let Option::Some(v) = types.pop() {
                let n = v.name;
                let _ = env.decls.insert(n, ConstantInfo::Induct(v));
            }
            while let Option::Some(v) = ctors.pop() {
                let n = v.name;
                let _ = env.decls.insert(n, ConstantInfo::Ctor(v));
            }
            while let Option::Some(v) = recs.pop() {
                let n = v.name;
                let _ = env.decls.insert(n, ConstantInfo::Rec(v));
            }
        }
    }
}

fn binding_error(code: &str, fn_name: &str, constant: &str, rest: &str) -> String with Alloc {
    let mut s = String::from_str("error[");
    s.push_str(code);
    s.push_str("]: `");
    s.push_str(fn_name);
    s.push_str("` is bound to `");
    s.push_str(constant);
    s.push_str("`, ");
    s.push_str(rest);
    s
}

fn check_binding(env: &mut KernelEnv, b: &KernelFnBinding) -> Result<(), String> with Alloc + div {
    let fn_name = b.tl_name.as_str();
    let constant = b.lean_name.as_str();
    let name = dotted_name(env, constant);
    let declared = match env.decls.get(&name) {
        Option::Some(ci) => ci.ty(),
        Option::None => {
            return Result::Err(binding_error("kernel-binding-unknown", fn_name, constant, "which the base does not declare"));
        }
    };
    let Option::Some(expected) = signature(env, b) else {
        return Result::Err(binding_error("kernel-binding-unsupported", fn_name, constant, "but its signature has no Lean reading"));
    };
    let same = match env.is_def_eq(expected, declared) {
        Result::Ok(eq) => eq,
        Result::Err(_) => false,
    };
    if same { return Result::Ok(()); }
    let mut rest = String::from_str("whose type in the base is `");
    show(env, declared, false, &mut rest);
    rest.push_str("`, but the signature reads `");
    show(env, expected, false, &mut rest);
    rest.push_str("`");
    Result::Err(binding_error("kernel-binding-type", fn_name, constant, rest.as_str()))
}

/// Checks every `#[kernel]` binding against the base NDJSON `base`.
pub fn check_kernel_bindings(bindings: &[KernelFnBinding], base: &[u8]) -> Result<(), String> with Alloc + div {
    if bindings.len() == 0usize { return Result::Ok(()); }
    let mut env = KernelEnv::new();
    let mut ps = parse_ndjson_stream(base, &mut env.names, &mut env.lvls, &mut env.exprs)?;
    while let Option::Some(d) = ps.decls.pop() {
        declare(&mut env, d);
    }
    for i in 0usize..bindings.len() {
        check_binding(&mut env, &bindings[i])?;
    }
    Result::Ok(())
}

/// The Lean type the Core0 functional model gives values of the source type `t` (the reading of a
/// `contract` binding): unsigned integers are `Nat`, slices, arrays and `Seq` are `List`,
/// `bool` is `Bool`, `()` is `Unit` and `Prop` is `Prop`. Signed integers and every other type
/// have none.
fn model_type(env: &mut KernelEnv, hir: &HirArena, t: HirTyId, fuel: u32) -> Option<u32> with Alloc + div decreases fuel {
    if fuel == 0u32 || (t.index() as usize) >= hir.types.len() { return Option::None; }
    let next = fuel - 1u32;
    match hir.ty(t) {
        HirType::Int(k) => match k {
            IntKind::U8 | IntKind::U16 | IntKind::U32 | IntKind::U64 | IntKind::Usize | IntKind::Nat =>
                Option::Some(lean_const(env, "Nat")),
            _ => Option::None,
        },
        HirType::Bool => Option::Some(lean_const(env, "Bool")),
        HirType::Unit => Option::Some(lean_const(env, "Unit")),
        HirType::Prop => Option::Some(env.exprs.mk_sort(&env.lvls, LVL_ZERO)),
        HirType::Slice(el) => model_list(env, hir, *el, next),
        HirType::Array { elem, .. } => model_list(env, hir, *elem, next),
        HirType::Ref { inner, .. } => model_type(env, hir, *inner, next),
        HirType::Adt { item, args } => {
            if args.len() != 1usize || !item_is_lang_seq(hir, *item) { return Option::None; }
            model_list(env, hir, args[0usize], next)
        }
        _ => Option::None,
    }
}

/// Whether `item` is the ghost sequence `lang::seq::Seq`, which the model reads as `List`: the
/// stub of a type of another crate is named by its whole path, which no source name can spell.
fn item_is_lang_seq(hir: &HirArena, item: HirItemId) -> bool with Alloc {
    if (item.index() as usize) >= hir.items.len() { return false; }
    let name = name_to_string(&hir.items[item.index() as usize].name);
    name.as_str() == "lang::seq::Seq" || item_path(hir, item).as_str() == "lang::seq::Seq"
}

fn model_list(env: &mut KernelEnv, hir: &HirArena, elem: HirTyId, fuel: u32) -> Option<u32> with Alloc + div decreases fuel {
    if fuel == 0u32 { return Option::None; }
    let Option::Some(e) = model_type(env, hir, elem, fuel - 1u32) else { return Option::None; };
    let n = env.names.mk_path1("List");
    let mut us: Vec<u32> = Vec::with_capacity(1usize);
    us.push(LVL_ZERO);
    let list = env.exprs.mk_const(&env.lvls, n, us);
    Option::Some(env.exprs.mk_app(list, e))
}

/// The model reading of the signature of the bodiless `ghost fn` `id`.
fn model_signature(env: &mut KernelEnv, hir: &HirArena, id: HirItemId) -> Option<u32> with Alloc + div {
    if (id.index() as usize) >= hir.items.len() { return Option::None; }
    let HirItemKind::Fn { params, ret_parts, ret_ty, .. } = &hir.items[id.index() as usize].kind else {
        return Option::None;
    };
    if ret_parts.len() > 1usize { return Option::None; }
    let rt = if ret_parts.len() == 1usize { ret_parts[0usize].ty } else { *ret_ty };
    let Option::Some(mut ty) = model_type(env, hir, rt, 16u32) else { return Option::None; };
    let mut i = params.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        let lid = params[i];
        if (lid.index() as usize) >= hir.locals.len() { return Option::None; }
        let Option::Some(dom) = model_type(env, hir, hir.local(lid).ty, 16u32) else { return Option::None; };
        ty = env.exprs.mk_forall(NAME_ANON, dom, ty, 0u8);
    }
    Option::Some(ty)
}

/// Checks every `contract` binding: a Lean identifier the base declares at the model reading of
/// the signature. Contracts then mean that constant, so a kernel checks them against it. This
/// holds for every base, the pinned Init base included.
pub fn check_contract_items(hir: &HirArena, base_bytes: Option<&[u8]>) -> Result<(), String> with Alloc + div {
    if hir.lean_items.len() == 0usize { return Result::Ok(()); }
    let Option::Some(base) = base_bytes else {
        let id = hir.lean_items[0usize].0;
        let constant = hir.lean_items[0usize].1.as_str();
        return Result::Err(binding_error("kernel-binding-unknown", item_path(hir, id).as_str(), constant, "but there is no proof base to declare it (--base)"));
    };
    let mut env = KernelEnv::new();
    let mut ps = parse_ndjson_stream(base, &mut env.names, &mut env.lvls, &mut env.exprs)?;
    while let Option::Some(d) = ps.decls.pop() {
        declare(&mut env, d);
    }
    for i in 0usize..hir.lean_items.len() {
        let id = hir.lean_items[i].0;
        let constant = hir.lean_items[i].1.as_str();
        let fn_name = item_path(hir, id);
        if !lean_name_is_valid(constant) {
            return Result::Err(binding_error("kernel-binding-unsupported", fn_name.as_str(), constant, "which is not a Lean identifier"));
        }
        let name = dotted_name(&mut env, constant);
        let declared = match env.decls.get(&name) {
            Option::Some(ci) => ci.ty(),
            Option::None => {
                return Result::Err(binding_error("kernel-binding-unknown", fn_name.as_str(), constant, "which the base does not declare"));
            }
        };
        let Option::Some(expected) = model_signature(&mut env, hir, id) else {
            return Result::Err(binding_error("kernel-binding-unsupported", fn_name.as_str(), constant, "but its signature has no model reading"));
        };
        let same = match env.is_def_eq(expected, declared) {
            Result::Ok(eq) => eq,
            Result::Err(_) => false,
        };
        if !same {
            let mut rest = String::from_str("whose type in the base is `");
            show(&env, declared, false, &mut rest);
            rest.push_str("`, but the model reading of the signature is `");
            show(&env, expected, false, &mut rest);
            rest.push_str("`");
            return Result::Err(binding_error("kernel-binding-type", fn_name.as_str(), constant, rest.as_str()));
        }
    }
    Result::Ok(())
}

/// `check_kernel_bindings` for every bound `#[kernel]` spec of the root crate. Those that cannot
/// be bound, and those whose signature `hir_kernel_bindings` cannot state, are refused by name.
/// (An attribute without a name binds nothing.)
pub fn check_hir_bindings(hir: &HirArena, base: &[u8]) -> Result<(), String> with Alloc + div {
    for i in 0usize..hir.unbound_kernel_specs.len() {
        let name = hir.unbound_kernel_specs[i].0.as_str();
        let lean = hir.unbound_kernel_specs[i].1.as_str();
        if lean.as_bytes().len() > 0usize {
            return Result::Err(binding_error("kernel-binding-unsupported", name, lean, "but a spec declared in a trait or a function body cannot be bound"));
        }
    }
    let bindings = hir_kernel_bindings(hir);
    for i in 0usize..hir.kernel_items.len() {
        let id = hir.kernel_items[i].0;
        let lean = hir.kernel_items[i].1.as_str();
        let raw = fun_id_for_hir_item(hir, id).raw();
        let mut read = lean.as_bytes().len() == 0usize;
        for j in 0usize..bindings.len() {
            if bindings[j].ext_raw == raw { read = true; }
        }
        if !read {
            return Result::Err(binding_error("kernel-binding-unsupported", item_path(hir, id).as_str(), lean, "but its signature has no Lean reading"));
        }
    }
    check_kernel_bindings(bindings.as_slice(), base)
}
