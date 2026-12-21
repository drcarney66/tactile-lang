//! Ranges of the machine values inside compound types (`compiler/model/spec_range.tl`).
//!
//! The model erases widths: a `u8` is a `Nat`, a `(u8, u8)` a `Prod Nat Nat`. A value a proof
//! introduces (a `forall` or `exists` binder, a rule's variable) ranges over the values of its type
//! only, so that range is stated as a proposition over the model value, componentwise through
//! tuples, structs, enums, `Option`, sequences, arrays and slices. Without it `exists p: (u8, u8)
//! { p.0 > 300 }` would be provable, and the premise `forall p: (u8, u8) { p.0 < 256 }` false.
//!
//! The written type (AST or HIR) gives a `Shape`, which has the widths; the model type says how the
//! value is built. Where no proposition states the range (a function, map or set into or over a
//! machine type, an array of unknown length, a mutual or nested inductive holding machine
//! integers), the binder is refused.

use compiler::front::hir::{ARRAY_LEN_UNKNOWN, HirArena, HirGenericKind, HirItemId, HirItemKind, HirTyId, HirType, IntKind};
use compiler::front::lower_hir::record_field_order;
use compiler::front::parse::{AstArena, FieldDeclAst, GenericArgAst, GenericParamAst, ItemKind, StructBodyAst, TypeId, TypeKind, TypePathAst};
use compiler::front::spec_src::{SrcIndex, SrcTy, literal_len, machine_int, span_to_string, str_eq, type_path_last};
use compiler::model::core_safety::{classify_ext_enum_shape, hir_item_has_prim_attr, hir_name_to_string, last_path_seg};
use compiler::model::spec_ast::AstCrateState;
use compiler::model::spec_elab::{ProofState, SpecDecl, SpecElabCtx, SpecElabErr};
use compiler::model::spec_ob::word_range;
use export::ndjson::DefHints;
use lang::bool::bool;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::Id;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use term::arena::{BinderInfo, FVarId, TermId, TermNode};
use term::debruijn::instantiate1;
use term::names::NameId;

/// What a sequence type says about its length: nothing, at most `len`, or exactly `len`.
const LEN_ANY: u32 = 0u32;
const LEN_MAX: u32 = 1u32;
const LEN_EXACT: u32 = 2u32;
const USIZE_MAX: u64 = 0xffff_ffff_ffff_ffffu64;

/// What the values of a type must satisfy beyond their model type.
pub(crate) enum Shape {
    Free,
    Word(u32, bool),
    /// A `char` the model keeps as its code point.
    Char,
    Tup(Vec<usize>),
    Opt(usize),
    /// Elements, and the length the type states.
    List(usize, u64, u32),
    /// A struct or enum: an index into `Shapes::datas`.
    Data(usize),
    /// A function, map or set over these: statable only when none holds a machine value.
    Func(Vec<usize>),
}

impl Drop for Shape {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            Shape::Tup(parts) => { let _ = parts; }
            Shape::Func(parts) => { let _ = parts; }
            _ => {}
        }
    }
}

struct ShapeData {
    /// An HIR item, else a declaration of the source index.
    hir: bool,
    key: usize,
    args: Vec<usize>,
    /// The fields of each constructor, in the model's order.
    ctors: Vec<Vec<usize>>,
}

impl Drop for ShapeData {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ShapeData { hir: _, key: _, args, ctors } = self;
        let _ = (args, ctors);
    }
}

/// Shapes by index; index 0 is `Free`.
pub(crate) struct Shapes {
    nodes: Vec<Shape>,
    datas: Vec<ShapeData>,
    /// The `Data` node of each entry of `datas`.
    data_nodes: Vec<usize>,
}

impl Drop for Shapes {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Shapes { nodes, datas, data_nodes } = self;
        let _ = (nodes, datas, data_nodes);
    }
}

fn why(msg: &str) -> String with Alloc {
    String::from_str(msg)
}

/// The type arguments written on the last segment of `path`.
fn type_args(path: &TypePathAst) -> Vec<TypeId> with Alloc {
    let mut out = Vec::<TypeId>::new();
    if path.segs.is_empty() {
        return out;
    }
    if let Option::Some(args) = &path.segs[path.segs.len() - 1usize].args {
        for i in 0usize..args.len() {
            if let GenericArgAst::TypeOrRow(ts, _) = &args[i] {
                if ts.len() == 1usize {
                    out.push(ts[0usize]);
                }
            }
        }
    }
    out
}

fn int_width(k: IntKind) -> Option<(u32, bool)> {
    match k {
        IntKind::U8 => Option::Some((8u32, false)),
        IntKind::U16 => Option::Some((16u32, false)),
        IntKind::U32 => Option::Some((32u32, false)),
        IntKind::U64 | IntKind::Usize => Option::Some((64u32, false)),
        IntKind::I8 => Option::Some((8u32, true)),
        IntKind::I16 => Option::Some((16u32, true)),
        IntKind::I32 => Option::Some((32u32, true)),
        IntKind::I64 | IntKind::Isize => Option::Some((64u32, true)),
        IntKind::Nat | IntKind::Int => Option::None,
    }
}

impl Shapes {
    pub(crate) fn new() -> Shapes with Alloc {
        let mut nodes = Vec::<Shape>::new();
        nodes.push(Shape::Free);
        Shapes { nodes, datas: Vec::new(), data_nodes: Vec::new() }
    }

    fn add(&mut self, s: Shape) -> usize with Alloc {
        let id = self.nodes.len();
        self.nodes.push(s);
        id
    }

    fn same(&self, a: usize, b: usize, fuel: u32) -> bool with div
        decreases fuel
    {
        if a == b { return true; }
        if fuel == 0u32 { return false; }
        match &self.nodes[a] {
            Shape::Free => if let Shape::Free = &self.nodes[b] { true } else { false },
            Shape::Char => if let Shape::Char = &self.nodes[b] { true } else { false },
            Shape::Word(w, s) => if let Shape::Word(w2, s2) = &self.nodes[b] { *w == *w2 && *s == *s2 } else { false },
            Shape::Opt(e) => if let Shape::Opt(e2) = &self.nodes[b] { self.same(*e, *e2, fuel - 1u32) } else { false },
            Shape::List(e, n, k) => if let Shape::List(e2, n2, k2) = &self.nodes[b] {
                *n == *n2 && *k == *k2 && self.same(*e, *e2, fuel - 1u32)
            } else { false },
            Shape::Tup(ps) => if let Shape::Tup(qs) = &self.nodes[b] { self.same_all(ps, qs, fuel - 1u32) } else { false },
            Shape::Func(ps) => if let Shape::Func(qs) = &self.nodes[b] { self.same_all(ps, qs, fuel - 1u32) } else { false },
            // Declarations are shared (`data`), so distinct nodes are distinct.
            Shape::Data(_) => false,
        }
    }

    fn same_all(&self, a: &Vec<usize>, b: &Vec<usize>, fuel: u32) -> bool with div
        decreases fuel
    {
        if a.len() != b.len() || fuel == 0u32 { return false; }
        for i in 0usize..a.len() {
            if !self.same(a[i], b[i], fuel - 1u32) { return false; }
        }
        true
    }

    /// The node of declaration `key` at `args`, and its index into `datas` when it is new and its
    /// constructors are still to be filled.
    fn data(&mut self, hir: bool, key: usize, args: Vec<usize>) -> (usize, Option<usize>) with Alloc + div {
        for i in 0usize..self.datas.len() {
            if self.datas[i].hir == hir && self.datas[i].key == key && self.same_all(&self.datas[i].args, &args, 32u32) {
                return (self.data_nodes[i], Option::None);
            }
        }
        let di = self.datas.len();
        let node = self.add(Shape::Data(di));
        self.datas.push(ShapeData { hir, key, args, ctors: Vec::new() });
        self.data_nodes.push(node);
        (node, Option::Some(di))
    }

    fn seq_of_ast(
        &mut self, ix: &SrcIndex, srcs: &[String], ast: &AstArena, elem: TypeId, vars: &Vec<(String, usize)>,
        len: u64, kind: u32, fuel: u32,
    ) -> Result<usize, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Result::Err(why("its type is nested too deeply")); }
        let e = self.of_ast(ix, srcs, ast, elem, vars, fuel - 1u32)?;
        Result::Ok(self.add(Shape::List(e, len, kind)))
    }

    /// The shape of the written type `tid`; `vars` gives the shapes of the type names in scope.
    pub(crate) fn of_ast(
        &mut self, ix: &SrcIndex, srcs: &[String], ast: &AstArena, tid: TypeId, vars: &Vec<(String, usize)>, fuel: u32,
    ) -> Result<usize, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Result::Err(why("its type is nested too deeply")); }
        let next = fuel - 1u32;
        match &ast.types.as_slice()[(tid).as_usize()].kind {
            // The law path's model of a raw pointer is an opaque address, which holds no value.
            TypeKind::RawPtr { .. } => Result::Ok(0usize),
            TypeKind::Ref { inner, .. } => {
                if let TypeKind::Slice(elem) = &ast.types.as_slice()[(*inner).as_usize()].kind {
                    return self.seq_of_ast(ix, srcs, ast, *elem, vars, USIZE_MAX, LEN_MAX, next);
                }
                self.of_ast(ix, srcs, ast, *inner, vars, next)
            }
            TypeKind::Slice(elem) => self.seq_of_ast(ix, srcs, ast, *elem, vars, USIZE_MAX, LEN_MAX, next),
            TypeKind::Array(elem, len) => {
                let Option::Some(n) = literal_len(ast, *len) else {
                    return Result::Err(why("its array length is not a literal"));
                };
                self.seq_of_ast(ix, srcs, ast, *elem, vars, n, LEN_EXACT, next)
            }
            TypeKind::Tuple(elems) => {
                if elems.is_empty() { return Result::Ok(0usize); }
                if elems.len() == 1usize { return self.of_ast(ix, srcs, ast, elems[0usize], vars, next); }
                let mut parts = Vec::<usize>::new();
                for i in 0usize..elems.len() {
                    parts.push(self.of_ast(ix, srcs, ast, elems[i], vars, next)?);
                }
                Result::Ok(self.add(Shape::Tup(parts)))
            }
            TypeKind::GhostFn { params, ret } => {
                let mut parts = Vec::<usize>::new();
                for i in 0usize..params.len() {
                    parts.push(self.of_ast(ix, srcs, ast, params[i], vars, next)?);
                }
                parts.push(self.of_ast(ix, srcs, ast, *ret, vars, next)?);
                Result::Ok(self.add(Shape::Func(parts)))
            }
            TypeKind::Path { path, .. } => {
                // The order `lower_type` resolves a name in.
                let last = type_path_last(srcs, path);
                let s = last.as_str();
                for i in 0usize..vars.len() {
                    if str_eq(vars[i].0.as_str(), s) { return Result::Ok(vars[i].1); }
                }
                if let Option::Some((w, signed)) = machine_int(s) {
                    return Result::Ok(self.add(Shape::Word(w, signed)));
                }
                if str_eq(s, "Nat") || str_eq(s, "Int") || str_eq(s, "bool") || str_eq(s, "Prop")
                    || str_eq(s, "char") || str_eq(s, "str") || str_eq(s, "String") || str_eq(s, "Ordering")
                {
                    return Result::Ok(0usize);
                }
                let gargs = type_args(path);
                if str_eq(s, "Seq") || str_eq(s, "List") || str_eq(s, "Vec") {
                    let e = if gargs.is_empty() { 0usize } else { self.of_ast(ix, srcs, ast, gargs[0usize], vars, next)? };
                    let node = if str_eq(s, "Vec") { Shape::List(e, USIZE_MAX, LEN_MAX) } else { Shape::List(e, 0u64, LEN_ANY) };
                    return Result::Ok(self.add(node));
                }
                if str_eq(s, "Option") {
                    let e = if gargs.is_empty() { 0usize } else { self.of_ast(ix, srcs, ast, gargs[0usize], vars, next)? };
                    return Result::Ok(self.add(Shape::Opt(e)));
                }
                if str_eq(s, "Map") || str_eq(s, "HashMap") || str_eq(s, "Set") {
                    let mut parts = Vec::<usize>::new();
                    for i in 0usize..gargs.len() {
                        parts.push(self.of_ast(ix, srcs, ast, gargs[i], vars, next)?);
                    }
                    return Result::Ok(self.add(Shape::Func(parts)));
                }
                if (str_eq(s, "Box") || str_eq(s, "Ghost")) && !gargs.is_empty() {
                    return self.of_ast(ix, srcs, ast, gargs[0usize], vars, next);
                }
                if ix.generic_aliases.contains_key(&last) {
                    return Result::Err(why("its type is a generic type alias"));
                }
                if let Option::Some(al) = ix.aliases.get(&last) {
                    let a = *al;
                    return self.of_ast(ix, srcs, ast, a, vars, next);
                }
                let Option::Some(d) = ix.decl_of(s) else { return Result::Err(why("its type is unknown")); };
                let mut args = Vec::<usize>::new();
                for i in 0usize..gargs.len() {
                    args.push(self.of_ast(ix, srcs, ast, gargs[i], vars, next)?);
                }
                self.of_ast_decl(ix, srcs, ast, d, args, next)
            }
            _ => Result::Err(why("its type has no range")),
        }
    }

    fn of_ast_decl(
        &mut self, ix: &SrcIndex, srcs: &[String], ast: &AstArena, d: usize, args: Vec<usize>, fuel: u32,
    ) -> Result<usize, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Result::Err(why("its type is nested too deeply")); }
        let mut argv = Vec::<usize>::new();
        for i in 0usize..args.len() { argv.push(args[i]); }
        let (node, fresh) = self.data(false, d, args);
        let Option::Some(di) = fresh else { return Result::Ok(node); };
        let item = &ast.items.as_slice()[(Id::from_raw(ix.decls[d].item_id)).as_usize()];
        // Within a declaration, its own name and `Self` stand for it (`lower_type`'s `self_rec`).
        let mut vars = Vec::<(String, usize)>::new();
        vars.push((ix.decls[d].name.clone(), node));
        vars.push((String::from_str("Self"), node));
        let generics = match &item.kind {
            ItemKind::Struct(s) => s.generics.as_slice(),
            ItemKind::Enum(e) => e.generics.as_slice(),
            _ => return Result::Err(why("its type is not a struct or enum")),
        };
        let mut ai = 0usize;
        for g in 0usize..generics.len() {
            if let GenericParamAst::Type { name, .. } = &generics[g] {
                let shape = if ai < argv.len() { argv[ai] } else { 0usize };
                vars.push((span_to_string(srcs, *name), shape));
                ai += 1usize;
            }
        }
        let mut ctors = Vec::<Vec<usize>>::new();
        match &item.kind {
            ItemKind::Struct(s) => ctors.push(self.of_ast_body(ix, srcs, ast, &s.body, &vars, fuel - 1u32)?),
            ItemKind::Enum(e) => {
                for v in 0usize..e.variants.len() {
                    ctors.push(self.of_ast_body(ix, srcs, ast, &e.variants[v].body, &vars, fuel - 1u32)?);
                }
            }
            _ => return Result::Err(why("its type is not a struct or enum")),
        }
        self.datas[di].ctors = ctors;
        Result::Ok(node)
    }

    fn of_ast_body(
        &mut self, ix: &SrcIndex, srcs: &[String], ast: &AstArena, body: &StructBodyAst, vars: &Vec<(String, usize)>,
        fuel: u32,
    ) -> Result<Vec<usize>, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Result::Err(why("its type is nested too deeply")); }
        let mut out = Vec::<usize>::new();
        match body {
            StructBodyAst::Record(fields) => {
                let order = record_field_order(fields);
                for i in 0usize..order.len() {
                    if let FieldDeclAst::Field { ty, .. } = &fields[order[i]] {
                        out.push(self.of_ast(ix, srcs, ast, *ty, vars, fuel - 1u32)?);
                    }
                }
            }
            StructBodyAst::Tuple(fields) => {
                for i in 0usize..fields.len() {
                    out.push(self.of_ast(ix, srcs, ast, fields[i].ty, vars, fuel - 1u32)?);
                }
            }
            StructBodyAst::Unit => {}
        }
        Result::Ok(out)
    }

    /// The shape of the HIR type `tid`, by the cases of `hir_ty_to_cic_ty_cs`.
    pub(crate) fn of_hir(
        &mut self, ctx: &SpecElabCtx, hir: &HirArena, tid: HirTyId, vars: &Vec<(u32, usize)>, fuel: u32,
    ) -> Result<usize, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 || (tid.index() as usize) >= hir.types.len() {
            return Result::Err(why("its type is nested too deeply"));
        }
        let next = fuel - 1u32;
        match hir.ty(tid) {
            HirType::Int(k) => match int_width(*k) {
                Option::Some((w, signed)) => Result::Ok(self.add(Shape::Word(w, signed))),
                Option::None => Result::Ok(0usize),
            },
            HirType::Char => Result::Ok(self.add(Shape::Char)),
            HirType::Str => {
                let byte = self.add(Shape::Word(8u32, false));
                Result::Ok(self.add(Shape::List(byte, USIZE_MAX, LEN_MAX)))
            }
            HirType::Slice(el) => {
                let e = self.of_hir(ctx, hir, *el, vars, next)?;
                Result::Ok(self.add(Shape::List(e, USIZE_MAX, LEN_MAX)))
            }
            HirType::Array { elem, len } => {
                if *len == ARRAY_LEN_UNKNOWN { return Result::Err(why("its array length is not known")); }
                let e = self.of_hir(ctx, hir, *elem, vars, next)?;
                Result::Ok(self.add(Shape::List(e, *len, LEN_EXACT)))
            }
            HirType::Ref { inner, .. } | HirType::MutRef(inner) => {
                self.of_hir(ctx, hir, *inner, vars, next)
            }
            // The model reads a pointer as the value it points to, which has no address range.
            HirType::RawPtr { .. } => Result::Err(why("it holds a raw pointer, whose values the model does not state")),
            HirType::Never => Result::Err(why("no value has the type `!`")),
            // A type HIR could not state (`_`, a qualified or associated path) has no known range.
            HirType::Error | HirType::AssocType { .. } | HirType::Closure { .. } | HirType::Proof(_) => {
                Result::Err(why("its type is not one the model states"))
            }
            HirType::Tuple(ts) => {
                if ts.is_empty() { return Result::Ok(0usize); }
                if ts.len() == 1usize { return self.of_hir(ctx, hir, ts[0usize], vars, next); }
                let mut parts = Vec::<usize>::new();
                for i in 0usize..ts.len() {
                    parts.push(self.of_hir(ctx, hir, ts[i], vars, next)?);
                }
                Result::Ok(self.add(Shape::Tup(parts)))
            }
            HirType::GhostFn { params, ret } => {
                let mut parts = Vec::<usize>::new();
                for i in 0usize..params.len() {
                    parts.push(self.of_hir(ctx, hir, params[i], vars, next)?);
                }
                parts.push(self.of_hir(ctx, hir, *ret, vars, next)?);
                Result::Ok(self.add(Shape::Func(parts)))
            }
            HirType::GenericParam(gid) => {
                for i in 0usize..vars.len() {
                    if vars[i].0 == gid.index() { return Result::Ok(vars[i].1); }
                }
                Result::Ok(0usize)
            }
            HirType::Adt { item, args } => {
                let mut argv = Vec::<usize>::new();
                for i in 0usize..args.len() {
                    argv.push(self.of_hir(ctx, hir, args[i], vars, next)?);
                }
                self.of_hir_adt(ctx, hir, *item, argv, next)
            }
            _ => Result::Ok(0usize),
        }
    }

    fn of_hir_adt(
        &mut self, ctx: &SpecElabCtx, hir: &HirArena, item: HirItemId, args: Vec<usize>, fuel: u32,
    ) -> Result<usize, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 || (item.index() as usize) >= hir.items.len() {
            return Result::Err(why("its type is unknown"));
        }
        let it = &hir.items[item.index() as usize];
        if let HirItemKind::TypeAlias { rhs: Option::Some(r), .. } = &it.kind {
            let vars = hir_vars(hir, item, &args);
            return self.of_hir(ctx, hir, *r, &vars, fuel - 1u32);
        }
        let full = hir_name_to_string(&it.name);
        let short = last_path_seg(full.as_str());
        if let Option::Some(key) = ctx.induct_by_short.get(&short) {
            let k = *key;
            if let Option::Some(im) = ctx.inducts.get(&k) {
                if im.cic_name != NameId::ANONYMOUS {
                    return self.of_hir_data(ctx, hir, item, args, fuel - 1u32);
                }
            }
        }
        let first = if args.is_empty() { 0usize } else { args[0usize] };
        let eshape = classify_ext_enum_shape(hir, item);
        if eshape == 1u8 { return Result::Ok(self.add(Shape::Opt(first))); }
        if eshape == 2u8 && args.is_empty() { return Result::Ok(0usize); }
        if let HirItemKind::Struct { fields, .. } = &it.kind {
            if args.len() == 0usize && fields.is_empty()
                && (hir_item_has_prim_attr(hir, item) || full.as_str() == "std::alloc::vec::Vec"
                    || full.as_str() == "lang::seq::Seq" || full.as_str() == "std::string::String")
            {
                if full.as_str() != "std::string::String" { return Result::Err(why("its element type is unknown")); }
                let byte = self.add(Shape::Word(8u32, false));
                return Result::Ok(self.add(Shape::List(byte, USIZE_MAX, LEN_MAX)));
            }
        }
        if args.len() == 1usize {
            let node = if full.as_str() == "std::alloc::vec::Vec" {
                Shape::List(first, USIZE_MAX, LEN_MAX)
            } else {
                Shape::List(first, 0u64, LEN_ANY)
            };
            return Result::Ok(self.add(node));
        }
        Result::Ok(0usize)
    }

    fn of_hir_data(
        &mut self, ctx: &SpecElabCtx, hir: &HirArena, item: HirItemId, args: Vec<usize>, fuel: u32,
    ) -> Result<usize, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Result::Err(why("its type is nested too deeply")); }
        let vars = hir_vars(hir, item, &args);
        let (node, fresh) = self.data(true, item.index() as usize, args);
        let Option::Some(di) = fresh else { return Result::Ok(node); };
        let mut ctors = Vec::<Vec<usize>>::new();
        match &hir.items[item.index() as usize].kind {
            HirItemKind::Struct { fields, .. } => {
                let mut out = Vec::<usize>::new();
                for i in 0usize..fields.len() {
                    let ty = hir.fields[fields[i].index() as usize].ty;
                    out.push(self.of_hir(ctx, hir, ty, &vars, fuel - 1u32)?);
                }
                ctors.push(out);
            }
            HirItemKind::Enum { variants, .. } => {
                for v in 0usize..variants.len() {
                    let fids = &hir.variants[variants[v].index() as usize].fields;
                    let mut out = Vec::<usize>::new();
                    for i in 0usize..fids.len() {
                        let ty = hir.fields[fids[i].index() as usize].ty;
                        out.push(self.of_hir(ctx, hir, ty, &vars, fuel - 1u32)?);
                    }
                    ctors.push(out);
                }
            }
            _ => return Result::Err(why("its type is not a struct or enum")),
        }
        self.datas[di].ctors = ctors;
        Result::Ok(node)
    }

    /// Whether a value of shape `id` holds a machine integer or a `char`.
    fn holds(&self, id: usize, seen: &mut Vec<usize>) -> bool with Alloc + div {
        for i in 0usize..seen.len() {
            if seen[i] == id { return false; }
        }
        seen.push(id);
        match &self.nodes[id] {
            Shape::Free => false,
            Shape::Word(_, _) | Shape::Char => true,
            Shape::Opt(e) => self.holds(*e, seen),
            Shape::List(e, _, _) => self.holds(*e, seen),
            Shape::Tup(parts) => self.any_holds(parts, seen),
            Shape::Func(parts) => self.any_holds(parts, seen),
            Shape::Data(di) => {
                let mut found = false;
                let ctors = &self.datas[*di].ctors;
                for c in 0usize..ctors.len() {
                    if self.any_holds(&ctors[c], seen) { found = true; }
                }
                found
            }
        }
    }

    fn any_holds(&self, parts: &Vec<usize>, seen: &mut Vec<usize>) -> bool with Alloc + div {
        let mut found = false;
        for i in 0usize..parts.len() {
            if self.holds(parts[i], seen) { found = true; }
        }
        found
    }

    /// The proposition that `v : cty` is a value of shape `id`; `None` when there is nothing to
    /// state.
    pub(crate) fn state(
        &self, ctx: &mut SpecElabCtx, id: usize, cty: TermId, v: TermId, fuel: u32,
    ) -> Result<Option<TermId>, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Result::Err(why("its type is nested too deeply")); }
        let next = fuel - 1u32;
        // The model's `Char` and `String` are exact.
        if cty == ctx.base.char_ty || cty == ctx.base.string_ty { return Result::Ok(Option::None); }
        match &self.nodes[id] {
            Shape::Free => Result::Ok(Option::None),
            Shape::Word(w, signed) => {
                // Executable code models a signed word as its bit pattern.
                if *signed && cty == ctx.base.int_ty {
                    Result::Ok(Option::Some(word_range(ctx, v, *w, true)))
                } else if cty == ctx.base.nat_ty {
                    Result::Ok(Option::Some(word_range(ctx, v, *w, false)))
                } else {
                    Result::Err(why("its model type is not a number"))
                }
            }
            Shape::Char => {
                if cty != ctx.base.nat_ty { return Result::Err(why("its model type is not a number")); }
                let low = ctx.arena.nat_lit(55296u64);
                let high = ctx.arena.nat_lit(57343u64);
                let max = ctx.arena.nat_lit(1114111u64);
                let below = ctx.mk_app2(ctx.base.nat_lt, v, low);
                let above = ctx.mk_app2(ctx.base.nat_lt, high, v);
                let top = ctx.mk_app2(ctx.base.nat_le, v, max);
                let upper = ctx.mk_app2(ctx.base.and_c, above, top);
                Result::Ok(Option::Some(ctx.mk_app2(ctx.base.or_c, below, upper)))
            }
            Shape::Func(parts) => {
                let mut seen = Vec::<usize>::new();
                if self.any_holds(parts, &mut seen) {
                    return Result::Err(why("it is a function, map or set into or over a machine type"));
                }
                Result::Ok(Option::None)
            }
            Shape::Tup(parts) => {
                let mut props = Vec::<TermId>::new();
                let (mut ct, mut cv) = (cty, v);
                for i in 0usize..parts.len() {
                    let (mut et, mut x) = (ct, cv);
                    if i + 1usize < parts.len() {
                        let (head, targs) = ctx.unfold_app_head(ct);
                        if !ctx.helpers.prod_emitted || head != ctx.helpers.prod_0_0 || targs.len() != 2usize {
                            return Result::Err(why("its model type is not a pair"));
                        }
                        et = targs[0usize];
                        x = ctx.arena.proj(ctx.helpers.prod_name, 0u32, cv);
                        cv = ctx.arena.proj(ctx.helpers.prod_name, 1u32, cv);
                        ct = targs[1usize];
                    }
                    if let Option::Some(p) = self.state(ctx, parts[i], et, x, next)? { props.push(p); }
                }
                Result::Ok(conj(ctx, &props))
            }
            Shape::Opt(elem) => {
                let (head, targs) = ctx.unfold_app_head(cty);
                if !ctx.helpers.opt_emitted || head != ctx.helpers.opt_0 || targs.len() != 1usize {
                    return Result::Err(why("its model type is not an `Option`"));
                }
                let a = targs[0usize];
                let (fx, x) = ctx.fresh_fvar();
                let Option::Some(p) = self.state(ctx, *elem, a, x, next)? else { return Result::Ok(Option::None); };
                let (fm, _) = ctx.fresh_fvar();
                let motive = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, cty, fm, ctx.base.prop_ty);
                let some = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, a, fx, p);
                Result::Ok(Option::Some(ctx.mk_app5(ctx.helpers.opt_rec_1_0, a, motive, ctx.base.true_ty, some, v)))
            }
            Shape::List(elem, len, kind) => {
                let (head, targs) = ctx.unfold_app_head(cty);
                if head != ctx.base.list_0 || targs.len() != 1usize {
                    // A declared type erases a one-argument wrapper (`Box`).
                    if *kind == LEN_ANY { return self.state(ctx, *elem, cty, v, next); }
                    return Result::Err(why("its model type is not a list"));
                }
                let a = targs[0usize];
                let mut props = Vec::<TermId>::new();
                if *kind != LEN_ANY {
                    ctx.ensure_list_helpers();
                    let n = ctx.mk_app2(ctx.helpers.list_len_def, a, v);
                    let bound = ctx.arena.nat_lit(*len);
                    props.push(if *kind == LEN_EXACT { ctx.mk_eq(ctx.base.nat_ty, n, bound) } else { ctx.mk_app2(ctx.base.nat_le, n, bound) });
                }
                let (fh, h) = ctx.fresh_fvar();
                if let Option::Some(p) = self.state(ctx, *elem, a, h, next)? {
                    let (fl, l) = ctx.fresh_fvar();
                    let (ft, _) = ctx.fresh_fvar();
                    let (fih, ih) = ctx.fresh_fvar();
                    let (fm, _) = ctx.fresh_fvar();
                    let motive = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, cty, fm, ctx.base.prop_ty);
                    let both = ctx.mk_app2(ctx.base.and_c, p, ih);
                    let cons = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, a, fh,
                        ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, cty, ft,
                            ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ctx.base.prop_ty, fih, both)));
                    let all = ctx.mk_app5(ctx.base.list_rec_1_0, a, motive, ctx.base.true_ty, cons, l);
                    let pred = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, cty, fl, all);
                    props.push(named_pred(ctx, cty, pred, v)?);
                }
                Result::Ok(conj(ctx, &props))
            }
            Shape::Data(di) => self.state_data(ctx, id, *di, cty, v, next),
        }
    }

    fn state_data(
        &self, ctx: &mut SpecElabCtx, id: usize, di: usize, cty: TermId, v: TermId, fuel: u32,
    ) -> Result<Option<TermId>, String> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Result::Err(why("its type is nested too deeply")); }
        let (head, targs) = ctx.unfold_app_head(cty);
        let TermNode::Const { name, .. } = ctx.arena.term_node(head) else {
            return Result::Err(why("its model type is not an inductive"));
        };
        let mut found = Vec::<(TermId, u32)>::new();
        let (mut plain, mut rec) = (false, false);
        for d in 0usize..ctx.decls.len() {
            if let SpecDecl::InductiveBlock { primary_name: _, types, ctors, recs: _ } = &ctx.decls[d] {
                for t in 0usize..types.len() {
                    if types[t].name == name {
                        plain = types.len() == 1usize && types[t].num_nested == 0u32;
                        rec = types[t].is_rec;
                    }
                }
                for c in 0usize..ctors.len() {
                    if ctors[c].induct == name { found.push((ctors[c].ty, ctors[c].num_fields)); }
                }
            }
        }
        if !plain {
            let mut seen = Vec::<usize>::new();
            if self.holds(id, &mut seen) {
                return Result::Err(why("it is a mutual or nested inductive holding machine integers"));
            }
            return Result::Ok(Option::None);
        }
        let shapes = &self.datas[di].ctors;
        if shapes.len() != found.len() { return Result::Err(why("its constructors do not match the model's")); }
        let Option::Some(key) = ctx.induct_by_cic_name.get(&name.index()) else {
            return Result::Err(why("its model type is not a declared struct or enum"));
        };
        let k = *key;
        let Option::Some(im) = ctx.inducts.get(&k) else { return Result::Err(why("its model type is not a declared struct or enum")); };
        let (rec_name, is_struct) = (im.rec_name, im.is_struct);
        if is_struct && !rec && found.len() == 1usize {
            let fields = ctor_fields(ctx, found[0usize].0, found[0usize].1, &targs)?;
            if fields.len() != shapes[0usize].len() { return Result::Err(why("its fields do not match the model's")); }
            let mut props = Vec::<TermId>::new();
            for i in 0usize..fields.len() {
                let x = ctx.arena.proj(name, u32::truncate(i), v);
                if let Option::Some(p) = self.state(ctx, shapes[0usize][i], fields[i], x, fuel - 1u32)? { props.push(p); }
            }
            return Result::Ok(conj(ctx, &props));
        }
        let mut minors = Vec::<TermId>::new();
        let mut any = false;
        for c in 0usize..found.len() {
            let fields = ctor_fields(ctx, found[c].0, found[c].1, &targs)?;
            if fields.len() != shapes[c].len() { return Result::Err(why("its fields do not match the model's")); }
            let mut fvs = Vec::<FVarId>::new();
            let mut ihs = Vec::<FVarId>::new();
            let mut props = Vec::<TermId>::new();
            for i in 0usize..fields.len() {
                let (fv, x) = ctx.fresh_fvar();
                fvs.push(fv);
                if fields[i] == cty {
                    let (fih, ih) = ctx.fresh_fvar();
                    ihs.push(fih);
                    props.push(ih);
                } else if let Option::Some(p) = self.state(ctx, shapes[c][i], fields[i], x, fuel - 1u32)? {
                    props.push(p);
                    any = true;
                }
            }
            let mut body = match conj(ctx, &props) {
                Option::Some(p) => p,
                Option::None => ctx.base.true_ty,
            };
            let mut i = ihs.len();
            while i > 0usize decreases i {
                i -= 1usize;
                body = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ctx.base.prop_ty, ihs[i], body);
            }
            let mut j = fields.len();
            while j > 0usize decreases j {
                j -= 1usize;
                body = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, fields[j], fvs[j], body);
            }
            minors.push(body);
        }
        if !any { return Result::Ok(Option::None); }
        let (fm, _) = ctx.fresh_fvar();
        let motive = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, cty, fm, ctx.base.prop_ty);
        let mut app = ctx.arena.const_term(rec_name, &[ctx.base.lvl_one]);
        for i in 0usize..targs.len() { app = ctx.arena.app(app, targs[i]); }
        app = ctx.arena.app(app, motive);
        for i in 0usize..minors.len() { app = ctx.arena.app(app, minors[i]); }
        let (fx, x) = ctx.fresh_fvar();
        let body = ctx.arena.app(app, x);
        let pred = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, cty, fx, body);
        Result::Ok(Option::Some(named_pred(ctx, cty, pred, v)?))
    }
}

/// The type parameters of `item` bound to the shapes `args`.
fn hir_vars(hir: &HirArena, item: HirItemId, args: &Vec<usize>) -> Vec<(u32, usize)> with Alloc {
    let mut out = Vec::<(u32, usize)>::new();
    let generics = &hir.items[item.index() as usize].generics;
    let mut ai = 0usize;
    for g in 0usize..generics.len() {
        let gid = generics[g].index();
        if (gid as usize) >= hir.generics.len() { continue; }
        if let HirGenericKind::Type { .. } = &hir.generics[gid as usize].kind {
            out.push((gid, if ai < args.len() { args[ai] } else { 0usize }));
            ai += 1usize;
        }
    }
    out
}

/// The field types of the constructor typed `ty`, at the parameters `args`.
fn ctor_fields(ctx: &mut SpecElabCtx, ty: TermId, num_fields: u32, args: &Vec<TermId>) -> Result<Vec<TermId>, String>
    with Alloc + div
{
    let mut cur = ty;
    for i in 0usize..args.len() {
        let TermNode::ForallE { body, .. } = ctx.arena.term_node(cur) else {
            return Result::Err(why("its constructors do not match the model's"));
        };
        cur = match instantiate1(&mut ctx.arena, body, args[i]) {
            Result::Ok(t) => t,
            Result::Err(_) => return Result::Err(why("its constructors do not match the model's")),
        };
    }
    let mut out = Vec::<TermId>::new();
    for _ in 0u32..num_fields {
        let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur) else {
            return Result::Err(why("its constructors do not match the model's"));
        };
        out.push(dom);
        let (_, x) = ctx.fresh_fvar();
        cur = match instantiate1(&mut ctx.arena, body, x) {
            Result::Ok(t) => t,
            Result::Err(_) => return Result::Err(why("its constructors do not match the model's")),
        };
    }
    Result::Ok(out)
}

fn conj(ctx: &mut SpecElabCtx, props: &Vec<TermId>) -> Option<TermId> with Alloc {
    let mut i = props.len();
    if i == 0usize { return Option::None; }
    i -= 1usize;
    let mut acc = props[i];
    while i > 0usize decreases i {
        i -= 1usize;
        acc = ctx.mk_app2(ctx.base.and_c, props[i], acc);
    }
    Option::Some(acc)
}

/// `pred v` through a definition of `pred`, which the prover unfolds on a constructor; `pred`
/// applied in place when it mentions type variables.
fn named_pred(ctx: &mut SpecElabCtx, ty: TermId, pred: TermId, v: TermId) -> Result<TermId, String> with Alloc + div {
    if ctx.arena.has_fvar(pred) || ctx.arena.has_fvar(ty) {
        let TermNode::Lam { body, .. } = ctx.arena.term_node(pred) else { return Result::Err(why("internal")); };
        return match instantiate1(&mut ctx.arena, body, v) {
            Result::Ok(t) => Result::Ok(t),
            Result::Err(_) => Result::Err(why("internal")),
        };
    }
    let mut k = 0u64;
    while k < 4096u64 decreases 4096u64 - k {
        let mut seg = String::from_str("_value_range_");
        crate::proof_diag::push_dec(&mut seg, k);
        let nm = ctx.unit_child_name(seg.as_str());
        if let Option::Some(val) = ctx.def_by_cic_name.get(&nm.index()) {
            if *val == pred {
                let f = ctx.arena.const_term(nm, &[]);
                return Result::Ok(ctx.arena.app(f, v));
            }
            k += 1u64;
            continue;
        }
        let fn_ty = ctx.mk_arrow(ty, ctx.base.prop_ty);
        ctx.record_def(nm, Vec::new(), fn_ty, pred, DefHints::Regular(1u32));
        let _ = ctx.def_ret_by_cic.insert(nm.index(), ctx.base.prop_ty);
        let f = ctx.arena.const_term(nm, &[]);
        return Result::Ok(ctx.arena.app(f, v));
    }
    Result::Err(why("too many range definitions"))
}

/// The range of a binder of the written type `tid`, of model type `cty`, named `v`; `vars` are the
/// shapes of the type names in scope. `Err` says why no range can be stated.
pub(crate) fn ast_range(
    ctx: &mut SpecElabCtx, ix: &SrcIndex, srcs: &[String], ast: &AstArena, tid: TypeId, vars: &Vec<(String, usize)>,
    cty: TermId, v: TermId,
) -> Result<Option<TermId>, String> with Alloc + div {
    let mut shapes = Shapes::new();
    let id = shapes.of_ast(ix, srcs, ast, tid, vars, 64u32)?;
    shapes.state(ctx, id, cty, v, 64u32)
}

impl AstCrateState {
    fn type_vars(&self) -> Vec<(String, usize)> with Alloc + div {
        let mut vars = Vec::<(String, usize)>::new();
        for i in 0usize..self.generic_ty_stack.len() {
            vars.push((self.generic_ty_stack[i].0.clone(), 0usize));
        }
        vars
    }

    /// The range a bound variable of the written type `tid` adds, in the current generic scope. A
    /// type whose range cannot be stated is refused.
    pub(crate) fn binder_range(
        &self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, tid: TypeId, cty: TermId, v: TermId,
    ) -> Result<Option<TermId>, SpecElabErr> with Alloc + div {
        let vars = self.type_vars();
        match ast_range(ctx, &self.ix, srcs, ast, tid, &vars, cty, v) {
            Result::Ok(r) => Result::Ok(r),
            Result::Err(reason) => {
                let mut msg = String::from_str("the range of a bound variable cannot be stated: ");
                msg.push_str(reason.as_str());
                Result::Err(SpecElabErr::UnsupportedExpr(msg))
            }
        }
    }

    /// The range of a compound parameter of source type `src`, when it can be stated. A parameter
    /// is universally bound, so leaving it out only weakens what is proved.
    pub(crate) fn param_range(
        &self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, src: SrcTy, cty: TermId, v: TermId,
    ) -> Option<TermId> with Alloc + div {
        let vars = self.type_vars();
        let mut shapes = Shapes::new();
        let id = match src {
            SrcTy::Tup(t) => shapes.of_ast(&self.ix, srcs, ast, t, &vars, 64u32),
            SrcTy::Named(d) => shapes.of_ast_decl(&self.ix, srcs, ast, d, Vec::new(), 64u32),
            SrcTy::Seq(t, usize_len) => match shapes.of_ast(&self.ix, srcs, ast, t, &vars, 64u32) {
                Result::Ok(e) => {
                    let node = if usize_len { Shape::List(e, USIZE_MAX, LEN_MAX) } else { Shape::List(e, 0u64, LEN_ANY) };
                    Result::Ok(shapes.add(node))
                }
                Result::Err(m) => Result::Err(m),
            },
            SrcTy::Opt(t) => match shapes.of_ast(&self.ix, srcs, ast, t, &vars, 64u32) {
                Result::Ok(e) => Result::Ok(shapes.add(Shape::Opt(e))),
                Result::Err(m) => Result::Err(m),
            },
            _ => return Option::None,
        };
        let Result::Ok(id) = id else { return Option::None; };
        match shapes.state(ctx, id, cty, v, 64u32) {
            Result::Ok(r) => r,
            Result::Err(_) => Option::None,
        }
    }
}

/// `body` under the range of the exec quantifier variable `fv` of HIR type `tid`.
pub(crate) fn guard_binder(
    ctx: &mut SpecElabCtx, hir: &HirArena, tid: HirTyId, cty: TermId, fv: FVarId, universal: bool, body: TermId,
) -> Result<TermId, String> with Alloc + div {
    let x = ctx.arena.fvar(fv);
    let Option::Some(r) = hir_range(ctx, hir, tid, cty, x)? else { return Result::Ok(body); };
    Result::Ok(if universal { ctx.mk_arrow(r, body) } else { ctx.mk_app2(ctx.base.and_c, r, body) })
}

/// The range a quantifier over the HIR type `tid` adds. A machine integer itself (behind
/// references) is ranged where the quantifier is built (`core_build`).
pub(crate) fn hir_range(
    ctx: &mut SpecElabCtx, hir: &HirArena, tid: HirTyId, cty: TermId, v: TermId,
) -> Result<Option<TermId>, String> with Alloc + div {
    let mut cur = tid;
    let mut peel = 0u32;
    while peel < 4u32 && (cur.index() as usize) < hir.types.len() decreases 4u32 - peel {
        peel += 1u32;
        match hir.ty(cur) {
            HirType::Int(_) => return Result::Ok(Option::None),
            HirType::Ref { inner, .. } | HirType::MutRef(inner) => { cur = *inner; }
            _ => break,
        }
    }
    let mut shapes = Shapes::new();
    let vars = Vec::<(u32, usize)>::new();
    let id = shapes.of_hir(ctx, hir, tid, &vars, 64u32)?;
    shapes.state(ctx, id, cty, v, 64u32)
}

impl SpecElabCtx {
    /// Proves a rule or lemma premise: by search, or else through the conjunctions and definitions
    /// of a range, which the search depth may not reach for a nested value.
    pub(crate) fn prove_premise(&mut self, st: &mut ProofState, prop: TermId) -> Result<TermId, String> with Alloc + div {
        match self.prove_goal(st, prop, 6u32) {
            Result::Ok(p) => Result::Ok(p),
            Result::Err(e) => match self.prove_parts(st, prop, 64u32) {
                Option::Some(p) => Result::Ok(p),
                Option::None => Result::Err(e),
            },
        }
    }

    /// A proof of `prop` part by part, unfolding it where the search does not prove a part.
    fn prove_parts(&mut self, st: &mut ProofState, prop: TermId, fuel: u32) -> Option<TermId> with Alloc + div
        decreases fuel
    {
        if fuel == 0u32 { return Option::None; }
        if prop == self.base.true_ty { return Option::Some(self.base.true_intro); }
        if let Option::Some((head, a, b)) = self.unfold_app2(prop) {
            if head == self.base.and_c {
                let p = self.prove_parts(st, a, fuel - 1u32)?;
                let q = self.prove_parts(st, b, fuel - 1u32)?;
                return Option::Some(self.mk_app4(self.base.and_intro, a, b, p, q));
            }
        }
        if let Result::Ok(p) = self.prove_goal(st, prop, 4u32) { return Option::Some(p); }
        let unfolded = self.reduce_whnf(prop, 8u32);
        if unfolded == prop { return Option::None; }
        self.prove_parts(st, unfolded, fuel - 1u32)
    }
}
