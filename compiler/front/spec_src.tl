//! Source-level types for specification expressions (`compiler/front/spec_src.tl`).
//!
//! The CIC model carries no machine width: unsigned integers and `Nat` are CIC `Nat`, signed
//! integers and `Int` are CIC `Int`. Operators whose meaning depends on the source type (shifts,
//! `wrapping_*`, `saturating_*`, casts, range obligations) need that type read back from the AST.
//! Inference is deliberately partial: `SrcTy::Unknown` makes width-dependent operators fail closed.
//! Also holds the other pure AST queries used by `compiler/model/spec_ast.tl`.

use compiler::front::lex::{IntLitData, IntRadix, IntSuffix, Span};
use compiler::front::parse::{
    ArmBody, AstArena, AstFile, AttrArgAst, AttrAst, BinOp, BlockId, ClauseKind, ClosureBody, DeclIdent, ExprId, ExprKind, ExprPathOrQual,
    FieldDeclAst, FieldInitAst, FieldPatAst, FnItem, GenericArgAst, ImplMemberKind, Item, ItemKind,
    LitAst, MatchArm, PatElem, PatId, PatKind, PathSegKind, RetTypeAst, StmtId, StmtKind,
    StructBodyAst, TypeId, TypeKind, TypePathAst, UnOp, UsePath,
};
use lang::bool::bool;
use lang::char::char;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

// ---- Source Span Helpers (Multi-File Lossless) ------------------------------------------------------

pub fn span_to_string(srcs: &[String], sp: Span) -> String with Alloc {
    let fi = sp.file.index() as usize;
    if fi >= srcs.len() {
        return String::new();
    }
    let bytes = srcs[fi].as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo > hi || hi > bytes.len() {
        return String::new();
    }
    let mut out = String::new();
    for i in lo..hi {
        out.push(bytes[i] as char);
    }
    out
}

pub fn unquote_str_lit(srcs: &[String], sp: Span) -> String with Alloc {
    let fi = sp.file.index() as usize;
    if fi >= srcs.len() { return String::new(); }
    let bs = srcs[fi].as_bytes();
    let (lo, hi) = (sp.lo as usize, sp.hi as usize);
    if lo + 2usize > hi || hi > bs.len() || bs[lo] != b'"' || bs[hi - 1usize] != b'"' {
        return span_to_string(srcs, sp);
    }
    let (mut out, mut i, end) = (String::with_capacity(hi - lo), lo + 1usize, hi - 1usize);
    while i < end decreases end - i {
        if bs[i] == b'\\' && i + 1usize < end {
            let nx = bs[i + 1usize];
            out.push(if nx == b'n' { '\n' } else if nx == b't' { '\t' } else if nx == b'r' { '\r' } else if nx == b'\\' { '\\' } else if nx == b'"' { '"' } else { nx as char });
            i += 2usize;
        } else {
            out.push(bs[i] as char);
            i += 1usize;
        }
    }
    out
}

pub fn decl_ident_str(srcs: &[String], di: DeclIdent) -> String with Alloc {
    match di {
        DeclIdent::Ident(sp) => span_to_string(srcs, sp),
        DeclIdent::Splice(_) => String::from_str("_splice"),
    }
}

pub fn path_seg_str(srcs: &[String], seg: PathSegKind) -> String with Alloc {
    match seg {
        PathSegKind::Ident(sp) => span_to_string(srcs, sp),
        PathSegKind::SelfLower(_) => String::from_str("self"),
        PathSegKind::SelfUpper(_) => String::from_str("Self"),
        PathSegKind::Super(_) => String::from_str("super"),
        PathSegKind::Crate(_) => String::from_str("crate"),
        PathSegKind::Label(sp) => span_to_string(srcs, sp),
    }
}

pub fn type_path_segs(srcs: &[String], p: &TypePathAst) -> Vec<String> with Alloc {
    let mut out = Vec::<String>::with_capacity(p.segs.len());
    for i in 0usize..p.segs.len() {
        out.push(path_seg_str(srcs, p.segs[i].kind));
    }
    out
}

pub fn type_path_last(srcs: &[String], p: &TypePathAst) -> String with Alloc {
    if p.segs.is_empty() {
        return String::new();
    }
    path_seg_str(srcs, p.segs[p.segs.len() - 1usize].kind)
}

pub fn str_eq(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    for i in 0usize..ab.len() {
        if ab[i] != bb[i] {
            return false;
        }
    }
    true
}

pub fn pat_ident_name(srcs: &[String], ast: &AstArena, pat_id: PatId) -> String with Alloc {
    let mut cur = pat_id;
    for _ in 0usize..16usize {
        let p = (&ast.pats.as_slice()[(cur).as_usize()]);
        match &p.kind {
            PatKind::Ident { name, .. } => return span_to_string(srcs, *name),
            PatKind::Ref { inner, .. } => cur = *inner,
            _ => return String::from_str("_"),
        }
    }
    String::from_str("_")
}

fn is_seq_cons(srcs: &[String], ast: &AstArena, callee: ExprId) -> bool with Alloc + div {
    if let ExprKind::Path(p) = &ast.exprs.as_slice()[(callee).as_usize()].kind {
        let segs = type_path_segs(srcs, p);
        let n = segs.len();
        return n >= 2usize && str_eq(segs[n - 2usize].as_str(), "Seq") && str_eq(segs[n - 1usize].as_str(), "cons");
    }
    false
}

pub fn item_has_attr(srcs: &[String], ast: &AstArena, it: &Item, attr_name: &str) -> bool with Alloc {
    attrs_name(srcs, ast, it.meta.attrs, attr_name)
}

/// The Lean name of `it`'s `#[kernel("NAME", contract)]` attribute: contracts that name such an
/// item mean the Lean constant itself. `Option::None` for every other item.
pub fn contract_binding(srcs: &[String], ast: &AstArena, it: &Item) -> Option<String> with Alloc {
    for i in 0u32..it.meta.attrs.len() {
        let a = &ast.attrs.as_slice()[(it.meta.attrs.at(i)).as_usize()];
        if a.path.segs.is_empty() { continue; }
        let last = path_seg_str(srcs, a.path.segs[a.path.segs.len() - 1usize]);
        if !str_eq(last.as_str(), "kernel") { continue; }
        let Option::Some(args) = &a.args else { continue; };
        if args.len() != 2usize { continue; }
        let AttrArgAst::Pos(first) = &args[0usize] else { continue; };
        let AttrArgAst::Pos(second) = &args[1usize] else { continue; };
        let flag = span_to_string(srcs, ast.exprs.as_slice()[(*second).as_usize()].span);
        if !str_eq(flag.as_str(), "contract") { continue; }
        let quoted = span_to_string(srcs, ast.exprs.as_slice()[(*first).as_usize()].span);
        let bs = quoted.as_bytes();
        let n = bs.len();
        if n < 2usize || bs[0usize] != b'"' || bs[n - 1usize] != b'"' { continue; }
        let mut name = String::new();
        for k in 1usize..(n - 1usize) { name.push(bs[k] as char); }
        return Option::Some(name);
    }
    Option::None
}

fn attrs_name(srcs: &[String], ast: &AstArena, attrs: IdRange<AttrAst>, attr_name: &str) -> bool with Alloc {
    for i in 0u32..attrs.len() {
        let a = &ast.attrs.as_slice()[(attrs.at(i)).as_usize()];
        if !a.path.segs.is_empty() {
            let last = path_seg_str(srcs, a.path.segs[a.path.segs.len() - 1usize]);
            if str_eq(last.as_str(), attr_name) {
                return true;
            }
        }
    }
    false
}

// ---- Integer Literals -------------------------------------------------------------------------------

/// Exact value of an integer literal as little-endian `u64` limbs (radix and `_` aware).
/// `Option::None` when it needs more than 64 limbs or holds a malformed digit.
pub fn lit_limbs(srcs: &[String], data: IntLitData) -> Option<Vec<u64>> with Alloc {
    let mut out = Vec::<u64>::new();
    if let Option::Some(v) = data.value_u64 {
        out.push(v);
        return Option::Some(out);
    }
    let fi = data.digits.file.index() as usize;
    if fi >= srcs.len() {
        return Option::None;
    }
    let bytes = srcs[fi].as_bytes();
    let lo = data.digits.lo as usize;
    let hi = data.digits.hi as usize;
    if lo > hi || hi > bytes.len() {
        return Option::None;
    }
    let radix: u64 = match data.radix {
        IntRadix::Dec => 10u64,
        IntRadix::Hex => 16u64,
        IntRadix::Oct => 8u64,
        IntRadix::Bin => 2u64,
    };
    // Accumulate in 32-bit limbs so `limb * radix + carry` cannot overflow.
    let mut half = Vec::<u64>::new();
    for i in lo..hi {
        let b = bytes[i];
        if b == b'_' {
            continue;
        }
        let d: u64 = if b >= b'0' && b <= b'9' {
            (b - b'0') as u64
        } else if b >= b'a' && b <= b'f' {
            (b - b'a') as u64 + 10u64
        } else if b >= b'A' && b <= b'F' {
            (b - b'A') as u64 + 10u64
        } else {
            radix
        };
        if d >= radix {
            return Option::None;
        }
        let mut carry = d;
        for j in 0usize..half.len() {
            let v = half[j] * radix + carry;
            half[j] = v & 0xffff_ffffu64;
            carry = v >> 32u32;
        }
        if carry != 0u64 {
            if half.len() >= 128usize {
                return Option::None;
            }
            half.push(carry);
        }
    }
    let mut j = 0usize;
    while j < half.len() decreases half.len() - j {
        let hi32 = if j + 1usize < half.len() { half[j + 1usize] } else { 0u64 };
        out.push(half[j] | (hi32 << 32u32));
        j += 2usize;
    }
    if out.is_empty() {
        out.push(0u64);
    }
    Option::Some(out)
}

/// `true` when the literal's exact value is `k`.
pub fn lit_is(srcs: &[String], data: IntLitData, k: u64) -> bool with Alloc {
    match lit_limbs(srcs, data) {
        Option::Some(l) => l.len() == 1usize && l[0usize] == k,
        Option::None => false,
    }
}

/// `true` when `e` is an unnegated integer literal of exact value `k`.
pub fn expr_is_lit(srcs: &[String], ast: &AstArena, e: ExprId, k: u64) -> bool with Alloc {
    if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &ast.exprs.as_slice()[(e).as_usize()].kind {
        return lit_is(srcs, *data, k);
    }
    false
}

/// Number of significant bits of a little-endian limb value.
pub fn limbs_bit_len(limbs: &[u64]) -> u32 {
    let mut i = limbs.len();
    while i > 0usize decreases i {
        i -= 1usize;
        let v = limbs[i];
        if v != 0u64 {
            let mut bits = 0u32;
            let mut x = v;
            for _ in 0u32..64u32 {
                if x != 0u64 {
                    bits = bits + 1u32;
                    x = x >> 1u32;
                }
            }
            return u32::truncate(i) * 64u32 + bits;
        }
    }
    0u32
}

/// `true` when `limbs` is exactly a power of two.
pub fn limbs_is_pow2(limbs: &[u64]) -> bool {
    let mut ones = 0u32;
    for i in 0usize..limbs.len() {
        let v = limbs[i];
        if v != 0u64 {
            if (v & (v - 1u64)) != 0u64 {
                return false;
            }
            ones = ones + 1u32;
        }
    }
    ones == 1u32
}

/// The length an array type writes as an integer literal; other lengths are not evaluated here.
pub fn literal_len(ast: &AstArena, eid: ExprId) -> Option<u64> {
    match &ast.exprs.as_slice()[(eid).as_usize()].kind {
        ExprKind::Lit(LitAst::Int { neg: false, data }) => data.value_u64,
        _ => Option::None,
    }
}

/// Width and signedness of a machine integer type name.
pub fn machine_int(name: &str) -> Option<(u32, bool)> {
    if str_eq(name, "u8") { return Option::Some((8u32, false)); }
    if str_eq(name, "u16") { return Option::Some((16u32, false)); }
    if str_eq(name, "u32") { return Option::Some((32u32, false)); }
    if str_eq(name, "u64") || str_eq(name, "usize") { return Option::Some((64u32, false)); }
    if str_eq(name, "u128") { return Option::Some((128u32, false)); }
    if str_eq(name, "i8") { return Option::Some((8u32, true)); }
    if str_eq(name, "i16") { return Option::Some((16u32, true)); }
    if str_eq(name, "i32") { return Option::Some((32u32, true)); }
    if str_eq(name, "i64") || str_eq(name, "isize") { return Option::Some((64u32, true)); }
    if str_eq(name, "i128") { return Option::Some((128u32, true)); }
    Option::None
}

pub fn suffix_bits(sfx: IntSuffix) -> Option<(u32, bool)> {
    match sfx {
        IntSuffix::None => Option::None,
        IntSuffix::U8 => Option::Some((8u32, false)),
        IntSuffix::U16 => Option::Some((16u32, false)),
        IntSuffix::U32 => Option::Some((32u32, false)),
        IntSuffix::U64 | IntSuffix::Usize => Option::Some((64u32, false)),
        IntSuffix::I8 => Option::Some((8u32, true)),
        IntSuffix::I16 => Option::Some((16u32, true)),
        IntSuffix::I32 => Option::Some((32u32, true)),
        IntSuffix::I64 | IntSuffix::Isize => Option::Some((64u32, true)),
    }
}

/// `true` when `(-1)^neg * value(limbs)` is representable in a `bits`-wide integer.
pub fn limbs_in_range(limbs: &[u64], neg: bool, bits: u32, signed: bool) -> bool {
    let n = limbs_bit_len(limbs);
    if !signed {
        return (!neg || n == 0u32) && n <= bits;
    }
    if n < bits {
        return true;
    }
    neg && n == bits && limbs_is_pow2(limbs)
}

// ---- Source Types -----------------------------------------------------------------------------------

/// Source-level type of a specification expression, as far as obligation emission needs it.
#[derive(Copy, Eq)]
pub enum SrcTy {
    /// Not inferred: width-dependent operators fail closed.
    Unknown,
    /// Unsuffixed integer literal (or literal-only arithmetic).
    Lit,
    Bool,
    Nat,
    Int,
    /// Machine integer `(bits, signed)`; `usize`/`isize` are 64 bits.
    Word(u32, bool),
    /// User struct or enum, index into `SrcIndex::decls`.
    Named(usize),
    /// Sequence `(element type, len_is_usize)`.
    Seq(TypeId, bool),
    Opt(TypeId),
    /// Tuple type of arity >= 2.
    Tup(TypeId),
    /// Pure function value of the given `ghost fn` type.
    Fn(TypeId),
    /// Built-in map `(key type, value type)`, a function `K -> Option V`.
    Map(TypeId, TypeId),
    /// Built-in set of the given element type, a predicate `T -> Prop`.
    Set(TypeId),
}

/// A name in scope with its source type.
pub struct SrcBind {
    pub name: String,
    pub ty: SrcTy,
}

impl Drop for SrcBind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SrcBind { name, ty: _ } = self;
        let _ = name;
    }
}

/// One case of a spec `match` as `lower_match_expr` compiles it.
pub struct SrcCase {
    pub body: ExprId,
    pub binds: Vec<SrcBind>,
}

impl Drop for SrcCase {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SrcCase { body: _, binds } = self;
        let _ = binds;
    }
}

/// A constructor of a declaration: its short name and its fields' default names and types.
pub struct SrcCtor {
    pub name: String,
    pub fields: Vec<SrcBind>,
}

impl Drop for SrcCtor {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SrcCtor { name, fields } = self;
        let _ = (name, fields);
    }
}

/// The declared field names of a constructor, in order.
fn bind_names(fields: &[SrcBind]) -> Vec<String> with Alloc {
    let mut out = Vec::<String>::with_capacity(fields.len());
    for i in 0usize..fields.len() {
        out.push(fields[i].name.clone());
    }
    out
}

pub struct SrcTypeDecl {
    pub name: String,
    pub item_id: u32,
}
impl Drop for SrcTypeDecl {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SrcTypeDecl { name, item_id: _ } = self;
        let _ = name;
    }
}

/// Declaration index over every parsed file, used to read source types back from the AST.
pub struct SrcIndex {
    pub decls: Vec<SrcTypeDecl>,
    pub decl_by_name: HashMap<String, usize>,
    pub aliases: HashMap<String, TypeId>,
    /// Aliases taking parameters: a use would read its arguments as whatever the parameter names mean.
    pub generic_aliases: HashMap<String, bool>,
    /// Free and associated constant name -> declared type.
    pub consts: HashMap<String, TypeId>,
    /// `name` or `SelfTy::name` -> single return type.
    pub fn_rets: HashMap<String, TypeId>,
    /// `SelfTy::name` -> index of `SelfTy` in `decls`.
    pub fn_self: HashMap<String, usize>,
    /// `Enum::Variant` -> index of `Enum` in `decls`.
    pub variants: HashMap<String, usize>,
    /// `name` or `SelfTy::name` -> declared parameter types (excluding `self`).
    pub fn_params: HashMap<String, Vec<TypeId>>,
    /// Functions taking `self`.
    pub fn_has_self: HashMap<String, bool>,
    /// What `Self` stands for in the item being elaborated; empty outside `impl`.
    pub cur_self: String,
}

impl Drop for SrcIndex {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SrcIndex { decls, decl_by_name, aliases, generic_aliases, consts, fn_rets, fn_self, variants, fn_params, fn_has_self, cur_self } = self;
        let _ = (decls, decl_by_name, aliases, generic_aliases, consts, fn_rets, fn_self, variants, fn_params, fn_has_self, cur_self);
    }
}

/// Adds `case` unless an equal one is there: a catch-all arm over constructors without fields
/// would otherwise be typed once per constructor, at every level of nesting.
fn push_case(cases: &mut Vec<SrcCase>, case: SrcCase) with Alloc {
    for i in 0usize..cases.len() {
        if cases[i].body.index() == case.body.index() && cases[i].binds.len() == case.binds.len() {
            let mut same = true;
            for k in 0usize..case.binds.len() {
                if cases[i].binds[k].ty != case.binds[k].ty || !str_eq(cases[i].binds[k].name.as_str(), case.binds[k].name.as_str()) {
                    same = false;
                }
            }
            if same {
                return;
            }
        }
    }
    cases.push(case);
}

fn push_binds(env: &mut Vec<SrcBind>, binds: &Vec<SrcBind>) with Alloc {
    for i in 0usize..binds.len() {
        env.push(SrcBind { name: binds[i].name.clone(), ty: binds[i].ty });
    }
}

/// Names the unnamed (tuple) fields `f0`, `f1`, ... as the emitted inductive does.
fn name_tuple_fields(fields: &mut Vec<SrcBind>) with Alloc + div {
    for i in 0usize..fields.len() {
        if fields[i].name.as_str().len() == 0usize {
            let ty = fields[i].ty;
            let mut name = String::from_str("f");
            let mut place = 1usize;
            while i / place >= 10usize decreases i / place {
                place *= 10usize;
            }
            while place > 0usize decreases place {
                if let Option::Some(c) = char::from_u32(48u32 + u32::truncate((i / place) % 10usize)) {
                    name.push(c);
                }
                place /= 10usize;
            }
            fields[i] = SrcBind { name, ty };
        }
    }
}

fn join_path(prev: &str, last: &str) -> String with Alloc {
    let mut full = String::from_str(prev);
    full.push_str("::");
    full.push_str(last);
    full
}

fn ret_type_of(f: &FnItem) -> Option<TypeId> {
    match &f.tail.ret {
        Option::Some(RetTypeAst::Unnamed(t)) => Option::Some(*t),
        Option::Some(RetTypeAst::Named(rs, _)) => {
            if rs.len() == 1usize { Option::Some(rs[0usize].ty) } else { Option::None }
        }
        Option::None => Option::None,
    }
}

/// `seq` when it is a sequence type (known from the expression itself), else `want`.
pub fn seq_or(seq: SrcTy, want: SrcTy) -> SrcTy {
    match seq {
        SrcTy::Seq(t, u) => SrcTy::Seq(t, u),
        _ => want,
    }
}

/// `true` when a value of source type `src` is always representable in `(bits, signed)`.
pub fn src_within(src: SrcTy, bits: u32, signed: bool) -> bool {
    match src {
        SrcTy::Word(b, s) => (s == signed && b <= bits) || (!s && signed && b < bits),
        _ => false,
    }
}

fn src_is_weak(a: SrcTy) -> bool {
    match a {
        SrcTy::Unknown | SrcTy::Lit => true,
        _ => false,
    }
}

/// Source type of `a op b` for `+ - * / %`: the operands' machine type (a literal, or an operand of
/// unknown type, takes it), or mathematics on `Nat` and `Int`. `Unknown` for the mixes
/// `arith_type` refuses.
pub fn arith_src(op: BinOp, a: SrcTy, b: SrcTy) -> SrcTy {
    if let SrcTy::Word(_, _) = a {
        return if src_is_weak(b) || b == a { a } else { SrcTy::Unknown };
    }
    if let SrcTy::Word(_, _) = b {
        return if src_is_weak(a) { b } else { SrcTy::Unknown };
    }
    if a == SrcTy::Lit && b == SrcTy::Lit {
        return SrcTy::Lit;
    }
    if !is_math_src(a) || !is_math_src(b) {
        return SrcTy::Unknown;
    }
    // `Nat` is closed under every operator except `-`, whose difference is exact.
    if op != BinOp::Sub && a != SrcTy::Int && b != SrcTy::Int { SrcTy::Nat } else { SrcTy::Int }
}

fn is_math_src(a: SrcTy) -> bool {
    match a {
        SrcTy::Nat | SrcTy::Int | SrcTy::Lit => true,
        _ => false,
    }
}

/// Source type of `-a` (the machine negation of a signed word).
fn neg_src(a: SrcTy) -> SrcTy {
    match a {
        SrcTy::Lit => a,
        SrcTy::Word(_, true) => a,
        SrcTy::Nat | SrcTy::Int => SrcTy::Int,
        _ => SrcTy::Unknown,
    }
}

/// Source type of a join of two branches.
pub fn src_join(a: SrcTy, b: SrcTy) -> SrcTy {
    if src_is_weak(a) {
        return if b == SrcTy::Unknown { a } else { b };
    }
    if src_is_weak(b) {
        return a;
    }
    match (a, b) {
        (SrcTy::Word(wa, sa), SrcTy::Word(wb, sb)) => {
            if sa == sb { SrcTy::Word(if wa >= wb { wa } else { wb }, sa) } else { SrcTy::Int }
        }
        _ => a,
    }
}

impl SrcIndex {
    pub fn empty() -> SrcIndex with Alloc {
        SrcIndex {
            decls: Vec::new(),
            decl_by_name: HashMap::new(),
            aliases: HashMap::new(),
            generic_aliases: HashMap::new(),
            consts: HashMap::new(),
            fn_rets: HashMap::new(),
            fn_self: HashMap::new(),
            variants: HashMap::new(),
            fn_params: HashMap::new(),
            fn_has_self: HashMap::new(),
            cur_self: String::new(),
        }
    }

    /// Path segments with a leading `Self` replaced by the type it stands for.
    fn expr_segs(&self, srcs: &[String], p: &TypePathAst) -> Vec<String> with Alloc {
        let mut segs = type_path_segs(srcs, p);
        if segs.len() > 1usize && str_eq(segs[0usize].as_str(), "Self") && !self.cur_self.is_empty() {
            segs[0usize] = self.cur_self.clone();
        }
        segs
    }

    /// Indexes declarations in the same order `spec_ast` does (first declaration wins).
    pub fn build(srcs: &[String], files: &[AstFile], ast: &AstArena) -> SrcIndex with Alloc {
        let mut ix = SrcIndex::empty();
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for ii in 0u32..items.len() {
                let item_id = items.at(ii);
                let it = (&ast.items.as_slice()[(item_id).as_usize()]);
                match &it.kind {
                    ItemKind::Struct(s) => ix.add_decl(decl_ident_str(srcs, s.name), item_id.index()),
                    ItemKind::Enum(e) => {
                        let ename = decl_ident_str(srcs, e.name);
                        ix.add_decl(ename.clone(), item_id.index());
                        if let Option::Some(d) = ix.decl_by_name.get(&ename) {
                            let dv = *d;
                            for vi in 0usize..e.variants.len() {
                                let vn = decl_ident_str(srcs, e.variants[vi].name);
                                let full = join_path(ename.as_str(), vn.as_str());
                                if !ix.variants.contains_key(&full) {
                                    let _ = ix.variants.insert(full, dv);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        // A name stands for the same declaration here as in `spec_ast`, which lowers only functions
        // with bodies (free or in an inherent impl) and consts, first declaration first, and falls
        // back to `#[kernel]` ghost functions for the names none of them take.
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for ii in 0u32..items.len() {
                let item_id = items.at(ii);
                let it = (&ast.items.as_slice()[(item_id).as_usize()]);
                match &it.kind {
                    ItemKind::TypeAlias(ta) => {
                        if let Option::Some(aliased) = ta.aliased {
                            let name = decl_ident_str(srcs, ta.name);
                            if ta.generics.len() == 0usize {
                                let _ = ix.aliases.insert(name, aliased);
                            } else {
                                let _ = ix.generic_aliases.insert(name, true);
                            }
                        }
                    }
                    ItemKind::Const(c) => ix.add_const(decl_ident_str(srcs, c.name), c.ty),
                    ItemKind::Fn(f) => {
                        if f.body.is_some() {
                            ix.add_fn(decl_ident_str(srcs, f.name), f);
                        }
                    }
                    ItemKind::Impl(imp) => {
                        if imp.trait_ty.is_some() {
                            continue;
                        }
                        let self_name = match &ast.types.as_slice()[(imp.self_ty).as_usize()].kind {
                            TypeKind::Path { path, .. } => type_path_last(srcs, path),
                            _ => String::new(),
                        };
                        let self_decl = match ix.decl_by_name.get(&self_name) {
                            Option::Some(d) => Option::Some(*d),
                            Option::None => Option::None,
                        };
                        for mi in 0usize..imp.members.len() {
                            if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                                let full = join_path(self_name.as_str(), decl_ident_str(srcs, f.name).as_str());
                                if f.body.is_none() {
                                    // A `#[kernel]` method has no body, but its declared result
                                    // type types its calls.
                                    if attrs_name(srcs, ast, imp.members[mi].meta.attrs, "kernel") {
                                        ix.add_result(full, self_decl, f);
                                    }
                                    continue;
                                }
                                if let Option::Some(d) = self_decl {
                                    let _ = ix.fn_self.insert(full.clone(), d);
                                }
                                ix.add_fn(full, f);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for ii in 0u32..items.len() {
                let item_id = items.at(ii);
                let it = (&ast.items.as_slice()[(item_id).as_usize()]);
                if let ItemKind::Fn(f) = &it.kind {
                    if f.body.is_none() && it.mods.ghost_span.is_some() && item_has_attr(srcs, ast, it, "kernel") {
                        ix.add_fn(decl_ident_str(srcs, f.name), f);
                    }
                }
            }
        }
        ix
    }

    fn add_result(&mut self, name: String, self_decl: Option<usize>, f: &FnItem) with Alloc {
        if !self.fn_params.contains_key(&name) && !self.consts.contains_key(&name) {
            if let Option::Some(t) = ret_type_of(f) {
                if let Option::Some(d) = self_decl {
                    let _ = self.fn_self.insert(name.clone(), d);
                }
                let _ = self.fn_rets.insert(name, t);
            }
        }
    }

    fn add_fn(&mut self, name: String, f: &FnItem) with Alloc {
        if !self.fn_params.contains_key(&name) && !self.consts.contains_key(&name) {
            let mut tys = Vec::<TypeId>::with_capacity(f.params.params.len());
            for i in 0usize..f.params.params.len() {
                tys.push(f.params.params[i].ty);
            }
            if let Option::Some(t) = ret_type_of(f) {
                let _ = self.fn_rets.insert(name.clone(), t);
            }
            let _ = self.fn_has_self.insert(name.clone(), f.params.self_param.is_some());
            let _ = self.fn_params.insert(name, tys);
        }
    }

    /// Records the signature of a trait-impl method a law's statement is about.
    pub fn add_trait_method(&mut self, full: String, self_decl: Option<usize>, f: &FnItem) with Alloc {
        if self.fn_params.get(&full).is_some() { return; }
        if let Option::Some(d) = self_decl {
            let _ = self.fn_self.insert(full.clone(), d);
        }
        self.add_fn(full, f);
    }

    /// Source type of `self` in the method `full`.
    pub fn self_src(&self, full: &String) -> SrcTy {
        match self.fn_self.get(full) {
            Option::Some(d) => SrcTy::Named(*d),
            Option::None => SrcTy::Unknown,
        }
    }

    /// Source type of the `i`-th argument of `full`, counting `self` as argument 0.
    pub fn param_src(&self, srcs: &[String], ast: &AstArena, full: &String, i: usize) -> SrcTy with Alloc + div {
        let mut k = i;
        if let Option::Some(h) = self.fn_has_self.get(full) {
            if *h {
                if k == 0usize {
                    return self.self_src(full);
                }
                k -= 1usize;
            }
        }
        match self.fn_params.get(full) {
            Option::Some(tys) => {
                if k >= tys.len() {
                    return SrcTy::Unknown;
                }
                let t = tys[k];
                self.src_of_type(srcs, ast, t, self.self_src(full), 32u32)
            }
            Option::None => SrcTy::Unknown,
        }
    }

    /// Source return type of the function `full`.
    pub fn result_src(&self, srcs: &[String], ast: &AstArena, full: &String) -> SrcTy with Alloc + div {
        match self.ret_src(srcs, ast, full) {
            Option::Some(t) => t,
            Option::None => SrcTy::Unknown,
        }
    }

    /// Source type of field `i` of variant `vname` of `decl` (`vname` = struct name for structs).
    pub fn ctor_field_src(&self, srcs: &[String], ast: &AstArena, d: usize, vname: &str, i: usize) -> SrcTy with Alloc + div {
        let mut tys = Vec::<SrcBind>::new();
        self.variant_fields(srcs, ast, d, vname, &mut tys);
        if i < tys.len() { tys[i].ty } else { SrcTy::Unknown }
    }

    fn add_decl(&mut self, name: String, item_id: u32) with Alloc {
        if !self.decl_by_name.contains_key(&name) {
            let n = self.decls.len();
            let _ = self.decl_by_name.insert(name.clone(), n);
            self.decls.push(SrcTypeDecl { name, item_id });
        }
    }

    fn add_const(&mut self, name: String, ty: TypeId) with Alloc {
        if !self.consts.contains_key(&name) && !self.fn_params.contains_key(&name) {
            let _ = self.consts.insert(name, ty);
        }
    }

    /// Index of the declared type named `name`, if any.
    pub fn decl_of(&self, name: &str) -> Option<usize> with Alloc {
        match self.decl_by_name.get(&String::from_str(name)) {
            Option::Some(d) => Option::Some(*d),
            Option::None => Option::None,
        }
    }

    /// The `i`-th generic type argument of the last path segment.
    fn garg(&self, path: &TypePathAst, i: usize) -> Option<TypeId> {
        if path.segs.is_empty() {
            return Option::None;
        }
        if let Option::Some(args) = &path.segs[path.segs.len() - 1usize].args {
            let mut seen = 0usize;
            for ai in 0usize..args.len() {
                if let GenericArgAst::TypeOrRow(ts, _) = &args[ai] {
                    if ts.len() == 1usize {
                        if seen == i {
                            return Option::Some(ts[0usize]);
                        }
                        seen += 1usize;
                    }
                }
            }
        }
        Option::None
    }

    /// Source type of the type expression `tid`; `self_ty` resolves `Self`.
    pub fn src_of_type(&self, srcs: &[String], ast: &AstArena, tid: TypeId, self_ty: SrcTy, limit: u32) -> SrcTy with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return SrcTy::Unknown;
        }
        let next = limit - 1u32;
        match &ast.types.as_slice()[(tid).as_usize()].kind {
            // An address: nothing about the pointee is known of it.
            TypeKind::RawPtr { .. } => SrcTy::Unknown,
            TypeKind::Ref { inner, .. } => {
                if let TypeKind::Slice(elem) = &ast.types.as_slice()[(*inner).as_usize()].kind {
                    return SrcTy::Seq(*elem, true);
                }
                self.src_of_type(srcs, ast, *inner, self_ty, next)
            }
            TypeKind::Slice(elem) => SrcTy::Seq(*elem, true),
            TypeKind::Array(elem, _) => SrcTy::Seq(*elem, true),
            TypeKind::Tuple(elems) => {
                if elems.len() == 1usize {
                    self.src_of_type(srcs, ast, elems[0usize], self_ty, next)
                } else if elems.is_empty() {
                    SrcTy::Unknown
                } else {
                    SrcTy::Tup(tid)
                }
            }
            TypeKind::GhostFn { .. } => SrcTy::Fn(tid),
            TypeKind::Path { path, .. } => {
                let last = type_path_last(srcs, path);
                let s = last.as_str();
                if str_eq(s, "Self") {
                    return self_ty;
                }
                if let Option::Some((bits, signed)) = machine_int(s) {
                    return SrcTy::Word(bits, signed);
                }
                if str_eq(s, "Nat") {
                    return SrcTy::Nat;
                }
                if str_eq(s, "Int") {
                    return SrcTy::Int;
                }
                if str_eq(s, "bool") || str_eq(s, "Prop") {
                    return SrcTy::Bool;
                }
                if str_eq(s, "Seq") || str_eq(s, "List") || str_eq(s, "Vec") {
                    return match self.garg(path, 0usize) {
                        Option::Some(g) => SrcTy::Seq(g, str_eq(s, "Vec")),
                        Option::None => SrcTy::Unknown,
                    };
                }
                if str_eq(s, "Option") {
                    return match self.garg(path, 0usize) {
                        Option::Some(g) => SrcTy::Opt(g),
                        Option::None => SrcTy::Unknown,
                    };
                }
                // The built-in collections, as `lower_type` translates them.
                if str_eq(s, "Map") || str_eq(s, "HashMap") {
                    if let (Option::Some(k), Option::Some(v)) = (self.garg(path, 0usize), self.garg(path, 1usize)) {
                        return SrcTy::Map(k, v);
                    }
                }
                if str_eq(s, "Set") {
                    if let Option::Some(g) = self.garg(path, 0usize) {
                        return SrcTy::Set(g);
                    }
                }
                if str_eq(s, "Box") || str_eq(s, "Ghost") {
                    return match self.garg(path, 0usize) {
                        Option::Some(g) => self.src_of_type(srcs, ast, g, self_ty, next),
                        Option::None => SrcTy::Unknown,
                    };
                }
                if self.generic_aliases.contains_key(&last) {
                    return SrcTy::Unknown;
                }
                if let Option::Some(al) = self.aliases.get(&last) {
                    let a = *al;
                    return self.src_of_type(srcs, ast, a, self_ty, next);
                }
                match self.decl_of(s) {
                    Option::Some(d) => SrcTy::Named(d),
                    Option::None => SrcTy::Unknown,
                }
            }
            _ => SrcTy::Unknown,
        }
    }

    /// Source type named by the target of an `as` cast (type aliases resolved).
    pub fn cast_target(&self, srcs: &[String], ast: &AstArena, target: &UsePath) -> SrcTy with Alloc + div {
        let last = if target.segs.is_empty() {
            String::new()
        } else {
            path_seg_str(srcs, target.segs[target.segs.len() - 1usize])
        };
        let s = last.as_str();
        if let Option::Some((bits, signed)) = machine_int(s) {
            return SrcTy::Word(bits, signed);
        }
        if str_eq(s, "Nat") || str_eq(s, "char") {
            return SrcTy::Nat;
        }
        if str_eq(s, "Int") {
            return SrcTy::Int;
        }
        match self.aliases.get(&last) {
            Option::Some(al) => {
                let a = *al;
                self.src_of_type(srcs, ast, a, SrcTy::Unknown, 32u32)
            }
            Option::None => SrcTy::Unknown,
        }
    }

    /// Source type of the `i`-th element of a tuple or tuple struct.
    /// Source type of the elements of a sequence of source type `seq`.
    pub fn elem_src(&self, srcs: &[String], ast: &AstArena, seq: SrcTy, self_ty: SrcTy) -> SrcTy with Alloc + div {
        match seq {
            SrcTy::Seq(t, _) => self.src_of_type(srcs, ast, t, self_ty, 32u32),
            _ => SrcTy::Unknown,
        }
    }

    /// Source type of the result of a function value of source type `f`.
    pub fn fn_ret_src(&self, srcs: &[String], ast: &AstArena, f: SrcTy, self_ty: SrcTy) -> SrcTy with Alloc + div {
        match f {
            SrcTy::Fn(t) => {
                if let TypeKind::GhostFn { params: _, ret } = &ast.types.as_slice()[(t).as_usize()].kind {
                    return self.src_of_type(srcs, ast, *ret, self_ty, 32u32);
                }
                SrcTy::Unknown
            }
            // A map or set is the function it lowers to.
            SrcTy::Map(_, v) => SrcTy::Opt(v),
            SrcTy::Set(_) => SrcTy::Bool,
            _ => SrcTy::Unknown,
        }
    }

    /// Source type of parameter `i` of a function value of source type `f`.
    pub fn fn_param_src(&self, srcs: &[String], ast: &AstArena, f: SrcTy, i: usize, self_ty: SrcTy) -> SrcTy with Alloc + div {
        let param = match f {
            SrcTy::Map(k, _) if i == 0usize => Option::Some(k),
            SrcTy::Set(t) if i == 0usize => Option::Some(t),
            _ => fn_param_type(ast, f, i),
        };
        match param {
            Option::Some(t) => self.src_of_type(srcs, ast, t, self_ty, 32u32),
            Option::None => SrcTy::Unknown,
        }
    }

    /// The type a closure body fills: its declared result, else that of the expected function type.
    pub fn closure_result_src(&self, srcs: &[String], ast: &AstArena, body: &ClosureBody, want: SrcTy, self_ty: SrcTy) -> SrcTy with Alloc + div {
        match body {
            ClosureBody::TypedBlock { ret: RetTypeAst::Unnamed(t), .. } => self.src_of_type(srcs, ast, *t, self_ty, 32u32),
            _ => self.fn_ret_src(srcs, ast, want, self_ty),
        }
    }

    pub fn tup_elem(&self, srcs: &[String], ast: &AstArena, src: SrcTy, i: usize) -> SrcTy with Alloc + div {
        match src {
            SrcTy::Tup(tid) => {
                if let TypeKind::Tuple(elems) = &ast.types.as_slice()[(tid).as_usize()].kind {
                    if i < elems.len() {
                        return self.src_of_type(srcs, ast, elems[i], SrcTy::Unknown, 32u32);
                    }
                }
                SrcTy::Unknown
            }
            SrcTy::Named(d) => {
                let it = (&ast.items.as_slice()[self.decls[d].item_id as usize]);
                if let ItemKind::Struct(s) = &it.kind {
                    if let StructBodyAst::Tuple(fs) = &s.body {
                        if i < fs.len() {
                            return self.src_of_type(srcs, ast, fs[i].ty, src, 32u32);
                        }
                    }
                }
                SrcTy::Unknown
            }
            _ => SrcTy::Unknown,
        }
    }

    fn body_field(&self, srcs: &[String], ast: &AstArena, body: &StructBodyAst, fname: &str, self_ty: SrcTy) -> SrcTy with Alloc + div {
        match body {
            StructBodyAst::Record(fields) => {
                for i in 0usize..fields.len() {
                    if let FieldDeclAst::Field { name, ty, .. } = &fields[i] {
                        if str_eq(decl_ident_str(srcs, *name).as_str(), fname) {
                            return self.src_of_type(srcs, ast, *ty, self_ty, 32u32);
                        }
                    }
                }
                SrcTy::Unknown
            }
            _ => SrcTy::Unknown,
        }
    }

    /// Source type of the named field `fname` of struct type `src`.
    pub fn field(&self, srcs: &[String], ast: &AstArena, src: SrcTy, fname: &str) -> SrcTy with Alloc + div {
        if let SrcTy::Named(d) = src {
            let it = (&ast.items.as_slice()[self.decls[d].item_id as usize]);
            if let ItemKind::Struct(s) = &it.kind {
                return self.body_field(srcs, ast, &s.body, fname, src);
            }
        }
        SrcTy::Unknown
    }

    /// Source types of the payload of variant `vname` of enum (or struct) `decl`, positionally and
    /// by field name.
    fn variant_fields(&self, srcs: &[String], ast: &AstArena, d: usize, vname: &str, out: &mut Vec<SrcBind>) with Alloc + div {
        let it = (&ast.items.as_slice()[self.decls[d].item_id as usize]);
        match &it.kind {
            ItemKind::Enum(e) => {
                for vi in 0usize..e.variants.len() {
                    if str_eq(decl_ident_str(srcs, e.variants[vi].name).as_str(), vname) {
                        self.body_fields(srcs, ast, &e.variants[vi].body, SrcTy::Named(d), out);
                    }
                }
            }
            ItemKind::Struct(s) => self.body_fields(srcs, ast, &s.body, SrcTy::Named(d), out),
            _ => {}
        }
    }

    fn body_fields(&self, srcs: &[String], ast: &AstArena, body: &StructBodyAst, self_ty: SrcTy, out: &mut Vec<SrcBind>) with Alloc + div {
        match body {
            StructBodyAst::Record(fields) => {
                for i in 0usize..fields.len() {
                    if let FieldDeclAst::Field { name, ty, .. } = &fields[i] {
                        out.push(SrcBind { name: decl_ident_str(srcs, *name), ty: self.src_of_type(srcs, ast, *ty, self_ty, 32u32) });
                    }
                }
            }
            StructBodyAst::Tuple(fields) => {
                for i in 0usize..fields.len() {
                    out.push(SrcBind { name: String::new(), ty: self.src_of_type(srcs, ast, fields[i].ty, self_ty, 32u32) });
                }
            }
            StructBodyAst::Unit => {}
        }
    }

    pub fn opt_elem(&self, srcs: &[String], ast: &AstArena, scrut: SrcTy) -> SrcTy with Alloc + div {
        match scrut {
            SrcTy::Opt(t) => self.src_of_type(srcs, ast, t, SrcTy::Unknown, 32u32),
            _ => SrcTy::Unknown,
        }
    }

    /// The constructors of `decl` as the emitted inductive has them, each with the names its fields
    /// bind by default: a struct's only constructor is `mk`, and tuple fields are `f0`, `f1`, ...
    fn ctors(&self, srcs: &[String], ast: &AstArena, d: usize) -> Vec<SrcCtor> with Alloc + div {
        let mut out = Vec::<SrcCtor>::new();
        let it = (&ast.items.as_slice()[self.decls[d].item_id as usize]);
        match &it.kind {
            ItemKind::Struct(s) => {
                let mut fields = Vec::<SrcBind>::new();
                self.body_fields(srcs, ast, &s.body, SrcTy::Named(d), &mut fields);
                name_tuple_fields(&mut fields);
                out.push(SrcCtor { name: String::from_str("mk"), fields });
            }
            ItemKind::Enum(e) => {
                for vi in 0usize..e.variants.len() {
                    let mut fields = Vec::<SrcBind>::new();
                    self.body_fields(srcs, ast, &e.variants[vi].body, SrcTy::Named(d), &mut fields);
                    name_tuple_fields(&mut fields);
                    out.push(SrcCtor { name: decl_ident_str(srcs, e.variants[vi].name), fields });
                }
            }
            _ => {}
        }
        out
    }

    /// The cases `lower_match_expr` compiles a match into, each with the names it lowers the arm
    /// under. Those are not the names the source pattern suggests: constructor fields bind
    /// positionally, `_` and omitted fields bind the declared field name, an `Option` payload
    /// defaults to `x`, and a catch-all identifier binds nothing. `None` when the scrutinee's
    /// source type does not say how the match is compiled (the caller then fails closed).
    fn match_cases(&self, srcs: &[String], ast: &AstArena, scrutinee: ExprId, arms: IdRange<MatchArm>, env: &mut Vec<SrcBind>, self_ty: SrcTy, limit: u32) -> Option<Vec<SrcCase>> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Option::None;
        }
        let next = limit - 1u32;
        let mut cases = Vec::<SrcCase>::new();
        if let ExprKind::Tuple(args) = &ast.exprs.as_slice()[(scrutinee).as_usize()].kind {
            if args.len() == 2usize {
                let s0 = self.expr_src(srcs, ast, args[0usize].expr, env, self_ty, next);
                let s1 = self.expr_src(srcs, ast, args[1usize].expr, env, self_ty, next);
                let (SrcTy::Named(d0), SrcTy::Named(d1)) = (s0, s1) else {
                    return Option::None;
                };
                let c0s = self.ctors(srcs, ast, d0);
                let c1s = self.ctors(srcs, ast, d1);
                for i in 0usize..c0s.len() {
                    for j in 0usize..c1s.len() {
                        let decl0 = bind_names(c0s[i].fields.as_slice());
                        let decl1 = bind_names(c1s[j].fields.as_slice());
                        let Option::Some((body, p0, p1)) = find_ast_tuple2_arm(srcs, ast, arms, c0s[i].name.as_str(), c1s[j].name.as_str(), decl0.as_slice(), decl1.as_slice()) else {
                            return Option::None;
                        };
                        let mut binds = Vec::<SrcBind>::new();
                        for fi in 0usize..c0s[i].fields.len() {
                            if fi < p0.len() && !str_eq(p0[fi].as_str(), "_") {
                                binds.push(SrcBind { name: p0[fi].clone(), ty: c0s[i].fields[fi].ty });
                            }
                        }
                        for fi in 0usize..c1s[j].fields.len() {
                            if fi < p1.len() && !str_eq(p1[fi].as_str(), "_") {
                                binds.push(SrcBind { name: p1[fi].clone(), ty: c1s[j].fields[fi].ty });
                            }
                        }
                        push_case(&mut cases, SrcCase { body, binds });
                    }
                }
                return Option::Some(cases);
            }
        }
        let st = self.expr_src(srcs, ast, scrutinee, env, self_ty, next);
        match st {
            SrcTy::Opt(_) => {
                let Option::Some((none_body, _)) = find_ast_arm(srcs, ast, arms, "None", &[]) else {
                    return Option::None;
                };
                let payload = Vec::from([String::from_str("0")]);
                let Option::Some((some_body, names)) = find_ast_arm(srcs, ast, arms, "Some", payload.as_slice()) else {
                    return Option::None;
                };
                cases.push(SrcCase { body: none_body, binds: Vec::new() });
                let mut binds = Vec::<SrcBind>::new();
                if !names.is_empty() && !str_eq(names[0usize].as_str(), "_") {
                    binds.push(SrcBind { name: names[0usize].clone(), ty: self.opt_elem(srcs, ast, st) });
                }
                cases.push(SrcCase { body: some_body, binds });
            }
            SrcTy::Bool => {
                let Option::Some(f) = find_ast_bool_arm(ast, arms, false) else {
                    return Option::None;
                };
                let Option::Some(t) = find_ast_bool_arm(ast, arms, true) else {
                    return Option::None;
                };
                cases.push(SrcCase { body: f, binds: Vec::new() });
                cases.push(SrcCase { body: t, binds: Vec::new() });
            }
            SrcTy::Named(d) => {
                let cs = self.ctors(srcs, ast, d);
                for i in 0usize..cs.len() {
                    let decl = bind_names(cs[i].fields.as_slice());
                    let Option::Some((body, names)) = find_ast_arm(srcs, ast, arms, cs[i].name.as_str(), decl.as_slice()) else {
                        return Option::None;
                    };
                    let mut binds = Vec::<SrcBind>::new();
                    for fi in 0usize..cs[i].fields.len() {
                        if fi < names.len() && !str_eq(names[fi].as_str(), "_") {
                            binds.push(SrcBind { name: names[fi].clone(), ty: cs[i].fields[fi].ty });
                        }
                    }
                    push_case(&mut cases, SrcCase { body, binds });
                }
            }
            _ => return Option::None,
        }
        Option::Some(cases)
    }

    fn lookup(&self, env: &[SrcBind], name: &str) -> Option<SrcTy> {
        let mut i = env.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if str_eq(env[i].name.as_str(), name) {
                return Option::Some(env[i].ty);
            }
        }
        Option::None
    }

    fn path_src(&self, srcs: &[String], ast: &AstArena, p: &TypePathAst, env: &[SrcBind], self_ty: SrcTy) -> SrcTy with Alloc + div {
        let segs = self.expr_segs(srcs, p);
        if segs.is_empty() {
            return SrcTy::Unknown;
        }
        let last = segs[segs.len() - 1usize].as_str();
        if segs.len() == 1usize {
            if let Option::Some(t) = self.lookup(env, last) {
                return t;
            }
            return self.const_src(srcs, ast, last, self_ty);
        }
        let prev = segs[segs.len() - 2usize].as_str();
        // The built-in `MIN`, `MAX` and `BITS`; other such paths lower as constants.
        if let Option::Some((bits, signed)) = machine_int(prev) {
            if bits <= 64u32 {
                if str_eq(last, "MAX") || str_eq(last, "MIN") {
                    return SrcTy::Word(bits, signed);
                }
                if str_eq(last, "BITS") {
                    return SrcTy::Word(32u32, false);
                }
            }
        }
        let full = join_path(prev, last);
        if let Option::Some(d) = self.variants.get(&full) {
            return SrcTy::Named(*d);
        }
        if self.consts.contains_key(&full) {
            return self.const_src(srcs, ast, full.as_str(), self_ty);
        }
        self.const_src(srcs, ast, last, self_ty)
    }

    fn const_src(&self, srcs: &[String], ast: &AstArena, name: &str, self_ty: SrcTy) -> SrcTy with Alloc + div {
        match self.consts.get(&String::from_str(name)) {
            Option::Some(t) => {
                let tid = *t;
                self.src_of_type(srcs, ast, tid, self_ty, 32u32)
            }
            Option::None => SrcTy::Unknown,
        }
    }

    /// Return source type of the function `full` (`name` or `SelfTy::name`).
    fn ret_src(&self, srcs: &[String], ast: &AstArena, full: &String) -> Option<SrcTy> with Alloc + div {
        if let Option::Some(t) = self.fn_rets.get(full) {
            let tid = *t;
            let st = match self.fn_self.get(full) {
                Option::Some(d) => SrcTy::Named(*d),
                Option::None => SrcTy::Unknown,
            };
            return Option::Some(self.src_of_type(srcs, ast, tid, st, 32u32));
        }
        Option::None
    }

    fn call_src(&self, srcs: &[String], ast: &AstArena, callee: ExprId, env: &[SrcBind]) -> SrcTy with Alloc + div {
        if let ExprKind::Path(p) = &ast.exprs.as_slice()[(callee).as_usize()].kind {
            let segs = self.expr_segs(srcs, p);
            if segs.is_empty() {
                return SrcTy::Unknown;
            }
            let last = segs[segs.len() - 1usize].as_str();
            if segs.len() == 1usize {
                // A local shadows any function or type of the same name.
                if let Option::Some(bound) = self.lookup(env, last) {
                    return match bound {
                        SrcTy::Fn(f) => self.fn_ret_src(srcs, ast, SrcTy::Fn(f), SrcTy::Unknown),
                        _ => SrcTy::Unknown,
                    };
                }
            } else {
                let prev = segs[segs.len() - 2usize].as_str();
                if str_eq(last, "truncate") || str_eq(last, "narrow") {
                    if let Option::Some((bits, signed)) = machine_int(prev) {
                        return SrcTy::Word(bits, signed);
                    }
                }
                let full = join_path(prev, last);
                if let Option::Some(d) = self.variants.get(&full) {
                    return SrcTy::Named(*d);
                }
                if let Option::Some(t) = self.ret_src(srcs, ast, &full) {
                    return t;
                }
            }
            if let Option::Some(d) = self.decl_of(last) {
                return SrcTy::Named(d);
            }
            if let Option::Some(t) = self.ret_src(srcs, ast, &String::from_str(last)) {
                return t;
            }
        }
        SrcTy::Unknown
    }

    fn method_src(&self, srcs: &[String], ast: &AstArena, rt: SrcTy, m: &str) -> SrcTy with Alloc + div {
        if str_eq(m, "len") {
            return match rt {
                SrcTy::Seq(_, true) => SrcTy::Word(64u32, false),
                SrcTy::Seq(_, false) => SrcTy::Nat,
                _ => SrcTy::Unknown,
            };
        }
        if str_eq(m, "index_at") {
            return match rt {
                SrcTy::Seq(t, _) => self.src_of_type(srcs, ast, t, SrcTy::Unknown, 32u32),
                _ => SrcTy::Unknown,
            };
        }
        // Built-in `Map` and `Set` methods; others resolve to the declared `std` methods.
        match rt {
            SrcTy::Map(k, v) => {
                if str_eq(m, "get") || str_eq(m, "lookup") {
                    return SrcTy::Opt(v);
                }
                if str_eq(m, "insert") || str_eq(m, "view") {
                    return SrcTy::Map(k, v);
                }
                if str_eq(m, "contains_key") {
                    return SrcTy::Bool;
                }
                if let Option::Some(t) = self.ret_src(srcs, ast, &join_path("Map", m)) {
                    return t;
                }
                if let Option::Some(t) = self.ret_src(srcs, ast, &join_path("HashMap", m)) {
                    return t;
                }
            }
            SrcTy::Set(t) => {
                if str_eq(m, "insert") || str_eq(m, "view") {
                    return SrcTy::Set(t);
                }
                if str_eq(m, "contains") || str_eq(m, "subset") {
                    return SrcTy::Bool;
                }
                if let Option::Some(r) = self.ret_src(srcs, ast, &join_path("Set", m)) {
                    return r;
                }
            }
            _ => {}
        }
        // Sequence views and updates keep the element type (and give a `Nat` length).
        if let SrcTy::Seq(t, _) = rt {
            if str_eq(m, "view") || str_eq(m, "subrange") || str_eq(m, "push") || str_eq(m, "set")
                || str_eq(m, "swap") || str_eq(m, "append")
            {
                return SrcTy::Seq(t, false);
            }
        }
        if str_eq(m, "cast_unsigned") || str_eq(m, "cast_signed") {
            return match rt {
                SrcTy::Word(b, _) => SrcTy::Word(b, str_eq(m, "cast_signed")),
                _ => SrcTy::Unknown,
            };
        }
        if let SrcTy::Word(_, _) = rt {
            if str_eq(m, "wrapping_add") || str_eq(m, "wrapping_sub") || str_eq(m, "wrapping_mul")
                || str_eq(m, "wrapping_neg") || str_eq(m, "wrapping_shl") || str_eq(m, "wrapping_shr")
                || str_eq(m, "saturating_add") || str_eq(m, "saturating_sub") || str_eq(m, "saturating_mul")
                || str_eq(m, "min") || str_eq(m, "max") || str_eq(m, "clone") || str_eq(m, "pow")
            {
                return rt;
            }
        }
        // A power of a literal takes the machine type of its context.
        if str_eq(m, "pow") && (rt == SrcTy::Lit || rt == SrcTy::Nat || rt == SrcTy::Int) {
            return rt;
        }
        if (str_eq(m, "min") || str_eq(m, "max")) && (rt == SrcTy::Nat || rt == SrcTy::Int) {
            return rt;
        }
        // Identity methods, translated as their receiver.
        if str_eq(m, "clone") || str_eq(m, "copy") || str_eq(m, "as_slice") || str_eq(m, "as_str") {
            return rt;
        }
        if let SrcTy::Named(d) = rt {
            let full = join_path(self.decls[d].name.as_str(), m);
            if let Option::Some(t) = self.ret_src(srcs, ast, &full) {
                return t;
            }
        }
        if str_eq(m, "saturating_sub") || str_eq(m, "saturating_add") || str_eq(m, "saturating_mul") {
            return match rt {
                SrcTy::Nat => SrcTy::Nat,
                SrcTy::Int => SrcTy::Int,
                _ => SrcTy::Unknown,
            };
        }
        SrcTy::Unknown
    }

    /// Source type of expression `eid` under the bindings `env` (`env` is restored on return).
    pub fn expr_src(&self, srcs: &[String], ast: &AstArena, eid: ExprId, env: &mut Vec<SrcBind>, self_ty: SrcTy, limit: u32) -> SrcTy with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return SrcTy::Unknown;
        }
        let next = limit - 1u32;
        match &ast.exprs.as_slice()[(eid).as_usize()].kind {
            ExprKind::Lit(LitAst::Int { neg: _, data }) => match suffix_bits(data.suffix) {
                Option::Some((bits, signed)) => SrcTy::Word(bits, signed),
                Option::None => SrcTy::Lit,
            },
            ExprKind::Lit(LitAst::Bool(_)) => SrcTy::Bool,
            ExprKind::Path(p) => self.path_src(srcs, ast, p, env.as_slice(), self_ty),
            ExprKind::Unary { op, operand } => {
                let t = self.expr_src(srcs, ast, *operand, env, self_ty, next);
                match *op {
                    // `-<literal>` is itself a literal of the suffix type.
                    UnOp::Neg => match &ast.exprs.as_slice()[(*operand).as_usize()].kind {
                        ExprKind::Lit(LitAst::Int { neg: false, data: _ }) => t,
                        _ => neg_src(t),
                    },
                    _ => t,
                }
            }
            ExprKind::Binary { op, lhs, rhs } => match *op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    let a = self.expr_src(srcs, ast, *lhs, env, self_ty, next);
                    let b = self.expr_src(srcs, ast, *rhs, env, self_ty, next);
                    arith_src(*op, a, b)
                }
                BinOp::Shl | BinOp::Shr | BinOp::Append => self.expr_src(srcs, ast, *lhs, env, self_ty, next),
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    let a = self.expr_src(srcs, ast, *lhs, env, self_ty, next);
                    let b = self.expr_src(srcs, ast, *rhs, env, self_ty, next);
                    src_join(a, b)
                }
                _ => SrcTy::Bool,
            },
            ExprKind::Cast { expr: _, target } => self.cast_target(srcs, ast, target),
            ExprKind::Field { base, member, .. } => {
                let bt = self.expr_src(srcs, ast, *base, env, self_ty, next);
                self.field(srcs, ast, bt, span_to_string(srcs, *member).as_str())
            }
            ExprKind::TupleIndex { base, index, .. } => {
                let i = *index as usize;
                if let ExprKind::Tuple(args) = &ast.exprs.as_slice()[(*base).as_usize()].kind {
                    if i < args.len() {
                        return self.expr_src(srcs, ast, args[i].expr, env, self_ty, next);
                    }
                }
                let bt = self.expr_src(srcs, ast, *base, env, self_ty, next);
                self.tup_elem(srcs, ast, bt, i)
            }
            ExprKind::Index { base, .. } => match self.expr_src(srcs, ast, *base, env, self_ty, next) {
                SrcTy::Seq(t, _) => self.src_of_type(srcs, ast, t, SrcTy::Unknown, 32u32),
                _ => SrcTy::Unknown,
            },
            ExprKind::Call { callee, args } => {
                let t = self.call_src(srcs, ast, *callee, env.as_slice());
                // `Seq::cons(x, rest)` is a sequence like `rest`: `lang`, which declares it, is not
                // indexed.
                if t == SrcTy::Unknown && args.len() == 2usize && is_seq_cons(srcs, ast, *callee) {
                    if let SrcTy::Seq(elem, _) = self.expr_src(srcs, ast, args[1usize].expr, env, self_ty, next) {
                        return SrcTy::Seq(elem, false);
                    }
                }
                t
            }
            ExprKind::MethodCall { receiver, method, .. } => {
                let rt = self.expr_src(srcs, ast, *receiver, env, self_ty, next);
                self.method_src(srcs, ast, rt, span_to_string(srcs, *method).as_str())
            }
            ExprKind::Tuple(args) => {
                if args.len() == 1usize {
                    self.expr_src(srcs, ast, args[0usize].expr, env, self_ty, next)
                } else {
                    SrcTy::Unknown
                }
            }
            ExprKind::StructLit { path, .. } => {
                let segs = type_path_segs(srcs, path);
                if segs.len() >= 2usize {
                    let full = join_path(segs[segs.len() - 2usize].as_str(), segs[segs.len() - 1usize].as_str());
                    if let Option::Some(d) = self.variants.get(&full) {
                        return SrcTy::Named(*d);
                    }
                }
                match self.decl_of(type_path_last(srcs, path).as_str()) {
                    Option::Some(d) => SrcTy::Named(d),
                    Option::None => SrcTy::Unknown,
                }
            }
            ExprKind::Block(bid) => self.block_src(srcs, ast, *bid, env, self_ty, next),
            ExprKind::If { cond: _, then_block, else_expr } => {
                let a = self.block_src(srcs, ast, *then_block, env, self_ty, next);
                match else_expr {
                    Option::Some(ee) => src_join(a, self.expr_src(srcs, ast, *ee, env, self_ty, next)),
                    Option::None => a,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let Option::Some(cases) = self.match_cases(srcs, ast, *scrutinee, *arms, env, self_ty, next) else {
                    return SrcTy::Unknown;
                };
                let mut acc = SrcTy::Unknown;
                for i in 0usize..cases.len() {
                    let mark = env.len();
                    push_binds(env, &cases[i].binds);
                    let t = self.expr_src(srcs, ast, cases[i].body, env, self_ty, next);
                    env.truncate(mark);
                    acc = if i == 0usize { t } else { src_join(acc, t) };
                }
                acc
            }
            ExprKind::Quant { .. } => SrcTy::Bool,
            _ => SrcTy::Unknown,
        }
    }

    /// Pushes the names the `let` statements of block `bid` bind, as `lower_block_expr` binds them:
    /// a tuple pattern binds the identifier of each element, any other pattern only its own
    /// identifier (`_` when it is not one).
    pub fn block_binds(&self, srcs: &[String], ast: &AstArena, bid: BlockId, env: &mut Vec<SrcBind>, self_ty: SrcTy, limit: u32) with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let next = limit - 1u32;
        let b = (&ast.blocks.as_slice()[(bid).as_usize()]);
        for i in 0u32..b.stmts.len() {
            let st = (&ast.stmts.as_slice()[(b.stmts.at(i)).as_usize()]);
            if let StmtKind::Let { pat, ty, init, .. } = &st.kind {
                let ann = match ty {
                    Option::Some(tid) => self.src_of_type(srcs, ast, *tid, self_ty, 32u32),
                    Option::None => SrcTy::Unknown,
                };
                if let PatKind::Tuple(pelems) = &ast.pats.as_slice()[(*pat).as_usize()].kind {
                    let mut literal = false;
                    if let ExprKind::Tuple(args) = &ast.exprs.as_slice()[(*init).as_usize()].kind {
                        if pelems.len() == args.len() {
                            literal = true;
                            for pi in 0usize..pelems.len() {
                                if let PatElem::Pat { pat: sub, .. } = &pelems[pi] {
                                    let mut t = self.tup_elem(srcs, ast, ann, pi);
                                    if t == SrcTy::Unknown {
                                        t = self.expr_src(srcs, ast, args[pi].expr, env, self_ty, next);
                                    }
                                    env.push(SrcBind { name: pat_ident_name(srcs, ast, *sub), ty: t });
                                }
                            }
                        }
                    }
                    if !literal {
                        let rsrc = if ann != SrcTy::Unknown { ann } else { self.expr_src(srcs, ast, *init, env, self_ty, next) };
                        for pi in 0usize..pelems.len() {
                            if let PatElem::Pat { pat: sub, .. } = &pelems[pi] {
                                let t = self.tup_elem(srcs, ast, rsrc, pi);
                                env.push(SrcBind { name: pat_ident_name(srcs, ast, *sub), ty: t });
                            }
                        }
                    }
                } else {
                    let t = match ty {
                        Option::Some(_) => ann,
                        Option::None => self.expr_src(srcs, ast, *init, env, self_ty, next),
                    };
                    env.push(SrcBind { name: pat_ident_name(srcs, ast, *pat), ty: t });
                }
            }
        }
    }

    fn block_src(&self, srcs: &[String], ast: &AstArena, bid: BlockId, env: &mut Vec<SrcBind>, self_ty: SrcTy, limit: u32) -> SrcTy with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return SrcTy::Unknown;
        }
        let next = limit - 1u32;
        let b = (&ast.blocks.as_slice()[(bid).as_usize()]);
        match b.tail {
            Option::Some(tail) => {
                let mark = env.len();
                self.block_binds(srcs, ast, bid, env, self_ty, next);
                let t = self.expr_src(srcs, ast, tail, env, self_ty, next);
                env.truncate(mark);
                t
            }
            Option::None => SrcTy::Unknown,
        }
    }

    /// `true` when the value of `eid` is representable in `(bits, signed)` by construction (its
    /// value needs no range obligation when it flows into a slot of that type).
    pub fn fits(&self, srcs: &[String], ast: &AstArena, eid: ExprId, bits: u32, signed: bool, env: &mut Vec<SrcBind>, self_ty: SrcTy, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        let next = limit - 1u32;
        match &ast.exprs.as_slice()[(eid).as_usize()].kind {
            ExprKind::Lit(LitAst::Int { neg, data }) => match lit_limbs(srcs, *data) {
                Option::Some(l) => limbs_in_range(l.as_slice(), *neg, bits, signed),
                Option::None => false,
            },
            ExprKind::Unary { op, operand } => match *op {
                UnOp::Neg => {
                    if let ExprKind::Lit(LitAst::Int { neg, data }) = &ast.exprs.as_slice()[(*operand).as_usize()].kind {
                        return match lit_limbs(srcs, *data) {
                            Option::Some(l) => limbs_in_range(l.as_slice(), !*neg, bits, signed),
                            Option::None => false,
                        };
                    }
                    false
                }
                _ => self.fits(srcs, ast, *operand, bits, signed, env, self_ty, next),
            },
            ExprKind::Binary { op, lhs, rhs } => match *op {
                BinOp::Div => !signed && self.fits(srcs, ast, *lhs, bits, signed, env, self_ty, next),
                // Shifting right only moves a value towards 0 or -1.
                BinOp::Shr => self.fits(srcs, ast, *lhs, bits, signed, env, self_ty, next),
                BinOp::Rem => {
                    self.fits(srcs, ast, *lhs, bits, signed, env, self_ty, next)
                        || (!signed && self.fits(srcs, ast, *rhs, bits, signed, env, self_ty, next))
                }
                BinOp::BitAnd => {
                    !signed && (self.fits(srcs, ast, *lhs, bits, signed, env, self_ty, next)
                        || self.fits(srcs, ast, *rhs, bits, signed, env, self_ty, next))
                }
                BinOp::BitOr | BinOp::BitXor => {
                    !signed && self.fits(srcs, ast, *lhs, bits, signed, env, self_ty, next)
                        && self.fits(srcs, ast, *rhs, bits, signed, env, self_ty, next)
                }
                // Shifts are range-checked at the width of the left operand; a literal left
                // operand takes the width expected here.
                BinOp::Shl => {
                    let s = self.expr_src(srcs, ast, *lhs, env, self_ty, next);
                    s == SrcTy::Lit || s == SrcTy::Unknown || src_within(s, bits, signed)
                }
                _ => false,
            },
            ExprKind::Cast { expr, target } => match self.cast_target(srcs, ast, target) {
                SrcTy::Word(b, s) => src_within(SrcTy::Word(b, s), bits, signed),
                _ => self.fits(srcs, ast, *expr, bits, signed, env, self_ty, next),
            },
            ExprKind::MethodCall { receiver, method, .. } => {
                let m = span_to_string(srcs, *method);
                let s = m.as_str();
                if str_eq(s, "saturating_sub") || (!signed && str_eq(s, "min")) {
                    if self.fits(srcs, ast, *receiver, bits, signed, env, self_ty, next) {
                        return true;
                    }
                }
                src_within(self.expr_src(srcs, ast, eid, env, self_ty, next), bits, signed)
            }
            ExprKind::Block(bid) => self.block_fits(srcs, ast, *bid, bits, signed, env, self_ty, next),
            ExprKind::If { cond: _, then_block, else_expr } => {
                if !self.block_fits(srcs, ast, *then_block, bits, signed, env, self_ty, next) {
                    return false;
                }
                match else_expr {
                    Option::Some(ee) => self.fits(srcs, ast, *ee, bits, signed, env, self_ty, next),
                    Option::None => false,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let Option::Some(cases) = self.match_cases(srcs, ast, *scrutinee, *arms, env, self_ty, next) else {
                    return false;
                };
                for i in 0usize..cases.len() {
                    let mark = env.len();
                    push_binds(env, &cases[i].binds);
                    let ok = self.fits(srcs, ast, cases[i].body, bits, signed, env, self_ty, next);
                    env.truncate(mark);
                    if !ok {
                        return false;
                    }
                }
                true
            }
            _ => src_within(self.expr_src(srcs, ast, eid, env, self_ty, next), bits, signed),
        }
    }

    fn block_fits(&self, srcs: &[String], ast: &AstArena, bid: BlockId, bits: u32, signed: bool, env: &mut Vec<SrcBind>, self_ty: SrcTy, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        let next = limit - 1u32;
        let b = (&ast.blocks.as_slice()[(bid).as_usize()]);
        match b.tail {
            Option::Some(tail) => {
                let mark = env.len();
                self.block_binds(srcs, ast, bid, env, self_ty, next);
                let ok = self.fits(srcs, ast, tail, bits, signed, env, self_ty, next);
                env.truncate(mark);
                ok
            }
            Option::None => false,
        }
    }

    /// `true` when values of the type `tid` can hold machine integers (signed ones only, when
    /// `signed_only`). `self_ty` is the type written `Self`; an unknown `Self` counts as holding one.
    pub fn type_holds_machine(&self, srcs: &[String], ast: &AstArena, tid: TypeId, signed_only: bool, self_ty: Option<TypeId>, seen: &mut Vec<usize>, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        let next = limit - 1u32;
        match &ast.types.as_slice()[(tid).as_usize()].kind {
            TypeKind::Ref { inner, .. } | TypeKind::RawPtr { inner, .. } => self.type_holds_machine(srcs, ast, *inner, signed_only, self_ty, seen, next),
            TypeKind::Slice(elem) | TypeKind::Array(elem, _) => self.type_holds_machine(srcs, ast, *elem, signed_only, self_ty, seen, next),
            TypeKind::Tuple(elems) => {
                for i in 0usize..elems.len() {
                    if self.type_holds_machine(srcs, ast, elems[i], signed_only, self_ty, seen, next) {
                        return true;
                    }
                }
                false
            }
            TypeKind::GhostFn { params, ret } => {
                for i in 0usize..params.len() {
                    if self.type_holds_machine(srcs, ast, params[i], signed_only, self_ty, seen, next) {
                        return true;
                    }
                }
                self.type_holds_machine(srcs, ast, *ret, signed_only, self_ty, seen, next)
            }
            TypeKind::Path { path, .. } => {
                let last = type_path_last(srcs, path);
                let s = last.as_str();
                if let Option::Some((_, signed)) = machine_int(s) {
                    return signed || !signed_only;
                }
                if str_eq(s, "Self") {
                    return match self_ty {
                        Option::Some(t) => self.type_holds_machine(srcs, ast, t, signed_only, Option::None, seen, next),
                        Option::None => true,
                    };
                }
                if !path.segs.is_empty() {
                    if let Option::Some(args) = &path.segs[path.segs.len() - 1usize].args {
                        for ai in 0usize..args.len() {
                            if let GenericArgAst::TypeOrRow(ts, _) = &args[ai] {
                                for k in 0usize..ts.len() {
                                    if self.type_holds_machine(srcs, ast, ts[k], signed_only, self_ty, seen, next) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
                if self.generic_aliases.contains_key(&last) {
                    return true;
                }
                if let Option::Some(al) = self.aliases.get(&last) {
                    let a = *al;
                    return self.type_holds_machine(srcs, ast, a, signed_only, self_ty, seen, next);
                }
                if let Option::Some(d) = self.decl_of(s) {
                    return self.decl_holds_machine(srcs, ast, d, signed_only, seen, next);
                }
                false
            }
            _ => false,
        }
    }

    fn decl_holds_machine(&self, srcs: &[String], ast: &AstArena, d: usize, signed_only: bool, seen: &mut Vec<usize>, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        let next = limit - 1u32;
        for i in 0usize..seen.len() {
            if seen[i] == d {
                return false;
            }
        }
        seen.push(d);
        let it = (&ast.items.as_slice()[self.decls[d].item_id as usize]);
        match &it.kind {
            ItemKind::Struct(st) => self.body_holds_machine(srcs, ast, &st.body, signed_only, seen, next),
            ItemKind::Enum(en) => {
                for vi in 0usize..en.variants.len() {
                    if self.body_holds_machine(srcs, ast, &en.variants[vi].body, signed_only, seen, next) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn body_holds_machine(&self, srcs: &[String], ast: &AstArena, body: &StructBodyAst, signed_only: bool, seen: &mut Vec<usize>, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        let next = limit - 1u32;
        match body {
            StructBodyAst::Record(fields) => {
                for i in 0usize..fields.len() {
                    if let FieldDeclAst::Field { ty, .. } = &fields[i] {
                        if self.type_holds_machine(srcs, ast, *ty, signed_only, Option::None, seen, next) {
                            return true;
                        }
                    }
                }
                false
            }
            StructBodyAst::Tuple(fields) => {
                for i in 0usize..fields.len() {
                    if self.type_holds_machine(srcs, ast, fields[i].ty, signed_only, Option::None, seen, next) {
                        return true;
                    }
                }
                false
            }
            StructBodyAst::Unit => false,
        }
    }

    /// `true` when values of source type `src` can hold machine integers.
    pub fn src_holds_machine(&self, srcs: &[String], ast: &AstArena, src: SrcTy) -> bool with Alloc + div {
        let mut seen = Vec::<usize>::new();
        match src {
            SrcTy::Word(_, _) => true,
            SrcTy::Seq(t, _) | SrcTy::Opt(t) | SrcTy::Tup(t) | SrcTy::Fn(t) | SrcTy::Set(t) => {
                self.type_holds_machine(srcs, ast, t, false, Option::None, &mut seen, 32u32)
            }
            SrcTy::Map(k, v) => {
                self.type_holds_machine(srcs, ast, k, false, Option::None, &mut seen, 32u32)
                    || self.type_holds_machine(srcs, ast, v, false, Option::None, &mut seen, 32u32)
            }
            SrcTy::Named(d) => self.decl_holds_machine(srcs, ast, d, false, &mut seen, 32u32),
            _ => false,
        }
    }

    /// `true` when values of source type `src` can hold functions over or returning machine integers,
    /// whose parameters are only trusted where their applications are checked.
    pub fn src_holds_fn(&self, srcs: &[String], ast: &AstArena, src: SrcTy) -> bool with Alloc + div {
        let mut seen = Vec::<usize>::new();
        let mentions = match src {
            SrcTy::Fn(_) => true,
            SrcTy::Seq(t, _) | SrcTy::Opt(t) | SrcTy::Tup(t) => self.type_mentions_fn(srcs, ast, t, &mut seen, 32u32),
            SrcTy::Named(d) => self.decl_mentions_fn(srcs, ast, d, &mut seen, 32u32),
            _ => false,
        };
        mentions && self.src_holds_machine(srcs, ast, src)
    }

    fn type_mentions_fn(&self, srcs: &[String], ast: &AstArena, tid: TypeId, seen: &mut Vec<usize>, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        let next = limit - 1u32;
        match &ast.types.as_slice()[(tid).as_usize()].kind {
            TypeKind::GhostFn { .. } => true,
            TypeKind::Ref { inner, .. } | TypeKind::RawPtr { inner, .. } => self.type_mentions_fn(srcs, ast, *inner, seen, next),
            TypeKind::Slice(elem) | TypeKind::Array(elem, _) => self.type_mentions_fn(srcs, ast, *elem, seen, next),
            TypeKind::Tuple(elems) => {
                for i in 0usize..elems.len() {
                    if self.type_mentions_fn(srcs, ast, elems[i], seen, next) {
                        return true;
                    }
                }
                false
            }
            TypeKind::Path { path, .. } => {
                let last = type_path_last(srcs, path);
                if !path.segs.is_empty() {
                    if let Option::Some(args) = &path.segs[path.segs.len() - 1usize].args {
                        for ai in 0usize..args.len() {
                            if let GenericArgAst::TypeOrRow(ts, _) = &args[ai] {
                                for k in 0usize..ts.len() {
                                    if self.type_mentions_fn(srcs, ast, ts[k], seen, next) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
                if self.generic_aliases.contains_key(&last) {
                    return true;
                }
                if let Option::Some(al) = self.aliases.get(&last) {
                    let a = *al;
                    return self.type_mentions_fn(srcs, ast, a, seen, next);
                }
                match self.decl_of(last.as_str()) {
                    Option::Some(d) => self.decl_mentions_fn(srcs, ast, d, seen, next),
                    Option::None => false,
                }
            }
            _ => false,
        }
    }

    fn decl_mentions_fn(&self, srcs: &[String], ast: &AstArena, d: usize, seen: &mut Vec<usize>, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        let next = limit - 1u32;
        for i in 0usize..seen.len() {
            if seen[i] == d {
                return false;
            }
        }
        seen.push(d);
        let mut tys = Vec::<TypeId>::new();
        let it = (&ast.items.as_slice()[self.decls[d].item_id as usize]);
        match &it.kind {
            ItemKind::Struct(st) => body_types(&st.body, &mut tys),
            ItemKind::Enum(en) => {
                for vi in 0usize..en.variants.len() {
                    body_types(&en.variants[vi].body, &mut tys);
                }
            }
            _ => {}
        }
        for i in 0usize..tys.len() {
            if self.type_mentions_fn(srcs, ast, tys[i], seen, next) {
                return true;
            }
        }
        false
    }

    /// `true` when every value of source type `src` is a value of source type `want`: each machine
    /// integer position of `want` is filled from one of `src` that cannot exceed it, and functions
    /// inside `src` are only given arguments their parameters accept.
    pub fn src_compat(&self, srcs: &[String], ast: &AstArena, src: SrcTy, want: SrcTy, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        let wants_machine = self.src_holds_machine(srcs, ast, want);
        if !wants_machine && !self.src_holds_fn(srcs, ast, src) {
            return true;
        }
        if limit == 0u32 {
            return false;
        }
        let next = limit - 1u32;
        match want {
            SrcTy::Word(bits, signed) => src_within(src, bits, signed),
            SrcTy::Seq(w, _) => match src {
                SrcTy::Seq(s, _) => self.type_compat(srcs, ast, s, w, next),
                _ => false,
            },
            SrcTy::Opt(w) => match src {
                SrcTy::Opt(s) => self.type_compat(srcs, ast, s, w, next),
                _ => false,
            },
            SrcTy::Tup(w) => match src {
                SrcTy::Tup(s) => {
                    if let (TypeKind::Tuple(se), TypeKind::Tuple(we)) = (&ast.types.as_slice()[(s).as_usize()].kind, &ast.types.as_slice()[(w).as_usize()].kind) {
                        if se.len() != we.len() {
                            return false;
                        }
                        for i in 0usize..we.len() {
                            if !self.type_compat(srcs, ast, se[i], we[i], next) {
                                return false;
                            }
                        }
                        return true;
                    }
                    false
                }
                _ => false,
            },
            // Arguments flow from `want` into `src`, the result from `src` into `want`.
            SrcTy::Fn(w) => match src {
                SrcTy::Fn(s) => {
                    if let (TypeKind::GhostFn { params: sp, ret: sr }, TypeKind::GhostFn { params: wp, ret: wr }) =
                        (&ast.types.as_slice()[(s).as_usize()].kind, &ast.types.as_slice()[(w).as_usize()].kind)
                    {
                        if sp.len() != wp.len() {
                            return false;
                        }
                        for i in 0usize..wp.len() {
                            if !self.type_compat(srcs, ast, wp[i], sp[i], next) {
                                return false;
                            }
                        }
                        return self.type_compat(srcs, ast, *sr, *wr, next);
                    }
                    false
                }
                _ => false,
            },
            // Keys flow from `want` into `src`, values from `src` into `want`.
            SrcTy::Map(wk, wv) => match src {
                SrcTy::Map(sk, sv) => self.type_compat(srcs, ast, wk, sk, next) && self.type_compat(srcs, ast, sv, wv, next),
                _ => false,
            },
            SrcTy::Set(w) => match src {
                SrcTy::Set(s) => self.type_compat(srcs, ast, w, s, next),
                _ => false,
            },
            SrcTy::Named(d) => src == SrcTy::Named(d),
            _ => false,
        }
    }

    fn type_compat(&self, srcs: &[String], ast: &AstArena, a: TypeId, b: TypeId, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        let sa = self.src_of_type(srcs, ast, a, SrcTy::Unknown, 32u32);
        let sb = self.src_of_type(srcs, ast, b, SrcTy::Unknown, 32u32);
        self.src_compat(srcs, ast, sa, sb, limit - 1u32)
    }
}

/// The field types of a struct or variant body.
fn body_types(body: &StructBodyAst, out: &mut Vec<TypeId>) with Alloc {
    match body {
        StructBodyAst::Record(fields) => {
            for i in 0usize..fields.len() {
                if let FieldDeclAst::Field { ty, .. } = &fields[i] {
                    out.push(*ty);
                }
            }
        }
        StructBodyAst::Tuple(fields) => {
            for i in 0usize..fields.len() {
                out.push(fields[i].ty);
            }
        }
        StructBodyAst::Unit => {}
    }
}

/// The declared type of parameter `i` of a function value of source type `f`.
pub fn fn_param_type(ast: &AstArena, f: SrcTy, i: usize) -> Option<TypeId> {
    if let SrcTy::Fn(t) = f {
        if let TypeKind::GhostFn { params, ret: _ } = &ast.types.as_slice()[(t).as_usize()].kind {
            if i < params.len() {
                return Option::Some(params[i]);
            }
        }
    }
    Option::None
}

// ---- Patterns, Arms & Recursion Shape ---------------------------------------------------------------

/// `true` for a name, closure literal or borrow of one: forms that denote a function value itself.
pub fn names_value(ast: &AstArena, eid: ExprId) -> bool {
    match &ast.exprs.as_slice()[(eid).as_usize()].kind {
        ExprKind::Path(_) | ExprKind::Closure { .. } => true,
        ExprKind::Unary { op, operand: _ } => *op == UnOp::Ref || *op == UnOp::Deref,
        ExprKind::Tuple(args) => args.len() == 1usize,
        _ => false,
    }
}

/// `true` for forms whose value is produced by sub-expressions, which receive the expected type.
pub fn forwards_want(ast: &AstArena, eid: ExprId) -> bool {
    match &ast.exprs.as_slice()[(eid).as_usize()].kind {
        ExprKind::Block(_) | ExprKind::If { .. } | ExprKind::Match { .. } => true,
        ExprKind::Unary { op, operand: _ } => *op == UnOp::Ref || *op == UnOp::Deref,
        ExprKind::Tuple(args) => args.len() == 1usize,
        _ => false,
    }
}

/// Operands of a direct subtraction `a - b` (parentheses are transparent in the AST).
pub fn sub_operands(ast: &AstArena, eid: ExprId) -> Option<(ExprId, ExprId)> {
    if let ExprKind::Binary { op: BinOp::Sub, lhs, rhs } = &ast.exprs.as_slice()[(eid).as_usize()].kind {
        return Option::Some((*lhs, *rhs));
    }
    Option::None
}

/// The names an arm pattern binds for a constructor with fields `decl`, in declaration order (`_`
/// where it binds none), or `None` if the pattern is for another constructor.
pub fn pat_matches_ctor(
    srcs: &[String],
    ast: &AstArena,
    pat_id: PatId,
    ctor_short: &str,
    decl: &[String],
) -> Option<Vec<String>> with Alloc + div {
    let p = (&ast.pats.as_slice()[(pat_id).as_usize()]);
    match &p.kind {
        PatKind::Wild => Option::Some(Vec::new()),
        PatKind::Ident { name, subpat: Option::None, .. } => {
            let s = span_to_string(srcs, *name);
            if str_eq(s.as_str(), ctor_short) {
                Option::Some(Vec::new())
            } else {
                let bs = s.as_bytes();
                if !bs.is_empty() && bs[0usize] >= 65u8 && bs[0usize] <= 90u8 {
                    Option::None
                } else {
                    Option::Some(Vec::new())
                }
            }
        }
        PatKind::Path(ExprPathOrQual::Path(tp)) => {
            let last = type_path_last(srcs, tp);
            if str_eq(last.as_str(), ctor_short) {
                Option::Some(Vec::new())
            } else {
                Option::None
            }
        }
        PatKind::TupleStruct { path: ExprPathOrQual::Path(tp), elems } => {
            let last = type_path_last(srcs, tp);
            if str_eq(last.as_str(), ctor_short) {
                let mut names = Vec::<String>::with_capacity(elems.len());
                for i in 0usize..elems.len() {
                    match &elems[i] {
                        PatElem::Pat { pat, .. } => names.push(pat_ident_name(srcs, ast, *pat)),
                        // `..` skips the fields the patterns after it do not take.
                        PatElem::Rest { .. } => {
                            let after = elems.len() - 1usize - i;
                            while names.len() < decl.len() && after < decl.len() - names.len() decreases decl.len() - names.len() {
                                names.push(String::from_str("_"));
                            }
                        }
                    }
                }
                Option::Some(names)
            } else {
                Option::None
            }
        }
        PatKind::Struct { path: ExprPathOrQual::Path(tp), fields, .. } => {
            let last = type_path_last(srcs, tp);
            if str_eq(last.as_str(), ctor_short) {
                // Fields bind by name, in whatever order the pattern lists them.
                let mut names = Vec::<String>::with_capacity(decl.len());
                for di in 0usize..decl.len() {
                    let mut bound = String::from_str("_");
                    for i in 0usize..fields.len() {
                        if let FieldPatAst::Field { field_name, pat, .. } = &fields[i] {
                            if str_eq(span_to_string(srcs, *field_name).as_str(), decl[di].as_str()) {
                                bound = match pat {
                                    Option::Some(pid) => pat_ident_name(srcs, ast, *pid),
                                    Option::None => span_to_string(srcs, *field_name),
                                };
                            }
                        }
                    }
                    names.push(bound);
                }
                Option::Some(names)
            } else {
                Option::None
            }
        }
        PatKind::Or(alts) => {
            for i in 0usize..alts.len() {
                if let Option::Some(ns) = pat_matches_ctor(srcs, ast, alts[i], ctor_short, decl) {
                    return Option::Some(ns);
                }
            }
            Option::None
        }
        PatKind::Ref { inner, .. } => pat_matches_ctor(srcs, ast, *inner, ctor_short, decl),
        _ => Option::None,
    }
}

/// `true` for a pattern that binds at most a name and matches every value.
pub fn is_name_pat(ast: &AstArena, pat: PatId) -> bool {
    let mut cur = pat;
    let mut fuel = 16u32;
    while fuel > 0u32 decreases fuel {
        fuel -= 1u32;
        match &ast.pats.as_slice()[(cur).as_usize()].kind {
            PatKind::Wild => return true,
            PatKind::Ident { subpat: Option::None, .. } => return true,
            PatKind::Ref { inner, .. } => cur = *inner,
            _ => return false,
        }
    }
    false
}

/// Why a specification cannot read the statement `sid` of a block. The block is read as its tail
/// under its `let`s, so a statement that assigns, calls, asserts or leaves would be silently
/// dropped, and a `let` may bind only `_`, a name, or a flat tuple of these.
pub fn spec_stmt_refusal(ast: &AstArena, sid: StmtId) -> Option<String> with Alloc {
    match &ast.stmts.as_slice()[(sid).as_usize()].kind {
        StmtKind::Empty | StmtKind::LocalItem(_) => Option::None,
        StmtKind::Let { pat, else_block: Option::None, .. } => {
            if binds_by_name(ast, *pat) {
                return Option::None;
            }
            Option::Some(String::from_str("pattern in a spec `let`: bind a name or a flat tuple of names"))
        }
        _ => Option::Some(String::from_str("statement in a spec block: only `let` without `else` is read")),
    }
}

/// The `fn` item of `it`, or of its impl member `mem`.
pub fn fn_item_of(it: &Item, mem: Option<usize>) -> Option<&FnItem> {
    match (&it.kind, mem) {
        (ItemKind::Fn(f), Option::None) => Option::Some(f),
        (ItemKind::Impl(imp), Option::Some(mi)) => match &imp.members[mi].kind {
            ImplMemberKind::Fn(f) => Option::Some(f),
            _ => Option::None,
        },
        _ => Option::None,
    }
}

pub fn has_ensures(ast: &AstArena, f: &FnItem) -> bool {
    for ci in 0u32..f.tail.clauses.len() {
        if ast.clauses.as_slice()[(f.tail.clauses.at(ci)).as_usize()].kind == ClauseKind::Ensures { return true; }
    }
    false
}

/// Names the first `assert` of the law `it` (or its impl member `mem`) whose statement index is
/// not in `checked[from..]`, or an assignment, `defer`, early exit, `calc` or `induction` in it.
/// Proof elaboration skips what it does not walk (no step of a `calc` or arm of an `induction`
/// is walked), and lowering to a term drops effects.
/// How a checked `induction` (expression `eid`) is recorded among the checked `assert`s.
pub fn induction_mark(eid: usize) -> usize {
    usize::MAX - eid
}

pub fn law_unchecked(srcs: &[String], ast: &AstArena, it: &Item, mem: Option<usize>, checked: &[usize], from: usize) -> Option<String> with Alloc {
    let sp = match (&it.kind, mem) {
        (ItemKind::Impl(imp), Option::Some(mi)) => imp.members[mi].span,
        _ => it.span,
    };
    let stmts = ast.stmts.as_slice();
    for i in 0usize..stmts.len() {
        if !span_within(stmts[i].span, sp) { continue; }
        match &stmts[i].kind {
            StmtKind::Assert { .. } => {
                let mut seen = false;
                for k in from..checked.len() {
                    if checked[k] == i { seen = true; break; }
                }
                if !seen { return Option::Some(unchecked_at(srcs, UNCHECKED_STMT, stmts[i].span)); }
            }
            StmtKind::Assign { .. } | StmtKind::GhostAssign { .. } | StmtKind::Defer(_) => return Option::Some(unchecked_at(srcs, UNCHECKED_STMT, stmts[i].span)),
            _ => {}
        }
    }
    let exprs = ast.exprs.as_slice();
    for i in 0usize..exprs.len() {
        let why = match &exprs[i].kind {
            ExprKind::Return(_) | ExprKind::Break { .. } | ExprKind::Continue { .. } | ExprKind::Try(_) => UNCHECKED_STMT,
            ExprKind::Calc { .. } => "`calc` blocks in a law are not checked, at line ",
            ExprKind::Induction { .. } => {
                let mut seen = false;
                for k in from..checked.len() {
                    if checked[k] == induction_mark(i) { seen = true; break; }
                }
                if seen { continue; }
                "this `induction` is not checked, at line "
            }
            _ => continue,
        };
        if span_within(exprs[i].span, sp) { return Option::Some(unchecked_at(srcs, why, exprs[i].span)); }
    }
    Option::None
}

const UNCHECKED_STMT: &'static str = "an `assert`, assignment or early exit is not checked, at line ";

pub fn unchecked_at(srcs: &[String], why: &str, sp: Span) -> String with Alloc {
    let mut line = 1u64;
    let fi = sp.file.index() as usize;
    if fi < srcs.len() {
        let bytes = srcs[fi].as_bytes();
        for i in 0usize..bytes.len() {
            if i >= sp.lo as usize { break; }
            if bytes[i] == b'\n' { line = line.wrapping_add(1u64); }
        }
    }
    let mut msg = String::from_str(why);
    let mut digits = Vec::<u8>::new();
    while line > 0u64 decreases line {
        digits.push(b'0' + u8::truncate(line % 10u64));
        line = line / 10u64;
    }
    while digits.len() > 0usize decreases digits.len() {
        let Option::Some(d) = digits.pop() else { break; };
        msg.push(d as char);
    }
    msg
}

pub fn span_within(inner: Span, outer: Span) -> bool {
    inner.file == outer.file && inner.lo >= outer.lo && inner.hi <= outer.hi
}

/// `true` when a `let` pattern binds only what a specification reads off it: `_`, a name, or a
/// flat tuple of these.
fn binds_by_name(ast: &AstArena, pat: PatId) -> bool {
    let p = &ast.pats.as_slice()[(pat).as_usize()];
    match &p.kind {
        PatKind::Tuple(elems) => {
            for i in 0usize..elems.len() {
                let PatElem::Pat { pat: sub, .. } = &elems[i] else {
                    return false;
                };
                if !is_name_pat(ast, *sub) {
                    return false;
                }
            }
            true
        }
        _ => is_name_pat(ast, pat),
    }
}

/// Why a specification cannot read a `match` with these arms: it picks an arm by constructor (or
/// literal) alone, so it would ignore a guard or a pattern inside a constructor pattern, and it
/// binds nothing for a catch-all name.
pub fn spec_arms_refusal(srcs: &[String], ast: &AstArena, arms: IdRange<MatchArm>) -> Option<String> with Alloc + div {
    for i in 0u32..arms.len() {
        if let MatchArm::Arm { pat, guard, .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
            if guard.is_some() {
                return Option::Some(String::from_str("a guard in a spec `match` is not modelled"));
            }
            if !arm_pat_read(srcs, ast, *pat, 8u32) {
                return Option::Some(String::from_str("pattern in a spec `match`: name the constructor and bind each part as a name or `_`"));
            }
        }
    }
    Option::None
}

fn arm_pat_read(srcs: &[String], ast: &AstArena, pat_id: PatId, fuel: u32) -> bool with Alloc + div
    decreases fuel
{
    if fuel == 0u32 {
        return false;
    }
    let next = fuel - 1u32;
    match &ast.pats.as_slice()[(pat_id).as_usize()].kind {
        PatKind::Wild | PatKind::Lit(_) | PatKind::Path(_) => true,
        // A lower-case name is a catch-all binding.
        PatKind::Ident { name, subpat: Option::None, .. } => {
            let s = span_to_string(srcs, *name);
            let bs = s.as_bytes();
            !bs.is_empty() && bs[0usize] >= 65u8 && bs[0usize] <= 90u8
        }
        PatKind::TupleStruct { elems, .. } => {
            for i in 0usize..elems.len() {
                if let PatElem::Pat { pat, .. } = &elems[i] {
                    if !is_name_pat(ast, *pat) {
                        return false;
                    }
                }
            }
            true
        }
        PatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() {
                if let FieldPatAst::Field { pat: Option::Some(pid), .. } = &fields[i] {
                    if !is_name_pat(ast, *pid) {
                        return false;
                    }
                }
            }
            true
        }
        // A match on a pair: each side is a constructor pattern.
        PatKind::Tuple(elems) => {
            for i in 0usize..elems.len() {
                let PatElem::Pat { pat, .. } = &elems[i] else {
                    return false;
                };
                if !arm_pat_read(srcs, ast, *pat, next) {
                    return false;
                }
            }
            true
        }
        PatKind::Or(alts) => {
            for i in 0usize..alts.len() {
                if !arm_pat_read(srcs, ast, alts[i], next) {
                    return false;
                }
            }
            true
        }
        PatKind::Ref { inner, .. } => arm_pat_read(srcs, ast, *inner, next),
        _ => false,
    }
}

pub fn find_ast_arm(
    srcs: &[String],
    ast: &AstArena,
    arms: IdRange<MatchArm>,
    ctor_short: &str,
    decl: &[String],
) -> Option<(ExprId, Vec<String>)> with Alloc + div {
    for i in 0u32..arms.len() {
        if let MatchArm::Arm { pat, body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
            if let Option::Some(names) = pat_matches_ctor(srcs, ast, *pat, ctor_short, decl) {
                return Option::Some((*be, names));
            }
        }
    }
    Option::None
}

pub fn find_ast_tuple2_arm(
    srcs: &[String],
    ast: &AstArena,
    arms: IdRange<MatchArm>,
    c0: &str,
    c1: &str,
    decl0: &[String],
    decl1: &[String],
) -> Option<(ExprId, Vec<String>, Vec<String>)> with Alloc + div {
    for i in 0u32..arms.len() {
        if let MatchArm::Arm { pat, body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
            let p = (&ast.pats.as_slice()[(*pat).as_usize()]);
            match &p.kind {
                PatKind::Wild => return Option::Some((*be, Vec::new(), Vec::new())),
                PatKind::Tuple(elems) => {
                    if elems.len() == 2usize {
                        if let (PatElem::Pat { pat: p0, .. }, PatElem::Pat { pat: p1, .. }) = (&elems[0usize], &elems[1usize]) {
                            if let Option::Some(n0) = pat_matches_ctor(srcs, ast, *p0, c0, decl0) {
                                if let Option::Some(n1) = pat_matches_ctor(srcs, ast, *p1, c1, decl1) {
                                    return Option::Some((*be, n0, n1));
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Option::None
}

pub fn find_ast_bool_arm(ast: &AstArena, arms: IdRange<MatchArm>, target: bool) -> Option<ExprId> {
    for i in 0u32..arms.len() {
        if let MatchArm::Arm { pat, body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
            match &ast.pats.as_slice()[(*pat).as_usize()].kind {
                PatKind::Lit(LitAst::Bool(b)) => {
                    if *b == target { return Option::Some(*be); }
                }
                PatKind::Wild => return Option::Some(*be),
                _ => {}
            }
        }
    }
    Option::None
}

pub fn block_mentions_fn(srcs: &[String], ast: &AstArena, bid: BlockId, full: &str, short: &str, is_method: bool, self_ty_is_rec: bool, limit: u32) -> bool with Alloc + div
    decreases limit
{
    if limit == 0u32 { return false; }
    let next = limit - 1u32;
    let b = (&ast.blocks.as_slice()[(bid).as_usize()]);
    for i in 0u32..b.stmts.len() {
        let st = (&ast.stmts.as_slice()[(b.stmts.at(i)).as_usize()]);
        match &st.kind {
            StmtKind::Let { init, .. } => {
                if expr_mentions_fn(srcs, ast, *init, full, short, is_method, self_ty_is_rec, next) { return true; }
            }
            StmtKind::Expr { expr, .. } | StmtKind::GhostBlock(expr) | StmtKind::GhostExpr { expr, .. } => {
                if expr_mentions_fn(srcs, ast, *expr, full, short, is_method, self_ty_is_rec, next) { return true; }
            }
            _ => {}
        }
    }
    if let Option::Some(tail) = b.tail {
        return expr_mentions_fn(srcs, ast, tail, full, short, is_method, self_ty_is_rec, next);
    }
    false
}

pub fn expr_mentions_fn(srcs: &[String], ast: &AstArena, eid: ExprId, full: &str, short: &str, is_method: bool, self_ty_is_rec: bool, limit: u32) -> bool with Alloc + div
    decreases limit
{
    if limit == 0u32 { return false; }
    let next = limit - 1u32;
    let e = (&ast.exprs.as_slice()[(eid).as_usize()]);
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Path(p) = &ast.exprs.as_slice()[(*callee).as_usize()].kind {
                let segs = type_path_segs(srcs, p);
                let last = if segs.is_empty() { "" } else { segs[segs.len() - 1usize].as_str() };
                if !is_method && segs.len() == 1usize && str_eq(last, short) {
                    return true;
                }
                if segs.len() >= 2usize {
                    let q = join_path(segs[segs.len() - 2usize].as_str(), last);
                    if str_eq(q.as_str(), full) {
                        return true;
                    }
                }
            }
            if expr_mentions_fn(srcs, ast, *callee, full, short, is_method, self_ty_is_rec, next) { return true; }
            for i in 0usize..args.len() {
                if expr_mentions_fn(srcs, ast, args[i].expr, full, short, is_method, self_ty_is_rec, next) { return true; }
            }
            false
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            let m = span_to_string(srcs, *method);
            if is_method && str_eq(m.as_str(), short) {
                if self_ty_is_rec {
                    return true;
                }
                if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                    if str_eq(type_path_last(srcs, rp).as_str(), "self") {
                        return true;
                    }
                }
            }
            if expr_mentions_fn(srcs, ast, *receiver, full, short, is_method, self_ty_is_rec, next) { return true; }
            for i in 0usize..args.len() {
                if expr_mentions_fn(srcs, ast, args[i].expr, full, short, is_method, self_ty_is_rec, next) { return true; }
            }
            false
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_mentions_fn(srcs, ast, *lhs, full, short, is_method, self_ty_is_rec, next)
                || expr_mentions_fn(srcs, ast, *rhs, full, short, is_method, self_ty_is_rec, next)
        }
        ExprKind::Unary { operand, .. } | ExprKind::Cast { expr: operand, .. } | ExprKind::Field { base: operand, .. } | ExprKind::TupleIndex { base: operand, .. } => {
            expr_mentions_fn(srcs, ast, *operand, full, short, is_method, self_ty_is_rec, next)
        }
        ExprKind::Block(b) => block_mentions_fn(srcs, ast, *b, full, short, is_method, self_ty_is_rec, next),
        ExprKind::If { cond, then_block, else_expr } => {
            if expr_mentions_fn(srcs, ast, *cond, full, short, is_method, self_ty_is_rec, next) { return true; }
            if block_mentions_fn(srcs, ast, *then_block, full, short, is_method, self_ty_is_rec, next) { return true; }
            if let Option::Some(ee) = else_expr {
                return expr_mentions_fn(srcs, ast, *ee, full, short, is_method, self_ty_is_rec, next);
            }
            false
        }
        ExprKind::Match { scrutinee, arms } => {
            if expr_mentions_fn(srcs, ast, *scrutinee, full, short, is_method, self_ty_is_rec, next) { return true; }
            for i in 0u32..arms.len() {
                if let MatchArm::Arm { body: ArmBody::Expr(be), .. } = (&ast.arms.as_slice()[(arms.at(i)).as_usize()]) {
                    if expr_mentions_fn(srcs, ast, *be, full, short, is_method, self_ty_is_rec, next) { return true; }
                }
            }
            false
        }
        ExprKind::Quant { body, .. } => block_mentions_fn(srcs, ast, *body, full, short, is_method, self_ty_is_rec, next),
        ExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() {
                if let FieldInitAst::Field { value: Option::Some(ve), .. } = &fields[i] {
                    if expr_mentions_fn(srcs, ast, *ve, full, short, is_method, self_ty_is_rec, next) { return true; }
                }
            }
            false
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                if expr_mentions_fn(srcs, ast, args[i].expr, full, short, is_method, self_ty_is_rec, next) { return true; }
            }
            false
        }
        _ => false,
    }
}

/// `true` when `eid` is `list_var.subrange(1, ..)` (the tail of a list recursion).
pub fn is_list_tail_expr(srcs: &[String], ast: &AstArena, eid: ExprId, list_var: &str) -> bool with Alloc {
    if let ExprKind::MethodCall { receiver, method, args, .. } = &ast.exprs.as_slice()[(eid).as_usize()].kind {
        let m = span_to_string(srcs, *method);
        if str_eq(m.as_str(), "subrange") && args.len() == 2usize {
            if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                if str_eq(type_path_last(srcs, rp).as_str(), list_var) {
                    return expr_is_lit(srcs, ast, args[0usize].expr, 1u64);
                }
            }
        }
    }
    false
}

/// `true` when `eid` is `nat_var - 1` or `nat_var.saturating_sub(1)`.
pub fn is_nat_pred_expr(srcs: &[String], ast: &AstArena, eid: ExprId, nat_var: &str) -> bool with Alloc {
    match &ast.exprs.as_slice()[(eid).as_usize()].kind {
        ExprKind::Binary { op: BinOp::Sub, lhs, rhs } => {
            if let ExprKind::Path(lp) = &ast.exprs.as_slice()[(*lhs).as_usize()].kind {
                if str_eq(type_path_last(srcs, lp).as_str(), nat_var) {
                    return expr_is_lit(srcs, ast, *rhs, 1u64);
                }
            }
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            if str_eq(span_to_string(srcs, *method).as_str(), "saturating_sub") && args.len() == 1usize {
                if let ExprKind::Path(rp) = &ast.exprs.as_slice()[(*receiver).as_usize()].kind {
                    if str_eq(type_path_last(srcs, rp).as_str(), nat_var) {
                        return expr_is_lit(srcs, ast, args[0usize].expr, 1u64);
                    }
                }
            }
        }
        _ => {}
    }
    false
}
