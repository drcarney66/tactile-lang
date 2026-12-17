//! Compile-time reflection, reference handles, library attributes, `#[repr]`, and format descriptors (`lang/reflect.tl`).
//! Zero heap allocation in `lang`: reflection views (`DeclInfo`, `Shape`, `Items`, ..) are opaque
//! handles backed by the check-time worker arena.

use crate::cmp::Eq;
use crate::copy::Copy;
use crate::ghost_num::Nat;
use crate::option::Option;
use crate::result::Result;
use crate::seq::Seq;
use crate::trap::todo;

/// Resolved theorem handle for a `law` item (`#[lang("law_ref")]`).
#[lang("law_ref")]
pub struct LawRef { id: u64 }
impl Copy for LawRef { open fn copy(&self) -> LawRef { LawRef { id: self.id } } }
impl Eq for LawRef {
    open fn eq(&self, other: &LawRef) -> bool { self.id == other.id }
    law eq_spec(a, b) by crush([LawRef::eq]);
}
impl LawRef {
    /// Compiler symbol identifier of the referenced `law`.
    pub open fn sym_id(&self) -> u64 { self.id }
    /// Canonical 32-byte BLAKE3 declaration digest of the referenced `law`.
    pub fn digest(&self) -> (d: [u8; 32]) ensures d.len() == 32usize { todo() }
}

/// Ordinary `lang` identity constructor elaborating a `law` path argument into a `LawRef`.
pub open(pub) fn law_ref(r: LawRef) -> (out: LawRef)
    ensures out == r
{
    r
}

/// Namespace classification of a resolved `Path`.
pub enum PathKind { Mod, Type, Trait, Fn, Effect, Law, Const }
impl Copy for PathKind {
    open(pub) fn copy(&self) -> PathKind {
        match self {
            PathKind::Mod => PathKind::Mod, PathKind::Type => PathKind::Type, PathKind::Trait => PathKind::Trait,
            PathKind::Fn => PathKind::Fn, PathKind::Effect => PathKind::Effect, PathKind::Law => PathKind::Law,
            PathKind::Const => PathKind::Const,
        }
    }
}
impl Eq for PathKind {
    open(pub) fn eq(&self, other: &PathKind) -> bool {
        match (self, other) {
            (PathKind::Mod, PathKind::Mod) => true, (PathKind::Type, PathKind::Type) => true,
            (PathKind::Trait, PathKind::Trait) => true, (PathKind::Fn, PathKind::Fn) => true,
            (PathKind::Effect, PathKind::Effect) => true, (PathKind::Law, PathKind::Law) => true,
            (PathKind::Const, PathKind::Const) => true, _ => false,
        }
    }
    law eq_spec(a, b) by crush([PathKind::eq]);
}

/// Resolved module, type, trait, `fn`, `effect`, `law`, or `const` path (`#[lang("path")]`).
#[lang("path")]
pub struct Path { id: u64, kind: PathKind }
impl Copy for Path { open fn copy(&self) -> Path { Path { id: self.id, kind: self.kind.copy() } } }
impl Eq for Path {
    open fn eq(&self, other: &Path) -> bool { self.id == other.id && self.kind == other.kind }
    law eq_spec(a, b) by crush([Path::eq, PathKind::eq_spec(a.kind, b.kind)]);
}
impl Path {
    /// Compiler symbol identifier of the resolved item.
    pub open fn sym_id(&self) -> u64 { self.id }
    /// Kind of item denoted by `self`.
    pub open fn kind(&self) -> PathKind { self.kind }
    /// Canonical `::`-separated display path of the resolved item.
    pub fn as_str(&self) -> (s: &str) ensures !s.is_empty() { todo() }
}

/// Checked obligation selector `"scope.kind[(anchor)]"` (`#[lang("ob_name")]`).
#[lang("ob_name")]
pub struct ObName { id: u64 }
impl Copy for ObName { open fn copy(&self) -> ObName { ObName { id: self.id } } }
impl Eq for ObName {
    open fn eq(&self, other: &ObName) -> bool { self.id == other.id }
    law eq_spec(a, b) by crush([ObName::eq]);
}
impl ObName {
    /// Canonical obligation label string `"scope.kind[(anchor)]"`.
    pub fn as_str(&self) -> (s: &str) ensures !s.is_empty() { todo() }
}

/// Quoted expression fragment produced by `quote expr(..)` and spliced as `$e`.
pub struct QuotedExpr { id: u64 }
impl Copy for QuotedExpr { open fn copy(&self) -> QuotedExpr { QuotedExpr { id: self.id } } }
impl Eq for QuotedExpr {
    open fn eq(&self, o: &QuotedExpr) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([QuotedExpr::eq]);
}

/// Quoted type fragment produced by `quote type(..)` and spliced as `$ty`.
pub struct QuotedType { id: u64 }
impl Copy for QuotedType { open fn copy(&self) -> QuotedType { QuotedType { id: self.id } } }
impl Eq for QuotedType {
    open fn eq(&self, o: &QuotedType) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([QuotedType::eq]);
}

/// Quoted match or handler arm produced by `quote arm(..)` and spliced in arm lists.
pub struct QuotedArm { id: u64 }
impl Copy for QuotedArm { open fn copy(&self) -> QuotedArm { QuotedArm { id: self.id } } }
impl Eq for QuotedArm {
    open fn eq(&self, o: &QuotedArm) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([QuotedArm::eq]);
}

/// Quoted pattern fragment produced by `quote pat(..)` and spliced in patterns.
pub struct QuotedPat { id: u64 }
impl Copy for QuotedPat { open fn copy(&self) -> QuotedPat { QuotedPat { id: self.id } } }
impl Eq for QuotedPat {
    open fn eq(&self, o: &QuotedPat) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([QuotedPat::eq]);
}

/// Quoted field member token (identifier or decimal tuple index) spliced in `self.$m`.
pub struct QuotedMember { id: u64 }
impl Copy for QuotedMember { open fn copy(&self) -> QuotedMember { QuotedMember { id: self.id } } }
impl Eq for QuotedMember {
    open fn eq(&self, o: &QuotedMember) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([QuotedMember::eq]);
}

/// Reflected generic parameter descriptor (`T: Bound`, `const N: usize`, `effect E`), spliceable in `impl<$g>`.
pub struct GenericParamInfo { id: u64 }
impl Copy for GenericParamInfo { open fn copy(&self) -> GenericParamInfo { GenericParamInfo { id: self.id } } }
impl Eq for GenericParamInfo {
    open fn eq(&self, o: &GenericParamInfo) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([GenericParamInfo::eq]);
}

/// Reflected `where` predicate descriptor, spliceable in `where $w` (omitted when empty).
pub struct WherePredInfo { id: u64 }
impl Copy for WherePredInfo { open fn copy(&self) -> WherePredInfo { WherePredInfo { id: self.id } } }
impl Eq for WherePredInfo {
    open fn eq(&self, o: &WherePredInfo) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([WherePredInfo::eq]);
}

/// Reflected struct or enum-variant field.
pub struct FieldInfo { id: u64 }
impl FieldInfo {
    /// Spliceable `.member` token (named field identifier or tuple index `0`, `1`, ..).
    pub fn member(&self) -> (m: QuotedMember) ensures m == m { todo() }
    /// Field identifier for named fields, or `Option::None` for tuple fields.
    pub fn name(&self) -> (n: Option<&str>) ensures match n { Option::Some(s) => !s.is_empty(), Option::None => true } { todo() }
    /// Zero-based positional index of this field within its struct or variant.
    pub fn index(&self) -> (i: usize) ensures i <= usize::MAX { todo() }
    /// Quoted type of this field.
    pub fn ty(&self) -> (t: QuotedType) ensures t == t { todo() }
    /// Whether this field is marked `ghost`.
    pub fn is_ghost(&self) -> (g: bool) ensures g || !g { todo() }
    /// Whether this field carries `pub` visibility.
    pub fn is_pub(&self) -> (p: bool) ensures p || !p { todo() }
}

/// Reflected enum variant.
pub struct VariantInfo { id: u64 }
impl VariantInfo {
    /// Variant identifier.
    pub fn name(&self) -> (s: &str) ensures !s.is_empty() { todo() }
    /// Payload fields of this variant (empty for unit variants).
    pub fn fields(&self) -> (fs: &[FieldInfo]) ensures fs.len() <= usize::MAX { todo() }
    /// Generates matched `(lhs_pat, rhs_pat, field_eq_expr)` fragments for componentwise equality.
    pub fn eq_pats(&self) -> (pats: (QuotedPat, QuotedPat, QuotedExpr)) ensures pats.0 == pats.0 { todo() }
}

/// Reflected operation inside an `effect` item (`Shape::Effect`).
pub struct EffectOpInfo { id: u64 }
impl EffectOpInfo {
    /// Operation identifier.
    pub fn name(&self) -> (s: &str) ensures !s.is_empty() { todo() }
    /// Whether the operation is declared `ctl fn` rather than tail-resumptive `fn`.
    pub fn is_ctl(&self) -> (c: bool) ensures c || !c { todo() }
    /// Parameter types of the operation in declaration order.
    pub fn param_tys(&self) -> (ps: &[QuotedType]) ensures ps.len() <= usize::MAX { todo() }
    /// Return type of the operation.
    pub fn ret_ty(&self) -> (t: QuotedType) ensures t == t { todo() }
}

/// One parsed argument inside an outer or inner attribute invocation (`#[attr(k = v, Path, "lit")]`).
pub struct AttrArgInfo {
    /// Optional named-argument key (e.g. `satisfied_by`).
    pub key: Option<&str>,
    /// Optional resolved item `Path` argument (e.g. `#[quote_of(Pcb::Foo)]`, `#[deriver(Copy)]`).
    pub path: Option<Path>,
    /// Optional literal argument text (string, integer, or identifier token).
    pub lit: Option<&str>,
}

/// One resolved attribute invocation attached to a declaration, including its parsed arguments.
pub struct AttrUseInfo {
    /// Resolved attribute `Path` in the `Attr` namespace.
    pub attr_path: Path,
    /// Ordered arguments passed to this attribute invocation.
    pub args: &[AttrArgInfo],
}

/// Reflected formal parameter of a `fn` or `law` declaration.
pub struct ParamInfo {
    /// Parameter identifier.
    pub name: &str,
    /// Quoted parameter type.
    pub ty: QuotedType,
    /// True when the parameter carries the `ghost` qualifier.
    pub is_ghost: bool,
}

/// Reflected `requires` or `ensures` contract clause of a `law` or `fn` declaration.
pub struct ClauseInfo {
    /// Optional hypothesis label (`requires h: P`).
    pub label: Option<&str>,
    /// Canonical source/kernel predicate text of the clause.
    pub expr_text: &str,
}

/// Reflected `law` declaration target for `impl Attribute` (`type On = LawDecl;`).
pub struct LawDecl { id: u64 }
impl LawDecl {
    /// Underlying `DeclInfo` header of this `law`.
    pub fn info(&self) -> (d: &DeclInfo) ensures d.path().kind() == PathKind::Law { todo() }
    /// Resolved `LawRef` handle of this `law`.
    pub fn law_ref(&self) -> (r: LawRef) ensures r.sym_id() == self.info().path().sym_id() { todo() }
    /// Formal parameters of this `law` in declaration order.
    pub fn params(&self) -> (ps: &[ParamInfo]) ensures ps.len() <= usize::MAX { todo() }
    /// `requires` clauses of this `law` in declaration order.
    pub fn requires_clauses(&self) -> (rs: &[ClauseInfo]) ensures rs.len() <= usize::MAX { todo() }
    /// `ensures` clauses of this `law` in declaration order.
    pub fn ensures_clauses(&self) -> (es: &[ClauseInfo]) ensures es.len() <= usize::MAX { todo() }
}

/// Reflected `fn`, `ghost fn`, or `asm fn` declaration target for `impl Attribute`.
pub struct FnDecl { id: u64 }
impl FnDecl {
    /// Underlying `DeclInfo` header of this function.
    pub fn info(&self) -> (d: &DeclInfo) ensures d.path().kind() == PathKind::Fn { todo() }
    /// Formal parameters of this function in declaration order.
    pub fn params(&self) -> (ps: &[ParamInfo]) ensures ps.len() <= usize::MAX { todo() }
    /// Return type of this function.
    pub fn ret_ty(&self) -> (t: QuotedType) ensures t == t { todo() }
    /// Effect paths in this function's declared `with` row.
    pub fn effect_row(&self) -> (effs: &[Path]) ensures effs.len() <= usize::MAX { todo() }
    /// Whether this function is declared `open`, `open(crate)`, or `open(pub)`.
    pub fn is_open(&self) -> (o: bool) ensures o || !o { todo() }
}

/// Reflected `trait` or `ghost trait` declaration target for `impl Attribute`.
pub struct TraitDecl { id: u64 }
impl TraitDecl {
    /// Underlying `DeclInfo` header of this trait.
    pub fn info(&self) -> (d: &DeclInfo) ensures d.path().kind() == PathKind::Trait { todo() }
}

/// Reflected `impl` block target for `impl Attribute`.
pub struct ImplDecl { id: u64 }
impl ImplDecl {
    /// Underlying `DeclInfo` header of this `impl`.
    pub fn info(&self) -> (d: &DeclInfo) ensures !d.name().is_empty() { todo() }
}

/// Reflected `mod` declaration target for `impl Attribute`.
pub struct ModDecl { id: u64 }
impl ModDecl {
    /// Underlying `DeclInfo` header of this module.
    pub fn info(&self) -> (d: &DeclInfo) ensures d.path().kind() == PathKind::Mod { todo() }
}

/// Structural body kind of a reflected declaration.
pub enum Shape {
    Struct(&[FieldInfo]),
    Enum(&[VariantInfo]),
    Effect(&[EffectOpInfo]),
    Trait(&TraitDecl),
    Impl(&ImplDecl),
    Fn(&FnDecl),
    Law(&LawDecl),
    TypeAlias(QuotedType),
    Const(QuotedType),
    Mod(&ModDecl),
}

/// Read-only reflection view of an item passed to expanders and attribute checkers (`#[lang("decl_info")]`).
#[lang("decl_info")]
pub struct DeclInfo { id: u64 }
impl DeclInfo {
    /// Resolved item path of this declaration.
    pub fn path(&self) -> (p: Path) ensures p == p { todo() }
    /// Unqualified identifier of this declaration.
    pub fn name(&self) -> (s: &str) ensures !s.is_empty() { todo() }
    /// Structural category and members of this declaration (`Struct`, `Enum`, `Effect`, ..).
    pub fn shape(&self) -> (s: Shape) ensures match s { Shape::Effect(_) => !self.is_linear(), _ => true } { todo() }
    /// Generic parameter list, ready to splice into `impl<$g>`.
    pub fn generics(&self) -> (gs: &[GenericParamInfo]) ensures gs.len() <= usize::MAX { todo() }
    /// Applied self type (e.g. `WrapSum` or `Pair<A, B>`), ready to splice into `for $ty`.
    pub fn self_ty(&self) -> (t: QuotedType) ensures t == t { todo() }
    /// Written `where` predicates on this declaration.
    pub fn where_preds(&self) -> (ws: &[WherePredInfo]) ensures ws.len() <= usize::MAX { todo() }
    /// `where` predicates augmented with `Param: $bound` for each type parameter.
    pub fn where_bounded(&self, _bound: QuotedType) -> (ws: &[WherePredInfo]) ensures ws.len() >= self.where_preds().len() { todo() }
    /// Whether this declaration is marked `ghost`.
    pub fn is_ghost(&self) -> (g: bool) ensures g || !g { todo() }
    /// Whether this declaration is marked `linear`.
    pub fn is_linear(&self) -> (l: bool) ensures l || !l { todo() }
    /// Outer attributes attached to this declaration, by resolved attribute path.
    pub fn attrs(&self) -> (as_: &[Path]) ensures as_.len() <= usize::MAX { todo() }
    /// Full outer attribute invocations attached to this declaration, including parsed arguments.
    pub fn attr_uses(&self) -> (uses: &[AttrUseInfo]) ensures uses.len() == self.attrs().len() { todo() }
    /// Read-only cross-item reflection lookup by resolved `Path` (`Option::None` if not visible).
    pub fn lookup(_path: Path) -> (d: Option<DeclInfo>) ensures true { todo() }
}

/// Generic attribute-driven effect-dispatch declaration (`#[dispatch_by(RegAttr)]`).
///
/// Attached to a worker-dispatched `effect E` declaration (such as `derive::copy::Derive`) to link
/// `E` declaratively to its inert registration attribute `RegAttr` (such as `derive::copy::Deriver`),
/// allowing `compiler/expand` and the worker driver to synthesize a static `match` handler over all
/// `#[RegAttr(Target)] fn` items in the active crate graph without hardcoding library names.
#[attribute(dispatch_by)]
pub struct DispatchBy(pub Path);

impl Attribute for DispatchBy {
    type On = DeclInfo;
    effect E = div + trap;

    fn check(&self, d: &DeclInfo) -> Result<(), AttrErr> with div + trap {
        match d.shape() {
            Shape::Effect(_) => Result::Ok(()),
            _ => Result::Err(AttrErr::at_path(
                d.path(),
                "`#[dispatch_by(..)]` may only be attached to an `effect` declaration",
            )),
        }
    }
}

/// Opaque worker-hosted item sequence returned by `quote { .. }`, expanders, and `comptime` (`#[lang("items")]`).
#[lang("items")]
pub struct Items {
    raw_handle: u64,
    /// Ghost count of top-level items accumulated in this builder.
    pub ghost count: Nat,
}
impl Items {
    /// Number of top-level items accumulated in this builder.
    pub open(pub) ghost fn len(&self) -> Nat { self.count }
    /// Creates an empty `Items` sequence.
    pub fn new() -> (out: Items)
        ensures out.len() == 0
    {
        todo()
    }
    /// Returns `true` when `self` holds zero items.
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.len() == 0)
    {
        todo()
    }
    /// Appends all items from `more` onto `self` in order.
    pub fn extend(&mut self, more: Items)
        ensures self.len() == old(self).len() + more.len()
    {
        todo()
    }
}

/// Diagnostic error returned by item-comptime expanders, derivers, and `comptime f(..);` (`#[lang("meta_err")]`).
#[lang("meta_err")]
pub struct MetaErr { id: u64 }
impl Copy for MetaErr { open fn copy(&self) -> MetaErr { MetaErr { id: self.id } } }
impl Eq for MetaErr {
    open fn eq(&self, o: &MetaErr) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([MetaErr::eq]);
}
impl MetaErr {
    /// Constructs a comptime error anchored at the active expansion call site.
    pub fn new(_msg: &str) -> (e: MetaErr) ensures e == e { todo() }
    /// Constructs a comptime error anchored at `target`.
    pub fn at_path(_target: Path, _msg: &str) -> (e: MetaErr) ensures e == e { todo() }
    /// Reports that deriving or expanding `what` is unsupported on `d`'s declaration shape.
    pub fn unsupported(_d: &DeclInfo, _what: &str) -> (e: MetaErr) ensures e == e { todo() }
}

/// Diagnostic error returned by inert library attribute checkers (`#[lang("attr_err")]`).
#[lang("attr_err")]
pub struct AttrErr { id: u64 }
impl Copy for AttrErr { open fn copy(&self) -> AttrErr { AttrErr { id: self.id } } }
impl Eq for AttrErr {
    open fn eq(&self, o: &AttrErr) -> bool { self.id == o.id }
    law eq_spec(a, b) by crush([AttrErr::eq]);
}
impl AttrErr {
    /// Constructs an attribute validation error anchored at the attribute site.
    pub fn new(_msg: &str) -> (e: AttrErr) ensures e == e { todo() }
    /// Constructs an attribute validation error anchored at `target`.
    pub fn at_path(_target: Path, _msg: &str) -> (e: AttrErr) ensures e == e { todo() }
}

/// Inert library attribute schema and validator (`#[lang("attribute")]`).
#[lang("attribute")]
pub trait Attribute {
    type On;
    effect E;
    fn check(&self, d: &Self::On) -> Result<(), AttrErr> with Self::E + div + trap;
}

/// Layout directive argument inside `#[repr(..)]`.
pub enum ReprArg { C, Transparent, U8, U16, U32, U64, Usize, I8, I16, I32, I64, Isize, Align(usize), Packed(usize) }
impl Copy for ReprArg {
    open(pub) fn copy(&self) -> ReprArg {
        match self {
            ReprArg::C => ReprArg::C, ReprArg::Transparent => ReprArg::Transparent,
            ReprArg::U8 => ReprArg::U8, ReprArg::U16 => ReprArg::U16, ReprArg::U32 => ReprArg::U32,
            ReprArg::U64 => ReprArg::U64, ReprArg::Usize => ReprArg::Usize,
            ReprArg::I8 => ReprArg::I8, ReprArg::I16 => ReprArg::I16, ReprArg::I32 => ReprArg::I32,
            ReprArg::I64 => ReprArg::I64, ReprArg::Isize => ReprArg::Isize,
            ReprArg::Align(n) => ReprArg::Align(*n), ReprArg::Packed(n) => ReprArg::Packed(*n),
        }
    }
}
impl Eq for ReprArg {
    open(pub) fn eq(&self, other: &ReprArg) -> bool {
        match (self, other) {
            (ReprArg::C, ReprArg::C) => true, (ReprArg::Transparent, ReprArg::Transparent) => true,
            (ReprArg::U8, ReprArg::U8) => true, (ReprArg::U16, ReprArg::U16) => true,
            (ReprArg::U32, ReprArg::U32) => true, (ReprArg::U64, ReprArg::U64) => true,
            (ReprArg::Usize, ReprArg::Usize) => true, (ReprArg::I8, ReprArg::I8) => true,
            (ReprArg::I16, ReprArg::I16) => true, (ReprArg::I32, ReprArg::I32) => true,
            (ReprArg::I64, ReprArg::I64) => true, (ReprArg::Isize, ReprArg::Isize) => true,
            (ReprArg::Align(a), ReprArg::Align(b)) => *a == *b, (ReprArg::Packed(a), ReprArg::Packed(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ReprArg::eq]);
}

/// Helper constructor for `#[repr(align(N))]`.
pub open(pub) fn align(bytes: usize) -> (arg: ReprArg)
    ensures arg == ReprArg::Align(bytes)
{
    ReprArg::Align(bytes)
}

/// Helper constructor for `#[repr(packed(N))]`.
pub open(pub) fn packed(bytes: usize) -> (arg: ReprArg)
    ensures arg == ReprArg::Packed(bytes)
{
    ReprArg::Packed(bytes)
}

/// Representation layout attribute `#[repr(..)]` (`#[lang("repr")]`, re-exported by the prelude).
#[attribute(repr)]
#[lang("repr")]
pub struct Repr(pub &[ReprArg]);
impl Attribute for Repr {
    type On = DeclInfo;
    fn check(&self, _d: &DeclInfo) -> Result<(), AttrErr> with div + trap { todo() }
}

/// Field padding alignment in an f-string format specifier.
pub enum FmtAlign { Left, Right, Center }
impl Copy for FmtAlign {
    open(pub) fn copy(&self) -> FmtAlign {
        match self { FmtAlign::Left => FmtAlign::Left, FmtAlign::Right => FmtAlign::Right, FmtAlign::Center => FmtAlign::Center }
    }
}
impl Eq for FmtAlign {
    open(pub) fn eq(&self, o: &FmtAlign) -> bool {
        match (self, o) { (FmtAlign::Left, FmtAlign::Left) => true, (FmtAlign::Right, FmtAlign::Right) => true, (FmtAlign::Center, FmtAlign::Center) => true, _ => false }
    }
    law eq_spec(a, b) by crush([FmtAlign::eq]);
}

/// Presentation verb in an f-string format specifier (`{x}`, `{x:?}`, `{x:x}`, `{x:X}`, `{x:b}`, `{x:o}`).
pub enum FmtKind { Display, Debug, LowerHex, UpperHex, Binary, Octal }
impl Copy for FmtKind {
    open(pub) fn copy(&self) -> FmtKind {
        match self {
            FmtKind::Display => FmtKind::Display, FmtKind::Debug => FmtKind::Debug, FmtKind::LowerHex => FmtKind::LowerHex,
            FmtKind::UpperHex => FmtKind::UpperHex, FmtKind::Binary => FmtKind::Binary, FmtKind::Octal => FmtKind::Octal,
        }
    }
}
impl Eq for FmtKind {
    open(pub) fn eq(&self, o: &FmtKind) -> bool {
        match (self, o) {
            (FmtKind::Display, FmtKind::Display) => true, (FmtKind::Debug, FmtKind::Debug) => true,
            (FmtKind::LowerHex, FmtKind::LowerHex) => true, (FmtKind::UpperHex, FmtKind::UpperHex) => true,
            (FmtKind::Binary, FmtKind::Binary) => true, (FmtKind::Octal, FmtKind::Octal) => true, _ => false,
        }
    }
    law eq_spec(a, b) by crush([FmtKind::eq]);
}

/// Sign directive in an f-string format specifier (`+` or `-`; the grammar `SIGN`).
pub enum FmtSign { Plus, Minus }
impl Copy for FmtSign {
    open(pub) fn copy(&self) -> FmtSign {
        match self { FmtSign::Plus => FmtSign::Plus, FmtSign::Minus => FmtSign::Minus }
    }
}
impl Eq for FmtSign {
    open(pub) fn eq(&self, o: &FmtSign) -> bool {
        match (self, o) { (FmtSign::Plus, FmtSign::Plus) => true, (FmtSign::Minus, FmtSign::Minus) => true, _ => false }
    }
    law eq_spec(a, b) by crush([FmtSign::eq]);
}

/// Parsed hole specifier `:spec` inside `f"..{path:spec}.."` (the grammar `FSPEC`).
pub struct FormatSpec {
    pub fill: char,
    pub align: Option<FmtAlign>,
    pub sign: Option<FmtSign>,
    pub alt: bool,
    pub zero_pad: bool,
    pub width: Option<usize>,
    pub precision: Option<usize>,
    pub kind: FmtKind,
}
impl Copy for FormatSpec {
    open(pub) fn copy(&self) -> FormatSpec {
        FormatSpec {
            fill: self.fill,
            align: self.align.copy(),
            sign: self.sign.copy(),
            alt: self.alt,
            zero_pad: self.zero_pad,
            width: self.width.copy(),
            precision: self.precision.copy(),
            kind: self.kind.copy(),
        }
    }
}
impl Eq for FormatSpec {
    open(pub) fn eq(&self, o: &FormatSpec) -> bool {
        self.fill == o.fill && self.align == o.align && self.sign == o.sign
            && self.alt == o.alt && self.zero_pad == o.zero_pad
            && self.width == o.width && self.precision == o.precision && self.kind == o.kind
    }
    law eq_spec(a, b) by crush([FormatSpec::eq, FmtKind::eq_spec(a.kind, b.kind)]);
}

/// Allocation-free value formatting into fixed byte slices.
pub trait Format {
    ghost fn fmt_text(&self, spec: FormatSpec) -> Seq<u8>;
    fn fmt_into(&self, spec: FormatSpec, out: &mut [u8]) -> (written: Option<usize>)
        ensures match written {
            Option::Some(n) => out.len() == old(out).len() && n <= out.len() && n == self.fmt_text(spec).len(),
            Option::None => out.len() == old(out).len() && out.len() < self.fmt_text(spec).len(),
        };
}

/// Elaborated `f".."` format-string descriptor (`#[lang("format")]`).
#[lang("format")]
pub struct FormatArgs {
    pieces: &[&str],
    /// Exact UTF-8 byte sequence denoted by the elaborated `f".."` expression.
    pub ghost bytes: Seq<u8>,
}
impl FormatArgs {
    /// Ghost UTF-8 byte sequence produced by rendering this `f".."` expression.
    pub open(pub) ghost fn text(&self) -> Seq<u8> { self.bytes }
    /// Static literal segments surrounding the formatted holes.
    pub open fn literal_pieces(&self) -> &[&str] from *self { self.pieces }
    /// Writes the rendered `f".."` bytes into `out`, returning the byte count or `Option::None` on overflow.
    pub fn write_into(&self, out: &mut [u8]) -> (written: Option<usize>)
        ensures match written {
            Option::Some(n) => out.len() == old(out).len() && n <= out.len() && n == self.text().len(),
            Option::None => out.len() == old(out).len() && out.len() < self.text().len(),
        }
    {
        todo()
    }
}
