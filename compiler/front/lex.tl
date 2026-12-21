//! Tactile lexer (`compiler/front/lex.tl`).
//!
//! Implements the exact lexical grammar:
//! - ASCII identifiers, raw identifiers `r#ident` (never matching keywords; excluding `self`,
//!   `Self`, `super`, `crate`, `_`), labels `'label`, and `_` wildcard;
//! - 41 strict keywords (31 Rust-derived + 10 v2-added: `ghost`, `law`, `effect`, `handle`,
//!   `resume`, `forall`, `exists`, `assert`, `calc`, `by`), 7 reserved Rust keywords with pointed
//!   fix-its (`async`, `await`, `dyn`, `extern`, `ref`, `static`, `unsafe`), and 21 contextual
//!   keywords (18 construct/clause words + 3 quote-category words `expr`, `arm`, `pat`);
//! - decimal/hex/octal/binary integer literals with canonical suffixes (`u8`..`isize`), `char`,
//!   `b'x'` byte, single-line `".."` string, multi-line `r#".."#` raw string, `b".."` / `br#".."#`
//!   byte string, and structured `f"..{hole:spec}.."` format-string literals;
//! - line comments `//`, outer docs `///`, inner docs `//!`, and tool-owned `/// cost:` lines
//!   validated against the grammar `CostLine` (`error[cost-line]`);
//! - maximal-munch punctuation (`==>`, `<==>`, `..=`, `++`, `<<=`, `>>=`, ..) plus the four
//!   non-fatal lexical error tokens (`MACRO_CALL`, block-comment opener, `...`, and `'[0-9]+`)
//!   with pointed Rust-habit fix-its and clean synchronization.

use derive::copy::derive;
use door::types::{DiagSeverity, Digest, DoorDiag, Diagnostic, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::fail::Fail;
use lang::ghost_num::Nat;
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::reflect::{FmtAlign, FmtKind, FmtSign};
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::{Hash, Hasher};
use tactics_api::attrs::simp;

// ---- Keyword Inventory Constants --------------------------------------------------------------------

/// Total number of strict keywords (31 Rust-derived + 10 v2-added).
pub const STRICT_KW_COUNT: usize = 41usize;

/// Total number of reserved Rust-habit keywords emitting fix-it diagnostics.
pub const RESERVED_KW_COUNT: usize = 7usize;

/// Total number of contextual keywords (18 construct/clause words + 3 quote-category words).
pub const CONTEXTUAL_KW_COUNT: usize = 21usize;

/// Maximum byte length of a single source unit (`u32::MAX` bytes, ensuring 32-bit `Span` offsets).
pub const MAX_SOURCE_LEN: usize = u32::MAX as usize;

// ---- Source Files, Spans & Line Tables --------------------------------------------------------------

/// Compact identifier of a source file in a compilation session.
pub struct FileId(pub u32);

impl FileId {
    /// Synthetic sentinel file identifier used for compiler-generated spans.
    pub const SYNTHETIC: FileId = FileId(0u32);

    /// Constructs a `FileId` from raw index `raw`.
    pub open(pub) fn from_raw(raw: u32) -> (id: FileId)
        ensures id.0 == raw
    {
        FileId(raw)
    }

    /// Underlying `u32` file index.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }
}

impl Copy for FileId {
    open(pub) fn copy(&self) -> (r: FileId)
        ensures r == *self
    {
        FileId(self.0)
    }
}

impl Clone for FileId {
    open(pub) fn clone(&self) -> (c: FileId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FileId {
    open(pub) fn eq(&self, other: &FileId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([FileId::eq]);
}

impl Ord for FileId {
    open(pub) fn cmp(&self, other: &FileId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([FileId::cmp]);
    law cmp_antisym(a, b) by crush([FileId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([FileId::cmp]);
}

impl Hash for FileId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

/// Half-open byte range `[lo, hi)` within a single source file (`lo <= hi`).
pub struct Span {
    /// Source file owning this byte range.
    pub file: FileId,
    /// Inclusive start byte offset.
    pub lo: u32,
    /// Exclusive end byte offset.
    pub hi: u32,
}

impl Span {
    /// Empty synthetic span at byte offset `0`.
    pub const DUMMY: Span = Span { file: FileId::SYNTHETIC, lo: 0u32, hi: 0u32 };

    /// Constructs a well-ordered span `[lo, hi)` in `file`.
    pub open(pub) fn new(file: FileId, lo: u32, hi: u32) -> (sp: Span)
        requires lo <= hi
        ensures sp.file == file && sp.lo == lo && sp.hi == hi
    {
        Span { file, lo, hi }
    }

    /// Byte length `hi - lo` of this span.
    pub open(pub) fn byte_len(self) -> (n: u32)
        requires self.lo <= self.hi
        ensures n == self.hi - self.lo
    {
        self.hi - self.lo
    }

    /// Whether this span covers zero bytes (`lo == hi`).
    pub open(pub) fn is_empty(self) -> (empty: bool)
        ensures empty <==> (self.lo == self.hi)
    {
        self.lo == self.hi
    }

    /// Hull covering both `self` and `other` within the same file.
    pub open(pub) fn merge(self, other: Span) -> (sp: Span)
        requires self.file == other.file && self.lo <= self.hi && other.lo <= other.hi
        ensures sp.file == self.file && sp.lo <= sp.hi
        ensures sp.lo <= self.lo && sp.lo <= other.lo
        ensures self.hi <= sp.hi && other.hi <= sp.hi
    {
        let lo = if self.lo <= other.lo { self.lo } else { other.lo };
        let hi = if self.hi >= other.hi { self.hi } else { other.hi };
        Span { file: self.file, lo, hi }
    }
}

impl Copy for Span {
    open(pub) fn copy(&self) -> (r: Span)
        ensures r == *self
    {
        Span { file: self.file.copy(), lo: self.lo, hi: self.hi }
    }
}

impl Clone for Span {
    open(pub) fn clone(&self) -> (c: Span)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Span {
    open(pub) fn eq(&self, other: &Span) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.file.eq(&other.file) && self.lo == other.lo && self.hi == other.hi
    }
    law eq_spec(a, b) by crush([Span::eq, FileId::eq_spec]);
}

/// Strictly increasing table of byte offsets where each 1-based line begins in a source file.
pub struct LineIndex {
    /// Content digest of the indexed source file.
    file_digest: Digest,
    /// Total byte length of the indexed source file.
    byte_len: u32,
    /// `line_starts[i]` is the byte offset of 1-based line `i + 1`; `line_starts[0] == 0`.
    line_starts: Vec<u32>,
} invariant {
    self.line_starts.len() > 0usize
        && self.line_starts[0usize] == 0u32
        && self.line_starts[self.line_starts.len() - 1usize] <= self.byte_len
        && forall i in 0usize..self.line_starts.len() {
            forall j in (i + 1usize)..self.line_starts.len() {
                self.line_starts[i] < self.line_starts[j]
            }
        }
}

impl LineIndex {
    /// Builds a `LineIndex` for UTF-8 source bytes `src` identified by `file_digest`.
    /// Linear single pass over `src`.
    pub fn build(file_digest: Digest, src: &[u8]) -> (idx: LineIndex) with Alloc
        requires src.len() <= MAX_SOURCE_LEN
        ensures (idx.source_len() as usize) == src.len()
    {
        let byte_len = u32::narrow(src.len());
        let mut line_starts: Vec<u32> = Vec::with_capacity((src.len() / 32usize) + 16usize);
        line_starts.push(0u32);
        for i in 0usize..src.len()
            invariant line_starts.len() > 0usize
            invariant line_starts[0usize] == 0u32
            invariant line_starts[line_starts.len() - 1usize] <= u32::narrow(i)
            invariant forall a in 0usize..line_starts.len() {
                forall b in (a + 1usize)..line_starts.len() {
                    line_starts[a] < line_starts[b]
                }
            }
        {
            if src[i] == b'\n' {
                line_starts.push(u32::narrow(i + 1usize));
            }
        }
        LineIndex {
            file_digest,
            byte_len,
            line_starts,
        }
    }

    /// Total byte length of the indexed source file.
    pub open fn source_len(&self) -> u32 {
        self.byte_len
    }

    /// Number of lines in the indexed source file (at least `1`).
    pub open fn line_count(&self) -> (n: usize)
        ensures n >= 1usize
    {
        self.line_starts.len()
    }

    /// Maps byte offset `offset` to 1-based `(line, col)` in O(log lines) binary search.
    pub fn line_col(&self, offset: u32) -> (lc: (u32, u32))
        requires offset <= self.source_len()
        ensures lc.0 >= 1u32 && lc.1 >= 1u32
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.line_starts.len();
        while lo + 1usize < hi
            invariant lo < hi && hi <= self.line_starts.len()
            invariant self.line_starts[lo] <= offset
            decreases hi - lo
        {
            let mid = lo + ((hi - lo) / 2usize);
            if self.line_starts[mid] <= offset {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let line = if lo < (u32::MAX as usize) {
            u32::narrow(lo) + 1u32
        } else {
            u32::MAX
        };
        let diff = offset - self.line_starts[lo];
        let col = if diff < u32::MAX {
            diff + 1u32
        } else {
            u32::MAX
        };
        (line, col)
    }

    /// Converts byte-offset `sp` into a `door::types::SourceSpan` for diagnostic emission.
    pub fn to_source_span(&self, sp: Span) -> (out: SourceSpan)
        requires sp.lo <= sp.hi && sp.hi <= self.source_len()
        ensures out.line >= 1u32 && out.col >= 1u32 && out.len == sp.byte_len()
    {
        let (line, col) = self.line_col(sp.lo);
        SourceSpan {
            file: self.file_digest.copy(),
            line,
            col,
            len: sp.hi - sp.lo,
        }
    }
}

// ---- Keyword Enums ----------------------------------------------------------------------------------

/// All 41 strict keywords of Tactile (31 Rust-derived + 10 v2-added).
#[derive(Copy, Eq)]
pub enum Keyword {
    // 31 Rust-derived strict keywords:
    As,
    Break,
    Const,
    Continue,
    Crate,
    Else,
    Enum,
    False,
    Fn,
    For,
    If,
    Impl,
    In,
    Let,
    Loop,
    Match,
    Mod,
    Move,
    Mut,
    Pub,
    Return,
    SelfLower,
    SelfUpper,
    Struct,
    Super,
    Trait,
    True,
    Type,
    Use,
    Where,
    While,
    // 10 added strict keywords:
    Ghost,
    Law,
    Effect,
    Handle,
    Resume,
    Forall,
    Exists,
    Assert,
    Calc,
    By,
}

/// The 7 reserved Rust-habit keywords, each producing a pointed fix-it diagnostic.
#[derive(Copy, Eq)]
pub enum ReservedKw {
    Async,
    Await,
    Dyn,
    Extern,
    Ref,
    Static,
    Unsafe,
}

/// The 21 contextual keywords: ordinary `IDENT` tokens treated as keywords only in their
/// grammar positions.
#[derive(Copy, Eq)]
pub enum ContextKw {
    // 18 construct and clause words:
    Requires,
    Ensures,
    OkIf,
    Exits,
    Decreases,
    Invariant,
    Returns,
    With,
    From,
    Open,
    Linear,
    Ctl,
    Asm,
    Comptime,
    Quote,
    Induction,
    Using,
    Defer,
    // 3 non-strict quote-category words (`type` is already `Keyword::Type`):
    Expr,
    Arm,
    Pat,
}

/// Classification of an unescaped ASCII word read by the lexer.
#[derive(Copy, Eq)]
pub enum WordClass {
    /// Strict keyword (one of the 41).
    Strict(Keyword),
    /// Reserved Rust-habit keyword (one of the 7).
    Reserved(ReservedKw),
    /// Ordinary identifier that may act as one of the 21 contextual keywords.
    Contextual(ContextKw),
    /// Plain identifier carrying no keyword role.
    Ident,
}

/// Classifies an unescaped ASCII identifier slice into strict, reserved, contextual, or plain
/// identifier. Raw `r#ident` words bypass this classifier entirely.
pub open(pub) fn classify_word(bytes: &[u8]) -> (cls: WordClass)
    ensures bytes.len() == 0usize ==> cls == WordClass::Ident
{
    match bytes {
        // 31 Rust-derived strict keywords:
        b"as" => WordClass::Strict(Keyword::As),
        b"break" => WordClass::Strict(Keyword::Break),
        b"const" => WordClass::Strict(Keyword::Const),
        b"continue" => WordClass::Strict(Keyword::Continue),
        b"crate" => WordClass::Strict(Keyword::Crate),
        b"else" => WordClass::Strict(Keyword::Else),
        b"enum" => WordClass::Strict(Keyword::Enum),
        b"false" => WordClass::Strict(Keyword::False),
        b"fn" => WordClass::Strict(Keyword::Fn),
        b"for" => WordClass::Strict(Keyword::For),
        b"if" => WordClass::Strict(Keyword::If),
        b"impl" => WordClass::Strict(Keyword::Impl),
        b"in" => WordClass::Strict(Keyword::In),
        b"let" => WordClass::Strict(Keyword::Let),
        b"loop" => WordClass::Strict(Keyword::Loop),
        b"match" => WordClass::Strict(Keyword::Match),
        b"mod" => WordClass::Strict(Keyword::Mod),
        b"move" => WordClass::Strict(Keyword::Move),
        b"mut" => WordClass::Strict(Keyword::Mut),
        b"pub" => WordClass::Strict(Keyword::Pub),
        b"return" => WordClass::Strict(Keyword::Return),
        b"self" => WordClass::Strict(Keyword::SelfLower),
        b"Self" => WordClass::Strict(Keyword::SelfUpper),
        b"struct" => WordClass::Strict(Keyword::Struct),
        b"super" => WordClass::Strict(Keyword::Super),
        b"trait" => WordClass::Strict(Keyword::Trait),
        b"true" => WordClass::Strict(Keyword::True),
        b"type" => WordClass::Strict(Keyword::Type),
        b"use" => WordClass::Strict(Keyword::Use),
        b"where" => WordClass::Strict(Keyword::Where),
        b"while" => WordClass::Strict(Keyword::While),
        // 10 added strict keywords:
        b"ghost" => WordClass::Strict(Keyword::Ghost),
        b"law" => WordClass::Strict(Keyword::Law),
        b"effect" => WordClass::Strict(Keyword::Effect),
        b"handle" => WordClass::Strict(Keyword::Handle),
        b"resume" => WordClass::Strict(Keyword::Resume),
        b"forall" => WordClass::Strict(Keyword::Forall),
        b"exists" => WordClass::Strict(Keyword::Exists),
        b"assert" => WordClass::Strict(Keyword::Assert),
        b"calc" => WordClass::Strict(Keyword::Calc),
        b"by" => WordClass::Strict(Keyword::By),
        // 7 reserved Rust-habit keywords:
        b"async" => WordClass::Reserved(ReservedKw::Async),
        b"await" => WordClass::Reserved(ReservedKw::Await),
        b"dyn" => WordClass::Reserved(ReservedKw::Dyn),
        b"extern" => WordClass::Reserved(ReservedKw::Extern),
        b"ref" => WordClass::Reserved(ReservedKw::Ref),
        b"static" => WordClass::Reserved(ReservedKw::Static),
        b"unsafe" => WordClass::Reserved(ReservedKw::Unsafe),
        // 21 contextual keywords:
        b"requires" => WordClass::Contextual(ContextKw::Requires),
        b"ensures" => WordClass::Contextual(ContextKw::Ensures),
        b"ok_if" => WordClass::Contextual(ContextKw::OkIf),
        b"exits" => WordClass::Contextual(ContextKw::Exits),
        b"decreases" => WordClass::Contextual(ContextKw::Decreases),
        b"invariant" => WordClass::Contextual(ContextKw::Invariant),
        b"returns" => WordClass::Contextual(ContextKw::Returns),
        b"with" => WordClass::Contextual(ContextKw::With),
        b"from" => WordClass::Contextual(ContextKw::From),
        b"open" => WordClass::Contextual(ContextKw::Open),
        b"linear" => WordClass::Contextual(ContextKw::Linear),
        b"ctl" => WordClass::Contextual(ContextKw::Ctl),
        b"asm" => WordClass::Contextual(ContextKw::Asm),
        b"comptime" => WordClass::Contextual(ContextKw::Comptime),
        b"quote" => WordClass::Contextual(ContextKw::Quote),
        b"induction" => WordClass::Contextual(ContextKw::Induction),
        b"using" => WordClass::Contextual(ContextKw::Using),
        b"defer" => WordClass::Contextual(ContextKw::Defer),
        b"expr" => WordClass::Contextual(ContextKw::Expr),
        b"arm" => WordClass::Contextual(ContextKw::Arm),
        b"pat" => WordClass::Contextual(ContextKw::Pat),
        _ => WordClass::Ident,
    }
}

/// Whether strict keyword `kw` is a path-root keyword (`self`, `Self`, `super`, `crate`),
/// which cannot appear as a member name after `.` or `::`.
pub open(pub) fn is_path_root_kw(kw: Keyword) -> (root: bool)
    ensures root <==> (kw == Keyword::SelfLower || kw == Keyword::SelfUpper
        || kw == Keyword::Super || kw == Keyword::Crate)
{
    match kw {
        Keyword::SelfLower | Keyword::SelfUpper | Keyword::Super | Keyword::Crate => true,
        _ => false,
    }
}

/// Returns the pointed Tactile fix-it explanation for a reserved Rust-habit keyword.
pub fn reserved_kw_fixit(kw: ReservedKw) -> (msg: &str) from 'static
    ensures !msg.is_empty()
{
    match kw {
        ReservedKw::Async => "`async` is reserved in Tactile; model cooperative suspension with algebraic `effect`s",
        ReservedKw::Await => "`await` is reserved in Tactile; invoke effect operations directly as `E::op(args)`",
        ReservedKw::Dyn => "`dyn` is reserved in Tactile; use an `enum`, generic parameters, or `#[dict]`",
        ReservedKw::Extern => "`extern` is reserved in Tactile; bind foreign symbols with `#[ffi(\"sym\")]` or `#[syscall(\"name\")]`",
        ReservedKw::Ref => "`ref` is reserved in Tactile; pattern binding modes are inferred automatically",
        ReservedKw::Static => "`static` is reserved in Tactile; use `const` for constants or an `effect` for scoped state",
        ReservedKw::Unsafe => "`unsafe` is reserved in Tactile; nothing is unsafe — raw-pointer ops take linear ghost tokens (`PointsTo`)",
    }
}

/// Returns the pointed Tactile fix-it message for a `MACRO_CALL` error token.
pub fn macro_call_fixit(name: &[u8]) -> (msg: &str) from 'static
    ensures !msg.is_empty()
{
    match name {
        b"assert" => "replace with `assert c;` (proved, erased) or `if !c { unreachable() }` (insert a space for `assert !(c);`)",
        b"assert_eq" => "replace with `assert a == b;`",
        b"assert_ne" => "replace with `assert a != b;`",
        b"println" => "replace with `io::println(f\"..\")` (with `World`)",
        b"eprintln" => "replace with `io::eprintln(f\"..\")` (with `World`)",
        b"write" => "replace with `b.write_fmt(f\"..\")`",
        b"format" => "replace with `String::from_fmt(f\"..\")` (with `Alloc`) or `FmtBuf::<N>::from_fmt(f\"..\")`",
        b"vec" => "replace with `Vec::from([..])` (with `Alloc`), `Vec::filled(n, x)`, or `&[..]`",
        b"todo" => "replace with `todo()` (empty row, listed as open debt by `--leaves`)",
        b"unimplemented" => "replace with `todo()`",
        b"unreachable" => "replace with `unreachable()`",
        b"panic" => "replace with `trap(TrapKind::Abort(code))` (with `trap`) or `Abort::abort(code)`",
        b"matches" => "replace with `match e { P => true, _ => false }`",
        _ => "Tactile has no `!` macro calls; use functions, f-strings `f\"..\"`, `#[derive(..)]`, or `comptime f(..);`",
    }
}

// ---- Literals, Punctuation, Format Strings & Tool-Owned Cost Lines --

/// Numeric base of an integer literal.
#[derive(Copy, Eq)]
pub enum IntRadix {
    Dec,
    Hex,
    Oct,
    Bin,
}

/// Optional explicit type suffix on an integer literal (the grammar `INT_SUFFIX`).
#[derive(Copy, Eq)]
pub enum IntSuffix {
    None,
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
}

/// Parsed metadata of an integer literal token.
#[derive(Copy, Eq)]
pub struct IntLitData {
    /// Numeric base (`Dec`, `Hex`, `Oct`, `Bin`).
    pub radix: IntRadix,
    /// Optional explicit type suffix.
    pub suffix: IntSuffix,
    /// Span of the digit payload (excluding prefix `0x`/`0o`/`0b` and suffix).
    pub digits: Span,
    /// Whether an underscore immediately preceded the suffix (`0_u32`, normalized by formatter).
    pub underscore_before_suffix: bool,
    /// Fast-path `u64` value when the literal fits in 64 unsigned bits; `Option::None` for
    /// wider ghost `Nat`/`Int` literals decoded on demand from `digits`.
    pub value_u64: Option<u64>,
}

/// One segment of a format-string hole path (`IDENT`, `self`, or tuple index `DEC`).
#[derive(Copy, Eq)]
pub enum FmtHoleSeg {
    /// `self` root segment.
    SelfLower(Span),
    /// Identifier root or field segment.
    Ident(Span),
    /// Decimal tuple index segment (after `.`).
    TupleIndex(u32, Span),
}

/// Format-string hole expression `( IDENT | 'self' ) ( '.' ( IDENT | DEC ) )*`.
pub struct FmtHole {
    /// Byte span covering the hole path inside `{ .. }`.
    pub span: Span,
    /// Non-empty sequence of path segments (`segs[0]` is `SelfLower` or `Ident`).
    pub segs: Vec<FmtHoleSeg>,
}

/// Width or precision operand in an `f".."` format specifier (`DEC | HOLE '$'`).
pub enum FmtCount {
    /// Literal decimal count (`{x:7}`).
    Lit(u32),
    /// Dynamic hole reference (`{x:w$}`).
    Hole(FmtHole),
}

/// Parsed `:FSPEC` suffix on a format-string hole.
pub struct FmtSpecAst {
    /// Optional fill Unicode scalar preceding alignment.
    pub fill: Option<char>,
    /// Optional alignment (`<`, `^`, `>`).
    pub align: Option<FmtAlign>,
    /// Optional sign directive (`+`, `-`).
    pub sign: Option<FmtSign>,
    /// Alternate `#` flag.
    pub alt: bool,
    /// Leading `0` zero-padding flag.
    pub zero_pad: bool,
    /// Optional minimum width.
    pub width: Option<FmtCount>,
    /// Optional precision after `.`.
    pub prec: Option<FmtCount>,
    /// Presentation verb (`Display`, `Debug`, `LowerHex`, `UpperHex`, `Octal`, `Binary`).
    pub kind: FmtKind,
}

/// One piece of a lexed `f".."` format string (the grammar `F_STRING`).
pub enum FmtPiece {
    /// Static literal chunk (with `{{`/`}}` and standard escapes decoded).
    Literal(String, Span),
    /// Interpolated `{hole[:spec]}` expression.
    Hole {
        /// Parsed path inside `{ .. }`.
        hole: FmtHole,
        /// Optional parsed format specifier after `:`.
        spec: Option<FmtSpecAst>,
        /// Full span from `{` to `}` inclusive.
        span: Span,
    },
}

/// Complete decoded payload of an `F_STRING` token.
pub struct FStringLit {
    /// Ordered pieces comprising the format string.
    pub pieces: Vec<FmtPiece>,
    /// Span covering the full `f".."` token.
    pub span: Span,
}

/// Measurement unit in a tool-owned `/// cost:` doc line (the grammar `CostUnit`).
#[derive(Copy, Eq)]
pub enum CostUnit {
    Insn,
    Load,
    Store,
    Alloc,
    Step,
}

/// Single counted metric in a `/// cost:` specification (`DEC ' ' CostUnit`).
#[derive(Copy, Eq)]
pub struct CostEntry {
    /// Measured count.
    pub count: u64,
    /// Measurement unit.
    pub unit: CostUnit,
}

/// Post-proof check count clause in `/// cost:` (the grammar `CostChecks`).
#[derive(Copy, Eq)]
pub enum CostChecks {
    /// `no check after proof`.
    NoCheck,
    /// `<n> check(s) after proof`.
    Checks(u64),
}

/// Parsed tool-owned `/// cost: <CostSpec> [<UsePath>]` line.
pub struct CostLineAst {
    /// `true` when `<CostSpec>` is `zero-cost`.
    pub is_zero_cost: bool,
    /// Counted units when `is_zero_cost == false`.
    pub counts: Vec<CostEntry>,
    /// Optional `per <IDENT>` denominator span.
    pub per_unit: Option<Span>,
    /// Optional `; <CostChecks>` suffix.
    pub checks: Option<CostChecks>,
    /// Span of the backing `[<UsePath>]` zero-cost test or bench path.
    pub bench_path: Span,
    /// Span covering the full `/// cost:` line.
    pub span: Span,
}

/// All punctuation and operator tokens.
#[derive(Copy, Eq)]
pub enum Punct {
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Arrow,
    FatArrow,
    Dot,
    DotDot,
    DotDotEq,
    Pound,
    Dollar,
    Question,
    At,
    Underscore,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Caret,
    Bang,
    Amp,
    Pipe,
    AndAnd,
    OrOr,
    Shl,
    Shr,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Implies,
    Iff,
    PlusPlus,
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    CaretEq,
    AmpEq,
    PipeEq,
    ShlEq,
    ShrEq,
}

/// Non-fatal lexical error token classification.
#[derive(Copy, Eq)]
pub enum LexErrKind {
    /// `MACRO_CALL`: adjacent word + `!` + `(`, `[`, or `{` with zero whitespace (`error[macro-call]`).
    MacroCall {
        /// Span of the macro name preceding `!`.
        name_span: Span,
        /// Opening delimiter byte (`b'('`, `b'['`, or `b'{'`).
        delim: u8,
    },
    /// Block-comment opener: no block comments in Tactile (fix-it: `//`).
    BlockComment {
        /// `true` if EOF was reached before the matching closing delimiter.
        unterminated: bool,
    },
    /// `...` range error token (fix-it: `..=`).
    TripleDot,
    /// `'[0-9]+` numeric label not closed by `'` (fix-it: label the loop `'l:`).
    NumericLabel,
    /// Unrecognized byte outside comments and literals.
    UnknownByte(u8),
    /// Invalid raw identifier (`r#self`, `r#Self`, `r#super`, `r#crate`, `r#_`, or missing ident).
    InvalidRawIdent,
    /// Multi-scalar character literal such as `'ab'`.
    MultiCharLit,
    /// Unterminated single-line string, char, byte, or `f".."` literal reaching line end or EOF.
    UnterminatedLit,
    /// Unterminated raw string `r#"` or `br#"` reaching EOF.
    UnterminatedRawString,
    /// Malformed escape sequence inside a char, byte, or string literal.
    InvalidEscape,
    /// Malformed `{hole[:spec]}` inside an `f".."` format string.
    InvalidFStringHole,
    /// Unrecognized or malformed integer literal suffix.
    InvalidIntSuffix,
    /// Non-ASCII character in identifier position.
    NonAsciiIdent,
    /// Malformed or hand-written `/// cost:` line (`error[cost-line]`).
    InvalidCostLine,
}

/// Payload-carrying token kind produced by `Lexer`.
#[derive(Copy, Eq)]
pub enum TokKind {
    /// Unescaped ASCII identifier (may also match one of the 21 contextual keywords).
    Ident(Option<ContextKw>),
    /// Raw escaped identifier `r#word` (`r#` stripped; never matches any keyword).
    RawIdent,
    /// One of the 41 strict keywords.
    Kw(Keyword),
    /// One of the 7 reserved Rust-habit keywords (diagnostic emitted during lexing).
    Reserved(ReservedKw),
    /// Label `'name` (loop/block label, `'static`, or loop segment `f::'search`).
    Label,
    /// Integer literal with radix, suffix, and optional fast-path `u64` value.
    Int(IntLitData),
    /// Unicode scalar `char` literal `'x'`.
    Char(char),
    /// ASCII byte `u8` literal `b'x'`.
    Byte(u8),
    /// Single-line UTF-8 string literal `".."`.
    Str,
    /// Raw UTF-8 string literal `r".."`, `r#".."#` (carries the `#` delimiter count `n`).
    RawStr(u8),
    /// Byte string literal `b".."` or `br#".."#`.
    ByteStr,
    /// Format string literal `f".."` (decoded payload index in `LexOutput::fstrings`).
    FStr(u32),
    /// Outer doc comment `///..` (index into `LexOutput::docs`).
    OuterDoc(u32),
    /// Tool-owned `/// cost: ..` outer doc line (index into `LexOutput::cost_lines`).
    CostDoc(u32),
    /// Inner doc comment `//!..` (index into `LexOutput::docs`).
    InnerDoc(u32),
    /// Punctuation or operator token.
    Punct(Punct),
    /// Non-fatal lexical error token allowing parsing and recovery to continue.
    Error(LexErrKind),
    /// End-of-file sentinel (always the final token in a token stream).
    Eof,
}

/// One lexed token with its exact byte span and adjacent-whitespace metadata.
#[derive(Copy, Eq)]
pub struct Token {
    /// Classification and inline payload of this token.
    pub kind: TokKind,
    /// Exact byte span `[lo, hi)` in its source file.
    pub span: Span,
    /// `true` when at least one whitespace character or comment preceded this token
    /// (preserved so parser-side splits `>>`, `>=`, `>>=`, `<<`, `&&` never glue separated tokens).
    pub space_before: bool,
}

/// Fatal lexical limit error (only for sources exceeding `u32::MAX` bytes).
#[derive(Copy, Eq)]
pub enum LexErr {
    /// Source exceeds `MAX_SOURCE_LEN` (`u32::MAX` bytes).
    SourceTooLong {
        /// Source file identifier.
        file: FileId,
        /// Observed byte length.
        len: usize,
    },
}

/// Complete output of lexing one source file: token stream plus side tables for decoded
/// strings, f-strings, doc comments, and `/// cost:` lines.
pub struct LexOutput {
    /// Source file identifier.
    pub file: FileId,
    /// Line-start table for byte-offset to `(line, col)` translation.
    pub lines: LineIndex,
    /// Token stream guaranteed non-empty and terminated by `TokKind::Eof`.
    pub tokens: Vec<Token>,
    /// Decoded `f".."` format-string payloads indexed by `TokKind::FStr(idx)`.
    pub fstrings: Vec<FStringLit>,
    /// Doc comment text payloads indexed by `TokKind::OuterDoc(idx)` and `TokKind::InnerDoc(idx)`.
    pub docs: Vec<String>,
    /// Parsed `/// cost:` lines indexed by `TokKind::CostDoc(idx)`.
    pub cost_lines: Vec<CostLineAst>,
}

impl LexOutput {
    /// Ghost well-formedness predicate: token stream is non-empty and ends with `TokKind::Eof`.
    pub open(pub) ghost fn is_well_formed(&self) -> bool {
        self.tokens.len() > 0usize
            && self.tokens[self.tokens.len() - 1usize].kind == TokKind::Eof
    }
}

// ---- Lexer Cursor & Operations ----------------------------------------------------------------------

/// Single-pass UTF-8 cursor over source bytes.
///
/// Every lexical decision inspects at most two bytes/tokens. Non-fatal
/// lexical errors (`MACRO_CALL`, block comments, `...`, numeric labels, bad escapes, bad cost
/// lines) report via `Diag` and emit `TokKind::Error(..)` so downstream parsing recovers cleanly.
pub struct Lexer {
    file: FileId,
    src: &[u8],
    pos: usize,
    fstrings: Vec<FStringLit>,
    docs: Vec<String>,
    cost_lines: Vec<CostLineAst>,
} invariant {
    self.pos <= self.src.len() && self.src.len() <= MAX_SOURCE_LEN
}

impl Lexer {
    /// Ghost view of the lexer's source file identifier (for `pub` contracts over private fields).
    pub ghost fn file_id(&self) -> FileId {
        self.file
    }

    /// Ghost view of the lexer's source bytes (for `pub` contracts over private fields).
    pub ghost fn input(&self) -> (s: Seq<u8>)
        ensures s.len() <= MAX_SOURCE_LEN
    {
        self.src.view()
    }

    /// Ghost view of the current byte cursor position.
    pub ghost fn pos(&self) -> (p: usize)
        ensures p <= self.input().len()
    {
        self.pos
    }

    /// Creates a new `Lexer` positioned at byte `0` of `src`.
    pub fn new(file: FileId, src: &[u8]) -> (lx: Lexer) with Alloc
        requires src.len() <= MAX_SOURCE_LEN
        ensures lx.file_id() == file && lx.input() == src.view() && lx.pos() == 0usize
    {
        Lexer {
            file,
            src,
            pos: 0usize,
            fstrings: Vec::new(),
            docs: Vec::new(),
            cost_lines: Vec::new(),
        }
    }

    /// Returns the source slice covered by `sp`, borrowing only `self`'s carried `src` loan
    /// (`from *self`).
    pub fn text(&self, sp: Span) -> (slice: &[u8]) from *self
        requires sp.lo <= sp.hi && (sp.hi as usize) <= self.input().len()
        ensures slice.view() == self.input()[sp.lo..sp.hi]
    {
        &self.src[sp.lo as usize..sp.hi as usize]
    }
}

// ---- Private Lexical Classification & UTF-8 Helpers -------------------------------------------------

fn emit_lex_diag(code: &str, msg: &str, help: Option<&str>) with Diag + Alloc {
    let mut d = DoorDiag::error(String::from_str(code), String::from_str(msg));
    match help {
        Option::Some(h) => {
            d.help = Option::Some(String::from_str(h));
        }
        Option::None => {}
    }
    Diag::report(d);
}

fn is_ascii_alpha(b: u8) -> bool {
    (b'a' <= b && b <= b'z') || (b'A' <= b && b <= b'Z')
}

fn is_ascii_digit(b: u8) -> bool {
    b'0' <= b && b <= b'9'
}

fn is_ascii_ident_start(b: u8) -> bool {
    is_ascii_alpha(b) || b == b'_'
}

fn is_ascii_ident_continue(b: u8) -> bool {
    is_ascii_ident_start(b) || is_ascii_digit(b)
}

fn is_eol_byte(b: u8) -> bool {
    b == b'\n' || b == b'\r'
}

fn hex_digit_val(b: u8) -> Option<u32> {
    if b'0' <= b && b <= b'9' {
        Option::Some((b - b'0') as u32)
    } else if b'a' <= b && b <= b'f' {
        Option::Some(((b - b'a') as u32) + 10u32)
    } else if b'A' <= b && b <= b'F' {
        Option::Some(((b - b'A') as u32) + 10u32)
    } else {
        Option::None
    }
}

fn radix_digit_val(b: u8, radix: IntRadix) -> Option<u64> {
    match radix {
        IntRadix::Dec => {
            if b'0' <= b && b <= b'9' {
                Option::Some((b - b'0') as u64)
            } else {
                Option::None
            }
        }
        IntRadix::Hex => match hex_digit_val(b) {
            Option::Some(v) => Option::Some(v as u64),
            Option::None => Option::None,
        },
        IntRadix::Oct => {
            if b'0' <= b && b <= b'7' {
                Option::Some((b - b'0') as u64)
            } else {
                Option::None
            }
        }
        IntRadix::Bin => {
            if b == b'0' || b == b'1' {
                Option::Some((b - b'0') as u64)
            } else {
                Option::None
            }
        }
    }
}

fn radix_base(radix: IntRadix) -> u64 {
    match radix {
        IntRadix::Dec => 10u64,
        IntRadix::Hex => 16u64,
        IntRadix::Oct => 8u64,
        IntRadix::Bin => 2u64,
    }
}

fn slice_starts_with(haystack: &[u8], prefix: &[u8]) -> bool {
    haystack.len() >= prefix.len() && haystack.sub_slice(0usize, prefix.len()) == prefix
}

/// Decodes one valid RFC 3629 UTF-8 Unicode scalar starting at `src[pos]`, returning `(ch, width)`.
fn decode_utf8_at(src: &[u8], pos: usize) -> (res: Option<(char, usize)>)
    requires pos <= src.len()
    ensures match res {
        Option::Some((_, w)) => w >= 1usize && w <= 4usize && pos + w <= src.len(),
        Option::None => true,
    }
{
    if pos >= src.len() {
        return Option::None;
    }
    let b0 = src[pos];
    if b0 <= 0x7fu8 {
        return Option::Some((char::narrow(b0 as u32), 1usize));
    }
    if 0xc2u8 <= b0 && b0 <= 0xdfu8 {
        if pos + 2usize > src.len() {
            return Option::None;
        }
        let b1 = src[pos + 1usize];
        if (b1 & 0xc0u8) != 0x80u8 {
            return Option::None;
        }
        let cp: u32 = (((b0 & 0x1fu8) as u32) << 6u32) | ((b1 & 0x3fu8) as u32);
        match char::from_u32(cp) {
            Option::Some(c) => Option::Some((c, 2usize)),
            Option::None => Option::None,
        }
    } else if 0xe0u8 <= b0 && b0 <= 0xefu8 {
        if pos + 3usize > src.len() {
            return Option::None;
        }
        let b1 = src[pos + 1usize];
        let b2 = src[pos + 2usize];
        let b1_ok = if b0 == 0xe0u8 {
            0xa0u8 <= b1 && b1 <= 0xbfu8
        } else if b0 == 0xedu8 {
            0x80u8 <= b1 && b1 <= 0x9fu8
        } else {
            (b1 & 0xc0u8) == 0x80u8
        };
        if !b1_ok || (b2 & 0xc0u8) != 0x80u8 {
            return Option::None;
        }
        let cp: u32 = (((b0 & 0x0fu8) as u32) << 12u32)
            | (((b1 & 0x3fu8) as u32) << 6u32)
            | ((b2 & 0x3fu8) as u32);
        match char::from_u32(cp) {
            Option::Some(c) => Option::Some((c, 3usize)),
            Option::None => Option::None,
        }
    } else if 0xf0u8 <= b0 && b0 <= 0xf4u8 {
        if pos + 4usize > src.len() {
            return Option::None;
        }
        let b1 = src[pos + 1usize];
        let b2 = src[pos + 2usize];
        let b3 = src[pos + 3usize];
        let b1_ok = if b0 == 0xf0u8 {
            0x90u8 <= b1 && b1 <= 0xbfu8
        } else if b0 == 0xf4u8 {
            0x80u8 <= b1 && b1 <= 0x8fu8
        } else {
            (b1 & 0xc0u8) == 0x80u8
        };
        if !b1_ok || (b2 & 0xc0u8) != 0x80u8 || (b3 & 0xc0u8) != 0x80u8 {
            return Option::None;
        }
        let cp: u32 = (((b0 & 0x07u8) as u32) << 18u32)
            | (((b1 & 0x3fu8) as u32) << 12u32)
            | (((b2 & 0x3fu8) as u32) << 6u32)
            | ((b3 & 0x3fu8) as u32);
        match char::from_u32(cp) {
            Option::Some(c) => Option::Some((c, 4usize)),
            Option::None => Option::None,
        }
    } else {
        Option::None
    }
}

/// Lossily decodes `bytes` into an owned valid UTF-8 `String` (substituting U+FFFD on invalid bytes).
fn decode_utf8_lossy(bytes: &[u8]) -> String with Alloc {
    let mut out = String::new();
    let mut i: usize = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len()
        decreases bytes.len() - i
    {
        match decode_utf8_at(bytes, i) {
            Option::Some((c, w)) => {
                out.push(c);
                i += w;
            }
            Option::None => {
                out.push(char::REPLACEMENT_CHARACTER);
                i += 1usize;
            }
        }
    }
    out
}

/// Parses a `DEC` integer (`[0-9] ([0-9] | '_' [0-9])*`) starting at `bytes[start]`.
fn parse_dec_u64_at(bytes: &[u8], start: usize) -> Option<(u64, usize)>
    requires start <= bytes.len()
{
    if start >= bytes.len() || !is_ascii_digit(bytes[start]) {
        return Option::None;
    }
    let mut p = start;
    let mut acc: u64 = 0u64;
    let mut overflow = false;
    while p < bytes.len()
        invariant start <= p && p <= bytes.len()
        decreases bytes.len() - p
    {
        let b = bytes[p];
        if is_ascii_digit(b) {
            let d = (b - b'0') as u64;
            if !overflow && acc <= ((u64::MAX - d) / 10u64) {
                acc = (acc * 10u64) + d;
            } else {
                overflow = true;
            }
            p += 1usize;
        } else if b == b'_' && (p + 1usize) < bytes.len() && is_ascii_digit(bytes[p + 1usize]) {
            p += 1usize;
        } else {
            break;
        }
    }
    if overflow {
        Option::None
    } else {
        Option::Some((acc, p))
    }
}

fn is_forbidden_raw_ident(word: &[u8]) -> bool {
    word == b"self" || word == b"Self" || word == b"super" || word == b"crate" || word == b"_"
}

fn classify_int_suffix(word: &[u8]) -> Option<IntSuffix> {
    match word {
        b"u8" => Option::Some(IntSuffix::U8),
        b"u16" => Option::Some(IntSuffix::U16),
        b"u32" => Option::Some(IntSuffix::U32),
        b"u64" => Option::Some(IntSuffix::U64),
        b"usize" => Option::Some(IntSuffix::Usize),
        b"i8" => Option::Some(IntSuffix::I8),
        b"i16" => Option::Some(IntSuffix::I16),
        b"i32" => Option::Some(IntSuffix::I32),
        b"i64" => Option::Some(IntSuffix::I64),
        b"isize" => Option::Some(IntSuffix::Isize),
        _ => Option::None,
    }
}

fn match_close_delim(open_delim: u8) -> u8 {
    if open_delim == b'(' {
        b')'
    } else if open_delim == b'[' {
        b']'
    } else {
        b'}'
    }
}

fn is_fmt_align_byte(b: u8) -> Option<FmtAlign> {
    if b == b'<' {
        Option::Some(FmtAlign::Left)
    } else if b == b'^' {
        Option::Some(FmtAlign::Center)
    } else if b == b'>' {
        Option::Some(FmtAlign::Right)
    } else {
        Option::None
    }
}

impl Lexer {
    fn peek_byte(&self) -> Option<u8>
        requires self.invariant()
    {
        if self.pos < self.src.len() {
            Option::Some(self.src[self.pos])
        } else {
            Option::None
        }
    }

    fn peek_byte_at(&self, delta: usize) -> Option<u8>
        requires self.invariant()
    {
        if delta < (self.src.len() - self.pos) {
            Option::Some(self.src[self.pos + delta])
        } else {
            Option::None
        }
    }

    fn make_span(&self, lo: usize, hi: usize) -> (sp: Span)
        requires self.invariant() && lo <= hi && hi <= self.src.len()
        ensures sp.file == self.file && sp.lo <= sp.hi && (sp.lo as usize) == lo && (sp.hi as usize) == hi
    {
        Span::new(self.file, u32::narrow(lo), u32::narrow(hi))
    }

    /// Scans an escape sequence immediately after `\` in a char, byte, or string literal.
    fn scan_escape(&mut self, byte_only: bool) -> Option<u32>
        requires self.invariant()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        let b = match self.peek_byte() {
            Option::Some(v) => v,
            Option::None => return Option::None,
        };
        if b == b'n' {
            self.pos += 1usize;
            Option::Some(0x0au32)
        } else if b == b'r' {
            self.pos += 1usize;
            Option::Some(0x0du32)
        } else if b == b't' {
            self.pos += 1usize;
            Option::Some(0x09u32)
        } else if b == b'\\' {
            self.pos += 1usize;
            Option::Some(0x5cu32)
        } else if b == b'0' {
            self.pos += 1usize;
            Option::Some(0x00u32)
        } else if b == b'\'' {
            self.pos += 1usize;
            Option::Some(0x27u32)
        } else if b == b'"' {
            self.pos += 1usize;
            Option::Some(0x22u32)
        } else if b == b'x' {
            self.pos += 1usize;
            let h1 = match self.peek_byte() {
                Option::Some(c) => match hex_digit_val(c) {
                    Option::Some(v) => {
                        self.pos += 1usize;
                        v
                    }
                    Option::None => return Option::None,
                },
                Option::None => return Option::None,
            };
            let h2 = match self.peek_byte() {
                Option::Some(c) => match hex_digit_val(c) {
                    Option::Some(v) => {
                        self.pos += 1usize;
                        v
                    }
                    Option::None => return Option::None,
                },
                Option::None => return Option::None,
            };
            if !byte_only && h1 > 7u32 {
                return Option::None;
            }
            Option::Some((h1 << 4u32) | h2)
        } else if !byte_only && b == b'u' {
            self.pos += 1usize;
            if self.peek_byte() != Option::Some(b'{') {
                return Option::None;
            }
            self.pos += 1usize;
            let mut val: u32 = 0u32;
            let mut digits: u32 = 0u32;
            while self.pos < self.src.len()
                invariant self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
                decreases self.src.len() - self.pos
            {
                let c = self.src[self.pos];
                if c == b'}' {
                    self.pos += 1usize;
                    if digits >= 1u32 && digits <= 6u32 && char::is_valid_u32(val) {
                        return Option::Some(val);
                    } else {
                        return Option::None;
                    }
                }
                match hex_digit_val(c) {
                    Option::Some(v) => {
                        self.pos += 1usize;
                        if digits < 6u32 {
                            val = (val << 4u32) | v;
                        }
                        digits += 1u32;
                    }
                    Option::None => return Option::None,
                }
            }
            Option::None
        } else {
            if !is_eol_byte(b) {
                self.pos += 1usize;
            }
            Option::None
        }
    }

    /// Checks whether the bytes starting at `self.pos` open a raw string (`#*"`), returning the
    /// number of `#` delimiters if so (without advancing `self.pos`).
    fn peek_raw_string_hashes(&self) -> Option<usize>
        requires self.invariant()
    {
        let mut n: usize = 0usize;
        while (self.pos + n) < self.src.len() && self.src[self.pos + n] == b'#'
            invariant self.pos + n <= self.src.len()
            decreases self.src.len() - (self.pos + n)
        {
            n += 1usize;
        }
        if (self.pos + n) < self.src.len() && self.src[self.pos + n] == b'"' {
            Option::Some(n)
        } else {
            Option::None
        }
    }

    /// Scans a raw string or raw byte string starting at the first `#` or `"` (after `r` or `br`).
    fn scan_raw_string(&mut self, is_byte: bool, hashes: usize) -> TokKind with Diag + Alloc
        requires self.invariant() && (self.pos + hashes) < self.src.len() && self.src[self.pos + hashes] == b'"'
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        self.pos += hashes + 1usize;
        let mut bad_non_ascii = false;
        while self.pos < self.src.len()
            invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
            decreases self.src.len() - self.pos
        {
            let b = self.src[self.pos];
            if b == b'"' {
                let mut matched: usize = 0usize;
                while matched < hashes
                    && (self.pos + 1usize + matched) < self.src.len()
                    && self.src[self.pos + 1usize + matched] == b'#'
                    invariant matched <= hashes
                    decreases hashes - matched
                {
                    matched += 1usize;
                }
                if matched == hashes {
                    self.pos += 1usize + hashes;
                    if hashes > 255usize {
                        emit_lex_diag(
                            "unterminated-raw-string",
                            "raw string delimiter exceeds maximum of 255 `#` characters",
                            Option::None,
                        );
                        return TokKind::Error(LexErrKind::UnterminatedRawString);
                    }
                    if is_byte {
                        if bad_non_ascii {
                            emit_lex_diag(
                                "invalid-escape",
                                "raw byte string literal must contain only ASCII bytes",
                                Option::None,
                            );
                            return TokKind::Error(LexErrKind::InvalidEscape);
                        }
                        return TokKind::ByteStr;
                    }
                    return TokKind::RawStr(u8::narrow(hashes));
                }
            }
            if is_byte && b > 0x7fu8 {
                bad_non_ascii = true;
            }
            self.pos += 1usize;
        }
        emit_lex_diag(
            "unterminated-raw-string",
            "unterminated raw string literal; expected matching closing delimiter before end of file",
            Option::None,
        );
        TokKind::Error(LexErrKind::UnterminatedRawString)
    }

    /// Scans a single-line `".."` string literal (starting with `self.pos` at the opening `"`).
    fn scan_string(&mut self) -> TokKind with Diag + Alloc
        requires self.invariant() && self.pos < self.src.len() && self.src[self.pos] == b'"'
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        self.pos += 1usize;
        let mut had_bad_escape = false;
        while self.pos < self.src.len()
            invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
            decreases self.src.len() - self.pos
        {
            let b = self.src[self.pos];
            if b == b'"' {
                self.pos += 1usize;
                if had_bad_escape {
                    return TokKind::Error(LexErrKind::InvalidEscape);
                }
                return TokKind::Str;
            }
            if is_eol_byte(b) {
                emit_lex_diag(
                    "unterminated-lit",
                    "unterminated string literal before end of line",
                    Option::Some("close the string literal on this line or use a raw string `r#\"..\"#`"),
                );
                return TokKind::Error(LexErrKind::UnterminatedLit);
            }
            if b == b'\\' {
                self.pos += 1usize;
                if self.scan_escape(false).is_none() {
                    had_bad_escape = true;
                    emit_lex_diag(
                        "invalid-escape",
                        "malformed escape sequence in string literal",
                        Option::None,
                    );
                }
            } else {
                match decode_utf8_at(self.src, self.pos) {
                    Option::Some((_, w)) => {
                        self.pos += w;
                    }
                    Option::None => {
                        self.pos += 1usize;
                    }
                }
            }
        }
        emit_lex_diag(
            "unterminated-lit",
            "unterminated string literal at end of file",
            Option::None,
        );
        TokKind::Error(LexErrKind::UnterminatedLit)
    }

    /// Scans a `b".."` byte string literal (starting with `self.pos` at `b`, `src[pos + 1] == '"'`).
    fn scan_byte_string(&mut self) -> TokKind with Diag + Alloc
        requires self.invariant() && (self.pos + 1usize) < self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        self.pos += 2usize;
        let mut had_err = false;
        while self.pos < self.src.len()
            invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
            decreases self.src.len() - self.pos
        {
            let b = self.src[self.pos];
            if b == b'"' {
                self.pos += 1usize;
                if had_err {
                    return TokKind::Error(LexErrKind::InvalidEscape);
                }
                return TokKind::ByteStr;
            }
            if is_eol_byte(b) {
                emit_lex_diag(
                    "unterminated-lit",
                    "unterminated byte string literal before end of line",
                    Option::None,
                );
                return TokKind::Error(LexErrKind::UnterminatedLit);
            }
            if b == b'\\' {
                self.pos += 1usize;
                if self.scan_escape(true).is_none() {
                    had_err = true;
                    emit_lex_diag(
                        "invalid-escape",
                        "malformed escape sequence in byte string literal",
                        Option::None,
                    );
                }
            } else if b > 0x7fu8 {
                had_err = true;
                emit_lex_diag(
                    "invalid-escape",
                    "non-ASCII byte in byte string literal; use `\\xHH` escape",
                    Option::None,
                );
                self.pos += 1usize;
            } else {
                self.pos += 1usize;
            }
        }
        emit_lex_diag(
            "unterminated-lit",
            "unterminated byte string literal at end of file",
            Option::None,
        );
        TokKind::Error(LexErrKind::UnterminatedLit)
    }

    /// Scans a `b'x'` ASCII byte literal (starting with `self.pos` at `b`, `src[pos + 1] == '\''`).
    fn scan_byte_lit(&mut self) -> TokKind with Diag + Alloc
        requires self.invariant() && (self.pos + 1usize) < self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        self.pos += 2usize;
        let b = match self.peek_byte() {
            Option::Some(v) => v,
            Option::None => {
                emit_lex_diag("unterminated-lit", "unterminated byte literal", Option::None);
                return TokKind::Error(LexErrKind::UnterminatedLit);
            }
        };
        if is_eol_byte(b) || b == b'\'' {
            if b == b'\'' {
                self.pos += 1usize;
            }
            emit_lex_diag("unterminated-lit", "empty or unterminated byte literal", Option::None);
            return TokKind::Error(LexErrKind::UnterminatedLit);
        }
        let val: Option<u8> = if b == b'\\' {
            self.pos += 1usize;
            match self.scan_escape(true) {
                Option::Some(code) => Option::Some(u8::truncate(code)),
                Option::None => {
                    emit_lex_diag("invalid-escape", "malformed escape sequence in byte literal", Option::None);
                    Option::None
                }
            }
        } else if b <= 0x7fu8 {
            self.pos += 1usize;
            Option::Some(b)
        } else {
            self.pos += 1usize;
            emit_lex_diag(
                "invalid-escape",
                "non-ASCII character in byte literal; use `\\xHH` escape",
                Option::None,
            );
            Option::None
        };
        if self.peek_byte() == Option::Some(b'\'') {
            self.pos += 1usize;
            match val {
                Option::Some(byte) => TokKind::Byte(byte),
                Option::None => TokKind::Error(LexErrKind::InvalidEscape),
            }
        } else {
            while self.pos < self.src.len()
                && !is_eol_byte(self.src[self.pos])
                && self.src[self.pos] != b'\''
                invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                decreases self.src.len() - self.pos
            {
                self.pos += 1usize;
            }
            if self.peek_byte() == Option::Some(b'\'') {
                self.pos += 1usize;
                emit_lex_diag(
                    "multi-char-lit",
                    "byte literal may contain only a single ASCII byte",
                    Option::None,
                );
                TokKind::Error(LexErrKind::MultiCharLit)
            } else {
                emit_lex_diag("unterminated-lit", "unterminated byte literal", Option::None);
                TokKind::Error(LexErrKind::UnterminatedLit)
            }
        }
    }

    /// Scans `'x'` character literal, `'label` label, `'123` numeric-label error, or `'ab'` error.
    fn scan_char_or_label(&mut self) -> TokKind with Diag + Alloc
        requires self.invariant() && self.pos < self.src.len() && self.src[self.pos] == b'\''
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        self.pos += 1usize;
        let b1 = match self.peek_byte() {
            Option::Some(v) => v,
            Option::None => {
                emit_lex_diag("unterminated-lit", "unterminated character literal at end of file", Option::None);
                return TokKind::Error(LexErrKind::UnterminatedLit);
            }
        };
        if is_eol_byte(b1) {
            emit_lex_diag("unterminated-lit", "unterminated character literal before end of line", Option::None);
            return TokKind::Error(LexErrKind::UnterminatedLit);
        }
        if b1 == b'\'' {
            self.pos += 1usize;
            emit_lex_diag("unterminated-lit", "empty character literal", Option::None);
            return TokKind::Error(LexErrKind::UnterminatedLit);
        }
        if b1 == b'\\' {
            self.pos += 1usize;
            let escaped = self.scan_escape(false);
            if self.peek_byte() == Option::Some(b'\'') {
                self.pos += 1usize;
                match escaped {
                    Option::Some(code) => match char::from_u32(code) {
                        Option::Some(c) => TokKind::Char(c),
                        Option::None => {
                            emit_lex_diag("invalid-escape", "invalid Unicode scalar in escape", Option::None);
                            TokKind::Error(LexErrKind::InvalidEscape)
                        }
                    },
                    Option::None => {
                        emit_lex_diag("invalid-escape", "malformed escape sequence in character literal", Option::None);
                        TokKind::Error(LexErrKind::InvalidEscape)
                    }
                }
            } else {
                while self.pos < self.src.len()
                    && !is_eol_byte(self.src[self.pos])
                    && self.src[self.pos] != b'\''
                    invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                    decreases self.src.len() - self.pos
                {
                    self.pos += 1usize;
                }
                if self.peek_byte() == Option::Some(b'\'') {
                    self.pos += 1usize;
                    emit_lex_diag(
                        "multi-char-lit",
                        "character literal may contain only one Unicode scalar",
                        Option::None,
                    );
                    TokKind::Error(LexErrKind::MultiCharLit)
                } else {
                    emit_lex_diag("unterminated-lit", "unterminated character literal", Option::None);
                    TokKind::Error(LexErrKind::UnterminatedLit)
                }
            }
        } else if is_ascii_digit(b1) {
            if self.peek_byte_at(1usize) == Option::Some(b'\'') {
                self.pos += 2usize;
                return TokKind::Char(char::narrow(b1 as u32));
            }
            while self.pos < self.src.len() && is_ascii_digit(self.src[self.pos])
                invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                decreases self.src.len() - self.pos
            {
                self.pos += 1usize;
            }
            if self.peek_byte() == Option::Some(b'\'') {
                self.pos += 1usize;
                emit_lex_diag(
                    "multi-char-lit",
                    "character literal may contain only one Unicode scalar",
                    Option::None,
                );
                TokKind::Error(LexErrKind::MultiCharLit)
            } else {
                emit_lex_diag(
                    "numeric-label",
                    "numeric loop labels like `f::'1` are display-only and cannot appear in source",
                    Option::Some("label the loop explicitly, e.g. `'l: loop { .. }`"),
                );
                TokKind::Error(LexErrKind::NumericLabel)
            }
        } else if is_ascii_ident_start(b1) {
            if self.peek_byte_at(1usize) == Option::Some(b'\'') {
                self.pos += 2usize;
                return TokKind::Char(char::narrow(b1 as u32));
            }
            while self.pos < self.src.len() && is_ascii_ident_continue(self.src[self.pos])
                invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                decreases self.src.len() - self.pos
            {
                self.pos += 1usize;
            }
            if self.peek_byte() == Option::Some(b'\'') {
                self.pos += 1usize;
                emit_lex_diag(
                    "multi-char-lit",
                    "character literal may contain only one Unicode scalar",
                    Option::None,
                );
                TokKind::Error(LexErrKind::MultiCharLit)
            } else {
                TokKind::Label
            }
        } else {
            match decode_utf8_at(self.src, self.pos) {
                Option::Some((c, w)) => {
                    self.pos += w;
                    if self.peek_byte() == Option::Some(b'\'') {
                        self.pos += 1usize;
                        TokKind::Char(c)
                    } else {
                        while self.pos < self.src.len()
                            && !is_eol_byte(self.src[self.pos])
                            && self.src[self.pos] != b'\''
                            invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                            decreases self.src.len() - self.pos
                        {
                            self.pos += 1usize;
                        }
                        if self.peek_byte() == Option::Some(b'\'') {
                            self.pos += 1usize;
                            emit_lex_diag(
                                "multi-char-lit",
                                "character literal may contain only one Unicode scalar",
                                Option::None,
                            );
                            TokKind::Error(LexErrKind::MultiCharLit)
                        } else {
                            emit_lex_diag("unterminated-lit", "unterminated character literal", Option::None);
                            TokKind::Error(LexErrKind::UnterminatedLit)
                        }
                    }
                }
                Option::None => {
                    self.pos += 1usize;
                    emit_lex_diag("unterminated-lit", "invalid UTF-8 in character literal", Option::None);
                    TokKind::Error(LexErrKind::UnterminatedLit)
                }
            }
        }
    }

    /// Scans a decimal, hexadecimal, octal, or binary integer literal with optional suffix.
    fn scan_int(&mut self) -> TokKind with Diag + Alloc
        requires self.invariant() && self.pos < self.src.len() && is_ascii_digit(self.src[self.pos])
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        let radix = if self.src[self.pos] == b'0' {
            match self.peek_byte_at(1usize) {
                Option::Some(b'x') => {
                    self.pos += 2usize;
                    IntRadix::Hex
                }
                Option::Some(b'o') => {
                    self.pos += 2usize;
                    IntRadix::Oct
                }
                Option::Some(b'b') => {
                    self.pos += 2usize;
                    IntRadix::Bin
                }
                _ => IntRadix::Dec,
            }
        } else {
            IntRadix::Dec
        };
        let digits_start = self.pos;
        let base = radix_base(radix);
        let mut acc: u64 = 0u64;
        let mut overflow = false;
        let mut digit_count: usize = 0usize;
        let mut digits_end = self.pos;
        let mut underscore_before_suffix = false;
        while self.pos < self.src.len()
            invariant self.invariant() && self.src == old(self).src && digits_start <= digits_end && digits_end <= self.pos
            decreases self.src.len() - self.pos
        {
            let b = self.src[self.pos];
            match radix_digit_val(b, radix) {
                Option::Some(d) => {
                    if !overflow && acc <= ((u64::MAX - d) / base) {
                        acc = (acc * base) + d;
                    } else {
                        overflow = true;
                    }
                    digit_count += 1usize;
                    self.pos += 1usize;
                    digits_end = self.pos;
                }
                Option::None => {
                    if b == b'_' {
                        match self.peek_byte_at(1usize) {
                            Option::Some(next_b) => {
                                if radix_digit_val(next_b, radix).is_some() {
                                    self.pos += 1usize;
                                } else if is_ascii_alpha(next_b) {
                                    underscore_before_suffix = true;
                                    self.pos += 1usize;
                                    break;
                                } else {
                                    break;
                                }
                            }
                            Option::None => break,
                        }
                    } else {
                        break;
                    }
                }
            }
        }
        if digit_count == 0usize {
            emit_lex_diag(
                "invalid-int-suffix",
                "integer literal prefix has no digits",
                Option::None,
            );
            return TokKind::Error(LexErrKind::InvalidIntSuffix);
        }
        let mut suffix = IntSuffix::None;
        match self.peek_byte() {
            Option::Some(b) => {
                if is_ascii_ident_start(b) {
                    let suf_start = self.pos;
                    while self.pos < self.src.len() && is_ascii_ident_continue(self.src[self.pos])
                        invariant self.invariant() && self.src == old(self).src && suf_start <= self.pos
                        decreases self.src.len() - self.pos
                    {
                        self.pos += 1usize;
                    }
                    let suf_bytes = self.src.sub_slice(suf_start, self.pos);
                    match classify_int_suffix(suf_bytes) {
                        Option::Some(s) => {
                            suffix = s;
                        }
                        Option::None => {
                            emit_lex_diag(
                                "invalid-int-suffix",
                                "unrecognized integer literal suffix",
                                Option::Some("valid suffixes are `u8`, `u16`, `u32`, `u64`, `usize`, `i8`, `i16`, `i32`, `i64`, `isize`"),
                            );
                            return TokKind::Error(LexErrKind::InvalidIntSuffix);
                        }
                    }
                } else if underscore_before_suffix {
                    emit_lex_diag(
                        "invalid-int-suffix",
                        "trailing `_` on integer literal with no type suffix",
                        Option::None,
                    );
                    return TokKind::Error(LexErrKind::InvalidIntSuffix);
                }
            }
            Option::None => {}
        }
        let value_u64 = if overflow {
            Option::None
        } else {
            Option::Some(acc)
        };
        TokKind::Int(IntLitData {
            radix,
            suffix,
            digits: self.make_span(digits_start, digits_end),
            underscore_before_suffix,
            value_u64,
        })
    }

    /// Scans a block-comment opener as a non-fatal lexical error token.
    fn scan_block_comment_err(&mut self) -> TokKind with Diag + Alloc
        requires self.invariant() && (self.pos + 1usize) < self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        self.pos += 2usize;
        let mut depth: usize = 1usize;
        while self.pos < self.src.len() && depth > 0usize
            invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
            decreases self.src.len() - self.pos
        {
            if self.src[self.pos] == b'/' && self.peek_byte_at(1usize) == Option::Some(b'*') {
                depth += 1usize;
                self.pos += 2usize;
            } else if self.src[self.pos] == b'*' && self.peek_byte_at(1usize) == Option::Some(b'/') {
                depth -= 1usize;
                self.pos += 2usize;
            } else {
                self.pos += 1usize;
            }
        }
        let unterminated = depth > 0usize;
        emit_lex_diag(
            "block-comment",
            "block comments are not supported in Tactile",
            Option::Some("replace the block comment with `//` line comments"),
        );
        TokKind::Error(LexErrKind::BlockComment { unterminated })
    }

    /// Checks for adjacent `!(`, `![`, or `!{` right after a word at `[name_start, self.pos)`.
    fn try_scan_macro_call(&mut self, name_start: usize) -> Option<TokKind> with Diag + Alloc
        requires self.invariant() && name_start < self.pos && self.pos <= self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        if self.peek_byte() != Option::Some(b'!') {
            return Option::None;
        }
        let delim = match self.peek_byte_at(1usize) {
            Option::Some(b'(') => b'(',
            Option::Some(b'[') => b'[',
            Option::Some(b'{') => b'{',
            _ => return Option::None,
        };
        let name_span = self.make_span(name_start, self.pos);
        let word = self.src.sub_slice(name_start, self.pos);
        let fixit = macro_call_fixit(word);
        emit_lex_diag(
            "macro-call",
            "Tactile has no `!` macro calls",
            Option::Some(fixit),
        );
        self.pos += 1usize;
        self.skip_balanced_macro_args(delim);
        Option::Some(TokKind::Error(LexErrKind::MacroCall { name_span, delim }))
    }

    /// Scans `r#ident`, `r".."`, `r#".."#`, or a plain identifier starting with `r`.
    fn scan_r_prefixed(&mut self, start: usize) -> TokKind with Diag + Alloc
        requires self.invariant() && start == self.pos && self.pos < self.src.len() && self.src[self.pos] == b'r'
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        match self.peek_byte_at(1usize) {
            Option::Some(b'"') => {
                self.pos += 1usize;
                self.scan_raw_string(false, 0usize)
            }
            Option::Some(b'#') => {
                match self.peek_byte_at(2usize) {
                    Option::Some(b) => {
                        if is_ascii_ident_start(b) {
                            self.pos += 2usize;
                            let ident_start = self.pos;
                            while self.pos < self.src.len() && is_ascii_ident_continue(self.src[self.pos])
                                invariant self.invariant() && self.src == old(self).src && ident_start <= self.pos
                                decreases self.src.len() - self.pos
                            {
                                self.pos += 1usize;
                            }
                            let raw_word = self.src.sub_slice(ident_start, self.pos);
                            if is_forbidden_raw_ident(raw_word) {
                                emit_lex_diag(
                                    "invalid-raw-ident",
                                    "`self`, `Self`, `super`, `crate`, and `_` cannot be raw identifiers",
                                    Option::None,
                                );
                                return TokKind::Error(LexErrKind::InvalidRawIdent);
                            }
                            match self.try_scan_macro_call(ident_start) {
                                Option::Some(err_tok) => err_tok,
                                Option::None => TokKind::RawIdent,
                            }
                        } else {
                            self.pos += 1usize;
                            match self.peek_raw_string_hashes() {
                                Option::Some(n) => self.scan_raw_string(false, n),
                                Option::None => {
                                    self.pos += 1usize;
                                    emit_lex_diag(
                                        "invalid-raw-ident",
                                        "expected identifier or raw string quote after `r#`",
                                        Option::None,
                                    );
                                    TokKind::Error(LexErrKind::InvalidRawIdent)
                                }
                            }
                        }
                    }
                    Option::None => {
                        self.pos += 2usize;
                        emit_lex_diag(
                            "invalid-raw-ident",
                            "expected identifier or raw string quote after `r#`",
                            Option::None,
                        );
                        TokKind::Error(LexErrKind::InvalidRawIdent)
                    }
                }
            }
            _ => self.scan_ident_or_kw(start),
        }
    }

    /// Scans an ASCII identifier, wildcard `_`, strict/reserved/contextual keyword, or `MACRO_CALL`.
    fn scan_ident_or_kw(&mut self, start: usize) -> TokKind with Diag + Alloc
        requires self.invariant() && start == self.pos && self.pos < self.src.len() && is_ascii_ident_start(self.src[self.pos])
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        self.pos += 1usize;
        while self.pos < self.src.len() && is_ascii_ident_continue(self.src[self.pos])
            invariant self.invariant() && self.src == old(self).src && start < self.pos
            decreases self.src.len() - self.pos
        {
            self.pos += 1usize;
        }
        let word = self.src.sub_slice(start, self.pos);
        if word == b"_" {
            return TokKind::Punct(Punct::Underscore);
        }
        match self.try_scan_macro_call(start) {
            Option::Some(err_tok) => return err_tok,
            Option::None => {}
        }
        match classify_word(word) {
            WordClass::Strict(kw) => TokKind::Kw(kw),
            WordClass::Reserved(rkw) => {
                emit_lex_diag(
                    "reserved-keyword",
                    reserved_kw_fixit(rkw),
                    Option::None,
                );
                TokKind::Reserved(rkw)
            }
            WordClass::Contextual(ckw) => TokKind::Ident(Option::Some(ckw)),
            WordClass::Ident => TokKind::Ident(Option::None),
        }
    }

    /// Scans maximal-munch punctuation, operators, `...` error token, or unknown byte.
    fn scan_punct_or_unknown(&mut self) -> TokKind with Diag + Alloc
        requires self.invariant() && self.pos < self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos < self.pos
    {
        let b0 = self.src[self.pos];
        if b0 == b'(' {
            self.pos += 1usize;
            TokKind::Punct(Punct::LParen)
        } else if b0 == b')' {
            self.pos += 1usize;
            TokKind::Punct(Punct::RParen)
        } else if b0 == b'[' {
            self.pos += 1usize;
            TokKind::Punct(Punct::LBracket)
        } else if b0 == b']' {
            self.pos += 1usize;
            TokKind::Punct(Punct::RBracket)
        } else if b0 == b'{' {
            self.pos += 1usize;
            TokKind::Punct(Punct::LBrace)
        } else if b0 == b'}' {
            self.pos += 1usize;
            TokKind::Punct(Punct::RBrace)
        } else if b0 == b',' {
            self.pos += 1usize;
            TokKind::Punct(Punct::Comma)
        } else if b0 == b';' {
            self.pos += 1usize;
            TokKind::Punct(Punct::Semi)
        } else if b0 == b'#' {
            self.pos += 1usize;
            TokKind::Punct(Punct::Pound)
        } else if b0 == b'$' {
            self.pos += 1usize;
            TokKind::Punct(Punct::Dollar)
        } else if b0 == b'?' {
            self.pos += 1usize;
            TokKind::Punct(Punct::Question)
        } else if b0 == b'@' {
            self.pos += 1usize;
            TokKind::Punct(Punct::At)
        } else if b0 == b':' {
            if self.peek_byte_at(1usize) == Option::Some(b':') {
                self.pos += 2usize;
                TokKind::Punct(Punct::ColonColon)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Colon)
            }
        } else if b0 == b'.' {
            if self.peek_byte_at(1usize) == Option::Some(b'.') {
                if self.peek_byte_at(2usize) == Option::Some(b'=') {
                    self.pos += 3usize;
                    TokKind::Punct(Punct::DotDotEq)
                } else if self.peek_byte_at(2usize) == Option::Some(b'.') {
                    self.pos += 3usize;
                    emit_lex_diag(
                        "triple-dot",
                        "`...` is not a valid range operator in Tactile",
                        Option::Some("replace `...` with inclusive range `..=`"),
                    );
                    TokKind::Error(LexErrKind::TripleDot)
                } else {
                    self.pos += 2usize;
                    TokKind::Punct(Punct::DotDot)
                }
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Dot)
            }
        } else if b0 == b'=' {
            if self.peek_byte_at(1usize) == Option::Some(b'=') {
                if self.peek_byte_at(2usize) == Option::Some(b'>') {
                    self.pos += 3usize;
                    TokKind::Punct(Punct::Implies)
                } else {
                    self.pos += 2usize;
                    TokKind::Punct(Punct::EqEq)
                }
            } else if self.peek_byte_at(1usize) == Option::Some(b'>') {
                self.pos += 2usize;
                TokKind::Punct(Punct::FatArrow)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Eq)
            }
        } else if b0 == b'<' {
            if self.peek_byte_at(1usize) == Option::Some(b'=')
                && self.peek_byte_at(2usize) == Option::Some(b'=')
                && self.peek_byte_at(3usize) == Option::Some(b'>')
            {
                self.pos += 4usize;
                TokKind::Punct(Punct::Iff)
            } else if self.peek_byte_at(1usize) == Option::Some(b'<') {
                if self.peek_byte_at(2usize) == Option::Some(b'=') {
                    self.pos += 3usize;
                    TokKind::Punct(Punct::ShlEq)
                } else {
                    self.pos += 2usize;
                    TokKind::Punct(Punct::Shl)
                }
            } else if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::Le)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Lt)
            }
        } else if b0 == b'>' {
            if self.peek_byte_at(1usize) == Option::Some(b'>') {
                if self.peek_byte_at(2usize) == Option::Some(b'=') {
                    self.pos += 3usize;
                    TokKind::Punct(Punct::ShrEq)
                } else {
                    self.pos += 2usize;
                    TokKind::Punct(Punct::Shr)
                }
            } else if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::Ge)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Gt)
            }
        } else if b0 == b'+' {
            if self.peek_byte_at(1usize) == Option::Some(b'+') {
                self.pos += 2usize;
                TokKind::Punct(Punct::PlusPlus)
            } else if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::PlusEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Plus)
            }
        } else if b0 == b'-' {
            if self.peek_byte_at(1usize) == Option::Some(b'>') {
                self.pos += 2usize;
                TokKind::Punct(Punct::Arrow)
            } else if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::MinusEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Minus)
            }
        } else if b0 == b'*' {
            if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::StarEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Star)
            }
        } else if b0 == b'/' {
            if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::SlashEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Slash)
            }
        } else if b0 == b'%' {
            if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::PercentEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Percent)
            }
        } else if b0 == b'^' {
            if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::CaretEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Caret)
            }
        } else if b0 == b'!' {
            if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::Ne)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Bang)
            }
        } else if b0 == b'&' {
            if self.peek_byte_at(1usize) == Option::Some(b'&') {
                self.pos += 2usize;
                TokKind::Punct(Punct::AndAnd)
            } else if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::AmpEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Amp)
            }
        } else if b0 == b'|' {
            if self.peek_byte_at(1usize) == Option::Some(b'|') {
                self.pos += 2usize;
                TokKind::Punct(Punct::OrOr)
            } else if self.peek_byte_at(1usize) == Option::Some(b'=') {
                self.pos += 2usize;
                TokKind::Punct(Punct::PipeEq)
            } else {
                self.pos += 1usize;
                TokKind::Punct(Punct::Pipe)
            }
        } else if b0 >= 0x80u8 {
            match decode_utf8_at(self.src, self.pos) {
                Option::Some((_, w)) => {
                    self.pos += w;
                }
                Option::None => {
                    self.pos += 1usize;
                }
            }
            emit_lex_diag(
                "non-ascii-ident",
                "non-ASCII characters are only allowed in comments and character/string literals",
                Option::None,
            );
            TokKind::Error(LexErrKind::NonAsciiIdent)
        } else {
            self.pos += 1usize;
            emit_lex_diag(
                "unknown-byte",
                "unrecognized character in source",
                Option::None,
            );
            TokKind::Error(LexErrKind::UnknownByte(b0))
        }
    }

    /// Parses a format-string hole path `(IDENT | 'self' ) ('.' (IDENT | DEC ) )*`.
    fn parse_fmt_hole(&mut self) -> Option<FmtHole> with Alloc
        requires self.invariant()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        let start = self.pos;
        let b0 = match self.peek_byte() {
            Option::Some(v) => v,
            Option::None => return Option::None,
        };
        if !is_ascii_ident_start(b0) {
            return Option::None;
        }
        let mut segs: Vec<FmtHoleSeg> = Vec::new();
        while self.pos < self.src.len() && is_ascii_ident_continue(self.src[self.pos])
            invariant self.invariant() && self.src == old(self).src && start <= self.pos
            decreases self.src.len() - self.pos
        {
            self.pos += 1usize;
        }
        let first_word = self.src.sub_slice(start, self.pos);
        if first_word == b"_" {
            return Option::None;
        }
        let first_span = self.make_span(start, self.pos);
        if first_word == b"self" {
            segs.push(FmtHoleSeg::SelfLower(first_span));
        } else {
            match classify_word(first_word) {
                WordClass::Strict(_) | WordClass::Reserved(_) => return Option::None,
                WordClass::Contextual(_) | WordClass::Ident => {
                    segs.push(FmtHoleSeg::Ident(first_span));
                }
            }
        }
        while self.peek_byte() == Option::Some(b'.')
            invariant self.invariant() && self.src == old(self).src && start <= self.pos
            decreases self.src.len() - self.pos
        {
            self.pos += 1usize;
            let seg_start = self.pos;
            let sb = match self.peek_byte() {
                Option::Some(v) => v,
                Option::None => return Option::None,
            };
            if is_ascii_digit(sb) {
                match parse_dec_u64_at(self.src, seg_start) {
                    Option::Some((val, next_pos)) => {
                        if val > (u32::MAX as u64) {
                            return Option::None;
                        }
                        self.pos = next_pos;
                        let sp = self.make_span(seg_start, self.pos);
                        segs.push(FmtHoleSeg::TupleIndex(u32::narrow(val), sp));
                    }
                    Option::None => return Option::None,
                }
            } else if is_ascii_ident_start(sb) {
                while self.pos < self.src.len() && is_ascii_ident_continue(self.src[self.pos])
                    invariant self.invariant() && self.src == old(self).src && seg_start <= self.pos
                    decreases self.src.len() - self.pos
                {
                    self.pos += 1usize;
                }
                let seg_word = self.src.sub_slice(seg_start, self.pos);
                if seg_word == b"_" {
                    return Option::None;
                }
                let sp = self.make_span(seg_start, self.pos);
                segs.push(FmtHoleSeg::Ident(sp));
            } else {
                return Option::None;
            }
        }
        Option::Some(FmtHole {
            span: self.make_span(start, self.pos),
            segs,
        })
    }

    /// Parses a format width or precision count (`DEC | HOLE '$'`).
    fn parse_fmt_count(&mut self) -> Option<FmtCount> with Alloc
        requires self.invariant()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        let b = match self.peek_byte() {
            Option::Some(v) => v,
            Option::None => return Option::None,
        };
        if is_ascii_digit(b) {
            match parse_dec_u64_at(self.src, self.pos) {
                Option::Some((val, next_pos)) => {
                    if val > (u32::MAX as u64) {
                        return Option::None;
                    }
                    self.pos = next_pos;
                    Option::Some(FmtCount::Lit(u32::narrow(val)))
                }
                Option::None => Option::None,
            }
        } else if is_ascii_ident_start(b) {
            let hole = match self.parse_fmt_hole() {
                Option::Some(h) => h,
                Option::None => return Option::None,
            };
            if self.peek_byte() != Option::Some(b'$') {
                return Option::None;
            }
            self.pos += 1usize;
            Option::Some(FmtCount::Hole(hole))
        } else {
            Option::None
        }
    }

    /// Parses `:FSPEC` inside an `f".."` hole after `:`.
    fn parse_fmt_spec(&mut self) -> Option<FmtSpecAst> with Alloc
        requires self.invariant()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        let mut fill: Option<char> = Option::None;
        let mut align: Option<FmtAlign> = Option::None;
        let mut sign: Option<FmtSign> = Option::None;
        let mut alt = false;
        let mut zero_pad = false;
        let mut width: Option<FmtCount> = Option::None;
        let mut prec: Option<FmtCount> = Option::None;
        let mut kind = FmtKind::Display;

        // Optional (FILL? ALIGN)
        match decode_utf8_at(self.src, self.pos) {
            Option::Some((c0, w0)) => {
                if c0 != '}' && c0 != '"' && c0 != '\n' && c0 != '\r' {
                    if (self.pos + w0) < self.src.len() {
                        match is_fmt_align_byte(self.src[self.pos + w0]) {
                            Option::Some(al) => {
                                fill = Option::Some(c0);
                                align = Option::Some(al);
                                self.pos += w0 + 1usize;
                            }
                            Option::None => {
                                if w0 == 1usize {
                                    match is_fmt_align_byte(self.src[self.pos]) {
                                        Option::Some(al) => {
                                            align = Option::Some(al);
                                            self.pos += 1usize;
                                        }
                                        Option::None => {}
                                    }
                                }
                            }
                        }
                    } else if w0 == 1usize {
                        match is_fmt_align_byte(self.src[self.pos]) {
                            Option::Some(al) => {
                                align = Option::Some(al);
                                self.pos += 1usize;
                            }
                            Option::None => {}
                        }
                    }
                }
            }
            Option::None => {}
        }

        // Optional SIGN
        match self.peek_byte() {
            Option::Some(b'+') => {
                sign = Option::Some(FmtSign::Plus);
                self.pos += 1usize;
            }
            Option::Some(b'-') => {
                sign = Option::Some(FmtSign::Minus);
                self.pos += 1usize;
            }
            _ => {}
        }

        // Optional '#'
        if self.peek_byte() == Option::Some(b'#') {
            alt = true;
            self.pos += 1usize;
        }

        // Optional '0' zero-pad flag
        if self.peek_byte() == Option::Some(b'0') {
            zero_pad = true;
            self.pos += 1usize;
        }

        // Optional WIDTH (digit or dynamic `hole$`; careful not to consume single-letter FTYPE `x`/`X`/`o`/`b`)
        match self.peek_byte() {
            Option::Some(b) => {
                if is_ascii_digit(b) {
                    match self.parse_fmt_count() {
                        Option::Some(c) => {
                            width = Option::Some(c);
                        }
                        Option::None => return Option::None,
                    }
                } else if is_ascii_ident_start(b) {
                    let next_is_ftype_end = (b == b'x' || b == b'X' || b == b'o' || b == b'b')
                        && self.peek_byte_at(1usize) == Option::Some(b'}');
                    if !next_is_ftype_end {
                        match self.parse_fmt_count() {
                            Option::Some(c) => {
                                width = Option::Some(c);
                            }
                            Option::None => return Option::None,
                        }
                    }
                }
            }
            Option::None => {}
        }

        // Optional '.' PREC
        if self.peek_byte() == Option::Some(b'.') {
            self.pos += 1usize;
            match self.parse_fmt_count() {
                Option::Some(c) => {
                    prec = Option::Some(c);
                }
                Option::None => return Option::None,
            }
        }

        // Optional FTYPE ('?' | 'x' | 'X' | 'o' | 'b')
        match self.peek_byte() {
            Option::Some(b'?') => {
                kind = FmtKind::Debug;
                self.pos += 1usize;
            }
            Option::Some(b'x') => {
                kind = FmtKind::LowerHex;
                self.pos += 1usize;
            }
            Option::Some(b'X') => {
                kind = FmtKind::UpperHex;
                self.pos += 1usize;
            }
            Option::Some(b'o') => {
                kind = FmtKind::Octal;
                self.pos += 1usize;
            }
            Option::Some(b'b') => {
                kind = FmtKind::Binary;
                self.pos += 1usize;
            }
            _ => {}
        }

        if self.peek_byte() != Option::Some(b'}') {
            return Option::None;
        }
        Option::Some(FmtSpecAst {
            fill,
            align,
            sign,
            alt,
            zero_pad,
            width,
            prec,
            kind,
        })
    }

    /// Reads and returns the next `Token`, skipping ASCII whitespace and ordinary `//` line
    /// comments, emitting diagnostics via `Diag` for any lexical error token or reserved keyword,
    /// and repeating `TokKind::Eof` at end of input.
    ///
    /// Guarantees strict forward progress on every non-`Eof` token.
    pub fn next_token(&mut self) -> (tok: Token) with Diag + Alloc
        ensures self.file_id() == old(self).file_id()
            && self.input() == old(self).input()
            && old(self).pos() <= self.pos()
        ensures tok.kind == TokKind::Eof || old(self).pos() < self.pos()
        ensures tok.span.file == self.file_id() && tok.span.lo <= tok.span.hi
        ensures (tok.span.hi as usize) == self.pos()
    {
        let mut space_before = false;
        while self.pos < self.src.len()
            invariant self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
            decreases self.src.len() - self.pos
        {
            let b = self.src[self.pos];
            if b == b' ' || b == b'\t' || b == b'\n' {
                self.pos += 1usize;
                space_before = true;
            } else if b == b'\r' {
                if self.peek_byte_at(1usize) == Option::Some(b'\n') {
                    self.pos += 2usize;
                } else {
                    self.pos += 1usize;
                }
                space_before = true;
            } else if b == b'/' && self.peek_byte_at(1usize) == Option::Some(b'/') {
                let b2 = self.peek_byte_at(2usize);
                let is_outer_doc = b2 == Option::Some(b'/') && self.peek_byte_at(3usize) != Option::Some(b'/');
                let is_inner_doc = b2 == Option::Some(b'!');
                if is_outer_doc || is_inner_doc {
                    break;
                }
                self.pos += 2usize;
                while self.pos < self.src.len() && !is_eol_byte(self.src[self.pos])
                    invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                    decreases self.src.len() - self.pos
                {
                    self.pos += 1usize;
                }
                space_before = true;
            } else {
                break;
            }
        }

        if self.pos == self.src.len() {
            return Token {
                kind: TokKind::Eof,
                span: self.make_span(self.pos, self.pos),
                space_before,
            };
        }

        let start = self.pos;
        let b0 = self.src[self.pos];
        let kind = if b0 == b'/' && self.peek_byte_at(1usize) == Option::Some(b'/') {
            if self.peek_byte_at(2usize) == Option::Some(b'!') {
                self.pos += 3usize;
                self.scan_doc_comment(start, true)
            } else {
                self.pos += 3usize;
                self.scan_doc_comment(start, false)
            }
        } else if b0 == b'/' && self.peek_byte_at(1usize) == Option::Some(b'*') {
            self.scan_block_comment_err()
        } else if b0 == b'r' {
            self.scan_r_prefixed(start)
        } else if b0 == b'b' {
            if self.peek_byte_at(1usize) == Option::Some(b'\'') {
                self.scan_byte_lit()
            } else if self.peek_byte_at(1usize) == Option::Some(b'"') {
                self.scan_byte_string()
            } else if self.peek_byte_at(1usize) == Option::Some(b'r')
                && (self.peek_byte_at(2usize) == Option::Some(b'"')
                    || self.peek_byte_at(2usize) == Option::Some(b'#'))
            {
                let saved = self.pos;
                self.pos += 2usize;
                match self.peek_raw_string_hashes() {
                    Option::Some(n) => self.scan_raw_string(true, n),
                    Option::None => {
                        self.pos = saved;
                        self.scan_ident_or_kw(start)
                    }
                }
            } else {
                self.scan_ident_or_kw(start)
            }
        } else if b0 == b'f' && self.peek_byte_at(1usize) == Option::Some(b'"') {
            self.pos += 2usize;
            let idx = self.scan_fstring(start);
            TokKind::FStr(idx)
        } else if is_ascii_ident_start(b0) {
            self.scan_ident_or_kw(start)
        } else if is_ascii_digit(b0) {
            self.scan_int()
        } else if b0 == b'\'' {
            self.scan_char_or_label()
        } else if b0 == b'"' {
            self.scan_string()
        } else {
            self.scan_punct_or_unknown()
        };

        Token {
            kind,
            span: self.make_span(start, self.pos),
            space_before,
        }
    }

    /// Scans a balanced `(...)`, `[...]`, or `{...}` argument list after a `MACRO_CALL` error
    /// token's `!` so lexing resumes cleanly after the refused Rust macro invocation.
    fn skip_balanced_macro_args(&mut self, open_delim: u8) with Diag + Alloc
        requires self.invariant() && self.pos < self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        let mut stack: Vec<u8> = Vec::new();
        stack.push(match_close_delim(open_delim));
        self.pos += 1usize;
        while self.pos < self.src.len() && !stack.is_empty()
            invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
            decreases self.src.len() - self.pos
        {
            let b = self.src[self.pos];
            if b == b'/' && self.peek_byte_at(1usize) == Option::Some(b'/') {
                self.pos += 2usize;
                while self.pos < self.src.len() && !is_eol_byte(self.src[self.pos])
                    invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                    decreases self.src.len() - self.pos
                {
                    self.pos += 1usize;
                }
            } else if b == b'"' {
                self.pos += 1usize;
                while self.pos < self.src.len() && !is_eol_byte(self.src[self.pos])
                    invariant self.invariant() && self.src == old(self).src && old(self).pos < self.pos
                    decreases self.src.len() - self.pos
                {
                    let sb = self.src[self.pos];
                    if sb == b'\\' && (self.pos + 1usize) < self.src.len() {
                        self.pos += 2usize;
                    } else if sb == b'"' {
                        self.pos += 1usize;
                        break;
                    } else {
                        self.pos += 1usize;
                    }
                }
            } else if b == b'\'' {
                self.pos += 1usize;
                if self.peek_byte() == Option::Some(b'\\') {
                    self.pos += 1usize;
                    let _ = self.scan_escape(false);
                    if self.peek_byte() == Option::Some(b'\'') {
                        self.pos += 1usize;
                    }
                } else if self.peek_byte_at(1usize) == Option::Some(b'\'') {
                    self.pos += 2usize;
                }
            } else if b == b'(' || b == b'[' || b == b'{' {
                stack.push(match_close_delim(b));
                self.pos += 1usize;
            } else if b == b')' || b == b']' || b == b'}' {
                self.pos += 1usize;
                match stack.last() {
                    Option::Some(expected) => {
                        if *expected == b {
                            let _ = stack.pop();
                        } else if stack.contains(&b) {
                            while !stack.is_empty()
                                decreases stack.len()
                            {
                                match stack.pop() {
                                    Option::Some(top) => {
                                        if top == b {
                                            break;
                                        }
                                    }
                                    Option::None => break,
                                }
                            }
                        }
                    }
                    Option::None => {}
                }
            } else {
                self.pos += 1usize;
            }
        }
    }

    /// Scans a `f".."` format-string literal into `FStringLit`, decoding `{{`/`}}`, escapes,
    /// and `{hole[:spec]}` holes. Synchronizes on line end if unterminated.
    fn scan_fstring(&mut self, start: usize) -> (idx: u32) with Diag + Alloc
        requires self.invariant() && start < self.pos && self.pos <= self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        let mut pieces: Vec<FmtPiece> = Vec::new();
        let mut cur_lit = String::new();
        let mut lit_start = self.pos;
        let mut terminated = false;

        while self.pos < self.src.len()
            invariant self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
            invariant lit_start <= self.pos
            decreases self.src.len() - self.pos
        {
            let b = self.src[self.pos];
            if b == b'"' {
                if !cur_lit.is_empty() {
                    let sp = self.make_span(lit_start, self.pos);
                    pieces.push(FmtPiece::Literal(cur_lit, sp));
                    cur_lit = String::new();
                }
                self.pos += 1usize;
                terminated = true;
                break;
            }
            if is_eol_byte(b) {
                break;
            }
            if b == b'\\' {
                self.pos += 1usize;
                match self.scan_escape(false) {
                    Option::Some(code) => match char::from_u32(code) {
                        Option::Some(c) => cur_lit.push(c),
                        Option::None => {
                            emit_lex_diag("invalid-escape", "invalid Unicode scalar in f-string escape", Option::None);
                        }
                    },
                    Option::None => {
                        emit_lex_diag("invalid-escape", "malformed escape sequence in f-string", Option::None);
                    }
                }
            } else if b == b'{' {
                if self.peek_byte_at(1usize) == Option::Some(b'{') {
                    cur_lit.push('{');
                    self.pos += 2usize;
                } else {
                    if !cur_lit.is_empty() {
                        let sp = self.make_span(lit_start, self.pos);
                        pieces.push(FmtPiece::Literal(cur_lit, sp));
                        cur_lit = String::new();
                    }
                    let hole_open = self.pos;
                    self.pos += 1usize;
                    let hole_opt = self.parse_fmt_hole();
                    let mut spec_opt: Option<FmtSpecAst> = Option::None;
                    let mut hole_ok = hole_opt.is_some();
                    if hole_ok && self.peek_byte() == Option::Some(b':') {
                        self.pos += 1usize;
                        match self.parse_fmt_spec() {
                            Option::Some(sp_ast) => {
                                spec_opt = Option::Some(sp_ast);
                            }
                            Option::None => {
                                hole_ok = false;
                            }
                        }
                    }
                    if hole_ok && self.peek_byte() == Option::Some(b'}') {
                        self.pos += 1usize;
                        match hole_opt {
                            Option::Some(hole) => {
                                let sp = self.make_span(hole_open, self.pos);
                                pieces.push(FmtPiece::Hole { hole, spec: spec_opt, span: sp });
                            }
                            Option::None => {}
                        }
                    } else {
                        emit_lex_diag(
                            "invalid-fstring-hole",
                            "malformed `{hole[:spec]}` interpolation in format string",
                            Option::Some("holes accept `(ident | self)(.(ident | index))*` with optional `:spec`"),
                        );
                        while self.pos < self.src.len()
                            && !is_eol_byte(self.src[self.pos])
                            && self.src[self.pos] != b'}'
                            && self.src[self.pos] != b'"'
                            invariant self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
                            decreases self.src.len() - self.pos
                        {
                            self.pos += 1usize;
                        }
                        if self.peek_byte() == Option::Some(b'}') {
                            self.pos += 1usize;
                        }
                    }
                    lit_start = self.pos;
                }
            } else if b == b'}' {
                if self.peek_byte_at(1usize) == Option::Some(b'}') {
                    cur_lit.push('}');
                    self.pos += 2usize;
                } else {
                    emit_lex_diag(
                        "invalid-fstring-hole",
                        "unmatched `}` in format string; escape literal braces as `}}`",
                        Option::None,
                    );
                    self.pos += 1usize;
                }
            } else {
                match decode_utf8_at(self.src, self.pos) {
                    Option::Some((c, w)) => {
                        cur_lit.push(c);
                        self.pos += w;
                    }
                    Option::None => {
                        cur_lit.push(char::REPLACEMENT_CHARACTER);
                        self.pos += 1usize;
                    }
                }
            }
        }

        if !terminated {
            if !cur_lit.is_empty() {
                let sp = self.make_span(lit_start, self.pos);
                pieces.push(FmtPiece::Literal(cur_lit, sp));
            }
            emit_lex_diag(
                "unterminated-lit",
                "unterminated format string `f\"..\"` before end of line",
                Option::None,
            );
        }

        let idx = u32::narrow(self.fstrings.len());
        self.fstrings.push(FStringLit {
            pieces,
            span: self.make_span(start, self.pos),
        });
        idx
    }

    /// Scans a `///`, `//!`, or `/// cost:` doc comment line.
    fn scan_doc_comment(&mut self, start: usize, is_inner: bool) -> (kind: TokKind) with Diag + Alloc
        requires self.invariant() && start < self.pos && self.pos <= self.src.len()
        ensures self.invariant() && self.src == old(self).src && old(self).pos <= self.pos
    {
        let content_start = self.pos;
        while self.pos < self.src.len() && !is_eol_byte(self.src[self.pos])
            invariant self.invariant() && self.src == old(self).src && content_start <= self.pos
            decreases self.src.len() - self.pos
        {
            self.pos += 1usize;
        }
        let content = self.src.sub_slice(content_start, self.pos);
        if !is_inner && slice_starts_with(content, b" cost:") {
            let line_span = self.make_span(start, self.pos);
            if content.len() >= 7usize && content[6usize] == b' ' {
                let payload = content.sub_slice(7usize, content.len());
                match parse_cost_line(self.file, line_span, payload) {
                    Result::Ok(cl) => {
                        let idx = u32::narrow(self.cost_lines.len());
                        self.cost_lines.push(cl);
                        return TokKind::CostDoc(idx);
                    }
                    Result::Err(diag) => {
                        Diag::report(diag);
                        return TokKind::Error(LexErrKind::InvalidCostLine);
                    }
                }
            } else {
                emit_lex_diag(
                    "cost-line",
                    "malformed `/// cost:` line; expected `/// cost: <CostSpec> [<UsePath>]`",
                    Option::Some("tool-owned `/// cost:` lines are generated by `tlc bench`; use plain `///` prose for qualitative notes"),
                );
                return TokKind::Error(LexErrKind::InvalidCostLine);
            }
        }
        let text = decode_utf8_lossy(content);
        let idx = u32::narrow(self.docs.len());
        self.docs.push(text);
        if is_inner {
            TokKind::InnerDoc(idx)
        } else {
            TokKind::OuterDoc(idx)
        }
    }
}

fn cost_line_err(msg: &str) -> (d: Diagnostic) with Alloc
    ensures d.severity == DiagSeverity::Error
{
    let mut d = DoorDiag::error(String::from_str("cost-line"), String::from_str(msg));
    d.help = Option::Some(String::from_str(
        "expected `/// cost: (zero-cost | <count> <unit>[, ..] [per <ident>])[; (no check | <n> check[s]) after proof] [<UsePath>]`",
    ));
    d
}

fn parse_cost_unit(word: &[u8]) -> Option<CostUnit> {
    match word {
        b"insn" | b"insns" => Option::Some(CostUnit::Insn),
        b"load" | b"loads" => Option::Some(CostUnit::Load),
        b"store" | b"stores" => Option::Some(CostUnit::Store),
        b"alloc" | b"allocs" => Option::Some(CostUnit::Alloc),
        b"step" | b"steps" => Option::Some(CostUnit::Step),
        _ => Option::None,
    }
}

fn cost_sub_span(file: FileId, line_span: Span, payload_len: usize, lo: usize, hi: usize) -> (sp: Span)
    requires line_span.file == file && line_span.lo <= line_span.hi && lo <= hi && hi <= payload_len
    ensures sp.file == file && sp.lo <= sp.hi
{
    let total = (line_span.hi - line_span.lo) as usize;
    if payload_len <= total {
        let base = line_span.hi - u32::narrow(payload_len);
        Span::new(file, base + u32::narrow(lo), base + u32::narrow(hi))
    } else {
        line_span
    }
}

/// Validates and parses the text after `/// cost: ` against the grammar `CostLine`.
/// Returns `Result::Err(diag)` with code `"cost-line"` on any syntax violation.
pub fn parse_cost_line(
    file: FileId,
    line_span: Span,
    payload: &[u8],
) -> (res: Result<CostLineAst, Diagnostic>) with Alloc
    requires line_span.file == file && line_span.lo <= line_span.hi
    ensures match res {
        Result::Ok(cl) => cl.span == line_span && (cl.is_zero_cost || cl.counts.len() > 0usize),
        Result::Err(d) => d.severity == DiagSeverity::Error,
    }
{
    let mut p: usize = 0usize;
    let mut is_zero_cost = false;
    let mut counts: Vec<CostEntry> = Vec::new();
    let mut per_unit: Option<Span> = Option::None;
    let mut checks: Option<CostChecks> = Option::None;

    if slice_starts_with(payload, b"zero-cost") {
        is_zero_cost = true;
        p = 9usize;
    } else {
        loop
            invariant p <= payload.len()
            decreases payload.len() - p
        {
            let (count, after_num) = match parse_dec_u64_at(payload, p) {
                Option::Some(v) => v,
                Option::None => return Result::Err(cost_line_err("expected `zero-cost` or measured decimal count in `/// cost:`")),
            };
            p = after_num;
            if p >= payload.len() || payload[p] != b' ' {
                return Result::Err(cost_line_err("expected space between count and unit in `/// cost:`"));
            }
            p += 1usize;
            let unit_start = p;
            while p < payload.len() && is_ascii_alpha(payload[p])
                invariant unit_start <= p && p <= payload.len()
                decreases payload.len() - p
            {
                p += 1usize;
            }
            let unit = match parse_cost_unit(payload.sub_slice(unit_start, p)) {
                Option::Some(u) => u,
                Option::None => return Result::Err(cost_line_err("unknown cost unit; expected `insn(s)`, `load(s)`, `store(s)`, `alloc(s)`, or `step(s)`")),
            };
            counts.push(CostEntry { count, unit });
            if (p + 2usize) <= payload.len() && payload[p] == b',' && payload[p + 1usize] == b' ' {
                p += 2usize;
            } else {
                break;
            }
        }
        if counts.is_empty() {
            return Result::Err(cost_line_err("expected at least one cost entry in `/// cost:`"));
        }
        if p <= payload.len() && slice_starts_with(payload.sub_slice(p, payload.len()), b" per ") {
            p += 5usize;
            let ident_start = p;
            if p >= payload.len() || !is_ascii_ident_start(payload[p]) {
                return Result::Err(cost_line_err("expected identifier after `per` in `/// cost:`"));
            }
            while p < payload.len() && is_ascii_ident_continue(payload[p])
                invariant ident_start <= p && p <= payload.len()
                decreases payload.len() - p
            {
                p += 1usize;
            }
            let word = payload.sub_slice(ident_start, p);
            if word == b"_" {
                return Result::Err(cost_line_err("expected identifier after `per` in `/// cost:`"));
            }
            per_unit = Option::Some(cost_sub_span(file, line_span, payload.len(), ident_start, p));
        }
    }

    if p <= payload.len() && slice_starts_with(payload.sub_slice(p, payload.len()), b"; ") {
        p += 2usize;
        let rem = payload.sub_slice(p, payload.len());
        if slice_starts_with(rem, b"no check after proof") {
            checks = Option::Some(CostChecks::NoCheck);
            p += 20usize;
        } else {
            let (n, after_n) = match parse_dec_u64_at(payload, p) {
                Option::Some(v) => v,
                Option::None => return Result::Err(cost_line_err("expected `no check after proof` or `<n> check(s) after proof`")),
            };
            p = after_n;
            let tail = payload.sub_slice(p, payload.len());
            if slice_starts_with(tail, b" checks after proof") {
                p += 19usize;
            } else if slice_starts_with(tail, b" check after proof") {
                p += 18usize;
            } else {
                return Result::Err(cost_line_err("expected `check after proof` or `checks after proof`"));
            }
            checks = Option::Some(CostChecks::Checks(n));
        }
    }

    if p >= payload.len() || !slice_starts_with(payload.sub_slice(p, payload.len()), b" [") {
        return Result::Err(cost_line_err("expected backing `[<UsePath>]` bench/test citation at end of `/// cost:`"));
    }
    p += 2usize;
    let path_start = p;
    if p >= payload.len() || !is_ascii_ident_start(payload[p]) {
        return Result::Err(cost_line_err("expected `UsePath` inside `[..]` in `/// cost:`"));
    }
    loop
        invariant path_start <= p && p <= payload.len()
        decreases payload.len() - p
    {
        let seg_start = p;
        while p < payload.len() && is_ascii_ident_continue(payload[p])
            invariant seg_start <= p && p <= payload.len()
            decreases payload.len() - p
        {
            p += 1usize;
        }
        if p == seg_start {
            return Result::Err(cost_line_err("empty segment in `[<UsePath>]` in `/// cost:`"));
        }
        let seg = payload.sub_slice(seg_start, p);
        if seg == b"_" {
            return Result::Err(cost_line_err("`_` is not a valid path segment in `/// cost:`"));
        }
        if (p + 2usize) <= payload.len() && payload[p] == b':' && payload[p + 1usize] == b':' {
            p += 2usize;
        } else {
            break;
        }
    }
    let path_end = p;
    if p >= payload.len() || payload[p] != b']' {
        return Result::Err(cost_line_err("expected closing `]` after `[<UsePath>]` in `/// cost:`"));
    }
    p += 1usize;
    if p != payload.len() {
        return Result::Err(cost_line_err("unexpected trailing characters after `[<UsePath>]` in `/// cost:`"));
    }
    let bench_path = cost_sub_span(file, line_span, payload.len(), path_start, path_end);
    Result::Ok(CostLineAst {
        is_zero_cost,
        counts,
        per_unit,
        checks,
        bench_path,
        span: line_span,
    })
}

/// The decoded bytes of the string, raw-string or byte-string literal token `src[sp.lo..sp.hi]`
/// (prefixes and quotes included); `None` if the span does not hold such a literal.
pub fn decode_str_literal(src: &[u8], sp: Span) -> Option<Vec<u8>> with Alloc {
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo >= hi || hi > src.len() {
        return Option::None;
    }
    let mut p = lo;
    if src[p] == b'b' { p += 1usize; }
    let raw = p < hi && src[p] == b'r';
    let mut hashes: usize = 0usize;
    if raw {
        p += 1usize;
        while p < hi && src[p] == b'#'
            decreases hi - p
        {
            p += 1usize;
            hashes += 1usize;
        }
    }
    if p >= hi || src[p] != b'"' || hi - p < 2usize + hashes || src[hi - 1usize - hashes] != b'"' {
        return Option::None;
    }
    let body_lo = p + 1usize;
    let body_hi = hi - 1usize - hashes;
    let mut out: Vec<u8> = Vec::new();
    let mut i = body_lo;
    while i < body_hi
        decreases body_hi - i
    {
        let b = src[i];
        if raw || b != b'\\' {
            out.push(b);
            i += 1usize;
            continue;
        }
        if i + 1usize >= body_hi {
            return Option::None;
        }
        let e = src[i + 1usize];
        i += 2usize;
        if e == b'n' {
            out.push(b'\n');
        } else if e == b'r' {
            out.push(b'\r');
        } else if e == b't' {
            out.push(b'\t');
        } else if e == b'0' {
            out.push(0u8);
        } else if e == b'\\' || e == b'"' || e == b'\'' {
            out.push(e);
        } else if e == b'x' {
            if i + 2usize > body_hi {
                return Option::None;
            }
            let h = match hex_digit_val(src[i]) { Option::Some(v) => v, Option::None => return Option::None };
            let l = match hex_digit_val(src[i + 1usize]) { Option::Some(v) => v, Option::None => return Option::None };
            out.push(u8::truncate((h << 4u32) | l));
            i += 2usize;
        } else if e == b'u' {
            if i >= body_hi || src[i] != b'{' {
                return Option::None;
            }
            i += 1usize;
            let mut cp: u32 = 0u32;
            let mut digits: u32 = 0u32;
            while i < body_hi && src[i] != b'}'
                decreases body_hi - i
            {
                let d = match hex_digit_val(src[i]) { Option::Some(v) => v, Option::None => return Option::None };
                if digits >= 6u32 {
                    return Option::None;
                }
                cp = (cp << 4u32) | d;
                digits += 1u32;
                i += 1usize;
            }
            if i >= body_hi || digits == 0u32 || !push_utf8(&mut out, cp) {
                return Option::None;
            }
            i += 1usize;
        } else if e == b'\n' || e == b'\r' {
            // Line continuation: the newline and leading blanks of the next line are skipped.
            while i < body_hi && (src[i] == b' ' || src[i] == b'\t' || src[i] == b'\n' || src[i] == b'\r')
                decreases body_hi - i
            {
                i += 1usize;
            }
        } else {
            return Option::None;
        }
    }
    Option::Some(out)
}

/// Appends the UTF-8 encoding of scalar value `cp`; `false` if `cp` is not one.
fn push_utf8(out: &mut Vec<u8>, cp: u32) -> bool with Alloc {
    if cp <= 0x7fu32 {
        out.push(u8::truncate(cp));
    } else if cp <= 0x7ffu32 {
        out.push(u8::truncate(0xc0u32 | (cp >> 6u32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    } else if cp >= 0xd800u32 && cp <= 0xdfffu32 {
        return false;
    } else if cp <= 0xffffu32 {
        out.push(u8::truncate(0xe0u32 | (cp >> 12u32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    } else if cp <= 0x10_ffffu32 {
        out.push(u8::truncate(0xf0u32 | (cp >> 18u32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 12u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    } else {
        return false;
    }
    true
}

/// Lexes an entire source file into a `LexOutput` ending with `TokKind::Eof`.
///
/// Linear in `src.len()`. Fails with `LexErr::SourceTooLong` only if `src.len() > u32::MAX`;
/// all lexical errors inside the source are reported through `Diag` and preserved as
/// `TokKind::Error(..)` tokens for parser recovery.
pub fn lex(
    file: FileId,
    file_digest: Digest,
    src: &[u8],
) -> (out: LexOutput) with Diag + Fail<LexErr> + Alloc
    ensures out.file == file && out.is_well_formed()
{
    if src.len() > MAX_SOURCE_LEN {
        Fail::fail(LexErr::SourceTooLong { file, len: src.len() })
    }
    let lines = LineIndex::build(file_digest, src);
    let mut lx = Lexer::new(file, src);
    let mut tokens: Vec<Token> = Vec::with_capacity((src.len() / 4usize) + 16usize);
    loop
        invariant lx.input() == src.view() && lx.pos() <= src.len()
        decreases src.len() - lx.pos()
    {
        let tok = lx.next_token();
        let is_eof = tok.kind == TokKind::Eof;
        tokens.push(tok);
        if is_eof {
            break LexOutput {
                file,
                lines,
                tokens,
                fstrings: lx.fstrings,
                docs: lx.docs,
                cost_lines: lx.cost_lines,
            };
        }
    }
}

/// Helper predicate for checking whether a `Token` is a valid `Member` after `.` or `::`:
/// any `Ident`, `RawIdent`, reserved keyword, or non-root strict keyword.
pub open(pub) fn is_member_token(kind: TokKind) -> (ok: bool)
    ensures match kind {
        TokKind::Kw(kw) => ok == !is_path_root_kw(kw),
        TokKind::Ident(_) | TokKind::RawIdent | TokKind::Reserved(_) => ok,
        _ => !ok,
    }
{
    match kind {
        TokKind::Ident(_) | TokKind::RawIdent | TokKind::Reserved(_) => true,
        TokKind::Kw(kw) => !is_path_root_kw(kw),
        _ => false,
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every path-root keyword (`self`, `Self`, `super`, `crate`) is excluded from `is_member_token`.
#[simp]
pub law path_root_not_member(kw: Keyword)
    requires is_path_root_kw(kw)
    ensures !is_member_token(TokKind::Kw(kw))
    by simp([is_member_token]);

/// `Span::merge` is symmetric in `lo` and `hi` bounds when both spans are well-ordered.
pub law span_merge_comm(a: Span, b: Span)
    requires a.file == b.file && a.lo <= a.hi && b.lo <= b.hi
    ensures a.merge(b) == b.merge(a)
    by crush([Span::merge]);

/// `classify_word` recognizes `ghost`, `law`, `effect`, `handle`, `resume`, `forall`, `exists`,
/// `assert`, `calc`, and `by` as strict Tactile keywords (never contextual or plain identifiers).
pub law classify_strict_keywords()
    ensures classify_word(b"ghost") == WordClass::Strict(Keyword::Ghost)
        && classify_word(b"law") == WordClass::Strict(Keyword::Law)
        && classify_word(b"effect") == WordClass::Strict(Keyword::Effect)
        && classify_word(b"handle") == WordClass::Strict(Keyword::Handle)
        && classify_word(b"resume") == WordClass::Strict(Keyword::Resume)
        && classify_word(b"forall") == WordClass::Strict(Keyword::Forall)
        && classify_word(b"exists") == WordClass::Strict(Keyword::Exists)
        && classify_word(b"assert") == WordClass::Strict(Keyword::Assert)
        && classify_word(b"calc") == WordClass::Strict(Keyword::Calc)
        && classify_word(b"by") == WordClass::Strict(Keyword::By)
    by simp([classify_word]);
