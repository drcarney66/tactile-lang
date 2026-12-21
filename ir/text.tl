//! Deterministic Core text printer (`tlc show --core`) and round-trip parser (`ir/text.tl`).
//!
//! Implements the settled Core text surface:
//! - File/function header: `dialect core`, followed by source-syntax signature and contract
//!   clauses (`requires`, `ensures`, `ok_if`, `exits`).
//! - Blocks (`b0(xs, key):`), entry block first and remaining blocks in ascending `u32` ID order.
//! - Loop-head `cut 'label` directives followed by `frame`, `invariant [label:]`, and `decreases`.
//! - Prim-key mnemonics `<prefix><width>.<op>[_chk]` (`u64.sub_chk`, `u64.div`, `w64.add`,
//!   `u64.lt`, `i32.lt`, `u64.widen_u8`, `w32.trunc_w64`, `u8.narrow_chk_i64`), lowercase word
//!   ops (`len`, `tag`, `get`, `take`, `put`, `index_chk`, `index`, `update_chk`, `update`,
//!   `sub_slice_chk`, `splat`, `select`, `make`, `load`, `store`, `ptr_add`, `slice_of`,
//!   `tok.*`, `fn_ref`, and `ext <def_path>(..)` for `CoreOp::Ext`).
//! - `@<site>` suffix on every trapping op (`op.may_trap()`) and explicit `trap <Kind> @<site>`,
//!   and nowhere else — enforced both by the printer and by the parser.
//! - Terminators: `jump b(..)`, `br c, b1(..), b2(..)`, `switch t { k => b(..), _ => b(..) }`,
//!   `tailcall <path>(..)`, `return [vals..]`, and `trap <Kind> @<site>`.
//! - Round-trip law: `parse(print(f)) == f` with `CoreNames` side-table names preserved outside
//!   every content hash.

use crate::dialect::{
    Bin, ClauseName, CmpRel, CoreDX, CoreOp, ExtRef, ExternId, FunId, OpKey, PrimKey, Pt, Sg,
    SpecSpan, SurfTag, Tagged, Tok, TokPrim, TrapCode, TrapKind, Tree, TyIx, Val, W,
    tree_entries_sorted,
};
use crate::fun::{
    Block, Callee, Clause, Contract, CoreExpr, CoreOpnd, Edge, FunArena, FunSpec, HeadSpec, Inst,
    Opnd, Row, SpecOp, Term,
};
use crate::prog::{ExternSig, ProgArena};
use derive::copy::derive;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::fmt::{Display, FmtError, Write, dec};
use tactics_api::attrs::simp;

// ---- Display Side-Table & Printer Options -----------------------------------------------------------

/// Canonical dialect header line printed at the top of every Core text dump.
pub const CORE_DIALECT_HEADER: &'static str = "dialect core";

/// Display-only per-block naming and span side-table entry (excluded from every content hash).
///
/// Duplicate source names within a block receive `#k` SSA disambiguators when printed (never used
/// on obligation labels); unnamed slots fall back to `r<k>`.
pub struct BlockNames {
    /// Optional loop label printed on `cut '<label>` when this block is in `FunSpec.heads`.
    pub cut_label: Option<String>,
    /// Optional source parameter names aligned positionally with `block.params`.
    pub param_names: Vec<String>,
    /// Optional source result names aligned positionally with flattened instruction outputs.
    pub result_names: Vec<String>,
    /// Optional `// line:col text` debug comments keyed by instruction index `at`.
    pub inst_comments: Tree<u32, String>,
}

impl Drop for BlockNames {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BlockNames { cut_label, param_names, result_names, inst_comments } = self;
        let _ = (cut_label, param_names, result_names, inst_comments);
    }
}

impl Clone for BlockNames {
    effect E = Alloc;

    fn clone(&self) -> (c: BlockNames) with Alloc
        ensures c.param_names.len() == self.param_names.len()
            && c.result_names.len() == self.result_names.len()
    {
        let cut_label = match &self.cut_label {
            Option::Some(s) => Option::Some(s.clone()),
            Option::None => Option::None,
        };
        let mut param_names: Vec<String> = Vec::with_capacity(self.param_names.len());
        for i in 0usize..self.param_names.len()
            invariant param_names.len() == i
        {
            param_names.push(self.param_names[i].clone());
        }
        let mut result_names: Vec<String> = Vec::with_capacity(self.result_names.len());
        for i in 0usize..self.result_names.len()
            invariant result_names.len() == i
        {
            result_names.push(self.result_names[i].clone());
        }
        let src_comments = self.inst_comments.as_slice();
        let mut comment_entries: Vec<(u32, String)> = Vec::with_capacity(src_comments.len());
        for i in 0usize..src_comments.len()
            invariant comment_entries.len() == i
        {
            comment_entries.push((src_comments[i].0, src_comments[i].1.clone()));
        }
        BlockNames {
            cut_label,
            param_names,
            result_names,
            inst_comments: Tree { entries: comment_entries },
        }
    }
}

impl Default for BlockNames {
    fn default() -> (bn: BlockNames)
        ensures bn.cut_label.is_none()
            && bn.param_names.len() == 0usize
            && bn.result_names.len() == 0usize
    {
        BlockNames::empty()
    }
}

impl BlockNames {
    /// Constructs an empty `BlockNames` entry with no recorded labels or comments.
    pub fn empty() -> (bn: BlockNames)
        ensures bn.cut_label.is_none()
            && bn.param_names.len() == 0usize
            && bn.result_names.len() == 0usize
            && bn.inst_comments.len() == 0usize
    {
        BlockNames {
            cut_label: Option::None,
            param_names: Vec::new(),
            result_names: Vec::new(),
            inst_comments: Tree::new(),
        }
    }
}

/// Display-only symbol and source-name side table for deterministic Core text printing and
/// round-trip parsing.
///
/// Lives completely outside every content hash (`FunHash`, `CertKey`, `DeclHash`): renaming a
/// local or changing a comment never alters any certificate or store key.
#[derive(Clone)]
pub struct CoreNames {
    /// Function header printed in source syntax (for example `pub fn find(xs: &[u64], key: u64) -> (r: Option<usize>)`).
    pub fn_header: Option<String>,
    /// Resolved path strings for direct internal callees (`FunId -> path`).
    pub fun_paths: Tree<FunId, String>,
    /// Resolved path strings for imported extern callees (`ExternId -> path`).
    pub extern_paths: Tree<ExternId, String>,
    /// Resolved definition paths for `CoreOp::Ext(key)` (`OpKey -> def_path`, printed `ext <def_path>(..)`).
    pub ext_op_paths: Tree<OpKey, String>,
    /// Source type display names for `TyIx` entries used by `make`, `load`, `store`, `slice_of`.
    pub ty_names: Tree<TyIx, String>,
    /// Source clause label strings for `ClauseName` IDs (`invariant bounds: ..`).
    pub clause_names: Tree<ClauseName, String>,
    /// Per-block parameter, result, cut-label, and span-comment names (`blk_id -> BlockNames`).
    pub blocks: Tree<u32, BlockNames>,
}

impl Drop for CoreNames {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreNames {
            fn_header,
            fun_paths,
            extern_paths,
            ext_op_paths,
            ty_names,
            clause_names,
            blocks,
        } = self;
        let _ = (fn_header, fun_paths, extern_paths, ext_op_paths, ty_names, clause_names, blocks);
    }
}

impl Default for CoreNames {
    fn default() -> (n: CoreNames)
        ensures n.fn_header.is_none() && n.fun_paths.len() == 0usize
    {
        CoreNames::empty()
    }
}

impl CoreNames {
    /// Constructs an empty `CoreNames` side table without allocating.
    pub fn empty() -> (n: CoreNames)
        ensures n.fn_header.is_none()
            && n.fun_paths.len() == 0usize
            && n.extern_paths.len() == 0usize
            && n.ext_op_paths.len() == 0usize
            && n.ty_names.len() == 0usize
            && n.clause_names.len() == 0usize
            && n.blocks.len() == 0usize
    {
        CoreNames {
            fn_header: Option::None,
            fun_paths: Tree::new(),
            extern_paths: Tree::new(),
            ext_op_paths: Tree::new(),
            ty_names: Tree::new(),
            clause_names: Tree::new(),
            blocks: Tree::new(),
        }
    }

    /// Registers display path `path` for internal function `id`.
    pub fn register_fun(&mut self, id: FunId, path: String) -> (prev: Option<String>) with Alloc
        requires tree_entries_sorted(self.fun_paths.view())
        ensures tree_entries_sorted(self.fun_paths.view())
        ensures self.fun_paths.contains_key(&id)
    {
        self.fun_paths.insert(id, path)
    }

    /// Registers display path `path` for imported extern `id`.
    pub fn register_extern(&mut self, id: ExternId, path: String) -> (prev: Option<String>)
        with Alloc
        requires tree_entries_sorted(self.extern_paths.view())
        ensures tree_entries_sorted(self.extern_paths.view())
        ensures self.extern_paths.contains_key(&id)
    {
        self.extern_paths.insert(id, path)
    }

    /// Registers definition path `def_path` for `CoreOp::Ext(key)` (`ext <def_path>(..)`).
    pub fn register_ext_op(&mut self, key: OpKey, def_path: String) -> (prev: Option<String>)
        with Alloc
        requires tree_entries_sorted(self.ext_op_paths.view())
        ensures tree_entries_sorted(self.ext_op_paths.view())
        ensures self.ext_op_paths.contains_key(&key)
    {
        self.ext_op_paths.insert(key, def_path)
    }

    /// Registers display name `name` for `TyIx` `ty`.
    pub fn register_ty(&mut self, ty: TyIx, name: String) -> (prev: Option<String>) with Alloc
        requires tree_entries_sorted(self.ty_names.view())
        ensures tree_entries_sorted(self.ty_names.view())
        ensures self.ty_names.contains_key(&ty)
    {
        self.ty_names.insert(ty, name)
    }

    /// Registers label text `label` for contract/invariant `ClauseName` `name`.
    pub fn register_clause(&mut self, name: ClauseName, label: String) -> (prev: Option<String>)
        with Alloc
        requires tree_entries_sorted(self.clause_names.view())
        ensures tree_entries_sorted(self.clause_names.view())
        ensures self.clause_names.contains_key(&name)
    {
        self.clause_names.insert(name, label)
    }
}

/// Formatting options controlling optional comments and layout in `tlc show --core`.
#[derive(Copy, Clone, Eq)]
pub struct PrintOpts {
    /// Emit `// line:col text` debug comments from `BlockNames.inst_comments` (disabled by `--no-spans`).
    pub show_spans: bool,
    /// Emit `// <12-hex-digit FunId>` comments on calls (`--hashes`).
    pub show_hashes: bool,
    /// Emit `switch` on a single line when it has at most this many explicit arms.
    pub inline_switch_limit: usize,
}

impl Default for PrintOpts {
    open(pub) fn default() -> (o: PrintOpts)
        ensures o.show_spans && !o.show_hashes && o.inline_switch_limit == 3usize
    {
        PrintOpts {
            show_spans: true,
            show_hashes: false,
            inline_switch_limit: 3usize,
        }
    }
}

impl PrintOpts {
    /// Canonical deterministic options (`--no-spans`, no hashes) satisfying the strict
    /// `print(parse(t)) == t` round-trip property.
    pub open(pub) fn canonical() -> (o: PrintOpts)
        ensures !o.show_spans && !o.show_hashes && o.inline_switch_limit == 3usize
    {
        PrintOpts {
            show_spans: false,
            show_hashes: false,
            inline_switch_limit: 3usize,
        }
    }
}

// ---- Core Text Parse Errors -------------------------------------------------------------------------

/// Classification of errors reported by the round-trip Core text parser.
#[derive(Copy, Clone, Eq)]
pub enum TextErrKind {
    /// Missing or mismatched `dialect core` header.
    UnknownDialect,
    /// Unexpected lexical token or punctuation.
    UnexpectedToken,
    /// Unknown prim-key or Core operation mnemonic.
    UnknownMnemonic,
    /// Operation or terminator received the wrong number of operands.
    WrongArity,
    /// Trapping (`_chk` or `trap`) instruction omitted its mandatory `@<site>` annotation.
    MissingSiteAnnotation,
    /// Total (non-trapping) instruction carried a forbidden `@<site>` annotation.
    UnexpectedSiteAnnotation,
    /// Edge or entry referenced an undeclared block label `b<k>`.
    UnknownBlock,
    /// Operand referenced an undeclared parameter or result identifier.
    UnknownOperand,
    /// Path in `call`, `tailcall`, or `ext <def_path>` did not resolve in `CoreNames`.
    UnknownPath,
    /// Duplicate block label `b<k>` inside one function.
    DuplicateBlock,
    /// Invalid integer, boolean, or trap-kind literal.
    InvalidLiteral,
    /// Malformed `requires`, `ensures`, `ok_if`, `exits`, `cut`, `frame`, `invariant`, or `decreases` line.
    MalformedClause,
}

/// Located parse error produced by `parse_core_fun` or `parse_core_prog`.
pub struct TextErr {
    /// Structured error classification.
    pub kind: TextErrKind,
    /// 1-based line number in the Core text input.
    pub line: u32,
    /// 1-based column number in the Core text input.
    pub col: u32,
    /// Human-readable error message.
    pub message: String,
}

impl Drop for TextErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TextErr { kind: _, line: _, col: _, message } = self;
        let _ = message;
    }
}

impl Clone for TextErr {
    effect E = Alloc;

    fn clone(&self) -> (c: TextErr) with Alloc
        ensures c.kind == self.kind
            && c.line == self.line
            && c.col == self.col
            && c.message.view() == self.message.view()
    {
        TextErr {
            kind: self.kind,
            line: self.line,
            col: self.col,
            message: self.message.clone(),
        }
    }
}

impl Eq for TextErr {
    fn eq(&self, other: &TextErr) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.kind == other.kind
            && self.line == other.line
            && self.col == other.col
            && self.message == other.message
    }
    law eq_spec(a, b) by crush([TextErr::eq::ensures(&a, &b)]);
}

impl Display for TextErr {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        dec(self.line as Nat)
            ++ ":".view()
            ++ dec(self.col as Nat)
            ++ ": ".view()
            ++ self.message.view()
    }

    fn fmt<WOut: Write>(&self, f: &mut WOut) -> (r: Result<(), FmtError>) with WOut::E {
        Display::fmt(&self.line, f)?;
        f.write_char(':')?;
        Display::fmt(&self.col, f)?;
        f.write_str(": ")?;
        f.write_str(self.message.as_str())
    }
}

impl TextErr {
    /// Constructs a located `TextErr` at `(line, col)` with `kind` and `message`.
    pub fn new(kind: TextErrKind, line: u32, col: u32, message: String) -> (e: TextErr)
        ensures e.kind == kind && e.line == line && e.col == col && e.message.view() == message.view()
    {
        TextErr { kind, line, col, message }
    }
}

// ---- Normative Mnemonic & Trap-Kind Printers --------------------------------------------------------

/// Whether `op` requires an `@<site>` annotation in Core text (true iff `op.may_trap()`).
pub open(pub) fn core_op_requires_site(op: CoreOp) -> (needs_site: bool)
    ensures needs_site <==> op.may_trap()
{
    op.may_trap()
}

/// Writes the canonical `TrapKind` spelling printed in `trap <Kind> @<site>`.
pub fn write_trap_kind<WOut: Write>(
    kind: TrapKind,
    out: &mut WOut,
) -> (r: Result<(), FmtError>) with WOut::E
    ensures true
{
    match kind {
        TrapKind::Overflow => out.write_str("Overflow"),
        TrapKind::Bounds => out.write_str("Bounds"),
        TrapKind::DivZero => out.write_str("DivZero"),
        TrapKind::Narrow => out.write_str("Narrow"),
        TrapKind::Unreachable => out.write_str("Unreachable"),
        TrapKind::Requires => out.write_str("Requires"),
        TrapKind::Abort(code) => {
            out.write_str("Abort(")?;
            Display::fmt(&code, out)?;
            out.write_char(')')
        }
    }
}

/// Parses a `TrapKind` token (`Overflow`, `Bounds`, `DivZero`, `Narrow`, `Unreachable`, `Requires`,
/// or `Abort(code)`).
pub fn parse_trap_kind(tok: &str) -> (r: Option<TrapKind>)
    ensures true
{
    if tok == "Overflow" {
        Option::Some(TrapKind::Overflow)
    } else if tok == "Bounds" {
        Option::Some(TrapKind::Bounds)
    } else if tok == "DivZero" {
        Option::Some(TrapKind::DivZero)
    } else if tok == "Narrow" {
        Option::Some(TrapKind::Narrow)
    } else if tok == "Unreachable" {
        Option::Some(TrapKind::Unreachable)
    } else if tok == "Requires" {
        Option::Some(TrapKind::Requires)
    } else {
        let Option::Some(after_prefix) = tok.strip_prefix("Abort(") else {
            return Option::None;
        };
        let Option::Some(inner) = after_prefix.strip_suffix(")") else {
            return Option::None;
        };
        match parse_u16_dec(inner) {
            Option::Some(code) => Option::Some(TrapKind::Abort(code)),
            Option::None => Option::None,
        }
    }
}

/// Writes the canonical Core text mnemonic of `op` into `out`:
/// - Checked integer ops: `u64.add_chk`, `u64.sub_chk`, `i32.div_chk`, ..
/// - Wrapping/total integer ops: `w64.add`, `w64.and`, `u64.div`, `i64.shr`, ..
/// - Comparisons: `w64.eq`, `w64.ne`, `u64.lt`, `i32.le`, ..
/// - Conversions (result first): `u64.widen_u8`, `w32.trunc_w64`, `u8.narrow_chk_i64`
/// - Other ops: `w64.not`, `bnot`, `select`, `make`, `get`, `take`, `tag`, `put`, `splat`,
///   `index_chk`, `index`, `update_chk`, `update`, `len`, `sub_slice_chk`, `load`, `store`,
///   `ptr_add`, `tok.*`, `slice_of`, `fn_ref`, `ext`.
pub fn write_core_op_mnemonic<WOut: Write>(
    op: CoreOp,
    out: &mut WOut,
) -> (r: Result<(), FmtError>) with WOut::E
    ensures true
{
    match op {
        CoreOp::Chk(bin, sg, w) => {
            out.write_str(sg.prefix_str())?;
            out.write_str(w.width_str())?;
            out.write_char('.')?;
            out.write_str(bin.mnemonic())?;
            out.write_str("_chk")
        }
        CoreOp::Wrap(bin, w, pk) => {
            if bin.is_signed_sensitive() {
                out.write_str(if pk.is_signed() { "i" } else { "u" })?;
            } else {
                out.write_char('w')?;
            }
            out.write_str(w.width_str())?;
            out.write_char('.')?;
            out.write_str(bin.mnemonic())
        }
        CoreOp::Cmp(rel, sg, w) => {
            match rel {
                CmpRel::Eq | CmpRel::Ne => out.write_char('w')?,
                CmpRel::Lt | CmpRel::Le => out.write_str(sg.prefix_str())?,
            }
            out.write_str(w.width_str())?;
            out.write_char('.')?;
            out.write_str(rel.mnemonic())
        }
        CoreOp::Widen(sg, w_from, w_to) => {
            out.write_str(sg.prefix_str())?;
            out.write_str(w_to.width_str())?;
            out.write_str(".widen_")?;
            out.write_str(sg.prefix_str())?;
            out.write_str(w_from.width_str())
        }
        CoreOp::Trunc(w_from, w_to, _) => {
            out.write_char('w')?;
            out.write_str(w_to.width_str())?;
            out.write_str(".trunc_w")?;
            out.write_str(w_from.width_str())
        }
        CoreOp::Narrow(sg_from, w_from, sg_to, w_to) => {
            out.write_str(sg_to.prefix_str())?;
            out.write_str(w_to.width_str())?;
            out.write_str(".narrow_chk_")?;
            out.write_str(sg_from.prefix_str())?;
            out.write_str(w_from.width_str())
        }
        CoreOp::Not(w) => {
            out.write_char('w')?;
            out.write_str(w.width_str())?;
            out.write_str(".not")
        }
        CoreOp::BNot => out.write_str("bnot"),
        CoreOp::Select => out.write_str("select"),
        CoreOp::Make(_, _) => out.write_str("make"),
        CoreOp::Get(_) => out.write_str("get"),
        CoreOp::Take(_) => out.write_str("take"),
        CoreOp::Tag => out.write_str("tag"),
        CoreOp::SetField(_) => out.write_str("put"),
        CoreOp::ArrSplat(_) => out.write_str("splat"),
        CoreOp::Index => out.write_str("index_chk"),
        CoreOp::Update => out.write_str("update_chk"),
        CoreOp::IndexU(_) => out.write_str("index"),
        CoreOp::UpdateU(_) => out.write_str("update"),
        CoreOp::Len => out.write_str("len"),
        CoreOp::SubSlice => out.write_str("sub_slice_chk"),
        CoreOp::Load(_) => out.write_str("load"),
        CoreOp::Store(_) => out.write_str("store"),
        CoreOp::PtrAdd(_) => out.write_str("ptr_add"),
        CoreOp::TokOp(tp) => match tp {
            TokPrim::Split(_) => out.write_str("tok.split"),
            TokPrim::Join => out.write_str("tok.join"),
            TokPrim::Take(_) => out.write_str("tok.take"),
            TokPrim::PutElem(_) => out.write_str("tok.put"),
            TokPrim::Freeze => out.write_str("tok.freeze"),
            TokPrim::Thaw => out.write_str("tok.thaw"),
        },
        CoreOp::SliceOf(_) => out.write_str("slice_of"),
        CoreOp::FnRef(_) => out.write_str("fn_ref"),
        CoreOp::Ext(_) => out.write_str("ext"),
    }
}

// ---- Core Function & Program Printers (`tlc show --core`) -------------------------------------------

/// Deterministically renders a single Core function `f` in `tlc show --core` format into `out`.
///
/// Emits `dialect core`, the signature header and `requires`/`ensures`/`ok_if`/`exits` clauses,
/// then the entry block first followed by remaining blocks in ascending `u32` ID order, printing
/// `cut 'label`, `frame`, `invariant`, `decreases`, prim-key mnemonics with `@<site>` on every
/// trapping op, `ext <def_path>(..)`, `call`, `switch { .., _ => .. }`, and `return`.
pub fn write_core_fun<WOut: Write>(
    f: &FunArena<CoreDX>,
    names: &CoreNames,
    opts: &PrintOpts,
    out: &mut WOut,
) -> (r: Result<(), FmtError>) with WOut::E + Alloc
    requires tree_entries_sorted(f.blocks.view())
        && tree_entries_sorted(f.sites.view())
        && tree_entries_sorted(f.spec.heads.view())
    ensures true
{
    out.write_str(CORE_DIALECT_HEADER)?;
    out.write_char('\n')?;
    write_core_fun_body(f, Option::None, names, opts, out)
}

/// Deterministically formats a single Core function `f` into a freshly allocated `String`.
pub fn print_core_fun(
    f: &FunArena<CoreDX>,
    names: &CoreNames,
    opts: &PrintOpts,
) -> (text: String) with Alloc
    requires tree_entries_sorted(f.blocks.view())
        && tree_entries_sorted(f.sites.view())
        && tree_entries_sorted(f.spec.heads.view())
    ensures !text.is_empty()
{
    let mut text = String::new();
    let _ = write_core_fun(f, names, opts, &mut text);
    if text.is_empty() {
        text.push_str(CORE_DIALECT_HEADER);
    }
    text
}

/// Deterministically renders a whole Core program `p` in `tlc show --core` format into `out`,
/// emitting `dialect core` once followed by extern declarations and functions in ascending ID order.
pub fn write_core_prog<WOut: Write>(
    p: &ProgArena<CoreDX>,
    names: &CoreNames,
    opts: &PrintOpts,
    out: &mut WOut,
) -> (r: Result<(), FmtError>) with WOut::E + Alloc
    requires tree_entries_sorted(p.funs.view()) && tree_entries_sorted(p.externs.view())
    ensures true
{
    out.write_str(CORE_DIALECT_HEADER)?;
    out.write_char('\n')?;

    let externs = p.externs.as_slice();
    for i in 0usize..externs.len()
        invariant i <= externs.len()
    {
        write_extern_sig(externs[i].0, &externs[i].1, names, out)?;
    }

    let funs = p.funs.as_slice();
    for i in 0usize..funs.len()
        invariant i <= funs.len()
    {
        write_core_fun_body(&funs[i].1, Option::Some(funs[i].0), names, opts, out)?;
    }

    Result::Ok(())
}

/// Deterministically formats a whole Core program `p` into a freshly allocated `String`.
pub fn print_core_prog(
    p: &ProgArena<CoreDX>,
    names: &CoreNames,
    opts: &PrintOpts,
) -> (text: String) with Alloc
    requires tree_entries_sorted(p.funs.view()) && tree_entries_sorted(p.externs.view())
    ensures !text.is_empty()
{
    let mut text = String::new();
    let _ = write_core_prog(p, names, opts, &mut text);
    if text.is_empty() {
        text.push_str(CORE_DIALECT_HEADER);
    }
    text
}

// ---- Round-Trip Core Text Parsers -------------------------------------------------------------------

/// Parses one Core function from `tlc show --core` text `src`, resolving paths through `names`
/// and populating `names.blocks` with recorded parameter/result/cut labels.
///
/// Rejects unknown dialects, unknown mnemonics, arity mismatches, trapping ops missing `@<site>`,
/// and total ops carrying `@<site>`.
pub fn parse_core_fun(
    src: &str,
    names: &mut CoreNames,
) -> (r: Result<FunArena<CoreDX>, TextErr>) with Alloc + div
    requires tree_entries_sorted(names.fun_paths.view())
        && tree_entries_sorted(names.extern_paths.view())
        && tree_entries_sorted(names.ext_op_paths.view())
    ensures match r {
        Result::Ok(f) => tree_entries_sorted(f.blocks.view())
            && tree_entries_sorted(f.sites.view())
            && tree_entries_sorted(f.spec.heads.view()),
        Result::Err(_) => true,
    }
{
    let mut cur = CoreCursor::new(src);
    parse_dialect_header(&mut cur)?;
    names.blocks = Tree::new();
    let (_, fun) = parse_fun_unit(&mut cur, names, true)?;
    cur.skip_ws_and_comments();
    if !cur.is_eof() {
        return Result::Err(cur.err(TextErrKind::UnexpectedToken, "unexpected trailing tokens after function"));
    }
    Result::Ok(fun)
}

/// Parses a whole Core program from `tlc show --core` text `src`, resolving paths through `names`.
pub fn parse_core_prog(
    src: &str,
    names: &mut CoreNames,
) -> (r: Result<ProgArena<CoreDX>, TextErr>) with Alloc + div
    requires tree_entries_sorted(names.fun_paths.view())
        && tree_entries_sorted(names.extern_paths.view())
        && tree_entries_sorted(names.ext_op_paths.view())
    ensures match r {
        Result::Ok(p) => tree_entries_sorted(p.funs.view()) && tree_entries_sorted(p.externs.view()),
        Result::Err(_) => true,
    }
{
    let mut cur = CoreCursor::new(src);
    parse_dialect_header(&mut cur)?;
    let mut prog = ProgArena::<CoreDX>::new();

    loop
        invariant tree_entries_sorted(prog.funs.view())
        invariant tree_entries_sorted(prog.externs.view())
        invariant tree_entries_sorted(names.fun_paths.view())
        invariant tree_entries_sorted(names.extern_paths.view())
        invariant tree_entries_sorted(names.ext_op_paths.view())
    {
        cur.skip_ws_and_comments();
        if cur.is_eof() {
            break;
        }
        if cur.starts_with_word("extern") {
            let (eid, sig) = parse_extern_unit(&mut cur, names)?;
            let _ = prog.insert_extern(eid, sig);
        } else {
            let (fid, fun) = parse_fun_unit(&mut cur, names, false)?;
            let _ = prog.insert_fun(fid, fun);
        }
    }

    Result::Ok(prog)
}

// ---- Private Core Text Printer Helpers --------------------------------------------------------------

/// Linear slice lookup on `Tree<u32, V>` (avoids requiring a sortedness precondition in print helpers).
fn slice_lookup_u32<V>(t: &Tree<u32, V>, key: u32) -> Option<&V> {
    let entries = t.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].0 == key {
            return Option::Some(&entries[i].1);
        }
    }
    Option::None
}

/// Linear slice lookup on `Tree<FunId, String>`.
fn slice_lookup_fun(t: &Tree<FunId, String>, key: FunId) -> Option<&String> {
    let entries = t.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].0 == key {
            return Option::Some(&entries[i].1);
        }
    }
    Option::None
}

/// Linear slice lookup on `Tree<ExternId, String>`.
fn slice_lookup_extern(t: &Tree<ExternId, String>, key: ExternId) -> Option<&String> {
    let entries = t.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].0 == key {
            return Option::Some(&entries[i].1);
        }
    }
    Option::None
}

/// Linear slice lookup on `Tree<OpKey, String>`.
fn slice_lookup_ext_op(t: &Tree<OpKey, String>, key: OpKey) -> Option<&String> {
    let entries = t.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].0 == key {
            return Option::Some(&entries[i].1);
        }
    }
    Option::None
}

/// Linear slice lookup on `Tree<TyIx, String>`.
fn slice_lookup_ty(t: &Tree<TyIx, String>, key: TyIx) -> Option<&String> {
    let entries = t.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].0 == key {
            return Option::Some(&entries[i].1);
        }
    }
    Option::None
}

/// Linear slice lookup on `Tree<ClauseName, String>`.
fn slice_lookup_clause(t: &Tree<ClauseName, String>, key: ClauseName) -> Option<&String> {
    let entries = t.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].0 == key {
            return Option::Some(&entries[i].1);
        }
    }
    Option::None
}

/// Reverse lookup of the numbered site ID mapped to `pt` across `sites.as_slice()`.
fn slice_site_of(sites: &Tree<u32, Pt>, pt: Pt) -> Option<u32> {
    let entries = sites.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].1 == pt {
            return Option::Some(entries[i].0);
        }
    }
    Option::None
}

/// Writes the lower 12 lowercase hexadecimal digits of `word` (`--hashes`).
fn write_hex12<WOut: Write>(word: u64, out: &mut WOut) -> Result<(), FmtError> with WOut::E {
    let hex_digits = "0123456789abcdef".as_bytes();
    for i in 0usize..12usize
        invariant i <= 12usize
    {
        let shift = u32::narrow((11usize - i) * 4usize);
        let nibble = usize::narrow((word >> shift) & 0xfu64);
        let b = hex_digits[nibble];
        out.write_char(char::narrow(b as u32))?;
    }
    Result::Ok(())
}

/// Writes an internal or extern callee path.
fn write_callee<WOut: Write>(
    callee: Callee,
    names: &CoreNames,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    match callee {
        Callee::Direct(fid) => match slice_lookup_fun(&names.fun_paths, fid) {
            Option::Some(path) => out.write_str(path.as_str()),
            Option::None => {
                out.write_str("fn#")?;
                Display::fmt(&fid.raw(), out)
            }
        },
        Callee::Extern(eid) => match slice_lookup_extern(&names.extern_paths, eid) {
            Option::Some(path) => out.write_str(path.as_str()),
            Option::None => {
                out.write_str("extern#")?;
                Display::fmt(&eid.raw(), out)
            }
        },
    }
}

/// Writes a block parameter name (or canonical fallback `p<k>`).
fn write_param_name<WOut: Write>(
    idx: u32,
    bnames: Option<&BlockNames>,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    match bnames {
        Option::Some(bn) => match bn.param_names.get(idx as usize) {
            Option::Some(name) => {
                if !name.is_empty() {
                    return out.write_str(name.as_str());
                }
            }
            Option::None => {}
        },
        Option::None => {}
    }
    out.write_char('p')?;
    Display::fmt(&idx, out)
}

/// Writes a block result slot name (or canonical fallback `r<k>`).
fn write_res_name<WOut: Write>(
    idx: u32,
    bnames: Option<&BlockNames>,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    match bnames {
        Option::Some(bn) => match bn.result_names.get(idx as usize) {
            Option::Some(name) => {
                if !name.is_empty() {
                    return out.write_str(name.as_str());
                }
            }
            Option::None => {}
        },
        Option::None => {}
    }
    out.write_char('r')?;
    Display::fmt(&idx, out)
}

/// Maximum nesting depth allowed when printing recursive `Tok`, `Val`, and `CoreExpr` trees.
const MAX_PRINT_NESTING_DEPTH: usize = 4096usize;

/// Writes a linear permission token literal `Tok` with bounded nesting depth `budget`.
fn write_tok<WOut: Write>(
    tok: &Tok,
    names: &CoreNames,
    out: &mut WOut,
    budget: usize,
) -> Result<(), FmtError> with WOut::E
    decreases budget
{
    if budget == 0usize {
        return Result::Err(FmtError);
    }
    match tok {
        Tok::Empty => out.write_str("tok.empty"),
        Tok::Cells(base, ty, _) => {
            out.write_str("tok.cells(")?;
            Display::fmt(base, out)?;
            out.write_str(", t")?;
            Display::fmt(&ty.index(), out)?;
            out.write_char(')')
        }
        Tok::Bytes(base, bs) => {
            out.write_str("tok.bytes(")?;
            Display::fmt(base, out)?;
            out.write_str(", ")?;
            Display::fmt(&bs.len(), out)?;
            out.write_char(')')
        }
        Tok::Pair(a, b) => {
            out.write_str("tok.pair(")?;
            write_tok(a.as_ref(), names, out, budget - 1usize)?;
            out.write_str(", ")?;
            write_tok(b.as_ref(), names, out, budget - 1usize)?;
            out.write_char(')')
        }
    }
}

/// Writes an inline Core literal `Val` with bounded nesting depth `budget`.
fn write_val<WOut: Write>(
    v: &Val,
    names: &CoreNames,
    out: &mut WOut,
    budget: usize,
) -> Result<(), FmtError> with WOut::E
    decreases budget
{
    if budget == 0usize {
        return Result::Err(FmtError);
    }
    match v {
        Val::Unit => out.write_str("()"),
        Val::Bool(b) => out.write_str(if *b { "true" } else { "false" }),
        Val::Word(w, n) => {
            Display::fmt(n, out)?;
            out.write_char('u')?;
            out.write_str(w.width_str())
        }
        Val::Ptr(addr) => {
            out.write_str("ptr(")?;
            Display::fmt(addr, out)?;
            out.write_char(')')
        }
        Val::Fn(fid) => {
            out.write_str("fn(")?;
            write_callee(Callee::Direct(*fid), names, out)?;
            out.write_char(')')
        }
        Val::Agg(tag, fields) => {
            out.write_str("agg(")?;
            Display::fmt(tag, out)?;
            out.write_str(", [")?;
            for i in 0usize..fields.len()
                invariant i <= fields.len()
            {
                if i > 0usize {
                    out.write_str(", ")?;
                }
                write_val(&fields[i], names, out, budget - 1usize)?;
            }
            out.write_str("])")
        }
        Val::Arr(elems) => {
            out.write_char('[')?;
            for i in 0usize..elems.len()
                invariant i <= elems.len()
            {
                if i > 0usize {
                    out.write_str(", ")?;
                }
                write_val(&elems[i], names, out, budget - 1usize)?;
            }
            out.write_char(']')
        }
        Val::Tok(tok) => write_tok(tok.as_ref(), names, out, budget - 1usize),
    }
}

/// Writes an operand `Opnd<CoreDX>` within a block.
fn write_opnd<WOut: Write>(
    opnd: &Opnd<CoreDX>,
    bnames: Option<&BlockNames>,
    names: &CoreNames,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    match opnd {
        Opnd::Param(k) => write_param_name(*k, bnames, out),
        Opnd::Res(k) => write_res_name(*k, bnames, out),
        Opnd::Lit(v) => write_val(v, names, out, MAX_PRINT_NESTING_DEPTH),
    }
}

/// Writes a comma-separated list of operands.
fn write_opnd_list<WOut: Write>(
    args: &[Opnd<CoreDX>],
    bnames: Option<&BlockNames>,
    names: &CoreNames,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    for i in 0usize..args.len()
        invariant i <= args.len()
    {
        if i > 0usize {
            out.write_str(", ")?;
        }
        write_opnd(&args[i], bnames, names, out)?;
    }
    Result::Ok(())
}

/// Writes a `CoreExpr` specification formula in canonical round-trip syntax with bounded depth `budget`.
fn write_core_expr<WOut: Write>(
    expr: &CoreExpr,
    bnames: Option<&BlockNames>,
    names: &CoreNames,
    out: &mut WOut,
    budget: usize,
) -> Result<(), FmtError> with WOut::E
    decreases budget
{
    if budget == 0usize {
        return Result::Err(FmtError);
    }
    match expr {
        CoreExpr::Val(CoreOpnd::Param(k)) => write_param_name(*k, bnames, out),
        CoreExpr::Val(CoreOpnd::Res(k)) => write_res_name(*k, bnames, out),
        CoreExpr::Val(CoreOpnd::Lit(v)) => write_val(v, names, out, budget - 1usize),
        CoreExpr::Old(k) => {
            out.write_str("old(")?;
            write_param_name(*k, bnames, out)?;
            out.write_char(')')
        }
        CoreExpr::Result(k) => {
            out.write_str("result#")?;
            Display::fmt(k, out)
        }
        CoreExpr::Call(ext_ref, args) => {
            out.write_str("ext#")?;
            Display::fmt(&ext_ref.raw(), out)?;
            out.write_char('(')?;
            for i in 0usize..args.len()
                invariant i <= args.len()
            {
                if i > 0usize {
                    out.write_str(", ")?;
                }
                write_core_expr(&args[i], bnames, names, out, budget - 1usize)?;
            }
            out.write_char(')')
        }
        CoreExpr::Op(op, args) => {
            match *op {
                SpecOp::IntNeg => {
                    out.write_str("(-")?;
                    if args.len() >= 1usize {
                        write_core_expr(&args[0usize], bnames, names, out, budget - 1usize)?;
                    }
                    out.write_char(')')
                }
                SpecOp::Not => {
                    out.write_str("(!")?;
                    if args.len() >= 1usize {
                        write_core_expr(&args[0usize], bnames, names, out, budget - 1usize)?;
                    }
                    out.write_char(')')
                }
                SpecOp::IntAdd
                | SpecOp::IntSub
                | SpecOp::IntMul
                | SpecOp::IntTDiv
                | SpecOp::IntTMod
                | SpecOp::Eq
                | SpecOp::Ne
                | SpecOp::Lt
                | SpecOp::Le
                | SpecOp::And
                | SpecOp::Or
                | SpecOp::Implies
                | SpecOp::Iff => {
                    let sym = match *op {
                        SpecOp::IntAdd => " + ",
                        SpecOp::IntSub => " - ",
                        SpecOp::IntMul => " * ",
                        SpecOp::IntTDiv => " / ",
                        SpecOp::IntTMod => " % ",
                        SpecOp::Eq => " == ",
                        SpecOp::Ne => " != ",
                        SpecOp::Lt => " < ",
                        SpecOp::Le => " <= ",
                        SpecOp::And => " && ",
                        SpecOp::Or => " || ",
                        SpecOp::Implies => " ==> ",
                        _ => " <==> ",
                    };
                    out.write_char('(')?;
                    if args.len() >= 1usize {
                        write_core_expr(&args[0usize], bnames, names, out, budget - 1usize)?;
                    }
                    out.write_str(sym)?;
                    if args.len() >= 2usize {
                        write_core_expr(&args[1usize], bnames, names, out, budget - 1usize)?;
                    }
                    out.write_char(')')
                }
                SpecOp::IntEDiv | SpecOp::IntEMod | SpecOp::FreshTok => {
                    let fn_name = match *op {
                        SpecOp::IntEDiv => "div_euclid",
                        SpecOp::IntEMod => "rem_euclid",
                        _ => "fresh_tok",
                    };
                    out.write_str(fn_name)?;
                    out.write_char('(')?;
                    for i in 0usize..args.len()
                        invariant i <= args.len()
                    {
                        if i > 0usize {
                            out.write_str(", ")?;
                        }
                        write_core_expr(&args[i], bnames, names, out, budget - 1usize)?;
                    }
                    out.write_char(')')
                }
                SpecOp::WordOp(cop) => {
                    out.write_str("word.")?;
                    write_core_op_mnemonic(cop, out)?;
                    out.write_char('(')?;
                    for i in 0usize..args.len()
                        invariant i <= args.len()
                    {
                        if i > 0usize {
                            out.write_str(", ")?;
                        }
                        write_core_expr(&args[i], bnames, names, out, budget - 1usize)?;
                    }
                    out.write_char(')')
                }
            }
        }
    }
}

/// Writes one contract or loop-head clause line (`requires`, `ok_if`, `ensures`, `exits`, `frame`, `invariant`).
fn write_clause<WOut: Write>(
    kw: &str,
    cl: &Clause,
    bnames: Option<&BlockNames>,
    names: &CoreNames,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    out.write_str("    ")?;
    out.write_str(kw)?;
    out.write_char(' ')?;
    match cl.name {
        Option::Some(cname) => {
            match slice_lookup_clause(&names.clause_names, cname) {
                Option::Some(label) => out.write_str(label.as_str())?,
                Option::None => {
                    out.write_str("c#")?;
                    Display::fmt(&cname.raw(), out)?;
                }
            }
            out.write_str(": ")?;
        }
        Option::None => {}
    }
    write_core_expr(&cl.expr, bnames, names, out, MAX_PRINT_NESTING_DEPTH)?;
    out.write_char('\n')
}

/// Writes an outgoing control-flow edge `b<to>(<args..>)`.
fn write_edge<WOut: Write>(
    edge: &Edge<CoreDX>,
    bnames: Option<&BlockNames>,
    names: &CoreNames,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    out.write_char('b')?;
    Display::fmt(&edge.to, out)?;
    out.write_char('(')?;
    write_opnd_list(edge.args.as_slice(), bnames, names, out)?;
    out.write_char(')')
}

/// Writes an effect row suffix (`with ...`) if non-empty.
fn write_row_suffix<WOut: Write>(row: &Row, out: &mut WOut) -> Result<(), FmtError> with WOut::E {
    if row.is_pure() {
        return Result::Ok(());
    }
    out.write_str(" with ")?;
    let mut first = true;
    for i in 0usize..row.caps.len()
        invariant i <= row.caps.len()
    {
        if !first {
            out.write_str(" + ")?;
        }
        out.write_str("cap#")?;
        Display::fmt(&row.caps[i], out)?;
        first = false;
    }
    if row.has_div {
        if !first {
            out.write_str(" + ")?;
        }
        out.write_str("div")?;
        first = false;
    }
    if row.has_trap {
        if !first {
            out.write_str(" + ")?;
        }
        out.write_str("trap")?;
    }
    Result::Ok(())
}

/// Writes one `ExternSig` declaration line in `write_core_prog`.
fn write_extern_sig<WOut: Write>(
    eid: ExternId,
    sig: &ExternSig,
    names: &CoreNames,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    out.write_str("extern ")?;
    write_callee(Callee::Extern(eid), names, out)?;
    out.write_str("(arity=")?;
    Display::fmt(&sig.arity, out)?;
    out.write_str(", returns_token=")?;
    out.write_str(if sig.returns_token { "true" } else { "false" })?;
    out.write_str(", answer=")?;
    Display::fmt(&sig.answer.raw(), out)?;
    out.write_char(')')?;
    write_row_suffix(&sig.contract.rows, out)?;
    out.write_char('\n')?;

    for i in 0usize..sig.contract.pre.len()
        invariant i <= sig.contract.pre.len()
    {
        write_clause("requires", &sig.contract.pre[i], Option::None, names, out)?;
    }
    for i in 0usize..sig.contract.ok_if.len()
        invariant i <= sig.contract.ok_if.len()
    {
        write_clause("ok_if", &sig.contract.ok_if[i], Option::None, names, out)?;
    }
    for i in 0usize..sig.contract.post.len()
        invariant i <= sig.contract.post.len()
    {
        write_clause("ensures", &sig.contract.post[i], Option::None, names, out)?;
    }
    for i in 0usize..sig.contract.exits.len()
        invariant i <= sig.contract.exits.len()
    {
        write_clause("exits", &sig.contract.exits[i], Option::None, names, out)?;
    }
    Result::Ok(())
}

/// Writes one Core basic block (header, optional `cut`/clauses, straight-line body, and terminator).
fn write_core_block<WOut: Write>(
    f: &FunArena<CoreDX>,
    blk_id: u32,
    blk: &Block<CoreDX>,
    names: &CoreNames,
    opts: &PrintOpts,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E {
    let bnames = slice_lookup_u32(&names.blocks, blk_id);
    let spec: &FunSpec = &f.spec;
    out.write_char('b')?;
    Display::fmt(&blk_id, out)?;
    out.write_char('(')?;
    for p in 0usize..blk.params.len()
        invariant p <= blk.params.len()
    {
        if p > 0usize {
            out.write_str(", ")?;
        }
        write_param_name(u32::truncate(p), bnames, out)?;
    }
    out.write_str("):\n")?;

    match slice_lookup_u32(&spec.heads, blk_id) {
        Option::Some(head) => {
            out.write_str("    cut '")?;
            let mut wrote_cut = false;
            match bnames {
                Option::Some(bn) => match &bn.cut_label {
                    Option::Some(lbl) => {
                        if !lbl.is_empty() {
                            out.write_str(lbl.as_str())?;
                            wrote_cut = true;
                        }
                    }
                    Option::None => {}
                },
                Option::None => {}
            }
            if !wrote_cut {
                out.write_char('b')?;
                Display::fmt(&blk_id, out)?;
            }
            out.write_char('\n')?;

            for i in 0usize..head.framed.len()
                invariant i <= head.framed.len()
            {
                write_clause("frame", &head.framed[i], bnames, names, out)?;
            }
            for i in 0usize..head.inv.len()
                invariant i <= head.inv.len()
            {
                write_clause("invariant", &head.inv[i], bnames, names, out)?;
            }
            match &head.decreases {
                Option::Some(dec_expr) => {
                    out.write_str("    decreases ")?;
                    write_core_expr(dec_expr, bnames, names, out, MAX_PRINT_NESTING_DEPTH)?;
                    out.write_char('\n')?;
                }
                Option::None => {}
            }
        }
        Option::None => {}
    }

    let body = blk.body.as_slice();
    let mut res_off: u32 = 0u32;
    for at in 0usize..body.len()
        invariant at <= body.len()
    {
        let inst = &body[at].0;
        let res_tys = body[at].1.as_slice();
        out.write_str("    ")?;
        if res_tys.len() == 1usize {
            write_res_name(res_off, bnames, out)?;
            out.write_str(" = ")?;
        } else if res_tys.len() > 1usize {
            out.write_char('(')?;
            for ri in 0usize..res_tys.len()
                invariant ri <= res_tys.len()
            {
                if ri > 0usize {
                    out.write_str(", ")?;
                }
                write_res_name(res_off.wrapping_add(u32::truncate(ri)), bnames, out)?;
            }
            out.write_str(") = ")?;
        }

        match inst {
            Inst::Op(tagged, args) => {
                write_core_op_mnemonic(tagged.op, out)?;
                match tagged.op {
                    CoreOp::Make(ty, tag) => {
                        out.write_char(' ')?;
                        match slice_lookup_ty(&names.ty_names, ty) {
                            Option::Some(tname) => out.write_str(tname.as_str())?,
                            Option::None => {
                                out.write_char('t')?;
                                Display::fmt(&ty.index(), out)?;
                            }
                        }
                        out.write_char('#')?;
                        Display::fmt(&tag, out)?;
                        out.write_char('(')?;
                        write_opnd_list(args.as_slice(), bnames, names, out)?;
                        out.write_char(')')?;
                    }
                    CoreOp::Get(idx) | CoreOp::Take(idx) | CoreOp::SetField(idx) | CoreOp::ArrSplat(idx) => {
                        out.write_char('.')?;
                        Display::fmt(&idx, out)?;
                        if !args.is_empty() {
                            out.write_char(' ')?;
                            write_opnd_list(args.as_slice(), bnames, names, out)?;
                        }
                    }
                    CoreOp::Load(ty) | CoreOp::Store(ty) | CoreOp::PtrAdd(ty) | CoreOp::SliceOf(ty) => {
                        out.write_char('.')?;
                        Display::fmt(&ty.index(), out)?;
                        if !args.is_empty() {
                            out.write_char(' ')?;
                            write_opnd_list(args.as_slice(), bnames, names, out)?;
                        }
                    }
                    CoreOp::TokOp(TokPrim::Split(k))
                    | CoreOp::TokOp(TokPrim::Take(k))
                    | CoreOp::TokOp(TokPrim::PutElem(k)) => {
                        out.write_char('.')?;
                        Display::fmt(&k, out)?;
                        if !args.is_empty() {
                            out.write_char(' ')?;
                            write_opnd_list(args.as_slice(), bnames, names, out)?;
                        }
                    }
                    CoreOp::FnRef(fid) => {
                        out.write_char(' ')?;
                        write_callee(Callee::Direct(fid), names, out)?;
                    }
                    CoreOp::Ext(key) => {
                        out.write_char(' ')?;
                        match slice_lookup_ext_op(&names.ext_op_paths, key) {
                            Option::Some(path) => out.write_str(path.as_str())?,
                            Option::None => {
                                out.write_str("ext#")?;
                                Display::fmt(&key.raw(), out)?;
                            }
                        }
                        out.write_char('(')?;
                        write_opnd_list(args.as_slice(), bnames, names, out)?;
                        out.write_char(')')?;
                    }
                    _ => {
                        if !args.is_empty() {
                            out.write_char(' ')?;
                            write_opnd_list(args.as_slice(), bnames, names, out)?;
                        }
                    }
                }
                if CoreOp::may_trap(tagged.op) {
                    let site = match slice_site_of(&f.sites, Pt::new(blk_id, u32::truncate(at))) {
                        Option::Some(s) => s,
                        Option::None => 0u32,
                    };
                    out.write_str(" @")?;
                    Display::fmt(&site, out)?;
                }
            }
            Inst::Call(callee, args) => {
                out.write_str("call ")?;
                write_callee(*callee, names, out)?;
                out.write_char('(')?;
                write_opnd_list(args.as_slice(), bnames, names, out)?;
                out.write_char(')')?;
                if opts.show_hashes {
                    match *callee {
                        Callee::Direct(fid) => {
                            out.write_str(" // ")?;
                            write_hex12(fid.raw(), out)?;
                        }
                        Callee::Extern(eid) => {
                            out.write_str(" // ")?;
                            write_hex12(eid.raw(), out)?;
                        }
                    }
                }
            }
            Inst::CallInd(target, args) => {
                out.write_str("call_ind ")?;
                write_opnd(target, bnames, names, out)?;
                out.write_char('(')?;
                write_opnd_list(args.as_slice(), bnames, names, out)?;
                out.write_char(')')?;
            }
        }

        if opts.show_spans {
            match bnames {
                Option::Some(bn) => match slice_lookup_u32(&bn.inst_comments, u32::truncate(at)) {
                    Option::Some(cmt) => {
                        out.write_str(" // ")?;
                        out.write_str(cmt.as_str())?;
                    }
                    Option::None => {}
                },
                Option::None => {}
            }
        }
        out.write_char('\n')?;
        res_off = res_off.wrapping_add(u32::truncate(res_tys.len()));
    }

    // Terminator
    out.write_str("    ")?;
    match &blk.term {
        Term::Jump(e) => {
            out.write_str("jump ")?;
            write_edge(e, bnames, names, out)?;
            out.write_char('\n')?;
        }
        Term::Branch(cond, t_edge, f_edge) => {
            out.write_str("br ")?;
            write_opnd(cond, bnames, names, out)?;
            out.write_str(", ")?;
            write_edge(t_edge, bnames, names, out)?;
            out.write_str(", ")?;
            write_edge(f_edge, bnames, names, out)?;
            out.write_char('\n')?;
        }
        Term::Switch(scrut, cases, def) => {
            out.write_str("switch ")?;
            write_opnd(scrut, bnames, names, out)?;
            let cs = cases.as_slice();
            if cs.len() <= opts.inline_switch_limit {
                out.write_str(" { ")?;
                for ci in 0usize..cs.len()
                    invariant ci <= cs.len()
                {
                    Display::fmt(&cs[ci].0, out)?;
                    out.write_str(" => ")?;
                    write_edge(&cs[ci].1, bnames, names, out)?;
                    out.write_str(", ")?;
                }
                out.write_str("_ => ")?;
                write_edge(def, bnames, names, out)?;
                out.write_str(" }\n")?;
            } else {
                out.write_str(" {\n")?;
                for ci in 0usize..cs.len()
                    invariant ci <= cs.len()
                {
                    out.write_str("        ")?;
                    Display::fmt(&cs[ci].0, out)?;
                    out.write_str(" => ")?;
                    write_edge(&cs[ci].1, bnames, names, out)?;
                    out.write_str(",\n")?;
                }
                out.write_str("        _ => ")?;
                write_edge(def, bnames, names, out)?;
                out.write_str(",\n    }\n")?;
            }
        }
        Term::TailCall(callee, args) => {
            out.write_str("tailcall ")?;
            write_callee(*callee, names, out)?;
            out.write_char('(')?;
            write_opnd_list(args.as_slice(), bnames, names, out)?;
            out.write_char(')')?;
            if opts.show_hashes {
                match *callee {
                    Callee::Direct(fid) => {
                        out.write_str(" // ")?;
                        write_hex12(fid.raw(), out)?;
                    }
                    Callee::Extern(eid) => {
                        out.write_str(" // ")?;
                        write_hex12(eid.raw(), out)?;
                    }
                }
            }
            out.write_char('\n')?;
        }
        Term::Return(vals) => {
            out.write_str("return")?;
            if !vals.is_empty() {
                out.write_char(' ')?;
                write_opnd_list(vals.as_slice(), bnames, names, out)?;
            }
            out.write_char('\n')?;
        }
        Term::Trap(tc) => {
            out.write_str("trap ")?;
            write_trap_kind(tc.kind, out)?;
            out.write_str(" @")?;
            Display::fmt(&tc.site, out)?;
            out.write_char('\n')?;
        }
    }

    Result::Ok(())
}

/// Writes one function header, contract clauses, and all blocks (entry first, then ascending IDs).
fn write_core_fun_body<WOut: Write>(
    f: &FunArena<CoreDX>,
    fun_id_opt: Option<FunId>,
    names: &CoreNames,
    opts: &PrintOpts,
    out: &mut WOut,
) -> Result<(), FmtError> with WOut::E + Alloc {
    let entry_bnames = slice_lookup_u32(&names.blocks, f.entry);
    let spec: &FunSpec = &f.spec;
    match fun_id_opt {
        Option::Some(fid) => {
            out.write_str("fn ")?;
            write_callee(Callee::Direct(fid), names, out)?;
            out.write_char('(')?;
            for p in 0usize..(f.arity as usize)
                invariant p <= (f.arity as usize)
            {
                if p > 0usize {
                    out.write_str(", ")?;
                }
                write_param_name(u32::truncate(p), entry_bnames, out)?;
            }
            out.write_char(')')?;
            write_row_suffix(&spec.contract.rows, out)?;
            out.write_char('\n')?;
        }
        Option::None => match &names.fn_header {
            Option::Some(hdr) => {
                out.write_str(hdr.as_str())?;
                out.write_char('\n')?;
            }
            Option::None => {
                out.write_str("fn fn#0(")?;
                for p in 0usize..(f.arity as usize)
                    invariant p <= (f.arity as usize)
                {
                    if p > 0usize {
                        out.write_str(", ")?;
                    }
                    write_param_name(u32::truncate(p), entry_bnames, out)?;
                }
                out.write_char(')')?;
                write_row_suffix(&spec.contract.rows, out)?;
                out.write_char('\n')?;
            }
        },
    }

    for i in 0usize..spec.contract.pre.len()
        invariant i <= spec.contract.pre.len()
    {
        write_clause("requires", &spec.contract.pre[i], entry_bnames, names, out)?;
    }
    for i in 0usize..spec.contract.ok_if.len()
        invariant i <= spec.contract.ok_if.len()
    {
        write_clause("ok_if", &spec.contract.ok_if[i], entry_bnames, names, out)?;
    }
    for i in 0usize..spec.contract.post.len()
        invariant i <= spec.contract.post.len()
    {
        write_clause("ensures", &spec.contract.post[i], entry_bnames, names, out)?;
    }
    for i in 0usize..spec.contract.exits.len()
        invariant i <= spec.contract.exits.len()
    {
        write_clause("exits", &spec.contract.exits[i], entry_bnames, names, out)?;
    }

    // Entry block first.
    match slice_lookup_u32(&f.blocks, f.entry) {
        Option::Some(entry_blk) => {
            write_core_block(f, f.entry, entry_blk, names, opts, out)?;
        }
        Option::None => {}
    }

    // Remaining blocks in ascending u32 ID order.
    let blocks = f.blocks.as_slice();
    for i in 0usize..blocks.len()
        invariant i <= blocks.len()
    {
        if blocks[i].0 != f.entry {
            write_core_block(f, blocks[i].0, &blocks[i].1, names, opts, out)?;
        }
    }

    Result::Ok(())
}

// ---- Private Core Text Parser Helpers ---------------------------------------------------------------

/// Parses an unsigned decimal `u16` from `s` (rejecting empty or overflowing inputs).
fn parse_u16_dec(s: &str) -> Option<u16> {
    let bs = s.as_bytes();
    if bs.is_empty() {
        return Option::None;
    }
    let mut acc: u32 = 0u32;
    for i in 0usize..bs.len()
        invariant i <= bs.len()
    {
        let b = bs[i];
        if b < b'0' || b > b'9' {
            return Option::None;
        }
        acc = acc * 10u32 + ((b - b'0') as u32);
        if acc > (u16::MAX as u32) {
            return Option::None;
        }
    }
    Option::Some(u16::narrow(acc))
}

/// Parses an unsigned decimal `u32` from `s`.
fn parse_u32_dec(s: &str) -> Option<u32> {
    let bs = s.as_bytes();
    if bs.is_empty() {
        return Option::None;
    }
    let mut acc: u64 = 0u64;
    for i in 0usize..bs.len()
        invariant i <= bs.len()
    {
        let b = bs[i];
        if b < b'0' || b > b'9' {
            return Option::None;
        }
        acc = acc * 10u64 + ((b - b'0') as u64);
        if acc > (u32::MAX as u64) {
            return Option::None;
        }
    }
    Option::Some(u32::narrow(acc))
}

/// Parses an unsigned decimal `u64` from `s` with overflow checking.
fn parse_u64_dec(s: &str) -> Option<u64> {
    let bs = s.as_bytes();
    if bs.is_empty() {
        return Option::None;
    }
    let mut acc: u64 = 0u64;
    for i in 0usize..bs.len()
        invariant i <= bs.len()
    {
        let b = bs[i];
        if b < b'0' || b > b'9' {
            return Option::None;
        }
        let digit = (b - b'0') as u64;
        if acc > (u64::MAX / 10u64) {
            return Option::None;
        }
        let shifted = acc * 10u64;
        if shifted > (u64::MAX - digit) {
            return Option::None;
        }
        acc = shifted + digit;
    }
    Option::Some(acc)
}

/// Whether byte `b` is an ASCII identifier start (`A-Z`, `a-z`, `_`).
fn is_ident_start(b: u8) -> bool {
    (b >= b'a' && b <= b'z') || (b >= b'A' && b <= b'Z') || b == b'_'
}

/// Whether byte `b` is an ASCII identifier continuation (`A-Z`, `a-z`, `0-9`, `_`, `#`).
fn is_ident_cont(b: u8) -> bool {
    is_ident_start(b) || (b >= b'0' && b <= b'9') || b == b'#'
}

/// Byte cursor with 1-based `(line, col)` tracking for the Core text parser.
struct CoreCursor {
    src: &str,
    pos: usize,
    line: u32,
    col: u32,
}

impl CoreCursor {
    fn new(src: &str) -> CoreCursor {
        CoreCursor { src, pos: 0usize, line: 1u32, col: 1u32 }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    fn peek(&self) -> Option<u8> {
        let bs = self.src.as_bytes();
        if self.pos < bs.len() {
            Option::Some(bs[self.pos])
        } else {
            Option::None
        }
    }

    fn peek_at(&self, off: usize) -> Option<u8> {
        let bs = self.src.as_bytes();
        match self.pos.checked_add(off) {
            Option::Some(idx) => {
                if idx < bs.len() {
                    Option::Some(bs[idx])
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        }
    }

    fn bump(&mut self) -> Option<u8> {
        let bs = self.src.as_bytes();
        if self.pos < bs.len() {
            let b = bs[self.pos];
            self.pos += 1usize;
            if b == b'\n' {
                self.line = self.line.wrapping_add(1u32);
                self.col = 1u32;
            } else {
                self.col = self.col.wrapping_add(1u32);
            }
            Option::Some(b)
        } else {
            Option::None
        }
    }

    fn rest(&self) -> &str from *self {
        if self.pos <= self.src.len() && self.src.is_char_boundary(self.pos) {
            self.src.sub_slice(self.pos, self.src.len())
        } else {
            ""
        }
    }

    fn slice_range(&self, start: usize, end: usize) -> &str from *self {
        if start <= end
            && end <= self.src.len()
            && self.src.is_char_boundary(start)
            && self.src.is_char_boundary(end)
        {
            self.src.sub_slice(start, end)
        } else {
            ""
        }
    }

    fn err(&self, kind: TextErrKind, msg: &str) -> TextErr with Alloc {
        TextErr::new(kind, self.line, self.col, String::from_str(msg))
    }

    fn skip_hspaces(&mut self) {
        while let Option::Some(b) = self.peek()
            decreases self.src.len() - self.pos
        {
            if b == b' ' || b == b'\t' || b == b'\r' {
                let _ = self.bump();
            } else {
                break;
            }
        }
    }

    fn skip_line_comment(&mut self) {
        if self.peek() == Option::Some(b'/') && self.peek_at(1usize) == Option::Some(b'/') {
            while let Option::Some(b) = self.peek()
                decreases self.src.len() - self.pos
            {
                if b == b'\n' {
                    break;
                }
                let _ = self.bump();
            }
        }
    }

    fn skip_ws_and_comments(&mut self) {
        while !self.is_eof()
            decreases self.src.len() - self.pos
        {
            let before = self.pos;
            while let Option::Some(b) = self.peek()
                decreases self.src.len() - self.pos
            {
                if b == b' ' || b == b'\t' || b == b'\r' || b == b'\n' {
                    let _ = self.bump();
                } else {
                    break;
                }
            }
            self.skip_line_comment();
            if self.pos == before {
                break;
            }
        }
    }

    fn eat_byte(&mut self, expected: u8) -> bool {
        if self.peek() == Option::Some(expected) {
            let _ = self.bump();
            true
        } else {
            false
        }
    }

    fn eat_str(&mut self, lit: &str) -> bool {
        if self.rest().starts_with(lit) {
            for _ in 0usize..lit.len() {
                let _ = self.bump();
            }
            true
        } else {
            false
        }
    }

    fn starts_with_word(&self, word: &str) -> bool {
        let r = self.rest();
        if !r.starts_with(word) {
            return false;
        }
        let bs = r.as_bytes();
        if bs.len() == word.len() {
            true
        } else {
            !is_ident_cont(bs[word.len()])
        }
    }

    fn eat_word(&mut self, word: &str) -> bool {
        if self.starts_with_word(word) {
            for _ in 0usize..word.len() {
                let _ = self.bump();
            }
            true
        } else {
            false
        }
    }

    fn read_ident(&mut self) -> Option<&str> from *self {
        let start = self.pos;
        match self.peek() {
            Option::Some(b) => {
                if !is_ident_start(b) {
                    return Option::None;
                }
            }
            Option::None => return Option::None,
        }
        while let Option::Some(b) = self.peek()
            decreases self.src.len() - self.pos
        {
            if is_ident_cont(b) {
                let _ = self.bump();
            } else {
                break;
            }
        }
        Option::Some(self.slice_range(start, self.pos))
    }

    fn read_mnemonic(&mut self) -> Option<&str> from *self {
        let start = self.pos;
        match self.peek() {
            Option::Some(b) => {
                if !is_ident_start(b) {
                    return Option::None;
                }
            }
            Option::None => return Option::None,
        }
        while let Option::Some(b) = self.peek()
            decreases self.src.len() - self.pos
        {
            if is_ident_cont(b) || b == b'.' {
                let _ = self.bump();
            } else {
                break;
            }
        }
        Option::Some(self.slice_range(start, self.pos))
    }

    /// Reads a path token (including `::`, `<T as Tr>::m`, `#N`) up to `(`, `,`, `)`, `{`, `}`, `@`, or whitespace.
    fn read_path(&mut self) -> Option<&str> from *self {
        let start = self.pos;
        let mut angle_depth: u32 = 0u32;
        while let Option::Some(b) = self.peek()
            decreases self.src.len() - self.pos
        {
            if b == b'<' {
                angle_depth = angle_depth.wrapping_add(1u32);
                let _ = self.bump();
            } else if b == b'>' && angle_depth > 0u32 {
                angle_depth -= 1u32;
                let _ = self.bump();
            } else if angle_depth > 0u32 {
                if b == b'\n' {
                    break;
                }
                let _ = self.bump();
            } else if b == b'('
                || b == b')'
                || b == b','
                || b == b'{'
                || b == b'}'
                || b == b'@'
                || b == b' '
                || b == b'\t'
                || b == b'\r'
                || b == b'\n'
            {
                break;
            } else {
                let _ = self.bump();
            }
        }
        if self.pos == start {
            Option::None
        } else {
            Option::Some(self.slice_range(start, self.pos))
        }
    }

    fn read_digits(&mut self) -> Option<&str> from *self {
        let start = self.pos;
        while let Option::Some(b) = self.peek()
            decreases self.src.len() - self.pos
        {
            if b >= b'0' && b <= b'9' {
                let _ = self.bump();
            } else {
                break;
            }
        }
        if self.pos == start {
            Option::None
        } else {
            Option::Some(self.slice_range(start, self.pos))
        }
    }

    fn read_to_eol(&mut self) -> &str from *self {
        let start = self.pos;
        let mut end = start;
        while let Option::Some(b) = self.peek()
            decreases self.src.len() - self.pos
        {
            if b == b'\n' {
                let _ = self.bump();
                break;
            }
            if b == b'/' && self.peek_at(1usize) == Option::Some(b'/') {
                self.skip_line_comment();
                if self.peek() == Option::Some(b'\n') {
                    let _ = self.bump();
                }
                break;
            }
            let _ = self.bump();
            end = self.pos;
        }
        self.slice_range(start, end).trim_ascii()
    }
}

/// Checks whether `Tree<u32, V>` has strictly ascending keys.
fn text_tree_sorted_u32<V>(t: &Tree<u32, V>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(t.view())
{
    let entries = t.as_slice();
    if entries.len() <= 1usize {
        return true;
    }
    for i in 1usize..entries.len()
        invariant forall a in 0usize..i, b in (a + 1usize)..i { entries[a].0 < entries[b].0 }
    {
        if !(entries[i - 1usize].0 < entries[i].0) {
            return false;
        }
    }
    true
}

/// Parses the mandatory leading `dialect core` header line.
fn parse_dialect_header(cur: &mut CoreCursor) -> Result<(), TextErr> with Alloc {
    cur.skip_ws_and_comments();
    if !cur.eat_word("dialect") {
        return Result::Err(cur.err(TextErrKind::UnknownDialect, "expected `dialect core` header"));
    }
    cur.skip_hspaces();
    let Option::Some(dname) = cur.read_ident() else {
        return Result::Err(cur.err(TextErrKind::UnknownDialect, "expected dialect name after `dialect`"));
    };
    if dname != "core" {
        return Result::Err(cur.err(TextErrKind::UnknownDialect, "expected `dialect core`"));
    }
    cur.skip_hspaces();
    cur.skip_line_comment();
    if cur.peek() == Option::Some(b'\n') {
        let _ = cur.bump();
    }
    Result::Ok(())
}

/// Reverse-resolves a function path in `names.fun_paths` or `fn#<raw>`.
fn resolve_fun_path(path: &str, names: &CoreNames) -> Option<FunId> {
    if let Option::Some(rest) = path.strip_prefix("fn#") {
        return match parse_u64_dec(rest) {
            Option::Some(raw) => Option::Some(FunId::from_raw(raw)),
            Option::None => Option::None,
        };
    }
    let entries = names.fun_paths.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].1.as_str() == path {
            return Option::Some(entries[i].0);
        }
    }
    Option::None
}

/// Reverse-resolves an extern path in `names.extern_paths` or `extern#<raw>`.
fn resolve_extern_path(path: &str, names: &CoreNames) -> Option<ExternId> {
    if let Option::Some(rest) = path.strip_prefix("extern#") {
        return match parse_u64_dec(rest) {
            Option::Some(raw) => Option::Some(ExternId::from_raw(raw)),
            Option::None => Option::None,
        };
    }
    let entries = names.extern_paths.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].1.as_str() == path {
            return Option::Some(entries[i].0);
        }
    }
    Option::None
}

/// Reverse-resolves a `Callee` (trying internal `fun_paths`, then `extern_paths`).
fn resolve_callee_path(path: &str, names: &CoreNames) -> Option<Callee> {
    match resolve_fun_path(path, names) {
        Option::Some(fid) => Option::Some(Callee::Direct(fid)),
        Option::None => match resolve_extern_path(path, names) {
            Option::Some(eid) => Option::Some(Callee::Extern(eid)),
            Option::None => Option::None,
        },
    }
}

/// Reverse-resolves an extension operation path in `names.ext_op_paths` or `ext#<raw>`.
fn resolve_ext_op_path(path: &str, names: &CoreNames) -> Option<OpKey> {
    if let Option::Some(rest) = path.strip_prefix("ext#") {
        return match parse_u64_dec(rest) {
            Option::Some(raw) => Option::Some(OpKey::from_raw(raw)),
            Option::None => Option::None,
        };
    }
    let entries = names.ext_op_paths.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].1.as_str() == path {
            return Option::Some(entries[i].0);
        }
    }
    Option::None
}

/// Reverse-resolves a type index from `t<u32>`, bare `<u32>`, or `names.ty_names`.
fn resolve_ty_name(tok: &str, names: &CoreNames) -> Option<TyIx> {
    if let Option::Some(rest) = tok.strip_prefix("t") {
        if let Option::Some(idx) = parse_u32_dec(rest) {
            return Option::Some(TyIx::new(idx));
        }
    }
    if let Option::Some(idx) = parse_u32_dec(tok) {
        return Option::Some(TyIx::new(idx));
    }
    let entries = names.ty_names.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].1.as_str() == tok {
            return Option::Some(entries[i].0);
        }
    }
    Option::None
}

/// Reverse-resolves a clause label from `c#<u64>` or `names.clause_names`.
fn resolve_clause_name(label: &str, names: &CoreNames) -> ClauseName {
    if let Option::Some(rest) = label.strip_prefix("c#") {
        if let Option::Some(raw) = parse_u64_dec(rest) {
            return ClauseName::from_raw(raw);
        }
    }
    let entries = names.clause_names.as_slice();
    for i in 0usize..entries.len()
        invariant i <= entries.len()
    {
        if entries[i].1.as_str() == label {
            return entries[i].0;
        }
    }
    // Deterministic FNV-1a 64-bit hash fallback for labels not pre-registered in `clause_names`.
    let bs = label.as_bytes();
    let mut h: u64 = 0xcbf29ce484222325u64;
    for i in 0usize..bs.len()
        invariant i <= bs.len()
    {
        h = (h ^ (bs[i] as u64)).wrapping_mul(0x100000001b3u64);
    }
    ClauseName::from_raw(h)
}

/// Parses an effect row (`cap#N`, `div`, `trap` separated by `+`).
fn parse_row_str(row_text: &str) -> Result<Row, TextErr> with Alloc {
    let mut row = Row::pure();
    let trimmed = row_text.trim_ascii();
    if trimmed.is_empty() || trimmed == "()" {
        return Result::Ok(row);
    }
    let mut c = CoreCursor::new(trimmed);
    while !c.is_eof()
        decreases c.src.len() - c.pos
    {
        c.skip_hspaces();
        if c.is_eof() {
            break;
        }
        let Option::Some(tok) = c.read_ident() else {
            return Result::Err(c.err(TextErrKind::MalformedClause, "expected effect name in `with` row"));
        };
        if tok == "div" {
            row.has_div = true;
        } else if tok == "trap" {
            row.has_trap = true;
        } else if let Option::Some(rest) = tok.strip_prefix("cap#") {
            let Option::Some(cap_id) = parse_u64_dec(rest) else {
                return Result::Err(c.err(TextErrKind::MalformedClause, "invalid capability ID in `with` row"));
            };
            row.caps.push(cap_id);
        } else {
            // Hash named effect identifier deterministically into `caps`.
            row.caps.push(resolve_clause_name(tok, &CoreNames::empty()).raw());
        }
        c.skip_hspaces();
        if !c.is_eof() && !c.eat_byte(b'+') {
            return Result::Err(c.err(TextErrKind::MalformedClause, "expected `+` between effect row entries"));
        }
    }
    Result::Ok(row)
}

/// Parses an inline `Val` literal from `cur`.
fn parse_val_lit(cur: &mut CoreCursor, names: &CoreNames) -> Result<Val, TextErr> with Alloc + div {
    cur.skip_hspaces();
    if cur.eat_str("()") {
        return Result::Ok(Val::Unit);
    }
    if cur.eat_word("true") {
        return Result::Ok(Val::Bool(true));
    }
    if cur.eat_word("false") {
        return Result::Ok(Val::Bool(false));
    }
    if cur.eat_str("ptr(") {
        cur.skip_hspaces();
        let Option::Some(digs) = cur.read_digits() else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected address in `ptr(..)`"));
        };
        let Option::Some(addr) = parse_u64_dec(digs) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "address overflow in `ptr(..)`"));
        };
        cur.skip_hspaces();
        if !cur.eat_byte(b')') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `)` closing `ptr(..)`"));
        }
        return Result::Ok(Val::Ptr(addr));
    }
    if cur.eat_str("fn(") {
        cur.skip_hspaces();
        let Option::Some(path) = cur.read_path() else {
            return Result::Err(cur.err(TextErrKind::UnknownPath, "expected function path in `fn(..)`"));
        };
        let Option::Some(fid) = resolve_fun_path(path, names) else {
            return Result::Err(cur.err(TextErrKind::UnknownPath, "unresolved function path in `fn(..)`"));
        };
        cur.skip_hspaces();
        if !cur.eat_byte(b')') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `)` closing `fn(..)`"));
        }
        return Result::Ok(Val::Fn(fid));
    }
    if cur.eat_str("agg(") {
        cur.skip_hspaces();
        let Option::Some(digs) = cur.read_digits() else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected discriminant tag in `agg(..)`"));
        };
        let Option::Some(tag) = parse_u64_dec(digs) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "discriminant overflow in `agg(..)`"));
        };
        cur.skip_hspaces();
        if !cur.eat_byte(b',') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` in `agg(..)`"));
        }
        cur.skip_hspaces();
        if !cur.eat_byte(b'[') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `[` in `agg(..)`"));
        }
        let mut fields: Vec<Val> = Vec::new();
        cur.skip_hspaces();
        if !cur.eat_byte(b']') {
            loop {
                let v = parse_val_lit(cur, names)?;
                fields.push(v);
                cur.skip_hspaces();
                if cur.eat_byte(b']') {
                    break;
                }
                if !cur.eat_byte(b',') {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` or `]` in `agg`"));
                }
            }
        }
        cur.skip_hspaces();
        if !cur.eat_byte(b')') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `)` closing `agg(..)`"));
        }
        return Result::Ok(Val::Agg(tag, fields));
    }
    if cur.eat_byte(b'[') {
        let mut elems: Vec<Val> = Vec::new();
        cur.skip_hspaces();
        if !cur.eat_byte(b']') {
            loop {
                let v = parse_val_lit(cur, names)?;
                elems.push(v);
                cur.skip_hspaces();
                if cur.eat_byte(b']') {
                    break;
                }
                if !cur.eat_byte(b',') {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` or `]` in array literal"));
                }
            }
        }
        return Result::Ok(Val::Arr(elems));
    }
    if cur.eat_str("tok.empty") {
        return Result::Ok(Val::Tok(Box::new(Tok::Empty)));
    }
    if let Option::Some(digs) = cur.read_digits() {
        let Option::Some(n) = parse_u64_dec(digs) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "integer literal overflow"));
        };
        let w = if cur.eat_str("u8") {
            W::W8
        } else if cur.eat_str("u16") {
            W::W16
        } else if cur.eat_str("u32") {
            W::W32
        } else if cur.eat_str("u64") {
            W::W64
        } else {
            W::W64
        };
        return Result::Ok(Val::Word(w, n));
    }
    Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid literal value"))
}

/// Resolves an operand identifier against block `param_names` / `result_names` or canonical `p<k>` / `r<k>`.
fn resolve_opnd_ident(
    ident: &str,
    param_names: &[String],
    result_names: &[String],
) -> Option<Opnd<CoreDX>> {
    for i in 0usize..param_names.len()
        invariant i <= param_names.len()
    {
        if param_names[i].as_str() == ident {
            return Option::Some(Opnd::Param(u32::truncate(i)));
        }
    }
    for i in 0usize..result_names.len()
        invariant i <= result_names.len()
    {
        if result_names[i].as_str() == ident {
            return Option::Some(Opnd::Res(u32::truncate(i)));
        }
    }
    if let Option::Some(rest) = ident.strip_prefix("p") {
        if let Option::Some(k) = parse_u32_dec(rest) {
            return Option::Some(Opnd::Param(k));
        }
    }
    if let Option::Some(rest) = ident.strip_prefix("r") {
        if let Option::Some(k) = parse_u32_dec(rest) {
            return Option::Some(Opnd::Res(k));
        }
    }
    Option::None
}

/// Parses one `Opnd<CoreDX>` (literal or declared parameter/result identifier).
fn parse_opnd(
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<Opnd<CoreDX>, TextErr> with Alloc + div {
    cur.skip_hspaces();
    match cur.peek() {
        Option::Some(b) => {
            if (b >= b'0' && b <= b'9') || b == b'(' || b == b'[' {
                let v = parse_val_lit(cur, names)?;
                return Result::Ok(Opnd::Lit(v));
            }
        }
        Option::None => {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected operand"));
        }
    }
    if cur.starts_with_word("true")
        || cur.starts_with_word("false")
        || cur.rest().starts_with("ptr(")
        || cur.rest().starts_with("fn(")
        || cur.rest().starts_with("agg(")
        || cur.rest().starts_with("tok.empty")
    {
        let v = parse_val_lit(cur, names)?;
        return Result::Ok(Opnd::Lit(v));
    }
    let Option::Some(ident) = cur.read_ident() else {
        return Result::Err(cur.err(TextErrKind::UnknownOperand, "expected operand identifier or literal"));
    };
    match resolve_opnd_ident(ident, param_names, result_names) {
        Option::Some(opnd) => Result::Ok(opnd),
        Option::None => Result::Err(cur.err(TextErrKind::UnknownOperand, "undeclared operand identifier")),
    }
}

/// Parses a parenthesized comma-separated operand list `(a, b, ...)`.
fn parse_paren_opnds(
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<Vec<Opnd<CoreDX>>, TextErr> with Alloc + div {
    cur.skip_hspaces();
    if !cur.eat_byte(b'(') {
        return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `(` before operand list"));
    }
    let mut args: Vec<Opnd<CoreDX>> = Vec::new();
    cur.skip_hspaces();
    if cur.eat_byte(b')') {
        return Result::Ok(args);
    }
    loop {
        let arg = parse_opnd(cur, param_names, result_names, names)?;
        args.push(arg);
        cur.skip_hspaces();
        if cur.eat_byte(b')') {
            break;
        }
        if !cur.eat_byte(b',') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` or `)` in operand list"));
        }
    }
    Result::Ok(args)
}

/// Parses a bare comma-separated operand list on the current line (stopping before `@`, `//`, `\n`, EOF).
fn parse_line_opnds(
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<Vec<Opnd<CoreDX>>, TextErr> with Alloc + div {
    let mut args: Vec<Opnd<CoreDX>> = Vec::new();
    cur.skip_hspaces();
    match cur.peek() {
        Option::None | Option::Some(b'\n') | Option::Some(b'@') => return Result::Ok(args),
        Option::Some(b'/') => {
            if cur.peek_at(1usize) == Option::Some(b'/') {
                return Result::Ok(args);
            }
        }
        _ => {}
    }
    loop {
        let arg = parse_opnd(cur, param_names, result_names, names)?;
        args.push(arg);
        cur.skip_hspaces();
        if !cur.eat_byte(b',') {
            break;
        }
    }
    Result::Ok(args)
}

/// Parses a width suffix `"8"`, `"16"`, `"32"`, or `"64"`.
fn parse_width_str(s: &str) -> Option<W> {
    if s == "8" {
        Option::Some(W::W8)
    } else if s == "16" {
        Option::Some(W::W16)
    } else if s == "32" {
        Option::Some(W::W32)
    } else if s == "64" {
        Option::Some(W::W64)
    } else {
        Option::None
    }
}

/// Parses a `<sg><width>` pair (`u8`, `i32`, `u64`, etc.).
fn parse_sg_width(s: &str) -> Option<(Sg, W)> {
    let bs = s.as_bytes();
    if bs.len() < 2usize {
        return Option::None;
    }
    let sg = if bs[0usize] == b'u' {
        Sg::U
    } else if bs[0usize] == b'i' {
        Sg::S
    } else {
        return Option::None;
    };
    let w_str = s.sub_slice(1usize, s.len());
    match parse_width_str(w_str) {
        Option::Some(w) => Option::Some((sg, w)),
        Option::None => Option::None,
    }
}

/// Parses a binary arithmetic/bitwise stem (`"add"` .. `"shr"`).
fn parse_bin_stem(s: &str) -> Option<Bin> {
    if s == "add" {
        Option::Some(Bin::Add)
    } else if s == "sub" {
        Option::Some(Bin::Sub)
    } else if s == "mul" {
        Option::Some(Bin::Mul)
    } else if s == "div" {
        Option::Some(Bin::Div)
    } else if s == "rem" {
        Option::Some(Bin::Rem)
    } else if s == "and" {
        Option::Some(Bin::And)
    } else if s == "or" {
        Option::Some(Bin::Or)
    } else if s == "xor" {
        Option::Some(Bin::Xor)
    } else if s == "shl" {
        Option::Some(Bin::Shl)
    } else if s == "shr" {
        Option::Some(Bin::Shr)
    } else {
        Option::None
    }
}

/// Parses a prefixed word/conversion/comparison mnemonic (`u64.add_chk`, `w64.add`, `w32.trunc_w64`, ..).
fn parse_prefixed_core_op(mn: &str) -> Option<CoreOp> {
    let Option::Some(dot) = mn.find_byte(b'.') else {
        return Option::None;
    };
    if dot < 2usize || dot + 1usize >= mn.len() {
        return Option::None;
    }
    let prefix = mn.sub_slice(0usize, dot);
    let suffix = mn.sub_slice(dot + 1usize, mn.len());
    let p0 = prefix.as_bytes()[0usize];
    let w_str = prefix.sub_slice(1usize, prefix.len());
    let Option::Some(w) = parse_width_str(w_str) else {
        return Option::None;
    };

    if p0 == b'w' {
        if suffix == "not" {
            return Option::Some(CoreOp::Not(w));
        }
        if suffix == "eq" {
            return Option::Some(CoreOp::Cmp(CmpRel::Eq, Sg::U, w));
        }
        if suffix == "ne" {
            return Option::Some(CoreOp::Cmp(CmpRel::Ne, Sg::U, w));
        }
        if let Option::Some(from_w_str) = suffix.strip_prefix("trunc_w") {
            let Option::Some(w_from) = parse_width_str(from_w_str) else {
                return Option::None;
            };
            return Option::Some(CoreOp::Trunc(w_from, w, PrimKey::Trunc(w_from, w)));
        }
        if let Option::Some(bin) = parse_bin_stem(suffix) {
            if !bin.is_signed_sensitive() {
                let pk = match bin {
                    Bin::And | Bin::Or | Bin::Xor => PrimKey::Bitwise(bin, w),
                    _ => PrimKey::ArithWrap(bin, Sg::U, w),
                };
                return Option::Some(CoreOp::Wrap(bin, w, pk));
            }
        }
        return Option::None;
    }

    let sg = if p0 == b'u' {
        Sg::U
    } else if p0 == b'i' {
        Sg::S
    } else {
        return Option::None;
    };

    if let Option::Some(stem) = suffix.strip_suffix("_chk") {
        let Option::Some(bin) = parse_bin_stem(stem) else {
            return Option::None;
        };
        return Option::Some(CoreOp::Chk(bin, sg, w));
    }
    if suffix == "lt" {
        return Option::Some(CoreOp::Cmp(CmpRel::Lt, sg, w));
    }
    if suffix == "le" {
        return Option::Some(CoreOp::Cmp(CmpRel::Le, sg, w));
    }
    if let Option::Some(from_spec) = suffix.strip_prefix("widen_") {
        let Option::Some((sg_from, w_from)) = parse_sg_width(from_spec) else {
            return Option::None;
        };
        if sg_from != sg {
            return Option::None;
        }
        return Option::Some(CoreOp::Widen(sg, w_from, w));
    }
    if let Option::Some(from_spec) = suffix.strip_prefix("narrow_chk_") {
        let Option::Some((sg_from, w_from)) = parse_sg_width(from_spec) else {
            return Option::None;
        };
        return Option::Some(CoreOp::Narrow(sg_from, w_from, sg, w));
    }
    if let Option::Some(bin) = parse_bin_stem(suffix) {
        if bin.is_signed_sensitive() {
            return Option::Some(CoreOp::Wrap(bin, w, PrimKey::ArithWrap(bin, sg, w)));
        }
    }
    Option::None
}

/// Derives the canonical `SurfTag` corresponding to a parsed `CoreOp`.
fn canonical_surf_tag(op: CoreOp) -> SurfTag {
    match op {
        CoreOp::Chk(bin, sg, _) => SurfTag::OpArith(bin, sg),
        CoreOp::Wrap(bin, _, pk) => match bin {
            Bin::And | Bin::Or | Bin::Xor => SurfTag::OpBitwise(bin),
            _ => SurfTag::MethodWrap(bin, if pk.is_signed() { Sg::S } else { Sg::U }),
        },
        CoreOp::Cmp(rel, sg, _) => SurfTag::OpCmp(rel, sg),
        CoreOp::Widen(sg, _, w_to) => SurfTag::CastAs(sg, w_to),
        CoreOp::Trunc(_, w_to, _) => SurfTag::MethodTrunc(w_to),
        CoreOp::Narrow(sg_f, _, sg_t, w_to) => SurfTag::MethodNarrow(sg_f, sg_t, w_to),
        CoreOp::Not(_) => SurfTag::OpBitNot,
        CoreOp::BNot => SurfTag::OpBoolNot,
        CoreOp::Select => SurfTag::CondSelect,
        CoreOp::Make(_, _) => SurfTag::AggMake,
        CoreOp::Get(_) => SurfTag::AggGet,
        CoreOp::Take(_) => SurfTag::AggTake,
        CoreOp::Tag => SurfTag::AggTag,
        CoreOp::SetField(_) => SurfTag::AggSetField,
        CoreOp::ArrSplat(_) => SurfTag::ArrSplat,
        CoreOp::Index => SurfTag::SubscriptIdx,
        CoreOp::Update => SurfTag::SubscriptUpd,
        CoreOp::IndexU(_) => SurfTag::MethodGetUnchecked,
        CoreOp::UpdateU(_) => SurfTag::MethodSetUnchecked,
        CoreOp::Len => SurfTag::MethodLen,
        CoreOp::SubSlice => SurfTag::RangeSubSlice,
        CoreOp::Load(_) => SurfTag::PtrLoad,
        CoreOp::Store(_) => SurfTag::PtrStore,
        CoreOp::PtrAdd(_) => SurfTag::PtrOffset,
        CoreOp::TokOp(tp) => SurfTag::TokManip(tp),
        CoreOp::SliceOf(_) => SurfTag::TokSliceOf,
        CoreOp::FnRef(_) => SurfTag::FnVal,
        CoreOp::Ext(key) => SurfTag::ExtCall(key),
    }
}

/// Expected fixed operand count for `op`, or `Option::None` for variadic ops (`Make`, `Ext`).
fn expected_core_op_arity(op: CoreOp) -> Option<usize> {
    match op {
        CoreOp::FnRef(_) => Option::Some(0usize),
        CoreOp::Widen(_, _, _)
        | CoreOp::Trunc(_, _, _)
        | CoreOp::Narrow(_, _, _, _)
        | CoreOp::Not(_)
        | CoreOp::BNot
        | CoreOp::Get(_)
        | CoreOp::Take(_)
        | CoreOp::Tag
        | CoreOp::ArrSplat(_)
        | CoreOp::Len
        | CoreOp::SliceOf(_)
        | CoreOp::TokOp(TokPrim::Split(_))
        | CoreOp::TokOp(TokPrim::Take(_))
        | CoreOp::TokOp(TokPrim::Freeze)
        | CoreOp::TokOp(TokPrim::Thaw) => Option::Some(1usize),
        CoreOp::Wrap(_, _, _)
        | CoreOp::Chk(_, _, _)
        | CoreOp::Cmp(_, _, _)
        | CoreOp::SetField(_)
        | CoreOp::Index
        | CoreOp::IndexU(_)
        | CoreOp::Load(_)
        | CoreOp::PtrAdd(_)
        | CoreOp::TokOp(TokPrim::Join)
        | CoreOp::TokOp(TokPrim::PutElem(_)) => Option::Some(2usize),
        CoreOp::Select
        | CoreOp::Update
        | CoreOp::UpdateU(_)
        | CoreOp::SubSlice
        | CoreOp::Store(_) => Option::Some(3usize),
        CoreOp::Make(_, _) | CoreOp::Ext(_) => Option::None,
    }
}

/// Parses one `CoreExpr` inside a contract or loop-head clause.
fn parse_core_expr(
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<CoreExpr, TextErr> with Alloc + div {
    cur.skip_hspaces();
    if cur.eat_byte(b'(') {
        cur.skip_hspaces();
        if cur.eat_byte(b')') {
            return Result::Ok(CoreExpr::Val(CoreOpnd::Lit(Val::Unit)));
        }
        if cur.eat_byte(b'!') {
            let inner = parse_core_expr(cur, param_names, result_names, names)?;
            cur.skip_hspaces();
            if !cur.eat_byte(b')') {
                return Result::Err(cur.err(TextErrKind::MalformedClause, "expected `)` after `!expr`"));
            }
            return Result::Ok(CoreExpr::Op(SpecOp::Not, Vec::from([inner])));
        }
        if cur.eat_byte(b'-') {
            let inner = parse_core_expr(cur, param_names, result_names, names)?;
            cur.skip_hspaces();
            if !cur.eat_byte(b')') {
                return Result::Err(cur.err(TextErrKind::MalformedClause, "expected `)` after `-expr`"));
            }
            return Result::Ok(CoreExpr::Op(SpecOp::IntNeg, Vec::from([inner])));
        }
        let lhs = parse_core_expr(cur, param_names, result_names, names)?;
        cur.skip_hspaces();
        if cur.eat_byte(b')') {
            return Result::Ok(lhs);
        }
        let op = if cur.eat_str("<==>") {
            SpecOp::Iff
        } else if cur.eat_str("==>") {
            SpecOp::Implies
        } else if cur.eat_str("&&") {
            SpecOp::And
        } else if cur.eat_str("||") {
            SpecOp::Or
        } else if cur.eat_str("==") {
            SpecOp::Eq
        } else if cur.eat_str("!=") {
            SpecOp::Ne
        } else if cur.eat_str("<=") {
            SpecOp::Le
        } else if cur.eat_byte(b'<') {
            SpecOp::Lt
        } else if cur.eat_byte(b'+') {
            SpecOp::IntAdd
        } else if cur.eat_byte(b'-') {
            SpecOp::IntSub
        } else if cur.eat_byte(b'*') {
            SpecOp::IntMul
        } else if cur.eat_byte(b'/') {
            SpecOp::IntTDiv
        } else if cur.eat_byte(b'%') {
            SpecOp::IntTMod
        } else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected binary operator in clause expression"));
        };
        let rhs = parse_core_expr(cur, param_names, result_names, names)?;
        cur.skip_hspaces();
        if !cur.eat_byte(b')') {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected `)` closing binary clause expression"));
        }
        return Result::Ok(CoreExpr::Op(op, Vec::from([lhs, rhs])));
    }

    if cur.eat_str("old(") {
        cur.skip_hspaces();
        let Option::Some(ident) = cur.read_ident() else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected parameter name in `old(..)`"));
        };
        let Option::Some(Opnd::Param(k)) = resolve_opnd_ident(ident, param_names, result_names) else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "unknown parameter in `old(..)`"));
        };
        cur.skip_hspaces();
        if !cur.eat_byte(b')') {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected `)` closing `old(..)`"));
        }
        return Result::Ok(CoreExpr::Old(k));
    }

    if cur.eat_str("result#") {
        let Option::Some(digs) = cur.read_digits() else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected index after `result#`"));
        };
        let Option::Some(k) = parse_u32_dec(digs) else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "invalid index after `result#`"));
        };
        return Result::Ok(CoreExpr::Result(k));
    }

    if cur.eat_str("ext#") {
        let Option::Some(digs) = cur.read_digits() else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected digest after `ext#`"));
        };
        let Option::Some(raw) = parse_u64_dec(digs) else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "invalid digest after `ext#`"));
        };
        let args = parse_expr_arg_list(cur, param_names, result_names, names)?;
        return Result::Ok(CoreExpr::Call(ExtRef::from_raw(raw), args));
    }

    if cur.eat_str("word.") {
        let Option::Some(mn) = cur.read_mnemonic() else {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected mnemonic after `word.`"));
        };
        let Option::Some(cop) = parse_prefixed_core_op(mn) else {
            return Result::Err(cur.err(TextErrKind::UnknownMnemonic, "unknown word op in clause"));
        };
        let args = parse_expr_arg_list(cur, param_names, result_names, names)?;
        return Result::Ok(CoreExpr::Op(SpecOp::WordOp(cop), args));
    }

    if cur.eat_word("div_euclid") {
        let args = parse_expr_arg_list(cur, param_names, result_names, names)?;
        return Result::Ok(CoreExpr::Op(SpecOp::IntEDiv, args));
    }
    if cur.eat_word("rem_euclid") {
        let args = parse_expr_arg_list(cur, param_names, result_names, names)?;
        return Result::Ok(CoreExpr::Op(SpecOp::IntEMod, args));
    }
    if cur.eat_word("fresh_tok") {
        let args = parse_expr_arg_list(cur, param_names, result_names, names)?;
        return Result::Ok(CoreExpr::Op(SpecOp::FreshTok, args));
    }

    // Fallback: parse an operand (Param, Res, or Lit).
    let opnd = parse_opnd(cur, param_names, result_names, names)?;
    match opnd {
        Opnd::Param(k) => Result::Ok(CoreExpr::Val(CoreOpnd::Param(k))),
        Opnd::Res(k) => Result::Ok(CoreExpr::Val(CoreOpnd::Res(k))),
        Opnd::Lit(v) => Result::Ok(CoreExpr::Val(CoreOpnd::Lit(v))),
    }
}

/// Parses a parenthesized list of `CoreExpr` arguments `(e0, e1, ...)`.
fn parse_expr_arg_list(
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<Vec<CoreExpr>, TextErr> with Alloc + div {
    cur.skip_hspaces();
    if !cur.eat_byte(b'(') {
        return Result::Err(cur.err(TextErrKind::MalformedClause, "expected `(` before clause call args"));
    }
    let mut args: Vec<CoreExpr> = Vec::new();
    cur.skip_hspaces();
    if cur.eat_byte(b')') {
        return Result::Ok(args);
    }
    loop {
        let e = parse_core_expr(cur, param_names, result_names, names)?;
        args.push(e);
        cur.skip_hspaces();
        if cur.eat_byte(b')') {
            break;
        }
        if !cur.eat_byte(b',') {
            return Result::Err(cur.err(TextErrKind::MalformedClause, "expected `,` or `)` in clause args"));
        }
    }
    Result::Ok(args)
}

/// Parses one clause body `[label: ]<expr>` to end of line.
fn parse_clause_rest(
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<Clause, TextErr> with Alloc + div {
    cur.skip_hspaces();
    let line_str = cur.read_to_eol();
    if line_str.is_empty() {
        return Result::Err(cur.err(TextErrKind::MalformedClause, "empty specification clause"));
    }
    let mut c = CoreCursor::new(line_str);
    let mut label: Option<ClauseName> = Option::None;

    // Detect optional `label:` (single colon, not `::`).
    let saved_pos = c.pos;
    if let Option::Some(ident) = c.read_ident() {
        c.skip_hspaces();
        if c.peek() == Option::Some(b':') && c.peek_at(1usize) != Option::Some(b':') {
            let _ = c.bump();
            label = Option::Some(resolve_clause_name(ident, names));
        } else {
            c.pos = saved_pos;
            c.col = 1u32;
        }
    }

    let expr = parse_core_expr(&mut c, param_names, result_names, names)?;
    Result::Ok(Clause {
        name: label,
        span: SpecSpan { file: 0u32, lo: 0u32, hi: 0u32 },
        expr,
    })
}

/// Parses one edge `b<u32>(<args..>)`.
fn parse_edge(
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<Edge<CoreDX>, TextErr> with Alloc + div {
    cur.skip_hspaces();
    if !cur.eat_byte(b'b') {
        return Result::Err(cur.err(TextErrKind::UnknownBlock, "expected block label `b<id>`"));
    }
    let Option::Some(digs) = cur.read_digits() else {
        return Result::Err(cur.err(TextErrKind::UnknownBlock, "expected numeric block ID after `b`"));
    };
    let Option::Some(to) = parse_u32_dec(digs) else {
        return Result::Err(cur.err(TextErrKind::UnknownBlock, "block ID overflow"));
    };
    let args = parse_paren_opnds(cur, param_names, result_names, names)?;
    Result::Ok(Edge::new(to, args))
}

/// Parses one `extern <path>(arity=N, returns_token=B, answer=A) [with ...]` declaration.
fn parse_extern_unit(
    cur: &mut CoreCursor,
    names: &CoreNames,
) -> Result<(ExternId, ExternSig), TextErr> with Alloc + div {
    if !cur.eat_word("extern") {
        return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `extern`"));
    }
    cur.skip_hspaces();
    let Option::Some(path) = cur.read_path() else {
        return Result::Err(cur.err(TextErrKind::UnknownPath, "expected extern path"));
    };
    let Option::Some(eid) = resolve_extern_path(path, names) else {
        return Result::Err(cur.err(TextErrKind::UnknownPath, "unresolved extern path"));
    };
    cur.skip_hspaces();
    if !cur.eat_byte(b'(') {
        return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `(` in extern declaration"));
    }
    let mut arity: u32 = 0u32;
    let mut returns_token = false;
    let mut answer = ExtRef::from_raw(0u64);
    cur.skip_hspaces();
    if !cur.eat_byte(b')') {
        loop {
            cur.skip_hspaces();
            let Option::Some(k) = cur.read_ident() else {
                return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected extern field name"));
            };
            cur.skip_hspaces();
            if !cur.eat_byte(b'=') {
                return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `=` in extern field"));
            }
            cur.skip_hspaces();
            if k == "arity" {
                let Option::Some(d) = cur.read_digits() else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected u32 arity"));
                };
                let Option::Some(v) = parse_u32_dec(d) else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "arity overflow"));
                };
                arity = v;
            } else if k == "returns_token" {
                if cur.eat_word("true") {
                    returns_token = true;
                } else if cur.eat_word("false") {
                    returns_token = false;
                } else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected `true` or `false`"));
                }
            } else if k == "answer" {
                let Option::Some(d) = cur.read_digits() else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected u64 answer digest"));
                };
                let Option::Some(v) = parse_u64_dec(d) else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "answer digest overflow"));
                };
                answer = ExtRef::from_raw(v);
            } else {
                return Result::Err(cur.err(TextErrKind::UnexpectedToken, "unknown extern attribute key"));
            }
            cur.skip_hspaces();
            if cur.eat_byte(b')') {
                break;
            }
            if !cur.eat_byte(b',') {
                return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` or `)` in extern"));
            }
        }
    }
    let mut contract = Contract::empty();
    let tail = cur.read_to_eol();
    if let Option::Some(row_str) = tail.strip_prefix("with ") {
        contract.rows = parse_row_str(row_str)?;
    }

    let empty_params: Vec<String> = Vec::new();
    let empty_res: Vec<String> = Vec::new();
    loop {
        cur.skip_ws_and_comments();
        if cur.eat_word("requires") {
            let cl = parse_clause_rest(cur, empty_params.as_slice(), empty_res.as_slice(), names)?;
            contract.pre.push(cl);
        } else if cur.eat_word("ok_if") {
            let cl = parse_clause_rest(cur, empty_params.as_slice(), empty_res.as_slice(), names)?;
            contract.ok_if.push(cl);
        } else if cur.eat_word("ensures") {
            let cl = parse_clause_rest(cur, empty_params.as_slice(), empty_res.as_slice(), names)?;
            contract.post.push(cl);
        } else if cur.eat_word("exits") {
            let cl = parse_clause_rest(cur, empty_params.as_slice(), empty_res.as_slice(), names)?;
            contract.exits.push(cl);
        } else {
            break;
        }
    }

    Result::Ok((eid, ExternSig::new(arity, returns_token, contract, answer)))
}

/// Parses one Core function (signature header, contract clauses, blocks, and target validation).
fn parse_fun_unit(
    cur: &mut CoreCursor,
    names: &mut CoreNames,
    record_header: bool,
) -> (r: Result<(FunId, FunArena<CoreDX>), TextErr>) with Alloc + div
    requires tree_entries_sorted(names.fun_paths.view())
        && tree_entries_sorted(names.extern_paths.view())
        && tree_entries_sorted(names.ext_op_paths.view())
    ensures match r {
        Result::Ok((_, f)) => tree_entries_sorted(f.blocks.view())
            && tree_entries_sorted(f.sites.view())
            && tree_entries_sorted(f.spec.heads.view()),
        Result::Err(_) => true,
    }
{
    cur.skip_ws_and_comments();
    let header_line = cur.read_to_eol();
    if header_line.is_empty() {
        return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected function header"));
    }
    if record_header {
        names.fn_header = Option::Some(String::from_str(header_line));
    }

    // Parse `[pub [(crate)]] fn <path>(<params>) [-> ...] [with <row>]`.
    let mut hc = CoreCursor::new(header_line);
    hc.skip_hspaces();
    if hc.eat_word("pub") {
        hc.skip_hspaces();
        if hc.eat_byte(b'(') {
            while let Option::Some(b) = hc.bump()
                decreases hc.src.len() - hc.pos
            {
                if b == b')' {
                    break;
                }
            }
        }
        hc.skip_hspaces();
    }
    if !hc.eat_word("fn") {
        return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `fn` in function header"));
    }
    hc.skip_hspaces();
    let Option::Some(fn_path) = hc.read_path() else {
        return Result::Err(cur.err(TextErrKind::UnknownPath, "expected function name in header"));
    };
    let fun_id = match resolve_fun_path(fn_path, names) {
        Option::Some(fid) => fid,
        Option::None => FunId::from_raw(resolve_clause_name(fn_path, names).raw()),
    };

    let mut header_params: Vec<String> = Vec::new();
    hc.skip_hspaces();
    if hc.eat_byte(b'(') {
        let mut paren_depth: u32 = 1u32;
        let mut item_start = hc.pos;
        while let Option::Some(b) = hc.peek()
            decreases hc.src.len() - hc.pos
        {
            if b == b'(' || b == b'<' || b == b'[' {
                paren_depth = paren_depth.wrapping_add(1u32);
                let _ = hc.bump();
            } else if b == b')' || b == b'>' || b == b']' {
                if paren_depth == 1u32 && b == b')' {
                    let seg = hc.slice_range(item_start, hc.pos).trim_ascii();
                    if !seg.is_empty() {
                        let pname = match seg.find_byte(b':') {
                            Option::Some(colon) => seg.sub_slice(0usize, colon).trim_ascii(),
                            Option::None => seg,
                        };
                        header_params.push(String::from_str(pname));
                    }
                    let _ = hc.bump();
                    break;
                }
                if paren_depth > 0u32 {
                    paren_depth -= 1u32;
                }
                let _ = hc.bump();
            } else if b == b',' && paren_depth == 1u32 {
                let seg = hc.slice_range(item_start, hc.pos).trim_ascii();
                if !seg.is_empty() {
                    let pname = match seg.find_byte(b':') {
                        Option::Some(colon) => seg.sub_slice(0usize, colon).trim_ascii(),
                        Option::None => seg,
                    };
                    header_params.push(String::from_str(pname));
                }
                let _ = hc.bump();
                item_start = hc.pos;
            } else {
                let _ = hc.bump();
            }
        }
    }

    let mut spec = FunSpec::empty();
    let header_rest = hc.rest().trim_ascii();
    // Extract optional `with <row>` from header tail.
    let mut wi: usize = 0usize;
    let hbytes = header_rest.as_bytes();
    while wi + 5usize <= hbytes.len()
        decreases hbytes.len() - wi
    {
        if header_rest.is_char_boundary(wi)
            && header_rest.sub_slice(wi, header_rest.len()).starts_with("with ")
            && (wi == 0usize || hbytes[wi - 1usize] == b' ')
        {
            let row_part = header_rest.sub_slice(wi + 5usize, header_rest.len());
            spec.contract.rows = parse_row_str(row_part)?;
            break;
        }
        wi += 1usize;
    }

    // Parse function-level contract clauses.
    let empty_res: Vec<String> = Vec::new();
    loop {
        cur.skip_ws_and_comments();
        if cur.eat_word("requires") {
            let cl = parse_clause_rest(cur, header_params.as_slice(), empty_res.as_slice(), names)?;
            spec.contract.pre.push(cl);
        } else if cur.eat_word("ok_if") {
            let cl = parse_clause_rest(cur, header_params.as_slice(), empty_res.as_slice(), names)?;
            spec.contract.ok_if.push(cl);
        } else if cur.eat_word("ensures") {
            let cl = parse_clause_rest(cur, header_params.as_slice(), empty_res.as_slice(), names)?;
            spec.contract.post.push(cl);
        } else if cur.eat_word("exits") {
            let cl = parse_clause_rest(cur, header_params.as_slice(), empty_res.as_slice(), names)?;
            spec.contract.exits.push(cl);
        } else {
            break;
        }
    }

    let mut fun = FunArena::<CoreDX>::new(u32::truncate(header_params.len()), 0u32, spec);
    let mut has_entry = false;

    // Parse blocks until EOF or start of next top-level `fn`/`pub`/`extern`.
    loop
        invariant tree_entries_sorted(fun.blocks.view())
        invariant tree_entries_sorted(fun.sites.view())
        invariant tree_entries_sorted(fun.spec.heads.view())
    {
        cur.skip_ws_and_comments();
        if cur.is_eof()
            || cur.starts_with_word("fn")
            || cur.starts_with_word("pub")
            || cur.starts_with_word("extern")
        {
            break;
        }
        if !cur.eat_byte(b'b') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected block header `b<id>(..):`"));
        }
        let Option::Some(blk_digs) = cur.read_digits() else {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected numeric block ID"));
        };
        let Option::Some(blk_id) = parse_u32_dec(blk_digs) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "block ID overflow"));
        };
        if fun.blocks.contains_key(&blk_id) {
            return Result::Err(cur.err(TextErrKind::DuplicateBlock, "duplicate block label in function"));
        }

        cur.skip_hspaces();
        if !cur.eat_byte(b'(') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `(` in block header"));
        }
        let mut param_names: Vec<String> = Vec::new();
        let mut params: Vec<TyIx> = Vec::new();
        cur.skip_hspaces();
        if !cur.eat_byte(b')') {
            loop {
                cur.skip_hspaces();
                let Option::Some(pname) = cur.read_ident() else {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected block parameter name"));
                };
                param_names.push(String::from_str(pname));
                params.push(TyIx::new(0u32));
                cur.skip_hspaces();
                if cur.eat_byte(b')') {
                    break;
                }
                if !cur.eat_byte(b',') {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` or `)` in block params"));
                }
            }
        }
        cur.skip_hspaces();
        if !cur.eat_byte(b':') {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `:` after block header"));
        }
        cur.skip_hspaces();
        cur.skip_line_comment();
        let _ = cur.eat_byte(b'\n');

        if !has_entry {
            fun.entry = blk_id;
            fun.arity = u32::truncate(params.len());
            has_entry = true;
        }

        let mut bnames = BlockNames::empty();
        bnames.param_names = param_names;
        let mut result_names: Vec<String> = Vec::new();

        // Optional loop-head `cut '<label>`, `frame`, `invariant`, `decreases`.
        cur.skip_ws_and_comments();
        if cur.eat_word("cut") {
            cur.skip_hspaces();
            if !cur.eat_byte(b'\'') {
                return Result::Err(cur.err(TextErrKind::MalformedClause, "expected `'label` after `cut`"));
            }
            let Option::Some(cut_lbl) = cur.read_ident() else {
                return Result::Err(cur.err(TextErrKind::MalformedClause, "expected identifier after `cut '`"));
            };
            bnames.cut_label = Option::Some(String::from_str(cut_lbl));
            let _ = cur.read_to_eol();

            let mut head_spec = HeadSpec { inv: Vec::new(), framed: Vec::new(), decreases: Option::None };
            loop {
                cur.skip_ws_and_comments();
                if cur.eat_word("frame") {
                    let cl = parse_clause_rest(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                    head_spec.framed.push(cl);
                } else if cur.eat_word("invariant") {
                    let cl = parse_clause_rest(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                    head_spec.inv.push(cl);
                } else if cur.eat_word("decreases") {
                    let dec_cl = parse_clause_rest(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                    head_spec.decreases = Option::Some(dec_cl.expr);
                } else {
                    break;
                }
            }
            let spec: &mut FunSpec = &mut fun.spec;
            let _ = spec.heads.insert(blk_id, head_spec);
        }

        // Parse straight-line instructions until terminator.
        let mut body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::new();
        let term: Term<CoreDX> = loop
            invariant tree_entries_sorted(fun.sites.view())
        {
            cur.skip_ws_and_comments();
            if cur.is_eof() {
                return Result::Err(cur.err(TextErrKind::UnexpectedToken, "block missing terminator"));
            }

            if cur.eat_word("jump") {
                let edge = parse_edge(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                break Term::Jump(edge);
            }
            if cur.eat_word("br") {
                let cond = parse_opnd(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                cur.skip_hspaces();
                if !cur.eat_byte(b',') {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` in `br`"));
                }
                let t_edge = parse_edge(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                cur.skip_hspaces();
                if !cur.eat_byte(b',') {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `,` before else edge in `br`"));
                }
                let f_edge = parse_edge(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                break Term::Branch(cond, t_edge, f_edge);
            }
            if cur.eat_word("switch") {
                let scrut = parse_opnd(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                cur.skip_ws_and_comments();
                if !cur.eat_byte(b'{') {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `{` in `switch`"));
                }
                let mut cases: Tree<u64, Edge<CoreDX>> = Tree::new();
                let mut default_edge: Option<Edge<CoreDX>> = Option::None;
                loop
                    invariant tree_entries_sorted(cases.view())
                {
                    cur.skip_ws_and_comments();
                    if cur.eat_byte(b'}') {
                        break;
                    }
                    if cur.eat_byte(b'_') {
                        cur.skip_hspaces();
                        if !cur.eat_str("=>") {
                            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `=>` after `_` in `switch`"));
                        }
                        let def_e = parse_edge(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                        default_edge = Option::Some(def_e);
                    } else {
                        let Option::Some(k_digs) = cur.read_digits() else {
                            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected integer arm key or `_` in `switch`"));
                        };
                        let Option::Some(k_val) = parse_u64_dec(k_digs) else {
                            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "switch key overflow"));
                        };
                        cur.skip_hspaces();
                        if !cur.eat_str("=>") {
                            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected `=>` in `switch` arm"));
                        }
                        let arm_e = parse_edge(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                        let _ = cases.insert(k_val, arm_e);
                    }
                    cur.skip_ws_and_comments();
                    let _ = cur.eat_byte(b',');
                }
                let Option::Some(def) = default_edge else {
                    return Result::Err(cur.err(TextErrKind::UnexpectedToken, "`switch` missing default `_ =>` arm"));
                };
                break Term::Switch(scrut, cases, def);
            }
            if cur.eat_word("tailcall") {
                cur.skip_hspaces();
                let Option::Some(cpath) = cur.read_path() else {
                    return Result::Err(cur.err(TextErrKind::UnknownPath, "expected callee path in `tailcall`"));
                };
                let Option::Some(callee) = resolve_callee_path(cpath, names) else {
                    return Result::Err(cur.err(TextErrKind::UnknownPath, "unresolved callee path in `tailcall`"));
                };
                let args = parse_paren_opnds(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                break Term::TailCall(callee, args);
            }
            if cur.eat_word("return") {
                let vals = parse_line_opnds(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                break Term::Return(vals);
            }
            if cur.eat_word("trap") {
                cur.skip_hspaces();
                let Option::Some(kind_tok) = cur.read_path() else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected trap kind after `trap`"));
                };
                let Option::Some(kind) = parse_trap_kind(kind_tok) else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "unknown trap kind"));
                };
                cur.skip_hspaces();
                if !cur.eat_byte(b'@') {
                    return Result::Err(cur.err(TextErrKind::MissingSiteAnnotation, "`trap` requires `@<site>`"));
                }
                let Option::Some(s_digs) = cur.read_digits() else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected numeric site ID after `@`"));
                };
                let Option::Some(site_id) = parse_u32_dec(s_digs) else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "site ID overflow"));
                };
                let _ = fun.sites.insert(site_id, Pt::new(blk_id, u32::truncate(body.len())));
                break Term::Trap(TrapCode::new(kind, fun_id, site_id));
            }

            // Straight-line instruction: optional LHS `<id> =` or `(<id0>, <id1>) =`.
            let mut new_res_names: Vec<String> = Vec::new();
            let saved_pos = cur.pos;
            let saved_line = cur.line;
            let saved_col = cur.col;
            if cur.eat_byte(b'(') {
                let mut parsed_lhs = true;
                let mut tuple_ids: Vec<String> = Vec::new();
                cur.skip_hspaces();
                if !cur.eat_byte(b')') {
                    loop {
                        cur.skip_hspaces();
                        match cur.read_ident() {
                            Option::Some(id) => tuple_ids.push(String::from_str(id)),
                            Option::None => {
                                parsed_lhs = false;
                                break;
                            }
                        }
                        cur.skip_hspaces();
                        if cur.eat_byte(b')') {
                            break;
                        }
                        if !cur.eat_byte(b',') {
                            parsed_lhs = false;
                            break;
                        }
                    }
                }
                cur.skip_hspaces();
                if parsed_lhs && cur.eat_byte(b'=') {
                    new_res_names = tuple_ids;
                } else {
                    cur.pos = saved_pos;
                    cur.line = saved_line;
                    cur.col = saved_col;
                }
            } else if let Option::Some(lhs_id) = cur.read_ident() {
                cur.skip_hspaces();
                if cur.peek() == Option::Some(b'=') && cur.peek_at(1usize) != Option::Some(b'=') {
                    let _ = cur.bump();
                    new_res_names.push(String::from_str(lhs_id));
                } else {
                    cur.pos = saved_pos;
                    cur.line = saved_line;
                    cur.col = saved_col;
                }
            }

            cur.skip_hspaces();
            let at_u32 = u32::truncate(body.len());
            let (inst, requires_site): (Inst<CoreDX>, bool) = if cur.eat_word("call") {
                cur.skip_hspaces();
                let Option::Some(cpath) = cur.read_path() else {
                    return Result::Err(cur.err(TextErrKind::UnknownPath, "expected callee path after `call`"));
                };
                let Option::Some(callee) = resolve_callee_path(cpath, names) else {
                    return Result::Err(cur.err(TextErrKind::UnknownPath, "unresolved callee path in `call`"));
                };
                let args = parse_paren_opnds(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                (Inst::Call(callee, args), false)
            } else if cur.eat_word("call_ind") {
                let target = parse_opnd(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                let args = parse_paren_opnds(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                (Inst::CallInd(target, args), false)
            } else if cur.eat_word("ext") {
                cur.skip_hspaces();
                let Option::Some(epath) = cur.read_path() else {
                    return Result::Err(cur.err(TextErrKind::UnknownPath, "expected extension path after `ext`"));
                };
                let Option::Some(key) = resolve_ext_op_path(epath, names) else {
                    return Result::Err(cur.err(TextErrKind::UnknownPath, "unresolved extension path in `ext`"));
                };
                let args = parse_paren_opnds(cur, bnames.param_names.as_slice(), result_names.as_slice(), names)?;
                let op = CoreOp::Ext(key);
                (Inst::Op(Tagged::new(op, canonical_surf_tag(op)), args), false)
            } else {
                let Option::Some(mn) = cur.read_mnemonic() else {
                    return Result::Err(cur.err(TextErrKind::UnknownMnemonic, "expected operation mnemonic"));
                };
                let (op, args) = parse_core_op_inst(
                    mn,
                    cur,
                    bnames.param_names.as_slice(),
                    result_names.as_slice(),
                    names,
                )?;
                if let Option::Some(exp_arity) = expected_core_op_arity(op) {
                    if args.len() != exp_arity {
                        return Result::Err(cur.err(TextErrKind::WrongArity, "wrong operand count for Core operation"));
                    }
                }
                (Inst::Op(Tagged::new(op, canonical_surf_tag(op)), args), op.may_trap())
            };

            // Enforce `@<site>` strictly: required iff `op.may_trap()`, forbidden on total ops.
            cur.skip_hspaces();
            if cur.eat_byte(b'@') {
                if !requires_site {
                    return Result::Err(cur.err(
                        TextErrKind::UnexpectedSiteAnnotation,
                        "total (non-trapping) operation must not carry `@<site>`",
                    ));
                }
                let Option::Some(s_digs) = cur.read_digits() else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "expected numeric site ID after `@`"));
                };
                let Option::Some(site_id) = parse_u32_dec(s_digs) else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "site ID overflow"));
                };
                let _ = fun.sites.insert(site_id, Pt::new(blk_id, at_u32));
            } else if requires_site {
                return Result::Err(cur.err(
                    TextErrKind::MissingSiteAnnotation,
                    "trapping operation requires `@<site>` annotation",
                ));
            }

            cur.skip_hspaces();
            cur.skip_line_comment();
            let _ = cur.eat_byte(b'\n');

            let mut res_tys: Vec<TyIx> = Vec::with_capacity(new_res_names.len());
            for ri in 0usize..new_res_names.len()
                invariant res_tys.len() == ri
            {
                res_tys.push(TyIx::new(0u32));
                result_names.push(new_res_names[ri].clone());
            }
            body.push((inst, res_tys));
        };

        bnames.result_names = result_names;
        if text_tree_sorted_u32(&names.blocks) {
            let _ = names.blocks.insert(blk_id, bnames);
        }
        let _ = fun.insert_block(blk_id, Block::new(params, body, term));
    }

    if !has_entry {
        return Result::Err(cur.err(TextErrKind::UnexpectedToken, "function must declare at least one block"));
    }

    // Validate that every outgoing edge references a declared block in `fun.blocks`.
    let blks = fun.blocks.as_slice();
    for bi in 0usize..blks.len()
        invariant bi <= blks.len()
    {
        match &blks[bi].1.term {
            Term::Jump(e) => {
                if !fun.blocks.contains_key(&e.to) {
                    return Result::Err(cur.err(TextErrKind::UnknownBlock, "jump targets undeclared block"));
                }
            }
            Term::Branch(_, t_e, f_e) => {
                if !fun.blocks.contains_key(&t_e.to) || !fun.blocks.contains_key(&f_e.to) {
                    return Result::Err(cur.err(TextErrKind::UnknownBlock, "br targets undeclared block"));
                }
            }
            Term::Switch(_, cases, def) => {
                if !fun.blocks.contains_key(&def.to) {
                    return Result::Err(cur.err(TextErrKind::UnknownBlock, "switch default targets undeclared block"));
                }
                let cs = cases.as_slice();
                for ci in 0usize..cs.len()
                    invariant ci <= cs.len()
                {
                    if !fun.blocks.contains_key(&cs[ci].1.to) {
                        return Result::Err(cur.err(TextErrKind::UnknownBlock, "switch arm targets undeclared block"));
                    }
                }
            }
            Term::TailCall(_, _) | Term::Return(_) | Term::Trap(_) => {}
        }
    }

    Result::Ok((fun_id, fun))
}

/// Parses one `CoreOp` mnemonic and its operand list (covering all 28 Core operations).
fn parse_core_op_inst(
    mn: &str,
    cur: &mut CoreCursor,
    param_names: &[String],
    result_names: &[String],
    names: &CoreNames,
) -> Result<(CoreOp, Vec<Opnd<CoreDX>>), TextErr> with Alloc + div {
    if mn == "make" {
        cur.skip_hspaces();
        let Option::Some(spec) = cur.read_path() else {
            return Result::Err(cur.err(TextErrKind::UnexpectedToken, "expected aggregate type after `make`"));
        };
        let (ty, tag) = match spec.find_byte(b'#') {
            Option::Some(hash_pos) => {
                let tpart = spec.sub_slice(0usize, hash_pos);
                let tag_part = spec.sub_slice(hash_pos + 1usize, spec.len());
                let ty_ix = match resolve_ty_name(tpart, names) {
                    Option::Some(ix) => ix,
                    Option::None => TyIx::new(0u32),
                };
                let Option::Some(tag_val) = parse_u64_dec(tag_part) else {
                    return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid discriminant tag in `make`"));
                };
                (ty_ix, tag_val)
            }
            Option::None => {
                let ty_ix = match resolve_ty_name(spec, names) {
                    Option::Some(ix) => ix,
                    Option::None => TyIx::new(0u32),
                };
                (ty_ix, 0u64)
            }
        };
        cur.skip_hspaces();
        let args = if cur.peek() == Option::Some(b'(') {
            parse_paren_opnds(cur, param_names, result_names, names)?
        } else {
            Vec::new()
        };
        return Result::Ok((CoreOp::Make(ty, tag), args));
    }

    if mn == "fn_ref" {
        cur.skip_hspaces();
        let Option::Some(path) = cur.read_path() else {
            return Result::Err(cur.err(TextErrKind::UnknownPath, "expected function path after `fn_ref`"));
        };
        let Option::Some(fid) = resolve_fun_path(path, names) else {
            return Result::Err(cur.err(TextErrKind::UnknownPath, "unresolved function path in `fn_ref`"));
        };
        return Result::Ok((CoreOp::FnRef(fid), Vec::new()));
    }

    let op: CoreOp = if let Option::Some(prefixed) = parse_prefixed_core_op(mn) {
        prefixed
    } else if mn == "bnot" {
        CoreOp::BNot
    } else if mn == "select" {
        CoreOp::Select
    } else if mn == "tag" {
        CoreOp::Tag
    } else if mn == "index_chk" {
        CoreOp::Index
    } else if mn == "update_chk" {
        CoreOp::Update
    } else if mn == "index" {
        CoreOp::IndexU(PrimKey::IdxUnchecked)
    } else if mn == "update" {
        CoreOp::UpdateU(PrimKey::UpdUnchecked)
    } else if mn == "len" {
        CoreOp::Len
    } else if mn == "sub_slice_chk" {
        CoreOp::SubSlice
    } else if mn == "tok.join" {
        CoreOp::TokOp(TokPrim::Join)
    } else if mn == "tok.freeze" {
        CoreOp::TokOp(TokPrim::Freeze)
    } else if mn == "tok.thaw" {
        CoreOp::TokOp(TokPrim::Thaw)
    } else if let Option::Some(rest) = mn.strip_prefix("get.") {
        let Option::Some(idx) = parse_u32_dec(rest) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid field index in `get.<idx>`"));
        };
        CoreOp::Get(idx)
    } else if let Option::Some(rest) = mn.strip_prefix("take.") {
        let Option::Some(idx) = parse_u32_dec(rest) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid field index in `take.<idx>`"));
        };
        CoreOp::Take(idx)
    } else if let Option::Some(rest) = mn.strip_prefix("put.") {
        let Option::Some(idx) = parse_u32_dec(rest) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid field index in `put.<idx>`"));
        };
        CoreOp::SetField(idx)
    } else if let Option::Some(rest) = mn.strip_prefix("splat.") {
        let Option::Some(n) = parse_u32_dec(rest) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid count in `splat.<n>`"));
        };
        CoreOp::ArrSplat(n)
    } else if let Option::Some(rest) = mn.strip_prefix("load.") {
        let Option::Some(ty) = resolve_ty_name(rest, names) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid type index in `load.<ty>`"));
        };
        CoreOp::Load(ty)
    } else if let Option::Some(rest) = mn.strip_prefix("store.") {
        let Option::Some(ty) = resolve_ty_name(rest, names) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid type index in `store.<ty>`"));
        };
        CoreOp::Store(ty)
    } else if let Option::Some(rest) = mn.strip_prefix("ptr_add.") {
        let Option::Some(ty) = resolve_ty_name(rest, names) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid type index in `ptr_add.<ty>`"));
        };
        CoreOp::PtrAdd(ty)
    } else if let Option::Some(rest) = mn.strip_prefix("slice_of.") {
        let Option::Some(ty) = resolve_ty_name(rest, names) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid type index in `slice_of.<ty>`"));
        };
        CoreOp::SliceOf(ty)
    } else if let Option::Some(rest) = mn.strip_prefix("tok.split.") {
        let Option::Some(k) = parse_u64_dec(rest) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid index in `tok.split.<k>`"));
        };
        CoreOp::TokOp(TokPrim::Split(k))
    } else if let Option::Some(rest) = mn.strip_prefix("tok.take.") {
        let Option::Some(k) = parse_u64_dec(rest) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid index in `tok.take.<k>`"));
        };
        CoreOp::TokOp(TokPrim::Take(k))
    } else if let Option::Some(rest) = mn.strip_prefix("tok.put.") {
        let Option::Some(k) = parse_u64_dec(rest) else {
            return Result::Err(cur.err(TextErrKind::InvalidLiteral, "invalid index in `tok.put.<k>`"));
        };
        CoreOp::TokOp(TokPrim::PutElem(k))
    } else if mn == "get" {
        CoreOp::Get(0u32)
    } else if mn == "take" {
        CoreOp::Take(0u32)
    } else if mn == "put" {
        CoreOp::SetField(0u32)
    } else if mn == "splat" {
        CoreOp::ArrSplat(0u32)
    } else if mn == "load" {
        CoreOp::Load(TyIx::new(0u32))
    } else if mn == "store" {
        CoreOp::Store(TyIx::new(0u32))
    } else if mn == "ptr_add" {
        CoreOp::PtrAdd(TyIx::new(0u32))
    } else if mn == "slice_of" {
        CoreOp::SliceOf(TyIx::new(0u32))
    } else if mn == "tok.split" {
        CoreOp::TokOp(TokPrim::Split(0u64))
    } else if mn == "tok.take" {
        CoreOp::TokOp(TokPrim::Take(0u64))
    } else if mn == "tok.put" {
        CoreOp::TokOp(TokPrim::PutElem(0u64))
    } else {
        return Result::Err(cur.err(TextErrKind::UnknownMnemonic, "unknown Core operation mnemonic"));
    };

    let args = parse_line_opnds(cur, param_names, result_names, names)?;
    Result::Ok((op, args))
}

// ---- Round-Trip Specification & Laws ----------------------------------------------------------------

/// Ghost statement of the canonical Core text round-trip invariant `parse(print(f)) == Ok(f)`
/// under `PrintOpts::canonical()` (`--no-spans`).
pub open(pub) ghost fn core_text_roundtrip_holds(
    f: &FunArena<CoreDX>,
    names: &CoreNames,
    parsed: Result<FunArena<CoreDX>, TextErr>,
) -> Prop {
    let _ = names;
    parsed == Result::Ok(*f)
}

/// Every `CoreOp` requires an `@<site>` suffix in Core text if and only if `op.may_trap()`.
#[simp]
pub law core_op_site_iff_may_trap(op: CoreOp)
    ensures core_op_requires_site(op) <==> op.may_trap()
    by crush([core_op_requires_site]);

/// `PrintOpts::canonical()` disables span comments and hash comments for canonical round-trips.
#[simp]
pub law canonical_opts_clean()
    ensures !PrintOpts::canonical().show_spans && !PrintOpts::canonical().show_hashes
    by crush([PrintOpts::canonical]);

/// Every `Pt` recorded at a numbered trap site is uniquely recoverable from `Pt::pack`.
pub law core_site_pt_pack_injective(a: Pt, b: Pt)
    requires a.pack() == b.pack()
    ensures a == b
    by crush([
        crate::dialect::pt_pack_unpack_roundtrip(a),
        crate::dialect::pt_pack_unpack_roundtrip(b),
    ]);
