//! Source-syntax model printer (`tlc show --model [--proofs]`) and `--leaves` formatter
//! (`compiler/model/printer.tl`).
//!
//! Renders emitted proof models and obligations in canonical Tactile source syntax:
//! - Prints one `ghost fn` per loop head (`find::'search`, nested `f::'outer::'inner`, display-only
//!   `find::'1`), followed by the entry `ghost fn f(..)`.
//! - Prints deterministic callable `f::'l` signatures verbatim (`fn_params`, `old_snapshots`,
//!   `loop_locals`, return tuple joined with `&mut` copy-outs, unhandled effects in `with A + B`,
//!   `Outcome<T>` for `trap`, `fuel: Nat -> Option<T>` for `div`, `Option<Outcome<T>>` for `div + trap`).
//! - Prints contracts in canonical source clause order (`requires` framed clauses first with
//!   `// frame`, then written `requires`, `ok_if`, `ensures`, `exits`, `decreases`).
//! - **Never prints `f::Obs`**, proof arguments, capabilities, allocators, `{r: T // P}` braces,
//!   or `with obs..` suffixes.
//! - With `--proofs`, emits `// by <ObLabel>, ..` source comments anchored to each obligation's
//!   statement or arm, using zero `#k` positional ordinals.
//! - Formats `main::model` (`MainModel`) and `tlc --leaves` listings
//!   (`path:line:col  <ObLabel>  <status>  <needs>`).

use crate::delab::{DelabCfg, DelabCtx, Prec, delab_term, format_short_hash};
use crate::emit::{EmittedFunModel, EmittedLoopModel, EmittedMainModel};
use crate::obligations::{FunObsPlan, obs_labels_no_hash_ordinals};
use crate::shape::{FunModelShape, LoopModelSig, MainModelShape, ModelParam, PartialityKind};
use door::api::{Build, Env, TermArena, TermId};
use door::types::{ObLabel, SourceSpan, has_no_hash_ordinal, ob_label_text_spec};
use ir::dialect::Val;
use ir::fun::{Clause, CoreExpr, CoreOpnd, SpecOp};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::fmt::{FmtError, Write, fmt_u64_dec};
use tactics_api::attrs::simp;
use term::merkle::DeclPayload;
use term::names::{Name, NameComponent};

// ---- Model Printer Options & `// by` Proof Comment Annotations --------------------------------------

/// Formatting options for `tlc show --model [--proofs]`.
pub struct ModelPrintOpts {
    /// When `true` (`--proofs`), emits `// by <ObLabel>, ..` comments beside/above each site.
    pub show_proofs: bool,
    /// When `true`, prints `// frame` markers on framed loop-head `requires` clauses (default `true`).
    pub annotate_frames: bool,
    /// Spaces per indentation level (canonical Tactile formatter uses `4`).
    pub indent_width: usize,
}

impl Copy for ModelPrintOpts {
    open(pub) fn copy(&self) -> (r: ModelPrintOpts)
        ensures r == *self
    {
        ModelPrintOpts {
            show_proofs: self.show_proofs,
            annotate_frames: self.annotate_frames,
            indent_width: self.indent_width,
        }
    }
}

impl Clone for ModelPrintOpts {
    open(pub) fn clone(&self) -> (c: ModelPrintOpts)
        ensures c == *self
    {
        self.copy()
    }
}

impl ModelPrintOpts {
    /// Default options for `tlc show --model` (proof comments omitted; `f::Obs` never printed).
    pub open(pub) fn default_model() -> (opts: ModelPrintOpts)
        ensures !opts.show_proofs && opts.annotate_frames && opts.indent_width == 4usize
    {
        ModelPrintOpts {
            show_proofs: false,
            annotate_frames: true,
            indent_width: 4usize,
        }
    }

    /// Options for `tlc show --model --proofs` (adds `// by <ObLabel>` comments; `f::Obs` still hidden).
    pub open(pub) fn with_proofs() -> (opts: ModelPrintOpts)
        ensures opts.show_proofs && opts.annotate_frames && opts.indent_width == 4usize
    {
        ModelPrintOpts {
            show_proofs: true,
            annotate_frames: true,
            indent_width: 4usize,
        }
    }
}

/// Placement of a `// by <ObLabel>, ..` comment in `tlc show --model --proofs`.
pub enum ProofCommentPos {
    /// Emitted on its own line immediately above a `let` or `match` statement.
    LineAbove,
    /// Emitted as a trailing inline comment on the same line as a `match` arm or return expression.
    EndOfLine,
}

impl Copy for ProofCommentPos {
    open(pub) fn copy(&self) -> (r: ProofCommentPos)
        ensures r == *self
    {
        match self {
            ProofCommentPos::LineAbove => ProofCommentPos::LineAbove,
            ProofCommentPos::EndOfLine => ProofCommentPos::EndOfLine,
        }
    }
}

impl Clone for ProofCommentPos {
    open(pub) fn clone(&self) -> (c: ProofCommentPos)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ProofCommentPos {
    open(pub) fn eq(&self, other: &ProofCommentPos) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ProofCommentPos::LineAbove, ProofCommentPos::LineAbove)
            | (ProofCommentPos::EndOfLine, ProofCommentPos::EndOfLine) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ProofCommentPos::eq]);
}

/// One grouped `// by <lbl_1>, <lbl_2>` annotation emitted under `tlc show --model --proofs`.
pub struct ProofComment {
    /// Placement relative to the annotated source line.
    pub pos: ProofCommentPos,
    /// Ordered anchor-based obligation labels cited by this comment (zero `#k` ordinals).
    pub labels: Vec<ObLabel>,
}

impl Drop for ProofComment {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProofComment { pos: _, labels } = self;
        let _ = labels;
    }
}

// ---- `--leaves` Status Vocabulary & Listing Row -----------------------------------------------------

/// Canonical verification status column printed by `tlc --leaves`.
pub enum LeafStatus {
    /// Obligation has not yet been proved (`open`).
    Open,
    /// Tactic ran and could not close the goal (`unproved`).
    Unproved,
    /// Native Core evaluator produced a falsifying counterexample run (`refuted`).
    Refuted,
    /// Proved by tactic worker, awaiting external checker admission (`prover`).
    Prover,
    /// Checked and receipted by `learn-lean` (`learn-lean`).
    LearnLean,
    /// Cross-checked by Lean 4.35 `Replay.lean` (`lean`).
    Lean,
    /// Cross-checked by `nanoda_bin` (`nanoda`).
    Nanoda,
    /// Certified by all three release checkers (`release`).
    Release,
}

impl LeafStatus {
    /// Canonical lowercase status token printed in `path:line:col  name  status  needs`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            LeafStatus::Open => "open",
            LeafStatus::Unproved => "unproved",
            LeafStatus::Refuted => "refuted",
            LeafStatus::Prover => "prover",
            LeafStatus::LearnLean => "learn-lean",
            LeafStatus::Lean => "lean",
            LeafStatus::Nanoda => "nanoda",
            LeafStatus::Release => "release",
        }
    }
}

impl Copy for LeafStatus {
    open(pub) fn copy(&self) -> (r: LeafStatus)
        ensures r == *self
    {
        match self {
            LeafStatus::Open => LeafStatus::Open,
            LeafStatus::Unproved => LeafStatus::Unproved,
            LeafStatus::Refuted => LeafStatus::Refuted,
            LeafStatus::Prover => LeafStatus::Prover,
            LeafStatus::LearnLean => LeafStatus::LearnLean,
            LeafStatus::Lean => LeafStatus::Lean,
            LeafStatus::Nanoda => LeafStatus::Nanoda,
            LeafStatus::Release => LeafStatus::Release,
        }
    }
}

impl Clone for LeafStatus {
    open(pub) fn clone(&self) -> (c: LeafStatus)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LeafStatus {
    open(pub) fn eq(&self, other: &LeafStatus) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().as_str() == other.copy().as_str()
    }
    law eq_spec(a, b) by crush([LeafStatus::eq, LeafStatus::as_str]);
}

/// One row of `tlc --leaves`: `path:line:col  <ObLabel>  <status>  <needs>`.
pub struct LeafRow {
    /// Relative source file path printed before `:line:col`.
    pub path: String,
    /// Source span supplying `line:col`.
    pub span: SourceSpan,
    /// Anchor-based obligation label (zero `#k` positional ordinals).
    pub label: ObLabel,
    /// Current proof/checker status (`open`, `unproved`, `refuted`, `prover`, `learn-lean`, `lean`, `nanoda`, `release`).
    pub status: LeafStatus,
    /// Delaborated source-syntax obligation formula (`needs` column).
    pub needs: String,
    /// True when this row belongs to an explicitly `[f::body]`-dependent law.
    pub is_body_dependent: bool,
    /// True when this law's transitive closure reaches an open obligation.
    pub is_conditional: bool,
}

impl Drop for LeafRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LeafRow {
            path,
            span: _,
            label,
            status: _,
            needs,
            is_body_dependent: _,
            is_conditional: _,
        } = self;
        let _ = (path, label, needs);
    }
}

// ---- Private Model, Clause, and Sorting Formatting Helpers ------------------------------------------

/// Writes `n` ASCII spaces into `out`.
fn write_spaces<W: Write>(n: usize, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    for _i in 0usize..n {
        out.write_char(' ')?;
    }
    Result::Ok(())
}

/// Formats a structured `Name` using canonical Tactile `::` separators (preserving `'label` segments).
fn write_model_name<W: Write>(name: &Name, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    let cs = name.components();
    if cs.is_empty() {
        return out.write_char('_');
    }
    for i in 0usize..cs.len() {
        if i > 0usize {
            out.write_str("::")?;
        }
        match &cs[i] {
            NameComponent::Str(s) => out.write_str(s.as_str())?,
            NameComponent::Num(n) => {
                out.write_char('\'')?;
                fmt_u64_dec(*n, out)?;
            }
        }
    }
    Result::Ok(())
}

/// Formats one explicit `ModelParam` in canonical `<name>: <ty>` source form.
fn write_model_param<W: Write>(p: &ModelParam, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    if p.display_name.is_empty() {
        out.write_str("arg_")?;
        fmt_u64_dec(p.core_slot as u64, out)?;
    } else {
        out.write_str(p.display_name.as_str())?;
    }
    out.write_str(": T")?;
    fmt_u64_dec(p.core_ty.index() as u64, out)
}

/// Returns the printed display name for `p` (`arg_<slot>` when `display_name` is empty).
fn model_param_binder_name(p: &ModelParam) -> (name: String) with Alloc {
    if !p.display_name.is_empty() {
        p.display_name.clone()
    } else {
        let mut s = String::from_str("arg_");
        let _ = fmt_u64_dec(p.core_slot as u64, &mut s);
        s
    }
}

/// Formats a return type tuple wrapped in `Outcome<T>` / `Option<T>` / `Option<Outcome<T>>` per `partiality`.
fn write_partiality_ret<W: Write>(
    ret_parts: &[ModelParam],
    partiality: PartialityKind,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E {
    if partiality.has_div() {
        out.write_str("Option<")?;
    }
    if partiality.has_trap() {
        out.write_str("Outcome<")?;
    }
    if ret_parts.is_empty() {
        out.write_str("()")?;
    } else if ret_parts.len() == 1usize {
        if !partiality.has_div() && !partiality.has_trap() && !ret_parts[0usize].display_name.is_empty() {
            out.write_char('(')?;
            write_model_param(&ret_parts[0usize], out)?;
            out.write_char(')')?;
        } else {
            out.write_char('T')?;
            fmt_u64_dec(ret_parts[0usize].core_ty.index() as u64, out)?;
        }
    } else {
        out.write_char('(')?;
        for i in 0usize..ret_parts.len() {
            if i > 0usize {
                out.write_str(", ")?;
            }
            if !partiality.has_div() && !partiality.has_trap() {
                write_model_param(&ret_parts[i], out)?;
            } else {
                out.write_char('T')?;
                fmt_u64_dec(ret_parts[i].core_ty.index() as u64, out)?;
            }
        }
        out.write_char(')')?;
    }
    if partiality.has_trap() {
        out.write_char('>')?;
    }
    if partiality.has_div() {
        out.write_char('>')?;
    }
    Result::Ok(())
}

/// Formats a `CoreOpnd` specification operand into readable Tactile syntax.
fn write_core_opnd<W: Write>(opnd: &CoreOpnd, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    match opnd {
        CoreOpnd::Param(k) => {
            out.write_str("p_")?;
            fmt_u64_dec(*k as u64, out)
        }
        CoreOpnd::Res(k) => {
            out.write_str("v_")?;
            fmt_u64_dec(*k as u64, out)
        }
        CoreOpnd::Lit(v) => match v {
            Val::Unit => out.write_str("()"),
            Val::Bool(b) => if *b { out.write_str("true") } else { out.write_str("false") },
            Val::Word(_, raw) => fmt_u64_dec(*raw, out),
            Val::Ptr(addr) => fmt_u64_dec(*addr, out),
            Val::Fn(fid) => {
                out.write_str("fn_")?;
                fmt_u64_dec(fid.raw(), out)
            }
            Val::Agg(tag, _) => {
                out.write_str("agg_")?;
                fmt_u64_dec(*tag, out)
            }
            Val::Arr(_) => out.write_str("[..]"),
            Val::Tok(_) => out.write_str("tok"),
        },
    }
}

/// Formats a `SpecOp` infix symbol or helper stem.
fn spec_op_str(op: SpecOp) -> &'static str {
    match op {
        SpecOp::IntAdd => " + ",
        SpecOp::IntSub => " - ",
        SpecOp::IntMul => " * ",
        SpecOp::IntTDiv => " / ",
        SpecOp::IntTMod => " % ",
        SpecOp::IntEDiv => ".div_euclid",
        SpecOp::IntEMod => ".rem_euclid",
        SpecOp::IntNeg => "-",
        SpecOp::Eq => " == ",
        SpecOp::Ne => " != ",
        SpecOp::Lt => " < ",
        SpecOp::Le => " <= ",
        SpecOp::And => " && ",
        SpecOp::Or => " || ",
        SpecOp::Not => "!",
        SpecOp::Implies => " ==> ",
        SpecOp::Iff => " <==> ",
        SpecOp::WordOp(_) => " word_op ",
        SpecOp::FreshTok => "fresh_tok",
    }
}

/// Formats a `CoreExpr` clause or measure into canonical Tactile source syntax with bounded depth.
fn write_core_expr_bounded<W: Write>(
    expr: &CoreExpr,
    depth: u32,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E
    decreases depth
{
    if depth == 0u32 {
        return out.write_str("..");
    }
    let next = depth - 1u32;
    match expr {
        CoreExpr::Val(o) => write_core_opnd(o, out),
        CoreExpr::Old(k) => {
            out.write_str("old(p_")?;
            fmt_u64_dec(*k as u64, out)?;
            out.write_char(')')
        }
        CoreExpr::Result(k) => {
            out.write_str("r_")?;
            fmt_u64_dec(*k as u64, out)
        }
        CoreExpr::Call(ext, args) => {
            out.write_str("ext_")?;
            fmt_u64_dec(ext.raw(), out)?;
            out.write_char('(')?;
            for i in 0usize..args.len() {
                if i > 0usize {
                    out.write_str(", ")?;
                }
                write_core_expr_bounded(&args[i], next, out)?;
            }
            out.write_char(')')
        }
        CoreExpr::Op(op, args) => {
            if args.len() == 1usize {
                out.write_str(spec_op_str(*op))?;
                write_core_expr_bounded(&args[0usize], next, out)
            } else if args.len() == 2usize {
                match op {
                    SpecOp::IntEDiv => {
                        write_core_expr_bounded(&args[0usize], next, out)?;
                        out.write_str(".div_euclid(")?;
                        write_core_expr_bounded(&args[1usize], next, out)?;
                        out.write_char(')')
                    }
                    SpecOp::IntEMod => {
                        write_core_expr_bounded(&args[0usize], next, out)?;
                        out.write_str(".rem_euclid(")?;
                        write_core_expr_bounded(&args[1usize], next, out)?;
                        out.write_char(')')
                    }
                    _ => {
                        out.write_char('(')?;
                        write_core_expr_bounded(&args[0usize], next, out)?;
                        out.write_str(spec_op_str(*op))?;
                        write_core_expr_bounded(&args[1usize], next, out)?;
                        out.write_char(')')
                    }
                }
            } else {
                out.write_str(spec_op_str(*op))?;
                out.write_char('(')?;
                for i in 0usize..args.len() {
                    if i > 0usize {
                        out.write_str(", ")?;
                    }
                    write_core_expr_bounded(&args[i], next, out)?;
                }
                out.write_char(')')
            }
        }
    }
}

/// Formats one `Clause` as `<indent><kw> [c_<id>: ]<expr>[  // frame]\n`.
fn write_clause_line<W: Write>(
    indent: usize,
    kw: &str,
    clause: &Clause,
    is_frame: bool,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E {
    write_spaces(indent, out)?;
    out.write_str(kw)?;
    out.write_char(' ')?;
    if let Option::Some(cname) = clause.name {
        out.write_str("c_")?;
        fmt_u64_dec(cname.raw(), out)?;
        out.write_str(": ")?;
    }
    write_core_expr_bounded(&clause.expr, 64u32, out)?;
    if is_frame {
        out.write_str("  // frame")?;
    }
    out.write_char('\n')
}

/// Peels leading `Lam` binders from a definition body `val` in `arena`, pushing binder display names
/// onto `ctx` so the delaborated body resolves parameter `BVar`s cleanly (`decreases cur.index()`).
fn peel_def_body_lams(
    arena: &TermArena,
    val: TermId,
    param_names: &[String],
    ctx: &mut DelabCtx,
) -> (body: TermId) with Alloc
    requires arena.has_term(val)
    ensures arena.has_term(body) && body.index() <= val.index()
{
    let mut cur = val;
    let mut idx: usize = 0usize;
    while let Option::Some((_, _, inner)) = Build::as_lam(arena, cur)
        invariant arena.has_term(cur) && cur.index() <= val.index()
        decreases cur.index()
    {
        if idx < param_names.len() {
            ctx.binders.push(param_names[idx].clone());
        } else {
            ctx.binders.push(String::from_str("_"));
        }
        idx += 1usize;
        if inner.index() < cur.index() {
            cur = inner;
        } else {
            break;
        }
    }
    cur
}

/// Collects all obligation labels in `obs_plan` belonging to `region_id` (both `safe_sites` and `post_sites`).
fn collect_region_ob_labels(obs_plan: &FunObsPlan, region_id: u32) -> (labels: Vec<ObLabel>) with Alloc
    requires obs_labels_no_hash_ordinals(obs_plan)
    ensures forall i in 0usize..labels.len() {
        has_no_hash_ordinal(ob_label_text_spec(&labels[i]))
    }
{
    let mut labels: Vec<ObLabel> = Vec::new();
    for i in 0usize..obs_plan.safe_sites.len()
        invariant forall k in 0usize..labels.len() {
            has_no_hash_ordinal(ob_label_text_spec(&labels[k]))
        }
    {
        if obs_plan.safe_sites[i].region_id == region_id {
            labels.push(obs_plan.safe_sites[i].label.clone());
        }
    }
    for j in 0usize..obs_plan.post_sites.len()
        invariant forall k in 0usize..labels.len() {
            has_no_hash_ordinal(ob_label_text_spec(&labels[k]))
        }
    {
        if obs_plan.post_sites[j].region_id == region_id {
            labels.push(obs_plan.post_sites[j].label.clone());
        }
    }
    labels
}

/// Strict total order on `LeafRow` indices by `(path, line, col, idx)` for allocation-free sorted output.
fn leaf_row_lt(rows: &[LeafRow], a: usize, b: usize) -> bool
    requires a < rows.len() && b < rows.len()
{
    match rows[a].path.as_str().cmp(rows[b].path.as_str()) {
        Ordering::Less => true,
        Ordering::Greater => false,
        Ordering::Equal => {
            if rows[a].span.line != rows[b].span.line {
                rows[a].span.line < rows[b].span.line
            } else if rows[a].span.col != rows[b].span.col {
                rows[a].span.col < rows[b].span.col
            } else {
                a < b
            }
        }
    }
}

// ---- Model & Leaves Printing Entry Points -----------------------------------------------------------

/// Formats the canonical source signature of loop-head model `f::'label` verbatim,
/// including `Outcome<T>` / `fuel: Nat -> Option<..>` wrappers and framed `requires // frame` clauses,
/// while hiding `f::Obs`, capabilities, and proof arguments.
pub fn print_loop_model<W: Write>(
    env: &Env,
    arena: &TermArena,
    loop_sig: &LoopModelSig,
    emitted_loop: &EmittedLoopModel,
    obs_plan: &FunObsPlan,
    opts: &ModelPrintOpts,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires obs_labels_no_hash_ordinals(obs_plan)
    ensures true
{
    out.write_str("ghost fn ")?;
    write_model_name(&loop_sig.loop_name, out)?;
    out.write_char('(')?;

    let mut printed_any = false;
    let mut param_names: Vec<String> = Vec::new();
    if loop_sig.partiality.has_div() {
        out.write_str("fuel: Nat")?;
        param_names.push(String::from_str("fuel"));
        printed_any = true;
    }
    for i in 0usize..loop_sig.fn_params.len() {
        if printed_any {
            out.write_str(", ")?;
        }
        write_model_param(&loop_sig.fn_params[i], out)?;
        param_names.push(model_param_binder_name(&loop_sig.fn_params[i]));
        printed_any = true;
    }
    for i in 0usize..loop_sig.old_snapshots.len() {
        if printed_any {
            out.write_str(", ")?;
        }
        write_model_param(&loop_sig.old_snapshots[i], out)?;
        param_names.push(model_param_binder_name(&loop_sig.old_snapshots[i]));
        printed_any = true;
    }
    for i in 0usize..loop_sig.loop_locals.len() {
        if printed_any {
            out.write_str(", ")?;
        }
        write_model_param(&loop_sig.loop_locals[i], out)?;
        param_names.push(model_param_binder_name(&loop_sig.loop_locals[i]));
        printed_any = true;
    }
    out.write_str(") -> ")?;
    write_partiality_ret(loop_sig.ret_parts.as_slice(), loop_sig.partiality, out)?;
    out.write_char('\n')?;

    // Print contracts in canonical order: framed `requires // frame`, then written `requires`, then `decreases`.
    for i in 0usize..loop_sig.framed_clauses.len() {
        write_clause_line(
            opts.indent_width,
            "requires",
            &loop_sig.framed_clauses[i],
            opts.annotate_frames,
            out,
        )?;
    }
    for i in 0usize..loop_sig.written_invs.len() {
        write_clause_line(
            opts.indent_width,
            "requires",
            &loop_sig.written_invs[i],
            false,
            out,
        )?;
    }
    if let Option::Some(decr) = &loop_sig.decreases {
        write_spaces(opts.indent_width, out)?;
        out.write_str("decreases ")?;
        write_core_expr_bounded(decr, 64u32, out)?;
        out.write_char('\n')?;
    }

    out.write_str("{\n")?;
    if opts.show_proofs {
        let labels = collect_region_ob_labels(obs_plan, emitted_loop.region_id);
        if !labels.is_empty() {
            write_spaces(opts.indent_width, out)?;
            let comment = ProofComment {
                pos: ProofCommentPos::LineAbove,
                labels,
            };
            print_proof_comment(&comment, out)?;
            out.write_char('\n')?;
        }
    }
    write_spaces(opts.indent_width, out)?;
    match &emitted_loop.decl.payload {
        DeclPayload::Def { val, hints: _ } => {
            if arena.has_term(*val) {
                let mut ctx = DelabCtx::new(DelabCfg::for_model(opts.indent_width));
                let body = peel_def_body_lams(arena, *val, param_names.as_slice(), &mut ctx);
                delab_term(env, arena, &mut ctx, body, Prec::Min, out)?;
            } else {
                out.write_str("()")?;
            }
        }
        _ => {
            out.write_str("()")?;
        }
    }
    out.write_str("\n}\n")
}

/// Prints the complete `tlc show --model [--proofs]` output for one function: every loop-head
/// `ghost fn f::'label` first, followed by the entry `ghost fn f(..)`.
///
/// Internal `f::Obs` is never printed; `--proofs` renders `// by <ObLabel>, ..` comments only.
pub fn print_fun_model<W: Write>(
    env: &Env,
    arena: &TermArena,
    shape: &FunModelShape,
    emitted: &EmittedFunModel,
    obs_plan: &FunObsPlan,
    opts: &ModelPrintOpts,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires emitted.fun_id == shape.fun_id && obs_plan.fun_id == shape.fun_id
    requires obs_labels_no_hash_ordinals(obs_plan)
    ensures true
{
    // 1. Print every loop-head `ghost fn f::'label` first.
    for i in 0usize..emitted.loop_models.len() {
        let lm = &emitted.loop_models[i];
        let reg_idx = i + 1usize;
        if reg_idx < shape.regions.len() {
            if let Option::Some(lsig) = &shape.regions[reg_idx].loop_sig {
                print_loop_model(env, arena, lsig, lm, obs_plan, opts, out)?;
                out.write_char('\n')?;
                continue;
            }
        }
        let fallback_sig = LoopModelSig {
            head_block: lm.head_block,
            loop_name: lm.loop_name.clone(),
            label_path: Vec::new(),
            is_callable_in_source: lm.is_callable_in_source,
            fn_params: Vec::new(),
            old_snapshots: Vec::new(),
            loop_locals: Vec::new(),
            ret_parts: Vec::new(),
            framed_clauses: Vec::new(),
            written_invs: Vec::new(),
            decreases: Option::None,
            partiality: shape.partiality,
        };
        print_loop_model(env, arena, &fallback_sig, lm, obs_plan, opts, out)?;
        out.write_char('\n')?;
    }

    // 2. Print the entry `ghost fn f(..)` (`f::Obs` is internal and never printed).
    out.write_str("ghost fn ")?;
    write_model_name(&shape.fun_name, out)?;
    out.write_char('(')?;
    let mut param_names: Vec<String> = Vec::new();
    let mut printed_any = false;
    if shape.partiality.has_div() {
        out.write_str("fuel: Nat")?;
        param_names.push(String::from_str("fuel"));
        printed_any = true;
    }
    for i in 0usize..shape.fn_params.len() {
        if printed_any {
            out.write_str(", ")?;
        }
        write_model_param(&shape.fn_params[i], out)?;
        param_names.push(model_param_binder_name(&shape.fn_params[i]));
        printed_any = true;
    }
    out.write_str(") -> ")?;
    write_partiality_ret(shape.ret_parts.as_slice(), shape.partiality, out)?;
    out.write_str("\n{\n")?;

    if opts.show_proofs {
        let labels = collect_region_ob_labels(obs_plan, 0u32);
        if !labels.is_empty() {
            write_spaces(opts.indent_width, out)?;
            let comment = ProofComment {
                pos: ProofCommentPos::LineAbove,
                labels,
            };
            print_proof_comment(&comment, out)?;
            out.write_char('\n')?;
        }
    }

    write_spaces(opts.indent_width, out)?;
    match &emitted.gen_decl.payload {
        DeclPayload::Def { val, hints: _ } => {
            if arena.has_term(*val) {
                let mut ctx = DelabCtx::new(DelabCfg::for_model(opts.indent_width));
                let body = peel_def_body_lams(arena, *val, param_names.as_slice(), &mut ctx);
                delab_term(env, arena, &mut ctx, body, Prec::Min, out)?;
            } else {
                out.write_str("()")?;
            }
        }
        _ => {
            out.write_str("()")?;
        }
    }
    out.write_str("\n}\n")
}

/// Convenience wrapper rendering `print_fun_model` into a freshly allocated `String`.
pub fn fun_model_to_string(
    env: &Env,
    arena: &TermArena,
    shape: &FunModelShape,
    emitted: &EmittedFunModel,
    obs_plan: &FunObsPlan,
    opts: &ModelPrintOpts,
) -> (s: String) with Alloc
    requires emitted.fun_id == shape.fun_id && obs_plan.fun_id == shape.fun_id
    requires obs_labels_no_hash_ordinals(obs_plan)
    ensures true
{
    let mut out = String::new();
    let _ = print_fun_model(env, arena, shape, emitted, obs_plan, opts, &mut out);
    out
}

/// Formats a single `// by <lbl_1>, <lbl_2>` proof comment into `out`.
pub fn print_proof_comment<W: Write>(
    comment: &ProofComment,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires comment.labels.len() >= 1usize
    requires forall i in 0usize..comment.labels.len() {
        has_no_hash_ordinal(ob_label_text_spec(&comment.labels[i]))
    }
    ensures true
{
    if comment.pos == ProofCommentPos::EndOfLine {
        out.write_str("  ")?;
    }
    out.write_str("// by ")?;
    for i in 0usize..comment.labels.len() {
        if i > 0usize {
            out.write_str(", ")?;
        }
        comment.labels[i].format_label(out)?;
    }
    Result::Ok(())
}

/// Prints the generated `main::model` (`MainModel`) summary for `tlc show --model main`.
pub fn print_main_model<W: Write>(
    env: &Env,
    arena: &TermArena,
    main_shape: &MainModelShape,
    emitted: &EmittedMainModel,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires emitted.main_fun == main_shape.main_fun
    ensures true
{
    out.write_str("ghost const ")?;
    write_model_name(&main_shape.model_name, out)?;
    out.write_str(": MainModel = ")?;
    match &emitted.decl.payload {
        DeclPayload::Def { val, hints: _ } => {
            if arena.has_term(*val) {
                let mut ctx = DelabCtx::new(DelabCfg::for_model(4usize));
                delab_term(env, arena, &mut ctx, *val, Prec::Min, out)?;
            } else {
                out.write_str("MainModel { .. }")?;
            }
        }
        _ => {
            out.write_str("MainModel { .. }")?;
        }
    }
    out.write_str(";  // ")?;
    if main_shape.returns_exit_code {
        out.write_str("exit: u8, hash: ")?;
    } else {
        out.write_str("exit: 0u8, hash: ")?;
    }
    format_short_hash(emitted.decl_hash.as_digest(), out)?;
    out.write_char('\n')
}

/// Formats `tlc --leaves` rows as `path:line:col  <ObLabel>  <status>  <needs>` sorted by source
/// location, with zero `#k` positional ordinals.
pub fn format_leaves_listing<W: Write>(
    rows: &[LeafRow],
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires forall i in 0usize..rows.len() {
        has_no_hash_ordinal(ob_label_text_spec(&rows[i].label))
    }
    ensures true
{
    let n = rows.len();
    let mut prev_idx: Option<usize> = Option::None;
    for _step in 0usize..n {
        let mut best: Option<usize> = Option::None;
        for j in 0usize..n {
            let after_prev = match prev_idx {
                Option::None => true,
                Option::Some(p) => leaf_row_lt(rows, p, j),
            };
            if after_prev {
                let is_better = match best {
                    Option::None => true,
                    Option::Some(b) => leaf_row_lt(rows, j, b),
                };
                if is_better {
                    best = Option::Some(j);
                }
            }
        }
        let Option::Some(cur) = best else {
            break;
        };
        let row = &rows[cur];
        out.write_str(row.path.as_str())?;
        out.write_char(':')?;
        fmt_u64_dec(row.span.line as u64, out)?;
        out.write_char(':')?;
        fmt_u64_dec(row.span.col as u64, out)?;
        out.write_str("  ")?;
        row.label.format_label(out)?;
        out.write_str("  ")?;
        out.write_str(row.status.copy().as_str())?;
        out.write_str("  ")?;
        out.write_str(row.needs.as_str())?;
        if row.is_body_dependent {
            out.write_str("  [body]")?;
        }
        if row.is_conditional {
            out.write_str("  [conditional]")?;
        }
        out.write_char('\n')?;
        prev_idx = Option::Some(cur);
    }
    Result::Ok(())
}

// ---- Printer Option & Status Laws -------------------------------------------------------------------

/// Default `tlc show --model` omits `// by` comments; `--proofs` enables them.
#[simp]
pub law model_print_opts_proofs_flag()
    ensures !ModelPrintOpts::default_model().show_proofs
        && ModelPrintOpts::with_proofs().show_proofs
    by crush([ModelPrintOpts::default_model, ModelPrintOpts::with_proofs]);

/// Every `LeafStatus` renders to a non-empty canonical status word.
#[simp]
pub law leaf_status_str_nonempty(st: LeafStatus)
    ensures !st.as_str().is_empty()
    by crush([LeafStatus::as_str]);
