//! `#[kernel("...")]` binding metadata, proof telemetry structs, and Tactile-side explicit
//! Lean 4 term-mode `hCoreEq` proof-term synthesizer (`compiler/driver/prove_synth.tl`).
//!
//! Machine-safety proving and concrete refutation now live strictly on `Core0`
//! (`compiler::model::core_safety`); zero HIR expression refuter code remains here.

use compiler::front::lex::Span;
use compiler::front::parse::{
    AstArena, AttrArgAst, AttrAst, DeclIdent, ExprKind, Item, ItemKind, LitAst, PathSegKind,
    RetTypeAst, TypeId, TypeKind,
};
use door::types::SourceSpan;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use term::names::{Name, NameComponent};

// ---- User-Crate `#[kernel("...")]` Ghost Function Extraction ----------------------------------------

/// Extracted user-crate `#[kernel("<lean_name>")]` ghost function binding.
pub struct KernelFnBinding {
    /// Tactile-side function identifier.
    pub tl_name: String,
    /// Target Lean 4 constant name extracted from `#[kernel("<lean_name>")]`.
    pub lean_name: String,
    /// Syntactic parameter type strings in declaration order.
    pub param_tys: Vec<String>,
    /// Syntactic return type string (`"()"` when omitted).
    pub ret_ty: String,
}

impl Drop for KernelFnBinding {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let KernelFnBinding { tl_name, lean_name, param_tys, ret_ty } = self;
        let _ = (tl_name, lean_name, param_tys, ret_ty);
    }
}

fn is_ascii_ws(b: u8) -> bool {
    b == 32u8 || b == 9u8 || b == 10u8 || b == 13u8
}

fn slice_span_trimmed(src: &str, sp: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let mut lo = sp.lo as usize;
    let mut hi = sp.hi as usize;
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    while lo < hi && is_ascii_ws(bs[lo])
        decreases hi - lo
    {
        lo += 1usize;
    }
    while hi > lo && is_ascii_ws(bs[hi - 1usize])
        decreases hi - lo
    {
        hi -= 1usize;
    }
    if lo >= hi {
        return String::new();
    }
    let mut out: Vec<u8> = Vec::with_capacity(hi - lo);
    out.extend_from_slice(bs.sub_slice(lo, hi));
    match String::from_utf8(out) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

fn strip_raw_ident_prefix(s: String) -> String with Alloc {
    let bs = s.as_bytes();
    if bs.len() >= 2usize && bs[0usize] == b'r' && bs[1usize] == b'#' {
        let mut out: Vec<u8> = Vec::with_capacity(bs.len() - 2usize);
        out.extend_from_slice(bs.sub_slice(2usize, bs.len()));
        match String::from_utf8(out) {
            Result::Ok(t) => t,
            Result::Err(_) => s,
        }
    } else {
        s
    }
}

fn unquote_attr_str_lit(src: &str, sp: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo + 2usize > hi || hi > bs.len() {
        return String::new();
    }
    // Raw string literal: r#"..."#
    if bs[lo] == b'r' {
        let mut p = lo + 1usize;
        while p < hi && bs[p] == b'#'
            decreases hi - p
        {
            p += 1usize;
        }
        let hashes = p - (lo + 1usize);
        if p < hi && bs[p] == b'"' && hi >= p + 2usize + hashes {
            let mut out: Vec<u8> = Vec::with_capacity(hi - (p + 2usize + hashes));
            out.extend_from_slice(bs.sub_slice(p + 1usize, hi - 1usize - hashes));
            return match String::from_utf8(out) {
                Result::Ok(s) => s,
                Result::Err(_) => String::new(),
            };
        }
        return String::new();
    }
    // Ordinary "..." string literal
    if bs[lo] != b'"' || bs[hi - 1usize] != b'"' {
        return slice_span_trimmed(src, sp);
    }
    let mut out = String::with_capacity(hi - lo);
    let mut i = lo + 1usize;
    let end = hi - 1usize;
    while i < end
        decreases end - i
    {
        if bs[i] == b'\\' && i + 1usize < end {
            let nx = bs[i + 1usize];
            if nx == b'n' {
                out.push('\n');
            } else if nx == b't' {
                out.push('\t');
            } else if nx == b'r' {
                out.push('\r');
            } else if nx == b'\\' {
                out.push('\\');
            } else if nx == b'"' {
                out.push('"');
            } else if nx == b'0' {
                out.push('\0');
            } else {
                out.push(nx as char);
            }
            i += 2usize;
        } else {
            out.push(bs[i] as char);
            i += 1usize;
        }
    }
    out
}

fn extract_kernel_attr_lean_name(
    src: &str,
    ast: &AstArena,
    attrs: IdRange<AttrAst>,
) -> Option<String> with Alloc {
    for i in 0u32..attrs.len() {
        let aid = attrs.at(i);
        let Option::Some(attr) = ast.attrs.get(aid) else {
            continue;
        };
        if attr.path.segs.len() == 0usize {
            continue;
        }
        let last_seg = attr.path.segs[attr.path.segs.len() - 1usize];
        let is_kernel = match last_seg {
            PathSegKind::Ident(sp) => slice_span_trimmed(src, sp).as_str() == "kernel",
            _ => false,
        };
        if !is_kernel {
            continue;
        }
        let Option::Some(args) = &attr.args else {
            continue;
        };
        if args.len() == 0usize {
            continue;
        }
        if let AttrArgAst::Pos(eid) = &args[0usize] {
            if let Option::Some(ex) = ast.exprs.get(*eid) {
                let lean_name = match &ex.kind {
                    ExprKind::Lit(LitAst::Str(sp)) => unquote_attr_str_lit(src, *sp),
                    ExprKind::Lit(LitAst::RawStr { span, .. }) => unquote_attr_str_lit(src, *span),
                    _ => String::new(),
                };
                if !lean_name.is_empty() {
                    return Option::Some(lean_name);
                }
            }
        }
    }
    Option::None
}

fn tl_elem_ty_to_lean_name(raw: &str) -> String with Alloc {
    if raw == "u64" {
        String::from_str("UInt64")
    } else if raw == "u32" {
        String::from_str("UInt32")
    } else if raw == "u16" {
        String::from_str("UInt16")
    } else if raw == "u8" {
        String::from_str("UInt8")
    } else if raw == "usize" || raw == "Nat" {
        String::from_str("Nat")
    } else if raw == "i64" || raw == "isize" {
        String::from_str("Int64")
    } else if raw == "i32" {
        String::from_str("Int32")
    } else if raw == "bool" {
        String::from_str("Bool")
    } else if raw == "()" {
        String::from_str("Unit")
    } else {
        String::from_str(raw)
    }
}

fn ast_elem_type_to_lean_name(src: &str, ast: &AstArena, tid: TypeId) -> String with Alloc {
    let Option::Some(ty) = ast.types.get(tid) else {
        return String::from_str("Unit");
    };
    let raw = slice_span_trimmed(src, ty.span);
    tl_elem_ty_to_lean_name(raw.as_str())
}

fn ast_type_to_string(src: &str, ast: &AstArena, tid: TypeId) -> String with Alloc {
    let Option::Some(ty) = ast.types.get(tid) else {
        return String::from_str("()");
    };
    match &ty.kind {
        TypeKind::Tuple(elems) => {
            if elems.len() == 0usize {
                return String::from_str("()");
            }
        }
        TypeKind::Ref { inner, .. } => {
            if let Option::Some(in_ty) = ast.types.get(*inner) {
                if let TypeKind::Slice(elem) = &in_ty.kind {
                    let elem_lean = ast_elem_type_to_lean_name(src, ast, *elem);
                    let mut out = String::from_str("List ");
                    out.push_str(elem_lean.as_str());
                    return out;
                }
            }
        }
        TypeKind::Slice(elem) => {
            let elem_lean = ast_elem_type_to_lean_name(src, ast, *elem);
            let mut out = String::from_str("List ");
            out.push_str(elem_lean.as_str());
            return out;
        }
        _ => {}
    }
    let s = slice_span_trimmed(src, ty.span);
    if s.is_empty() {
        String::from_str("()")
    } else if s.as_str() == "usize" {
        String::from_str("Nat")
    } else {
        s
    }
}

fn ast_ret_type_to_string(
    src: &str,
    ast: &AstArena,
    ret: &Option<RetTypeAst>,
) -> String with Alloc {
    match ret {
        Option::None => String::from_str("()"),
        Option::Some(RetTypeAst::Unnamed(tid)) => ast_type_to_string(src, ast, *tid),
        Option::Some(RetTypeAst::Named(parts, _)) => {
            if parts.len() == 0usize {
                String::from_str("()")
            } else if parts.len() == 1usize {
                ast_type_to_string(src, ast, parts[0usize].ty)
            } else {
                let mut out = String::from_str("(");
                for pi in 0usize..parts.len() {
                    if pi > 0usize {
                        out.push_str(", ");
                    }
                    let ps = ast_type_to_string(src, ast, parts[pi].ty);
                    out.push_str(ps.as_str());
                }
                out.push(')');
                out
            }
        }
    }
}

/// Scans `ast` for every `ItemKind::Fn` carrying a `#[kernel("<lean_name>")]` attribute and
/// returns its Tactile name, Lean constant name, parameter types, and return type.
pub fn collect_kernel_fn_bindings(src: &str, ast: &AstArena) -> Vec<KernelFnBinding> with Alloc {
    let mut out: Vec<KernelFnBinding> = Vec::new();
    for ii in 0usize..ast.items.len() {
        let iid = Id::<Item>::from_raw(u32::truncate(ii));
        let Option::Some(it) = ast.items.get(iid) else {
            continue;
        };
        if it.span.file.index() != 0u32 {
            continue;
        }
        if let ItemKind::Fn(fn_item) = &it.kind {
            if let Option::Some(lean_name) = extract_kernel_attr_lean_name(src, ast, it.meta.attrs) {
                let DeclIdent::Ident(name_sp) = fn_item.name else {
                    continue;
                };
                let tl_name = strip_raw_ident_prefix(slice_span_trimmed(src, name_sp));
                if tl_name.is_empty() {
                    continue;
                }
                let mut param_tys: Vec<String> = Vec::with_capacity(fn_item.params.params.len());
                for pi in 0usize..fn_item.params.params.len() {
                    param_tys.push(ast_type_to_string(src, ast, fn_item.params.params[pi].ty));
                }
                let ret_ty = ast_ret_type_to_string(src, ast, &fn_item.tail.ret);
                out.push(KernelFnBinding {
                    tl_name,
                    lean_name,
                    param_tys,
                    ret_ty,
                });
            }
        }
    }
    out
}

// ---- Structured Soundness Refutation & Proof Telemetry Records --------------------------------------

/// Concrete refutation produced when an obligation or left-to-right `spec_wf` site is satisfiably
/// violated under its active hypotheses.
pub struct Refutation {
    /// Stable anchor `<fn>.<kind>(<anchor>)`.
    pub anchor: String,
    /// Human-readable counterexample summary.
    pub witness: String,
    /// Offending source span.
    pub span: SourceSpan,
}

impl Drop for Refutation {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Refutation { anchor, witness, span: _ } = self;
        let _ = (anchor, witness);
    }
}

/// Summary statistics for one unit's proving and kernel proof-term synthesis pass.
pub struct ProveStats {
    pub obligations_total: usize,
    pub laws_total: usize,
    pub thms_emitted: usize,
    pub hyps_total: usize,
    pub hyps_pruned: usize,
    pub tactic_steps_total: u64,
    pub ob_times_ns: Vec<u64>,
    pub refutations: Vec<Refutation>,
}

impl Drop for ProveStats {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ProveStats {
            obligations_total: _,
            laws_total: _,
            thms_emitted: _,
            hyps_total: _,
            hyps_pruned: _,
            tactic_steps_total: _,
            ob_times_ns,
            refutations,
        } = self;
        let _ = (ob_times_ns, refutations);
    }
}

impl ProveStats {
    pub fn new() -> ProveStats {
        ProveStats {
            obligations_total: 0usize,
            laws_total: 0usize,
            thms_emitted: 0usize,
            hyps_total: 0usize,
            hyps_pruned: 0usize,
            tactic_steps_total: 0u64,
            ob_times_ns: Vec::new(),
            refutations: Vec::new(),
        }
    }
}


pub fn name_to_string(nm: &Name) -> String with Alloc {
    let mut out = String::new();
    let cs = nm.components();
    for i in 0usize..cs.len() {
        if i > 0usize {
            out.push_str("::");
        }
        match &cs[i] {
            NameComponent::Str(s) => out.push_str(s.as_str()),
            NameComponent::Num(n) => push_u64_dec(&mut out, *n),
        }
    }
    out
}

pub fn push_u64_dec(out: &mut String, v: u64) with Alloc {
    crate::a64_mono::mono_push_u64_dec(out, v);
}


// ---- Tactile-Synthesized Explicit Term-Mode CIC Proof-Term Builder for `hCoreEq` ----------------------
// Zero Lean `omega` / zero Lean `simp` re-search; zero hardcoded function or spec names.

/// Structural contract proof shape supported by `synthesize_tactile_contract_proof_lean`.
pub enum TactileContractProofKind {
    /// Acyclic branch-guarded `UInt64` contract (e.g. `if a < b { ... } else if c > d { ... } else { ... }`).
    BranchGuards,
    /// Counted `while` loop over a slice (`&[u32]` / `&[u64]`) with `invariant` and `decreases`.
    CountedWhileLoop,
}

impl Copy for TactileContractProofKind {
    open(pub) fn copy(&self) -> (r: TactileContractProofKind) ensures r == *self {
        match self {
            TactileContractProofKind::BranchGuards => TactileContractProofKind::BranchGuards,
            TactileContractProofKind::CountedWhileLoop => TactileContractProofKind::CountedWhileLoop,
        }
    }
}

impl Clone for TactileContractProofKind {
    open(pub) fn clone(&self) -> (c: TactileContractProofKind) ensures c == *self {
        self.copy()
    }
}

impl Eq for TactileContractProofKind {
    open(pub) fn eq(&self, other: &TactileContractProofKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (TactileContractProofKind::BranchGuards, TactileContractProofKind::BranchGuards)
            | (TactileContractProofKind::CountedWhileLoop, TactileContractProofKind::CountedWhileLoop) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([TactileContractProofKind::eq]);
}

/// One conditional branch guard `if <lhs_param> <op_str> <rhs_param> { <ret_param> }`.
pub struct TactileBranchGuard {
    pub lhs_param: String,
    pub rhs_param: String,
    pub op_str: String,
    pub ret_param: String,
}

impl Drop for TactileBranchGuard {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let TactileBranchGuard { lhs_param, rhs_param, op_str, ret_param } = self;
        let _ = (lhs_param, rhs_param, op_str, ret_param);
    }
}

impl Clone for TactileBranchGuard {
    effect E = Alloc;
    fn clone(&self) -> (c: TactileBranchGuard) with Alloc {
        TactileBranchGuard {
            lhs_param: self.lhs_param.clone(),
            rhs_param: self.rhs_param.clone(),
            op_str: self.op_str.clone(),
            ret_param: self.ret_param.clone(),
        }
    }
}

/// Iteration direction of a counted slice `while` loop (`extract_tactile_loop_proof_meta`).
pub enum TactileLoopDir {
    /// Backward countdown from `xs.len()` toward `0` (e.g. `while n > 0 { ...; n -= 1; }`).
    BackwardDec,
    /// Forward count-up from `0` toward `xs.len()` (e.g. `while i < n { ...; i += 1; }`).
    ForwardInc,
}

impl Copy for TactileLoopDir {
    open(pub) fn copy(&self) -> (r: TactileLoopDir) ensures r == *self {
        match self {
            TactileLoopDir::BackwardDec => TactileLoopDir::BackwardDec,
            TactileLoopDir::ForwardInc => TactileLoopDir::ForwardInc,
        }
    }
}

impl Clone for TactileLoopDir {
    open(pub) fn clone(&self) -> (c: TactileLoopDir) ensures c == *self {
        self.copy()
    }
}

impl Eq for TactileLoopDir {
    open(pub) fn eq(&self, other: &TactileLoopDir) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (TactileLoopDir::BackwardDec, TactileLoopDir::BackwardDec)
            | (TactileLoopDir::ForwardInc, TactileLoopDir::ForwardInc) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([TactileLoopDir::eq]);
}

/// Accumulator binary operation updated each iteration of a counted slice `while` loop.
pub enum TactileLoopAccumOp {
    /// No accumulator (e.g. early-exit index search / prefix trim).
    None,
    /// Wrapping unsigned addition (`acc = acc.wrapping_add(xs[i] as u64)`).
    WrapAdd,
    /// Bitwise XOR (`acc = acc ^ (xs[i] as u64)`).
    WrapXor,
    /// Bitwise OR (`acc = acc | (xs[i] as u64)`).
    WrapOr,
    /// Bitwise AND (`acc = acc & (xs[i] as u64)`).
    WrapAnd,
}

impl Copy for TactileLoopAccumOp {
    open(pub) fn copy(&self) -> (r: TactileLoopAccumOp) ensures r == *self {
        match self {
            TactileLoopAccumOp::None => TactileLoopAccumOp::None,
            TactileLoopAccumOp::WrapAdd => TactileLoopAccumOp::WrapAdd,
            TactileLoopAccumOp::WrapXor => TactileLoopAccumOp::WrapXor,
            TactileLoopAccumOp::WrapOr => TactileLoopAccumOp::WrapOr,
            TactileLoopAccumOp::WrapAnd => TactileLoopAccumOp::WrapAnd,
        }
    }
}

impl Clone for TactileLoopAccumOp {
    open(pub) fn clone(&self) -> (c: TactileLoopAccumOp) ensures c == *self {
        self.copy()
    }
}

impl Eq for TactileLoopAccumOp {
    open(pub) fn eq(&self, other: &TactileLoopAccumOp) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (TactileLoopAccumOp::None, TactileLoopAccumOp::None)
            | (TactileLoopAccumOp::WrapAdd, TactileLoopAccumOp::WrapAdd)
            | (TactileLoopAccumOp::WrapXor, TactileLoopAccumOp::WrapXor)
            | (TactileLoopAccumOp::WrapOr, TactileLoopAccumOp::WrapOr)
            | (TactileLoopAccumOp::WrapAnd, TactileLoopAccumOp::WrapAnd) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([TactileLoopAccumOp::eq]);
}

/// General metadata describing a verified function's contract, branch guards, or counted `while`
/// loop (`invariant` + `decreases` + `#[kernel("...")]` specs) for Tactile-side explicit CIC
/// proof-term synthesis (zero hardcoded function/spec names).
pub struct TactileLoopProofMeta {
    pub kind: TactileContractProofKind,
    pub fn_name: String,
    pub param_names: Vec<String>,
    pub ret_name: String,
    pub req_expr_lean: String,
    pub ens_expr_lean: String,
    pub kernel_top_const: String,
    pub kernel_prefix_const: String,
    /// Deprecated/empty; retained temporarily until Stage 2B removes it from `pcc_emit.tl`/`a64_opt_cert.tl`.
    pub elem_lookup_const: String,
    pub loop_var: String,
    pub slice_param: String,
    pub elem_zero_lit: String,
    pub branches: Vec<TactileBranchGuard>,
    pub default_ret_param: String,
    pub loop_dir: TactileLoopDir,
    pub accum_op: TactileLoopAccumOp,
    pub accum_init: u64,
    pub early_exit_eq_val: Option<u64>,
}

impl Drop for TactileLoopProofMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let TactileLoopProofMeta {
            kind: _,
            fn_name,
            param_names,
            ret_name,
            req_expr_lean,
            ens_expr_lean,
            kernel_top_const,
            kernel_prefix_const,
            elem_lookup_const,
            loop_var,
            slice_param,
            elem_zero_lit,
            branches,
            default_ret_param,
            loop_dir: _,
            accum_op: _,
            accum_init: _,
            early_exit_eq_val: _,
        } = self;
        let _ = (
            fn_name,
            param_names,
            ret_name,
            req_expr_lean,
            ens_expr_lean,
            kernel_top_const,
            kernel_prefix_const,
            elem_lookup_const,
            loop_var,
            slice_param,
            elem_zero_lit,
            branches,
            default_ret_param,
        );
    }
}

fn push_spaces(out: &mut String, n: usize) with Alloc {
    for _ in 0usize..n {
        out.push(' ');
    }
}

fn emit_branch_eq_chain(out: &mut String, neg_count: usize, pos_idx: Option<usize>) with Alloc {
    let mut parts: Vec<String> = Vec::with_capacity(neg_count + 1usize);
    for i in 0usize..neg_count {
        let mut s = String::from_str("ite_eq_right hn");
        push_u64_dec(&mut s, i as u64);
        parts.push(s);
    }
    if let Option::Some(pi) = pos_idx {
        let mut s = String::from_str("ite_eq_left h");
        push_u64_dec(&mut s, pi as u64);
        parts.push(s);
    }
    if parts.is_empty() {
        out.push_str("Eq.refl _");
        return;
    }
    let mut acc = parts[0usize].clone();
    for i in 1usize..parts.len() {
        let mut next_acc = String::from_str("Eq.trans (");
        next_acc.push_str(acc.as_str());
        next_acc.push_str(") (");
        next_acc.push_str(parts[i].as_str());
        next_acc.push(')');
        acc = next_acc;
    }
    out.push_str(acc.as_str());
}

fn emit_branch_cases_lean(
    out: &mut String,
    branches: &[TactileBranchGuard],
    def_r: &str,
    core_app: &str,
    spec_app: &str,
    idx: usize,
    indent: usize,
) with Alloc
    decreases branches.len() - idx
{
    if idx >= branches.len() {
        push_spaces(out, indent);
        out.push_str("@Eq.trans UInt64 (");
        out.push_str(core_app);
        out.push_str(") ");
        out.push_str(def_r);
        out.push_str(" (");
        out.push_str(spec_app);
        out.push_str(")\n");
        push_spaces(out, indent + 2usize);
        out.push('(');
        emit_branch_eq_chain(out, idx, Option::None);
        out.push_str(")\n");
        push_spaces(out, indent + 2usize);
        out.push_str("(Eq.symm (");
        emit_branch_eq_chain(out, idx, Option::None);
        out.push_str("))");
        return;
    }
    let b = &branches[idx];
    push_spaces(out, indent);
    out.push_str("Decidable.byCases (p := ");
    out.push_str(b.lhs_param.as_str());
    out.push(' ');
    out.push_str(b.op_str.as_str());
    out.push(' ');
    out.push_str(b.rhs_param.as_str());
    out.push_str(")\n");
    push_spaces(out, indent + 2usize);
    out.push_str("(fun h");
    push_u64_dec(out, idx as u64);
    out.push_str(" =>\n");
    push_spaces(out, indent + 4usize);
    out.push_str("@Eq.trans UInt64 (");
    out.push_str(core_app);
    out.push_str(") ");
    out.push_str(b.ret_param.as_str());
    out.push_str(" (");
    out.push_str(spec_app);
    out.push_str(")\n");
    push_spaces(out, indent + 6usize);
    out.push('(');
    emit_branch_eq_chain(out, idx, Option::Some(idx));
    out.push_str(")\n");
    push_spaces(out, indent + 6usize);
    out.push_str("(Eq.symm (");
    emit_branch_eq_chain(out, idx, Option::Some(idx));
    out.push_str(")))\n");
    push_spaces(out, indent + 2usize);
    out.push_str("(fun hn");
    push_u64_dec(out, idx as u64);
    out.push_str(" =>\n");
    emit_branch_cases_lean(out, branches, def_r, core_app, spec_app, idx + 1usize, indent + 4usize);
    out.push(')');
}

/// Synthesizes an explicit, strictly term-mode Lean 4 CIC proof term for a function's contract
/// (`hCoreEq` / `post_proof`), eliminating Lean `omega` and `simp` re-search!
///
/// - For `TactileContractProofKind::BranchGuards`: supports ANY `N` in `1..=8` `UInt64` parameters
///   and ANY `M >= 1` branch guards; emits explicit recursive `Decidable.byCases` + `ite_eq_left` /
///   `ite_eq_right` / `Eq.trans` / `Eq.symm` terms.
/// - For `TactileContractProofKind::CountedWhileLoop`: supports BOTH backward early-exit slice loops
///   and forward accumulating slice loops using standard Lean 4 `xs[k]?` (`List.getElem?`) via
///   explicit `@Nat.rec` / `@Option.casesOn` / `Decidable.byCases` / `congrArg` induction terms.
/// - ZERO `omega`, ZERO `simp`, ZERO deprecated `if_pos`/`if_neg`, ZERO custom axioms, ZERO
///   hardcoded function or spec names.
pub fn synthesize_tactile_contract_proof_lean(meta: &TactileLoopProofMeta) -> Option<String> with Alloc {
    if meta.fn_name.is_empty() {
        return Option::None;
    }
    let pfx = meta.fn_name.as_str();
    match meta.kind {
        TactileContractProofKind::BranchGuards => {
            if meta.param_names.is_empty()
                || meta.param_names.len() > 8usize
                || meta.branches.is_empty()
                || meta.kernel_top_const.is_empty()
            {
                return Option::None;
            }
            let rn = if meta.ret_name.is_empty() { "r" } else { meta.ret_name.as_str() };
            let def_r = meta.default_ret_param.as_str();
            let req_s = if meta.req_expr_lean.is_empty() { "True" } else { meta.req_expr_lean.as_str() };

            let mut param_list = String::new();
            for pi in 0usize..meta.param_names.len() {
                if pi > 0usize {
                    param_list.push(' ');
                }
                param_list.push_str(meta.param_names[pi].as_str());
            }

            let mut core_app = String::from_str(pfx);
            core_app.push_str("_coreSym ");
            core_app.push_str(param_list.as_str());

            let mut spec_app = meta.kernel_top_const.clone();
            spec_app.push(' ');
            spec_app.push_str(param_list.as_str());

            let mut out = String::new();
            out.push_str("-- Tactile-synthesized explicit term-mode CIC proof (zero omega, zero simp)\n");
            out.push_str("def ");
            out.push_str(pfx);
            out.push_str("_coreSym (");
            out.push_str(param_list.as_str());
            out.push_str(" : UInt64) : UInt64 :=\n  ");
            for bi in 0usize..meta.branches.len() {
                let b = &meta.branches[bi];
                if bi > 0usize {
                    out.push_str(" else ");
                }
                out.push_str("if ");
                out.push_str(b.lhs_param.as_str());
                out.push(' ');
                out.push_str(b.op_str.as_str());
                out.push(' ');
                out.push_str(b.rhs_param.as_str());
                out.push_str(" then ");
                out.push_str(b.ret_param.as_str());
            }
            out.push_str(" else ");
            out.push_str(def_r);
            out.push_str("\n\n");

            out.push_str("theorem ");
            out.push_str(pfx);
            out.push_str("_tactile_cic_post (");
            out.push_str(param_list.as_str());
            out.push_str(" : UInt64) (_hReq : ");
            out.push_str(req_s);
            out.push_str(") :\n    let ");
            out.push_str(rn);
            out.push_str(" := ");
            out.push_str(core_app.as_str());
            out.push_str("\n    ");
            out.push_str(rn);
            out.push_str(" = ");
            out.push_str(spec_app.as_str());
            out.push_str(" :=\n");
            emit_branch_cases_lean(
                &mut out,
                meta.branches.as_slice(),
                def_r,
                core_app.as_str(),
                spec_app.as_str(),
                0usize,
                2usize,
            );
            out.push('\n');
            Option::Some(out)
        }
        TactileContractProofKind::CountedWhileLoop => {
            if meta.kernel_prefix_const.is_empty() || meta.kernel_top_const.is_empty() {
                return Option::None;
            }
            let sp = if meta.slice_param.is_empty() { "xs" } else { meta.slice_param.as_str() };
            let lv = if meta.loop_var.is_empty() { "n" } else { meta.loop_var.as_str() };
            let pref_c = meta.kernel_prefix_const.as_str();
            let top_c = meta.kernel_top_const.as_str();

            match meta.loop_dir {
                TactileLoopDir::BackwardDec => {
                    let Option::Some(exit_val) = meta.early_exit_eq_val else {
                        return Option::None;
                    };
                    let mut val_s = String::new();
                    push_u64_dec(&mut val_s, exit_val);
                    let c_lit = val_s.as_str();

                    let mut out = String::new();
                    out.push_str("-- Tactile-synthesized explicit term-mode Nat.rec loop-invariant proof (zero omega, zero simp)\n");
                    out.push_str("def ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop (");
                    out.push_str(sp);
                    out.push_str(" : List UInt32) : Nat → Nat\n");
                    out.push_str("  | 0 => 0\n");
                    out.push_str("  | kIdx + 1 =>\n");
                    out.push_str("    match ");
                    out.push_str(sp);
                    out.push_str("[kIdx]? with\n");
                    out.push_str("    | some vElem => if vElem.toNat == ");
                    out.push_str(c_lit);
                    out.push_str(" then ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1\n");
                    out.push_str("    | none => 0\n\n");

                    out.push_str("theorem ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop_inv (");
                    out.push_str(sp);
                    out.push_str(" : List UInt32) (");
                    out.push_str(lv);
                    out.push_str(" : Nat) :\n    ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(lv);
                    out.push_str(" = ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(lv);
                    out.push_str(" ∧ ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(lv);
                    out.push_str(" ≤ ");
                    out.push_str(lv);
                    out.push_str(" :=\n");
                    out.push_str("  @Nat.rec\n    (fun kIdx => ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx = ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" kIdx ∧ ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx ≤ kIdx)\n");
                    out.push_str("    (And.intro (Eq.refl 0) (Nat.le_refl 0))\n");
                    out.push_str("    (fun kIdx ihStep =>\n      @Option.casesOn UInt32\n");
                    out.push_str("        (fun oOpt =>\n          (match oOpt with\n           | some vElem => if vElem.toNat == ");
                    out.push_str(c_lit);
                    out.push_str(" then ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1\n           | none => 0) =\n          (match oOpt with\n           | some vElem => if vElem.toNat == ");
                    out.push_str(c_lit);
                    out.push_str(" then ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1\n           | none => 0) ∧\n          (match oOpt with\n           | some vElem => if vElem.toNat == ");
                    out.push_str(c_lit);
                    out.push_str(" then ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1\n           | none => 0) ≤ kIdx + 1)\n        (");
                    out.push_str(sp);
                    out.push_str("[kIdx]?)\n        (And.intro (Eq.refl 0) (Nat.zero_le (kIdx + 1)))\n");
                    out.push_str("        (fun vElem =>\n          Decidable.byCases (p := (vElem.toNat == ");
                    out.push_str(c_lit);
                    out.push_str(") = true)\n            (fun hz =>\n              @Eq.ndrec Bool true\n");
                    out.push_str("                (fun bCond =>\n                  (if bCond = true then ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1) =\n                  (if bCond = true then ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1) ∧\n                  (if bCond = true then ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1) ≤ kIdx + 1)\n");
                    out.push_str("                (And.intro ihStep.1 (Nat.le_trans ihStep.2 (Nat.le_succ kIdx)))\n");
                    out.push_str("                (vElem.toNat == ");
                    out.push_str(c_lit);
                    out.push_str(")\n                (Eq.symm hz))\n");
                    out.push_str("            (fun hnz =>\n              @Eq.ndrec Bool false\n");
                    out.push_str("                (fun bCond =>\n                  (if bCond = true then ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1) =\n                  (if bCond = true then ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1) ∧\n                  (if bCond = true then ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx else kIdx + 1) ≤ kIdx + 1)\n");
                    out.push_str("                (And.intro (Eq.refl (kIdx + 1)) (Nat.le_refl (kIdx + 1)))\n");
                    out.push_str("                (vElem.toNat == ");
                    out.push_str(c_lit);
                    out.push_str(")\n                (Eq.symm (Bool.eq_false_iff.mpr hnz)))))\n    ");
                    out.push_str(lv);
                    out.push_str("\n\n");

                    out.push_str("theorem ");
                    out.push_str(pfx);
                    out.push_str("_tactile_cic_post (");
                    out.push_str(sp);
                    out.push_str(" : List UInt32) :\n    ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(".length = ");
                    out.push_str(top_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" ∧ ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(".length ≤ ");
                    out.push_str(sp);
                    out.push_str(".length :=\n  ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop_inv ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(".length\n");
                    Option::Some(out)
                }
                TactileLoopDir::ForwardInc => {
                    let op_s = match meta.accum_op {
                        TactileLoopAccumOp::WrapAdd => "+",
                        TactileLoopAccumOp::WrapXor => "^^^",
                        TactileLoopAccumOp::WrapOr => "|||",
                        TactileLoopAccumOp::WrapAnd => "&&&",
                        TactileLoopAccumOp::None => return Option::None,
                    };
                    let mut init_s = String::new();
                    push_u64_dec(&mut init_s, meta.accum_init);
                    let init_lit = init_s.as_str();

                    let mut out = String::new();
                    out.push_str("-- Tactile-synthesized explicit term-mode Nat.rec loop-invariant proof (zero omega, zero simp)\n");
                    out.push_str("def ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop (");
                    out.push_str(sp);
                    out.push_str(" : List UInt32) : Nat → UInt64\n");
                    out.push_str("  | 0 => ");
                    out.push_str(init_lit);
                    out.push_str("\n  | kIdx + 1 =>\n");
                    out.push_str("    match ");
                    out.push_str(sp);
                    out.push_str("[kIdx]? with\n");
                    out.push_str("    | some vElem => ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx ");
                    out.push_str(op_s);
                    out.push_str(" UInt64.ofNat vElem.toNat\n");
                    out.push_str("    | none => ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx\n\n");

                    out.push_str("theorem ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop_inv (");
                    out.push_str(sp);
                    out.push_str(" : List UInt32) (");
                    out.push_str(lv);
                    out.push_str(" : Nat) :\n    ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(lv);
                    out.push_str(" = ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(lv);
                    out.push_str(" :=\n");
                    out.push_str("  @Nat.rec\n    (fun kIdx => ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx = ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" kIdx)\n");
                    out.push_str("    (Eq.refl (");
                    out.push_str(init_lit);
                    out.push_str(" : UInt64))\n");
                    out.push_str("    (fun kIdx ihStep =>\n      @Option.casesOn UInt32\n");
                    out.push_str("        (fun oOpt =>\n          (match oOpt with\n           | some vElem => ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx ");
                    out.push_str(op_s);
                    out.push_str(" UInt64.ofNat vElem.toNat\n           | none => ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push_str(" kIdx) =\n          (match oOpt with\n           | some vElem => ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" kIdx ");
                    out.push_str(op_s);
                    out.push_str(" UInt64.ofNat vElem.toNat\n           | none => ");
                    out.push_str(pref_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" kIdx))\n        (");
                    out.push_str(sp);
                    out.push_str("[kIdx]?)\n        ihStep\n");
                    out.push_str("        (fun vElem => congrArg (fun aAcc => aAcc ");
                    out.push_str(op_s);
                    out.push_str(" UInt64.ofNat vElem.toNat) ihStep))\n    ");
                    out.push_str(lv);
                    out.push_str("\n\n");

                    out.push_str("theorem ");
                    out.push_str(pfx);
                    out.push_str("_tactile_cic_post (");
                    out.push_str(sp);
                    out.push_str(" : List UInt32) :\n    ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(".length = ");
                    out.push_str(top_c);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(" :=\n  ");
                    out.push_str(pfx);
                    out.push_str("_tactile_loop_inv ");
                    out.push_str(sp);
                    out.push(' ');
                    out.push_str(sp);
                    out.push_str(".length\n");
                    Option::Some(out)
                }
            }
        }
    }
}
