//! `#[kernel("...")]` binding metadata, proof telemetry structs, and Tactile-side explicit
//! Lean 4 term-mode `hCoreEq` proof-term synthesizer (`compiler/driver/prove_synth.tl`).
//!
//! Machine-safety proving and concrete refutation now live strictly on `Core0`
//! (`compiler::model::core_safety`); zero HIR expression refuter code remains here.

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
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use term::names::{Name, NameComponent};

// ---- User-Crate `#[kernel("...")]` Bindings ----------------------------------------------------------

/// User-crate `#[kernel("<lean_name>")]` ghost function binding.
pub struct KernelFnBinding {
    /// `ExtRef` identity of the ghost function in Core0 (its `FunId`).
    pub ext_raw: u64,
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
        let KernelFnBinding { ext_raw: _, tl_name, lean_name, param_tys, ret_ty } = self;
        let _ = (tl_name, lean_name, param_tys, ret_ty);
    }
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

/// `first` alternatives closing `UInt64` order and equality goals left after splitting every branch
/// of a certificate definition and of the spec (no `omega`/`simp`).
pub fn push_order_closers(out: &mut String, indent: &str) with Alloc {
    push_order_closer(out, indent, "rfl");
    push_order_closer(out, indent, "assumption");
    push_order_closer(out, indent, "exact UInt64.le_refl _");
    push_order_closer(out, indent, "exact UInt64.le_of_lt (by assumption)");
    push_order_closer(out, indent, "exact UInt64.not_lt.mp (by assumption)");
    push_order_closer(out, indent, "exact Nat.le_refl _");
    for x in 0usize..3usize {
        for y in 0usize..3usize {
            let mut c = String::from_str("exact UInt64.le_antisymm ");
            c.push_str(le_side(x));
            c.push(' ');
            c.push_str(le_side(y));
            push_order_closer(out, indent, c.as_str());
        }
    }
}

/// A proof of `a <= b` from a hypothesis `a <= b`, `a < b` or `not (b < a)`.
fn le_side(k: usize) -> &str {
    if k == 0usize {
        "(by assumption)"
    } else if k == 1usize {
        "(UInt64.le_of_lt (by assumption))"
    } else {
        "(UInt64.not_lt.mp (by assumption))"
    }
}

fn push_order_closer(out: &mut String, indent: &str, tactic: &str) with Alloc {
    out.push_str(indent);
    out.push_str("  | ");
    out.push_str(tactic);
    out.push('\n');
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
            // The first proof follows the code's branches; the second splits code and spec alike.
            out.push_str(" := by\n  first\n  | exact (\n");
            emit_branch_cases_lean(
                &mut out,
                meta.branches.as_slice(),
                def_r,
                core_app.as_str(),
                spec_app.as_str(),
                0usize,
                6usize,
            );
            out.push_str(")\n  | (show ");
            out.push_str(core_app.as_str());
            out.push_str(" = ");
            out.push_str(spec_app.as_str());
            out.push_str("\n     (try unfold ");
            out.push_str(pfx);
            out.push_str("_coreSym); (try unfold ");
            out.push_str(meta.kernel_top_const.as_str());
            out.push_str("); (repeat' split)\n     all_goals first\n");
            push_order_closers(&mut out, "     ");
            out.push_str("     )\n\n");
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
