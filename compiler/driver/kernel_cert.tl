//! The Lean text of each contract clause the certificate carries.
//!
//! `compiler::elab::kernel_contract` finds the clauses that mention a `#[kernel("...")]` spec and
//! translates them. This module states them as certificate theorems (branch proofs for acyclic
//! functions, loop verification conditions for slice loops) and builds the preamble bindings. A
//! clause that cannot be stated faithfully refuses the certificate.

use compiler::elab::core_build::fun_id_for_hir_item;
use compiler::elab::kernel_contract::{
    CertTarget, ExecCx, LTY_NAT, LTY_PROP, LTY_SLICE_U32, LTY_U32, LTY_U64, PreLoopStmt, Taint,
    bind_ty_name, body_root_of, clause_conjuncts, clause_step_may_write, conjuncts, contains_u32, ghost_may_write,
    count_spec_loops, env_clone, env_get, env_new, env_set, find_prefix_call, find_root_loop,
    fold_and, int_carrier, item_path, lean_name_is_valid, local_lty, loop_locals, lty_of,
    mentions_taint, pre_loop_stmt, pure_cx, result_spec_eq, root_const, run_body, simple_let,
    single_ret_ty, tr, while_parts,
};
use compiler::front::hir::{HirArena, HirExprId, HirItemId, HirItemKind, HirStmtId};
use crate::prove_synth::{
    KernelFnBinding, TactileContractProofKind, TactileLoopAccumOp, TactileLoopDir,
    TactileLoopProofMeta, push_order_closers, push_u64_dec,
};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;

/// Preamble bindings built from HIR (names are full item paths, so later lookups are by identity).
pub fn hir_kernel_bindings(hir: &HirArena) -> Vec<KernelFnBinding> with Alloc {
    let mut out: Vec<KernelFnBinding> = Vec::new();
    for i in 0usize..hir.kernel_items.len() {
        let id = hir.kernel_items[i].0;
        let lean = hir.kernel_items[i].1.as_str();
        if !lean_name_is_valid(lean) || (id.index() as usize) >= hir.items.len() {
            continue;
        }
        let HirItemKind::Fn { params, ret_parts, ret_ty: item_ret_ty, .. } = &hir.items[id.index() as usize].kind else {
            continue;
        };
        let Option::Some(rt_id) = single_ret_ty(ret_parts, *item_ret_ty) else {
            continue;
        };
        let mut param_tys: Vec<String> = Vec::with_capacity(params.len());
        let mut ok = true;
        for pi in 0usize..params.len() {
            let l = params[pi].index() as usize;
            if l >= hir.locals.len() {
                ok = false;
                continue;
            }
            match bind_ty_name(hir, hir.locals[l].ty) {
                Option::Some(s) => { param_tys.push(s); }
                Option::None => { ok = false; }
            }
        }
        let Option::Some(ret_ty) = bind_ty_name(hir, rt_id) else { continue; };
        if !ok {
            continue;
        }
        out.push(KernelFnBinding {
            ext_raw: fun_id_for_hir_item(hir, id).raw(),
            tl_name: item_path(hir, id),
            lean_name: String::from_str(lean),
            param_tys,
            ret_ty,
        });
    }
    out
}
// ---- Certificate statements -------------------------------------------------------------------------

/// Lean text for one function's contract in the certificate.
pub struct CertContract {
    pub fid: u64,
    pub label: String,
    pub is_slice: bool,
    /// Translated `requires` (the certificate precondition of branch functions).
    pub req: String,
    /// Translated `ensures` over the theorem's parameter and result names.
    pub ens: String,
    pub top: String,
    pub prefix: String,
    /// Branch functions: the `_contract_post` theorem. Loops: the closing proof of `_correct`.
    pub post: String,
    /// Loop verification conditions, emitted after `_correct`.
    pub vcs: String,
    /// Theorems that must elaborate with no axiom beyond `propext` and `Quot.sound`.
    pub theorems: Vec<String>,
}

impl Drop for CertContract {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CertContract { fid: _, label, is_slice: _, req, ens, top, prefix, post, vcs, theorems } = self;
        let _ = (label, req, ens, top, prefix, post, vcs, theorems);
    }
}
fn join_words(words: &[String]) -> String with Alloc {
    let mut out = String::new();
    for i in 0usize..words.len() {
        if i > 0usize { out.push(' '); }
        out.push_str(words[i].as_str());
    }
    out
}

fn refuse(msg: &str) -> Result<CertContract, String> with Alloc {
    Result::Err(String::from_str(msg))
}

/// Contract of an acyclic all-`u64` function, proved over its branch chain `<pfx>_coreSym`.
fn branch_contract(
    hir: &HirArena,
    target: &CertTarget,
    pfx: &str,
    param_names: &[String],
    ret_name: &str,
    params: &Vec<u32>,
    res: Option<u32>,
    rlty: u8,
    reqs: &Vec<HirExprId>,
    enss: &Vec<HirExprId>,
) -> Result<CertContract, String> with Alloc {
    if params.len() != param_names.len() { return refuse("parameter list differs from the compiled function"); }
    let mut env_p = env_new();
    for i in 0usize..params.len() {
        if param_names[i].as_str() == ret_name { return refuse("result name collides with a parameter"); }
        let lty = local_lty(hir, params[i]);
        if lty == LTY_U64 {
            env_set(&mut env_p, params[i], param_names[i].clone(), LTY_U64);
        } else if lty == LTY_NAT {
            let mut s = param_names[i].clone();
            s.push_str(".toNat");
            env_set(&mut env_p, params[i], s, LTY_NAT);
        } else {
            return refuse("unsupported parameter type");
        }
    }
    let mut core_app = String::from_str("(");
    core_app.push_str(pfx);
    core_app.push_str("_coreSym ");
    core_app.push_str(join_words(param_names).as_str());
    core_app.push(')');
    let mut r_term = String::from_str(ret_name);
    let mut c_term = core_app.clone();
    if rlty == LTY_NAT {
        r_term.push_str(".toNat");
        c_term.push_str(".toNat");
    } else if rlty != LTY_U64 {
        return refuse("unsupported result type");
    }
    let mut env_r = env_clone(&env_p);
    let mut env_c = env_clone(&env_p);
    if let Option::Some(b) = res {
        env_set(&mut env_r, b, r_term, rlty);
        env_set(&mut env_c, b, c_term, rlty);
    }

    let mut req_parts: Vec<String> = Vec::new();
    for i in 0usize..reqs.len() {
        let mut cx = pure_cx();
        if let Option::Some((s, st)) = tr(hir, &env_p, &mut cx, reqs[i], LTY_PROP, 64u32) {
            if st == LTY_PROP { req_parts.push(s); }
        }
    }

    // The template proves `coreSym params = K params`; pick `K` from a `result == K(..)` conjunct.
    let mut top_id: Option<HirItemId> = Option::None;
    let mut top_exact = false;
    if let Option::Some(b) = res {
        for i in 0usize..enss.len() {
            if let Option::Some((k, _first, in_order)) = result_spec_eq(hir, enss[i], b, params) {
                if top_id.is_none() || (in_order && !top_exact) {
                    top_id = Option::Some(k);
                    top_exact = in_order;
                }
            }
        }
    }
    let Option::Some(top_item) = top_id else { return refuse("no `result == spec(..)` conjunct to anchor the proof"); };
    let Option::Some(top) = root_const(hir, top_item) else { return refuse("unusable #[kernel] name"); };

    let mut ens_parts: Vec<String> = Vec::new();
    let mut core_parts: Vec<String> = Vec::new();
    let mut kinds: Vec<u8> = Vec::new();
    for i in 0usize..enss.len() {
        let mut cx = pure_cx();
        let Option::Some((a, at)) = tr(hir, &env_r, &mut cx, enss[i], LTY_PROP, 64u32) else {
            return refuse("an ensures conjunct has no faithful Lean translation");
        };
        let Option::Some((c, ct)) = tr(hir, &env_c, &mut cx, enss[i], LTY_PROP, 64u32) else {
            return refuse("an ensures conjunct has no faithful Lean translation");
        };
        if at != LTY_PROP || ct != LTY_PROP { return refuse("an ensures conjunct is not a proposition"); }
        ens_parts.push(a);
        core_parts.push(c);
        let mut kind = 0u8;
        if let Option::Some(b) = res {
            if let Option::Some((k, result_first, in_order)) = result_spec_eq(hir, enss[i], b, params) {
                if in_order && k == top_item {
                    kind = if result_first { 1u8 } else { 2u8 };
                }
            }
        }
        kinds.push(kind);
    }
    if ens_parts.len() == 0usize { return refuse("no ensures clause"); }

    let req = fold_and(&req_parts);
    let ens = fold_and(&ens_parts);
    let pnames = join_words(param_names);

    let mut post = String::from_str("-- Every ensures conjunct of the source contract, over the branch chain\ntheorem ");
    post.push_str(pfx);
    post.push_str("_contract_post (");
    post.push_str(pnames.as_str());
    post.push_str(" : UInt64) (hReq : ");
    post.push_str(req.as_str());
    post.push_str(") :\n    ");
    post.push_str(fold_and(&core_parts).as_str());
    post.push_str(" := by\n");
    let nr = req_parts.len();
    for i in 0usize..nr {
        post.push_str("  have hq");
        push_u64_dec(&mut post, i as u64);
        post.push_str(" := hReq");
        for _j in 0usize..i { post.push_str(".2"); }
        if i + 1usize < nr { post.push_str(".1"); }
        post.push('\n');
    }
    let ne = core_parts.len();
    if ne > 1usize {
        post.push_str("  refine ⟨");
        for j in 0usize..ne {
            if j > 0usize { post.push_str(", "); }
            post.push_str("?_");
        }
        post.push_str("⟩\n");
    }
    for j in 0usize..ne {
        let lead = if ne > 1usize { "  · " } else { "  " };
        let cont = if ne > 1usize { "    " } else { "  " };
        post.push_str(lead);
        if kinds[j] == 1u8 || kinds[j] == 2u8 {
            if kinds[j] == 1u8 { post.push_str("exact "); } else { post.push_str("exact Eq.symm ("); }
            post.push_str(pfx);
            post.push_str("_tactile_cic_post ");
            post.push_str(pnames.as_str());
            post.push_str(" hReq");
            if kinds[j] == 2u8 { post.push(')'); }
            post.push('\n');
            continue;
        }
        post.push_str("(try unfold ");
        post.push_str(pfx);
        post.push_str("_coreSym)");
        for k in 0usize..hir.kernel_items.len() {
            if let Option::Some(name) = root_const(hir, hir.kernel_items[k].0) {
                post.push_str("; (try unfold ");
                post.push_str(name.as_str());
                post.push(')');
            }
        }
        post.push_str("; (repeat' split)\n");
        post.push_str(cont);
        post.push_str("all_goals first\n");
        push_order_closers(&mut post, cont);
        for x in 0usize..nr {
            for y in 0usize..nr {
                if x == y { continue; }
                let mut c = String::from_str("exact UInt64.le_trans hq");
                push_u64_dec(&mut c, x as u64);
                c.push_str(" hq");
                push_u64_dec(&mut c, y as u64);
                push_closer(&mut post, cont, c.as_str());
            }
        }
    }
    post.push('\n');

    let mut theorems: Vec<String> = Vec::new();
    let mut th = String::from_str(pfx);
    th.push_str("_contract_post");
    theorems.push(th);
    let mut tc = String::from_str(pfx);
    tc.push_str("_correct");
    theorems.push(tc);
    Result::Ok(CertContract {
        fid: target.fid,
        label: target.label.clone(),
        is_slice: false,
        req,
        ens,
        top,
        prefix: String::new(),
        post,
        vcs: String::new(),
        theorems,
    })
}

fn push_closer(out: &mut String, indent: &str, tactic: &str) with Alloc {
    out.push_str(indent);
    out.push_str("  | ");
    out.push_str(tactic);
    out.push('\n');
}
fn carrier_name(t: u8) -> &str {
    if t == LTY_U64 { "UInt64" } else if t == LTY_U32 { "UInt32" } else { "Nat" }
}

fn state_name(l: u32) -> String with Alloc {
    let mut s = String::from_str("s");
    push_u64_dec(&mut s, l as u64);
    s
}

fn push_hyp(out: &mut String, tag: &str, k: usize, prop: &str) with Alloc {
    out.push_str(" (");
    out.push_str(tag);
    push_u64_dec(out, k as u64);
    out.push_str(" : ");
    out.push_str(prop);
    out.push(')');
}

/// `have`s relating the bound specs to the certificate's loop definition, then the rewrites.
fn push_vc_specs(out: &mut String, pfx: &str, prefix: &str, top: &str, backward: bool) with Alloc {
    let proj = if backward { ".1" } else { "" };
    out.push_str("  have hPref : ∀ m : Nat, ");
    out.push_str(prefix);
    out.push_str(" xs m = ");
    out.push_str(pfx);
    out.push_str("_tactile_loop xs m := fun m => Eq.symm (");
    out.push_str(pfx);
    out.push_str("_tactile_loop_inv xs m)");
    out.push_str(proj);
    out.push_str("\n  have hTop : ");
    out.push_str(top);
    out.push_str(" xs = ");
    out.push_str(pfx);
    out.push_str("_tactile_loop xs xs.length := Eq.symm (");
    out.push_str(pfx);
    out.push_str("_tactile_cic_post xs)");
    out.push_str(proj);
    out.push('\n');
}

fn push_vc_rewrites(out: &mut String, n_req: usize, n_inv: usize) with Alloc {
    out.push_str("  (repeat rw [hPref]); (try rw [hTop])\n");
    for i in 0usize..(n_req + n_inv) {
        let mut h = String::from_str(if i < n_req { "hR" } else { "hI" });
        push_u64_dec(&mut h, (if i < n_req { i } else { i - n_req }) as u64);
        out.push_str("  (repeat (rw [hPref] at ");
        out.push_str(h.as_str());
        out.push_str(")); (try rw [hTop] at ");
        out.push_str(h.as_str());
        out.push_str(")\n");
    }
}

fn push_split_goals(out: &mut String, indent: &str, n: usize) with Alloc {
    if n <= 1usize { return; }
    out.push_str(indent);
    out.push_str("all_goals refine ⟨");
    for i in 0usize..n {
        if i > 0usize { out.push_str(", "); }
        out.push_str("?_");
    }
    out.push_str("⟩\n");
}

fn push_entry_closers(out: &mut String) with Alloc {
    out.push_str("  all_goals first\n");
    push_closer(out, "  ", "exact Nat.le_refl _");
    push_closer(out, "  ", "rfl");
    push_closer(out, "  ", "exact Nat.zero_le _");
    push_closer(out, "  ", "assumption");
}

/// Facts about the loop definition at the element read by one backward (countdown) path.
fn push_backward_lemmas(out: &mut String, pfx: &str, lv: &str, exit: u64, n_branch: u32) with Alloc {
    let mut c = String::new();
    push_u64_dec(&mut c, exit);
    out.push_str("  have hz : v0.toNat = ");
    out.push_str(c.as_str());
    out.push_str(" := by\n    first\n");
    for k in 0u32..n_branch {
        let mut h = String::from_str("hP");
        push_u64_dec(&mut h, k as u64);
        let mut a = String::from_str("(rw [show v0 = (");
        a.push_str(c.as_str());
        a.push_str(" : UInt32) from Decidable.byContradiction ");
        a.push_str(h.as_str());
        a.push_str("]; try rfl)");
        push_closer(out, "    ", a.as_str());
        let mut b = String::from_str("(rw [");
        b.push_str(h.as_str());
        b.push_str("]; try rfl)");
        push_closer(out, "    ", b.as_str());
    }
    let mut lp = String::from_str(pfx);
    lp.push_str("_tactile_loop xs (");
    lp.push_str(lv);
    lp.push_str(" - 1)");
    out.push_str("  have hDown : ");
    out.push_str(pfx);
    out.push_str("_tactile_loop xs (");
    out.push_str(lv);
    out.push_str(" - 1 + 1) = ");
    out.push_str(lp.as_str());
    out.push_str(" := by\n    show (match xs[");
    out.push_str(lv);
    out.push_str(" - 1]? with | some vElem => if vElem.toNat == ");
    out.push_str(c.as_str());
    out.push_str(" then ");
    out.push_str(lp.as_str());
    out.push_str(" else ");
    out.push_str(lv);
    out.push_str(" - 1 + 1 | none => 0) = ");
    out.push_str(lp.as_str());
    out.push_str("\n    rw [hv0]\n    show (if v0.toNat == ");
    out.push_str(c.as_str());
    out.push_str(" then ");
    out.push_str(lp.as_str());
    out.push_str(" else ");
    out.push_str(lv);
    out.push_str(" - 1 + 1) = ");
    out.push_str(lp.as_str());
    out.push_str("\n    (rw [hz]; try rfl)\n  rw [Nat.sub_add_cancel hG] at hDown\n");
}

/// The accumulator equation of the loop definition at one forward (count-up) path.
fn push_forward_lemma(out: &mut String, pfx: &str, lv: &str, acc: &str) with Alloc {
    let mut step = String::from_str(pfx);
    step.push_str("_tactile_loop xs ");
    step.push_str(lv);
    out.push_str("  have hUp : ");
    out.push_str(pfx);
    out.push_str("_tactile_loop xs (");
    out.push_str(lv);
    out.push_str(" + 1) = ");
    out.push_str(step.as_str());
    out.push(' ');
    out.push_str(acc);
    out.push_str(" UInt64.ofNat v0.toNat := by\n    show (match xs[");
    out.push_str(lv);
    out.push_str("]? with | some vElem => ");
    out.push_str(step.as_str());
    out.push(' ');
    out.push_str(acc);
    out.push_str(" UInt64.ofNat vElem.toNat | none => ");
    out.push_str(step.as_str());
    out.push_str(") = ");
    out.push_str(step.as_str());
    out.push(' ');
    out.push_str(acc);
    out.push_str(" UInt64.ofNat v0.toNat\n    (rw [hv0]; try rfl)\n");
}

fn push_step_closers(out: &mut String, backward: bool, acc: &str) with Alloc {
    out.push_str("  all_goals first\n");
    push_closer(out, "  ", "assumption");
    push_closer(out, "  ", "rfl");
    push_closer(out, "  ", "exact Nat.le_refl _");
    push_closer(out, "  ", "exact Nat.zero_le _");
    if backward {
        push_closer(out, "  ", "exact Nat.le_trans (Nat.sub_le _ _) (by assumption)");
        push_closer(out, "  ", "exact Eq.trans (Eq.symm hDown) (by assumption)");
        push_closer(out, "  ", "exact Eq.symm (Eq.trans (Eq.symm hDown) (by assumption))");
        push_closer(out, "  ", "exact Eq.trans (Eq.symm hDown) (Eq.symm (by assumption))");
        push_closer(out, "  ", "exact Eq.symm (Eq.trans (Eq.symm hDown) (Eq.symm (by assumption)))");
        return;
    }
    push_closer(out, "  ", "exact Nat.succ_le_of_lt (by assumption)");
    let mut f = String::from_str("(fun a => a ");
    f.push_str(acc);
    f.push_str(" UInt64.ofNat v0.toNat)");
    for k in 0usize..4usize {
        let inner = if k < 2usize { "(by assumption)" } else { "(Eq.symm (by assumption))" };
        let mut c = String::from_str("exact ");
        if k == 1usize || k == 3usize { c.push_str("Eq.symm ("); }
        c.push_str("Eq.trans (congrArg ");
        c.push_str(f.as_str());
        c.push(' ');
        c.push_str(inner);
        c.push_str(") (Eq.symm hUp)");
        if k == 1usize || k == 3usize { c.push(')'); }
        push_closer(out, "  ", c.as_str());
    }
}

/// The closing proof of the slice `_correct` theorem (after `hRet` and `hPostLoop`).
fn slice_post(pfx: &str, backward: bool, n_ens: usize) -> String with Alloc {
    let mut lp = String::from_str(pfx);
    lp.push_str("_tactile_loop xs xs.length");
    let mut out = String::new();
    if backward {
        out.push_str("    have hLt : ");
        out.push_str(lp.as_str());
        out.push_str(" < W.W64.modulus := Nat.lt_of_le_of_lt hPostLoop.2 hLen\n");
        out.push_str("    have hVal := Nat.mod_eq_of_lt hLt\n");
        out.push_str("    have hK := Eq.trans hVal hPostLoop.1\n");
        out.push_str("    have hLe := Nat.le_trans (Nat.le_of_eq hVal) hPostLoop.2\n");
        out.push_str("    refine ⟨UInt64.ofNat (");
        out.push_str(lp.as_str());
        out.push_str("),\n      Eq.trans hRet (congrArg (fun v => [Pcb.Val.Word .W64 v]) (Eq.symm hVal)), ?_⟩\n");
    } else {
        out.push_str("    have hK := hPostLoop\n");
        out.push_str("    refine ⟨");
        out.push_str(lp.as_str());
        out.push_str(", hRet, ?_⟩\n");
    }
    push_split_goals(&mut out, "    ", n_ens);
    out.push_str("    all_goals first\n");
    push_closer(&mut out, "    ", "exact hK");
    push_closer(&mut out, "    ", "exact Eq.symm hK");
    if backward { push_closer(&mut out, "    ", "exact hLe"); }
    push_closer(&mut out, "    ", "exact Nat.zero_le _");
    out
}

/// Contract of a `&[u32]` counted loop: statement over `(xs, r)` plus the verification conditions
/// of its invariants, related to the certificate loop `<pfx>_tactile_loop`.
fn loop_contract(
    hir: &HirArena,
    t: &Taint,
    target: &CertTarget,
    pfx: &str,
    params: &Vec<u32>,
    res: Option<u32>,
    rlty: u8,
    reqs: &Vec<HirExprId>,
    enss: &Vec<HirExprId>,
    root: HirExprId,
    meta: &TactileLoopProofMeta,
) -> Result<CertContract, String> with Alloc {
    if params.len() != 1usize || local_lty(hir, params[0usize]) != LTY_SLICE_U32 {
        return refuse("loop certificates need a single `&[u32]` parameter");
    }
    let slice = params[0usize];
    let backward = match meta.loop_dir {
        TactileLoopDir::BackwardDec => true,
        TactileLoopDir::ForwardInc => false,
    };
    if backward && rlty != LTY_NAT { return refuse("unsupported result type for a countdown loop"); }
    if !backward && rlty != LTY_U64 { return refuse("unsupported result type for an accumulating loop"); }
    let Option::Some(res_l) = res else { return refuse("the result has no name"); };
    let mut env_p = env_new();
    env_set(&mut env_p, slice, String::from_str("xs"), LTY_SLICE_U32);
    let mut env_r = env_clone(&env_p);
    env_set(&mut env_r, res_l, String::from_str(if backward { "r.toNat" } else { "r" }), rlty);

    let mut req_parts: Vec<String> = Vec::new();
    for i in 0usize..reqs.len() {
        let mut cx = pure_cx();
        if let Option::Some((s, st)) = tr(hir, &env_p, &mut cx, reqs[i], LTY_PROP, 64u32) {
            if st == LTY_PROP { req_parts.push(s); }
        }
    }
    let mut ens_parts: Vec<String> = Vec::new();
    for i in 0usize..enss.len() {
        let mut cx = pure_cx();
        let Option::Some((a, at)) = tr(hir, &env_r, &mut cx, enss[i], LTY_PROP, 64u32) else {
            return refuse("an ensures conjunct has no faithful Lean translation");
        };
        if at != LTY_PROP { return refuse("an ensures conjunct is not a proposition"); }
        ens_parts.push(a);
    }
    if ens_parts.len() == 0usize { return refuse("no ensures clause"); }
    let mut top_id: Option<HirItemId> = Option::None;
    for i in 0usize..enss.len() {
        if let Option::Some((k, _first, in_order)) = result_spec_eq(hir, enss[i], res_l, params) {
            if in_order && top_id.is_none() { top_id = Option::Some(k); }
        }
    }
    let Option::Some(top_item) = top_id else { return refuse("no `result == spec(xs)` conjunct to anchor the proof"); };
    let Option::Some(top) = root_const(hir, top_item) else { return refuse("unusable #[kernel] name"); };

    if count_spec_loops(hir, t, root) != 1usize { return refuse("kernel-spec invariants outside the certified loop"); }
    let mut before: Vec<HirStmtId> = Vec::new();
    let Option::Some(wh) = find_root_loop(hir, root, &mut before) else {
        return refuse("the loop is not a statement of the function body");
    };
    let Option::Some((cond, invariants, body)) = while_parts(hir, wh) else {
        return refuse("the loop is not a `while` loop");
    };
    let mut assigned: Vec<u32> = Vec::new();
    let mut declared: Vec<u32> = Vec::new();
    if !loop_locals(hir, body, &mut assigned, &mut declared) { return refuse("unsupported assignment in the loop"); }

    // Entry state: locals bound before the loop.
    let mut init_env = env_clone(&env_p);
    let mut state: Vec<u32> = Vec::new();
    for i in 0usize..before.len() {
        match pre_loop_stmt(hir, before[i]) {
            PreLoopStmt::Let => {
                let Option::Some((l, init)) = simple_let(hir, before[i]) else {
                    return refuse("unsupported pattern before the loop");
                };
                let want = local_lty(hir, l);
                let mut cx = ExecCx { exec: true, binders: Vec::new(), elem_index: Vec::new() };
                // An untranslated initialiser may still write a variable (`{ j = 7; 0 }`,
                // `f(&mut j)`), which would make the entry state wrong: refuse it.
                let Option::Some((v, vt)) = tr(hir, &init_env, &mut cx, init, want, 64u32) else {
                    return refuse("a `let` before the loop has no faithful Lean translation");
                };
                if vt != want || cx.elem_index.len() != 0usize {
                    return refuse("a `let` before the loop has no faithful Lean translation");
                }
                env_set(&mut init_env, l, v, vt);
                if contains_u32(&assigned, l) { state.push(l); }
            }
            PreLoopStmt::Inert => {}
            PreLoopStmt::WritingAssert => { return refuse("an assert before the loop may write a variable"); }
            PreLoopStmt::Ghost(g) => {
                if ghost_may_write(hir, g) { return refuse("ghost code before the loop may write a variable"); }
            }
            PreLoopStmt::Other => { return refuse("unsupported statement before the loop"); }
        }
    }
    for i in 0usize..assigned.len() {
        if !contains_u32(&state, assigned[i]) && !contains_u32(&declared, assigned[i]) {
            return refuse("the loop assigns a variable with no visible initial value");
        }
    }
    let mut step_env = env_clone(&init_env);
    let mut state_binders = String::from_str(" (xs : List UInt32)");
    for i in 0usize..state.len() {
        let l = state[i];
        let want = local_lty(hir, l);
        let ok = match env_get(&init_env, l) {
            Option::Some((_, vt)) => vt == want && int_carrier(want),
            Option::None => false,
        };
        if !ok { return refuse("a loop variable has no translatable initial value"); }
        let nm = state_name(l);
        state_binders.push_str(" (");
        state_binders.push_str(nm.as_str());
        state_binders.push_str(" : ");
        state_binders.push_str(carrier_name(want));
        state_binders.push(')');
        env_set(&mut step_env, l, nm, want);
    }
    let mut gcx = ExecCx { exec: true, binders: Vec::new(), elem_index: Vec::new() };
    let Option::Some((guard, gt)) = tr(hir, &step_env, &mut gcx, cond, LTY_PROP, 64u32) else {
        return refuse("the loop condition has no faithful Lean translation");
    };
    if gt != LTY_PROP || gcx.elem_index.len() != 0usize { return refuse("unsupported loop condition"); }

    // Invariant conjuncts: kernel-spec ones must translate; other translatable ones are kept too.
    let mut invs: Vec<HirExprId> = Vec::new();
    let mut init_goals: Vec<String> = Vec::new();
    let mut hyps: Vec<String> = Vec::new();
    let mut prefix_item: Option<(HirItemId, u32)> = Option::None;
    for i in 0usize..invariants.len() {
        let c = invariants[i].index() as usize;
        if c >= hir.clauses.len() { continue; }
        if clause_step_may_write(hir, u32::truncate(c)) { return refuse("the proof step of a loop invariant may write a variable"); }
        let mut parts: Vec<HirExprId> = Vec::new();
        conjuncts(hir, hir.clauses[c].expr, &mut parts, 64u32);
        for j in 0usize..parts.len() {
            let mut cx = pure_cx();
            let a = tr(hir, &init_env, &mut cx, parts[j], LTY_PROP, 64u32);
            let b = tr(hir, &step_env, &mut cx, parts[j], LTY_PROP, 64u32);
            let spec = mentions_taint(hir, t, parts[j], true);
            let mut kept = false;
            if let Option::Some((ia, iat)) = a {
                if let Option::Some((hb, hbt)) = b {
                    if iat == LTY_PROP && hbt == LTY_PROP {
                        init_goals.push(ia);
                        hyps.push(hb);
                        invs.push(parts[j]);
                        kept = true;
                    }
                }
            }
            if spec && !kept { return refuse("a loop invariant has no faithful Lean translation"); }
            if spec && prefix_item.is_none() {
                prefix_item = find_prefix_call(hir, parts[j], slice, &state);
            }
        }
    }
    let Option::Some((pid, lv_local)) = prefix_item else { return refuse("no `spec_prefix(xs, i)` invariant"); };
    let Option::Some(prefix) = root_const(hir, pid) else { return refuse("unusable #[kernel] name"); };
    if local_lty(hir, lv_local) != LTY_NAT { return refuse("the prefix index is not a `usize`"); }
    let lv = state_name(lv_local);
    let exit = match meta.early_exit_eq_val {
        Option::Some(v) => v,
        Option::None => {
            if backward { return refuse("unknown early-exit value"); }
            0u64
        }
    };
    let acc = match meta.accum_op {
        TactileLoopAccumOp::WrapAdd => "+",
        TactileLoopAccumOp::WrapXor => "^^^",
        TactileLoopAccumOp::WrapOr => "|||",
        TactileLoopAccumOp::WrapAnd => "&&&",
        TactileLoopAccumOp::None => "",
    };
    if !backward && acc == "" { return refuse("unsupported accumulator"); }
    let Option::Some(paths) = run_body(hir, body, &step_env) else {
        return refuse("unsupported code in the loop body");
    };

    let n_req = req_parts.len();
    let n_inv = hyps.len();
    let mut req_binders = String::new();
    for i in 0usize..n_req { push_hyp(&mut req_binders, "hR", i, req_parts[i].as_str()); }
    let mut vcs = String::from_str("-- Loop invariant: holds on entry and every path of the body preserves it\n");
    let mut theorems: Vec<String> = Vec::new();
    let mut tc = String::from_str(pfx);
    tc.push_str("_correct");
    theorems.push(tc);

    let mut init_name = String::from_str(pfx);
    init_name.push_str("_inv_init");
    vcs.push_str("theorem ");
    vcs.push_str(init_name.as_str());
    vcs.push_str(" (xs : List UInt32)");
    vcs.push_str(req_binders.as_str());
    vcs.push_str(" :\n    ");
    vcs.push_str(fold_and(&init_goals).as_str());
    vcs.push_str(" := by\n");
    push_vc_specs(&mut vcs, pfx, prefix.as_str(), top.as_str(), backward);
    push_vc_rewrites(&mut vcs, n_req, 0usize);
    push_split_goals(&mut vcs, "  ", init_goals.len());
    push_entry_closers(&mut vcs);
    vcs.push('\n');
    theorems.push(init_name);

    let mut inv_binders = String::new();
    for i in 0usize..n_inv { push_hyp(&mut inv_binders, "hI", i, hyps[i].as_str()); }
    for k in 0usize..paths.len() {
        let path = &paths[k];
        let mut after: Vec<String> = Vec::new();
        for i in 0usize..invs.len() {
            let mut cx = pure_cx();
            let Option::Some((g, pt)) = tr(hir, &path.env, &mut cx, invs[i], LTY_PROP, 64u32) else {
                return refuse("a loop invariant has no translation after the loop body");
            };
            if pt != LTY_PROP { return refuse("unsupported loop invariant"); }
            after.push(g);
        }
        let mut name = String::from_str(pfx);
        name.push_str("_inv_step");
        push_u64_dec(&mut name, k as u64);
        vcs.push_str("theorem ");
        vcs.push_str(name.as_str());
        vcs.push_str(state_binders.as_str());
        vcs.push_str(req_binders.as_str());
        vcs.push_str(inv_binders.as_str());
        vcs.push_str(" (hG : ");
        vcs.push_str(guard.as_str());
        vcs.push(')');
        for i in 0usize..path.cx.binders.len() {
            vcs.push(' ');
            vcs.push_str(path.cx.binders[i].as_str());
        }
        vcs.push_str(" :\n    ");
        vcs.push_str(fold_and(&after).as_str());
        vcs.push_str(" := by\n");
        push_vc_specs(&mut vcs, pfx, prefix.as_str(), top.as_str(), backward);
        let has_elem = path.cx.elem_index.len() > 0usize;
        if backward && has_elem && path.n_branch > 0u32 {
            push_backward_lemmas(&mut vcs, pfx, lv.as_str(), exit, path.n_branch);
        }
        if !backward && has_elem {
            push_forward_lemma(&mut vcs, pfx, lv.as_str(), acc);
        }
        push_vc_rewrites(&mut vcs, n_req, n_inv);
        push_split_goals(&mut vcs, "  ", after.len());
        push_step_closers(&mut vcs, backward, acc);
        vcs.push('\n');
        theorems.push(name);
    }

    let post = slice_post(pfx, backward, ens_parts.len());
    Result::Ok(CertContract {
        fid: target.fid,
        label: target.label.clone(),
        is_slice: true,
        req: fold_and(&req_parts),
        ens: fold_and(&ens_parts),
        top,
        prefix,
        post,
        vcs,
        theorems,
    })
}

/// Translates the whole contract of `target` for the certificate function `pfx`, or refuses.
pub fn build_cert_contract(
    hir: &HirArena,
    t: &Taint,
    target: &CertTarget,
    pfx: &str,
    param_names: &[String],
    ret_name: &str,
    meta: &TactileLoopProofMeta,
) -> Result<CertContract, String> with Alloc {
    let i = target.item.index() as usize;
    if i >= hir.items.len() { return refuse("unknown function"); }
    let HirItemKind::Fn { params, ret_parts, clauses, .. } = &hir.items[i].kind else {
        return refuse("not a function");
    };
    if ret_parts.len() != 1usize { return refuse("unsupported result list"); }
    let res = match ret_parts[0usize].binder {
        Option::Some(b) => Option::Some(b.index()),
        Option::None => Option::None,
    };
    let rlty = lty_of(hir, ret_parts[0usize].ty);
    let mut pl: Vec<u32> = Vec::with_capacity(params.len());
    for k in 0usize..params.len() { pl.push(params[k].index()); }
    let mut reqs: Vec<HirExprId> = Vec::new();
    clause_conjuncts(hir, clauses, false, &mut reqs);
    let mut enss: Vec<HirExprId> = Vec::new();
    clause_conjuncts(hir, clauses, true, &mut enss);
    let Option::Some(root) = body_root_of(hir, i) else { return refuse("no body"); };
    match meta.kind {
        TactileContractProofKind::BranchGuards => {
            if count_spec_loops(hir, t, root) != 0usize { return refuse("kernel-spec loop invariants in a loop-free proof"); }
            branch_contract(hir, target, pfx, param_names, ret_name, &pl, res, rlty, &reqs, &enss)
        }
        TactileContractProofKind::CountedWhileLoop => {
            loop_contract(hir, t, target, pfx, &pl, res, rlty, &reqs, &enss, root, meta)
        }
    }
}
