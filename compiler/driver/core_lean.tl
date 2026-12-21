//! `tlc --emit-core`: the executable part of each elaborated Core0 function (arity, blocks, entry,
//! sites) as a Lean term of `pcb/lean/Blk.lean`. A theorem about such a term is a theorem about
//! the program only if this file prints it faithfully, so it covers few operations and refuses
//! a function that uses any other. The `spec` field is left as a parameter: the Lean evaluator
//! never reads it.

use crate::prove_synth::{name_to_string, push_u64_dec};
use compiler::elab::core_build::CoreElabOutput;
use compiler::front::hir::HirArena;
use ir::dialect::{Bin, CmpRel, CoreDX, CoreOp, PrimKey, Pt, Sg, SurfTag, Tagged, Val, W};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use lang::bool::bool;
use lang::int::{u32, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;

fn push_nat(out: &mut String, n: u64) with Alloc {
    push_u64_dec(out, n);
}

fn push_w(out: &mut String, w: W) with Alloc {
    match w {
        W::W8 => out.push_str(" .W8"),
        W::W16 => out.push_str(" .W16"),
        W::W32 => out.push_str(" .W32"),
        W::W64 => out.push_str(" .W64"),
    }
}

fn push_sg(out: &mut String, s: Sg) with Alloc {
    match s {
        Sg::U => out.push_str(" .U"),
        Sg::S => out.push_str(" .S"),
    }
}

fn push_bin(out: &mut String, b: Bin) with Alloc {
    match b {
        Bin::Add => out.push_str(" .Add"),
        Bin::Sub => out.push_str(" .Sub"),
        Bin::Mul => out.push_str(" .Mul"),
        Bin::Div => out.push_str(" .Div"),
        Bin::Rem => out.push_str(" .Rem"),
        Bin::And => out.push_str(" .And"),
        Bin::Or => out.push_str(" .Or"),
        Bin::Xor => out.push_str(" .Xor"),
        Bin::Shl => out.push_str(" .Shl"),
        Bin::Shr => out.push_str(" .Shr"),
    }
}

fn push_rel(out: &mut String, r: CmpRel) with Alloc {
    match r {
        CmpRel::Eq => out.push_str(" .Eq"),
        CmpRel::Ne => out.push_str(" .Ne"),
        CmpRel::Lt => out.push_str(" .Lt"),
        CmpRel::Le => out.push_str(" .Le"),
    }
}

fn push_op(out: &mut String, op: CoreOp) -> bool with Alloc {
    match op {
        CoreOp::Wrap(b, w, k) => match k {
            PrimKey::ArithWrap(kb, ks, kw) => {
                out.push_str(".Wrap");
                push_bin(out, b);
                push_w(out, w);
                out.push_str(" (.ArithWrap");
                push_bin(out, kb);
                push_sg(out, ks);
                push_w(out, kw);
                out.push_str(")");
                true
            }
            _ => false,
        },
        CoreOp::Chk(b, s, w) => {
            out.push_str(".Chk");
            push_bin(out, b);
            push_sg(out, s);
            push_w(out, w);
            true
        }
        CoreOp::Cmp(r, s, w) => {
            out.push_str(".Cmp");
            push_rel(out, r);
            push_sg(out, s);
            push_w(out, w);
            true
        }
        CoreOp::Widen(s, from, to) => {
            out.push_str(".Widen");
            push_sg(out, s);
            push_w(out, from);
            push_w(out, to);
            true
        }
        CoreOp::Index => {
            out.push_str(".Index");
            true
        }
        CoreOp::Len => {
            out.push_str(".Len");
            true
        }
        _ => false,
    }
}

fn push_tag(out: &mut String, tag: SurfTag) -> bool with Alloc {
    match tag {
        SurfTag::OpArith(b, s) => {
            out.push_str(".OpArith");
            push_bin(out, b);
            push_sg(out, s);
            true
        }
        SurfTag::MethodWrap(b, s) => {
            out.push_str(".MethodWrap");
            push_bin(out, b);
            push_sg(out, s);
            true
        }
        SurfTag::OpCmp(r, s) => {
            out.push_str(".OpCmp");
            push_rel(out, r);
            push_sg(out, s);
            true
        }
        SurfTag::CastAs(s, w) => {
            out.push_str(".CastAs");
            push_sg(out, s);
            push_w(out, w);
            true
        }
        SurfTag::SubscriptIdx => {
            out.push_str(".SubscriptIdx");
            true
        }
        SurfTag::MethodLen => {
            out.push_str(".MethodLen");
            true
        }
        _ => false,
    }
}

fn push_opnd(out: &mut String, o: &Opnd<CoreDX>) -> bool with Alloc {
    match o {
        Opnd::Param(k) => {
            out.push_str(".Param ");
            push_nat(out, *k as u64);
            true
        }
        Opnd::Res(k) => {
            out.push_str(".Res ");
            push_nat(out, *k as u64);
            true
        }
        Opnd::Lit(v) => match v {
            Val::Unit => {
                out.push_str(".Lit .Unit");
                true
            }
            Val::Bool(b) => {
                out.push_str(if *b { ".Lit (.Bool true)" } else { ".Lit (.Bool false)" });
                true
            }
            Val::Word(w, n) => {
                out.push_str(".Lit (.Word");
                push_w(out, *w);
                out.push_str(" ");
                push_nat(out, *n);
                out.push_str(")");
                true
            }
            _ => false,
        },
    }
}

fn push_opnds(out: &mut String, os: &[Opnd<CoreDX>]) -> bool with Alloc {
    let mut ok = true;
    out.push_str("[");
    for i in 0usize..os.len() {
        if i > 0usize {
            out.push_str(", ");
        }
        if !push_opnd(out, &os[i]) {
            ok = false;
        }
    }
    out.push_str("]");
    ok
}

fn push_edge(out: &mut String, e: &Edge<CoreDX>) -> bool with Alloc {
    out.push_str("⟨");
    push_nat(out, e.to as u64);
    out.push_str(", ");
    let ok = push_opnds(out, e.args.as_slice());
    out.push_str("⟩");
    ok
}

fn push_block(out: &mut String, b: &Block<CoreDX>) -> bool with Alloc {
    let mut ok = true;
    // Lean reads the fields by their column, so each starts its own line at the same one.
    out.push_str("{\n        params := [");
    for i in 0usize..b.params.len() {
        if i > 0usize {
            out.push_str(", ");
        }
        push_nat(out, b.params[i].0 as u64);
    }
    out.push_str("],\n        body := [");
    for i in 0usize..b.body.len() {
        if i > 0usize {
            out.push_str(",");
        }
        out.push_str("\n          (");
        match &b.body[i].0 {
            Inst::Op(tagged, args) => {
                out.push_str(".Op ⟨");
                if !push_op(out, tagged.op) {
                    ok = false;
                }
                out.push_str(", ");
                if !push_tag(out, tagged.tag) {
                    ok = false;
                }
                out.push_str("⟩ ");
                if !push_opnds(out, args.as_slice()) {
                    ok = false;
                }
            }
            _ => {
                ok = false;
            }
        }
        out.push_str(", [");
        for k in 0usize..b.body[i].1.len() {
            if k > 0usize {
                out.push_str(", ");
            }
            push_nat(out, b.body[i].1[k].0 as u64);
        }
        out.push_str("])");
    }
    out.push_str("],\n        term := ");
    match &b.term {
        Term::Jump(e) => {
            out.push_str(".Jump ");
            if !push_edge(out, e) {
                ok = false;
            }
        }
        Term::Branch(c, t, f) => {
            out.push_str(".Branch (");
            if !push_opnd(out, c) {
                ok = false;
            }
            out.push_str(") ");
            if !push_edge(out, t) {
                ok = false;
            }
            out.push_str(" ");
            if !push_edge(out, f) {
                ok = false;
            }
        }
        Term::Return(vs) => {
            out.push_str(".Return ");
            if !push_opnds(out, vs.as_slice()) {
                ok = false;
            }
        }
        _ => {
            ok = false;
        }
    }
    out.push_str(" }");
    ok
}

/// The sorted entries `lo..hi` as a balanced `Pcb.Tree` literal, the upper median at the root.
fn push_tree(out: &mut String, keys: &[u32], vals: &[String], lo: usize, hi: usize) with Alloc
    requires hi <= keys.len() && hi <= vals.len()
    decreases hi - lo
{
    if lo >= hi {
        out.push_str(".leaf");
        return;
    }
    let mid = lo + (hi - lo) / 2usize;
    out.push_str("(.node ");
    push_tree(out, keys, vals, lo, mid);
    out.push_str("\n      ");
    push_nat(out, keys[mid] as u64);
    out.push_str(" ");
    out.push_str(vals[mid].as_str());
    out.push_str("\n      ");
    push_tree(out, keys, vals, mid + 1usize, hi);
    out.push_str(")");
}

/// Appends `def «name» ...`, or nothing if `f` uses something this printer does not cover.
fn push_fun(out: &mut String, name: &str, f: &FunArena<CoreDX>) -> bool with Alloc {
    let mut ok = true;
    let mut blk_keys: Vec<u32> = Vec::new();
    let mut blk_vals: Vec<String> = Vec::new();
    for i in 0usize..f.blocks.entries.len() {
        let mut s = String::new();
        if !push_block(&mut s, &f.blocks.entries[i].1) {
            ok = false;
        }
        blk_keys.push(f.blocks.entries[i].0);
        blk_vals.push(s);
    }
    let mut site_keys: Vec<u32> = Vec::new();
    let mut site_vals: Vec<String> = Vec::new();
    for i in 0usize..f.sites.entries.len() {
        let pt: Pt = f.sites.entries[i].1;
        let mut s = String::from_str("⟨");
        push_nat(&mut s, pt.blk as u64);
        s.push_str(", ");
        push_nat(&mut s, pt.at as u64);
        s.push_str("⟩");
        site_keys.push(f.sites.entries[i].0);
        site_vals.push(s);
    }
    if !ok || blk_keys.len() != blk_vals.len() || site_keys.len() != site_vals.len() {
        return false;
    }
    out.push_str("def «");
    out.push_str(name);
    out.push_str("» (Wo : Oracle) (X : Exts) (spec : (CoreD Wo X).Spec) : Fun (CoreD Wo X) :=\n  { arity := ");
    push_nat(out, f.arity as u64);
    out.push_str(", entry := ");
    push_nat(out, f.entry as u64);
    out.push_str(",\n    blocks := ");
    push_tree(out, blk_keys.as_slice(), blk_vals.as_slice(), 0usize, blk_keys.len());
    out.push_str(",\n    sites := ");
    push_tree(out, site_keys.as_slice(), site_vals.as_slice(), 0usize, site_keys.len());
    out.push_str(",\n    spec := spec }\n\n");
    true
}

/// The Lean module for the functions of `hir`.
pub fn core_lean_module(hir: &HirArena, co: &CoreElabOutput) -> String with Alloc {
    let mut out = String::from_str(
        "-- Written by `tlc --emit-core`. Do not edit.\nimport pcb.lean.Blk\n\nnamespace Tlc.Core\nopen Pcb\n\n",
    );
    for i in 0usize..co.item_funs.len() {
        let (item, fid) = co.item_funs[i];
        if (item.index() as usize) >= hir.items.len() {
            continue;
        }
        let name = name_to_string(&hir.item(item).name);
        for k in 0usize..co.prog.funs.entries.len() {
            if co.prog.funs.entries[k].0.raw() != fid.raw() {
                continue;
            }
            if !push_fun(&mut out, name.as_str(), &co.prog.funs.entries[k].1) {
                // The name stays taken, so that a statement about it, or a second function of
                // the same name, fails to check instead of meaning another function.
                out.push_str("-- uses more of Core0 than `--emit-core` covers\ndef «");
                out.push_str(name.as_str());
                out.push_str("» : Unit := ()\n\n");
            }
        }
    }
    out.push_str("end Tlc.Core\n");
    out
}
