//! Decidable equality of the ghost `String` (`compiler/model/spec_str.tl`).
//!
//! The pinned base closure declares `String` but no decision procedure for it, so one is built
//! here, once per unit, when a ghost `==` on strings is used as a `bool`. A string is decided by its
//! `_string_bytes` list: list equality is decided with `Nat.decEq`, and equal byte lists give equal
//! strings because `UInt8` is its `Nat` value (structure eta and proof irrelevance). Every
//! declaration is checked by the kernels like any other; nothing is assumed.

use compiler::model::spec_elab::{ProofState, SpecElabCtx};
use export::ndjson::DefHints;
use lang::bool::bool;
use lang::int::{u8, u32, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use term::arena::{BinderInfo, FVarId, TermId, TermNode};
use term::names::{Name, NameId};

impl SpecElabCtx {
    /// `Decidable (a = b)` for `a b : String`.
    pub(crate) fn string_dec_eq(&mut self, a: TermId, b: TermId) -> TermId with Alloc {
        let nm = self.unit_child_name("_string_dec_eq");
        if !self.emitted_names.contains_key(&nm.index()) {
            self.ensure_string_bytes_helper();
            let list_dec = self.emit_list_nat_dec_eq();
            let inj = self.emit_string_bytes_inj();
            self.emit_string_dec_eq(nm, list_dec, inj);
        }
        let f = self.arena.const_term(nm, &[]);
        self.mk_app2(f, a, b)
    }

    /// From `pf : decide (a = b) = true` with `a b : String`, assumes `a = b`.
    pub(crate) fn assume_decided_string_eq(&mut self, st: &mut ProofState, lhs: TermId, pf: TermId, depth: u32) with Alloc + div {
        let Option::Some((head, p, inst)) = self.unfold_app2(lhs) else { return };
        let TermNode::Const { name, .. } = self.arena.term_node(head) else { return };
        if name != self.base.nm_decidable_decide { return; }
        let Option::Some((_, ty, _, _)) = self.unfold_app3(p) else { return };
        if ty != self.base.string_ty { return; }
        let of_nm = self.arena.intern_name(&Name::str1("of_decide_eq_true"));
        let of_decide = self.arena.const_term(of_nm, &[]);
        let proof = self.mk_app3(of_decide, p, inst, pf);
        self.assume_hyp(st, proof, p, depth);
    }

    /// From `pf : a = b` with distinct string literals `a` and `b`, assumes `False`: the kernels
    /// evaluate `decide (a = a)` to `true` and `decide (a = b)` to `false`.
    pub(crate) fn assume_distinct_string_lits(&mut self, st: &mut ProofState, lhs: TermId, rhs: TermId, pf: TermId, depth: u32) with Alloc + div {
        let a = self.reduce_whnf(lhs, 8u32);
        let b = self.reduce_whnf(rhs, 8u32);
        let (TermNode::StrLit(ra), TermNode::StrLit(rb)) = (self.arena.term_node(a), self.arena.term_node(b)) else { return };
        if str_lits_equal(self.arena.str_lit_bytes(ra), self.arena.str_lit_bytes(rb)) { return; }
        let d = BinderInfo::Default;
        let str_ty = self.base.string_ty;
        let (bt, btr, bfa) = (self.base.bool_ty, self.base.bool_true, self.base.bool_false);
        let (fx, x) = self.fresh_fvar();
        let (fe, _) = self.fresh_fvar();
        let dec_x = self.string_dec_eq(a, x);
        let eq_ax = self.mk_eq(str_ty, a, x);
        let decide_x = self.mk_app2(self.base.decidable_decide, eq_ax, dec_x);
        let is_true = self.mk_eq(bt, decide_x, btr);
        let mot_e = self.mk_lam_fv(self.base.nm_h, d, eq_ax, fe, is_true);
        let mot = self.mk_lam_fv(self.base.nm_x, d, str_ty, fx, mot_e);
        let rfl_true = self.mk_eq_refl(bt, btr);
        let rec = self.mk_eq_rec_prop();
        let args = [str_ty, a, mot, rfl_true, b, pf];
        let decided_true = self.mk_app_n(rec, args.as_slice());
        let dec_b = self.string_dec_eq(a, b);
        let eq_ab = self.mk_eq(str_ty, a, b);
        let decide_b = self.mk_app2(self.base.decidable_decide, eq_ab, dec_b);
        let rfl_false = self.mk_eq_refl(bt, bfa);
        let not_true = self.mk_app2(self.base.bool_ne_true_of_eq_false, decide_b, rfl_false);
        let fals = self.arena.app(not_true, decided_true);
        self.assume_hyp(st, fals, self.base.false_ty, depth);
    }

    /// `decide (a = b)` for string literals `a` and `b` as `true` or `false`; `t` otherwise. The
    /// kernels check the answer by evaluating `_string_dec_eq`.
    pub(crate) fn eval_string_decide(&mut self, t: TermId, fuel: u32) -> TermId with Alloc + div {
        let Option::Some((_, p, _)) = self.unfold_app2(t) else { return t };
        let Option::Some((eq, ty, lhs, rhs)) = self.unfold_app3(p) else { return t };
        let TermNode::Const { name, .. } = self.arena.term_node(eq) else { return t };
        if name != self.base.nm_eq || ty != self.base.string_ty { return t; }
        let a = self.reduce_whnf(lhs, fuel);
        let b = self.reduce_whnf(rhs, fuel);
        let (TermNode::StrLit(ra), TermNode::StrLit(rb)) = (self.arena.term_node(a), self.arena.term_node(b)) else { return t };
        if str_lits_equal(self.arena.str_lit_bytes(ra), self.arena.str_lit_bytes(rb)) {
            self.base.bool_true
        } else {
            self.base.bool_false
        }
    }

    /// `List.cons h t : List a`.
    fn mk_cons(&mut self, a: TermId, h: TermId, t: TermId) -> TermId with Alloc {
        self.mk_app3(self.base.list_cons_0, a, h, t)
    }

    /// `List.rec.{l, 0}` over `xs : List a` with motive `mot`.
    fn mk_list_cases(&mut self, to_prop: bool, a: TermId, mot: TermId, nil_br: TermId, cons_br: TermId, xs: TermId) -> TermId with Alloc {
        let rec = if to_prop { self.base.list_rec_0_0 } else { self.base.list_rec_1_0 };
        self.mk_app5(rec, a, mot, nil_br, cons_br, xs)
    }

    /// The `cons` branch `fun h t ih => body` of a `List.rec` over `List a`, with `ih : ih_ty`.
    fn mk_cons_br(&mut self, a: TermId, la: TermId, h: (FVarId, TermId), t: (FVarId, TermId), ih: (FVarId, TermId), ih_ty: TermId, body: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let l1 = self.mk_lam_fv(self.base.nm_ih, d, ih_ty, ih.0, body);
        let l2 = self.mk_lam_fv(self.base.nm_t, d, la, t.0, l1);
        self.mk_lam_fv(self.base.nm_h, d, a, h.0, l2)
    }

    /// `False` from `h : [] = y :: ys` over `List a` (`a : Type`).
    fn mk_nil_ne_cons(&mut self, a: TermId, y: TermId, ys: TermId, h: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let la = self.arena.app(self.base.list_0, a);
        let nil = self.arena.app(self.base.list_nil_0, a);
        let (fl, l) = self.fresh_fvar();
        let (fm, _) = self.fresh_fvar();
        let prop_mot = self.mk_lam_fv(self.base.nm_t, d, la, fm, self.base.prop_ty);
        let (fh, hh) = self.fresh_fvar();
        let (ft, tt) = self.fresh_fvar();
        let (fi, ih) = self.fresh_fvar();
        let cons_br = self.mk_cons_br(a, la, (fh, hh), (ft, tt), (fi, ih), self.base.prop_ty, self.base.false_ty);
        let is_nil = self.mk_list_cases(false, a, prop_mot, self.base.true_ty, cons_br, l);
        let (fe, _) = self.fresh_fvar();
        let eq_l = self.mk_eq(la, nil, l);
        let inner = self.mk_lam_fv(self.base.nm_h, d, eq_l, fe, is_nil);
        let mot = self.mk_lam_fv(self.base.nm_t, d, la, fl, inner);
        let rec = self.mk_eq_rec_prop();
        let cons = self.mk_cons(a, y, ys);
        let args = [la, nil, mot, self.base.true_intro, cons, h];
        self.mk_app_n(rec, args.as_slice())
    }

    /// `Eq.rec.{0, 1}`: transport of a proof along an equality in a `Type`.
    fn mk_eq_rec_prop(&mut self) -> TermId with Alloc {
        let nm = self.arena.intern_name(&Name::str2("Eq", "rec"));
        let lvls = [self.base.lvl_zero, self.base.lvl_one];
        self.arena.const_term(nm, lvls.as_slice())
    }

    /// `_list_nat_dec_eq : ∀ a b : List Nat, Decidable (a = b)`.
    fn emit_list_nat_dec_eq(&mut self) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let nat = self.base.nat_ty;
        let la = self.arena.app(self.base.list_0, nat);
        let nil = self.arena.app(self.base.list_nil_0, nat);
        let (fa, a) = self.fresh_fvar();
        let (fb, b) = self.fresh_fvar();
        let (fm, m) = self.fresh_fvar();
        let dec_ab = self.mk_dec_eq_ty(la, m, b);
        let all_b = self.mk_forall_fv(self.base.nm_b, d, la, fb, dec_ab);
        let outer_mot = self.mk_lam_fv(self.base.nm_a, d, la, fm, all_b);

        // `nil`: `[] = []`, and `[] ≠ y :: ys`.
        let (fb0, b0) = self.fresh_fvar();
        let (fm0, m0) = self.fresh_fvar();
        let dec_nil = self.mk_dec_eq_ty(la, nil, m0);
        let nil_mot = self.mk_lam_fv(self.base.nm_b, d, la, fm0, dec_nil);
        let eq_nil = self.mk_eq(la, nil, nil);
        let rfl_nil = self.mk_eq_refl(la, nil);
        let nil_yes = self.mk_app2(self.base.decidable_is_true, eq_nil, rfl_nil);
        let (fy, y) = self.fresh_fvar();
        let (fys, ys) = self.fresh_fvar();
        let (fi, ih) = self.fresh_fvar();
        let cons_y = self.mk_cons(nat, y, ys);
        let eq_ny = self.mk_eq(la, nil, cons_y);
        let (fh, h) = self.fresh_fvar();
        let absurd = self.mk_nil_ne_cons(nat, y, ys, h);
        let ne = self.mk_lam_fv(self.base.nm_h, d, eq_ny, fh, absurd);
        let no = self.mk_app2(self.base.decidable_is_false, eq_ny, ne);
        let ih_ty = self.mk_dec_eq_ty(la, nil, ys);
        let nil_cons = self.mk_cons_br(nat, la, (fy, y), (fys, ys), (fi, ih), ih_ty, no);
        let nil_body = self.mk_list_cases(false, nat, nil_mot, nil_yes, nil_cons, b0);
        let nil_br = self.mk_lam_fv(self.base.nm_b, d, la, fb0, nil_body);

        // `x :: xs`: unequal to `[]`; against `y :: ys`, decide the heads and then the tails.
        let (fx, x) = self.fresh_fvar();
        let (fxs, xs) = self.fresh_fvar();
        let (fih, rec_xs) = self.fresh_fvar();
        let cons_x = self.mk_cons(nat, x, xs);
        let (fb1, b1) = self.fresh_fvar();
        let (fm1, m1) = self.fresh_fvar();
        let dec_cx = self.mk_dec_eq_ty(la, cons_x, m1);
        let cons_mot = self.mk_lam_fv(self.base.nm_b, d, la, fm1, dec_cx);
        let eq_cn = self.mk_eq(la, cons_x, nil);
        let (fh2, h2) = self.fresh_fvar();
        let h2s = self.mk_eq_symm(la, cons_x, nil, h2);
        let absurd2 = self.mk_nil_ne_cons(nat, x, xs, h2s);
        let ne2 = self.mk_lam_fv(self.base.nm_h, d, eq_cn, fh2, absurd2);
        let cons_nil = self.mk_app2(self.base.decidable_is_false, eq_cn, ne2);

        let (fy1, y1) = self.fresh_fvar();
        let (fys1, ys1) = self.fresh_fvar();
        let (fi1, ih1) = self.fresh_fvar();
        let cons_y1 = self.mk_cons(nat, y1, ys1);
        let goal = self.mk_eq(la, cons_x, cons_y1);
        let dec_goal = self.arena.app(self.base.decidable_c, goal);
        let head_fn = self.mk_list_head_tail(true);
        let tail_fn = self.mk_list_head_tail(false);
        let eq_heads = self.mk_eq(nat, x, y1);
        let eq_tails = self.mk_eq(la, xs, ys1);
        // Heads differ.
        let (fnx, nx) = self.fresh_fvar();
        let (fc1, c1) = self.fresh_fvar();
        let c1h = self.mk_congr_arg(la, nat, cons_x, cons_y1, head_fn, c1);
        let bad1 = self.arena.app(nx, c1h);
        let ne_h = self.mk_lam_fv(self.base.nm_h, d, goal, fc1, bad1);
        let no_h = self.mk_app2(self.base.decidable_is_false, goal, ne_h);
        let not_heads = self.arena.app(self.base.not_c, eq_heads);
        let br_nh = self.mk_lam_fv(self.base.nm_h, d, not_heads, fnx, no_h);
        // Tails differ.
        let (fnt, nt) = self.fresh_fvar();
        let (fc2, c2) = self.fresh_fvar();
        let c2h = self.mk_congr_arg(la, la, cons_x, cons_y1, tail_fn, c2);
        let bad2 = self.arena.app(nt, c2h);
        let ne_t = self.mk_lam_fv(self.base.nm_h, d, goal, fc2, bad2);
        let no_t = self.mk_app2(self.base.decidable_is_false, goal, ne_t);
        let not_tails = self.arena.app(self.base.not_c, eq_tails);
        let br_nt = self.mk_lam_fv(self.base.nm_h, d, not_tails, fnt, no_t);
        // Both equal.
        let (fhx, hx) = self.fresh_fvar();
        let (fht, ht) = self.fresh_fvar();
        let same = self.mk_cons_congr(nat, x, y1, xs, ys1, hx, ht);
        let yes = self.mk_app2(self.base.decidable_is_true, goal, same);
        let br_t = self.mk_lam_fv(self.base.nm_h, d, eq_tails, fht, yes);
        let dec_tails = self.arena.app(rec_xs, ys1);
        let on_tails = self.mk_app5(self.base.dite_1, dec_goal, eq_tails, dec_tails, br_t, br_nt);
        let br_h = self.mk_lam_fv(self.base.nm_h, d, eq_heads, fhx, on_tails);
        let dec_heads = self.mk_app2(self.base.nat_dec_eq, x, y1);
        let on_heads = self.mk_app5(self.base.dite_1, dec_goal, eq_heads, dec_heads, br_h, br_nh);
        let ih1_ty = self.mk_dec_eq_ty(la, cons_x, ys1);
        let cons_cons = self.mk_cons_br(nat, la, (fy1, y1), (fys1, ys1), (fi1, ih1), ih1_ty, on_heads);
        let cons_body = self.mk_list_cases(false, nat, cons_mot, cons_nil, cons_cons, b1);
        let cons_lam_b = self.mk_lam_fv(self.base.nm_b, d, la, fb1, cons_body);
        let (fb2, b2) = self.fresh_fvar();
        let dec_xs = self.mk_dec_eq_ty(la, xs, b2);
        let rec_ty = self.mk_forall_fv(self.base.nm_b, d, la, fb2, dec_xs);
        let cons_br = self.mk_cons_br(nat, la, (fx, x), (fxs, xs), (fih, rec_xs), rec_ty, cons_lam_b);
        let body = self.mk_list_cases(false, nat, outer_mot, nil_br, cons_br, a);
        let val = self.mk_lam_fv(self.base.nm_a, d, la, fa, body);
        let (fa2, a2) = self.fresh_fvar();
        let (fb3, b3) = self.fresh_fvar();
        let dec_ty = self.mk_dec_eq_ty(la, a2, b3);
        let ty_b = self.mk_forall_fv(self.base.nm_b, d, la, fb3, dec_ty);
        let ty = self.mk_forall_fv(self.base.nm_a, d, la, fa2, ty_b);
        let nm = self.unit_child_name("_list_nat_dec_eq");
        self.record_def(nm, Vec::new(), ty, val, DefHints::Regular(1u32));
        self.arena.const_term(nm, &[])
    }

    /// `Decidable (a = b)` as a type.
    fn mk_dec_eq_ty(&mut self, ty: TermId, a: TermId, b: TermId) -> TermId with Alloc {
        let e = self.mk_eq(ty, a, b);
        self.arena.app(self.base.decidable_c, e)
    }

    /// `head` (with default `0`) or `tail` of a `List Nat`.
    fn mk_list_head_tail(&mut self, head: bool) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let nat = self.base.nat_ty;
        let la = self.arena.app(self.base.list_0, nat);
        let res = if head { nat } else { la };
        let dflt = if head { self.arena.nat_lit(0u64) } else { self.arena.app(self.base.list_nil_0, nat) };
        let (fl, l) = self.fresh_fvar();
        let (fm, _) = self.fresh_fvar();
        let mot = self.mk_lam_fv(self.base.nm_t, d, la, fm, res);
        let (fh, h) = self.fresh_fvar();
        let (ft, t) = self.fresh_fvar();
        let (fi, ih) = self.fresh_fvar();
        let pick = if head { h } else { t };
        let cons_br = self.mk_cons_br(nat, la, (fh, h), (ft, t), (fi, ih), res, pick);
        let body = self.mk_list_cases(false, nat, mot, dflt, cons_br, l);
        self.mk_lam_fv(self.base.nm_t, d, la, fl, body)
    }

    /// `x :: xs = y :: ys` from `hx : x = y` and `ht : xs = ys` over `List a`.
    fn mk_cons_congr(&mut self, a: TermId, x: TermId, y: TermId, xs: TermId, ys: TermId, hx: TermId, ht: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let la = self.arena.app(self.base.list_0, a);
        let (fz, z) = self.fresh_fvar();
        let cz = self.mk_cons(a, z, xs);
        let on_head = self.mk_lam_fv(self.base.nm_z, d, a, fz, cz);
        let h1 = self.mk_congr_arg(a, la, x, y, on_head, hx);
        let (fl, l) = self.fresh_fvar();
        let cl = self.mk_cons(a, y, l);
        let on_tail = self.mk_lam_fv(self.base.nm_t, d, la, fl, cl);
        let h2 = self.mk_congr_arg(la, la, xs, ys, on_tail, ht);
        let lhs = self.mk_cons(a, x, xs);
        let mid = self.mk_cons(a, y, xs);
        let rhs = self.mk_cons(a, y, ys);
        self.mk_eq_trans(la, lhs, mid, rhs, h1, h2)
    }

    /// `_string_bytes_inj : ∀ a b : String, _string_bytes a = _string_bytes b → a = b`, through
    /// `_fin_val_inj`, `_uint8_val_inj` and `_bytes_map_inj`.
    fn emit_string_bytes_inj(&mut self) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let nat = self.base.nat_ty;
        let fin_nm = self.arena.intern_name(&Name::str1("Fin"));
        let fin_mk_nm = self.arena.intern_name(&Name::str2("Fin", "mk"));
        let fin_c = self.arena.const_term(fin_nm, &[]);
        let fin_mk = self.arena.const_term(fin_mk_nm, &[]);

        // `_fin_val_inj : ∀ (n : Nat) (f g : Fin n), f.val = g.val → f = g`.
        let (fnn, n) = self.fresh_fvar();
        let (ff, f) = self.fresh_fvar();
        let (fg, g) = self.fresh_fvar();
        let (fhh, h) = self.fresh_fvar();
        let fin_n = self.arena.app(fin_c, n);
        let fv = self.arena.proj(fin_nm, 0u32, f);
        let gv = self.arena.proj(fin_nm, 0u32, g);
        let gl = self.arena.proj(fin_nm, 1u32, g);
        let (fm, m) = self.fresh_fvar();
        let (fe, _) = self.fresh_fvar();
        let (fhm, hm) = self.fresh_fvar();
        let lt_m = self.mk_app2(self.base.nat_lt, m, n);
        let mk_m = self.mk_app3(fin_mk, n, m, hm);
        let eq_m = self.mk_eq(fin_n, f, mk_m);
        let all_hm = self.mk_forall_fv(self.base.nm_h, d, lt_m, fhm, eq_m);
        let eq_vm = self.mk_eq(nat, fv, m);
        let mot_e = self.mk_lam_fv(self.base.nm_h, d, eq_vm, fe, all_hm);
        let mot = self.mk_lam_fv(self.base.nm_x, d, nat, fm, mot_e);
        let (fhv, _) = self.fresh_fvar();
        let lt_v = self.mk_app2(self.base.nat_lt, fv, n);
        let rfl_f = self.mk_eq_refl(fin_n, f);
        let base_case = self.mk_lam_fv(self.base.nm_h, d, lt_v, fhv, rfl_f);
        let rec = self.mk_eq_rec_prop();
        let rec_args = [nat, fv, mot, base_case, gv, h];
        let moved = self.mk_app_n(rec, rec_args.as_slice());
        let proof = self.arena.app(moved, gl);
        let eq_v = self.mk_eq(nat, fv, gv);
        let eq_fg = self.mk_eq(fin_n, f, g);
        let val_h = self.mk_lam_fv(self.base.nm_h, d, eq_v, fhh, proof);
        let val_g = self.mk_lam_fv(self.base.nm_y, d, fin_n, fg, val_h);
        let val_f = self.mk_lam_fv(self.base.nm_x, d, fin_n, ff, val_g);
        let val = self.mk_lam_fv(self.base.nm_x, d, nat, fnn, val_f);
        let ty_h = self.mk_forall_fv(self.base.nm_h, d, eq_v, fhh, eq_fg);
        let ty_g = self.mk_forall_fv(self.base.nm_y, d, fin_n, fg, ty_h);
        let ty_f = self.mk_forall_fv(self.base.nm_x, d, fin_n, ff, ty_g);
        let ty = self.mk_forall_fv(self.base.nm_x, d, nat, fnn, ty_f);
        let fin_inj_nm = self.unit_child_name("_fin_val_inj");
        self.record_thm(fin_inj_nm, Vec::new(), ty, val, true);
        let fin_inj = self.arena.const_term(fin_inj_nm, &[]);

        // `_uint8_val_inj : ∀ u v : UInt8, u.toBitVec.toFin.val = v.toBitVec.toFin.val → u = v`.
        let u8_nm = self.arena.intern_name(&Name::str1("UInt8"));
        let bv_nm = self.arena.intern_name(&Name::str1("BitVec"));
        let of_bv_nm = self.arena.intern_name(&Name::str2("UInt8", "ofBitVec"));
        let of_fin_nm = self.arena.intern_name(&Name::str2("BitVec", "ofFin"));
        let u8_ty = self.arena.const_term(u8_nm, &[]);
        let of_bv = self.arena.const_term(of_bv_nm, &[]);
        let of_fin = self.arena.const_term(of_fin_nm, &[]);
        let width = self.arena.nat_lit(8u64);
        let bound = self.arena.nat_lit(256u64);
        let fin_256 = self.arena.app(fin_c, bound);
        let (fu, u) = self.fresh_fvar();
        let (fv2, v) = self.fresh_fvar();
        let (fhv2, hv) = self.fresh_fvar();
        let u_bv = self.arena.proj(u8_nm, 0u32, u);
        let v_bv = self.arena.proj(u8_nm, 0u32, v);
        let u_fin = self.arena.proj(bv_nm, 0u32, u_bv);
        let v_fin = self.arena.proj(bv_nm, 0u32, v_bv);
        let u_val = self.arena.proj(fin_nm, 0u32, u_fin);
        let v_val = self.arena.proj(fin_nm, 0u32, v_fin);
        let (fz, z) = self.fresh_fvar();
        let bv_z = self.mk_app2(of_fin, width, z);
        let u8_z = self.arena.app(of_bv, bv_z);
        let wrap = self.mk_lam_fv(self.base.nm_z, d, fin_256, fz, u8_z);
        let fin_args = [bound, u_fin, v_fin, hv];
        let fins = self.mk_app_n(fin_inj, fin_args.as_slice());
        let same_u8 = self.mk_congr_arg(fin_256, u8_ty, u_fin, v_fin, wrap, fins);
        let eq_vals = self.mk_eq(nat, u_val, v_val);
        let eq_uv = self.mk_eq(u8_ty, u, v);
        let val_h = self.mk_lam_fv(self.base.nm_h, d, eq_vals, fhv2, same_u8);
        let val_v = self.mk_lam_fv(self.base.nm_y, d, u8_ty, fv2, val_h);
        let val = self.mk_lam_fv(self.base.nm_x, d, u8_ty, fu, val_v);
        let ty_h = self.mk_forall_fv(self.base.nm_h, d, eq_vals, fhv2, eq_uv);
        let ty_v = self.mk_forall_fv(self.base.nm_y, d, u8_ty, fv2, ty_h);
        let ty = self.mk_forall_fv(self.base.nm_x, d, u8_ty, fu, ty_v);
        let u8_inj_nm = self.unit_child_name("_uint8_val_inj");
        self.record_thm(u8_inj_nm, Vec::new(), ty, val, true);
        let u8_inj = self.arena.const_term(u8_inj_nm, &[]);

        let map_inj = self.emit_bytes_map_inj(u8_ty, u8_nm, bv_nm, fin_nm, u8_inj);
        self.emit_inj_of_map(u8_ty, map_inj)
    }

    /// The byte list of a `List UInt8`, as `_string_bytes` maps it.
    fn mk_bytes_map(&mut self, u8_ty: TermId, u8_nm: NameId, bv_nm: NameId, fin_nm: NameId, xs: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let nat = self.base.nat_ty;
        let list_u8 = self.arena.app(self.base.list_0, u8_ty);
        let list_nat = self.arena.app(self.base.list_0, nat);
        let (fm, _) = self.fresh_fvar();
        let mot = self.mk_lam_fv(self.base.nm_t, d, list_u8, fm, list_nat);
        let nil = self.arena.app(self.base.list_nil_0, nat);
        let (fb, b) = self.fresh_fvar();
        let (ft, t) = self.fresh_fvar();
        let (fi, ih) = self.fresh_fvar();
        let b_val = self.mk_u8_val(u8_nm, bv_nm, fin_nm, b);
        let consed = self.mk_cons(nat, b_val, ih);
        let cons_br = self.mk_cons_br(u8_ty, list_u8, (fb, b), (ft, t), (fi, ih), list_nat, consed);
        self.mk_list_cases(false, u8_ty, mot, nil, cons_br, xs)
    }

    fn mk_u8_val(&mut self, u8_nm: NameId, bv_nm: NameId, fin_nm: NameId, b: TermId) -> TermId with Alloc {
        let bv = self.arena.proj(u8_nm, 0u32, b);
        let fin = self.arena.proj(bv_nm, 0u32, bv);
        self.arena.proj(fin_nm, 0u32, fin)
    }

    /// `_bytes_map_inj : ∀ a b : List UInt8, map a = map b → a = b`.
    fn emit_bytes_map_inj(&mut self, u8_ty: TermId, u8_nm: NameId, bv_nm: NameId, fin_nm: NameId, u8_inj: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let nat = self.base.nat_ty;
        let lu = self.arena.app(self.base.list_0, u8_ty);
        let ln = self.arena.app(self.base.list_0, nat);
        let nil = self.arena.app(self.base.list_nil_0, u8_ty);
        let map_nil = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, nil);

        // motive `fun a => ∀ b, map a = map b → a = b`.
        let (fa, a) = self.fresh_fvar();
        let (fb, b) = self.fresh_fvar();
        let map_a = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, a);
        let map_b = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, b);
        let (fh, _) = self.fresh_fvar();
        let eq_maps = self.mk_eq(ln, map_a, map_b);
        let eq_ab = self.mk_eq(lu, a, b);
        let imp = self.mk_forall_fv(self.base.nm_h, d, eq_maps, fh, eq_ab);
        let all_b = self.mk_forall_fv(self.base.nm_b, d, lu, fb, imp);
        let mot = self.mk_lam_fv(self.base.nm_a, d, lu, fa, all_b);

        // `a = []`.
        let (fb0, b0) = self.fresh_fvar();
        let (fm0, m0) = self.fresh_fvar();
        let map_m0 = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, m0);
        let prem0 = self.mk_eq(ln, map_nil, map_m0);
        let concl0 = self.mk_eq(lu, nil, m0);
        let (fp0, _) = self.fresh_fvar();
        let imp0 = self.mk_forall_fv(self.base.nm_h, d, prem0, fp0, concl0);
        let mot0 = self.mk_lam_fv(self.base.nm_b, d, lu, fm0, imp0);
        let (fe0, _) = self.fresh_fvar();
        let rfl_nil = self.mk_eq_refl(lu, nil);
        let prem_nn = self.mk_eq(ln, map_nil, map_nil);
        let nil_nil = self.mk_lam_fv(self.base.nm_h, d, prem_nn, fe0, rfl_nil);
        let (fy, y) = self.fresh_fvar();
        let (fys, ys) = self.fresh_fvar();
        let (fi, ih) = self.fresh_fvar();
        let cons_y = self.mk_cons(u8_ty, y, ys);
        let map_cy = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, cons_y);
        let y_val = self.mk_u8_val(u8_nm, bv_nm, fin_nm, y);
        let map_ys = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, ys);
        let prem1 = self.mk_eq(ln, map_nil, map_cy);
        let goal1 = self.mk_eq(lu, nil, cons_y);
        let (fc, c) = self.fresh_fvar();
        let fals = self.mk_nil_ne_cons(nat, y_val, map_ys, c);
        let elim = self.mk_app2(self.base.false_elim_0, goal1, fals);
        let body1 = self.mk_lam_fv(self.base.nm_h, d, prem1, fc, elim);
        let prem_ih = self.mk_eq(ln, map_nil, map_ys);
        let concl_ih = self.mk_eq(lu, nil, ys);
        let (fp1, _) = self.fresh_fvar();
        let ih_ty = self.mk_forall_fv(self.base.nm_h, d, prem_ih, fp1, concl_ih);
        let cons0 = self.mk_cons_br(u8_ty, lu, (fy, y), (fys, ys), (fi, ih), ih_ty, body1);
        let split0 = self.mk_list_cases(true, u8_ty, mot0, nil_nil, cons0, b0);
        let br_nil = self.mk_lam_fv(self.base.nm_b, d, lu, fb0, split0);

        // `a = x :: xs`.
        let (fx, x) = self.fresh_fvar();
        let (fxs, xs) = self.fresh_fvar();
        let (fih, rec_xs) = self.fresh_fvar();
        let cons_x = self.mk_cons(u8_ty, x, xs);
        let map_cx = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, cons_x);
        let x_val = self.mk_u8_val(u8_nm, bv_nm, fin_nm, x);
        let map_xs = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, xs);
        let (fb1, b1) = self.fresh_fvar();
        let (fm1, m1) = self.fresh_fvar();
        let map_m1 = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, m1);
        let prem2 = self.mk_eq(ln, map_cx, map_m1);
        let concl2 = self.mk_eq(lu, cons_x, m1);
        let (fp2, _) = self.fresh_fvar();
        let imp2 = self.mk_forall_fv(self.base.nm_h, d, prem2, fp2, concl2);
        let mot1 = self.mk_lam_fv(self.base.nm_b, d, lu, fm1, imp2);
        // `x :: xs ≠ []`.
        let prem3 = self.mk_eq(ln, map_cx, map_nil);
        let goal3 = self.mk_eq(lu, cons_x, nil);
        let (fc3, c3) = self.fresh_fvar();
        let c3s = self.mk_eq_symm(ln, map_cx, map_nil, c3);
        let fals3 = self.mk_nil_ne_cons(nat, x_val, map_xs, c3s);
        let elim3 = self.mk_app2(self.base.false_elim_0, goal3, fals3);
        let cons_nil = self.mk_lam_fv(self.base.nm_h, d, prem3, fc3, elim3);
        // `x :: xs` against `y :: ys`.
        let (fy2, y2) = self.fresh_fvar();
        let (fys2, ys2) = self.fresh_fvar();
        let (fi2, ih2) = self.fresh_fvar();
        let cons_y2 = self.mk_cons(u8_ty, y2, ys2);
        let map_cy2 = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, cons_y2);
        let y2_val = self.mk_u8_val(u8_nm, bv_nm, fin_nm, y2);
        let map_ys2 = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, ys2);
        let prem4 = self.mk_eq(ln, map_cx, map_cy2);
        let (fc4, c4) = self.fresh_fvar();
        let head_fn = self.mk_list_head_tail(true);
        let tail_fn = self.mk_list_head_tail(false);
        let heads = self.mk_congr_arg(ln, nat, map_cx, map_cy2, head_fn, c4);
        let tails = self.mk_congr_arg(ln, ln, map_cx, map_cy2, tail_fn, c4);
        let hx_args = [x, y2, heads];
        let hx = self.mk_app_n(u8_inj, hx_args.as_slice());
        let htail = self.mk_app2(rec_xs, ys2, tails);
        let joined = self.mk_cons_congr(u8_ty, x, y2, xs, ys2, hx, htail);
        let body4 = self.mk_lam_fv(self.base.nm_h, d, prem4, fc4, joined);
        let prem_ih2 = self.mk_eq(ln, map_cx, map_ys2);
        let concl_ih2 = self.mk_eq(lu, cons_x, ys2);
        let (fp3, _) = self.fresh_fvar();
        let ih2_ty = self.mk_forall_fv(self.base.nm_h, d, prem_ih2, fp3, concl_ih2);
        let cons_cons = self.mk_cons_br(u8_ty, lu, (fy2, y2), (fys2, ys2), (fi2, ih2), ih2_ty, body4);
        let split1 = self.mk_list_cases(true, u8_ty, mot1, cons_nil, cons_cons, b1);
        let br_lam = self.mk_lam_fv(self.base.nm_b, d, lu, fb1, split1);
        // `rec_xs : ∀ b, map xs = map b → xs = b`.
        let (fb4, b4) = self.fresh_fvar();
        let map_b4 = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, b4);
        let prem5 = self.mk_eq(ln, map_xs, map_b4);
        let concl5 = self.mk_eq(lu, xs, b4);
        let (fp5, _) = self.fresh_fvar();
        let imp5 = self.mk_forall_fv(self.base.nm_h, d, prem5, fp5, concl5);
        let rec_ty = self.mk_forall_fv(self.base.nm_b, d, lu, fb4, imp5);
        let br_cons = self.mk_cons_br(u8_ty, lu, (fx, x), (fxs, xs), (fih, rec_xs), rec_ty, br_lam);
        let (fv, av) = self.fresh_fvar();
        let body = self.mk_list_cases(true, u8_ty, mot, br_nil, br_cons, av);
        let val = self.mk_lam_fv(self.base.nm_a, d, lu, fv, body);
        let (ft_a, t_a) = self.fresh_fvar();
        let (ft_b, t_b) = self.fresh_fvar();
        let ma = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, t_a);
        let mb = self.mk_bytes_map(u8_ty, u8_nm, bv_nm, fin_nm, t_b);
        let premt = self.mk_eq(ln, ma, mb);
        let conclt = self.mk_eq(lu, t_a, t_b);
        let (fpt, _) = self.fresh_fvar();
        let impt = self.mk_forall_fv(self.base.nm_h, d, premt, fpt, conclt);
        let ty_b = self.mk_forall_fv(self.base.nm_b, d, lu, ft_b, impt);
        let ty = self.mk_forall_fv(self.base.nm_a, d, lu, ft_a, ty_b);
        let nm = self.unit_child_name("_bytes_map_inj");
        self.record_thm(nm, Vec::new(), ty, val, true);
        self.arena.const_term(nm, &[])
    }

    /// `_string_bytes_inj` from `_bytes_map_inj`.
    fn emit_inj_of_map(&mut self, u8_ty: TermId, map_inj: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let nat = self.base.nat_ty;
        let str_ty = self.base.string_ty;
        let str_nm = self.arena.intern_name(&Name::str1("String"));
        let ba_nm = self.arena.intern_name(&Name::str1("ByteArray"));
        let arr_nm = self.arena.intern_name(&Name::str1("Array"));
        let ba_ty = self.arena.const_term(ba_nm, &[]);
        let of_ba_nm = self.arena.intern_name(&Name::str2("String", "ofByteArray"));
        let of_ba = self.arena.const_term(of_ba_nm, &[]);
        let valid_nm = self.arena.intern_name(&Name::str2("ByteArray", "IsValidUTF8"));
        let valid_c = self.arena.const_term(valid_nm, &[]);
        let ba_mk_nm = self.arena.intern_name(&Name::str2("ByteArray", "mk"));
        let ba_mk = self.arena.const_term(ba_mk_nm, &[]);
        let arr_mk_nm = self.arena.intern_name(&Name::str2("Array", "mk"));
        let arr_mk = self.arena.const_term(arr_mk_nm, &[self.base.lvl_zero]);
        let lu = self.arena.app(self.base.list_0, u8_ty);
        let ln = self.arena.app(self.base.list_0, nat);
        let bytes_fn = self.helpers.string_bytes_def;

        let (fa, a) = self.fresh_fvar();
        let (fb, b) = self.fresh_fvar();
        let (fh, h) = self.fresh_fvar();
        let a_ba = self.arena.proj(str_nm, 0u32, a);
        let b_ba = self.arena.proj(str_nm, 0u32, b);
        let a_arr = self.arena.proj(ba_nm, 0u32, a_ba);
        let b_arr = self.arena.proj(ba_nm, 0u32, b_ba);
        let a_list = self.arena.proj(arr_nm, 0u32, a_arr);
        let b_list = self.arena.proj(arr_nm, 0u32, b_arr);
        let lists = self.mk_app3(map_inj, a_list, b_list, h);
        let (fl, l) = self.fresh_fvar();
        let arr_l = self.mk_app2(arr_mk, u8_ty, l);
        let ba_l = self.arena.app(ba_mk, arr_l);
        let wrap = self.mk_lam_fv(self.base.nm_t, d, lu, fl, ba_l);
        let same_ba = self.mk_congr_arg(lu, ba_ty, a_list, b_list, wrap, lists);
        // Transport along `a.toByteArray = b.toByteArray`, generalizing the validity proof.
        let (fm, m) = self.fresh_fvar();
        let (fe, _) = self.fresh_fvar();
        let (fv, v) = self.fresh_fvar();
        let valid_m = self.arena.app(valid_c, m);
        let mk_m = self.mk_app2(of_ba, m, v);
        let eq_m = self.mk_eq(str_ty, a, mk_m);
        let all_v = self.mk_forall_fv(self.base.nm_h, d, valid_m, fv, eq_m);
        let eq_am = self.mk_eq(ba_ty, a_ba, m);
        let mot_e = self.mk_lam_fv(self.base.nm_h, d, eq_am, fe, all_v);
        let mot = self.mk_lam_fv(self.base.nm_x, d, ba_ty, fm, mot_e);
        let (fv0, _) = self.fresh_fvar();
        let valid_a = self.arena.app(valid_c, a_ba);
        let rfl_a = self.mk_eq_refl(str_ty, a);
        let base_case = self.mk_lam_fv(self.base.nm_h, d, valid_a, fv0, rfl_a);
        let rec = self.mk_eq_rec_prop();
        let rec_args = [ba_ty, a_ba, mot, base_case, b_ba, same_ba];
        let moved = self.mk_app_n(rec, rec_args.as_slice());
        let b_valid = self.arena.proj(str_nm, 1u32, b);
        let proof = self.arena.app(moved, b_valid);
        let bytes_a = self.arena.app(bytes_fn, a);
        let bytes_b = self.arena.app(bytes_fn, b);
        let eq_bytes = self.mk_eq(ln, bytes_a, bytes_b);
        let eq_strs = self.mk_eq(str_ty, a, b);
        let val_h = self.mk_lam_fv(self.base.nm_h, d, eq_bytes, fh, proof);
        let val_b = self.mk_lam_fv(self.base.nm_b, d, str_ty, fb, val_h);
        let val = self.mk_lam_fv(self.base.nm_a, d, str_ty, fa, val_b);
        let ty_h = self.mk_forall_fv(self.base.nm_h, d, eq_bytes, fh, eq_strs);
        let ty_b = self.mk_forall_fv(self.base.nm_b, d, str_ty, fb, ty_h);
        let ty = self.mk_forall_fv(self.base.nm_a, d, str_ty, fa, ty_b);
        let nm = self.unit_child_name("_string_bytes_inj");
        self.record_thm(nm, Vec::new(), ty, val, true);
        self.arena.const_term(nm, &[])
    }

    /// `_string_dec_eq : ∀ a b : String, Decidable (a = b)`.
    fn emit_string_dec_eq(&mut self, nm: NameId, list_dec: TermId, inj: TermId) with Alloc {
        let d = BinderInfo::Default;
        let str_ty = self.base.string_ty;
        let ln = self.arena.app(self.base.list_0, self.base.nat_ty);
        let bytes_fn = self.helpers.string_bytes_def;
        let (fa, a) = self.fresh_fvar();
        let (fb, b) = self.fresh_fvar();
        let bytes_a = self.arena.app(bytes_fn, a);
        let bytes_b = self.arena.app(bytes_fn, b);
        let eq_bytes = self.mk_eq(ln, bytes_a, bytes_b);
        let goal = self.mk_eq(str_ty, a, b);
        let dec_goal = self.arena.app(self.base.decidable_c, goal);
        let (ft, t) = self.fresh_fvar();
        let inj_args = [a, b, t];
        let pf = self.mk_app_n(inj, inj_args.as_slice());
        let yes = self.mk_app2(self.base.decidable_is_true, goal, pf);
        let br_t = self.mk_lam_fv(self.base.nm_h, d, eq_bytes, ft, yes);
        let (fnh, nh) = self.fresh_fvar();
        let (fe, e) = self.fresh_fvar();
        let same = self.mk_congr_arg(str_ty, ln, a, b, bytes_fn, e);
        let bad = self.arena.app(nh, same);
        let ne = self.mk_lam_fv(self.base.nm_h, d, goal, fe, bad);
        let no = self.mk_app2(self.base.decidable_is_false, goal, ne);
        let not_bytes = self.arena.app(self.base.not_c, eq_bytes);
        let br_f = self.mk_lam_fv(self.base.nm_h, d, not_bytes, fnh, no);
        let dec_bytes = self.mk_app2(list_dec, bytes_a, bytes_b);
        let body = self.mk_app5(self.base.dite_1, dec_goal, eq_bytes, dec_bytes, br_t, br_f);
        let val_b = self.mk_lam_fv(self.base.nm_b, d, str_ty, fb, body);
        let val = self.mk_lam_fv(self.base.nm_a, d, str_ty, fa, val_b);
        let ty_b = self.mk_forall_fv(self.base.nm_b, d, str_ty, fb, dec_goal);
        let ty = self.mk_forall_fv(self.base.nm_a, d, str_ty, fa, ty_b);
        self.record_def(nm, Vec::new(), ty, val, DefHints::Regular(1u32));
    }
}

/// Byte equality of two string literals.
fn str_lits_equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    let mut i = 0usize;
    while i < a.len() decreases a.len() - i {
        if a[i] != b[i] { return false; }
        i += 1usize;
    }
    true
}
