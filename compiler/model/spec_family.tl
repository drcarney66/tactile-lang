//! Indexed families of propositions (`compiler/model/spec_family.tl`).
//!
//! `ghost enum F(i: I) -> Prop { rule(x: X) requires P ensures F(e), .. }` is a CIC inductive
//! family: each rule is a constructor whose fields are the rule's binders, then its premises.
//! Families that use each other form one mutual block (Tarjan's components, found on demand).
//! Leading binders every rule passes unchanged are parameters. A premise that uses a family of the
//! block must be `forall ys, G(args)` (strict positivity); anything else is refused. The block and
//! its recursors are written as the kernels build them, and the kernels check both.
//!
//! In a proof, `F::rule(..)` applies a constructor, and `induction h using F { rule(x, h1) => ..,
//! G(y) => motive }` applies the recursor to the premise `h: F(..)`.

use compiler::front::lex::Span;
use compiler::front::parse::{ArmBody, AstArena, ClauseKind, ExprId, ImplMemberKind, IndArm, ItemKind, LawItem, TypePathAst, ValueParamAst};
use compiler::front::spec_src::{SrcTy, induction_mark, pat_ident_name, span_to_string, str_eq, type_path_last, type_path_segs};
use compiler::model::spec_ast::{AstCrateState, AstProofEnv, LawIhBind};
use compiler::model::spec_elab::{DefMeta, LawMeta, ProofState, SpecCtor, SpecDecl, SpecElabCtx, SpecElabErr, SpecInductType, SpecRec, SpecRecRule, VarBind};
use compiler::model::spec_ob::{AstLocal, ObProof, wrap_obligations};
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u32, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use term::arena::{BinderInfo, FVarId, LevelId, TermId, TermNode};
use term::debruijn::{instantiate1, open_binder};
use term::names::{Name, NameId};

/// A binder of a family or a rule, as a free variable.
pub(crate) struct FamVar {
    name: String,
    nm: NameId,
    fv: FVarId,
    term: TermId,
    ty: TermId,
    src: SrcTy,
}

impl Drop for FamVar {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamVar { name, nm: _, fv: _, term: _, ty: _, src: _ } = self;
        let _ = name;
    }
}

impl FamVar {
    fn copy_var(&self) -> FamVar with Alloc {
        FamVar { name: self.name.clone(), nm: self.nm, fv: self.fv, term: self.term, ty: self.ty, src: self.src }
    }
}

/// A recursive premise `forall ys, G(args)` of the block's member `G`.
pub(crate) struct FamRec {
    member: usize,
    ys: Vec<FamVar>,
    args: Vec<TermId>,
}

impl Drop for FamRec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamRec { member: _, ys, args } = self;
        let _ = (ys, args);
    }
}

pub(crate) struct FamPrem {
    label: String,
    fv: FVarId,
    term: TermId,
    ty: TermId,
    rec: Option<FamRec>,
}

impl Drop for FamPrem {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamPrem { label, fv: _, term: _, ty: _, rec } = self;
        let _ = (label, rec);
    }
}

pub(crate) struct FamRule {
    name: String,
    full: String,
    law_key: u32,
    vars: Vec<FamVar>,
    premises: Vec<FamPrem>,
    /// The conclusion's arguments.
    args: Vec<TermId>,
}

impl Drop for FamRule {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamRule { name, full, law_key: _, vars, premises, args } = self;
        let _ = (name, full, vars, premises, args);
    }
}

pub(crate) struct FamMember {
    fidx: usize,
    key_id: u32,
    name: String,
    cic: NameId,
    /// The signature's binders (after `emit`, only the indices).
    sig: Vec<FamVar>,
    rules: Vec<FamRule>,
    obs: Vec<ObProof>,
}

impl Drop for FamMember {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamMember { fidx: _, key_id: _, name, cic: _, sig, rules, obs } = self;
        let _ = (name, sig, rules, obs);
    }
}

/// An emitted mutual block, its rules written over the shared parameters.
pub(crate) struct FamBlock {
    params: Vec<FamVar>,
    members: Vec<FamMember>,
    /// The recursor eliminates into `Sort u`.
    large: bool,
}

impl Drop for FamBlock {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamBlock { params, members, large: _ } = self;
        let _ = (params, members);
    }
}

/// A premise a proof can name in `induction`.
pub(crate) struct FamLabel {
    name: String,
    pf: TermId,
    prop: TermId,
}

impl Drop for FamLabel {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamLabel { name, pf: _, prop: _ } = self;
        let _ = name;
    }
}

/// An induction hypothesis that recursive calls of the law can use.
pub(crate) struct FamIh {
    pf: TermId,
    prop: TermId,
    /// Law parameters that a call must pass as this term.
    fixed: Vec<(usize, TermId)>,
    /// For each generalized variable, in binder order: the law parameter it was, and its default.
    gens: Vec<(Option<usize>, TermId)>,
    /// The number of the law's parameters.
    arity: usize,
}

impl Drop for FamIh {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamIh { pf: _, prop: _, fixed, gens, arity: _ } = self;
        let _ = (fixed, gens);
    }
}

pub(crate) struct FamilyState {
    blocks: Vec<FamBlock>,
    block_of: HashMap<u32, usize>,
    /// Members not yet emitted, in discovery order, with their Tarjan low links.
    open: Vec<FamMember>,
    low: Vec<usize>,
    current: usize,
    /// Law keys of the rules, by `F::rule`.
    rules: HashMap<String, u32>,
    labels: Vec<FamLabel>,
    ihs: Vec<FamIh>,
}

impl Drop for FamilyState {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamilyState { blocks, block_of, open, low, current: _, rules, labels, ihs } = self;
        let _ = (blocks, block_of, open, low, rules, labels, ihs);
    }
}

impl FamilyState {
    pub(crate) fn new() -> FamilyState with Alloc {
        FamilyState {
            blocks: Vec::new(),
            block_of: HashMap::new(),
            open: Vec::new(),
            low: Vec::new(),
            current: usize::MAX,
            rules: HashMap::new(),
            labels: Vec::new(),
            ihs: Vec::new(),
        }
    }

    /// A law's proof sees only its own premises.
    pub(crate) fn begin_law(&mut self) with Alloc {
        self.labels = Vec::new();
        self.ihs = Vec::new();
    }

    pub(crate) fn label(&mut self, srcs: &[String], sp: Option<Span>, pf: TermId, prop: TermId) with Alloc {
        if let Option::Some(s) = sp {
            self.labels.push(FamLabel { name: span_to_string(srcs, s), pf, prop });
        }
    }

    fn find_label(&self, name: &str) -> Option<(TermId, TermId)> {
        let mut i = self.labels.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if str_eq(self.labels[i].name.as_str(), name) {
                return Option::Some((self.labels[i].pf, self.labels[i].prop));
            }
        }
        Option::None
    }
}

fn fam_err(msg: &str, what: &str) -> SpecElabErr with Alloc {
    let mut m = String::from_str(msg);
    m.push_str(what);
    SpecElabErr::UnsupportedExpr(m)
}

fn subst_all(ctx: &mut SpecElabCtx, t: TermId, from: &[FVarId], to: &[TermId]) -> TermId with Alloc {
    let mut cur = t;
    for i in 0usize..from.len() {
        if i < to.len() {
            cur = ctx.subst_fvar(cur, from[i], to[i]);
        }
    }
    cur
}

fn subst_list(ctx: &mut SpecElabCtx, ts: &[TermId], from: &[FVarId], to: &[TermId]) -> Vec<TermId> with Alloc {
    let mut out = Vec::<TermId>::with_capacity(ts.len());
    for i in 0usize..ts.len() {
        out.push(subst_all(ctx, ts[i], from, to));
    }
    out
}

fn mentions_any(ctx: &SpecElabCtx, ts: &[TermId], names: &[NameId]) -> bool {
    for i in 0usize..ts.len() {
        if ctx.mentions_consts(ts[i], names, 4096u32) {
            return true;
        }
    }
    false
}

/// `ty` as a recursive premise of the block `names`, if it uses one of them.
fn rec_premise(ctx: &mut SpecElabCtx, ty: TermId, names: &[NameId], arities: &[usize]) -> Result<Option<FamRec>, SpecElabErr> with Alloc + div {
    if !ctx.mentions_consts(ty, names, 4096u32) {
        return Result::Ok(Option::None);
    }
    let mut ys = Vec::<FamVar>::new();
    let mut cur = ty;
    loop {
        match ctx.arena.term_node(cur) {
            TermNode::ForallE { dom, body, .. } => {
                if ctx.mentions_consts(dom, names, 4096u32) {
                    return Result::Err(fam_err("a premise uses its family left of an arrow", ""));
                }
                let (fv, ft) = ctx.fresh_fvar();
                let opened = match open_binder(&mut ctx.arena, body, fv) {
                    Result::Ok(o) => o,
                    Result::Err(_) => return Result::Err(fam_err("premise binder", "")),
                };
                let nm = ctx.base.nm_h;
                ys.push(FamVar { name: String::new(), nm, fv, term: ft, ty: dom, src: SrcTy::Unknown });
                cur = opened;
            }
            _ => break,
        }
    }
    let (head, args) = ctx.unfold_app_head(cur);
    if let TermNode::Const { name, .. } = ctx.arena.term_node(head) {
        for g in 0usize..names.len() {
            if names[g] == name && args.len() == arities[g] && !mentions_any(ctx, args.as_slice(), names) {
                return Result::Ok(Option::Some(FamRec { member: g, ys, args }));
            }
        }
    }
    Result::Err(fam_err("a premise may use its family only as `forall .. , F(..)`", ""))
}

/// The number of leading binders that every rule of the block passes unchanged, as the same type.
fn param_count(ctx: &mut SpecElabCtx, members: &[FamMember]) -> usize with Alloc {
    let mut k = 0usize;
    let bound = if members.len() == 0usize { 0usize } else { members[0usize].sig.len() };
    while k < bound decreases bound - k {
        for m in 0usize..members.len() {
            if k >= members[m].sig.len() {
                return k;
            }
            let mut from = Vec::<FVarId>::new();
            let mut to = Vec::<TermId>::new();
            for i in 0usize..k {
                from.push(members[m].sig[i].fv);
                to.push(members[0usize].sig[i].term);
            }
            if subst_all(ctx, members[m].sig[k].ty, from.as_slice(), to.as_slice()) != members[0usize].sig[k].ty {
                return k;
            }
            for r in 0usize..members[m].rules.len() {
                let rule = &members[m].rules[r];
                if k >= rule.vars.len() || rule.args[k] != rule.vars[k].term {
                    return k;
                }
                let mut rfrom = Vec::<FVarId>::new();
                let mut rto = Vec::<TermId>::new();
                for i in 0usize..k {
                    rfrom.push(rule.vars[i].fv);
                    rto.push(members[0usize].sig[i].term);
                }
                if subst_all(ctx, rule.vars[k].ty, rfrom.as_slice(), rto.as_slice()) != members[0usize].sig[k].ty {
                    return k;
                }
                for j in 0usize..rule.premises.len() {
                    if let Option::Some(rec) = &rule.premises[j].rec {
                        if rec.args[k] != rule.vars[k].term {
                            return k;
                        }
                    }
                }
            }
        }
        k += 1usize;
    }
    k
}

fn copy_vars(ctx: &mut SpecElabCtx, vars: &[FamVar], start: usize, from: &[FVarId], to: &[TermId]) -> Vec<FamVar> with Alloc {
    let mut out = Vec::<FamVar>::new();
    for i in start..vars.len() {
        let mut v = vars[i].copy_var();
        v.ty = subst_all(ctx, v.ty, from, to);
        out.push(v);
    }
    out
}

/// The member written over the shared parameters, with the parameters dropped from its rules.
fn normalize_member(ctx: &mut SpecElabCtx, m: &FamMember, params: &[FamVar]) -> FamMember with Alloc {
    let k = params.len();
    let mut pterms = Vec::<TermId>::new();
    let mut sfrom = Vec::<FVarId>::new();
    for i in 0usize..k {
        pterms.push(params[i].term);
        sfrom.push(m.sig[i].fv);
    }
    let sig = copy_vars(ctx, m.sig.as_slice(), k, sfrom.as_slice(), pterms.as_slice());
    let mut rules = Vec::<FamRule>::new();
    for r in 0usize..m.rules.len() {
        let rule = &m.rules[r];
        let mut from = Vec::<FVarId>::new();
        for i in 0usize..k {
            from.push(rule.vars[i].fv);
        }
        let vars = copy_vars(ctx, rule.vars.as_slice(), k, from.as_slice(), pterms.as_slice());
        let mut premises = Vec::<FamPrem>::new();
        for j in 0usize..rule.premises.len() {
            let p = &rule.premises[j];
            let ty = subst_all(ctx, p.ty, from.as_slice(), pterms.as_slice());
            let rec = match &p.rec {
                Option::Some(rc) => {
                    let ys = copy_vars(ctx, rc.ys.as_slice(), 0usize, from.as_slice(), pterms.as_slice());
                    let mut args = Vec::<TermId>::new();
                    for a in k..rc.args.len() {
                        args.push(subst_all(ctx, rc.args[a], from.as_slice(), pterms.as_slice()));
                    }
                    Option::Some(FamRec { member: rc.member, ys, args })
                }
                Option::None => Option::None,
            };
            premises.push(FamPrem { label: p.label.clone(), fv: p.fv, term: p.term, ty, rec });
        }
        let mut args = Vec::<TermId>::new();
        for a in k..rule.args.len() {
            args.push(subst_all(ctx, rule.args[a], from.as_slice(), pterms.as_slice()));
        }
        rules.push(FamRule { name: rule.name.clone(), full: rule.full.clone(), law_key: rule.law_key, vars, premises, args });
    }
    let mut obs = Vec::<ObProof>::new();
    for i in 0usize..m.obs.len() {
        obs.push(m.obs[i]);
    }
    FamMember { fidx: m.fidx, key_id: m.key_id, name: m.name.clone(), cic: m.cic, sig, rules, obs }
}

/// `G params idx` for member `g`.
fn member_app(ctx: &mut SpecElabCtx, blk: &FamBlock, g: usize, params: &[TermId], idx: &[TermId]) -> TermId with Alloc {
    let mut t = ctx.arena.const_term(blk.members[g].cic, &[]);
    t = ctx.mk_app_n(t, params);
    ctx.mk_app_n(t, idx)
}

fn ctor_name(ctx: &mut SpecElabCtx, blk: &FamBlock, g: usize, r: usize) -> NameId with Alloc {
    let parent = blk.members[g].cic;
    ctx.arena.name_str(parent, blk.members[g].rules[r].name.as_str())
}

/// A rule's binders and premises as fresh variables over `params`, and the terms over them.
pub(crate) struct FamCase {
    member: usize,
    rule: usize,
    vars: Vec<FamVar>,
    premises: Vec<FamPrem>,
    args: Vec<TermId>,
    /// `G.rule params x h`.
    ctor: TermId,
}

impl Drop for FamCase {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamCase { member: _, rule: _, vars, premises, args, ctor: _ } = self;
        let _ = (vars, premises, args);
    }
}

fn instantiate_case(ctx: &mut SpecElabCtx, blk: &FamBlock, g: usize, r: usize, params: &[TermId]) -> FamCase with Alloc {
    let rule = &blk.members[g].rules[r];
    let mut from = Vec::<FVarId>::new();
    let mut to = Vec::<TermId>::new();
    for i in 0usize..blk.params.len() {
        from.push(blk.params[i].fv);
        to.push(params[i]);
    }
    let mut vars = Vec::<FamVar>::new();
    let mut xs = Vec::<TermId>::new();
    for i in 0usize..rule.vars.len() {
        let mut v = rule.vars[i].copy_var();
        v.ty = subst_all(ctx, v.ty, from.as_slice(), to.as_slice());
        let (fv, ft) = ctx.fresh_fvar();
        from.push(v.fv);
        to.push(ft);
        v.fv = fv;
        v.term = ft;
        xs.push(ft);
        vars.push(v);
    }
    let mut premises = Vec::<FamPrem>::new();
    for j in 0usize..rule.premises.len() {
        let p = &rule.premises[j];
        let ty = subst_all(ctx, p.ty, from.as_slice(), to.as_slice());
        let rec = match &p.rec {
            Option::Some(rc) => {
                let mut yfrom = Vec::<FVarId>::new();
                let mut yto = Vec::<TermId>::new();
                for i in 0usize..from.len() {
                    yfrom.push(from[i]);
                    yto.push(to[i]);
                }
                let mut ys = Vec::<FamVar>::new();
                for y in 0usize..rc.ys.len() {
                    let mut v = rc.ys[y].copy_var();
                    v.ty = subst_all(ctx, v.ty, yfrom.as_slice(), yto.as_slice());
                    let (fv, ft) = ctx.fresh_fvar();
                    yfrom.push(v.fv);
                    yto.push(ft);
                    v.fv = fv;
                    v.term = ft;
                    ys.push(v);
                }
                let args = subst_list(ctx, rc.args.as_slice(), yfrom.as_slice(), yto.as_slice());
                Option::Some(FamRec { member: rc.member, ys, args })
            }
            Option::None => Option::None,
        };
        let (fv, ft) = ctx.fresh_fvar();
        premises.push(FamPrem { label: p.label.clone(), fv, term: ft, ty, rec });
    }
    let args = subst_list(ctx, rule.args.as_slice(), from.as_slice(), to.as_slice());
    let nm = ctor_name(ctx, blk, g, r);
    let mut ctor = ctx.arena.const_term(nm, &[]);
    ctor = ctx.mk_app_n(ctor, params);
    ctor = ctx.mk_app_n(ctor, xs.as_slice());
    for j in 0usize..premises.len() {
        ctor = ctx.arena.app(ctor, premises[j].term);
    }
    FamCase { member: g, rule: r, vars, premises, args, ctor }
}

/// A motive of one member: `body` over the index variables `idx` and the proof `x`.
pub(crate) struct FamMotive {
    idx: Vec<FVarId>,
    idx_tys: Vec<TermId>,
    x: FVarId,
    body: TermId,
}

impl Drop for FamMotive {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FamMotive { idx, idx_tys, x: _, body: _ } = self;
        let _ = (idx, idx_tys);
    }
}

impl FamMotive {
    /// The motive applied to the indices `args` and the proof `pf`.
    fn apply(&self, ctx: &mut SpecElabCtx, args: &[TermId], pf: TermId) -> TermId with Alloc {
        let mut t = subst_all(ctx, self.body, self.idx.as_slice(), args);
        t = ctx.subst_fvar(t, self.x, pf);
        t
    }

    fn lambda(&self, ctx: &mut SpecElabCtx, blk: &FamBlock, g: usize, params: &[TermId]) -> TermId with Alloc {
        let mut idx_terms = Vec::<TermId>::new();
        for i in 0usize..self.idx.len() {
            idx_terms.push(ctx.arena.fvar(self.idx[i]));
        }
        let app = member_app(ctx, blk, g, params, idx_terms.as_slice());
        let nm_t = ctx.base.nm_t;
        let mut t = ctx.mk_lam_fv(nm_t, BinderInfo::Default, app, self.x, self.body);
        let mut i = self.idx.len();
        while i > 0usize decreases i {
            i -= 1usize;
            t = ctx.mk_lam_fv(nm_t, BinderInfo::Default, self.idx_tys[i], self.idx[i], t);
        }
        t
    }
}

/// `forall ys, motive(args, h ys)`: the hypothesis for the recursive premise `h`.
fn ih_type(ctx: &mut SpecElabCtx, rec: &FamRec, motive: &FamMotive, h: TermId) -> TermId with Alloc {
    let mut app = h;
    for y in 0usize..rec.ys.len() {
        app = ctx.arena.app(app, rec.ys[y].term);
    }
    let mut ty = motive.apply(ctx, rec.args.as_slice(), app);
    let mut y = rec.ys.len();
    while y > 0usize decreases y {
        y -= 1usize;
        ty = ctx.mk_forall_fv(rec.ys[y].nm, BinderInfo::Default, rec.ys[y].ty, rec.ys[y].fv, ty);
    }
    ty
}

/// The index types of member `g` over `params` and the index variables `idx`.
fn index_types(ctx: &mut SpecElabCtx, blk: &FamBlock, g: usize, params: &[TermId], idx: &[FVarId]) -> Vec<TermId> with Alloc {
    let mut from = Vec::<FVarId>::new();
    let mut to = Vec::<TermId>::new();
    for i in 0usize..blk.params.len() {
        from.push(blk.params[i].fv);
        to.push(params[i]);
    }
    let mut tys = Vec::<TermId>::new();
    for i in 0usize..blk.members[g].sig.len() {
        let v = &blk.members[g].sig[i];
        let ty = subst_all(ctx, v.ty, from.as_slice(), to.as_slice());
        tys.push(ty);
        if i < idx.len() {
            from.push(v.fv);
            to.push(ctx.arena.fvar(idx[i]));
        }
    }
    tys
}

/// Emits the block's inductive declaration and recursors, and returns it.
fn emit_block(ctx: &mut SpecElabCtx, raw: Vec<FamMember>) -> Result<FamBlock, SpecElabErr> with Alloc + div {
    let mut members = raw;
    let n = members.len();
    let mut names = Vec::<NameId>::new();
    let mut arities = Vec::<usize>::new();
    for m in 0usize..n {
        names.push(members[m].cic);
        arities.push(members[m].sig.len());
    }
    for m in 0usize..n {
        for r in 0usize..members[m].rules.len() {
            for i in 0usize..members[m].rules[r].vars.len() {
                if ctx.mentions_consts(members[m].rules[r].vars[i].ty, names.as_slice(), 4096u32) {
                    return Result::Err(fam_err("a rule binds a value of its own family: ", members[m].rules[r].full.as_str()));
                }
            }
            if mentions_any(ctx, members[m].rules[r].args.as_slice(), names.as_slice()) {
                return Result::Err(fam_err("a conclusion's argument uses its family: ", members[m].rules[r].full.as_str()));
            }
            for j in 0usize..members[m].rules[r].premises.len() {
                let ty = members[m].rules[r].premises[j].ty;
                let rec = rec_premise(ctx, ty, names.as_slice(), arities.as_slice())?;
                members[m].rules[r].premises[j].rec = rec;
            }
        }
    }
    let k = param_count(ctx, members.as_slice());
    let mut params = Vec::<FamVar>::new();
    for i in 0usize..k {
        params.push(members[0usize].sig[i].copy_var());
    }
    let mut norm = Vec::<FamMember>::new();
    for m in 0usize..n {
        norm.push(normalize_member(ctx, &members[m], params.as_slice()));
    }
    // A single family with at most one rule eliminates into any universe when every field that is
    // not a proof occurs among the conclusion's indices (as the kernels decide).
    let mut large = n == 1usize && norm[0usize].rules.len() <= 1usize;
    if large && norm[0usize].rules.len() == 1usize {
        let rule = &norm[0usize].rules[0usize];
        for i in 0usize..rule.vars.len() {
            let mut found = false;
            for a in 0usize..rule.args.len() {
                if rule.args[a] == rule.vars[i].term { found = true; }
            }
            if !found { large = false; }
        }
    }
    let blk = FamBlock { params, members: norm, large };
    push_block(ctx, &blk);
    Result::Ok(blk)
}

fn push_block(ctx: &mut SpecElabCtx, blk: &FamBlock) with Alloc {
    let n = blk.members.len();
    let prop = ctx.base.prop_ty;
    let nm_t = ctx.base.nm_t;
    let nm_h = ctx.base.nm_h;
    let k = blk.params.len();
    let mut pterms = Vec::<TermId>::new();
    for i in 0usize..k {
        pterms.push(blk.params[i].term);
    }
    let mut cics = Vec::<NameId>::new();
    let mut any_rec = false;
    let mut reflexive = false;
    let mut num_minors = 0usize;
    for m in 0usize..n {
        cics.push(blk.members[m].cic);
        num_minors += blk.members[m].rules.len();
        for r in 0usize..blk.members[m].rules.len() {
            for j in 0usize..blk.members[m].rules[r].premises.len() {
                if let Option::Some(rec) = &blk.members[m].rules[r].premises[j].rec {
                    any_rec = true;
                    if !rec.ys.is_empty() { reflexive = true; }
                }
            }
        }
    }
    let mut level_params = Vec::<NameId>::new();
    let mut rec_levels = Vec::<LevelId>::new();
    let sort = if blk.large {
        let u = ctx.base.nm_u;
        level_params.push(u);
        let lvl = ctx.arena.level_param(u);
        rec_levels.push(lvl);
        ctx.arena.sort(lvl)
    } else {
        prop
    };

    // Type formers and constructors.
    let mut types = Vec::<SpecInductType>::new();
    let mut ctors = Vec::<SpecCtor>::new();
    let mut ctor_tys = Vec::<TermId>::new();
    for m in 0usize..n {
        let mem = &blk.members[m];
        let mut ind_ty = prop;
        let mut i = mem.sig.len();
        while i > 0usize decreases i {
            i -= 1usize;
            ind_ty = ctx.mk_forall_fv(mem.sig[i].nm, BinderInfo::Default, mem.sig[i].ty, mem.sig[i].fv, ind_ty);
        }
        let mut p = k;
        while p > 0usize decreases p {
            p -= 1usize;
            ind_ty = ctx.mk_forall_fv(blk.params[p].nm, BinderInfo::Default, blk.params[p].ty, blk.params[p].fv, ind_ty);
        }
        let mut own = Vec::<NameId>::new();
        for r in 0usize..mem.rules.len() {
            let rule = &mem.rules[r];
            let cnm = ctor_name(ctx, blk, m, r);
            own.push(cnm);
            let mut cty = member_app(ctx, blk, m, pterms.as_slice(), rule.args.as_slice());
            let mut j = rule.premises.len();
            while j > 0usize decreases j {
                j -= 1usize;
                cty = ctx.mk_forall_fv(nm_h, BinderInfo::Default, rule.premises[j].ty, rule.premises[j].fv, cty);
            }
            let mut v = rule.vars.len();
            while v > 0usize decreases v {
                v -= 1usize;
                cty = ctx.mk_forall_fv(rule.vars[v].nm, BinderInfo::Default, rule.vars[v].ty, rule.vars[v].fv, cty);
            }
            let mut q = k;
            while q > 0usize decreases q {
                q -= 1usize;
                cty = ctx.mk_forall_fv(blk.params[q].nm, BinderInfo::Default, blk.params[q].ty, blk.params[q].fv, cty);
            }
            ctor_tys.push(cty);
            ctors.push(SpecCtor {
                name: cnm,
                level_params: Vec::new(),
                ty: cty,
                induct: mem.cic,
                cidx: u32::truncate(r),
                num_params: u32::truncate(k),
                num_fields: u32::truncate(rule.vars.len() + rule.premises.len()),
            });
        }
        let mut all = Vec::<NameId>::new();
        for g in 0usize..n { all.push(cics[g]); }
        types.push(SpecInductType {
            name: mem.cic,
            level_params: Vec::new(),
            ty: ind_ty,
            num_params: u32::truncate(k),
            num_indices: u32::truncate(mem.sig.len()),
            all,
            ctors: own,
            num_nested: 0u32,
            is_rec: any_rec,
            is_reflexive: reflexive,
        });
    }

    // Motives: `forall idx, G params idx -> Sort`.
    let mut motive_fvs = Vec::<(FVarId, TermId, TermId)>::new();
    for g in 0usize..n {
        let mem = &blk.members[g];
        let mut idx = Vec::<TermId>::new();
        for i in 0usize..mem.sig.len() { idx.push(mem.sig[i].term); }
        let app = member_app(ctx, blk, g, pterms.as_slice(), idx.as_slice());
        let (x, _) = ctx.fresh_fvar();
        let mut mt = ctx.mk_forall_fv(nm_t, BinderInfo::Default, app, x, sort);
        let mut i = mem.sig.len();
        while i > 0usize decreases i {
            i -= 1usize;
            mt = ctx.mk_forall_fv(mem.sig[i].nm, BinderInfo::Default, mem.sig[i].ty, mem.sig[i].fv, mt);
        }
        let (fv, ft) = ctx.fresh_fvar();
        motive_fvs.push((fv, ft, mt));
    }

    // Minor premises, one per constructor, in block order.
    let mut minors = Vec::<(FVarId, TermId, TermId)>::new();
    for m in 0usize..n {
        for r in 0usize..blk.members[m].rules.len() {
            let case = instantiate_case(ctx, blk, m, r, pterms.as_slice());
            let mut body = motive_fvs[m].1;
            body = ctx.mk_app_n(body, case.args.as_slice());
            body = ctx.arena.app(body, case.ctor);
            let mut ihs = Vec::<TermId>::new();
            for j in 0usize..case.premises.len() {
                if let Option::Some(rec) = &case.premises[j].rec {
                    let mut app = case.premises[j].term;
                    for y in 0usize..rec.ys.len() { app = ctx.arena.app(app, rec.ys[y].term); }
                    let mut ih = motive_fvs[rec.member].1;
                    ih = ctx.mk_app_n(ih, rec.args.as_slice());
                    ih = ctx.arena.app(ih, app);
                    let mut y = rec.ys.len();
                    while y > 0usize decreases y {
                        y -= 1usize;
                        ih = ctx.mk_forall_fv(rec.ys[y].nm, BinderInfo::Default, rec.ys[y].ty, rec.ys[y].fv, ih);
                    }
                    ihs.push(ih);
                }
            }
            let mut mty = body;
            let mut h = ihs.len();
            while h > 0usize decreases h {
                h -= 1usize;
                let (fv, _) = ctx.fresh_fvar();
                mty = ctx.mk_forall_fv(ctx.base.nm_ih, BinderInfo::Default, ihs[h], fv, mty);
            }
            let mut j = case.premises.len();
            while j > 0usize decreases j {
                j -= 1usize;
                mty = ctx.mk_forall_fv(nm_h, BinderInfo::Default, case.premises[j].ty, case.premises[j].fv, mty);
            }
            let mut v = case.vars.len();
            while v > 0usize decreases v {
                v -= 1usize;
                mty = ctx.mk_forall_fv(case.vars[v].nm, BinderInfo::Default, case.vars[v].ty, case.vars[v].fv, mty);
            }
            let (fv, ft) = ctx.fresh_fvar();
            minors.push((fv, ft, mty));
        }
    }

    // `G.rec`: params, motives, minors, indices, proof.
    let mut recs = Vec::<SpecRec>::new();
    let mut first_minor = 0usize;
    for t in 0usize..n {
        let mem = &blk.members[t];
        let mut idx = Vec::<TermId>::new();
        for i in 0usize..mem.sig.len() { idx.push(mem.sig[i].term); }
        let (x, xt) = ctx.fresh_fvar();
        let mut rty = ctx.mk_app_n(motive_fvs[t].1, idx.as_slice());
        rty = ctx.arena.app(rty, xt);
        let app = member_app(ctx, blk, t, pterms.as_slice(), idx.as_slice());
        rty = ctx.mk_forall_fv(nm_t, BinderInfo::Default, app, x, rty);
        let mut i = mem.sig.len();
        while i > 0usize decreases i {
            i -= 1usize;
            rty = ctx.mk_forall_fv(mem.sig[i].nm, BinderInfo::Default, mem.sig[i].ty, mem.sig[i].fv, rty);
        }
        let mut mi = minors.len();
        while mi > 0usize decreases mi {
            mi -= 1usize;
            rty = ctx.mk_forall_fv(ctx.base.nm_minor, BinderInfo::Default, minors[mi].2, minors[mi].0, rty);
        }
        let mut g = n;
        while g > 0usize decreases g {
            g -= 1usize;
            rty = ctx.mk_forall_fv(ctx.base.nm_motive, BinderInfo::Implicit, motive_fvs[g].2, motive_fvs[g].0, rty);
        }
        let mut p = k;
        while p > 0usize decreases p {
            p -= 1usize;
            rty = ctx.mk_forall_fv(blk.params[p].nm, BinderInfo::Default, blk.params[p].ty, blk.params[p].fv, rty);
        }

        let mut rules = Vec::<SpecRecRule>::new();
        for r in 0usize..mem.rules.len() {
            let case = instantiate_case(ctx, blk, t, r, pterms.as_slice());
            let mut rhs = minors[first_minor + r].1;
            for v in 0usize..case.vars.len() { rhs = ctx.arena.app(rhs, case.vars[v].term); }
            for j in 0usize..case.premises.len() { rhs = ctx.arena.app(rhs, case.premises[j].term); }
            for j in 0usize..case.premises.len() {
                if let Option::Some(rec) = &case.premises[j].rec {
                    let rn = ctx.arena.name_str(blk.members[rec.member].cic, "rec");
                    let mut call = ctx.arena.const_term(rn, rec_levels.as_slice());
                    call = ctx.mk_app_n(call, pterms.as_slice());
                    for g in 0usize..n { call = ctx.arena.app(call, motive_fvs[g].1); }
                    for mi in 0usize..minors.len() { call = ctx.arena.app(call, minors[mi].1); }
                    call = ctx.mk_app_n(call, rec.args.as_slice());
                    let mut app = case.premises[j].term;
                    for y in 0usize..rec.ys.len() { app = ctx.arena.app(app, rec.ys[y].term); }
                    call = ctx.arena.app(call, app);
                    let mut y = rec.ys.len();
                    while y > 0usize decreases y {
                        y -= 1usize;
                        call = ctx.mk_lam_fv(rec.ys[y].nm, BinderInfo::Default, rec.ys[y].ty, rec.ys[y].fv, call);
                    }
                    rhs = ctx.arena.app(rhs, call);
                }
            }
            let mut j = case.premises.len();
            while j > 0usize decreases j {
                j -= 1usize;
                rhs = ctx.mk_lam_fv(nm_h, BinderInfo::Default, case.premises[j].ty, case.premises[j].fv, rhs);
            }
            let mut v = case.vars.len();
            while v > 0usize decreases v {
                v -= 1usize;
                rhs = ctx.mk_lam_fv(case.vars[v].nm, BinderInfo::Default, case.vars[v].ty, case.vars[v].fv, rhs);
            }
            let mut mi = minors.len();
            while mi > 0usize decreases mi {
                mi -= 1usize;
                rhs = ctx.mk_lam_fv(ctx.base.nm_minor, BinderInfo::Default, minors[mi].2, minors[mi].0, rhs);
            }
            let mut g = n;
            while g > 0usize decreases g {
                g -= 1usize;
                rhs = ctx.mk_lam_fv(ctx.base.nm_motive, BinderInfo::Implicit, motive_fvs[g].2, motive_fvs[g].0, rhs);
            }
            let mut p = k;
            while p > 0usize decreases p {
                p -= 1usize;
                rhs = ctx.mk_lam_fv(blk.params[p].nm, BinderInfo::Default, blk.params[p].ty, blk.params[p].fv, rhs);
            }
            let cnm = ctor_name(ctx, blk, t, r);
            rules.push(SpecRecRule { ctor: cnm, nfields: u32::truncate(case.vars.len() + case.premises.len()), rhs });
        }
        first_minor += mem.rules.len();
        let mut all = Vec::<NameId>::new();
        for g in 0usize..n { all.push(cics[g]); }
        let mut lps = Vec::<NameId>::new();
        for i in 0usize..level_params.len() { lps.push(level_params[i]); }
        let no_fields = n == 1usize && mem.rules.len() == 1usize && mem.rules[0usize].vars.is_empty() && mem.rules[0usize].premises.is_empty();
        let rn = ctx.arena.name_str(mem.cic, "rec");
        recs.push(SpecRec {
            name: rn,
            level_params: lps,
            ty: rty,
            all,
            num_params: u32::truncate(k),
            num_indices: u32::truncate(mem.sig.len()),
            num_motives: u32::truncate(n),
            num_minors: u32::truncate(num_minors),
            rules,
            k: no_fields,
        });
    }

    let primary = blk.members[0usize].cic;
    ctx.decls.push(SpecDecl::InductiveBlock { primary_name: primary, types, ctors, recs });
    for m in 0usize..n {
        let cic = blk.members[m].cic;
        let _ = ctx.emitted_names.insert(cic.index(), true);
        ctx.report.inductives_emitted += 1usize;
        let mat = ctx.arena.names().materialize(cic);
        ctx.report.decl_names.push(mat);
    }
    // `F::rule` in a proof applies the constructor.
    let mut c = 0usize;
    for m in 0usize..n {
        for r in 0usize..blk.members[m].rules.len() {
            let rule = &blk.members[m].rules[r];
            let cnm = ctor_name(ctx, blk, m, r);
            let _ = ctx.laws.insert(rule.law_key, LawMeta {
                cic_name: cnm,
                prop_ty: ctor_tys[c],
                param_count: k + rule.vars.len(),
                req_count: rule.premises.len(),
            });
            c += 1usize;
        }
    }
}

impl AstCrateState {
    pub(crate) fn is_family_fn(&self, ast: &AstArena, fidx: usize) -> bool {
        let it = (&ast.items.as_slice()[(Id::from_raw(self.fns[fidx].item_id)).as_usize()]);
        it.mods.family && self.fns[fidx].impl_member_idx.is_none()
    }

    /// Emits every family of the crate not yet used by an earlier declaration.
    pub(crate) fn elaborate_families(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena) -> Result<(), SpecElabErr> with Alloc + div {
        for fi in 0usize..self.fns.len() {
            if self.is_family_fn(ast, fi) {
                let _ = self.elaborate_fn_idx(ctx, srcs, ast, fi)?;
            }
        }
        Result::Ok(())
    }

    /// The constructor a rule's `law` entry became.
    pub(crate) fn family_rule_law(&self, ctx: &SpecElabCtx, lidx: usize) -> Option<NameId> {
        let key = self.laws[lidx].key_id;
        match self.fam.rules.get(&self.laws[lidx].full_name) {
            Option::Some(k) => {
                if *k != key { return Option::None; }
                match ctx.laws.get(&key) {
                    Option::Some(lm) => Option::Some(lm.cic_name),
                    Option::None => Option::None,
                }
            }
            Option::None => Option::None,
        }
    }

    /// The law key of the rule `F::rule` named by `p`.
    pub(crate) fn family_rule_called(&self, srcs: &[String], p: &TypePathAst) -> Option<u32> with Alloc {
        let segs = type_path_segs(srcs, p);
        if segs.len() < 2usize { return Option::None; }
        let mut full = segs[segs.len() - 2usize].clone();
        full.push_str("::");
        full.push_str(segs[segs.len() - 1usize].as_str());
        match self.fam.rules.get(&full) {
            Option::Some(k) => Option::Some(*k),
            Option::None => Option::None,
        }
    }

    /// The name of family `fidx`, elaborating it (and the families it uses) on first use.
    pub(crate) fn family_ref(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, fidx: usize) -> Result<NameId, SpecElabErr> with Alloc + div {
        let key_id = self.fns[fidx].key_id;
        if self.fns[fidx].emitted {
            if let Option::Some(dm) = ctx.defs.get(&key_id) {
                return Result::Ok(dm.cic_name);
            }
        }
        for p in 0usize..self.fam.open.len() {
            if self.fam.open[p].key_id == key_id {
                let cur = self.fam.current;
                if cur < self.fam.low.len() && p < self.fam.low[cur] { self.fam.low[cur] = p; }
                return Result::Ok(self.fam.open[p].cic);
            }
        }
        let full = self.fns[fidx].full_name.clone();
        self.require_unique(full.as_str())?;
        ctx.ensure_foundational_helpers();
        ctx.ensure_list_helpers();
        let cic = ctx.unit_child_name(full.as_str());
        let sig = self.family_signature(ctx, srcs, ast, fidx)?;
        let mut ptys = Vec::<TermId>::new();
        let mut fty = ctx.base.prop_ty;
        let mut i = sig.len();
        while i > 0usize decreases i {
            i -= 1usize;
            fty = ctx.mk_forall_fv(sig[i].nm, BinderInfo::Default, sig[i].ty, sig[i].fv, fty);
        }
        for s in 0usize..sig.len() { ptys.push(sig[s].ty); }
        // Calls of the family lower to applications of its type former.
        let val = ctx.arena.const_term(cic, &[]);
        let _ = ctx.def_ret_by_cic.insert(cic.index(), ctx.base.prop_ty);
        let _ = ctx.defs.insert(key_id, DefMeta { cic_name: cic, param_tys: ptys, ret_ty: ctx.base.prop_ty, ty: fty, val, is_rec: false });
        let _ = ctx.def_by_path.insert(full.clone(), cic);
        let _ = ctx.families.insert(cic.index(), true);

        let pos = self.fam.open.len();
        self.fam.open.push(FamMember { fidx, key_id, name: full, cic, sig, rules: Vec::new(), obs: Vec::new() });
        self.fam.low.push(pos);
        let parent = self.fam.current;
        self.fam.current = pos;
        let done = self.family_rules(ctx, srcs, ast, pos);
        self.fam.current = parent;
        done?;

        let low = self.fam.low[pos];
        if low == pos {
            let mut back = Vec::<FamMember>::new();
            while self.fam.open.len() > pos decreases self.fam.open.len() {
                let Option::Some(m) = self.fam.open.pop() else { break };
                let _ = self.fam.low.pop();
                back.push(m);
            }
            let mut members = Vec::<FamMember>::new();
            while let Option::Some(m) = back.pop()
                decreases back.len()
            {
                members.push(m);
            }
            self.finish_block(ctx, members)?;
        } else if parent < self.fam.low.len() && low < self.fam.low[parent] {
            self.fam.low[parent] = low;
        }
        Result::Ok(cic)
    }

    fn finish_block(&mut self, ctx: &mut SpecElabCtx, members: Vec<FamMember>) -> Result<(), SpecElabErr> with Alloc + div {
        let blk = emit_block(ctx, members)?;
        let bi = self.fam.blocks.len();
        for m in 0usize..blk.members.len() {
            let fidx = blk.members[m].fidx;
            self.fns[fidx].emitted = true;
            self.fns[fidx].in_progress = false;
            let _ = self.fam.block_of.insert(blk.members[m].key_id, bi);
            for r in 0usize..blk.members[m].rules.len() {
                let _ = self.law_by_name.insert(blk.members[m].rules[r].full.clone(), blk.members[m].rules[r].law_key);
                let _ = self.fam.rules.insert(blk.members[m].rules[r].full.clone(), blk.members[m].rules[r].law_key);
            }
            // The definedness of the rules' terms, checked as theorems.
            if !blk.members[m].obs.is_empty() {
                let thm = wrap_obligations(ctx, blk.members[m].obs.as_slice(), ctx.base.true_intro)?;
                let wf = ctx.unit_child_name("_family_wf");
                let nm = ctx.arena.name_str(wf, blk.members[m].name.as_str());
                ctx.record_thm(nm, Vec::new(), ctx.base.true_ty, thm, true);
            }
        }
        self.fam.blocks.push(blk);
        Result::Ok(())
    }

    fn family_var(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, vp: &ValueParamAst, locals: &mut Vec<AstLocal>) -> Result<FamVar, SpecElabErr> with Alloc + div {
        let name = pat_ident_name(srcs, ast, vp.pat);
        let nm = ctx.arena.intern_name(&Name::str1(name.as_str()));
        let ty = self.lower_type(ctx, srcs, ast, vp.ty, Option::None, Option::None, 32u32)?;
        let src = self.type_src(srcs, ast, vp.ty, locals.as_slice());
        if let SrcTy::Word(..) = src {
            return Result::Err(fam_err("a family binds machine integers as `Nat`: ", name.as_str()));
        }
        if ctx.is_prop_type_term(ty) {
            return Result::Err(fam_err("a proof is a premise, not a binder: ", name.as_str()));
        }
        let (fv, term) = ctx.fresh_fvar();
        locals.push(AstLocal { name: name.clone(), fvar: fv, term, ty, src });
        Result::Ok(FamVar { name, nm, fv, term, ty, src })
    }

    fn family_signature(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, fidx: usize) -> Result<Vec<FamVar>, SpecElabErr> with Alloc + div {
        let it = (&ast.items.as_slice()[(Id::from_raw(self.fns[fidx].item_id)).as_usize()]);
        let ItemKind::Fn(f) = &it.kind else { return Result::Err(fam_err("missing family", "")) };
        if f.params.self_param.is_some() {
            return Result::Err(fam_err("a family takes no `self`", ""));
        }
        let mut sig = Vec::<FamVar>::new();
        let mut locals = Vec::<AstLocal>::new();
        for pi in 0usize..f.params.params.len() {
            let v = self.family_var(ctx, srcs, ast, &f.params.params[pi], &mut locals)?;
            sig.push(v);
        }
        let rty = self.lower_ret_type_ast(ctx, srcs, ast, &f.tail.ret, Option::None)?;
        if rty != ctx.base.prop_ty {
            return Result::Err(fam_err("a `ghost enum` with parameters is a family of `Prop`", ""));
        }
        Result::Ok(sig)
    }

    /// Lowers the rules of the open member at `pos`: the laws of the `impl` parsed with it.
    fn family_rules(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, pos: usize) -> Result<(), SpecElabErr> with Alloc + div {
        let fidx = self.fam.open[pos].fidx;
        let at = (&ast.items.as_slice()[(Id::from_raw(self.fns[fidx].item_id)).as_usize()]).span;
        let mut rules = Vec::<FamRule>::new();
        let mut obs = Vec::<ObProof>::new();
        for li in 0usize..self.laws.len() {
            let Option::Some(mi) = self.laws[li].impl_member_idx else { continue };
            let lit = (&ast.items.as_slice()[(Id::from_raw(self.laws[li].item_id)).as_usize()]);
            if !lit.mods.family || lit.span.file.0 != at.file.0 || lit.span.hi != at.hi { continue; }
            let ItemKind::Impl(imp) = &lit.kind else { continue };
            let ImplMemberKind::Law(l) = &imp.members[mi].kind else { continue };
            let name = self.laws[li].short_name.clone();
            let full = self.laws[li].full_name.clone();
            if str_eq(name.as_str(), "rec") {
                return Result::Err(fam_err("`rec` names the recursor: ", full.as_str()));
            }
            for r in 0usize..rules.len() {
                if str_eq(rules[r].name.as_str(), name.as_str()) {
                    return Result::Err(fam_err("two rules named ", full.as_str()));
                }
            }
            let frame = self.ob.enter();
            let rule = self.family_rule(ctx, srcs, ast, l, pos, li);
            let pending = self.ob.pending();
            self.ob.leave(frame);
            let rule = rule?;
            for o in 0usize..pending.len() { obs.push(pending[o]); }
            rules.push(rule);
        }
        self.fam.open[pos].rules = rules;
        self.fam.open[pos].obs = obs;
        Result::Ok(())
    }

    fn family_rule(&mut self, ctx: &mut SpecElabCtx, srcs: &[String], ast: &AstArena, l: &LawItem, pos: usize, li: usize) -> Result<FamRule, SpecElabErr> with Alloc + div {
        let cic = self.fam.open[pos].cic;
        let arity = self.fam.open[pos].sig.len();
        let full = self.laws[li].full_name.clone();
        if l.params.self_param.is_some() || !l.generics.is_empty() {
            return Result::Err(fam_err("a rule takes value binders only: ", full.as_str()));
        }
        let mut locals = Vec::<AstLocal>::new();
        let mut vars = Vec::<FamVar>::new();
        for pi in 0usize..l.params.params.len() {
            let v = self.family_var(ctx, srcs, ast, &l.params.params[pi], &mut locals)?;
            vars.push(v);
        }
        // A rule's variables lie in their types' ranges, as premises after the written ones, which
        // the arms of an induction name first.
        let mut ranges = Vec::<TermId>::new();
        for pi in 0usize..vars.len() {
            if let Option::Some(r) = self.binder_range(ctx, srcs, ast, l.params.params[pi].ty, vars[pi].ty, vars[pi].term)? {
                let _ = self.ob.assume(ctx, r);
                ranges.push(r);
            }
        }
        let mut premises = Vec::<FamPrem>::new();
        let mut concl: Option<TermId> = Option::None;
        for ci in 0u32..l.clauses.len() {
            let cl = (&ast.clauses.as_slice()[(l.clauses.at(ci)).as_usize()]);
            let premise = cl.kind == ClauseKind::Requires;
            if !premise && (cl.kind != ClauseKind::Ensures || concl.is_some() || cl.by_call.is_some()) {
                return Result::Err(fam_err("a rule takes `requires` premises and one `ensures`: ", full.as_str()));
            }
            let prop = self.lower_expr(ctx, srcs, ast, cl.expr, true, Option::Some(ctx.base.prop_ty), &mut locals, Option::None, 44u32)?;
            if premise {
                let (fv, term) = ctx.fresh_fvar();
                self.ob.assume_bound(fv, term, prop);
                let label = match cl.label { Option::Some(sp) => span_to_string(srcs, sp), Option::None => String::new() };
                premises.push(FamPrem { label, fv, term, ty: prop, rec: Option::None });
            } else {
                concl = Option::Some(prop);
            }
        }
        for i in 0usize..ranges.len() {
            let (fv, term) = ctx.fresh_fvar();
            premises.push(FamPrem { label: String::new(), fv, term, ty: ranges[i], rec: Option::None });
        }
        let Option::Some(concl_prop) = concl else {
            return Result::Err(fam_err("a rule needs an `ensures`: ", full.as_str()));
        };
        let (head, args) = ctx.unfold_app_head(concl_prop);
        let own = match ctx.arena.term_node(head) {
            TermNode::Const { name, .. } => name == cic,
            _ => false,
        };
        if !own || args.len() != arity {
            return Result::Err(fam_err("a rule concludes its own family: ", full.as_str()));
        }
        let mut i = vars.len();
        while i > 0usize decreases i {
            i -= 1usize;
            self.ob.bind(ctx, vars[i].nm, vars[i].ty, vars[i].fv);
        }
        let name = self.laws[li].short_name.clone();
        Result::Ok(FamRule { name, full, law_key: self.laws[li].key_id, vars, premises, args })
    }

    /// Records `induction h using F` as checked, so the law holding it is not refused.
    fn induction_checked(&self, ctx: &mut SpecElabCtx, eid: ExprId) with Alloc {
        ctx.model_proofs.note_checked(induction_mark(eid.as_usize()));
    }

    /// `induction h using F { .. }`: the recursor of `F`'s block applied to the premise `h`, its
    /// indices generalized along with every variable and hypothesis that can depend on them.
    pub(crate) fn prove_family_induction(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        eid: ExprId,
        target: Span,
        principle: &TypePathAst,
        arms: IdRange<IndArm>,
        env: &mut AstProofEnv,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        if depth == 0u32 {
            return Result::Err(String::from_str("`induction` nested too deeply"));
        }
        let fam_name = type_path_last(srcs, principle);
        let fidx = match self.fn_by_full.get(&fam_name) {
            Option::Some(i) => *i,
            Option::None => return Result::Err(String::from_str("`induction .. using` names no family")),
        };
        let key = self.fns[fidx].key_id;
        let bi = match self.fam.block_of.get(&key) {
            Option::Some(b) => *b,
            Option::None => return Result::Err(String::from_str("`induction .. using` names no family")),
        };
        let mut t = 0usize;
        for m in 0usize..self.fam.blocks[bi].members.len() {
            if self.fam.blocks[bi].members[m].key_id == key { t = m; }
        }
        let label = span_to_string(srcs, target);
        let Option::Some((target_pf, target_prop)) = self.fam.find_label(label.as_str()) else {
            return Result::Err(String::from_str("`induction` names no labelled premise"));
        };
        let (head, targs) = ctx.unfold_app_head(target_prop);
        let cic = self.fam.blocks[bi].members[t].cic;
        let k = self.fam.blocks[bi].params.len();
        let ni = self.fam.blocks[bi].members[t].sig.len();
        let of_family = match ctx.arena.term_node(head) {
            TermNode::Const { name, .. } => name == cic,
            _ => false,
        };
        if !of_family || targs.len() != k + ni {
            return Result::Err(String::from_str("`induction`'s premise is not of the named family"));
        }
        let mut params = Vec::<TermId>::new();
        for i in 0usize..k { params.push(targs[i]); }
        // The indices must be distinct variables that no parameter mentions.
        let mut iv = Vec::<FVarId>::new();
        for i in k..targs.len() {
            let fv = match ctx.arena.term_node(targs[i]) {
                TermNode::FVar(f) => f,
                _ => return Result::Err(String::from_str("`induction` needs a variable for every index")),
            };
            let mut ok = false;
            for li in 0usize..env.locals.len() {
                if env.locals[li].fvar == fv && env.locals[li].term == targs[i] { ok = true; }
            }
            for j in 0usize..iv.len() { if iv[j] == fv { ok = false; } }
            for p in 0usize..params.len() { if ctx.term_contains_fvar(params[p], fv) { ok = false; } }
            if !ok {
                return Result::Err(String::from_str("`induction` needs a distinct variable for every index"));
            }
            iv.push(fv);
        }

        // Arms: rules of the block, and motives of its other members.
        let mut motive_arms = Vec::<(usize, usize)>::new();
        let mut names = Vec::<String>::new();
        for a in 0u32..arms.len() {
            let arm = (&ast.ind_arms.as_slice()[(arms.at(a)).as_usize()]);
            let name = span_to_string(srcs, arm.case_name);
            for o in 0usize..names.len() {
                if str_eq(names[o].as_str(), name.as_str()) {
                    return Result::Err(String::from_str("two `induction` arms of one name"));
                }
            }
            let mut member = false;
            let mut rule = false;
            for m in 0usize..self.fam.blocks[bi].members.len() {
                if str_eq(self.fam.blocks[bi].members[m].name.as_str(), name.as_str()) {
                    if m == t {
                        return Result::Err(String::from_str("the motive of `induction`'s family is its goal"));
                    }
                    motive_arms.push((m, arms.at(a).as_usize()));
                    member = true;
                }
                for r in 0usize..self.fam.blocks[bi].members[m].rules.len() {
                    if str_eq(self.fam.blocks[bi].members[m].rules[r].name.as_str(), name.as_str()) { rule = true; }
                }
            }
            if member == rule {
                return Result::Err(String::from_str("an `induction` arm names no rule, or both a rule and a family"));
            }
            names.push(name);
        }

        // Generalize every other variable and every hypothesis that can depend on the indices.
        let mut gen = Vec::<AstLocal>::new();
        for li in 0usize..env.locals.len() {
            let lf = env.locals[li].fvar;
            if env.locals[li].term != ctx.arena.fvar(lf) || ctx.is_prop_type_term(env.locals[li].ty) { continue; }
            let mut keep = false;
            for j in 0usize..iv.len() { if iv[j] == lf { keep = true; } }
            for p in 0usize..params.len() { if ctx.term_contains_fvar(params[p], lf) { keep = true; } }
            for ii in 0usize..env.law_ihs.len() {
                if ctx.term_contains_fvar(env.law_ihs[ii].ih_prop, lf) || env.law_ihs[ii].field_term == env.locals[li].term { keep = true; }
            }
            for ii in 0usize..self.fam.ihs.len() {
                if ctx.term_contains_fvar(self.fam.ihs[ii].prop, lf) { keep = true; }
            }
            for g in 0usize..gen.len() { if gen[g].fvar == lf { keep = true; } }
            if !keep { gen.push(env.locals[li].clone_local()); }
        }
        let mut gen_hyps = Vec::<(TermId, TermId)>::new();
        let mut keep_hyps = Vec::<(TermId, TermId)>::new();
        for hi in 0usize..env.st.hyps.len() {
            let pf = env.st.hyps[hi].proof_term;
            let prop = env.st.hyps[hi].prop_term;
            if pf == target_pf { continue; }
            let mut touches = false;
            for j in 0usize..iv.len() { if ctx.term_contains_fvar(prop, iv[j]) { touches = true; } }
            for g in 0usize..gen.len() { if ctx.term_contains_fvar(prop, gen[g].fvar) { touches = true; } }
            if !touches {
                keep_hyps.push((pf, prop));
            } else if let TermNode::FVar(_) = ctx.arena.term_node(pf) {
                let mut dup = false;
                for g in 0usize..gen_hyps.len() { if gen_hyps[g].0 == pf { dup = true; } }
                if !dup { gen_hyps.push((pf, prop)); }
            }
        }

        // The family's own motive is the goal under what was generalized.
        let mut body = goal;
        let mut h = gen_hyps.len();
        while h > 0usize decreases h {
            h -= 1usize;
            body = ctx.mk_arrow(gen_hyps[h].1, body);
        }
        let mut g = gen.len();
        while g > 0usize decreases g {
            g -= 1usize;
            let nm = ctx.arena.intern_name(&Name::str1(gen[g].name.as_str()));
            body = ctx.mk_forall_fv(nm, BinderInfo::Default, gen[g].ty, gen[g].fvar, body);
        }
        let target_fv = match ctx.arena.term_node(target_pf) {
            TermNode::FVar(f) => f,
            _ => ctx.fresh_fvar().0,
        };
        let mut motives = Vec::<FamMotive>::new();
        let n = self.fam.blocks[bi].members.len();
        for m in 0usize..n {
            if m == t {
                let tys = index_types(ctx, &self.fam.blocks[bi], m, params.as_slice(), iv.as_slice());
                let mut idx = Vec::<FVarId>::new();
                for j in 0usize..iv.len() { idx.push(iv[j]); }
                motives.push(FamMotive { idx, idx_tys: tys, x: target_fv, body });
                continue;
            }
            let mut idx = Vec::<FVarId>::new();
            for _ in 0usize..self.fam.blocks[bi].members[m].sig.len() { idx.push(ctx.fresh_fvar().0); }
            let tys = index_types(ctx, &self.fam.blocks[bi], m, params.as_slice(), idx.as_slice());
            let mut prop = ctx.base.true_ty;
            for a in 0usize..motive_arms.len() {
                if motive_arms[a].0 != m { continue; }
                let arm = (&ast.ind_arms.as_slice()[motive_arms[a].1]);
                if arm.params.len() > k + idx.len() {
                    return Result::Err(String::from_str("a motive arm binds the family's arguments only"));
                }
                let mut locs = Vec::<AstLocal>::new();
                for li in 0usize..env.locals.len() { locs.push(env.locals[li].clone_local()); }
                for p in 0usize..arm.params.len() {
                    let pname = pat_ident_name(srcs, ast, arm.params[p]);
                    if p < k {
                        let (fvar, _) = ctx.fresh_fvar();
                        let v = &self.fam.blocks[bi].params[p];
                        locs.push(AstLocal { name: pname, fvar, term: params[p], ty: v.ty, src: v.src });
                    } else {
                        let x = idx[p - k];
                        let ft = ctx.arena.fvar(x);
                        locs.push(AstLocal { name: pname, fvar: x, term: ft, ty: tys[p - k], src: self.fam.blocks[bi].members[m].sig[p - k].src });
                    }
                }
                let be = match &arm.body {
                    ArmBody::Expr(e) => *e,
                    _ => return Result::Err(String::from_str("a motive arm gives a proposition")),
                };
                prop = match self.lower_expr(ctx, srcs, ast, be, true, Option::Some(ctx.base.prop_ty), &mut locs, Option::None, 44u32) {
                    Result::Ok(p) => p,
                    Result::Err(_) => return Result::Err(String::from_str("a motive arm cannot be expressed")),
                };
            }
            let (x, _) = ctx.fresh_fvar();
            motives.push(FamMotive { idx, idx_tys: tys, x, body: prop });
        }

        // The law's parameters, for recursive calls through the hypotheses.
        let mut law_params = Vec::<Option<TermId>>::new();
        for i in 0usize..env.law_param_names.len() {
            law_params.push(match env.lookup_local(env.law_param_names[i].as_str()) {
                Option::Some((_, term, _)) => Option::Some(term),
                Option::None => Option::None,
            });
        }

        let ih_mark = self.fam.ihs.len();
        let label_mark = self.fam.labels.len();
        let mut minors = Vec::<TermId>::new();
        for m in 0usize..n {
            for r in 0usize..self.fam.blocks[bi].members[m].rules.len() {
                let case = instantiate_case(ctx, &self.fam.blocks[bi], m, r, params.as_slice());
                let rule_name = self.fam.blocks[bi].members[m].rules[r].name.clone();
                let mut arm_at: Option<usize> = Option::None;
                for a in 0u32..arms.len() {
                    let arm = (&ast.ind_arms.as_slice()[(arms.at(a)).as_usize()]);
                    if str_eq(span_to_string(srcs, arm.case_name).as_str(), rule_name.as_str()) {
                        arm_at = Option::Some(arms.at(a).as_usize());
                    }
                }
                let minor = match self.induction_case(ctx, srcs, ast, env, &case, arm_at, &params, &motives, bi, t, &iv, &gen, &gen_hyps, &keep_hyps, &law_params, label.as_str(), depth - 1u32) {
                    Result::Ok(p) => p,
                    Result::Err(why) => {
                        let mut msg = String::from_str("case `");
                        msg.push_str(rule_name.as_str());
                        msg.push_str("`: ");
                        msg.push_str(why.as_str());
                        return Result::Err(msg);
                    }
                };
                while self.fam.ihs.len() > ih_mark decreases self.fam.ihs.len() { let _ = self.fam.ihs.pop(); }
                while self.fam.labels.len() > label_mark decreases self.fam.labels.len() { let _ = self.fam.labels.pop(); }
                minors.push(minor);
            }
        }

        let mut levels = Vec::<LevelId>::new();
        if self.fam.blocks[bi].large { levels.push(ctx.base.lvl_zero); }
        let rn = ctx.arena.name_str(cic, "rec");
        let mut pf = ctx.arena.const_term(rn, levels.as_slice());
        pf = ctx.mk_app_n(pf, params.as_slice());
        for m in 0usize..n {
            let lam = motives[m].lambda(ctx, &self.fam.blocks[bi], m, params.as_slice());
            pf = ctx.arena.app(pf, lam);
        }
        pf = ctx.mk_app_n(pf, minors.as_slice());
        for j in 0usize..iv.len() {
            let x = ctx.arena.fvar(iv[j]);
            pf = ctx.arena.app(pf, x);
        }
        pf = ctx.arena.app(pf, target_pf);
        for g in 0usize..gen.len() { pf = ctx.arena.app(pf, gen[g].term); }
        for h in 0usize..gen_hyps.len() { pf = ctx.arena.app(pf, gen_hyps[h].0); }
        self.induction_checked(ctx, eid);
        Result::Ok(pf)
    }

    /// The minor premise of one rule: its binders, premises and induction hypotheses in scope.
    fn induction_case(
        &mut self,
        ctx: &mut SpecElabCtx,
        srcs: &[String],
        ast: &AstArena,
        env: &AstProofEnv,
        case: &FamCase,
        arm_at: Option<usize>,
        params: &Vec<TermId>,
        motives: &Vec<FamMotive>,
        bi: usize,
        t: usize,
        iv: &Vec<FVarId>,
        gen: &Vec<AstLocal>,
        gen_hyps: &Vec<(TermId, TermId)>,
        keep_hyps: &Vec<(TermId, TermId)>,
        law_params: &Vec<Option<TermId>>,
        label: &str,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        if depth == 0u32 {
            return Result::Err(String::from_str("`induction` nested too deeply"));
        }
        let m = case.member;
        // The arm's names, for the rule's binders and then its premises.
        let mut pat_names = Vec::<String>::new();
        let k = params.len();
        if let Option::Some(a) = arm_at {
            let arm = (&ast.ind_arms.as_slice()[a]);
            if arm.params.len() > k + case.vars.len() + case.premises.len() {
                return Result::Err(String::from_str("more names than binders and premises"));
            }
            for p in 0usize..arm.params.len() {
                pat_names.push(pat_ident_name(srcs, ast, arm.params[p]));
            }
        }

        let mut br = AstProofEnv {
            st: ProofState::new(env.st.law_item),
            locals: Vec::new(),
            law_name: env.law_name.clone(),
            law_param_names: Vec::new(),
            law_ihs: Vec::new(),
        };
        for i in 0usize..env.law_param_names.len() { br.law_param_names.push(env.law_param_names[i].clone()); }
        for i in 0usize..env.law_ihs.len() {
            br.law_ihs.push(LawIhBind {
                field_name: env.law_ihs[i].field_name.clone(),
                field_term: env.law_ihs[i].field_term,
                ih_pf: env.law_ihs[i].ih_pf,
                ih_prop: env.law_ihs[i].ih_prop,
            });
        }

        // Fresh variables for what was generalized; the old index names stand for the conclusion's
        // indices.
        let mut from = Vec::<FVarId>::new();
        let mut to = Vec::<TermId>::new();
        if m == t {
            for j in 0usize..iv.len() {
                from.push(iv[j]);
                to.push(case.args[j]);
            }
        }
        let mut reintro = Vec::<(NameId, FVarId, TermId)>::new();
        if m == t {
            for g in 0usize..gen.len() {
                let (nfv, nft) = ctx.fresh_fvar();
                let nm = ctx.arena.intern_name(&Name::str1(gen[g].name.as_str()));
                let ty = subst_all(ctx, gen[g].ty, from.as_slice(), to.as_slice());
                reintro.push((nm, nfv, ty));
                from.push(gen[g].fvar);
                to.push(nft);
                br.st.vars.push(VarBind { fvar: nfv, term: nft, ty });
            }
        }
        for i in 0usize..env.st.vars.len() {
            let v = env.st.vars[i].copy();
            let mut moved = false;
            for j in 0usize..from.len() { if from[j] == v.fvar { moved = true; } }
            if !moved { br.st.vars.push(v); }
        }
        for li in 0usize..env.locals.len() {
            let l = &env.locals[li];
            let term = subst_all(ctx, l.term, from.as_slice(), to.as_slice());
            let ty = subst_all(ctx, l.ty, from.as_slice(), to.as_slice());
            let mut fvar = l.fvar;
            if term != l.term {
                fvar = match ctx.arena.term_node(term) {
                    TermNode::FVar(f) => f,
                    _ => ctx.fresh_fvar().0,
                };
            }
            br.locals.push(AstLocal { name: l.name.clone(), fvar, term, ty, src: l.src });
        }
        for i in 0usize..keep_hyps.len() { ctx.assume_hyp(&mut br.st, keep_hyps[i].0, keep_hyps[i].1, 2u32); }
        // Another family's case is at the outer variables.
        if m != t {
            for i in 0usize..gen_hyps.len() { ctx.assume_hyp(&mut br.st, gen_hyps[i].0, gen_hyps[i].1, 2u32); }
        }

        // The rule's binders and premises; a parameter's name stands for the parameter.
        for p in 0usize..k {
            if p < pat_names.len() && !str_eq(pat_names[p].as_str(), "_") {
                let (fvar, _) = ctx.fresh_fvar();
                let v = &self.fam.blocks[bi].params[p];
                br.locals.push(AstLocal { name: pat_names[p].clone(), fvar, term: params[p], ty: v.ty, src: v.src });
            }
        }
        for v in 0usize..case.vars.len() {
            br.st.vars.push(VarBind { fvar: case.vars[v].fv, term: case.vars[v].term, ty: case.vars[v].ty });
            let at = k + v;
            if at < pat_names.len() && !str_eq(pat_names[at].as_str(), "_") {
                br.locals.push(AstLocal { name: pat_names[at].clone(), fvar: case.vars[v].fv, term: case.vars[v].term, ty: case.vars[v].ty, src: case.vars[v].src });
            }
        }
        for j in 0usize..case.premises.len() {
            let h = case.premises[j].term;
            ctx.assume_hyp(&mut br.st, h, case.premises[j].ty, 12u32);
            let at = k + case.vars.len() + j;
            if at < pat_names.len() && !str_eq(pat_names[at].as_str(), "_") {
                self.fam.labels.push(FamLabel { name: pat_names[at].clone(), pf: h, prop: case.premises[j].ty });
            }
        }
        let concl_prop = member_app(ctx, &self.fam.blocks[bi], m, params.as_slice(), case.args.as_slice());
        ctx.assume_hyp(&mut br.st, case.ctor, concl_prop, 1u32);
        if m == t {
            self.fam.labels.push(FamLabel { name: String::from_str(label), pf: case.ctor, prop: concl_prop });
        }

        // Induction hypotheses, and the recursive calls that can use them.
        let mut ih_binds = Vec::<(FVarId, TermId)>::new();
        for j in 0usize..case.premises.len() {
            let Option::Some(rec) = &case.premises[j].rec else { continue };
            let ih_ty = ih_type(ctx, rec, &motives[rec.member], case.premises[j].term);
            let (fv, ih) = ctx.fresh_fvar();
            ih_binds.push((fv, ih_ty));
            ctx.assume_hyp(&mut br.st, ih, ih_ty, 4u32);
            if rec.member != t || !rec.ys.is_empty() || m != t { continue; }
            let mut fixed = Vec::<(usize, TermId)>::new();
            let mut gens = Vec::<(Option<usize>, TermId)>::new();
            for g in 0usize..gen.len() {
                gens.push((Option::None, to[iv.len() + g]));
            }
            let mut usable = true;
            for p in 0usize..law_params.len() {
                let Option::Some(term) = law_params[p] else { usable = false; break };
                let mut placed = false;
                for x in 0usize..iv.len() {
                    if ctx.arena.fvar(iv[x]) == term {
                        fixed.push((p, rec.args[x]));
                        placed = true;
                    }
                }
                for g in 0usize..gen.len() {
                    if !placed && gen[g].term == term {
                        gens[g] = (Option::Some(p), gens[g].1);
                        placed = true;
                    }
                }
                if !placed { fixed.push((p, term)); }
            }
            if usable {
                self.fam.ihs.push(FamIh { pf: ih, prop: ih_ty, fixed, gens, arity: law_params.len() });
            }
        }

        // The case's goal.
        let mut reintro_hyps = Vec::<(FVarId, TermId)>::new();
        let case_goal = if m == t {
            // Open the motive's binders, which `reintro` and `gen_hyps` name.
            let mut cur = motives[t].apply(ctx, case.args.as_slice(), case.ctor);
            for g in 0usize..reintro.len() {
                if let TermNode::ForallE { body, .. } = ctx.arena.term_node(cur) {
                    let x = ctx.arena.fvar(reintro[g].1);
                    cur = match instantiate1(&mut ctx.arena, body, x) {
                        Result::Ok(c) => c,
                        Result::Err(_) => return Result::Err(String::from_str("motive")),
                    };
                }
            }
            for h in 0usize..gen_hyps.len() {
                if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(cur) {
                    let (fv, ht) = ctx.fresh_fvar();
                    reintro_hyps.push((fv, dom));
                    ctx.assume_hyp(&mut br.st, ht, dom, 12u32);
                    let mut i = 0usize;
                    while i < self.fam.labels.len() decreases self.fam.labels.len() - i {
                        if self.fam.labels[i].pf == gen_hyps[h].0 {
                            let name = self.fam.labels[i].name.clone();
                            self.fam.labels.push(FamLabel { name, pf: ht, prop: dom });
                            break;
                        }
                        i += 1usize;
                    }
                    cur = body;
                }
            }
            cur
        } else {
            motives[m].apply(ctx, case.args.as_slice(), case.ctor)
        };
        ctx.instantiate_fn_ensures_in_term(case_goal, &mut br.st, 24u32);

        let mut pf = match arm_at {
            Option::Some(a) => {
                let arm = (&ast.ind_arms.as_slice()[a]);
                let be = match &arm.body {
                    ArmBody::Expr(e) => *e,
                    _ => return Result::Err(String::from_str("an arm is a proof")),
                };
                self.prove_with_ast_expr(ctx, srcs, ast, be, &mut br, case_goal, depth)?
            }
            Option::None => ctx.prove_goal(&mut br.st, case_goal, 10u32)?,
        };

        let mut h = reintro_hyps.len();
        while h > 0usize decreases h {
            h -= 1usize;
            pf = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, reintro_hyps[h].1, reintro_hyps[h].0, pf);
        }
        let mut g = reintro.len();
        while g > 0usize decreases g {
            g -= 1usize;
            pf = ctx.mk_lam_fv(reintro[g].0, BinderInfo::Default, reintro[g].2, reintro[g].1, pf);
        }
        let mut i = ih_binds.len();
        while i > 0usize decreases i {
            i -= 1usize;
            pf = ctx.mk_lam_fv(ctx.base.nm_ih, BinderInfo::Default, ih_binds[i].1, ih_binds[i].0, pf);
        }
        let mut j = case.premises.len();
        while j > 0usize decreases j {
            j -= 1usize;
            pf = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, case.premises[j].ty, case.premises[j].fv, pf);
        }
        let mut v = case.vars.len();
        while v > 0usize decreases v {
            v -= 1usize;
            pf = ctx.mk_lam_fv(case.vars[v].nm, BinderInfo::Default, case.vars[v].ty, case.vars[v].fv, pf);
        }
        Result::Ok(pf)
    }

    /// A recursive call of the law through a family induction hypothesis.
    pub(crate) fn family_ih_call(&mut self, ctx: &mut SpecElabCtx, env: &mut AstProofEnv, args: &[TermId]) -> bool with Alloc + div {
        let mut i = self.fam.ihs.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if self.fam.ihs[i].arity != args.len() { continue; }
            let mut ok = true;
            for f in 0usize..self.fam.ihs[i].fixed.len() {
                let (p, want) = self.fam.ihs[i].fixed[f];
                if args[p] != want && !ctx.is_def_eq(args[p], want) { ok = false; break; }
            }
            if !ok { continue; }
            let mut pf = self.fam.ihs[i].pf;
            let mut ty = self.fam.ihs[i].prop;
            for g in 0usize..self.fam.ihs[i].gens.len() {
                let (param, dflt) = self.fam.ihs[i].gens[g];
                let x = match param { Option::Some(p) => args[p], Option::None => dflt };
                if let TermNode::ForallE { body, .. } = ctx.arena.term_node(ty) {
                    if let Result::Ok(inst) = instantiate1(&mut ctx.arena, body, x) {
                        pf = ctx.arena.app(pf, x);
                        ty = inst;
                    }
                }
            }
            for _ in 0usize..16usize {
                if let TermNode::ForallE { dom, body, .. } = ctx.arena.term_node(ty) {
                    if ctx.arena.loose_bvar_bound(body) == 0u32 {
                        if let Result::Ok(req) = ctx.prove_premise(&mut env.st, dom) {
                            pf = ctx.arena.app(pf, req);
                            ty = body;
                            continue;
                        }
                    }
                }
                break;
            }
            ctx.assume_hyp(&mut env.st, pf, ty, 4u32);
            return true;
        }
        false
    }
}
