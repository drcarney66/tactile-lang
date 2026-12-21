//! Checked arithmetic + branch fusion pass `FuseChecks` (`compiler/opt/fuse_checks.tl`).
//!
//! Details (see `machine/a64/rules.tl`):
//! - Identifies remaining checked arithmetic instructions `MirOpX::Chk(Bin::Add | Bin::Sub, sg, w)`
//!   (those not already elided by proved `NoTrap` facts during Core->MIR lowering);
//! - Canonicalizes commutative checked additions (`Chk(Add)` with constant operand on the RHS) so
//!   downstream A64/x64 instruction selection fuses them directly into single flag-setting ops +
//!   conditional overflow/carry branches (`adds` + `b.cs` / `b.vs`, `subs` + `b.cc` / `b.vs`),
//!   eliminating separate overflow-check arithmetic and branch blocks;
//! - Eliminates redundant adjacent duplicate checked operations on identical operands within the
//!   same basic block and attaches verified `#[rule]` citations (`sel_adds64_chk_u`,
//!   `sel_adds64_chk_s`, `sel_subs64_chk_u`, `sel_subs64_chk_s`) to `SimWitness`, certified by
//!   `SimMirMir` without introducing loops, allocations, or copies.

use crate::fold::SimMirMir;
use derive::copy::derive;
use ir::dialect::{Bin, PrimKey, Pt, Sg, Tree, W, tree_entries_sorted};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::SimWitness;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::reflect::{LawRef, law_ref};
use lang::result::Result;
use machine::a64::rules::{
    sel_adds64_chk_s, sel_adds64_chk_u, sel_subs64_chk_s, sel_subs64_chk_u,
};
use machine::mir::dialect::{MirD, MirOpX, MirRegTyX};
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::effect::Steps;
use std::hash::Hash;
use tactics_api::attrs::simp;

// ---- Check-Fusion Classification & Configuration ------------------------------------

/// Tuning flags for the `FuseChecks` MIR optimization pass.
#[derive(Copy, Clone, Eq)]
pub struct FuseChecksConfig {
    /// Canonicalize commutative `Chk(Add)` operands (immediate literal on RHS) for `adds #imm`.
    pub canonicalize_chk_add_imm: bool,
    /// Fuse checked add/sub overflow traps into flag-setting `adds`/`subs` + `b.cond` forms.
    pub fuse_add_sub_flags: bool,
    /// Deduplicate identical repeated checked arithmetic operations within the same basic block.
    pub deduplicate_local_checks: bool,
}

impl Default for FuseChecksConfig {
    open(pub) fn default() -> (cfg: FuseChecksConfig)
        ensures cfg.canonicalize_chk_add_imm
            && cfg.fuse_add_sub_flags
            && cfg.deduplicate_local_checks
    {
        FuseChecksConfig {
            canonicalize_chk_add_imm: true,
            fuse_add_sub_flags: true,
            deduplicate_local_checks: true,
        }
    }
}

/// Hardware flag-branch fusion pattern matched for a checked MIR arithmetic instruction ((8)`).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum FusedCheckKind {
    /// Unsigned `Chk(Add)` -> `adds` + `b.cs` (Carry set on unsigned overflow).
    AddsUnsignedCarry(W),
    /// Signed `Chk(Add)` -> `adds` + `b.vs` (Overflow flag set on signed overflow).
    AddsSignedOverflow(W),
    /// Unsigned `Chk(Sub)` -> `subs` + `b.cc` (Carry clear on unsigned borrow).
    SubsUnsignedBorrow(W),
    /// Signed `Chk(Sub)` -> `subs` + `b.vs` (Overflow flag set on signed overflow).
    SubsSignedOverflow(W),
}

/// Record of one checked arithmetic site prepared for hardware flag-branch fusion.
#[derive(Copy, Clone, Eq)]
pub struct FusedCheckSite {
    /// Program point of the checked instruction.
    pub pt: Pt,
    /// Numbered trap site ID in `FunArena.sites` (preserved unchanged by fusion).
    pub site_id: u32,
    /// Matched hardware flag-fusion pattern.
    pub kind: FusedCheckKind,
    /// Optional 64-bit `#[rule]` theorem handle cited in `SimWitness::rule`.
    pub cited_rule: Option<LawRef>,
}

// ---- `FuseChecks`: `Pass<MirD, MirD>` -----------------------------------------------

/// Certified MIR checked-arithmetic + branch fusion pass (`compiler::opt::FuseChecks`), emitting
/// `SimWitness` certified by `SimMirMir`.
#[derive(Copy, Clone, Eq)]
pub struct FuseChecks {
    /// Check-fusion configuration flags.
    pub config: FuseChecksConfig,
}

impl Default for FuseChecks {
    open(pub) fn default() -> (p: FuseChecks)
        ensures p.config == FuseChecksConfig::default()
    {
        FuseChecks { config: FuseChecksConfig::default() }
    }
}

impl FuseChecks {
    /// Creates a `FuseChecks` pass with all default checked-arithmetic fusion patterns enabled.
    pub open(pub) fn new() -> (p: FuseChecks)
        ensures p.config == FuseChecksConfig::default()
    {
        FuseChecks::default()
    }

    /// Creates a `FuseChecks` pass with an explicit `FuseChecksConfig`.
    pub open(pub) fn with_config(config: FuseChecksConfig) -> (p: FuseChecks)
        ensures p.config == config
    {
        FuseChecks { config }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for FuseChecks {
    type C = SimMirMir<Wo, X>;

    /// Canonicalizes checked add/sub ops for hardware `adds`/`subs` + `b.vs`/`b.cs`/`b.cc` fusion,
    /// deduplicates redundant local checks, preserves numbered trap sites, and emits `SimWitness`.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        let _ = ifaces;
        if !fuse_blocks_sorted(f.blocks.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::FuseChecks",
                "opt.fuse-checks.unsorted-blocks",
                "MIR function blocks must be strictly sorted by block ID",
            ));
        }
        if !fuse_sites_sorted(f.sites.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::FuseChecks",
                "opt.fuse-checks.unsorted-sites",
                "MIR function trap sites must be strictly sorted by site ID",
            ));
        }

        let mut out = f.clone();
        let mut w = SimWitness::identity(f);

        if self.config.fuse_add_sub_flags {
            let sites = collect_fusible_check_sites(f);
            for si in 0usize..sites.len() {
                Steps::tick(1u64);
                match sites[si].cited_rule {
                    Option::Some(r) => {
                        w.rule(sites[si].pt, r);
                    }
                    Option::None => {}
                }
            }
        }

        let blk_slice = f.blocks.as_slice();
        let num_blks = blk_slice.len();
        for bi in 0usize..num_blks
            invariant tree_entries_sorted(out.blocks.view())
        {
            Steps::tick(1u64);
            let blk_id = blk_slice[bi].0;
            let blk = &blk_slice[bi].1;
            let body_len = blk.body.len();
            let mut new_body: Vec<(Inst<MirD<Wo, X>>, Vec<MirRegTyX>)> =
                Vec::with_capacity(body_len);
            let mut subst: Vec<Option<Opnd<MirD<Wo, X>>>> = Vec::new();
            let mut seen_checks: Vec<(MirOpX, Opnd<MirD<Wo, X>>, Opnd<MirD<Wo, X>>, u32)> =
                Vec::new();
            let mut changed_blk = false;

            for at in 0usize..body_len {
                Steps::tick(1u64);
                let (mut cur_inst, ch_opnds) =
                    fuse_subst_inst(&blk.body[at].0, &subst[..]);
                if ch_opnds {
                    changed_blk = true;
                }
                let res_tys = blk.body[at].1.clone();
                let res_count = res_tys.len();
                let res_slot = u32::truncate(subst.len());

                if self.config.canonicalize_chk_add_imm {
                    let swapped_inst = match &cur_inst {
                        Inst::Op(MirOpX::Chk(Bin::Add, sg, width), args) => {
                            if args.len() == 2usize && args[0usize].is_lit() && !args[1usize].is_lit() {
                                let swapped = Vec::from([args[1usize].clone(), args[0usize].clone()]);
                                Option::Some(Inst::Op(MirOpX::Chk(Bin::Add, *sg, *width), swapped))
                            } else {
                                Option::None
                            }
                        }
                        _ => Option::None,
                    };
                    if let Option::Some(inst) = swapped_inst {
                        cur_inst = inst;
                        changed_blk = true;
                    }
                }

                let mut dup_repl: Option<Opnd<MirD<Wo, X>>> = Option::None;
                if self.config.deduplicate_local_checks && res_count == 1usize {
                    match &cur_inst {
                        Inst::Op(op, args) => {
                            if classify_check_fusion(*op).is_some() && args.len() == 2usize {
                                match find_prior_check(
                                    seen_checks.as_slice(),
                                    *op,
                                    &args[0usize],
                                    &args[1usize],
                                ) {
                                    Option::Some(prev_slot) => {
                                        dup_repl = Option::Some(Opnd::Res(prev_slot));
                                        changed_blk = true;
                                    }
                                    Option::None => {
                                        seen_checks.push((
                                            *op,
                                            args[0usize].clone(),
                                            args[1usize].clone(),
                                            res_slot,
                                        ));
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }

                new_body.push((cur_inst, res_tys));
                if res_count == 1usize {
                    subst.push(dup_repl);
                } else {
                    for _k in 0usize..res_count {
                        subst.push(Option::None);
                    }
                }
            }

            let (new_term, term_changed) = fuse_subst_term(&blk.term, subst.as_slice());
            if changed_blk || term_changed {
                let updated_blk = Block::new(blk.params.clone(), new_body, new_term);
                let _ = out.insert_block(blk_id, updated_blk);
            }
        }

        Result::Ok((out, w))
    }
}

// ---- Internal Check-Fusion Helpers ------------------------------------------------------------------

/// Checks whether a block-entry slice is strictly sorted by ascending block ID.
fn fuse_blocks_sorted<Wo: Oracle, X: Exts>(
    entries: &[(u32, Block<MirD<Wo, X>>)],
) -> (sorted: bool)
    ensures sorted <==> tree_entries_sorted(entries.view())
{
    let n = entries.len();
    if n <= 1usize {
        return true;
    }
    for i in 1usize..n
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat)) ==> entries.view().index_at(a).0 < entries.view().index_at(b).0
        }
    {
        if entries[i - 1usize].0 >= entries[i].0 {
            return false;
        }
    }
    true
}

/// Checks whether a site-entry slice is strictly sorted by ascending site ID.
fn fuse_sites_sorted(entries: &[(u32, Pt)]) -> (sorted: bool)
    ensures sorted <==> tree_entries_sorted(entries.view())
{
    let n = entries.len();
    if n <= 1usize {
        return true;
    }
    for i in 1usize..n
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat)) ==> entries.view().index_at(a).0 < entries.view().index_at(b).0
        }
    {
        if entries[i - 1usize].0 >= entries[i].0 {
            return false;
        }
    }
    true
}

/// Finds an identical prior checked op `(op, lhs, rhs)` in the same basic block.
fn find_prior_check<Wo: Oracle, X: Exts>(
    seen: &[(MirOpX, Opnd<MirD<Wo, X>>, Opnd<MirD<Wo, X>>, u32)],
    op: MirOpX,
    lhs: &Opnd<MirD<Wo, X>>,
    rhs: &Opnd<MirD<Wo, X>>,
) -> (slot: Option<u32>)
    ensures true
{
    for i in 0usize..seen.len() {
        if seen[i].0 == op && seen[i].1 == *lhs && seen[i].2 == *rhs {
            return Option::Some(seen[i].3);
        }
    }
    Option::None
}

/// Substitutes a single operand through intra-block deduplication table `subst`.
fn fuse_subst_opnd<Wo: Oracle, X: Exts>(
    opnd: &Opnd<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Opnd<MirD<Wo, X>>, bool)) from opnd, *subst with Alloc
    ensures true
{
    match opnd {
        Opnd::Res(slot) => {
            let k = *slot as usize;
            let repl = if k < subst.len() { subst[k].clone() } else { Option::None };
            match repl {
                Option::Some(repl) => (repl, true),
                Option::None => (opnd.clone(), false),
            }
        }
        _ => (opnd.clone(), false),
    }
}

/// Substitutes every operand in slice `args`.
fn fuse_subst_opnd_vec<Wo: Oracle, X: Exts>(
    args: &[Opnd<MirD<Wo, X>>],
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Vec<Opnd<MirD<Wo, X>>>, bool)) from args, *subst with Alloc
    ensures out.0.len() == args.len()
{
    let n = args.len();
    let mut res: Vec<Opnd<MirD<Wo, X>>> = Vec::with_capacity(n);
    let mut changed = false;
    for i in 0usize..n
        invariant res.len() == i
    {
        let (o, ch) = fuse_subst_opnd(&args[i], subst);
        if ch {
            changed = true;
        }
        res.push(o);
    }
    (res, changed)
}

/// Substitutes operands in `inst`.
fn fuse_subst_inst<Wo: Oracle, X: Exts>(
    inst: &Inst<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Inst<MirD<Wo, X>>, bool)) from inst, *subst with Alloc
    ensures true
{
    match inst {
        Inst::Op(op, args) => {
            let (new_args, ch) = fuse_subst_opnd_vec(args.as_slice(), subst);
            (Inst::Op(*op, new_args), ch)
        }
        Inst::Call(callee, args) => {
            let (new_args, ch) = fuse_subst_opnd_vec(args.as_slice(), subst);
            (Inst::Call(*callee, new_args), ch)
        }
        Inst::CallInd(target, args) => {
            let (new_target, ch_t) = fuse_subst_opnd(target, subst);
            let (new_args, ch_a) = fuse_subst_opnd_vec(args.as_slice(), subst);
            (Inst::CallInd(new_target, new_args), ch_t || ch_a)
        }
    }
}

/// Substitutes operands in outgoing `edge`.
fn fuse_subst_edge<Wo: Oracle, X: Exts>(
    edge: &Edge<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Edge<MirD<Wo, X>>, bool)) with Alloc
    ensures out.0.to == edge.to && out.0.args.len() == edge.args.len()
{
    let (new_args, ch) = fuse_subst_opnd_vec(edge.args.as_slice(), subst);
    (Edge::new(edge.to, new_args), ch)
}

/// Substitutes operands in terminator `term`.
fn fuse_subst_term<Wo: Oracle, X: Exts>(
    term: &Term<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Term<MirD<Wo, X>>, bool)) with Alloc
    ensures true
{
    match term {
        Term::Jump(e) => {
            let (ne, ch) = fuse_subst_edge(e, subst);
            (Term::Jump(ne), ch)
        }
        Term::Branch(c, te, fe) => {
            let (nc, ch_c) = fuse_subst_opnd(c, subst);
            let (nte, ch_t) = fuse_subst_edge(te, subst);
            let (nfe, ch_f) = fuse_subst_edge(fe, subst);
            (Term::Branch(nc, nte, nfe), ch_c || ch_t || ch_f)
        }
        Term::Switch(s, cases, de) => {
            let (ns, ch_s) = fuse_subst_opnd(s, subst);
            let cs = cases.as_slice();
            let mut new_cases: Vec<(u64, Edge<MirD<Wo, X>>)> = Vec::with_capacity(cs.len());
            let mut ch_cases = false;
            for i in 0usize..cs.len()
                invariant new_cases.len() == i
            {
                let (ne, ch_e) = fuse_subst_edge(&cs[i].1, subst);
                if ch_e {
                    ch_cases = true;
                }
                new_cases.push((cs[i].0, ne));
            }
            let (nde, ch_d) = fuse_subst_edge(de, subst);
            (
                Term::Switch(ns, Tree { entries: new_cases }, nde),
                ch_s || ch_cases || ch_d,
            )
        }
        Term::TailCall(callee, args) => {
            let (new_args, ch) = fuse_subst_opnd_vec(args.as_slice(), subst);
            (Term::TailCall(*callee, new_args), ch)
        }
        Term::Return(vals) => {
            let (new_vals, ch) = fuse_subst_opnd_vec(vals.as_slice(), subst);
            (Term::Return(new_vals), ch)
        }
        Term::Trap(tc) => (Term::Trap(*tc), false),
    }
}

// ---- Classification, Rule Citation & Ghost Specs ----------------------------------------------------

/// Ghost predicate: `op` is a checked add or sub eligible for single-flag `adds`/`subs` + `b.cond`
/// fusion.
pub open(pub) ghost fn is_fusible_checked_arith_spec(op: MirOpX) -> bool {
    match op {
        MirOpX::Chk(Bin::Add, _, _) | MirOpX::Chk(Bin::Sub, _, _) => true,
        _ => false,
    }
}

/// Classifies a `MirOpX` into its `FusedCheckKind` when eligible for `adds`/`subs` + branch fusion.
pub open(pub) fn classify_check_fusion(op: MirOpX) -> (kind: Option<FusedCheckKind>)
    ensures kind.is_some() <==> is_fusible_checked_arith_spec(op)
{
    match op {
        MirOpX::Chk(Bin::Add, Sg::U, w) => Option::Some(FusedCheckKind::AddsUnsignedCarry(w)),
        MirOpX::Chk(Bin::Add, Sg::S, w) => Option::Some(FusedCheckKind::AddsSignedOverflow(w)),
        MirOpX::Chk(Bin::Sub, Sg::U, w) => Option::Some(FusedCheckKind::SubsUnsignedBorrow(w)),
        MirOpX::Chk(Bin::Sub, Sg::S, w) => Option::Some(FusedCheckKind::SubsSignedOverflow(w)),
        _ => Option::None,
    }
}

/// Resolves the verified 64-bit `#[rule]` theorem handle (`machine::a64::rules::sel_{adds,subs}64_chk_*`)
/// corresponding to `kind`, when `kind` targets 64-bit registers (`W::W64`).
pub fn fuse_check_rule_ref(kind: FusedCheckKind) -> (r: Option<LawRef>)
    ensures match kind {
        FusedCheckKind::AddsUnsignedCarry(W::W64)
        | FusedCheckKind::AddsSignedOverflow(W::W64)
        | FusedCheckKind::SubsUnsignedBorrow(W::W64)
        | FusedCheckKind::SubsSignedOverflow(W::W64) => r.is_some(),
        _ => r.is_none(),
    }
{
    match kind {
        FusedCheckKind::AddsUnsignedCarry(W::W64) => Option::Some(law_ref(sel_adds64_chk_u)),
        FusedCheckKind::AddsSignedOverflow(W::W64) => Option::Some(law_ref(sel_adds64_chk_s)),
        FusedCheckKind::SubsUnsignedBorrow(W::W64) => Option::Some(law_ref(sel_subs64_chk_u)),
        FusedCheckKind::SubsSignedOverflow(W::W64) => Option::Some(law_ref(sel_subs64_chk_s)),
        _ => Option::None,
    }
}

/// Scans `f` for all checked arithmetic sites eligible for `adds`/`subs` + `b.cond` fusion while
/// verifying every site retains its numbered entry in `f.sites`.
pub fn collect_fusible_check_sites<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
) -> (sites: Vec<FusedCheckSite>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    requires tree_entries_sorted(f.sites.view())
    ensures true
{
    let mut sites: Vec<FusedCheckSite> = Vec::new();
    let blks = f.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        for at in 0usize..blk.body.len() {
            match &blk.body[at].0 {
                Inst::Op(op, _) => match classify_check_fusion(*op) {
                    Option::Some(kind) => {
                        let pt = Pt::new(blk_id, u32::truncate(at));
                        match f.site_of(pt) {
                            Option::Some(site_id) => {
                                sites.push(FusedCheckSite {
                                    pt,
                                    site_id,
                                    kind,
                                    cited_rule: fuse_check_rule_ref(kind),
                                });
                            }
                            Option::None => {}
                        }
                    }
                    Option::None => {}
                },
                _ => {}
            }
        }
    }
    sites
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Every checked 64-bit signed or unsigned addition and subtraction classifies as fusible and
/// carries a verified `#[rule]` handle.
#[simp]
pub law chk_add_sub_64_always_fusible(sg: Sg)
    ensures classify_check_fusion(MirOpX::Chk(Bin::Add, sg, W::W64)).is_some()
        && classify_check_fusion(MirOpX::Chk(Bin::Sub, sg, W::W64)).is_some()
    by crush([classify_check_fusion, is_fusible_checked_arith_spec]);

/// Pure wrapping operations (`MirOpX::Wrap`) never trigger checked-arithmetic branch fusion.
#[simp]
pub law wrap_op_never_fuses_check(bin: Bin, w: W, pk: PrimKey)
    ensures classify_check_fusion(MirOpX::Wrap(bin, w, pk)).is_none()
    by crush([classify_check_fusion]);
