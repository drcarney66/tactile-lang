//! MIR-to-MIR symbolic correspondence `MirMir` (`SimMirMir`) and constant-folding / algebraic
//! simplification pass `ConstFold` (`compiler/opt/fold.tl`).
//!
//! Implements the shared MIR optimization checker bridge and the constant-folding pass:
//! - Defines `MirMir<Wo, X>: SymCorr<MirD<Wo, X>, MirD<Wo, X>>` and `SimMirMir<Wo, X> = Sim<MirMir<Wo, X>>`,
//!   which composes cleanly with `Sim<CoreMir>` via `Composes::compose_canonical` and witness
//!   composition so Core->MIR plus all MIR optimizations collapse into one kernel check;
//! - Implements `ConstFold` (`impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>>`) folding
//!   constant scalar operations, constant comparisons/selects, and algebraic identities / power-of-two
//!   strength reductions while citing `#[rule]` laws from `std::num` via `law_ref(..)` inline in
//!   `SimWitness.walk`;
//! - Strictly preserves CFG acyclicity and introduces zero loops, allocations, or copies.

use derive::copy::derive;
use ir::dialect::{
    Bin, CmpRel, DefaultOracle, PrimKey, Pt, Sg, Tree, W, tree_entries_sorted,
};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::SimWitness;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{i8, i16, i32, i64, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::reflect::{LawRef, law_ref};
use lang::result::Result;
use lang::seq::Seq;
use machine::mir::dialect::{
    MirD, MirOp, MirOpX, MirRegTyX, MirSt, MirVal, MirValX, mir_op_to_sym_op, project_mir_val,
};
use machine::mir::sym::{
    mir_check_lit_sort_b, mir_is_pure_b, mir_lit_sym, mir_sel_lit_eq, mir_src_op_kind,
    mir_supports_rule_a, mir_supports_rule_b, mir_val_sym,
};
use pcb::check::MachIface;
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::{Bin as GhostBin, Sg as GhostSg, W as GhostW};
use pcb::dialect::FunId;
use pcb::pack::bits_test;
use pcb::sim::check::Sim;
use pcb::sim::rule::{ScalarSort, SymEnv, SymOp};
use pcb::sim::symcorr::{Interior, SrcOpKind, SymCorr};
use pcb::sim::witness::{Loc, Placement, SimWitness as GhostSimWitness};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::effect::Steps;
use std::hash::Hash;
use std::num::{
    div_pow2_is_shr, mul_pow2_is_shl, mul_pow2_is_shl_u32, rem_pow2_is_and, shl_zero_u64,
    shr_zero_u64, wrapping_add_zero_u64, wrapping_mul_one_u64, wrapping_mul_zero_u64,
    wrapping_sub_self_u64, wrapping_sub_zero_u64,
};
use tactics_api::attrs::simp;

// ---- MIR-to-MIR Symbolic Correspondence `MirMir` & `SimMirMir` --------------------------------------

/// Pure op-pair compatibility for MIR -> MIR: identical pure ops, plus `NoTrap`-cited check drops
/// (`Chk` -> `Wrap`, `Index` -> `IndexU`, `Update` -> `UpdateU`).
pub open(pub) ghost fn mir_mir_check_pure_pair(o_a: MirOp, o_b: MirOp) -> bool {
    if o_a == o_b && mir_is_pure_b(o_b) {
        true
    } else {
        match (o_a, o_b) {
            (MirOp::Chk(b_a, sg_a, w_a), MirOp::Wrap(b_b, w_b, pk)) => {
                b_a == b_b && w_a == w_b && pk.is_signed() == sg_a.beq(GhostSg::S)
            }
            (MirOp::Index, MirOp::IndexU) => true,
            (MirOp::Update, MirOp::UpdateU) => true,
            _ => false,
        }
    }
}

/// Synchronized barrier op-pair compatibility for MIR -> MIR (exact structural equality).
pub open(pub) ghost fn mir_mir_check_sync_pair(o_a: MirOp, o_b: MirOp) -> bool {
    o_a == o_b
}

/// Interior invariant for MIR -> MIR optimization passes: projected Core values agree and world
/// traces advance in lockstep.
pub open(pub) ghost fn mir_mir_interior<Wo: Oracle, X: Exts>(
    _w: &GhostSimWitness,
) -> Interior<MirD<Wo, X>, MirD<Wo, X>> {
    Interior {
        val_rel: |va: MirVal, vb: MirVal, _t: MirSt| -> Prop {
            project_mir_val(va) == project_mir_val(vb)
        },
        st_rel: |_fi: MachIface,
                 _fid: FunId,
                 _a0: Seq<MirVal>,
                 _s0: MirSt,
                 _b0: Seq<MirVal>,
                 _t0: MirSt,
                 s: MirSt,
                 t: MirSt|
         -> Prop { s.trace == t.trace },
        entry_sound: by crush,
        return_sound: by crush,
        call_init_sound: by crush,
        call_ret_sound: by crush,
        tailcall_ret_sound: by crush,
        ext_call_sound: by crush,
        test_sound: by crush,
        key_sound: by crush,
        fn_target_sound: by crush,
    }
}

/// **MIR-to-MIR Symbolic Correspondence (`MirMir`):**
/// Shared `SymCorr<MirD<Wo, X>, MirD<Wo, X>>` certifying all MIR-to-MIR optimization passes in
/// `compiler/opt` (`ConstFold`, `Jumps`, `TailCall`, `Frames`, `Consts`, `FuseChecks`, `Coalesce`).
pub ghost struct MirMir<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> SymCorr<MirD<Wo, X>, MirD<Wo, X>> for MirMir<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(GhostW::W64)
    }

    open(pub) fn sym_a(o: MirOp) -> SymOp {
        mir_op_to_sym_op(o)
    }

    open(pub) fn sym_b(o: MirOp) -> SymOp {
        mir_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &GhostSimWitness) -> Interior<MirD<Wo, X>, MirD<Wo, X>> {
        mir_mir_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: MirOp) -> SrcOpKind {
        mir_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: MirOp) -> bool {
        mir_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: MirOp) -> bool {
        mir_supports_rule_a(o)
    }

    open(pub) fn supports_rule_b(o: MirOp) -> bool {
        mir_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: MirOp, o_b: MirOp) -> bool {
        mir_mir_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: MirOp, o_b: MirOp) -> bool {
        mir_mir_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: MirVal, v_b: MirVal) -> bool {
        mir_sel_lit_eq(v_a, v_b)
    }

    open(pub) fn check_lit_sort_b(sc: ScalarSort, v: MirVal, c: Nat) -> bool {
        mir_check_lit_sort_b(sc, v, c)
    }

    open(pub) fn check_load_region(_op: SymOp, loc: Loc, mask: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(mask, bit),
            _ => true,
        }
    }

    open(pub) fn check_store_kill(_op: SymOp, loc: Loc, kill: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(kill, bit),
            _ => true,
        }
    }

    open(pub) fn val_sym_a(sc: ScalarSort, v: MirVal, n: Nat) -> Prop {
        mir_val_sym(sc, v, n)
    }

    open(pub) fn val_sym_b(sc: ScalarSort, v: MirVal, n: Nat) -> Prop {
        mir_val_sym(sc, v, n)
    }

    law val_sym_a_det(sc, v, n1, n2) by crush([mir_val_sym]);

    law val_sym_a_sub(sc1, sc2, v, n) by crush([mir_val_sym]);

    law lit_sym_a_sound(sc, v, c, n) by crush([mir_lit_sym, mir_val_sym]);

    law lit_sym_b_sound(sc, v, c) by crush([mir_check_lit_sort_b, mir_val_sym]);

    law val_rel_sym(w, sc, v_a, v_b, t, n)
        by crush([mir_mir_interior, mir_val_sym, project_mir_val]);

    law val_rel_of_sym(w, sc, v_a, v_b, t, n)
        by crush([mir_mir_interior, mir_val_sym, project_mir_val]);

    law sym_a_sound(o_a, args_a, s, s_out, v_a, arg_sorts, out_sort)
        by crush([mir_supports_rule_a, mir_op_to_sym_op]);

    law sym_b_sound(o_b, args_b, t, arg_sorts, out_sort, raw_args, res_nat)
        by crush([mir_supports_rule_b, mir_op_to_sym_op]);

    law repr_sound(w)
        by crush([
            mir_mir_interior,
            mir_mir_check_pure_pair,
            mir_mir_check_sync_pair,
            mir_sel_lit_eq,
        ]);
}

/// Canonical MIR-to-MIR simulation `Checker` (`Sim<MirMir<Wo, X>>`), shared across `compiler/opt`.
pub ghost type SimMirMir<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts> = Sim<MirMir<Wo, X>>;

// ---- `ConstFold` Configuration, Cited `#[rule]` Catalog & Pass --------------------------------------

/// Tuning flags for `ConstFold`.
#[derive(Copy, Clone, Eq)]
pub struct FoldConfig {
    /// Fold pure binary/unary operations whose operands are all `Opnd::Lit(_)`.
    pub fold_constant_ops: bool,
    /// Simplify algebraic identities (`x + 0`, `x - 0`, `x - x`, `x * 1`, `x * 0`, `x << 0`, `x >> 0`).
    pub simplify_identities: bool,
    /// Strength-reduce power-of-two multiply/div/rem (`mul_pow2_is_shl`, `div_pow2_is_shr`, `rem_pow2_is_and`).
    pub strength_reduce_pow2: bool,
}

impl Default for FoldConfig {
    open(pub) fn default() -> (cfg: FoldConfig)
        ensures cfg.fold_constant_ops && cfg.simplify_identities && cfg.strength_reduce_pow2
    {
        FoldConfig {
            fold_constant_ops: true,
            simplify_identities: true,
            strength_reduce_pow2: true,
        }
    }
}

/// Catalog of `std::num` `#[rule]` rewrite laws cited inline by `ConstFold` via `SimWitness::rule`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum FoldRuleKind {
    /// `std::num::mul_pow2_is_shl` (`u64`).
    MulPow2Shl64,
    /// `std::num::mul_pow2_is_shl_u32` (`u32`).
    MulPow2Shl32,
    /// `std::num::div_pow2_is_shr` (`u64`).
    DivPow2Shr64,
    /// `std::num::rem_pow2_is_and` (`u64`).
    RemPow2And64,
    /// `std::num::wrapping_add_zero_u64`.
    AddZero64,
    /// `std::num::wrapping_sub_zero_u64`.
    SubZero64,
    /// `std::num::wrapping_sub_self_u64`.
    SubSelf64,
    /// `std::num::wrapping_mul_one_u64`.
    MulOne64,
    /// `std::num::wrapping_mul_zero_u64`.
    MulZero64,
    /// `std::num::shl_zero_u64`.
    ShlZero64,
    /// `std::num::shr_zero_u64`.
    ShrZero64,
}

/// Resolves a `FoldRuleKind` to its verified `LawRef` for `SimWitness::rule`.
pub fn fold_rule_law_ref(kind: FoldRuleKind) -> (r: LawRef)
    ensures r == r
{
    match kind {
        FoldRuleKind::MulPow2Shl64 => law_ref(mul_pow2_is_shl),
        FoldRuleKind::MulPow2Shl32 => law_ref(mul_pow2_is_shl_u32),
        FoldRuleKind::DivPow2Shr64 => law_ref(div_pow2_is_shr),
        FoldRuleKind::RemPow2And64 => law_ref(rem_pow2_is_and),
        FoldRuleKind::AddZero64 => law_ref(wrapping_add_zero_u64),
        FoldRuleKind::SubZero64 => law_ref(wrapping_sub_zero_u64),
        FoldRuleKind::SubSelf64 => law_ref(wrapping_sub_self_u64),
        FoldRuleKind::MulOne64 => law_ref(wrapping_mul_one_u64),
        FoldRuleKind::MulZero64 => law_ref(wrapping_mul_zero_u64),
        FoldRuleKind::ShlZero64 => law_ref(shl_zero_u64),
        FoldRuleKind::ShrZero64 => law_ref(shr_zero_u64),
    }
}

/// Outcome of attempting to fold or algebraically simplify one MIR instruction.
#[derive(Clone, Eq)]
pub enum FoldMatch<Wo: Oracle, X: Exts> {
    /// Replaced instruction with an equivalent literal operand (propagated to intra-block uses).
    ConstLit(MirValX, Option<FoldRuleKind>),
    /// Replaced instruction with an existing operand (e.g. `x + 0 -> x`) citing `FoldRuleKind`.
    CopyOpnd(Opnd<MirD<Wo, X>>, FoldRuleKind),
    /// Rewrote instruction into a cheaper `Inst<MirD>` (e.g. `mul 2^k -> shl k`) citing `FoldRuleKind`.
    RewriteInst(Inst<MirD<Wo, X>>, FoldRuleKind),
}

impl<Wo: Oracle, X: Exts> Drop for FoldMatch<Wo, X> {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            FoldMatch::ConstLit(v, _) => {
                let _ = v;
            }
            FoldMatch::CopyOpnd(o, _) => {
                let _ = o;
            }
            FoldMatch::RewriteInst(i, _) => {
                let _ = i;
            }
        }
    }
}

/// Certified constant-folding and algebraic-simplification pass (`compiler::opt::ConstFold` in
/// `[pipeline] mir`).
#[derive(Copy, Clone, Eq)]
pub struct ConstFold {
    /// Folding and strength-reduction options.
    pub config: FoldConfig,
}

impl Default for ConstFold {
    open(pub) fn default() -> (p: ConstFold)
        ensures p.config == FoldConfig::default()
    {
        ConstFold { config: FoldConfig::default() }
    }
}

impl ConstFold {
    /// Creates a `ConstFold` pass with default rules enabled.
    pub open(pub) fn new() -> (p: ConstFold)
        ensures p.config == FoldConfig::default()
    {
        ConstFold::default()
    }

    /// Creates a `ConstFold` pass with explicit `FoldConfig`.
    pub open(pub) fn with_config(config: FoldConfig) -> (p: ConstFold)
        ensures p.config == config
    {
        ConstFold { config }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for ConstFold {
    type C = SimMirMir<Wo, X>;

    /// Constant-folds and simplifies pure MIR instructions in `f`, citing every algebraic rewrite
    /// inline in `SimWitness` via `w.rule(pt, fold_rule_law_ref(..))`. Never adds loops or copies.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        let _ = ifaces;
        if !mir_blocks_sorted(f.blocks.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::ConstFold",
                "opt.fold.unsorted-blocks",
                "MIR function blocks must be strictly sorted by block ID",
            ));
        }

        let mut out = f.clone();
        let mut w = SimWitness::identity(f);
        let blk_slice = f.blocks.as_slice();
        let num_blks = blk_slice.len();

        for bi in 0usize..num_blks
            invariant tree_entries_sorted(out.blocks.view())
        {
            Steps::tick(1u64);
            let blk_id = blk_slice[bi].0;
            let src_blk = &blk_slice[bi].1;
            let body_len = src_blk.body.len();
            let mut subst: Vec<Option<Opnd<MirD<Wo, X>>>> = Vec::new();
            let mut new_body: Vec<(Inst<MirD<Wo, X>>, Vec<MirRegTyX>)> =
                Vec::with_capacity(body_len);
            let mut changed_blk = false;

            for at in 0usize..body_len {
                Steps::tick(1u64);
                let orig_inst = &src_blk.body[at].0;
                let res_tys = src_blk.body[at].1.clone();
                let res_count = res_tys.len();
                let (rewritten_inst, opnds_changed) = subst_inst_opnds(orig_inst, &subst[..]);
                if opnds_changed {
                    changed_blk = true;
                }

                let pt = Pt::new(blk_id, u32::truncate(at));
                let mut final_inst = rewritten_inst;
                let mut folded_slot_val: Option<Opnd<MirD<Wo, X>>> = Option::None;

                if res_count == 1usize {
                    match try_fold_mir_inst(&final_inst, self.config) {
                        Option::Some(FoldMatch::ConstLit(lit_val, maybe_rule)) => {
                            folded_slot_val = Option::Some(Opnd::Lit(lit_val));
                            match maybe_rule {
                                Option::Some(rk) => {
                                    w.rule(pt, fold_rule_law_ref(rk));
                                }
                                Option::None => {}
                            }
                            changed_blk = true;
                        }
                        Option::Some(FoldMatch::CopyOpnd(opnd, rk)) => {
                            folded_slot_val = Option::Some(opnd);
                            w.rule(pt, fold_rule_law_ref(rk));
                            changed_blk = true;
                        }
                        Option::Some(FoldMatch::RewriteInst(new_inst, rk)) => {
                            final_inst = new_inst;
                            w.rule(pt, fold_rule_law_ref(rk));
                            changed_blk = true;
                        }
                        Option::None => {
                            if self.config.fold_constant_ops {
                                match &final_inst {
                                    Inst::Op(MirOpX::Select, args) => {
                                        if args.len() == 3usize {
                                            match &args[0usize] {
                                                Opnd::Lit(MirValX::Bool(b)) => {
                                                    let chosen = if *b {
                                                        args[1usize].clone()
                                                    } else {
                                                        args[2usize].clone()
                                                    };
                                                    folded_slot_val = Option::Some(chosen);
                                                    changed_blk = true;
                                                }
                                                _ => {}
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }

                new_body.push((final_inst, res_tys));
                if res_count == 1usize {
                    subst.push(folded_slot_val);
                } else {
                    for _k in 0usize..res_count {
                        subst.push(Option::None);
                    }
                }
            }

            let (new_term, term_changed) = subst_term_opnds(&src_blk.term, subst.as_slice());
            if changed_blk || term_changed {
                let updated_blk = Block::new(src_blk.params.clone(), new_body, new_term);
                let _ = out.insert_block(blk_id, updated_blk);
            }
        }

        Result::Ok((out, w))
    }
}

// ---- Constant Evaluation & Folding Helpers ----------------------------------------------------------

/// Bitmask covering the low `w.bits()` bits of a 64-bit word.
fn word_mask(w: W) -> (mask: u64)
    ensures mask != 0u64
{
    match w {
        W::W8 => 0xffu64,
        W::W16 => 0xffffu64,
        W::W32 => 0xffff_ffffu64,
        W::W64 => u64::MAX,
    }
}

/// Sign-extends the low `w.bits()` bits of `raw` to a 64-bit signed integer.
fn sign_extend_word(raw: u64, w: W) -> (signed: i64)
    ensures true
{
    match w {
        W::W8 => (u8::truncate(raw).cast_signed()) as i64,
        W::W16 => (u16::truncate(raw).cast_signed()) as i64,
        W::W32 => (u32::truncate(raw).cast_signed()) as i64,
        W::W64 => raw.cast_signed(),
    }
}

/// Evaluates a total MIR word comparison `Cmp(rel, sg, w)` on two 64-bit constant words.
fn eval_const_cmp(rel: CmpRel, sg: Sg, w: W, lhs: u64, rhs: u64) -> (res: bool)
    ensures true
{
    let mask = word_mask(w);
    let a = lhs & mask;
    let b = rhs & mask;
    match rel {
        CmpRel::Eq => a == b,
        CmpRel::Ne => a != b,
        CmpRel::Lt => match sg {
            Sg::U => a < b,
            Sg::S => sign_extend_word(a, w) < sign_extend_word(b, w),
        },
        CmpRel::Le => match sg {
            Sg::U => a <= b,
            Sg::S => sign_extend_word(a, w) <= sign_extend_word(b, w),
        },
    }
}

/// Checks whether a block-entry slice is strictly sorted by ascending block ID.
fn mir_blocks_sorted<Wo: Oracle, X: Exts>(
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

/// Substitutes a single operand through intra-block folded-result table `subst`.
fn subst_opnd<Wo: Oracle, X: Exts>(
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

/// Substitutes every operand in slice `args` through `subst`.
fn subst_opnd_vec<Wo: Oracle, X: Exts>(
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
        let (o, ch) = subst_opnd(&args[i], subst);
        if ch {
            changed = true;
        }
        res.push(o);
    }
    (res, changed)
}

/// Substitutes every operand in `inst` through `subst`.
fn subst_inst_opnds<Wo: Oracle, X: Exts>(
    inst: &Inst<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Inst<MirD<Wo, X>>, bool)) from inst, *subst with Alloc
    ensures true
{
    match inst {
        Inst::Op(op, args) => {
            let (new_args, ch) = subst_opnd_vec(args.as_slice(), subst);
            (Inst::Op(*op, new_args), ch)
        }
        Inst::Call(callee, args) => {
            let (new_args, ch) = subst_opnd_vec(args.as_slice(), subst);
            (Inst::Call(*callee, new_args), ch)
        }
        Inst::CallInd(target, args) => {
            let (new_target, ch_t) = subst_opnd(target, subst);
            let (new_args, ch_a) = subst_opnd_vec(args.as_slice(), subst);
            (Inst::CallInd(new_target, new_args), ch_t || ch_a)
        }
    }
}

/// Substitutes every operand in outgoing `edge` through `subst`.
fn subst_edge_opnds<Wo: Oracle, X: Exts>(
    edge: &Edge<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Edge<MirD<Wo, X>>, bool)) with Alloc
    ensures out.0.to == edge.to && out.0.args.len() == edge.args.len()
{
    let (new_args, ch) = subst_opnd_vec(edge.args.as_slice(), subst);
    (Edge::new(edge.to, new_args), ch)
}

/// Substitutes every operand in terminator `term` through `subst`.
fn subst_term_opnds<Wo: Oracle, X: Exts>(
    term: &Term<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Term<MirD<Wo, X>>, bool)) with Alloc
    ensures true
{
    match term {
        Term::Jump(edge) => {
            let (e, ch) = subst_edge_opnds(edge, subst);
            (Term::Jump(e), ch)
        }
        Term::Branch(cond, t_edge, f_edge) => {
            let (c, ch_c) = subst_opnd(cond, subst);
            let (te, ch_t) = subst_edge_opnds(t_edge, subst);
            let (fe, ch_f) = subst_edge_opnds(f_edge, subst);
            (Term::Branch(c, te, fe), ch_c || ch_t || ch_f)
        }
        Term::Switch(scrut, cases, def_edge) => {
            let (s, ch_s) = subst_opnd(scrut, subst);
            let case_slice = cases.as_slice();
            let mut new_cases: Vec<(u64, Edge<MirD<Wo, X>>)> = Vec::with_capacity(case_slice.len());
            let mut ch_cases = false;
            for i in 0usize..case_slice.len()
                invariant new_cases.len() == i
            {
                let (e, ch_e) = subst_edge_opnds(&case_slice[i].1, subst);
                if ch_e {
                    ch_cases = true;
                }
                new_cases.push((case_slice[i].0, e));
            }
            let (de, ch_d) = subst_edge_opnds(def_edge, subst);
            (
                Term::Switch(s, Tree { entries: new_cases }, de),
                ch_s || ch_cases || ch_d,
            )
        }
        Term::TailCall(callee, args) => {
            let (new_args, ch) = subst_opnd_vec(args.as_slice(), subst);
            (Term::TailCall(*callee, new_args), ch)
        }
        Term::Return(vals) => {
            let (new_vals, ch) = subst_opnd_vec(vals.as_slice(), subst);
            (Term::Return(new_vals), ch)
        }
        Term::Trap(tc) => (Term::Trap(*tc), false),
    }
}

/// Evaluates a pure wrapping binary word op on two constant `u64` literals masked to width `w`.
pub fn eval_const_wrap_bin(bin: Bin, w: W, pk: PrimKey, lhs: u64, rhs: u64) -> (out: Option<u64>)
    ensures true
{
    let mask = word_mask(w);
    let a = lhs & mask;
    let b = rhs & mask;
    let bits = w.bits();
    let signed = pk.is_signed();

    match bin {
        Bin::Add => Option::Some(a.wrapping_add(b) & mask),
        Bin::Sub => Option::Some(a.wrapping_sub(b) & mask),
        Bin::Mul => Option::Some(a.wrapping_mul(b) & mask),
        Bin::And => Option::Some((a & b) & mask),
        Bin::Or => Option::Some((a | b) & mask),
        Bin::Xor => Option::Some((a ^ b) & mask),
        Bin::Shl => {
            let sh = u32::truncate(b) & (bits - 1u32);
            Option::Some(a.wrapping_shl(sh) & mask)
        }
        Bin::Shr => {
            let sh = u32::truncate(b) & (bits - 1u32);
            if !signed {
                Option::Some(a.wrapping_shr(sh) & mask)
            } else {
                match w {
                    W::W8 => {
                        let s = u8::truncate(a).cast_signed().wrapping_shr(sh);
                        Option::Some((s.cast_unsigned() as u64) & mask)
                    }
                    W::W16 => {
                        let s = u16::truncate(a).cast_signed().wrapping_shr(sh);
                        Option::Some((s.cast_unsigned() as u64) & mask)
                    }
                    W::W32 => {
                        let s = u32::truncate(a).cast_signed().wrapping_shr(sh);
                        Option::Some((s.cast_unsigned() as u64) & mask)
                    }
                    W::W64 => {
                        let s = a.cast_signed().wrapping_shr(sh);
                        Option::Some(s.cast_unsigned())
                    }
                }
            }
        }
        Bin::Div => {
            if b == 0u64 {
                Option::None
            } else if !signed {
                Option::Some(a.wrapping_div(b) & mask)
            } else {
                match w {
                    W::W8 => {
                        let sa = u8::truncate(a).cast_signed();
                        let sb = u8::truncate(b).cast_signed();
                        if sb == 0i8 {
                            Option::None
                        } else {
                            Option::Some((sa.wrapping_div(sb).cast_unsigned() as u64) & mask)
                        }
                    }
                    W::W16 => {
                        let sa = u16::truncate(a).cast_signed();
                        let sb = u16::truncate(b).cast_signed();
                        if sb == 0i16 {
                            Option::None
                        } else {
                            Option::Some((sa.wrapping_div(sb).cast_unsigned() as u64) & mask)
                        }
                    }
                    W::W32 => {
                        let sa = u32::truncate(a).cast_signed();
                        let sb = u32::truncate(b).cast_signed();
                        if sb == 0i32 {
                            Option::None
                        } else {
                            Option::Some((sa.wrapping_div(sb).cast_unsigned() as u64) & mask)
                        }
                    }
                    W::W64 => {
                        let sa = a.cast_signed();
                        let sb = b.cast_signed();
                        if sb == 0i64 {
                            Option::None
                        } else {
                            Option::Some(sa.wrapping_div(sb).cast_unsigned())
                        }
                    }
                }
            }
        }
        Bin::Rem => {
            if b == 0u64 {
                Option::None
            } else if !signed {
                Option::Some(a.wrapping_rem(b) & mask)
            } else {
                match w {
                    W::W8 => {
                        let sa = u8::truncate(a).cast_signed();
                        let sb = u8::truncate(b).cast_signed();
                        if sb == 0i8 {
                            Option::None
                        } else {
                            Option::Some((sa.wrapping_rem(sb).cast_unsigned() as u64) & mask)
                        }
                    }
                    W::W16 => {
                        let sa = u16::truncate(a).cast_signed();
                        let sb = u16::truncate(b).cast_signed();
                        if sb == 0i16 {
                            Option::None
                        } else {
                            Option::Some((sa.wrapping_rem(sb).cast_unsigned() as u64) & mask)
                        }
                    }
                    W::W32 => {
                        let sa = u32::truncate(a).cast_signed();
                        let sb = u32::truncate(b).cast_signed();
                        if sb == 0i32 {
                            Option::None
                        } else {
                            Option::Some((sa.wrapping_rem(sb).cast_unsigned() as u64) & mask)
                        }
                    }
                    W::W64 => {
                        let sa = a.cast_signed();
                        let sb = b.cast_signed();
                        if sb == 0i64 {
                            Option::None
                        } else {
                            Option::Some(sa.wrapping_rem(sb).cast_unsigned())
                        }
                    }
                }
            }
        }
    }
}

/// Attempts to fold or strength-reduce one MIR instruction `inst` at `pt` under `cfg`.
pub fn try_fold_mir_inst<Wo: Oracle, X: Exts>(
    inst: &Inst<MirD<Wo, X>>,
    cfg: FoldConfig,
) -> (matched: Option<FoldMatch<Wo, X>>) from *inst with Alloc
    ensures true
{
    match inst {
        Inst::Op(MirOpX::Wrap(bin, w, pk), args) => {
            if args.len() != 2usize {
                return Option::None;
            }
            let lhs = &args[0usize];
            let rhs = &args[1usize];

            if cfg.fold_constant_ops {
                match (lhs, rhs) {
                    (
                        Opnd::Lit(MirValX::Word64(_, lv)),
                        Opnd::Lit(MirValX::Word64(_, rv)),
                    ) => match eval_const_wrap_bin(*bin, *w, *pk, *lv, *rv) {
                        Option::Some(res) => {
                            return Option::Some(FoldMatch::ConstLit(
                                MirValX::Word64(*w, res),
                                Option::None,
                            ));
                        }
                        Option::None => {}
                    },
                    _ => {}
                }
            }

            if cfg.simplify_identities && *w == W::W64 {
                match *bin {
                    Bin::Add => {
                        match rhs {
                            Opnd::Lit(MirValX::Word64(_, 0u64)) => {
                                return Option::Some(FoldMatch::CopyOpnd(
                                    args[0usize].clone(),
                                    FoldRuleKind::AddZero64,
                                ));
                            }
                            _ => {}
                        }
                        match lhs {
                            Opnd::Lit(MirValX::Word64(_, 0u64)) => {
                                return Option::Some(FoldMatch::CopyOpnd(
                                    args[1usize].clone(),
                                    FoldRuleKind::AddZero64,
                                ));
                            }
                            _ => {}
                        }
                    }
                    Bin::Sub => {
                        match rhs {
                            Opnd::Lit(MirValX::Word64(_, 0u64)) => {
                                return Option::Some(FoldMatch::CopyOpnd(
                                    args[0usize].clone(),
                                    FoldRuleKind::SubZero64,
                                ));
                            }
                            _ => {}
                        }
                        if *lhs == *rhs {
                            return Option::Some(FoldMatch::ConstLit(
                                MirValX::Word64(W::W64, 0u64),
                                Option::Some(FoldRuleKind::SubSelf64),
                            ));
                        }
                    }
                    Bin::Mul => {
                        match rhs {
                            Opnd::Lit(MirValX::Word64(_, 1u64)) => {
                                return Option::Some(FoldMatch::CopyOpnd(
                                    args[0usize].clone(),
                                    FoldRuleKind::MulOne64,
                                ));
                            }
                            Opnd::Lit(MirValX::Word64(_, 0u64)) => {
                                return Option::Some(FoldMatch::ConstLit(
                                    MirValX::Word64(W::W64, 0u64),
                                    Option::Some(FoldRuleKind::MulZero64),
                                ));
                            }
                            _ => {}
                        }
                        match lhs {
                            Opnd::Lit(MirValX::Word64(_, 1u64)) => {
                                return Option::Some(FoldMatch::CopyOpnd(
                                    args[1usize].clone(),
                                    FoldRuleKind::MulOne64,
                                ));
                            }
                            Opnd::Lit(MirValX::Word64(_, 0u64)) => {
                                return Option::Some(FoldMatch::ConstLit(
                                    MirValX::Word64(W::W64, 0u64),
                                    Option::Some(FoldRuleKind::MulZero64),
                                ));
                            }
                            _ => {}
                        }
                    }
                    Bin::Shl => match rhs {
                        Opnd::Lit(MirValX::Word64(_, 0u64)) => {
                            return Option::Some(FoldMatch::CopyOpnd(
                                args[0usize].clone(),
                                FoldRuleKind::ShlZero64,
                            ));
                        }
                        _ => {}
                    },
                    Bin::Shr => match rhs {
                        Opnd::Lit(MirValX::Word64(_, 0u64)) => {
                            return Option::Some(FoldMatch::CopyOpnd(
                                args[0usize].clone(),
                                FoldRuleKind::ShrZero64,
                            ));
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }

            if cfg.strength_reduce_pow2 {
                match (*bin, *w) {
                    (Bin::Mul, W::W64) => {
                        match rhs {
                            Opnd::Lit(MirValX::Word64(_, k)) => {
                                if (*k).is_power_of_two() && *k > 1u64 {
                                    let shift = (*k).ilog2() as u64;
                                    let shl_op = MirOpX::Wrap(
                                        Bin::Shl,
                                        W::W64,
                                        PrimKey::ArithWrap(Bin::Shl, Sg::U, W::W64),
                                    );
                                    let new_args = Vec::from([
                                        args[0usize].clone(),
                                        Opnd::Lit(MirValX::Word64(W::W64, shift)),
                                    ]);
                                    return Option::Some(FoldMatch::RewriteInst(
                                        Inst::Op(shl_op, new_args),
                                        FoldRuleKind::MulPow2Shl64,
                                    ));
                                }
                            }
                            _ => {}
                        }
                        match lhs {
                            Opnd::Lit(MirValX::Word64(_, k)) => {
                                if (*k).is_power_of_two() && *k > 1u64 {
                                    let shift = (*k).ilog2() as u64;
                                    let shl_op = MirOpX::Wrap(
                                        Bin::Shl,
                                        W::W64,
                                        PrimKey::ArithWrap(Bin::Shl, Sg::U, W::W64),
                                    );
                                    let new_args = Vec::from([
                                        args[1usize].clone(),
                                        Opnd::Lit(MirValX::Word64(W::W64, shift)),
                                    ]);
                                    return Option::Some(FoldMatch::RewriteInst(
                                        Inst::Op(shl_op, new_args),
                                        FoldRuleKind::MulPow2Shl64,
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                    (Bin::Mul, W::W32) => {
                        match rhs {
                            Opnd::Lit(MirValX::Word64(_, k)) => {
                                let k32 = u32::truncate(*k);
                                if k32.is_power_of_two() && k32 > 1u32 {
                                    let shift = k32.ilog2() as u64;
                                    let shl_op = MirOpX::Wrap(
                                        Bin::Shl,
                                        W::W32,
                                        PrimKey::ArithWrap(Bin::Shl, Sg::U, W::W32),
                                    );
                                    let new_args = Vec::from([
                                        args[0usize].clone(),
                                        Opnd::Lit(MirValX::Word64(W::W32, shift)),
                                    ]);
                                    return Option::Some(FoldMatch::RewriteInst(
                                        Inst::Op(shl_op, new_args),
                                        FoldRuleKind::MulPow2Shl32,
                                    ));
                                }
                            }
                            _ => {}
                        }
                        match lhs {
                            Opnd::Lit(MirValX::Word64(_, k)) => {
                                let k32 = u32::truncate(*k);
                                if k32.is_power_of_two() && k32 > 1u32 {
                                    let shift = k32.ilog2() as u64;
                                    let shl_op = MirOpX::Wrap(
                                        Bin::Shl,
                                        W::W32,
                                        PrimKey::ArithWrap(Bin::Shl, Sg::U, W::W32),
                                    );
                                    let new_args = Vec::from([
                                        args[1usize].clone(),
                                        Opnd::Lit(MirValX::Word64(W::W32, shift)),
                                    ]);
                                    return Option::Some(FoldMatch::RewriteInst(
                                        Inst::Op(shl_op, new_args),
                                        FoldRuleKind::MulPow2Shl32,
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                    (Bin::Div, W::W64) => {
                        if !(*pk).is_signed() {
                            match rhs {
                                Opnd::Lit(MirValX::Word64(_, k)) => {
                                    if (*k).is_power_of_two() {
                                        let shift = (*k).ilog2() as u64;
                                        let shr_op = MirOpX::Wrap(
                                            Bin::Shr,
                                            W::W64,
                                            PrimKey::ArithWrap(Bin::Shr, Sg::U, W::W64),
                                        );
                                        let new_args = Vec::from([
                                            args[0usize].clone(),
                                            Opnd::Lit(MirValX::Word64(W::W64, shift)),
                                        ]);
                                        return Option::Some(FoldMatch::RewriteInst(
                                            Inst::Op(shr_op, new_args),
                                            FoldRuleKind::DivPow2Shr64,
                                        ));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    (Bin::Rem, W::W64) => {
                        if !(*pk).is_signed() {
                            match rhs {
                                Opnd::Lit(MirValX::Word64(_, k)) => {
                                    if (*k).is_power_of_two() {
                                        let rem_mask = (*k).wrapping_sub(1u64);
                                        let and_op = MirOpX::Wrap(
                                            Bin::And,
                                            W::W64,
                                            PrimKey::Bitwise(Bin::And, W::W64),
                                        );
                                        let new_args = Vec::from([
                                            args[0usize].clone(),
                                            Opnd::Lit(MirValX::Word64(W::W64, rem_mask)),
                                        ]);
                                        return Option::Some(FoldMatch::RewriteInst(
                                            Inst::Op(and_op, new_args),
                                            FoldRuleKind::RemPow2And64,
                                        ));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }

            Option::None
        }
        Inst::Op(MirOpX::Cmp(rel, sg, w), args) => {
            if !cfg.fold_constant_ops || args.len() != 2usize {
                return Option::None;
            }
            match (&args[0usize], &args[1usize]) {
                (
                    Opnd::Lit(MirValX::Word64(_, lv)),
                    Opnd::Lit(MirValX::Word64(_, rv)),
                ) => {
                    let b = eval_const_cmp(*rel, *sg, *w, *lv, *rv);
                    Option::Some(FoldMatch::ConstLit(MirValX::Bool(b), Option::None))
                }
                _ => Option::None,
            }
        }
        Inst::Op(MirOpX::Not(w), args) => {
            if !cfg.fold_constant_ops || args.len() != 1usize {
                return Option::None;
            }
            match &args[0usize] {
                Opnd::Lit(MirValX::Word64(_, v)) => {
                    let res = (!*v) & word_mask(*w);
                    Option::Some(FoldMatch::ConstLit(MirValX::Word64(*w, res), Option::None))
                }
                _ => Option::None,
            }
        }
        Inst::Op(MirOpX::BNot, args) => {
            if !cfg.fold_constant_ops || args.len() != 1usize {
                return Option::None;
            }
            match &args[0usize] {
                Opnd::Lit(MirValX::Bool(b)) => {
                    Option::Some(FoldMatch::ConstLit(MirValX::Bool(!*b), Option::None))
                }
                _ => Option::None,
            }
        }
        Inst::Op(MirOpX::Widen(sg, wf, wt), args) => {
            if !cfg.fold_constant_ops || args.len() != 1usize {
                return Option::None;
            }
            match &args[0usize] {
                Opnd::Lit(MirValX::Word64(_, v)) => {
                    let src_val = (*v) & word_mask(*wf);
                    let dst_val = match *sg {
                        Sg::U => src_val & word_mask(*wt),
                        Sg::S => sign_extend_word(src_val, *wf).cast_unsigned() & word_mask(*wt),
                    };
                    Option::Some(FoldMatch::ConstLit(MirValX::Word64(*wt, dst_val), Option::None))
                }
                _ => Option::None,
            }
        }
        Inst::Op(MirOpX::Trunc(_, wt), args) => {
            if !cfg.fold_constant_ops || args.len() != 1usize {
                return Option::None;
            }
            match &args[0usize] {
                Opnd::Lit(MirValX::Word64(_, v)) => {
                    Option::Some(FoldMatch::ConstLit(
                        MirValX::Word64(*wt, (*v) & word_mask(*wt)),
                        Option::None,
                    ))
                }
                _ => Option::None,
            }
        }
        Inst::Op(MirOpX::Select, args) => {
            if !cfg.fold_constant_ops || args.len() != 3usize {
                return Option::None;
            }
            match &args[0usize] {
                Opnd::Lit(MirValX::Bool(b)) => {
                    let chosen = if *b { &args[1usize] } else { &args[2usize] };
                    match chosen {
                        Opnd::Lit(v) => Option::Some(FoldMatch::ConstLit(v.clone(), Option::None)),
                        _ => Option::None,
                    }
                }
                _ => Option::None,
            }
        }
        _ => Option::None,
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Every pure `MirOp` is accepted by `mir_mir_check_pure_pair` against itself.
#[simp]
pub law mir_mir_pure_pair_refl(op: MirOp)
    requires mir_is_pure_b(op) == true
    ensures mir_mir_check_pure_pair(op, op) == true
    by crush([mir_mir_check_pure_pair]);

/// Every `MirOp` is accepted by `mir_mir_check_sync_pair` against itself.
#[simp]
pub law mir_mir_sync_pair_refl(op: MirOp)
    ensures mir_mir_check_sync_pair(op, op) == true
    by crush([mir_mir_check_sync_pair]);
