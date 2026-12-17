//! Rule-driven x86-64 instruction-selection pass `X64Isel` (`machine/x64/isel.tl`).
//!
//! Implements `impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, X64SelD<Wo, X>> for X64Isel` with
//! `type C = Sim<MirX64Sel<Wo, X>>`:
//! - Lowers MIR operations (`MirOpX`) to instruction-selected `X64SelOpX` while preserving block
//!   structure, numbered trap sites, and LIR register-class side tables (`MirRegTyX`);
//! - Handles x86-64 architectural constraints directly: two-address destructive ALU ops
//!   (`dst = dst op src`), guarded `cqo`/`cdq` + `idiv` & `div` (`rax:rdx`), variable shifts
//!   constrained to `rcx`/`cl`, 3-operand `lea [base + idx * scale + disp]` address folding,
//!   checked `add`/`sub`/`imul` + `jo`/`jb` trap fusion, and `#[ext_op]` lowering for `lzcnt`,
//!   `tzcnt`, `popcnt`, `bswap`, and SSE4.2 Castagnoli `crc32`;
//! - Emits inline `Rule` citations inside `SimWitness.walk` via `w.rule(pt, law_ref(..))` so
//!   `Sim<MirX64Sel>` certifies the entire pass in one O(n) pass.

use crate::mir::dialect::{MirD, MirOpX, MirValX};
use crate::x64::dialect::{X64SelD, X64SelOpX};
use crate::x64::rules::{X64RuleEntry, X64RuleKind, default_x64_rule_entries, x64_rule_law_ref};
use crate::x64::sym::MirX64Sel;
use derive::copy::derive;
use ir::dialect::{Bin, OpKey, Pt, Sg, Tree, W, tree_entries_sorted};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::SimWitness;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::reflect::LawRef;
use lang::result::Result;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::sim::check::Sim;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;

// ---- Instruction-Selection Configuration, Fixed-Register Hints & Match Results ----------------------

/// Tuning flags controlling optional x86-64 instruction-selection lowering and fusion patterns.
#[derive(Copy, Clone, Eq)]
pub struct X64IselConfig {
    /// Lower wrapping/checked binary ALU ops into two-address `dst = dst op src` forms.
    pub lower_two_addr: bool,
    /// Fuse checked `Chk(Add|Sub|Mul)` into `add`/`sub`/`imul` + `jb`/`jo` trap branches.
    pub fuse_checked_jo_jb: bool,
    /// Emit guarded `cqo`/`cdq` + `idiv` / zero-`rdx` + `div` sequences for `Div`/`Rem`.
    pub guard_cqo_idiv: bool,
    /// Constrain variable shift counts to `rcx`/`cl` (`ShiftCl`).
    pub constrain_shift_rcx: bool,
    /// Fold `base + idx * scale + disp` address trees into 3-operand `lea`.
    pub fold_lea_addressing: bool,
    /// Select `#[ext_op]` calls (`clz64`, `ctz64`, `popcnt64`, `bswap64`, `crc32c*`) to single x86-64 ops.
    pub select_ext_ops: bool,
}

impl Default for X64IselConfig {
    open(pub) fn default() -> (cfg: X64IselConfig)
        ensures cfg.lower_two_addr
            && cfg.fuse_checked_jo_jb
            && cfg.guard_cqo_idiv
            && cfg.constrain_shift_rcx
            && cfg.fold_lea_addressing
            && cfg.select_ext_ops
    {
        X64IselConfig {
            lower_two_addr: true,
            fuse_checked_jo_jb: true,
            guard_cqo_idiv: true,
            constrain_shift_rcx: true,
            fold_lea_addressing: true,
            select_ext_ops: true,
        }
    }
}

/// Architectural register-allocation constraint attached by x86-64 selection for `X64Ra`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum X64RegConstraint {
    /// Unconstrained general-purpose register (`lea`, `lzcnt`, `tzcnt`, `popcnt`).
    AnyGpr,
    /// Two-address destructive form: output register is tied to operand 0 (`add`, `sub`, `xor`, ..).
    TiedDstOp0,
    /// Shift count operand 1 must reside in `rcx` (`cl`), while output is tied to operand 0.
    ShiftCountRcx,
    /// Dividend/quotient/remainder fixed in `rax:rdx` (`cqo`/`idiv`, `div`, `mul`).
    FixedRaxRdx,
}

/// Result of matching one MIR instruction (or multi-op expression tree) against the x86-64 rule table.
#[derive(Copy, Clone, Eq)]
pub struct IselMatch {
    /// Selected `x64.sel` operation to emit.
    pub op: X64SelOpX,
    /// Optional `#[rule]` theorem handle to cite inline in `SimWitness::rule`.
    pub cited_rule: Option<LawRef>,
    /// Number of prior single-use MIR instructions absorbed by this fused selection (`0` for 1-to-1).
    pub absorbed_ops: u32,
    /// Architectural fixed-register / two-address constraint communicated to `X64Ra`.
    pub reg_constraint: X64RegConstraint,
}

impl IselMatch {
    /// Constructs a 1-to-1 passthrough or direct lowering with no rule citation.
    pub open(pub) fn direct(op: X64SelOpX, reg_constraint: X64RegConstraint) -> (m: IselMatch)
        ensures m.op == op
            && m.cited_rule.is_none()
            && m.absorbed_ops == 0u32
            && m.reg_constraint == reg_constraint
    {
        IselMatch {
            op,
            cited_rule: Option::None,
            absorbed_ops: 0u32,
            reg_constraint,
        }
    }

    /// Constructs a rule-justified selection carrying its `LawRef` citation, absorbed count, and constraint.
    pub open(pub) fn by_rule(
        op: X64SelOpX,
        rule_ref: LawRef,
        absorbed_ops: u32,
        reg_constraint: X64RegConstraint,
    ) -> (m: IselMatch)
        ensures m.op == op
            && m.cited_rule == Option::Some(rule_ref)
            && m.absorbed_ops == absorbed_ops
            && m.reg_constraint == reg_constraint
    {
        IselMatch {
            op,
            cited_rule: Option::Some(rule_ref),
            absorbed_ops,
            reg_constraint,
        }
    }
}

// ---- `X64Isel`: `Pass<MirD, X64SelD>` ---------------------------------------------------------------

/// Rule-driven x86-64 instruction-selection pass transforming `MirD` into `X64SelD` and emitting
/// inline `Rule` citations in `SimWitness` certified by `Sim<MirX64Sel>`.
pub struct X64Isel {
    /// Selection fusion and constraint flags.
    pub config: X64IselConfig,
    /// Priority-ordered rule table loaded from `machine::x64::rules`.
    pub rules: Vec<X64RuleEntry>,
}

impl Drop for X64Isel {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let X64Isel { config: _, rules } = self;
        let _ = rules;
    }
}

impl X64Isel {
    /// Creates an `X64Isel` pass with all default x86-64 selection rules enabled.
    pub fn new() -> (pass: X64Isel) with Alloc
        ensures pass.config == X64IselConfig::default()
    {
        X64Isel {
            config: X64IselConfig::default(),
            rules: default_x64_rule_entries(),
        }
    }

    /// Creates an `X64Isel` pass with an explicit `X64IselConfig`.
    pub fn with_config(config: X64IselConfig) -> (pass: X64Isel) with Alloc
        ensures pass.config == config
    {
        X64Isel {
            config,
            rules: default_x64_rule_entries(),
        }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, X64SelD<Wo, X>> for X64Isel {
    type C = Sim<MirX64Sel<Wo, X>>;

    /// Runs rule-driven x86-64 instruction selection over `f: &FunArena<MirD<Wo, X>>`, producing
    /// `FunArena<X64SelD<Wo, X>>` and its `SimWitness` with inline `Rule` citations.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<X64SelD<Wo, X>>, SimWitness), PassErr> with PassRow {
        let _ = ifaces;
        let mut out: FunArena<X64SelD<Wo, X>> = FunArena::new(f.arity, f.entry, f.spec.clone());
        let mut witness = SimWitness::identity(f);

        let site_entries = f.sites.as_slice();
        for si in 0usize..site_entries.len() {
            let _ = out.add_site(site_entries[si].0, site_entries[si].1);
        }

        let blk_entries = f.blocks.as_slice();
        for bi in 0usize..blk_entries.len() {
            let blk_id = blk_entries[bi].0;
            let blk = &blk_entries[bi].1;
            let sel_blk = select_block(self, blk_id, blk, &mut witness)?;
            let _ = out.insert_block(blk_id, sel_blk);
        }
        Result::Ok((out, witness))
    }
}

// ---- Selection Helpers (`jo`/`jb` Fusion, `cqo`/`idiv`, `rcx` Shifts, `#[ext_op]` Selection) --------

/// Selects a checked MIR `Chk(Add|Sub|Mul|Div|Rem, sg, w)` into `AddTrap`/`SubTrap`/`ImulTrap`
/// (`jo`/`jb` trap branches) or guarded `CqoIdiv` (`rax:rdx`) with the matching `#[rule]` citation.
pub fn fuse_checked_arith(bin: Bin, sg: Sg, w: W) -> (m: Option<IselMatch>)
    ensures match m {
        Option::Some(sel) => sel.absorbed_ops == 0u32,
        Option::None => true,
    }
{
    match (bin, sg, w) {
        (Bin::Add, Sg::U, W::W64) => Option::Some(IselMatch::by_rule(
            X64SelOpX::AddTrap(Sg::U, W::W64),
            x64_rule_law_ref(X64RuleKind::SelAdd64ChkJb),
            0u32,
            X64RegConstraint::TiedDstOp0,
        )),
        (Bin::Add, Sg::S, W::W64) => Option::Some(IselMatch::by_rule(
            X64SelOpX::AddTrap(Sg::S, W::W64),
            x64_rule_law_ref(X64RuleKind::SelAdd64ChkJo),
            0u32,
            X64RegConstraint::TiedDstOp0,
        )),
        (Bin::Sub, Sg::U, W::W64) => Option::Some(IselMatch::by_rule(
            X64SelOpX::SubTrap(Sg::U, W::W64),
            x64_rule_law_ref(X64RuleKind::SelSub64ChkJb),
            0u32,
            X64RegConstraint::TiedDstOp0,
        )),
        (Bin::Sub, Sg::S, W::W64) => Option::Some(IselMatch::by_rule(
            X64SelOpX::SubTrap(Sg::S, W::W64),
            x64_rule_law_ref(X64RuleKind::SelSub64ChkJo),
            0u32,
            X64RegConstraint::TiedDstOp0,
        )),
        (Bin::Add, _, _) => Option::Some(IselMatch::direct(
            X64SelOpX::AddTrap(sg, w),
            X64RegConstraint::TiedDstOp0,
        )),
        (Bin::Sub, _, _) => Option::Some(IselMatch::direct(
            X64SelOpX::SubTrap(sg, w),
            X64RegConstraint::TiedDstOp0,
        )),
        (Bin::Mul, _, _) => Option::Some(IselMatch::direct(
            X64SelOpX::ImulTrap(sg, w),
            match sg {
                Sg::S => X64RegConstraint::TiedDstOp0,
                Sg::U => X64RegConstraint::FixedRaxRdx,
            },
        )),
        (Bin::Div, Sg::S, W::W64) => Option::Some(IselMatch::by_rule(
            X64SelOpX::CqoIdiv(Sg::S, W::W64, false),
            x64_rule_law_ref(X64RuleKind::SelCqoIdivS64),
            0u32,
            X64RegConstraint::FixedRaxRdx,
        )),
        (Bin::Div, _, _) => Option::Some(IselMatch::direct(
            X64SelOpX::CqoIdiv(sg, w, false),
            X64RegConstraint::FixedRaxRdx,
        )),
        (Bin::Rem, _, _) => Option::Some(IselMatch::direct(
            X64SelOpX::CqoIdiv(sg, w, true),
            X64RegConstraint::FixedRaxRdx,
        )),
        _ => Option::None,
    }
}

/// Selects a variable shift (`Bin::Shl` or `Bin::Shr`) into `X64SelOpX::ShiftCl` constrained to `rcx`/`cl`.
pub fn select_shift_cl(bin: Bin, sg: Sg, w: W) -> (m: Option<IselMatch>)
    ensures match m {
        Option::Some(sel) => sel.reg_constraint == X64RegConstraint::ShiftCountRcx,
        Option::None => true,
    }
{
    match (bin, sg, w) {
        (Bin::Shl, _, W::W64) => Option::Some(IselMatch::by_rule(
            X64SelOpX::ShiftCl(Bin::Shl, sg, W::W64),
            x64_rule_law_ref(X64RuleKind::SelShiftClShl64),
            0u32,
            X64RegConstraint::ShiftCountRcx,
        )),
        (Bin::Shr, Sg::U, W::W64) => Option::Some(IselMatch::by_rule(
            X64SelOpX::ShiftCl(Bin::Shr, Sg::U, W::W64),
            x64_rule_law_ref(X64RuleKind::SelShiftClShr64),
            0u32,
            X64RegConstraint::ShiftCountRcx,
        )),
        (Bin::Shl, _, _) | (Bin::Shr, _, _) => Option::Some(IselMatch::direct(
            X64SelOpX::ShiftCl(bin, sg, w),
            X64RegConstraint::ShiftCountRcx,
        )),
        _ => Option::None,
    }
}

/// One registered `#[rule]` entry lowering a content-addressed `#[ext_op(def)]` `OpKey` (`hash(def)`)
/// to its x86-64 selection op and register constraint.
pub struct X64ExtOpRule {
    /// Content-addressed 64-bit `OpKey` (`hash(def)`) of the `#[ext_op(def)]` backing ghost fn.
    pub op_key: OpKey,
    /// Target x86-64 selection instruction emitted on match.
    pub sel_op: X64SelOpX,
    /// Optional compiled `#[rule] law` reference cited in `SimWitness` (`Option::None` for direct rules).
    pub rule_law: Option<LawRef>,
    /// Register-allocation constraint required by the instruction.
    pub constraint: X64RegConstraint,
}

/// Matches a Core/MIR `#[ext_op(def)]` content-addressed `OpKey` (`hash(def)`) against the active
/// `#[rule]` table (covering both `std` ops and userland `#[ext_op]` + `#[rule]` definitions).
pub fn select_ext_op(rules: &[X64ExtOpRule], key: OpKey) -> (m: Option<IselMatch>)
    ensures match m {
        Option::Some(sel) => sel.absorbed_ops == 0u32,
        Option::None => true,
    }
{
    let mut i: usize = 0usize;
    while i < rules.len()
        invariant i <= rules.len()
        decreases rules.len() - i
    {
        if rules[i].op_key.raw() == key.raw() {
            return match rules[i].rule_law {
                Option::Some(law_ref) => Option::Some(IselMatch::by_rule(
                    rules[i].sel_op.copy(),
                    law_ref,
                    0u32,
                    rules[i].constraint.copy(),
                )),
                Option::None => Option::Some(IselMatch::direct(
                    rules[i].sel_op.copy(),
                    rules[i].constraint.copy(),
                )),
            };
        }
        i += 1usize;
    }
    Option::None
}

/// Built-in content-addressed `#[ext_op]` -> x86-64 instruction selection rules matching `rules.tl`.
fn default_ext_op_rules() -> Vec<X64ExtOpRule> with Alloc {
    let mut rules: Vec<X64ExtOpRule> = Vec::with_capacity(12usize);
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0001u64),
        sel_op: X64SelOpX::Lzcnt(W::W64),
        rule_law: Option::Some(x64_rule_law_ref(X64RuleKind::SelLzcnt)),
        constraint: X64RegConstraint::AnyGpr,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0002u64),
        sel_op: X64SelOpX::Lzcnt(W::W32),
        rule_law: Option::None,
        constraint: X64RegConstraint::AnyGpr,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0005u64),
        sel_op: X64SelOpX::Tzcnt(W::W64),
        rule_law: Option::Some(x64_rule_law_ref(X64RuleKind::SelTzcnt)),
        constraint: X64RegConstraint::AnyGpr,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0006u64),
        sel_op: X64SelOpX::Tzcnt(W::W32),
        rule_law: Option::None,
        constraint: X64RegConstraint::AnyGpr,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0007u64),
        sel_op: X64SelOpX::Popcnt(W::W64),
        rule_law: Option::Some(x64_rule_law_ref(X64RuleKind::SelPopcnt)),
        constraint: X64RegConstraint::AnyGpr,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0008u64),
        sel_op: X64SelOpX::Popcnt(W::W32),
        rule_law: Option::None,
        constraint: X64RegConstraint::AnyGpr,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0009u64),
        sel_op: X64SelOpX::Bswap(W::W64),
        rule_law: Option::Some(x64_rule_law_ref(X64RuleKind::SelBswap)),
        constraint: X64RegConstraint::TiedDstOp0,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x000au64),
        sel_op: X64SelOpX::Bswap(W::W32),
        rule_law: Option::None,
        constraint: X64RegConstraint::TiedDstOp0,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0014u64),
        sel_op: X64SelOpX::Crc32c(W::W8),
        rule_law: Option::None,
        constraint: X64RegConstraint::TiedDstOp0,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0015u64),
        sel_op: X64SelOpX::Crc32c(W::W16),
        rule_law: Option::None,
        constraint: X64RegConstraint::TiedDstOp0,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0016u64),
        sel_op: X64SelOpX::Crc32c(W::W32),
        rule_law: Option::None,
        constraint: X64RegConstraint::TiedDstOp0,
    });
    rules.push(X64ExtOpRule {
        op_key: OpKey::from_raw(0x0017u64),
        sel_op: X64SelOpX::Crc32c(W::W64),
        rule_law: Option::Some(x64_rule_law_ref(X64RuleKind::SelCrc32cU64)),
        constraint: X64RegConstraint::TiedDstOp0,
    });
    rules
}

/// Converts a `MirD` operand to an `X64SelD` operand (both share `ValX = MirValX`).
fn lift_opnd_to_sel<Wo: Oracle, X: Exts>(opnd: &Opnd<MirD<Wo, X>>) -> Opnd<X64SelD<Wo, X>>
    with Alloc
{
    match opnd {
        Opnd::Param(k) => Opnd::Param(*k),
        Opnd::Res(k) => Opnd::Res(*k),
        Opnd::Lit(v) => Opnd::Lit(v.clone()),
    }
}

/// Converts a slice of `MirD` operands to `X64SelD` operands.
fn lift_opnds_to_sel<Wo: Oracle, X: Exts>(
    opnds: &[Opnd<MirD<Wo, X>>],
) -> Vec<Opnd<X64SelD<Wo, X>>> with Alloc {
    let mut out: Vec<Opnd<X64SelD<Wo, X>>> = Vec::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        out.push(lift_opnd_to_sel(&opnds[i]));
    }
    out
}

/// Converts a `MirD` control-flow edge to an `X64SelD` edge.
fn lift_edge_to_sel<Wo: Oracle, X: Exts>(edge: &Edge<MirD<Wo, X>>) -> Edge<X64SelD<Wo, X>>
    with Alloc
{
    Edge::new(edge.to, lift_opnds_to_sel(edge.args.as_slice()))
}

/// If `n` is a non-zero power of two (`2^k`), returns `Some(k)`.
fn exact_pow2_shift(n: u64) -> Option<u32> {
    if n == 0u64 || (n & (n - 1u64)) != 0u64 {
        return Option::None;
    }
    let mut v = n;
    let mut k: u32 = 0u32;
    while v > 1u64
        invariant k <= 64u32
        decreases v
    {
        v = v >> 1u32;
        k += 1u32;
    }
    Option::Some(k)
}

/// Finds the single-result defining instruction in `blk` before `limit_at` that produced `res_slot`.
fn find_def_inst_in_block<Wo: Oracle, X: Exts>(
    blk: &Block<MirD<Wo, X>>,
    limit_at: usize,
    res_slot: u32,
) -> Option<&Inst<MirD<Wo, X>>> {
    let mut cur_slot: u32 = 0u32;
    let bound = if limit_at < blk.body.len() { limit_at } else { blk.body.len() };
    for ai in 0usize..bound {
        let res_count = u32::truncate(blk.body[ai].1.len());
        if res_count == 1u32 && cur_slot == res_slot {
            return Option::Some(&blk.body[ai].0);
        }
        cur_slot = cur_slot.wrapping_add(res_count);
    }
    Option::None
}

/// Attempts to unpack `(base, idx, sh, disp)` for a 3-operand `lea` pattern rooted at `args`.
fn try_unpack_lea_args<Wo: Oracle, X: Exts>(
    blk: &Block<MirD<Wo, X>>,
    at: usize,
    args: &[Opnd<MirD<Wo, X>>],
) -> Option<(Vec<Opnd<X64SelD<Wo, X>>>, u32)> with Alloc {
    if args.len() != 2usize {
        return Option::None;
    }
    // Pattern 1: `(base + (idx << sh)) + disp` (`sh <= 3`), absorbing 2 ops.
    if let Opnd::Res(sum_r) = &args[0usize] {
        if let Option::Some(Inst::Op(MirOpX::Wrap(Bin::Add, W::W64, _), sum_args)) =
            find_def_inst_in_block(blk, at, *sum_r)
        {
            if sum_args.len() == 2usize {
                if let Opnd::Res(sh_r) = &sum_args[1usize] {
                    if let Option::Some(Inst::Op(MirOpX::Wrap(Bin::Shl, W::W64, _), sh_args)) =
                        find_def_inst_in_block(blk, at, *sh_r)
                    {
                        if sh_args.len() == 2usize {
                            if let Opnd::Lit(MirValX::Word64(_, sh)) = &sh_args[1usize] {
                                if *sh <= 3u64 {
                                    let mut fused: Vec<Opnd<X64SelD<Wo, X>>> =
                                        Vec::with_capacity(4usize);
                                    fused.push(lift_opnd_to_sel(&sum_args[0usize]));
                                    fused.push(lift_opnd_to_sel(&sh_args[0usize]));
                                    fused.push(lift_opnd_to_sel(&sh_args[1usize]));
                                    fused.push(lift_opnd_to_sel(&args[1usize]));
                                    return Option::Some((fused, 2u32));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // Pattern 2: `base + (idx << sh)` with `disp = 0` (`sh <= 3`), absorbing 1 op.
    if let Opnd::Res(sh_r) = &args[1usize] {
        if let Option::Some(Inst::Op(MirOpX::Wrap(Bin::Shl, W::W64, _), sh_args)) =
            find_def_inst_in_block(blk, at, *sh_r)
        {
            if sh_args.len() == 2usize {
                if let Opnd::Lit(MirValX::Word64(_, sh)) = &sh_args[1usize] {
                    if *sh <= 3u64 {
                        let mut fused: Vec<Opnd<X64SelD<Wo, X>>> = Vec::with_capacity(4usize);
                        fused.push(lift_opnd_to_sel(&args[0usize]));
                        fused.push(lift_opnd_to_sel(&sh_args[0usize]));
                        fused.push(lift_opnd_to_sel(&sh_args[1usize]));
                        fused.push(Opnd::Lit(MirValX::Word64(W::W64, 0u64)));
                        return Option::Some((fused, 1u32));
                    }
                }
            }
        }
    }
    Option::None
}

/// Matches intra-block x86-64 instruction-selection patterns rooted at instruction `at` of `blk`.
fn match_block_pattern<Wo: Oracle, X: Exts>(
    isel: &X64Isel,
    blk: &Block<MirD<Wo, X>>,
    at: usize,
    inst: &Inst<MirD<Wo, X>>,
) -> Option<IselMatch> with Alloc {
    let (op, args) = match inst {
        Inst::Op(op, args) => (*op, args.as_slice()),
        _ => return Option::None,
    };

    // 1. Checked arithmetic fusion (`Chk(Add|Sub|Mul)` -> `jo`/`jb`, `Chk(Div|Rem)` -> guarded `cqo`/`idiv`).
    if let MirOpX::Chk(bin, sg, w) = op {
        let allow = match bin {
            Bin::Add | Bin::Sub | Bin::Mul => isel.config.fuse_checked_jo_jb,
            Bin::Div | Bin::Rem => isel.config.guard_cqo_idiv,
            _ => false,
        };
        if allow {
            if let Option::Some(m) = fuse_checked_arith(bin, sg, w) {
                return Option::Some(m);
            }
        }
    }

    // 2. Content-addressed `#[ext_op]` lowering (`lzcnt`, `tzcnt`, `popcnt`, `bswap`, `crc32`).
    if isel.config.select_ext_ops {
        if let MirOpX::Ext(key) = op {
            let ext_rules = default_ext_op_rules();
            if let Option::Some(m) = select_ext_op(ext_rules.as_slice(), key) {
                return Option::Some(m);
            }
        }
    }

    // 3. 3-operand `lea [base + idx * (1 << scale) + disp]` address folding (`scale <= 3`).
    if isel.config.fold_lea_addressing && args.len() == 2usize {
        let is_addr_add = match op {
            MirOpX::PtrAdd(_) | MirOpX::Wrap(Bin::Add, W::W64, _) => true,
            _ => false,
        };
        if is_addr_add {
            if let Option::Some((_, absorbed)) = try_unpack_lea_args(blk, at, args) {
                return Option::Some(IselMatch::by_rule(
                    X64SelOpX::LeaAddr,
                    x64_rule_law_ref(X64RuleKind::SelLeaScaledAdd64),
                    absorbed,
                    X64RegConstraint::AnyGpr,
                ));
            }
        }
    }

    // 4. Power-of-two strength reduction (`mul` -> `shl`, `udiv` -> `shr`, `urem` -> `and`).
    if args.len() == 2usize {
        if let MirOpX::Wrap(bin, W::W64, pk) = op {
            if let Opnd::Lit(MirValX::Word64(W::W64, c)) = &args[1usize] {
                if exact_pow2_shift(*c).is_some() {
                    if bin == Bin::Mul {
                        return Option::Some(IselMatch::by_rule(
                            X64SelOpX::Mir(MirOpX::Wrap(Bin::Shl, W::W64, pk)),
                            x64_rule_law_ref(X64RuleKind::SelMulPow2Shl64),
                            0u32,
                            X64RegConstraint::TiedDstOp0,
                        ));
                    } else if bin == Bin::Div && !pk.is_signed() {
                        return Option::Some(IselMatch::by_rule(
                            X64SelOpX::Mir(MirOpX::Wrap(Bin::Shr, W::W64, pk)),
                            x64_rule_law_ref(X64RuleKind::SelUdivPow2Shr64),
                            0u32,
                            X64RegConstraint::TiedDstOp0,
                        ));
                    } else if bin == Bin::Rem && !pk.is_signed() {
                        return Option::Some(IselMatch::by_rule(
                            X64SelOpX::Mir(MirOpX::Wrap(Bin::And, W::W64, pk)),
                            x64_rule_law_ref(X64RuleKind::SelUremPow2And64),
                            0u32,
                            X64RegConstraint::TiedDstOp0,
                        ));
                    }
                }
            }
        }
    }

    // 5. Self-XOR zeroing idiom (`xor r, r` -> `0`).
    if args.len() == 2usize {
        if let MirOpX::Wrap(Bin::Xor, W::W64, _) = op {
            let same_slot = match (&args[0usize], &args[1usize]) {
                (Opnd::Param(a), Opnd::Param(b)) => *a == *b,
                (Opnd::Res(a), Opnd::Res(b)) => *a == *b,
                _ => false,
            };
            if same_slot {
                return Option::Some(IselMatch::by_rule(
                    X64SelOpX::TwoAddrAlu(Bin::Xor, W::W64),
                    x64_rule_law_ref(X64RuleKind::SelXorSelfZero64),
                    0u32,
                    X64RegConstraint::TiedDstOp0,
                ));
            }
        }
    }

    // 6. Variable-count shifts constrained to `rcx`/`cl`.
    if isel.config.constrain_shift_rcx && args.len() == 2usize {
        if let MirOpX::Wrap(bin, w, pk) = op {
            if (bin == Bin::Shl || bin == Bin::Shr) && (w == W::W64 || w == W::W32) {
                let is_lit_cnt = match &args[1usize] {
                    Opnd::Lit(_) => true,
                    _ => false,
                };
                if !is_lit_cnt {
                    let sg = if pk.is_signed() { Sg::S } else { Sg::U };
                    if let Option::Some(m) = select_shift_cl(bin, sg, w) {
                        return Option::Some(m);
                    }
                }
            }
        }
    }

    // 7. Wrapping division/remainder lowered to guarded `cqo`/`cdq` + `idiv`/`div` (`rax:rdx`).
    if isel.config.guard_cqo_idiv && args.len() == 2usize {
        if let MirOpX::Wrap(bin, w, pk) = op {
            if (bin == Bin::Div || bin == Bin::Rem) && (w == W::W64 || w == W::W32) {
                let sg = if pk.is_signed() { Sg::S } else { Sg::U };
                if let Option::Some(m) = fuse_checked_arith(bin, sg, w) {
                    return Option::Some(m);
                }
            }
        }
    }

    // 8. Two-address destructive ALU lowering (`dst = dst op src`).
    if isel.config.lower_two_addr && args.len() == 2usize {
        if let MirOpX::Wrap(bin, w, _) = op {
            if w == W::W64 || w == W::W32 {
                let is_two_addr = bin == Bin::Add
                    || bin == Bin::Sub
                    || bin == Bin::Mul
                    || bin == Bin::And
                    || bin == Bin::Or
                    || bin == Bin::Xor;
                if is_two_addr {
                    if bin == Bin::Add && w == W::W64 {
                        return Option::Some(IselMatch::by_rule(
                            X64SelOpX::TwoAddrAlu(Bin::Add, W::W64),
                            x64_rule_law_ref(X64RuleKind::SelTwoAddrAdd64),
                            0u32,
                            X64RegConstraint::TiedDstOp0,
                        ));
                    } else if bin == Bin::Mul && w == W::W64 {
                        return Option::Some(IselMatch::by_rule(
                            X64SelOpX::TwoAddrAlu(Bin::Mul, W::W64),
                            x64_rule_law_ref(X64RuleKind::SelTwoAddrMul64),
                            0u32,
                            X64RegConstraint::TiedDstOp0,
                        ));
                    } else {
                        return Option::Some(IselMatch::direct(
                            X64SelOpX::TwoAddrAlu(bin, w),
                            X64RegConstraint::TiedDstOp0,
                        ));
                    }
                }
            }
        }
    }

    Option::None
}

/// Lowers one MIR basic block `blk` at block ID `blk_id` into an `X64SelD` block while appending
/// inline `Rule` citations to `witness`.
pub fn select_block<Wo: Oracle, X: Exts>(
    isel: &X64Isel,
    blk_id: u32,
    blk: &Block<MirD<Wo, X>>,
    witness: &mut SimWitness,
) -> (out: Result<Block<X64SelD<Wo, X>>, PassErr>) with PassRow
    ensures match out {
        Result::Ok(b) => b.params.len() == blk.params.len(),
        Result::Err(_) => true,
    }
{
    let params = blk.params.clone();
    let mut body: Vec<(Inst<X64SelD<Wo, X>>, Vec<crate::mir::dialect::MirRegTyX>)> =
        Vec::with_capacity(blk.body.len());

    for ai in 0usize..blk.body.len() {
        let pt = Pt::new(blk_id, u32::truncate(ai));
        let inst = &blk.body[ai].0;
        let res_tys = blk.body[ai].1.clone();
        let sel_inst = match inst {
            Inst::Op(op, args) => match match_block_pattern(isel, blk, ai, inst) {
                Option::Some(m) => {
                    emit_rule_citation(witness, pt, m);
                    let sel_args = match m.op {
                        X64SelOpX::LeaAddr => match try_unpack_lea_args(blk, ai, args.as_slice()) {
                            Option::Some((fused, _)) => fused,
                            Option::None => lift_opnds_to_sel(args.as_slice()),
                        },
                        X64SelOpX::Mir(MirOpX::Wrap(Bin::Shl, W::W64, _))
                        | X64SelOpX::Mir(MirOpX::Wrap(Bin::Shr, W::W64, _)) => {
                            if args.len() == 2usize {
                                match &args[1usize] {
                                    Opnd::Lit(MirValX::Word64(W::W64, c)) => {
                                        match exact_pow2_shift(*c) {
                                            Option::Some(k) => {
                                                let mut rw: Vec<Opnd<X64SelD<Wo, X>>> =
                                                    Vec::with_capacity(2usize);
                                                rw.push(lift_opnd_to_sel(&args[0usize]));
                                                rw.push(Opnd::Lit(MirValX::Word64(
                                                    W::W64,
                                                    k as u64,
                                                )));
                                                rw
                                            }
                                            Option::None => lift_opnds_to_sel(args.as_slice()),
                                        }
                                    }
                                    _ => lift_opnds_to_sel(args.as_slice()),
                                }
                            } else {
                                lift_opnds_to_sel(args.as_slice())
                            }
                        }
                        X64SelOpX::Mir(MirOpX::Wrap(Bin::And, W::W64, _)) => {
                            if args.len() == 2usize {
                                match &args[1usize] {
                                    Opnd::Lit(MirValX::Word64(W::W64, c)) => {
                                        if *c > 0u64 && (*c & (*c - 1u64)) == 0u64 {
                                            let mut rw: Vec<Opnd<X64SelD<Wo, X>>> =
                                                Vec::with_capacity(2usize);
                                            rw.push(lift_opnd_to_sel(&args[0usize]));
                                            rw.push(Opnd::Lit(MirValX::Word64(
                                                W::W64,
                                                *c - 1u64,
                                            )));
                                            rw
                                        } else {
                                            lift_opnds_to_sel(args.as_slice())
                                        }
                                    }
                                    _ => lift_opnds_to_sel(args.as_slice()),
                                }
                            } else {
                                lift_opnds_to_sel(args.as_slice())
                            }
                        }
                        _ => lift_opnds_to_sel(args.as_slice()),
                    };
                    Inst::Op(m.op, sel_args)
                }
                Option::None => {
                    Inst::Op(lower_mir_op_fallback(*op), lift_opnds_to_sel(args.as_slice()))
                }
            },
            Inst::Call(callee, args) => Inst::Call(*callee, lift_opnds_to_sel(args.as_slice())),
            Inst::CallInd(tgt, args) => {
                Inst::CallInd(lift_opnd_to_sel(tgt), lift_opnds_to_sel(args.as_slice()))
            }
        };
        body.push((sel_inst, res_tys));
    }

    let term = match &blk.term {
        Term::Jump(edge) => Term::Jump(lift_edge_to_sel(edge)),
        Term::Branch(cond, t_edge, f_edge) => Term::Branch(
            lift_opnd_to_sel(cond),
            lift_edge_to_sel(t_edge),
            lift_edge_to_sel(f_edge),
        ),
        Term::Switch(scrut, cases, def_edge) => {
            let case_entries = cases.as_slice();
            let mut out_cases: Vec<(u64, Edge<X64SelD<Wo, X>>)> =
                Vec::with_capacity(case_entries.len());
            for ci in 0usize..case_entries.len() {
                out_cases.push((case_entries[ci].0, lift_edge_to_sel(&case_entries[ci].1)));
            }
            Term::Switch(
                lift_opnd_to_sel(scrut),
                Tree::from_sorted(out_cases),
                lift_edge_to_sel(def_edge),
            )
        }
        Term::TailCall(callee, args) => Term::TailCall(*callee, lift_opnds_to_sel(args.as_slice())),
        Term::Return(args) => Term::Return(lift_opnds_to_sel(args.as_slice())),
        Term::Trap(tc) => Term::Trap(*tc),
    };

    Result::Ok(Block::new(params, body, term))
}

/// Attempts multi-instruction pattern selection (`lea` scaled addressing, power-of-two strength
/// reduction, two-address ALU lowering, `cqo`/`idiv`, `rcx` shifts) rooted at instruction `pt`.
pub fn match_sel_pattern<Wo: Oracle, X: Exts>(
    isel: &X64Isel,
    f: &FunArena<MirD<Wo, X>>,
    pt: Pt,
    inst: &Inst<MirD<Wo, X>>,
) -> (m: Option<IselMatch>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    match f.block(pt.blk) {
        Option::Some(blk) => match_block_pattern(isel, blk, pt.at as usize, inst),
        Option::None => Option::None,
    }
}

/// Attaches a matched `IselMatch`'s rule citation (if any) at target program point `pt` in `w`.
pub fn emit_rule_citation(w: &mut SimWitness, pt: Pt, m: IselMatch) with Alloc
    ensures w.walk_len() == old(w).walk_len()
{
    match m.cited_rule {
        Option::Some(rule_ref) => w.rule(pt, rule_ref),
        Option::None => {}
    }
}

/// Wraps a MIR op directly into `X64SelOpX::Mir(op)` when no specialized x86-64 pattern fires.
pub open(pub) fn lower_mir_op_fallback(op: MirOpX) -> (sel: X64SelOpX)
    ensures sel == X64SelOpX::Mir(op)
{
    X64SelOpX::Mir(op)
}
