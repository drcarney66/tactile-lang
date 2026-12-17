//! Rule-driven AArch64 (A64) instruction-selection pass `A64Isel` (`machine/a64/isel.tl`).
//!
//! Implements `impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, A64SelD<Wo, X>> for A64Isel` with
//! `type C = Sim<MirSel<Wo, X>>`:
//! - Lowers MIR operations (`MirOpX`) to instruction-selected `A64SelOpX` while preserving block
//!   structure, numbered trap sites, and LIR register-class side tables (`MirRegTyX`);
//! - Matches algebraic and machine-idiom selection rules (`madd`/`msub`, inverted logic
//!   `bic`/`orn`/`eon`, addressing mode folding `[base, #off]` / `[base, idx, lsl #sh]`,
//!   checked `adds`/`subs` + `b.cs`/`b.cc`/`b.vs` fusion, and `#[ext_op]` lowering for `clz`,
//!   `rbit`, `crc32`, `crc32c`);
//! - Emits inline `Rule` citations inside `SimWitness.walk` via `w.rule(pt, law_ref(..))` so
//!   `Sim<MirSel>` certifies the entire pass in one O(n) pass with zero per-pass simulation proofs.

use crate::a64::dialect::{A64SelD, A64SelOpX};
use crate::a64::rules::{A64RuleEntry, A64RuleKind, a64_rule_law_ref, default_a64_rule_entries};
use crate::a64::sym::MirSel;
use crate::mir::dialect::{MirD, MirOpX, MirValX};
use derive::copy::derive;
use ir::dialect::{Bin, OpKey, Pt, Sg, Tree, W, tree_entries_sorted};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::SimWitness;
use lang::bool::bool;
use lang::cmp::Eq;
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
use std::default::Default;

// ---- Instruction-Selection Configuration & Match Results --------------------------------------------

/// Tuning flags controlling optional A64 instruction-selection fusion patterns.
#[derive(Copy, Clone, Eq)]
pub struct A64IselConfig {
    /// Fuse `add(ra, mul(rn, rm))` and `sub(ra, mul(rn, rm))` into `madd`/`msub`.
    pub fuse_madd_msub: bool,
    /// Fuse inverted second operands into `bic`, `orn`, and `eon`.
    pub fuse_inverted_logic: bool,
    /// Fold checked `Chk(Add)`/`Chk(Sub)` into flag-setting `adds`/`subs` + `b.cond`.
    pub fuse_checked_adds_subs: bool,
    /// Fold pointer/offset arithmetic into `[base, #off]` and `[base, idx, lsl #sh]`.
    pub fold_address_modes: bool,
    /// Select `#[ext_op]` calls (`clz64`, `rbit64`, `crc32*`, `crc32c*`) to single A64 ops.
    pub select_ext_ops: bool,
}

impl Default for A64IselConfig {
    open(pub) fn default() -> (cfg: A64IselConfig)
        ensures cfg.fuse_madd_msub
            && cfg.fuse_inverted_logic
            && cfg.fuse_checked_adds_subs
            && cfg.fold_address_modes
            && cfg.select_ext_ops
    {
        A64IselConfig {
            fuse_madd_msub: true,
            fuse_inverted_logic: true,
            fuse_checked_adds_subs: true,
            fold_address_modes: true,
            select_ext_ops: true,
        }
    }
}

/// Result of matching one MIR instruction (or multi-op expression tree) against the A64 rule table.
#[derive(Copy, Clone, Eq)]
pub struct IselMatch {
    /// Selected `a64.sel` operation to emit.
    pub op: A64SelOpX,
    /// Optional `#[rule]` theorem handle to cite inline in `SimWitness::rule`.
    pub cited_rule: Option<LawRef>,
    /// Number of prior single-use MIR instructions absorbed by this fused selection (`0` for 1-to-1).
    pub absorbed_ops: u32,
}

impl IselMatch {
    /// Constructs a 1-to-1 passthrough or direct lowering with no rule citation.
    pub open(pub) fn direct(op: A64SelOpX) -> (m: IselMatch)
        ensures m.op == op && m.cited_rule.is_none() && m.absorbed_ops == 0u32
    {
        IselMatch {
            op,
            cited_rule: Option::None,
            absorbed_ops: 0u32,
        }
    }

    /// Constructs a rule-justified selection carrying its `LawRef` citation and absorbed count.
    pub open(pub) fn by_rule(op: A64SelOpX, rule_ref: LawRef, absorbed_ops: u32) -> (m: IselMatch)
        ensures m.op == op && m.cited_rule == Option::Some(rule_ref) && m.absorbed_ops == absorbed_ops
    {
        IselMatch {
            op,
            cited_rule: Option::Some(rule_ref),
            absorbed_ops,
        }
    }
}

// ---- `A64Isel`: `Pass<MirD, A64SelD>` ---------------------------------------------------------------

/// Rule-driven AArch64 instruction-selection pass transforming `MirD` into `A64SelD` and emitting
/// inline `Rule` citations in `SimWitness` certified by `Sim<MirSel>`.
pub struct A64Isel {
    /// Selection fusion flags.
    pub config: A64IselConfig,
    /// Priority-ordered rule table loaded from `machine::a64::rules`.
    pub rules: Vec<A64RuleEntry>,
}

impl Drop for A64Isel {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let A64Isel { config: _, rules } = self;
        let _ = rules;
    }
}

impl A64Isel {
    /// Creates an `A64Isel` pass with all default A64 selection rules enabled.
    pub fn new() -> (pass: A64Isel) with Alloc
        ensures pass.config == A64IselConfig::default()
    {
        A64Isel {
            config: A64IselConfig::default(),
            rules: default_a64_rule_entries(),
        }
    }

    /// Creates an `A64Isel` pass with an explicit `A64IselConfig`.
    pub fn with_config(config: A64IselConfig) -> (pass: A64Isel) with Alloc
        ensures pass.config == config
    {
        A64Isel {
            config,
            rules: default_a64_rule_entries(),
        }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, A64SelD<Wo, X>> for A64Isel {
    type C = Sim<MirSel<Wo, X>>;

    /// Runs rule-driven instruction selection over `f: &FunArena<MirD<Wo, X>>`, producing
    /// `FunArena<A64SelD<Wo, X>>` and its `SimWitness` with inline `Rule` citations.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<A64SelD<Wo, X>>, SimWitness), PassErr> with PassRow {
        let _ = ifaces;
        let mut out: FunArena<A64SelD<Wo, X>> = FunArena::new(f.arity, f.entry, f.spec.clone());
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

// ---- Selection Helpers (`adds`/`subs` Fusion, `#[ext_op]` Selection, Block Lowering) ----------------

/// Selects a checked MIR `Chk(Add|Sub, sg, w)` into A64 `AddsTrap` / `SubsTrap` with the
/// matching `#[rule]` citation (`a64_adds_*` / `a64_subs_*`).
pub fn fuse_checked_arith(bin: Bin, sg: Sg, w: W) -> (m: Option<IselMatch>)
    ensures match m {
        Option::Some(sel) => sel.absorbed_ops == 0u32,
        Option::None => true,
    }
{
    match (bin, sg, w) {
        (Bin::Add, Sg::U, W::W64) => Option::Some(IselMatch::by_rule(
            A64SelOpX::AddsTrap(Sg::U, W::W64),
            a64_rule_law_ref(A64RuleKind::SelAdds64ChkU),
            0u32,
        )),
        (Bin::Add, Sg::S, W::W64) => Option::Some(IselMatch::by_rule(
            A64SelOpX::AddsTrap(Sg::S, W::W64),
            a64_rule_law_ref(A64RuleKind::SelAdds64ChkS),
            0u32,
        )),
        (Bin::Sub, Sg::U, W::W64) => Option::Some(IselMatch::by_rule(
            A64SelOpX::SubsTrap(Sg::U, W::W64),
            a64_rule_law_ref(A64RuleKind::SelSubs64ChkU),
            0u32,
        )),
        (Bin::Sub, Sg::S, W::W64) => Option::Some(IselMatch::by_rule(
            A64SelOpX::SubsTrap(Sg::S, W::W64),
            a64_rule_law_ref(A64RuleKind::SelSubs64ChkS),
            0u32,
        )),
        (Bin::Add, _, _) => Option::Some(IselMatch::direct(A64SelOpX::AddsTrap(sg, w))),
        (Bin::Sub, _, _) => Option::Some(IselMatch::direct(A64SelOpX::SubsTrap(sg, w))),
        _ => Option::None,
    }
}

/// One registered `#[rule]` entry lowering a content-addressed `#[ext_op(def)]` `OpKey` (`hash(def)`)
/// to its single-word A64 selection op (userland `examples/clz64.tl`).
pub struct A64ExtOpRule {
    /// Content-addressed 64-bit `OpKey` (`hash(def)`) of the `#[ext_op(def)]` backing ghost fn.
    pub op_key: OpKey,
    /// Target A64 selection instruction emitted on match.
    pub sel_op: A64SelOpX,
    /// Optional compiled `#[rule] law` reference cited in `SimWitness` (`Option::None` for direct rules).
    pub rule_law: Option<LawRef>,
}

/// Matches a Core/MIR `#[ext_op(def)]` content-addressed `OpKey` (`hash(def)`) against the active
/// `#[rule]` table (covering both `std` ops and userland `#[ext_op]` + `#[rule]` such as `clz64`).
pub fn select_ext_op(rules: &[A64ExtOpRule], key: OpKey) -> (m: Option<IselMatch>)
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
                )),
                Option::None => Option::Some(IselMatch::direct(rules[i].sel_op.copy())),
            };
        }
        i += 1usize;
    }
    Option::None
}

/// Built-in content-addressed `#[ext_op]` -> A64 instruction selection rules matching `rules.tl`.
fn default_ext_op_rules() -> Vec<A64ExtOpRule> with Alloc {
    let mut rules: Vec<A64ExtOpRule> = Vec::with_capacity(12usize);
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0001u64),
        sel_op: A64SelOpX::Clz(W::W64),
        rule_law: Option::Some(a64_rule_law_ref(A64RuleKind::SelClz)),
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0002u64),
        sel_op: A64SelOpX::Clz(W::W32),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0003u64),
        sel_op: A64SelOpX::Rbit(W::W64),
        rule_law: Option::Some(a64_rule_law_ref(A64RuleKind::SelRbit)),
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0004u64),
        sel_op: A64SelOpX::Rbit(W::W32),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0010u64),
        sel_op: A64SelOpX::Crc32(W::W8),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0011u64),
        sel_op: A64SelOpX::Crc32(W::W16),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0012u64),
        sel_op: A64SelOpX::Crc32(W::W32),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0013u64),
        sel_op: A64SelOpX::Crc32(W::W64),
        rule_law: Option::Some(a64_rule_law_ref(A64RuleKind::SelCrc32U64)),
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0014u64),
        sel_op: A64SelOpX::Crc32c(W::W8),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0015u64),
        sel_op: A64SelOpX::Crc32c(W::W16),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0016u64),
        sel_op: A64SelOpX::Crc32c(W::W32),
        rule_law: Option::None,
    });
    rules.push(A64ExtOpRule {
        op_key: OpKey::from_raw(0x0017u64),
        sel_op: A64SelOpX::Crc32c(W::W64),
        rule_law: Option::Some(a64_rule_law_ref(A64RuleKind::SelCrc32cU64)),
    });
    rules
}

/// Converts a `MirD` operand to an `A64SelD` operand (both share `ValX = MirValX`).
fn lift_opnd_to_sel<Wo: Oracle, X: Exts>(opnd: &Opnd<MirD<Wo, X>>) -> Opnd<A64SelD<Wo, X>>
    with Alloc
{
    match opnd {
        Opnd::Param(k) => Opnd::Param(*k),
        Opnd::Res(k) => Opnd::Res(*k),
        Opnd::Lit(v) => Opnd::Lit(v.clone()),
    }
}

/// Converts a slice of `MirD` operands to `A64SelD` operands.
fn lift_opnds_to_sel<Wo: Oracle, X: Exts>(
    opnds: &[Opnd<MirD<Wo, X>>],
) -> Vec<Opnd<A64SelD<Wo, X>>> with Alloc {
    let mut out: Vec<Opnd<A64SelD<Wo, X>>> = Vec::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        out.push(lift_opnd_to_sel(&opnds[i]));
    }
    out
}

/// Converts a `MirD` control-flow edge to an `A64SelD` edge.
fn lift_edge_to_sel<Wo: Oracle, X: Exts>(edge: &Edge<MirD<Wo, X>>) -> Edge<A64SelD<Wo, X>>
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

/// Matches intra-block A64 instruction-selection patterns rooted at instruction `at` of `blk`.
fn match_block_pattern<Wo: Oracle, X: Exts>(
    isel: &A64Isel,
    blk: &Block<MirD<Wo, X>>,
    at: usize,
    inst: &Inst<MirD<Wo, X>>,
) -> Option<IselMatch> with Alloc {
    let (op, args) = match inst {
        Inst::Op(op, args) => (*op, args.as_slice()),
        _ => return Option::None,
    };

    // 1. Checked arithmetic fusion (`Chk(Add|Sub)` -> `AddsTrap`/`SubsTrap`).
    if isel.config.fuse_checked_adds_subs {
        if let MirOpX::Chk(bin, sg, w) = op {
            if let Option::Some(m) = fuse_checked_arith(bin, sg, w) {
                return Option::Some(m);
            }
        }
    }

    // 2. Content-addressed `#[ext_op]` lowering (`clz`, `rbit`, `crc32*`, `crc32c*`).
    if isel.config.select_ext_ops {
        if let MirOpX::Ext(key) = op {
            let ext_rules = default_ext_op_rules();
            if let Option::Some(m) = select_ext_op(ext_rules.as_slice(), key) {
                return Option::Some(m);
            }
        }
    }

    // 3. Fused `madd`/`msub`: `add(ra, mul(rn, rm))` or `sub(ra, mul(rn, rm))`.
    if isel.config.fuse_madd_msub && args.len() == 2usize {
        if let MirOpX::Wrap(bin, w, _) = op {
            let is_32_or_64 = w == W::W64 || w == W::W32;
            if is_32_or_64 && (bin == Bin::Add || bin == Bin::Sub) {
                let prod_slot = match &args[1usize] {
                    Opnd::Res(r) => Option::Some(*r),
                    _ => if bin == Bin::Add {
                        match &args[0usize] {
                            Opnd::Res(r) => Option::Some(*r),
                            _ => Option::None,
                        }
                    } else {
                        Option::None
                    },
                };
                if let Option::Some(r) = prod_slot {
                    if let Option::Some(Inst::Op(MirOpX::Wrap(Bin::Mul, mw, _), m_args)) =
                        find_def_inst_in_block(blk, at, r)
                    {
                        if *mw == w && m_args.len() == 2usize {
                            if bin == Bin::Add {
                                return Option::Some(if w == W::W64 {
                                    IselMatch::by_rule(
                                        A64SelOpX::Madd(w),
                                        a64_rule_law_ref(A64RuleKind::SelMadd64),
                                        1u32,
                                    )
                                } else {
                                    IselMatch {
                                        op: A64SelOpX::Madd(w),
                                        cited_rule: Option::None,
                                        absorbed_ops: 1u32,
                                    }
                                });
                            } else {
                                return Option::Some(if w == W::W64 {
                                    IselMatch::by_rule(
                                        A64SelOpX::Msub(w),
                                        a64_rule_law_ref(A64RuleKind::SelMsub64),
                                        1u32,
                                    )
                                } else {
                                    IselMatch {
                                        op: A64SelOpX::Msub(w),
                                        cited_rule: Option::None,
                                        absorbed_ops: 1u32,
                                    }
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. Inverted bitwise logic (`bic`, `orn`, `eon`): `op(x, Not(y))`.
    if isel.config.fuse_inverted_logic && args.len() == 2usize {
        if let MirOpX::Wrap(bin, w, _) = op {
            let is_logic = bin == Bin::And || bin == Bin::Or || bin == Bin::Xor;
            if is_logic && (w == W::W64 || w == W::W32) {
                if let Opnd::Res(r) = &args[1usize] {
                    if let Option::Some(Inst::Op(MirOpX::Not(nw), n_args)) =
                        find_def_inst_in_block(blk, at, *r)
                    {
                        if *nw == w && n_args.len() == 1usize {
                            let (sel_op, kind) = match bin {
                                Bin::And => (A64SelOpX::Bic(w), A64RuleKind::SelBic64),
                                Bin::Or => (A64SelOpX::Orn(w), A64RuleKind::SelOrn64),
                                _ => (A64SelOpX::Eon(w), A64RuleKind::SelEon64),
                            };
                            return Option::Some(if w == W::W64 {
                                IselMatch::by_rule(sel_op, a64_rule_law_ref(kind), 1u32)
                            } else {
                                IselMatch {
                                    op: sel_op,
                                    cited_rule: Option::None,
                                    absorbed_ops: 1u32,
                                }
                            });
                        }
                    }
                }
            }
        }
    }

    // 5. Addressing-mode folding (`PtrAdd` with immediate offset or scaled index).
    if isel.config.fold_address_modes && args.len() == 2usize {
        if let MirOpX::PtrAdd(_) = op {
            match &args[1usize] {
                Opnd::Lit(MirValX::Word64(_, _)) => {
                    return Option::Some(IselMatch::direct(A64SelOpX::AddrOff));
                }
                Opnd::Res(r) => {
                    if let Option::Some(Inst::Op(MirOpX::Wrap(Bin::Shl, W::W64, _), sh_args)) =
                        find_def_inst_in_block(blk, at, *r)
                    {
                        if sh_args.len() == 2usize {
                            if let Opnd::Lit(MirValX::Word64(_, sh)) = &sh_args[1usize] {
                                if *sh <= 3u64 {
                                    return Option::Some(IselMatch {
                                        op: A64SelOpX::AddrScale,
                                        cited_rule: Option::None,
                                        absorbed_ops: 1u32,
                                    });
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // 6. Power-of-two strength reduction (`mul` -> `shl`, `udiv` -> `shr`, `urem` -> `and`).
    if args.len() == 2usize {
        if let MirOpX::Wrap(bin, W::W64, pk) = op {
            if let Opnd::Lit(MirValX::Word64(W::W64, c)) = &args[1usize] {
                if exact_pow2_shift(*c).is_some() {
                    if bin == Bin::Mul {
                        return Option::Some(IselMatch::by_rule(
                            A64SelOpX::Mir(MirOpX::Wrap(Bin::Shl, W::W64, pk)),
                            a64_rule_law_ref(A64RuleKind::SelMulPow2Shl64),
                            0u32,
                        ));
                    } else if bin == Bin::Div {
                        return Option::Some(IselMatch::by_rule(
                            A64SelOpX::Mir(MirOpX::Wrap(Bin::Shr, W::W64, pk)),
                            a64_rule_law_ref(A64RuleKind::SelUdivPow2Lsr64),
                            0u32,
                        ));
                    } else if bin == Bin::Rem {
                        return Option::Some(IselMatch::by_rule(
                            A64SelOpX::Mir(MirOpX::Wrap(Bin::And, W::W64, pk)),
                            a64_rule_law_ref(A64RuleKind::SelUremPow2And64),
                            0u32,
                        ));
                    }
                }
            }
        }
    }

    Option::None
}

/// Lowers one MIR basic block `blk` at block ID `blk_id` into an `A64SelD` block while appending
/// inline `Rule` citations to `witness`.
pub fn select_block<Wo: Oracle, X: Exts>(
    isel: &A64Isel,
    blk_id: u32,
    blk: &Block<MirD<Wo, X>>,
    witness: &mut SimWitness,
) -> (out: Result<Block<A64SelD<Wo, X>>, PassErr>) with PassRow
    ensures match out {
        Result::Ok(b) => b.params.len() == blk.params.len(),
        Result::Err(_) => true,
    }
{
    let params = blk.params.clone();
    let mut body: Vec<(Inst<A64SelD<Wo, X>>, Vec<crate::mir::dialect::MirRegTyX>)> =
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
                        A64SelOpX::Madd(_) | A64SelOpX::Msub(_) => {
                            // Unpack fused (rn, rm, ra) from prior mul instruction when available.
                            if args.len() == 2usize {
                                let (ra_opnd, prod_opnd) = match &args[1usize] {
                                    Opnd::Res(r) => match find_def_inst_in_block(blk, ai, *r) {
                                        Option::Some(Inst::Op(MirOpX::Wrap(Bin::Mul, _, _), _)) => {
                                            (&args[0usize], &args[1usize])
                                        }
                                        _ => (&args[1usize], &args[0usize]),
                                    },
                                    _ => (&args[1usize], &args[0usize]),
                                };
                                match prod_opnd {
                                    Opnd::Res(r) => match find_def_inst_in_block(blk, ai, *r) {
                                        Option::Some(Inst::Op(
                                            MirOpX::Wrap(Bin::Mul, _, _),
                                            m_args,
                                        )) => {
                                            let mut fused: Vec<Opnd<A64SelD<Wo, X>>> =
                                                Vec::with_capacity(3usize);
                                            fused.push(lift_opnd_to_sel(&m_args[0usize]));
                                            fused.push(lift_opnd_to_sel(&m_args[1usize]));
                                            fused.push(lift_opnd_to_sel(ra_opnd));
                                            fused
                                        }
                                        _ => lift_opnds_to_sel(args.as_slice()),
                                    },
                                    _ => lift_opnds_to_sel(args.as_slice()),
                                }
                            } else {
                                lift_opnds_to_sel(args.as_slice())
                            }
                        }
                        A64SelOpX::Bic(_) | A64SelOpX::Orn(_) | A64SelOpX::Eon(_) => {
                            if args.len() == 2usize {
                                match &args[1usize] {
                                    Opnd::Res(r) => match find_def_inst_in_block(blk, ai, *r) {
                                        Option::Some(Inst::Op(MirOpX::Not(_), n_args)) => {
                                            let mut fused: Vec<Opnd<A64SelD<Wo, X>>> =
                                                Vec::with_capacity(2usize);
                                            fused.push(lift_opnd_to_sel(&args[0usize]));
                                            fused.push(lift_opnd_to_sel(&n_args[0usize]));
                                            fused
                                        }
                                        _ => lift_opnds_to_sel(args.as_slice()),
                                    },
                                    _ => lift_opnds_to_sel(args.as_slice()),
                                }
                            } else {
                                lift_opnds_to_sel(args.as_slice())
                            }
                        }
                        A64SelOpX::AddrScale => {
                            if args.len() == 2usize {
                                match &args[1usize] {
                                    Opnd::Res(r) => match find_def_inst_in_block(blk, ai, *r) {
                                        Option::Some(Inst::Op(
                                            MirOpX::Wrap(Bin::Shl, W::W64, _),
                                            sh_args,
                                        )) => {
                                            let mut fused: Vec<Opnd<A64SelD<Wo, X>>> =
                                                Vec::with_capacity(3usize);
                                            fused.push(lift_opnd_to_sel(&args[0usize]));
                                            fused.push(lift_opnd_to_sel(&sh_args[0usize]));
                                            fused.push(lift_opnd_to_sel(&sh_args[1usize]));
                                            fused
                                        }
                                        _ => lift_opnds_to_sel(args.as_slice()),
                                    },
                                    _ => lift_opnds_to_sel(args.as_slice()),
                                }
                            } else {
                                lift_opnds_to_sel(args.as_slice())
                            }
                        }
                        A64SelOpX::Mir(MirOpX::Wrap(Bin::Shl, W::W64, _))
                        | A64SelOpX::Mir(MirOpX::Wrap(Bin::Shr, W::W64, _)) => {
                            // Rewrite pow2 constant `2^k` to shift amount `k`.
                            if args.len() == 2usize {
                                match &args[1usize] {
                                    Opnd::Lit(MirValX::Word64(W::W64, c)) => {
                                        match exact_pow2_shift(*c) {
                                            Option::Some(k) => {
                                                let mut rw: Vec<Opnd<A64SelD<Wo, X>>> =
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
                        A64SelOpX::Mir(MirOpX::Wrap(Bin::And, W::W64, _)) => {
                            // Rewrite pow2 remainder `2^k` to mask `2^k - 1`.
                            if args.len() == 2usize {
                                match &args[1usize] {
                                    Opnd::Lit(MirValX::Word64(W::W64, c)) => {
                                        if *c > 0u64 && (*c & (*c - 1u64)) == 0u64 {
                                            let mut rw: Vec<Opnd<A64SelD<Wo, X>>> =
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
            let mut out_cases: Vec<(u64, Edge<A64SelD<Wo, X>>)> =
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

/// Attempts multi-instruction pattern selection (`madd`/`msub`, `bic`/`orn`/`eon`, addressing
/// mode folding, power-of-two strength reduction) rooted at instruction `pt` inside `f`.
pub fn match_sel_pattern<Wo: Oracle, X: Exts>(
    isel: &A64Isel,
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

/// Wraps a MIR op directly into `A64SelOpX::Mir(op)` when no specialized A64 pattern fires.
pub open(pub) fn lower_mir_op_fallback(op: MirOpX) -> (sel: A64SelOpX)
    ensures sel == A64SelOpX::Mir(op)
{
    A64SelOpX::Mir(op)
}
