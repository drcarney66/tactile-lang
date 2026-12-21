//! Stable, versioned read-only Core₀ view (`compiler/query/core.tl`).
//!
//! Exposes Core₀ — the single meaning point of Tactile —
//! in the **stable, versioned** stability tier (`CORE0_VIEW_VERSION = 1.0`):
//! - Per-function closed-block metadata (`CoreFunView`, `CoreBlockView`), content digest `FunHash`,
//!   model/machine interface digest, contract clause counts, and topological type-table stats.
//! - Complete numbered `@site` table (`CoreSiteView`), aligned 1-to-1 with `FunArena<CoreDX>.sites`.
//! - Complete call-site table (`CoreCallSiteView`) covering EVERY `Inst::Call(Callee::Direct | Extern)`,
//!   `Inst::CallInd`, `Term::TailCall`, `CoreOp::FnRef`, and `CoreOp::Ext(OpKey)` so downstream
//!   call-graph construction (`compiler/query/graph.tl`) never drops a call.
//! - Loop-head `cut` specifications (`CoreLoopHeadView`) and surface-tag audit entries
//!   (`CoreSurfTagEntry`) powering `tlc show --trust` and the tag-diff fuzzer.
//! - Imported `#[ffi]` / `#[syscall]` signatures (`CoreExternView`) with token-minting flags.

use crate::hir::{ItemId, StabilityTier, ViewVersion};
use door::types::{Digest, FunHash, FunId, SourceSpan};
use ir::dialect::{
    Bin, BitSet, CoreDX, CoreOp, ExtRef, ExternId, OpKey, Pt, SurfTag, TrapKind, tree_entries_sorted,
    tree_lookup_spec,
};
use ir::fun::{Block, Callee, FunArena, HeadSpec, Inst, Term as CoreTerm};
use ir::prog::ProgArena;
use ir::text::{CoreNames, write_core_op_mnemonic};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::names::Name;

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `Core0View` (`1.0`).
pub const CORE0_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- Core₀ Site, Call-Site, Loop-Head, Block, and Audit Views -----------------------------------

/// Read-only view of one numbered `@site` in `FunArena<CoreDX>.sites`.
pub struct CoreSiteView {
    /// Numbered site identifier matching `FunArena.sites` and `NoTrap { fun, site }`.
    pub site_id: u32,
    /// Core₀ program point `Pt { blk, at }` where the checked op, call, or trap sits.
    pub pt: Pt,
    /// Specific `TrapKind` raised if this site traps (`Option::None` for general call sites).
    pub trap_kind: Option<TrapKind>,
    /// True when the site is a checked primitive operation (`op.may_trap()`).
    pub is_checked_op: bool,
    /// Optional `SurfTag` carried by the `Tagged` Core operation at `pt`.
    pub surf_tag: Option<SurfTag>,
    /// Optional originating source span from the display side table.
    pub span: Option<SourceSpan>,
}

impl Copy for CoreSiteView {
    open(pub) fn copy(&self) -> (r: CoreSiteView)
        ensures r == *self
    {
        CoreSiteView {
            site_id: self.site_id,
            pt: self.pt,
            trap_kind: self.trap_kind.copy(),
            is_checked_op: self.is_checked_op,
            surf_tag: self.surf_tag.copy(),
            span: self.span.copy(),
        }
    }
}

impl Clone for CoreSiteView {
    open(pub) fn clone(&self) -> (c: CoreSiteView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Resolved target kind of one Core₀ call or function-address site.
pub enum CoreCalleeKind {
    /// Direct internal call (`Inst::Call(Callee::Direct(fid))` or `Term::TailCall(Callee::Direct(fid))`).
    Direct(FunId),
    /// Indirect call through a first-class function value or `#[dict]` vtable (`Inst::CallInd`).
    Indirect,
    /// First-class function address taken by `CoreOp::FnRef(fid)` (tracks indirect call targets).
    FnRef(FunId),
    /// Imported foreign or syscall call (`Callee::Extern(eid)`).
    Extern(ExternId),
    /// Userland `#[ext_op(def)]` invocation (`CoreOp::Ext(op_key)`).
    ExtOp(OpKey),
}

impl CoreCalleeKind {
    /// Returns the internal `FunId` when this site targets a direct function or `FnRef`.
    pub open(pub) fn direct_fun(self) -> (fid: Option<FunId>)
        ensures match self {
            CoreCalleeKind::Direct(f) | CoreCalleeKind::FnRef(f) => fid == Option::Some(f),
            CoreCalleeKind::Indirect | CoreCalleeKind::Extern(_) | CoreCalleeKind::ExtOp(_) => {
                fid == Option::None
            }
        }
    {
        match self {
            CoreCalleeKind::Direct(f) | CoreCalleeKind::FnRef(f) => Option::Some(f),
            CoreCalleeKind::Indirect | CoreCalleeKind::Extern(_) | CoreCalleeKind::ExtOp(_) => {
                Option::None
            }
        }
    }
}

impl Copy for CoreCalleeKind {
    open(pub) fn copy(&self) -> (r: CoreCalleeKind)
        ensures r == *self
    {
        match self {
            CoreCalleeKind::Direct(fid) => CoreCalleeKind::Direct(*fid),
            CoreCalleeKind::Indirect => CoreCalleeKind::Indirect,
            CoreCalleeKind::FnRef(fid) => CoreCalleeKind::FnRef(*fid),
            CoreCalleeKind::Extern(eid) => CoreCalleeKind::Extern(*eid),
            CoreCalleeKind::ExtOp(k) => CoreCalleeKind::ExtOp(*k),
        }
    }
}

impl Clone for CoreCalleeKind {
    open(pub) fn clone(&self) -> (c: CoreCalleeKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CoreCalleeKind {
    open(pub) fn eq(&self, other: &CoreCalleeKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CoreCalleeKind::Direct(a), CoreCalleeKind::Direct(b)) => a.eq(b),
            (CoreCalleeKind::Indirect, CoreCalleeKind::Indirect) => true,
            (CoreCalleeKind::FnRef(a), CoreCalleeKind::FnRef(b)) => a.eq(b),
            (CoreCalleeKind::Extern(a), CoreCalleeKind::Extern(b)) => a.eq(b),
            (CoreCalleeKind::ExtOp(a), CoreCalleeKind::ExtOp(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([
        CoreCalleeKind::eq,
        FunId::eq_spec,
        ExternId::eq_spec,
        OpKey::eq_spec,
    ]);
}

/// Read-only view of one call, tail-call, `FnRef`, or `#[ext_op]` site inside a Core₀ function.
pub struct CoreCallSiteView {
    /// Core₀ program point `Pt { blk, at }` (for `Term::TailCall`, `at == blk.body.len()`).
    pub pt: Pt,
    /// Optional numbered site ID in `FunArena.sites`.
    pub site_id: Option<u32>,
    /// Target classification (`Direct`, `Indirect`, `FnRef`, `Extern`, `ExtOp`).
    pub callee: CoreCalleeKind,
    /// True when the site is a `Term::TailCall` terminator.
    pub is_tailcall: bool,
    /// Number of operand arguments passed at this call site.
    pub arg_count: usize,
    /// Optional originating source span.
    pub span: Option<SourceSpan>,
}

impl Copy for CoreCallSiteView {
    open(pub) fn copy(&self) -> (r: CoreCallSiteView)
        ensures r == *self
    {
        CoreCallSiteView {
            pt: self.pt,
            site_id: self.site_id.copy(),
            callee: self.callee,
            is_tailcall: self.is_tailcall,
            arg_count: self.arg_count,
            span: self.span.copy(),
        }
    }
}

impl Clone for CoreCallSiteView {
    open(pub) fn clone(&self) -> (c: CoreCallSiteView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only view of one loop-head `cut` specification in `FunSpec.heads`.
pub struct CoreLoopHeadView {
    /// Block ID of the loop head in `FunArena.blocks`.
    pub head_block: u32,
    /// Optional source loop label (e.g. `"'search"` from `CoreNames`).
    pub cut_label: Option<String>,
    /// Number of written `invariant` clauses on this head.
    pub invariant_count: usize,
    /// Number of framed outer clauses (`frame` lines).
    pub framed_count: usize,
    /// Whether this loop head carries an explicit `decreases` termination measure.
    pub has_decreases: bool,
}

impl Drop for CoreLoopHeadView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreLoopHeadView {
            head_block: _,
            cut_label,
            invariant_count: _,
            framed_count: _,
            has_decreases: _,
        } = self;
        let _ = cut_label;
    }
}

/// Read-only surface-operator resolution record.
///
/// Consumed by `tlc show --trust` and the surface-tag diff fuzzer to verify every Core₀
/// operation matches its surface spelling and operand type.
pub struct CoreSurfTagEntry {
    /// Core₀ program point `Pt { blk, at }` of the tagged `Inst::Op`.
    pub pt: Pt,
    /// `SurfTag` attached to the Core₀ operation.
    pub surf_tag: SurfTag,
    /// Resolved Core₀ operation (`CoreOp`).
    pub core_op: CoreOp,
    /// Canonical prim-key mnemonic printed by `tlc show --core` (e.g. `"u64.add_chk"`).
    pub op_mnemonic: String,
    /// Optional originating source span.
    pub span: Option<SourceSpan>,
}

impl Drop for CoreSurfTagEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreSurfTagEntry { pt: _, surf_tag: _, core_op: _, op_mnemonic, span: _ } = self;
        let _ = op_mnemonic;
    }
}

/// Read-only summary of one closed basic block in a Core₀ function.
pub struct CoreBlockView {
    /// Basic block ID in `FunArena<CoreDX>.blocks`.
    pub block_id: u32,
    /// Number of explicit closed-block parameter slots (`block.params.len()`).
    pub param_count: usize,
    /// Number of straight-line instructions in `block.body`.
    pub inst_count: usize,
    /// True when `block_id == fun.entry`.
    pub is_entry: bool,
    /// True when `block_id` is a `cut` loop head in `FunSpec.heads`.
    pub is_cut_head: bool,
    /// Outgoing CFG successor block IDs in deterministic terminator order.
    pub successors: Vec<u32>,
}

impl Drop for CoreBlockView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreBlockView {
            block_id: _,
            param_count: _,
            inst_count: _,
            is_entry: _,
            is_cut_head: _,
            successors,
        } = self;
        let _ = successors;
    }
}

/// Read-only view of one elaborated Core₀ function (`FunArena<CoreDX>` + `FunSpec` + `CoreNames`).
pub struct CoreFunView {
    /// Stable 64-bit Core₀ function symbol digest.
    pub fun_id: FunId,
    /// Optional corresponding stable HIR `ItemId` (present for crate-defined functions).
    pub item_id: Option<ItemId>,
    /// Canonical display path (`search::find`).
    pub path: Name,
    /// Content-addressed BLAKE3 hash of `FunArena<CoreDX>` (excluding display names).
    pub fun_hash: FunHash,
    /// Model interface hash (depends on signature & contract only, never closed body).
    pub iface_hash: Digest,
    /// Entry argument arity (`fun.arity`).
    pub arity: u32,
    /// Entry block ID (`fun.entry`).
    pub entry_block: u32,
    /// True if `div` is present in `FunSpec.contract.rows`.
    pub has_div: bool,
    /// True if `trap` is present in `FunSpec.contract.rows`.
    pub has_trap: bool,
    /// Number of capability effect keys in `FunSpec.contract.rows.caps`.
    pub cap_count: usize,
    /// Count of `requires` clauses in `FunSpec.contract.pre`.
    pub pre_count: usize,
    /// Count of `ensures` clauses in `FunSpec.contract.post`.
    pub post_count: usize,
    /// Count of `exits` clauses in `FunSpec.contract.exits`.
    pub exits_count: usize,
    /// Count of `ok_if` clauses in `FunSpec.contract.ok_if`.
    pub ok_if_count: usize,
    /// Number of entries in `FunSpec.types` (`Radix<TyShape>`).
    pub type_table_len: usize,
    /// Number of `TyIx` entries marked linear in `FunSpec.linear`.
    pub linear_type_count: usize,
    /// Total straight-line Core₀ instruction count across all blocks.
    pub total_inst_count: usize,
    /// Closed basic blocks in ascending `block_id` order.
    pub blocks: Vec<CoreBlockView>,
    /// Numbered `@site` records in ascending `site_id` order.
    pub sites: Vec<CoreSiteView>,
    /// Complete call, tail-call, `FnRef`, and `#[ext_op]` sites in ascending `(blk, at)` order.
    pub calls: Vec<CoreCallSiteView>,
    /// Loop-head `cut` descriptors in ascending `head_block` order.
    pub loop_heads: Vec<CoreLoopHeadView>,
    /// Registered `#[ext_op]` references `(OpKey, ExtRef)` used by this function.
    pub ext_ops: Vec<(OpKey, ExtRef)>,
    /// Surface-tag resolution records for every tagged `Inst::Op` in this function.
    pub surf_tags: Vec<CoreSurfTagEntry>,
}

impl Drop for CoreFunView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreFunView {
            fun_id: _,
            item_id: _,
            path,
            fun_hash: _,
            iface_hash: _,
            arity: _,
            entry_block: _,
            has_div: _,
            has_trap: _,
            cap_count: _,
            pre_count: _,
            post_count: _,
            exits_count: _,
            ok_if_count: _,
            type_table_len: _,
            linear_type_count: _,
            total_inst_count: _,
            blocks,
            sites,
            calls,
            loop_heads,
            ext_ops,
            surf_tags,
        } = self;
        let _ = (path, blocks, sites, calls, loop_heads, ext_ops, surf_tags);
    }
}

impl CoreFunView {
    /// Number of basic blocks in this Core₀ function.
    pub fn block_count(&self) -> (n: usize)
        ensures (n as Nat) == self.blocks.view().len()
    {
        self.blocks.len()
    }

    /// Number of numbered `@site` entries in this Core₀ function.
    pub fn site_count(&self) -> (n: usize)
        ensures (n as Nat) == self.sites.view().len()
    {
        self.sites.len()
    }

    /// Number of call / `FnRef` / `ExtOp` sites recorded for this Core₀ function.
    pub fn call_count(&self) -> (n: usize)
        ensures (n as Nat) == self.calls.view().len()
    {
        self.calls.len()
    }

    /// Number of loop-head `cut` blocks in this Core₀ function.
    pub fn loop_head_count(&self) -> (n: usize)
        ensures (n as Nat) == self.loop_heads.view().len()
    {
        self.loop_heads.len()
    }

    /// Whether this function's Core₀ effect row is completely pure (`!has_div && !has_trap && cap_count == 0`).
    pub open(pub) fn is_pure(&self) -> (pure: bool)
        ensures pure <==> (!self.has_div && !self.has_trap && self.cap_count == 0usize)
    {
        !self.has_div && !self.has_trap && self.cap_count == 0usize
    }

    /// Looks up block summary `blk_id` inside `self.blocks`.
    pub fn get_block(&self, blk_id: u32) -> (b: Option<&CoreBlockView>)
        ensures match b {
            Option::Some(v) => v.block_id == blk_id,
            Option::None => true,
        }
    {
        let idx = blk_id as usize;
        if idx < self.blocks.len() && self.blocks[idx].block_id == blk_id {
            return Option::Some(&self.blocks[idx]);
        }
        let mut i: usize = 0usize;
        while i < self.blocks.len()
            invariant i <= self.blocks.len()
            decreases self.blocks.len() - i
        {
            if self.blocks[i].block_id == blk_id {
                return Option::Some(&self.blocks[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Looks up numbered site `site_id` inside `self.sites`.
    pub fn get_site(&self, site_id: u32) -> (s: Option<&CoreSiteView>)
        ensures match s {
            Option::Some(v) => v.site_id == site_id,
            Option::None => true,
        }
    {
        let idx = site_id as usize;
        if idx < self.sites.len() && self.sites[idx].site_id == site_id {
            return Option::Some(&self.sites[idx]);
        }
        let mut i: usize = 0usize;
        while i < self.sites.len()
            invariant i <= self.sites.len()
            decreases self.sites.len() - i
        {
            if self.sites[i].site_id == site_id {
                return Option::Some(&self.sites[i]);
            }
            i += 1usize;
        }
        Option::None
    }
}

/// Read-only view of an imported `#[ffi]` or `#[syscall]` signature in `ProgArena<CoreDX>.externs`.
pub struct CoreExternView {
    /// Stable 64-bit extern symbol identifier.
    pub extern_id: ExternId,
    /// Optional corresponding HIR `ItemId` for the imported declaration.
    pub item_id: Option<ItemId>,
    /// Link symbol name (e.g. `"write"`, `"tl_crc32"`).
    pub symbol: String,
    /// Expected argument count.
    pub arity: u32,
    /// True when the extern mints linear permission tokens (requiring `FreshTok`).
    pub returns_token: bool,
    /// True if `div` appears in the extern's effect row.
    pub has_div: bool,
    /// True if `trap` appears in the extern's effect row.
    pub has_trap: bool,
    /// Number of `requires` clauses on the extern contract.
    pub pre_count: usize,
    /// Number of `ensures` clauses on the extern contract.
    pub post_count: usize,
    /// Digest reference to the ghost answer function witnessing `ext_satisfiable`.
    pub answer: ExtRef,
}

impl Drop for CoreExternView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreExternView {
            extern_id: _,
            item_id: _,
            symbol,
            arity: _,
            returns_token: _,
            has_div: _,
            has_trap: _,
            pre_count: _,
            post_count: _,
            answer: _,
        } = self;
        let _ = symbol;
    }
}

// ---- Ghost Specifications for Core₀ Completeness -------------------------------

/// Ghost predicate: `funs` are strictly sorted in ascending `FunId` order.
pub open(pub) ghost fn core0_funs_sorted_spec(funs: Seq<CoreFunView>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < funs.len()) ==> (funs.index_at(i).fun_id.raw() < funs.index_at(j).fun_id.raw())
    }
}

/// Ghost predicate: `view` records every numbered `@site` present in `arena.sites`.
pub open(pub) ghost fn core_fun_sites_complete_spec(
    arena: &FunArena<CoreDX>,
    view: &CoreFunView,
) -> Prop {
    view.sites.view().len() == arena.sites.view().len()
        && forall k: Nat {
            k < arena.sites.view().len() ==> exists m: Nat {
                m < view.sites.view().len()
                    && view.sites.view().index_at(m).site_id == arena.sites.view().index_at(k).0
                    && view.sites.view().index_at(m).pt == arena.sites.view().index_at(k).1
            }
        }
}

/// Ghost predicate: every `Inst::Call(Callee::Direct(fid), _)`, `Inst::Call(Callee::Extern(eid), _)`,
/// `Inst::CallInd`, `Inst::Op(Tagged { op: CoreOp::FnRef(fid) | CoreOp::Ext(op_key), .. }, _)`, and
/// `Term::TailCall` in `arena` is recorded in `view.calls`.
pub open(pub) ghost fn core_fun_calls_complete_spec(
    arena: &FunArena<CoreDX>,
    view: &CoreFunView,
) -> Prop {
    forall blk_id: u32, blk: Block<CoreDX> {
        tree_lookup_spec(arena.blocks.view(), blk_id) == Option::Some(blk) ==> (
            (forall at: Nat {
                at < blk.body.view().len() ==> match blk.body.view().index_at(at).0 {
                    Inst::Call(Callee::Direct(fid), _) => exists c: Nat {
                        c < view.calls.view().len()
                            && view.calls.view().index_at(c).pt.blk == blk_id
                            && (view.calls.view().index_at(c).pt.at as Nat) == at
                            && view.calls.view().index_at(c).callee == CoreCalleeKind::Direct(fid)
                            && !view.calls.view().index_at(c).is_tailcall
                    },
                    Inst::Call(Callee::Extern(eid), _) => exists c: Nat {
                        c < view.calls.view().len()
                            && view.calls.view().index_at(c).pt.blk == blk_id
                            && (view.calls.view().index_at(c).pt.at as Nat) == at
                            && view.calls.view().index_at(c).callee == CoreCalleeKind::Extern(eid)
                            && !view.calls.view().index_at(c).is_tailcall
                    },
                    Inst::CallInd(_, _) => exists c: Nat {
                        c < view.calls.view().len()
                            && view.calls.view().index_at(c).pt.blk == blk_id
                            && (view.calls.view().index_at(c).pt.at as Nat) == at
                            && view.calls.view().index_at(c).callee == CoreCalleeKind::Indirect
                            && !view.calls.view().index_at(c).is_tailcall
                    },
                    Inst::Op(tagged, _) => match tagged.op {
                        CoreOp::FnRef(fid) => exists c: Nat {
                            c < view.calls.view().len()
                                && view.calls.view().index_at(c).pt.blk == blk_id
                                && (view.calls.view().index_at(c).pt.at as Nat) == at
                                && view.calls.view().index_at(c).callee == CoreCalleeKind::FnRef(fid)
                                && !view.calls.view().index_at(c).is_tailcall
                        },
                        CoreOp::Ext(op_key) => exists c: Nat {
                            c < view.calls.view().len()
                                && view.calls.view().index_at(c).pt.blk == blk_id
                                && (view.calls.view().index_at(c).pt.at as Nat) == at
                                && view.calls.view().index_at(c).callee == CoreCalleeKind::ExtOp(op_key)
                                && !view.calls.view().index_at(c).is_tailcall
                        },
                        _ => true,
                    },
                }
            }) && (match blk.term {
                CoreTerm::TailCall(Callee::Direct(fid), _) => exists c: Nat {
                    c < view.calls.view().len()
                        && view.calls.view().index_at(c).pt.blk == blk_id
                        && view.calls.view().index_at(c).callee == CoreCalleeKind::Direct(fid)
                        && view.calls.view().index_at(c).is_tailcall
                },
                CoreTerm::TailCall(Callee::Extern(eid), _) => exists c: Nat {
                    c < view.calls.view().len()
                        && view.calls.view().index_at(c).pt.blk == blk_id
                        && view.calls.view().index_at(c).callee == CoreCalleeKind::Extern(eid)
                        && view.calls.view().index_at(c).is_tailcall
                },
                _ => true,
            })
        )
    }
}

// ---- `Core0View` (Stable, Versioned Read-Only Core₀ Facade) -----------------------------------------

/// Stable, versioned read-only view over a crate or program's elaborated Core₀ IR.
///
/// Storage fields are private; userland lints, metrics, code DB, and `tlc show` read Core₀
/// exclusively through these versioned read-only accessors.
pub struct Core0View {
    version: ViewVersion,
    funs: Vec<CoreFunView>,
    externs: Vec<CoreExternView>,
    item_to_fun: Vec<(ItemId, FunId)>,
}

impl Drop for Core0View {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Core0View { version: _, funs, externs, item_to_fun } = self;
        let _ = (funs, externs, item_to_fun);
    }
}

impl Core0View {
    /// Stability tier of `Core0View` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `Core0View` instance (currently `CORE0_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Number of elaborated Core₀ functions in this view.
    pub fn fun_count(&self) -> (n: usize)
        ensures (n as Nat) == self.funs().view().len()
    {
        self.funs.len()
    }

    /// Number of imported extern signatures in this view.
    pub fn extern_count(&self) -> (n: usize)
        ensures (n as Nat) == self.externs().view().len()
    {
        self.externs.len()
    }

    /// Read-only slice of all `CoreFunView`s in ascending `FunId` order.
    pub fn funs(&self) -> (fs: &[CoreFunView])
        ensures true
    {
        self.funs.as_slice()
    }

    /// Read-only slice of all imported `CoreExternView`s in ascending `ExternId` order.
    pub fn externs(&self) -> (es: &[CoreExternView])
        ensures true
    {
        self.externs.as_slice()
    }

    /// Looks up a Core₀ function by its stable `FunId`.
    pub fn fun(&self, id: FunId) -> (f: Option<&CoreFunView>)
        ensures match f {
            Option::Some(v) => v.fun_id == id,
            Option::None => true,
        }
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.funs.len();
        while lo < hi
            invariant lo <= hi && hi <= self.funs.len()
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.funs[mid].fun_id.cmp(&id) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Option::Some(&self.funs[mid]),
            }
        }
        let mut i: usize = 0usize;
        while i < self.funs.len()
            invariant i <= self.funs.len()
            decreases self.funs.len() - i
        {
            if self.funs[i].fun_id == id {
                return Option::Some(&self.funs[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Looks up the Core₀ function elaborated from stable HIR `ItemId`.
    pub fn fun_for_item(&self, item: ItemId) -> (f: Option<&CoreFunView>)
        ensures match f {
            Option::Some(v) => v.item_id == Option::Some(item),
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.item_to_fun.len()
            invariant i <= self.item_to_fun.len()
            decreases self.item_to_fun.len() - i
        {
            if self.item_to_fun[i].0 == item {
                if let Option::Some(fv) = self.fun(self.item_to_fun[i].1) {
                    if fv.item_id == Option::Some(item) {
                        return Option::Some(fv);
                    }
                }
            }
            i += 1usize;
        }
        let mut j: usize = 0usize;
        while j < self.funs.len()
            invariant j <= self.funs.len()
            decreases self.funs.len() - j
        {
            if self.funs[j].item_id == Option::Some(item) {
                return Option::Some(&self.funs[j]);
            }
            j += 1usize;
        }
        Option::None
    }

    /// Maps a Core₀ `FunId` back to its originating stable `ItemId`, if defined in this crate.
    pub fn item_for_fun(&self, id: FunId) -> (item: Option<ItemId>)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.item_to_fun.len()
            invariant i <= self.item_to_fun.len()
            decreases self.item_to_fun.len() - i
        {
            if self.item_to_fun[i].1 == id {
                return Option::Some(self.item_to_fun[i].0);
            }
            i += 1usize;
        }
        if let Option::Some(fv) = self.fun(id) {
            return fv.item_id.copy();
        }
        Option::None
    }

    /// Looks up an imported extern signature by `ExternId`.
    pub fn extern_sig(&self, id: ExternId) -> (e: Option<&CoreExternView>)
        ensures match e {
            Option::Some(v) => v.extern_id == id,
            Option::None => true,
        }
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.externs.len();
        while lo < hi
            invariant lo <= hi && hi <= self.externs.len()
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.externs[mid].extern_id.cmp(&id) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Option::Some(&self.externs[mid]),
            }
        }
        let mut i: usize = 0usize;
        while i < self.externs.len()
            invariant i <= self.externs.len()
            decreases self.externs.len() - i
        {
            if self.externs[i].extern_id == id {
                return Option::Some(&self.externs[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Total straight-line Core₀ instruction count summed across all functions in this view.
    pub fn total_inst_count(&self) -> (n: usize)
        ensures true
    {
        let mut total: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.funs.len()
            invariant i <= self.funs.len()
            decreases self.funs.len() - i
        {
            total = match total.checked_add(self.funs[i].total_inst_count) {
                Option::Some(next) => next,
                Option::None => usize::MAX,
            };
            i += 1usize;
        }
        total
    }

    /// Total numbered `@site` count summed across all functions in this view.
    pub fn total_site_count(&self) -> (n: usize)
        ensures true
    {
        let mut total: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.funs.len()
            invariant i <= self.funs.len()
            decreases self.funs.len() - i
        {
            total = match total.checked_add(self.funs[i].sites.len()) {
                Option::Some(next) => next,
                Option::None => usize::MAX,
            };
            i += 1usize;
        }
        total
    }

    /// Builds a versioned read-only `Core0View` directly from `prog`, display `names`, and
    /// `(ItemId, FunId)` item bindings, preserving every `@site` and every call site.
    pub fn from_core_prog(
        prog: &ProgArena<CoreDX>,
        names: &[(FunId, CoreNames)],
        item_map: &[(ItemId, FunId)],
    ) -> (view: Core0View) with Alloc + Steps
        requires tree_entries_sorted(prog.funs.view())
        requires tree_entries_sorted(prog.externs.view())
        ensures view.stability_tier().is_stable()
        ensures view.version() == CORE0_VIEW_VERSION
        ensures view.fun_count() == prog.fun_count()
        ensures view.extern_count() == prog.extern_count()
        ensures core0_funs_sorted_spec(view.funs().view())
    {
        let mut item_to_fun: Vec<(ItemId, FunId)> = Vec::with_capacity(item_map.len());
        let mut fun_to_item: HashMap<FunId, ItemId> = HashMap::with_capacity(item_map.len());
        let mut im_i: usize = 0usize;
        while im_i < item_map.len()
            invariant im_i <= item_map.len() && item_to_fun.len() == im_i
            decreases item_map.len() - im_i
        {
            let pair = item_map[im_i];
            item_to_fun.push(pair);
            fun_to_item.insert(pair.1, pair.0);
            im_i += 1usize;
        }

        let mut names_index: HashMap<FunId, usize> = HashMap::with_capacity(names.len());
        let mut ni: usize = 0usize;
        while ni < names.len()
            invariant ni <= names.len()
            decreases names.len() - ni
        {
            names_index.insert(names[ni].0, ni);
            ni += 1usize;
        }

        let prog_funs = prog.funs.as_slice();
        let mut funs: Vec<CoreFunView> = Vec::with_capacity(prog_funs.len());
        let mut fi: usize = 0usize;
        while fi < prog_funs.len()
            invariant fi <= prog_funs.len() && funs.len() == fi
            invariant forall a: Nat, b: Nat {
                (a < b && b < (fi as Nat))
                    ==> (funs.view().index_at(a).fun_id.raw() < funs.view().index_at(b).fun_id.raw())
            }
            decreases prog_funs.len() - fi
        {
            Steps::tick(1u64);
            let fun_id = prog_funs[fi].0;
            let fun_arena = &prog_funs[fi].1;
            let item_id = match fun_to_item.get(&fun_id) {
                Option::Some(iid) => Option::Some(*iid),
                Option::None => Option::None,
            };
            let core_names: Option<&CoreNames> = match names_index.get(&fun_id) {
                Option::Some(idx) => {
                    if *idx < names.len() {
                        Option::Some(&names[*idx].1)
                    } else {
                        Option::None
                    }
                }
                Option::None => Option::None,
            };

            let path = resolve_fun_display_name(fun_id, core_names);
            let fun_hash = compute_core_fun_hash(fun_arena);
            let iface_hash = compute_core_iface_hash(fun_id, fun_arena);

            // Map Pt::pack() -> site_id for O(1) site attribution on calls.
            let raw_sites = fun_arena.sites.as_slice();
            let mut pt_to_site: HashMap<u64, u32> = HashMap::with_capacity(raw_sites.len());
            let mut sites: Vec<CoreSiteView> = Vec::with_capacity(raw_sites.len());
            let mut si: usize = 0usize;
            while si < raw_sites.len()
                invariant si <= raw_sites.len() && sites.len() == si
                decreases raw_sites.len() - si
            {
                let site_id = raw_sites[si].0;
                let pt = raw_sites[si].1;
                pt_to_site.insert(pt.pack(), site_id);
                let (trap_kind, is_checked_op, surf_tag) = inspect_core_site(fun_arena, pt);
                sites.push(CoreSiteView {
                    site_id,
                    pt,
                    trap_kind,
                    is_checked_op,
                    surf_tag,
                    span: Option::None,
                });
                si += 1usize;
            }

            let raw_blocks = fun_arena.blocks.as_slice();
            let raw_heads = fun_arena.spec.heads.as_slice();
            let mut blocks: Vec<CoreBlockView> = Vec::with_capacity(raw_blocks.len());
            let mut calls: Vec<CoreCallSiteView> = Vec::new();
            let mut surf_tags: Vec<CoreSurfTagEntry> = Vec::new();
            let mut total_inst_count: usize = 0usize;

            let mut bi: usize = 0usize;
            while bi < raw_blocks.len()
                invariant bi <= raw_blocks.len() && blocks.len() == bi
                decreases raw_blocks.len() - bi
            {
                Steps::tick(1u64);
                let blk_id = raw_blocks[bi].0;
                let blk = &raw_blocks[bi].1;
                let inst_count = blk.body.len();
                total_inst_count = match total_inst_count.checked_add(inst_count) {
                    Option::Some(next) => next,
                    Option::None => usize::MAX,
                };

                let mut at: usize = 0usize;
                while at < inst_count
                    invariant at <= inst_count
                    decreases inst_count - at
                {
                    let pt = Pt::new(blk_id, u32::truncate(at));
                    let site_id = match pt_to_site.get(&pt.pack()) {
                        Option::Some(sid) => Option::Some(*sid),
                        Option::None => Option::None,
                    };
                    match &blk.body[at].0 {
                        Inst::Call(Callee::Direct(callee_fid), args) => {
                            calls.push(CoreCallSiteView {
                                pt,
                                site_id,
                                callee: CoreCalleeKind::Direct(*callee_fid),
                                is_tailcall: false,
                                arg_count: args.len(),
                                span: Option::None,
                            });
                        }
                        Inst::Call(Callee::Extern(callee_eid), args) => {
                            calls.push(CoreCallSiteView {
                                pt,
                                site_id,
                                callee: CoreCalleeKind::Extern(*callee_eid),
                                is_tailcall: false,
                                arg_count: args.len(),
                                span: Option::None,
                            });
                        }
                        Inst::CallInd(_, args) => {
                            calls.push(CoreCallSiteView {
                                pt,
                                site_id,
                                callee: CoreCalleeKind::Indirect,
                                is_tailcall: false,
                                arg_count: args.len(),
                                span: Option::None,
                            });
                        }
                        Inst::Op(tagged, args) => {
                            let mut op_mnemonic = String::new();
                            let _ = write_core_op_mnemonic(tagged.op, &mut op_mnemonic);
                            surf_tags.push(CoreSurfTagEntry {
                                pt,
                                surf_tag: tagged.tag,
                                core_op: tagged.op,
                                op_mnemonic,
                                span: Option::None,
                            });
                            match tagged.op {
                                CoreOp::FnRef(target_fid) => {
                                    calls.push(CoreCallSiteView {
                                        pt,
                                        site_id,
                                        callee: CoreCalleeKind::FnRef(target_fid),
                                        is_tailcall: false,
                                        arg_count: args.len(),
                                        span: Option::None,
                                    });
                                }
                                CoreOp::Ext(op_key) => {
                                    calls.push(CoreCallSiteView {
                                        pt,
                                        site_id,
                                        callee: CoreCalleeKind::ExtOp(op_key),
                                        is_tailcall: false,
                                        arg_count: args.len(),
                                        span: Option::None,
                                    });
                                }
                                _ => {}
                            }
                        }
                    }
                    at += 1usize;
                }

                let mut successors: Vec<u32> = Vec::new();
                let term_pt = Pt::new(blk_id, u32::truncate(inst_count));
                let term_site_id = match pt_to_site.get(&term_pt.pack()) {
                    Option::Some(sid) => Option::Some(*sid),
                    Option::None => Option::None,
                };
                match &blk.term {
                    CoreTerm::Jump(e) => {
                        successors.push(e.to);
                    }
                    CoreTerm::Branch(_, t, f) => {
                        successors.push(t.to);
                        successors.push(f.to);
                    }
                    CoreTerm::Switch(_, cases, def) => {
                        let case_slice = cases.as_slice();
                        let mut ci: usize = 0usize;
                        while ci < case_slice.len()
                            invariant ci <= case_slice.len()
                            decreases case_slice.len() - ci
                        {
                            successors.push(case_slice[ci].1.to);
                            ci += 1usize;
                        }
                        successors.push(def.to);
                    }
                    CoreTerm::TailCall(Callee::Direct(callee_fid), args) => {
                        calls.push(CoreCallSiteView {
                            pt: term_pt,
                            site_id: term_site_id,
                            callee: CoreCalleeKind::Direct(*callee_fid),
                            is_tailcall: true,
                            arg_count: args.len(),
                            span: Option::None,
                        });
                    }
                    CoreTerm::TailCall(Callee::Extern(callee_eid), args) => {
                        calls.push(CoreCallSiteView {
                            pt: term_pt,
                            site_id: term_site_id,
                            callee: CoreCalleeKind::Extern(*callee_eid),
                            is_tailcall: true,
                            arg_count: args.len(),
                            span: Option::None,
                        });
                    }
                    CoreTerm::Return(_) | CoreTerm::Trap(_) => {}
                }

                blocks.push(CoreBlockView {
                    block_id: blk_id,
                    param_count: blk.params.len(),
                    inst_count,
                    is_entry: blk_id == fun_arena.entry,
                    is_cut_head: slice_has_head_block(raw_heads, blk_id),
                    successors,
                });
                bi += 1usize;
            }

            let mut loop_heads: Vec<CoreLoopHeadView> = Vec::with_capacity(raw_heads.len());
            let mut hi: usize = 0usize;
            while hi < raw_heads.len()
                invariant hi <= raw_heads.len() && loop_heads.len() == hi
                decreases raw_heads.len() - hi
            {
                let head_block = raw_heads[hi].0;
                let head_spec = &raw_heads[hi].1;
                let cut_label = lookup_cut_label(core_names, head_block);
                loop_heads.push(CoreLoopHeadView {
                    head_block,
                    cut_label,
                    invariant_count: head_spec.inv.len(),
                    framed_count: head_spec.framed.len(),
                    has_decreases: head_spec.decreases.is_some(),
                });
                hi += 1usize;
            }

            let raw_exts = fun_arena.spec.exts.as_slice();
            let mut ext_ops: Vec<(OpKey, ExtRef)> = Vec::with_capacity(raw_exts.len());
            let mut xi: usize = 0usize;
            while xi < raw_exts.len()
                invariant xi <= raw_exts.len() && ext_ops.len() == xi
                decreases raw_exts.len() - xi
            {
                ext_ops.push((raw_exts[xi].0, raw_exts[xi].1));
                xi += 1usize;
            }

            let type_table_len = fun_arena.spec.types.len();
            let mut linear_type_count: usize = 0usize;
            let mut ti: usize = 0usize;
            let linear: &BitSet = &fun_arena.spec.linear;
            while ti < type_table_len
                invariant ti <= type_table_len && linear_type_count <= ti
                decreases type_table_len - ti
            {
                if linear.test(u32::truncate(ti)) {
                    linear_type_count += 1usize;
                }
                ti += 1usize;
            }

            funs.push(CoreFunView {
                fun_id,
                item_id,
                path,
                fun_hash,
                iface_hash,
                arity: fun_arena.arity,
                entry_block: fun_arena.entry,
                has_div: fun_arena.spec.contract.rows.has_div,
                has_trap: fun_arena.spec.contract.rows.has_trap,
                cap_count: fun_arena.spec.contract.rows.caps.len(),
                pre_count: fun_arena.spec.contract.pre.len(),
                post_count: fun_arena.spec.contract.post.len(),
                exits_count: fun_arena.spec.contract.exits.len(),
                ok_if_count: fun_arena.spec.contract.ok_if.len(),
                type_table_len,
                linear_type_count,
                total_inst_count,
                blocks,
                sites,
                calls,
                loop_heads,
                ext_ops,
                surf_tags,
            });
            fi += 1usize;
        }

        let prog_externs = prog.externs.as_slice();
        let mut externs: Vec<CoreExternView> = Vec::with_capacity(prog_externs.len());
        let mut ei: usize = 0usize;
        while ei < prog_externs.len()
            invariant ei <= prog_externs.len() && externs.len() == ei
            decreases prog_externs.len() - ei
        {
            Steps::tick(1u64);
            let extern_id = prog_externs[ei].0;
            let sig = &prog_externs[ei].1;
            let symbol = lookup_extern_display_symbol(extern_id, names);
            externs.push(CoreExternView {
                extern_id,
                item_id: Option::None,
                symbol,
                arity: sig.arity,
                returns_token: sig.returns_token,
                has_div: sig.contract.rows.has_div,
                has_trap: sig.contract.rows.has_trap,
                pre_count: sig.contract.pre.len(),
                post_count: sig.contract.post.len(),
                answer: sig.answer,
            });
            ei += 1usize;
        }

        Core0View {
            version: CORE0_VIEW_VERSION,
            funs,
            externs,
            item_to_fun,
        }
    }
}

// ---- Private Helpers for `Core0View::from_core_prog` ------------------------------------------------

/// Domain-separation byte for `CoreFunView.fun_hash`.
const TAG_CORE_FUN_HASH: u8 = 0x71u8;
/// Domain-separation byte for `CoreFunView.iface_hash`.
const TAG_CORE_IFACE_HASH: u8 = 0x72u8;

/// Maps a trapping `CoreOp` to its `TrapKind`, or `Option::None` for total ops.
fn core_op_trap_kind(op: CoreOp) -> Option<TrapKind> {
    match op {
        CoreOp::Chk(bin, _, _) => match bin {
            Bin::Div | Bin::Rem => Option::Some(TrapKind::DivZero),
            _ => Option::Some(TrapKind::Overflow),
        },
        CoreOp::Narrow(_, _, _, _) => Option::Some(TrapKind::Narrow),
        CoreOp::Index | CoreOp::Update | CoreOp::SubSlice => Option::Some(TrapKind::Bounds),
        _ => Option::None,
    }
}

/// Inspects a numbered site `pt` in `fun_arena` to recover `(trap_kind, is_checked_op, surf_tag)`.
fn inspect_core_site(
    fun_arena: &FunArena<CoreDX>,
    pt: Pt,
) -> (Option<TrapKind>, bool, Option<SurfTag>) {
    let raw_blocks = fun_arena.blocks.as_slice();
    let mut bi: usize = 0usize;
    while bi < raw_blocks.len()
        invariant bi <= raw_blocks.len()
        decreases raw_blocks.len() - bi
    {
        if raw_blocks[bi].0 == pt.blk {
            let blk = &raw_blocks[bi].1;
            let at = pt.at as usize;
            if at < blk.body.len() {
                match &blk.body[at].0 {
                    Inst::Op(tagged, _) => {
                        return (
                            core_op_trap_kind(tagged.op),
                            tagged.op.may_trap(),
                            Option::Some(tagged.tag),
                        );
                    }
                    Inst::Call(_, _) | Inst::CallInd(_, _) => {
                        return (Option::None, false, Option::None);
                    }
                }
            } else {
                match &blk.term {
                    CoreTerm::Trap(tc) => {
                        return (Option::Some(tc.kind), false, Option::None);
                    }
                    _ => {
                        return (Option::None, false, Option::None);
                    }
                }
            }
        }
        bi += 1usize;
    }
    (Option::None, false, Option::None)
}

/// Checks whether `blk_id` appears in `heads`.
fn slice_has_head_block(heads: &[(u32, HeadSpec)], blk_id: u32) -> bool {
    let mut i: usize = 0usize;
    while i < heads.len()
        invariant i <= heads.len()
        decreases heads.len() - i
    {
        if heads[i].0 == blk_id {
            return true;
        }
        i += 1usize;
    }
    false
}

/// Looks up the optional loop `cut_label` for `head_block` in `core_names`.
fn lookup_cut_label(core_names: Option<&CoreNames>, head_block: u32) -> Option<String> with Alloc {
    match core_names {
        Option::None => Option::None,
        Option::Some(cn) => {
            let bslice = cn.blocks.as_slice();
            let mut i: usize = 0usize;
            while i < bslice.len()
                invariant i <= bslice.len()
                decreases bslice.len() - i
            {
                if bslice[i].0 == head_block {
                    return match &bslice[i].1.cut_label {
                        Option::Some(s) => Option::Some(s.clone()),
                        Option::None => Option::None,
                    };
                }
                i += 1usize;
            }
            Option::None
        }
    }
}

/// Resolves a structured display `Name` for `fun_id` from `core_names`, falling back to `fn::<raw>`.
fn resolve_fun_display_name(fun_id: FunId, core_names: Option<&CoreNames>) -> Name with Alloc {
    if let Option::Some(cn) = core_names {
        let fslice = cn.fun_paths.as_slice();
        let mut i: usize = 0usize;
        while i < fslice.len()
            invariant i <= fslice.len()
            decreases fslice.len() - i
        {
            if fslice[i].0 == fun_id {
                return split_colon_name(fslice[i].1.as_str());
            }
            i += 1usize;
        }
    }
    let mut fallback = Name::str1("fn");
    fallback.push_num(fun_id.raw());
    fallback
}

/// Splits a `"::"`-separated path string into a structured `Name`.
fn split_colon_name(s: &str) -> Name with Alloc {
    let bytes = s.as_bytes();
    let mut out = Name::anonymous();
    let mut seg_start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len() && seg_start <= i
        decreases bytes.len() - i
    {
        if i + 1usize < bytes.len() && bytes[i] == b':' && bytes[i + 1usize] == b':' {
            if i > seg_start && s.is_char_boundary(seg_start) && s.is_char_boundary(i) {
                out.push_str(s.sub_slice(seg_start, i));
            }
            i += 2usize;
            seg_start = i;
        } else {
            i += 1usize;
        }
    }
    if bytes.len() > seg_start
        && s.is_char_boundary(seg_start)
        && s.is_char_boundary(bytes.len())
    {
        out.push_str(s.sub_slice(seg_start, bytes.len()));
    }
    out
}

/// Searches `names` tables for the display symbol of `extern_id`.
fn lookup_extern_display_symbol(extern_id: ExternId, names: &[(FunId, CoreNames)]) -> String with Alloc {
    let mut i: usize = 0usize;
    while i < names.len()
        invariant i <= names.len()
        decreases names.len() - i
    {
        let eslice = names[i].1.extern_paths.as_slice();
        let mut j: usize = 0usize;
        while j < eslice.len()
            invariant j <= eslice.len()
            decreases eslice.len() - j
        {
            if eslice[j].0 == extern_id {
                return eslice[j].1.clone();
            }
            j += 1usize;
        }
        i += 1usize;
    }
    String::new()
}

/// Computes a content-addressed BLAKE3 `FunHash` over `fun_arena` (excluding display side tables).
fn compute_core_fun_hash(fun_arena: &FunArena<CoreDX>) -> FunHash {
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_CORE_FUN_HASH];
    h.update(tag.as_slice());
    h.update_u32_le(fun_arena.arity);
    h.update_u32_le(fun_arena.entry);

    let blocks = fun_arena.blocks.as_slice();
    h.update_u64_le(blocks.len() as u64);
    let mut bi: usize = 0usize;
    while bi < blocks.len()
        invariant bi <= blocks.len()
        decreases blocks.len() - bi
    {
        h.update_u32_le(blocks[bi].0);
        let blk = &blocks[bi].1;
        h.update_u64_le(blk.params.len() as u64);
        let mut pi: usize = 0usize;
        while pi < blk.params.len()
            invariant pi <= blk.params.len()
            decreases blk.params.len() - pi
        {
            h.update_u32_le(blk.params[pi].0);
            pi += 1usize;
        }
        h.update_u64_le(blk.body.len() as u64);
        let mut ii: usize = 0usize;
        while ii < blk.body.len()
            invariant ii <= blk.body.len()
            decreases blk.body.len() - ii
        {
            match &blk.body[ii].0 {
                Inst::Op(tagged, args) => {
                    let k: [u8; 1] = [1u8];
                    h.update(k.as_slice());
                    h.update_u64_le(args.len() as u64);
                    match tagged.op {
                        CoreOp::FnRef(fid) => h.update_u64_le(fid.raw()),
                        CoreOp::Ext(op_key) => h.update_u64_le(op_key.raw()),
                        CoreOp::Make(ty, vtag) => {
                            h.update_u32_le(ty.0);
                            h.update_u64_le(vtag);
                        }
                        CoreOp::Get(idx) | CoreOp::Take(idx) | CoreOp::SetField(idx) | CoreOp::ArrSplat(idx) => {
                            h.update_u32_le(idx);
                        }
                        CoreOp::Load(ty) | CoreOp::Store(ty) | CoreOp::PtrAdd(ty) | CoreOp::SliceOf(ty) => {
                            h.update_u32_le(ty.0);
                        }
                        _ => {}
                    }
                }
                Inst::Call(Callee::Direct(fid), args) => {
                    let k: [u8; 1] = [2u8];
                    h.update(k.as_slice());
                    h.update_u64_le(fid.raw());
                    h.update_u64_le(args.len() as u64);
                }
                Inst::Call(Callee::Extern(eid), args) => {
                    let k: [u8; 1] = [3u8];
                    h.update(k.as_slice());
                    h.update_u64_le(eid.raw());
                    h.update_u64_le(args.len() as u64);
                }
                Inst::CallInd(_, args) => {
                    let k: [u8; 1] = [4u8];
                    h.update(k.as_slice());
                    h.update_u64_le(args.len() as u64);
                }
            }
            h.update_u64_le(blk.body[ii].1.len() as u64);
            ii += 1usize;
        }
        match &blk.term {
            CoreTerm::Jump(e) => {
                let k: [u8; 1] = [10u8];
                h.update(k.as_slice());
                h.update_u32_le(e.to);
                h.update_u64_le(e.args.len() as u64);
            }
            CoreTerm::Branch(_, t, f) => {
                let k: [u8; 1] = [11u8];
                h.update(k.as_slice());
                h.update_u32_le(t.to);
                h.update_u32_le(f.to);
            }
            CoreTerm::Switch(_, cases, def) => {
                let k: [u8; 1] = [12u8];
                h.update(k.as_slice());
                h.update_u64_le(cases.len() as u64);
                h.update_u32_le(def.to);
            }
            CoreTerm::TailCall(Callee::Direct(fid), args) => {
                let k: [u8; 1] = [13u8];
                h.update(k.as_slice());
                h.update_u64_le(fid.raw());
                h.update_u64_le(args.len() as u64);
            }
            CoreTerm::TailCall(Callee::Extern(eid), args) => {
                let k: [u8; 1] = [14u8];
                h.update(k.as_slice());
                h.update_u64_le(eid.raw());
                h.update_u64_le(args.len() as u64);
            }
            CoreTerm::Return(vals) => {
                let k: [u8; 1] = [15u8];
                h.update(k.as_slice());
                h.update_u64_le(vals.len() as u64);
            }
            CoreTerm::Trap(tc) => {
                let k: [u8; 1] = [16u8];
                h.update(k.as_slice());
                h.update_u64_le(tc.fun.raw());
                h.update_u32_le(tc.site);
            }
        }
        bi += 1usize;
    }

    let sites = fun_arena.sites.as_slice();
    h.update_u64_le(sites.len() as u64);
    let mut si: usize = 0usize;
    while si < sites.len()
        invariant si <= sites.len()
        decreases sites.len() - si
    {
        h.update_u32_le(sites[si].0);
        h.update_u32_le(sites[si].1.blk);
        h.update_u32_le(sites[si].1.at);
        si += 1usize;
    }

    FunHash::from_digest(h.finalize())
}

/// Computes the model-interface BLAKE3 digest over signature & contract only (excluding closed body).
fn compute_core_iface_hash(fun_id: FunId, fun_arena: &FunArena<CoreDX>) -> Digest {
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_CORE_IFACE_HASH];
    h.update(tag.as_slice());
    h.update_u64_le(fun_id.raw());
    h.update_u32_le(fun_arena.arity);

    let rows = &fun_arena.spec.contract.rows;
    let flags: [u8; 2] = [
        if rows.has_div { 1u8 } else { 0u8 },
        if rows.has_trap { 1u8 } else { 0u8 },
    ];
    h.update(flags.as_slice());
    h.update_u64_le(rows.caps.len() as u64);
    let mut ci: usize = 0usize;
    while ci < rows.caps.len()
        invariant ci <= rows.caps.len()
        decreases rows.caps.len() - ci
    {
        h.update_u64_le(rows.caps[ci]);
        ci += 1usize;
    }

    h.update_u64_le(fun_arena.spec.contract.pre.len() as u64);
    h.update_u64_le(fun_arena.spec.contract.post.len() as u64);
    h.update_u64_le(fun_arena.spec.contract.exits.len() as u64);
    h.update_u64_le(fun_arena.spec.contract.ok_if.len() as u64);
    h.update_u64_le(fun_arena.spec.types.len() as u64);
    let limbs = fun_arena.spec.linear.limbs.as_slice();
    h.update_u64_le(limbs.len() as u64);
    let mut li: usize = 0usize;
    while li < limbs.len()
        invariant li <= limbs.len()
        decreases limbs.len() - li
    {
        h.update_u64_le(limbs[li]);
        li += 1usize;
    }
    h.finalize()
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `Core0View` always advertises the stable, versioned tier.
#[simp]
pub law core0_view_is_stable(v: &Core0View)
    ensures v.stability_tier().is_stable()
    by crush([Core0View::stability_tier::ensures(v)]);

/// `CORE0_VIEW_VERSION` is self-compatible.
#[simp]
pub law core0_view_version_compat_self()
    ensures CORE0_VIEW_VERSION.is_compatible_with(CORE0_VIEW_VERSION)
    by crush([ViewVersion::is_compatible_with]);

/// `CoreCalleeKind::direct_fun` returns `Some(fid)` for `Direct` and `FnRef` and `None` otherwise.
#[simp]
pub law core_callee_direct_fun_exact(fid: FunId, eid: ExternId, op: OpKey)
    ensures CoreCalleeKind::Direct(fid).direct_fun() == Option::Some(fid)
        && CoreCalleeKind::FnRef(fid).direct_fun() == Option::Some(fid)
        && CoreCalleeKind::Indirect.direct_fun() == Option::None
        && CoreCalleeKind::Extern(eid).direct_fun() == Option::None
        && CoreCalleeKind::ExtOp(op).direct_fun() == Option::None
    by crush([CoreCalleeKind::direct_fun]);
