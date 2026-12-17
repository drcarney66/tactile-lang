//! AArch64 (A64) per-site out-of-line `brk #imm16` trap stubs, `Abort(u16)` `x0` loading, and
//! PC-to-`(fun, site)` trap table (`machine/a64/trap.tl`).
//!
//! Implements:
//! - Each trapping site in a function receives its own unique 16-bit immediate `imm16` (the
//!   function-local site index) emitted as an out-of-line `brk #imm16` stub;
//! - An `Abort(code)` trap loads its 16-bit `code` into `x0` (`movz x0, #code`) before `brk #imm16`,
//!   recording `abort_x0 = Some(code as u64)` in `TrapSiteEntryX`;
//! - Checked operations remain in-block as `TrapIf` at every dialect and lower during layout to
//!   `b.cond stub_off` jumping to the out-of-line stub, verified by `layout_check` (which
//!   refuses swapped trap immediates between two sites).

use crate::a64::dialect::REG_X0;
use crate::a64::isa::{A64Insn, a64_decode_word};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{FunId, Tree, tree_entries_sorted};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::trap::TrapKind;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::default::Default;
use std::hash::Hash;

// ---- A64 Trap Instruction Word Encoders -------------------------------------------------------------

/// Base A64 encoding for `brk #0` (`0xd420_0000`).
pub const A64_BRK_BASE_WORD: u32 = 0xd420_0000u32;

/// Base A64 encoding for `movz x0, #0` (`0xd280_0000`).
pub const A64_MOVZ_X0_BASE_WORD: u32 = 0xd280_0000u32;

/// Encodes `brk #imm16` (`0xd420_0000 | (imm16 << 5)`) for function-local site immediate `imm16`.
pub open(pub) fn encode_brk_word(imm16: u16) -> (word: u32)
    ensures (word & 0xffe0_001fu32) == A64_BRK_BASE_WORD
        && ((word >> 5u32) & 0xffffu32) == (imm16 as u32)
{
    A64_BRK_BASE_WORD | ((imm16 as u32) << 5u32)
}

/// Encodes `movz x0, #code` (`0xd280_0000 | (code << 5)`) to pass `TrapKind::Abort(code)` in `x0`.
pub open(pub) fn encode_abort_x0_movz(code: u16) -> (word: u32)
    ensures (word & 0xffe0_001fu32) == (A64_MOVZ_X0_BASE_WORD | REG_X0)
        && ((word >> 5u32) & 0xffffu32) == (code as u32)
{
    A64_MOVZ_X0_BASE_WORD | ((code as u32) << 5u32) | REG_X0
}

/// Every word emitted by `encode_brk_word(imm16)` decodes via `a64_decode_word` to
/// `A64Insn::Brk(imm16 as Nat)`.
pub law encode_brk_word_decodes(imm16: u16)
    ensures a64_decode_word(encode_brk_word(imm16) as Nat)
        == Option::Some(A64Insn::Brk(imm16 as Nat))
    by decide;

// ---- Executable Trap-Site & Image Trap-Map Mirrors (`pcb::layout::isa`, `pcb::top`) -----------------

/// Executable mirror of `pcb::layout::isa::TrapSiteEntry`:
/// maps a relative stub PC offset (`brk #imm16`) to `(fun, site, kind, imm16, abort_x0)`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::isa::TrapSiteEntry)]
pub struct TrapSiteEntryX {
    /// Owning function identifier.
    pub fun: FunId,
    /// Source-level trap site index inside `fun.sites`.
    pub site: u32,
    /// Semantic trap kind reported at this site.
    pub kind: TrapKind,
    /// Hardware immediate encoded in `brk #imm16`.
    pub imm16: u16,
    /// Optional `x0` value for `TrapKind::Abort(code)`.
    pub abort_x0: Option<u64>,
}

/// Executable mirror of `pcb::top::ImageTrapSite` (static `vaddr`-keyed image trap table entry).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::top::ImageTrapSite)]
pub struct ImageTrapSiteX {
    /// Static virtual address of the `brk #imm16` instruction (`slide == 0`).
    pub vaddr: u64,
    /// Hardware immediate encoded in `brk #imm16`.
    pub imm16: u16,
    /// Owning function identifier.
    pub fun: FunId,
    /// Source-level trap site index inside `fun`.
    pub site: u32,
    /// Semantic trap kind reported at this site.
    pub kind: TrapKind,
    /// Optional `x0` value for `TrapKind::Abort(code)`.
    pub abort_x0: Option<u64>,
}

/// One emitted out-of-line A64 trap stub appended after a function's hot basic blocks.
#[derive(Clone, Eq)]
pub struct TrapStub {
    /// Byte offset of the stub entry relative to the function's code start (`b.cond` target).
    pub stub_entry_off: u32,
    /// Byte offset of the `brk #imm16` instruction itself (equals `stub_entry_off` unless preceded
    /// by `movz x0, #code`, in which case `brk_off == stub_entry_off + 4`).
    pub brk_off: u32,
    /// Function-local trap-site metadata recorded in `LayoutWitness.trap_sites`.
    pub entry: TrapSiteEntryX,
    /// Emitted 32-bit A64 machine words (`[brk]` or `[movz x0, #code, brk]`).
    pub words: Vec<u32>,
}

impl Drop for TrapStub {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TrapStub {
            stub_entry_off: _,
            brk_off: _,
            entry: _,
            words,
        } = self;
        let _ = words;
    }
}

/// Errors encountered while constructing or validating a function's out-of-line trap table.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum TrapEmitErr {
    /// Function-local site index exceeds `u16::MAX` (`65535`).
    SiteIndexOutOfRange(u32),
    /// Two trap stubs attempted to claim the same relative PC offset.
    DuplicateTrapPc(u32),
    /// Two distinct trap sites shared the same `brk #imm16` immediate (caught by must-refuse tests).
    DuplicateImmediate(u16),
    /// Trap stub PC offset is not 4-byte aligned.
    UnalignedTrapPc(u32),
}

/// Per-function sorted PC-to-`(fun, site)` trap table quoting directly into `LayoutWitness.trap_sites`.
#[derive(Clone, Eq, Default)]
pub struct TrapTable {
    /// Relative `brk #imm16` byte offset mapped to its `TrapSiteEntryX`.
    pub sites: Tree<u32, TrapSiteEntryX>,
}

impl Drop for TrapTable {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TrapTable { sites } = self;
        let _ = sites;
    }
}

impl TrapTable {
    /// Creates an empty `TrapTable`.
    pub fn new() -> (t: TrapTable)
        ensures t.len() == 0usize && tree_entries_sorted(t.sites.view())
    {
        TrapTable { sites: Tree::new() }
    }

    /// Number of recorded out-of-line trap sites in `self`.
    pub fn len(&self) -> (n: usize)
        ensures n == self.sites.len()
    {
        self.sites.len()
    }

    /// Records a trap site at 4-byte-aligned relative PC offset `brk_off`, rejecting duplicates.
    pub fn record(&mut self, brk_off: u32, entry: TrapSiteEntryX) -> (r: Result<(), TrapEmitErr>)
        with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures match r {
            Result::Ok(()) => (brk_off % 4u32) == 0u32 && self.sites.contains_key(&brk_off),
            Result::Err(_) => true,
        }
    {
        if (brk_off % 4u32) != 0u32 {
            return Result::Err(TrapEmitErr::UnalignedTrapPc(brk_off));
        }
        if self.sites.contains_key(&brk_off) {
            return Result::Err(TrapEmitErr::DuplicateTrapPc(brk_off));
        }
        let _ = self.sites.insert(brk_off, entry);
        Result::Ok(())
    }

    /// Looks up the `TrapSiteEntryX` registered at relative `brk` PC offset `pc_off`.
    pub fn lookup(&self, pc_off: u32) -> (r: Option<&TrapSiteEntryX>)
        requires tree_entries_sorted(self.sites.view())
        ensures r.is_some() <==> self.sites.contains_key(&pc_off)
    {
        self.sites.get(&pc_off)
    }

    /// Relocates every function-local entry into an `ImageTrapSiteX` using function base virtual
    /// address `fun_vaddr`.
    pub fn to_image_sites(&self, fun_vaddr: u64) -> (out: Vec<ImageTrapSiteX>) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures out.len() == self.len()
    {
        let entries = self.sites.as_slice();
        let mut out: Vec<ImageTrapSiteX> = Vec::with_capacity(entries.len());
        for i in 0usize..entries.len()
            invariant out.len() == i
        {
            let rel_off = entries[i].0;
            let e = entries[i].1;
            out.push(ImageTrapSiteX {
                vaddr: fun_vaddr.wrapping_add(rel_off as u64),
                imm16: e.imm16,
                fun: e.fun,
                site: e.site,
                kind: e.kind,
                abort_x0: e.abort_x0,
            });
        }
        out
    }
}

/// Pending in-block `TrapIf` site requesting an out-of-line stub during A64 code emission.
#[derive(Copy, Clone, Eq)]
pub struct PendingTrapSite {
    /// Owning function identifier.
    pub fun: FunId,
    /// Function-local site index (`<= 65535`).
    pub site: u32,
    /// Semantic trap kind.
    pub kind: TrapKind,
    /// Optional `Abort(u16)` code placed into `x0`.
    pub abort_x0: Option<u16>,
}

/// Builds one out-of-line `TrapStub` starting at 4-byte-aligned `stub_entry_off` (`[movz x0, #code, brk]`
/// for `Abort(code)`, or `[brk #site]` for non-abort traps).
pub fn build_trap_stub(
    stub_entry_off: u32,
    req: PendingTrapSite,
) -> (r: Result<TrapStub, TrapEmitErr>) with Alloc
    requires (stub_entry_off % 4u32) == 0u32
    ensures match r {
        Result::Ok(stub) => stub.stub_entry_off == stub_entry_off
            && (stub.brk_off % 4u32) == 0u32
            && stub.words.len() >= 1usize
            && stub.words.len() <= 2usize,
        Result::Err(_) => true,
    }
{
    if req.site > (u16::MAX as u32) {
        return Result::Err(TrapEmitErr::SiteIndexOutOfRange(req.site));
    }
    let imm16 = u16::narrow(req.site);
    let abort_code = match req.abort_x0 {
        Option::Some(c) => Option::Some(c),
        Option::None => req.kind.abort_code(),
    };
    let mut words: Vec<u32> = Vec::with_capacity(2usize);
    let (brk_off, abort_x0_u64): (u32, Option<u64>) = match abort_code {
        Option::Some(code) => {
            words.push(encode_abort_x0_movz(code));
            words.push(encode_brk_word(imm16));
            (stub_entry_off.wrapping_add(4u32), Option::Some(code as u64))
        }
        Option::None => {
            words.push(encode_brk_word(imm16));
            (stub_entry_off, Option::None)
        }
    };
    let entry = TrapSiteEntryX {
        fun: req.fun,
        site: req.site,
        kind: req.kind,
        imm16,
        abort_x0: abort_x0_u64,
    };
    Result::Ok(TrapStub {
        stub_entry_off,
        brk_off,
        entry,
        words,
    })
}

/// Emits all pending out-of-line trap stubs starting at `stubs_base_off`, populating `table` and
/// returning the emitted stubs in deterministic order.
pub fn emit_trap_stubs(
    stubs_base_off: u32,
    pending: &[PendingTrapSite],
    table: &mut TrapTable,
) -> (r: Result<Vec<TrapStub>, TrapEmitErr>) with Alloc
    requires (stubs_base_off % 4u32) == 0u32
    requires tree_entries_sorted(table.sites.view())
    ensures tree_entries_sorted(table.sites.view())
    ensures match r {
        Result::Ok(stubs) => stubs.len() == pending.len(),
        Result::Err(_) => true,
    }
{
    let mut stubs: Vec<TrapStub> = Vec::with_capacity(pending.len());
    let mut cursor: u32 = stubs_base_off;
    for i in 0usize..pending.len()
        invariant stubs.len() == i
        invariant (cursor % 4u32) == 0u32
        invariant tree_entries_sorted(table.sites.view())
    {
        let stub = build_trap_stub(cursor, pending[i])?;
        let existing = table.sites.as_slice();
        for j in 0usize..existing.len() {
            if existing[j].1.imm16 == stub.entry.imm16 {
                return Result::Err(TrapEmitErr::DuplicateImmediate(stub.entry.imm16));
            }
        }
        table.record(stub.brk_off, stub.entry)?;
        let stub_bytes = u32::truncate(stub.words.len()) * 4u32;
        cursor = cursor.wrapping_add(stub_bytes);
        stubs.push(stub);
    }
    Result::Ok(stubs)
}

/// Checks that every site in `table` carries a distinct `brk #imm16` matching its `site` index.
pub fn verify_trap_table_distinct_imms(table: &TrapTable) -> (ok: bool)
    requires tree_entries_sorted(table.sites.view())
    ensures true
{
    let entries = table.sites.as_slice();
    for i in 0usize..entries.len() {
        let e = entries[i].1;
        if (e.imm16 as u32) != e.site {
            return false;
        }
        for j in 0usize..i {
            if entries[j].1.imm16 == e.imm16 {
                return false;
            }
        }
    }
    true
}
