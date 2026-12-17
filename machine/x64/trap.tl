//! x86-64 per-site out-of-line `ud2` trap stubs, `Abort(u16)` `rdi`/`rax` loading, and
//! PC-to-`(fun, site)` trap table (`machine/x64/trap.tl`).
//!
//! Implements:
//! - Unlike AArch64 (`brk #imm16`), x86-64 `ud2` (`0x0f 0x0b`) carries `imm16 == 0`; each
//!   trapping site in a function receives its own out-of-line `ud2` stub at a unique relative
//!   PC offset recorded in `TrapTable` (`LayoutWitness.trap_sites`), so the PC-to-`(fun, site)`
//!   map identifies every source site uniquely;
//! - An `Abort(code)` trap loads its 16-bit `code` into `rdi` (`mov edi, #code`, matching the
//!   `abort_code_reg = X64_RDI` and `lift(Ud2) = rtl_trap(RIP, 0, RDI)`) and optionally mirrors it
//!   into `rax` (`mov eax, #code`) before executing `ud2`;
//! - Checked operations remain in-block as `TrapIf` at every dialect and lower during layout to
//!   `jo`/`jb`/`jcc stub_off` jumping to the out-of-line `ud2` stub, verified by `layout_check`.

use crate::x64::dialect::{REG_RAX, REG_RDI};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{FunId, Tree, tree_entries_sorted};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::TrapKind;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use tcb::spec::isa::x64::decode::{X64Insn, X64Kind, decode as tcb_x64_decode};

// ---- x86-64 Trap Instruction Encoders (`ud2`, `mov edi, imm32`, `mov eax, imm32`) -------------------

/// Exact 2-byte x86-64 `ud2` instruction (`0x0f 0x0b`).
pub const X64_UD2_BYTES: [u8; 2] = [0x0fu8, 0x0bu8];

/// Primary opcode for `mov edi, imm32` (`0xb8 + 7 = 0xbf`, zero-extending into `rdi`).
pub const X64_MOV_EDI_IMM32_OP: u8 = 0xbfu8;

/// Primary opcode for `mov eax, imm32` (`0xb8 + 0 = 0xb8`, zero-extending into `rax`).
pub const X64_MOV_EAX_IMM32_OP: u8 = 0xb8u8;

/// Encodes x86-64 `ud2` (`[0x0f, 0x0b]`).
pub open(pub) fn encode_ud2_bytes() -> (bs: [u8; 2])
    ensures bs[0] == 0x0fu8 && bs[1] == 0x0bu8
{
    X64_UD2_BYTES
}

/// Encodes 5-byte `mov edi, code` (`bf <code_u32_le>`) to pass `TrapKind::Abort(code)` in `rdi`
/// (`tcb::spec::isa::x64::conv::conv().abort_code_reg == X64_RDI`).
pub open(pub) fn encode_abort_rdi_mov(code: u16) -> (bs: [u8; 5])
    ensures bs[0] == X64_MOV_EDI_IMM32_OP
        && bs[1] == u8::truncate(code)
        && bs[2] == u8::truncate(code >> 8u32)
        && bs[3] == 0u8
        && bs[4] == 0u8
{
    let _ = REG_RDI;
    [
        X64_MOV_EDI_IMM32_OP,
        u8::truncate(code),
        u8::truncate(code >> 8u32),
        0u8,
        0u8,
    ]
}

/// Encodes 5-byte `mov eax, code` (`b8 <code_u32_le>`) to mirror `TrapKind::Abort(code)` in `rax`
/// for remote/runtime abort handlers reading `rax`.
pub open(pub) fn encode_abort_rax_mov(code: u16) -> (bs: [u8; 5])
    ensures bs[0] == X64_MOV_EAX_IMM32_OP
        && bs[1] == u8::truncate(code)
        && bs[2] == u8::truncate(code >> 8u32)
        && bs[3] == 0u8
        && bs[4] == 0u8
{
    let _ = REG_RAX;
    [
        X64_MOV_EAX_IMM32_OP,
        u8::truncate(code),
        u8::truncate(code >> 8u32),
        0u8,
        0u8,
    ]
}

/// `X64_UD2_BYTES` decodes via `tcb::spec::isa::x64::decode::decode` to `X64Kind::Ud2` of length `2`.
pub law encode_ud2_decodes()
    ensures tcb_x64_decode(Seq::from(X64_UD2_BYTES), 0)
        == Option::Some((X64Insn { kind: X64Kind::Ud2, len: 2u8 }, 2))
    by decide;

// ---- Executable Trap-Site & Image Trap-Map Mirrors (`pcb::layout::isa`, `pcb::top`) -----------------

/// Executable mirror of `pcb::layout::isa::TrapSiteEntry`:
/// maps a relative `ud2` PC offset to `(fun, site, kind, imm16 == 0, abort_code)`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::isa::TrapSiteEntry)]
pub struct TrapSiteEntryX {
    /// Owning function identifier.
    pub fun: FunId,
    /// Source-level trap site index inside `fun.sites`.
    pub site: u32,
    /// Semantic trap kind reported at this site.
    pub kind: TrapKind,
    /// Hardware immediate (`0` for x86-64 `ud2`; unique stub PC identifies the site).
    pub imm16: u16,
    /// Optional `Abort(u16)` tag loaded into `rdi`/`rax` before `ud2`.
    pub abort_x0: Option<u64>,
}

/// Executable mirror of `pcb::top::ImageTrapSite` (static `vaddr`-keyed image trap table entry).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::top::ImageTrapSite)]
pub struct ImageTrapSiteX {
    /// Static virtual address of the `ud2` instruction (`slide == 0`).
    pub vaddr: u64,
    /// Hardware immediate (`0` for x86-64 `ud2`).
    pub imm16: u16,
    /// Owning function identifier.
    pub fun: FunId,
    /// Source-level trap site index inside `fun.sites`.
    pub site: u32,
    /// Semantic trap kind reported at this site.
    pub kind: TrapKind,
    /// Optional `Abort(u16)` tag loaded into `rdi`/`rax`.
    pub abort_x0: Option<u64>,
}

/// One emitted out-of-line x86-64 `ud2` trap stub appended after a function's hot basic blocks.
#[derive(Clone, Eq)]
pub struct TrapStub {
    /// Byte offset of the stub entry relative to the function's code start (`jcc` target).
    pub stub_entry_off: u32,
    /// Byte offset of the `ud2` instruction itself (`stub_entry_off` for non-abort traps, or
    /// `stub_entry_off + 5` / `stub_entry_off + 10` after `mov edi, code` [+ `mov eax, code`]).
    pub ud2_off: u32,
    /// Function-local trap-site metadata recorded in `LayoutWitness.trap_sites`.
    pub entry: TrapSiteEntryX,
    /// Emitted variable-length x86-64 stub bytes ending with `[0x0f, 0x0b]`.
    pub bytes: Vec<u8>,
}

impl Drop for TrapStub {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TrapStub {
            stub_entry_off: _,
            ud2_off: _,
            entry: _,
            bytes,
        } = self;
        let _ = bytes;
    }
}

/// Errors encountered while constructing or validating an x86-64 out-of-line trap table.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum TrapEmitErr {
    /// Two trap stubs attempted to claim the same relative `ud2` PC offset.
    DuplicateTrapPc(u32),
    /// Non-zero hardware immediate supplied for x86-64 `ud2` (must be `0`).
    NonZeroUd2Imm(u16),
    /// Stub byte offset overflowed `u32`.
    OffsetOverflow,
}

/// Per-function sorted PC-to-`(fun, site)` trap table quoting directly into `LayoutWitness.trap_sites`.
#[derive(Clone, Eq, Default)]
pub struct TrapTable {
    /// Relative `ud2` byte offset mapped to its `TrapSiteEntryX`.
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

    /// Number of recorded out-of-line `ud2` trap sites in `self`.
    pub fn len(&self) -> (n: usize)
        ensures n == self.sites.len()
    {
        self.sites.len()
    }

    /// Records an x86-64 `ud2` trap site at relative PC offset `ud2_off`, rejecting duplicates and
    /// non-zero `imm16`.
    pub fn record(&mut self, ud2_off: u32, entry: TrapSiteEntryX) -> (r: Result<(), TrapEmitErr>)
        with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures match r {
            Result::Ok(()) => entry.imm16 == 0u16 && self.sites.contains_key(&ud2_off),
            Result::Err(_) => true,
        }
    {
        if entry.imm16 != 0u16 {
            return Result::Err(TrapEmitErr::NonZeroUd2Imm(entry.imm16));
        }
        if self.sites.contains_key(&ud2_off) {
            return Result::Err(TrapEmitErr::DuplicateTrapPc(ud2_off));
        }
        let _ = self.sites.insert(ud2_off, entry);
        Result::Ok(())
    }

    /// Looks up the `TrapSiteEntryX` registered at relative `ud2` PC offset `pc_off`.
    pub fn lookup(&self, pc_off: u32) -> (r: Option<&TrapSiteEntryX>)
        requires tree_entries_sorted(self.sites.view())
        ensures r.is_some() <==> self.sites.contains_key(&pc_off)
    {
        self.sites.get(&pc_off)
    }

    /// Relocates every function-local `ud2` entry into an `ImageTrapSiteX` using function base
    /// virtual address `fun_vaddr`.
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

/// Pending in-block `TrapIf` site requesting an out-of-line `ud2` stub during x86-64 code emission.
#[derive(Copy, Clone, Eq)]
pub struct PendingTrapSite {
    /// Owning function identifier.
    pub fun: FunId,
    /// Function-local source site index.
    pub site: u32,
    /// Semantic trap kind.
    pub kind: TrapKind,
    /// Optional `Abort(u16)` code loaded into `rdi` (and `rax` when `mirror_rax` is set).
    pub abort_code: Option<u16>,
    /// Whether to also emit `mov eax, code` alongside `mov edi, code` for `Abort(u16)` stubs.
    pub mirror_rax: bool,
}

/// Builds one out-of-line x86-64 `TrapStub` starting at `stub_entry_off` (`[ud2]` for non-abort
/// traps, or `[mov edi, code, (mov eax, code)?, ud2]` for `Abort(code)`).
pub fn build_trap_stub(
    stub_entry_off: u32,
    req: PendingTrapSite,
) -> (r: Result<TrapStub, TrapEmitErr>) with Alloc
    ensures match r {
        Result::Ok(stub) => stub.stub_entry_off == stub_entry_off
            && stub.entry.imm16 == 0u16
            && stub.bytes.len() >= 2usize
            && stub.bytes.len() <= 12usize,
        Result::Err(_) => true,
    }
{
    let abort_code = match req.abort_code {
        Option::Some(c) => Option::Some(c),
        Option::None => req.kind.abort_code(),
    };
    let mut bytes: Vec<u8> = Vec::with_capacity(12usize);
    let (ud2_off, abort_x0): (u32, Option<u64>) = match abort_code {
        Option::Some(code) => {
            let mov_rdi = encode_abort_rdi_mov(code);
            for i in 0usize..5usize
                invariant bytes.len() == i
            {
                bytes.push(mov_rdi[i]);
            }
            let prefix_len: u32 = if req.mirror_rax {
                let mov_rax = encode_abort_rax_mov(code);
                for i in 0usize..5usize
                    invariant bytes.len() == 5usize + i
                {
                    bytes.push(mov_rax[i]);
                }
                10u32
            } else {
                5u32
            };
            let off = match stub_entry_off.checked_add(prefix_len) {
                Option::Some(o) => o,
                Option::None => return Result::Err(TrapEmitErr::OffsetOverflow),
            };
            if off.checked_add(2u32).is_none() {
                return Result::Err(TrapEmitErr::OffsetOverflow);
            }
            let ud2 = encode_ud2_bytes();
            bytes.push(ud2[0]);
            bytes.push(ud2[1]);
            (off, Option::Some(code as u64))
        }
        Option::None => {
            if stub_entry_off.checked_add(2u32).is_none() {
                return Result::Err(TrapEmitErr::OffsetOverflow);
            }
            let ud2 = encode_ud2_bytes();
            bytes.push(ud2[0]);
            bytes.push(ud2[1]);
            (stub_entry_off, Option::None)
        }
    };
    let entry = TrapSiteEntryX {
        fun: req.fun,
        site: req.site,
        kind: req.kind,
        imm16: 0u16,
        abort_x0,
    };
    Result::Ok(TrapStub {
        stub_entry_off,
        ud2_off,
        entry,
        bytes,
    })
}

/// Emits all pending out-of-line `ud2` stubs starting at `stubs_base_off`, populating `table`
/// and returning the emitted stubs in deterministic order.
pub fn emit_trap_stubs(
    stubs_base_off: u32,
    pending: &[PendingTrapSite],
    table: &mut TrapTable,
) -> (r: Result<Vec<TrapStub>, TrapEmitErr>) with Alloc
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
        invariant tree_entries_sorted(table.sites.view())
    {
        let stub = build_trap_stub(cursor, pending[i])?;
        table.record(stub.ud2_off, stub.entry)?;
        let stub_len = u32::truncate(stub.bytes.len());
        cursor = match cursor.checked_add(stub_len) {
            Option::Some(next) => next,
            Option::None => return Result::Err(TrapEmitErr::OffsetOverflow),
        };
        stubs.push(stub);
    }
    Result::Ok(stubs)
}

/// Verifies that every entry in `table` has `imm16 == 0` and maps its unique `ud2` PC offset
/// to a distinct `(fun, site)` pair.
pub fn verify_trap_table_distinct_pcs(table: &TrapTable) -> (ok: bool)
    requires tree_entries_sorted(table.sites.view())
    ensures true
{
    let entries = table.sites.as_slice();
    for i in 0usize..entries.len() {
        let pc_i = entries[i].0;
        let e = entries[i].1;
        if e.imm16 != 0u16 {
            return false;
        }
        for j in 0usize..i {
            if entries[j].0 == pc_i {
                return false;
            }
            if entries[j].1.fun == e.fun && entries[j].1.site == e.site {
                return false;
            }
        }
    }
    true
}
