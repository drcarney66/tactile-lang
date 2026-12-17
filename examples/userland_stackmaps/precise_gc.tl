//! 100% userland precise stack-walking mark-and-sweep collector (`precise_gc.tl`).
//!
//! Uses zero C GC runtime helpers: five tiny AArch64 `asm fn` primitives read `x29`, dereference
//! stack words and `__TEXT,__tl_smap` entries, and resolve the linker-synthesized section bounds
//! `__tl_sect___tl_smap_start` / `__tl_sect___tl_smap_end`. Only stack slots recorded by
//! `StackmapPass` as `userland_stackmaps::precise_gc::GcRoot` are treated as roots; raw `u64`
//! integers that happen to equal heap addresses (false pointers) are never traced.

use crate::format::{
    SMAP_HEADER_BYTES, SMAP_MAGIC, SMAP_REC_HEADER_BYTES, SMAP_VERSION, resolve_runtime_pc,
    resolve_slot_addr,
};
use derive::copy::derive;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u32, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Precisely tracked GC root handle (`#[repr(C)]` single 64-bit object address).
///
/// `StackmapPass` matches locals of type `userland_stackmaps::precise_gc::GcRoot` live across call
/// sites and records their `x29`-relative stack offsets in `__TEXT,__tl_smap`.
#[repr(C)]
#[derive(Copy, Clone, Eq)]
pub struct GcRoot {
    pub obj_addr: u64,
}

/// Reads the current AArch64 frame pointer register (`x29`).
#[target(a64)]
pub asm fn read_fp() -> (fp: u64) {
    "mov {fp:x}, x29"
}

/// Loads one 64-bit little-endian word from raw virtual address `addr`.
#[target(a64)]
pub asm fn load_u64_raw(addr: u64) -> (v: u64) {
    "ldr {v:x}, [{addr:x}]"
}

/// Loads one 32-bit little-endian word from raw virtual address `addr`.
#[target(a64)]
pub asm fn load_u32_raw(addr: u64) -> (v: u32) {
    "ldr {v:w}, [{addr:x}]"
}

/// Returns the runtime start address of the custom `__TEXT,__tl_smap` section.
#[target(a64)]
pub asm fn smap_start() -> (addr: u64) {
    "adrp {addr:x}, __tl_sect___tl_smap_start@PAGE; add {addr:x}, {addr:x}, __tl_sect___tl_smap_start@PAGEOFF"
}

/// Returns the runtime end address of the custom `__TEXT,__tl_smap` section.
#[target(a64)]
pub asm fn smap_end() -> (addr: u64) {
    "adrp {addr:x}, __tl_sect___tl_smap_end@PAGE; add {addr:x}, {addr:x}, __tl_sect___tl_smap_end@PAGEOFF"
}

/// One allocated object descriptor managed by `GcHeap`.
#[derive(Copy, Clone, Eq)]
pub struct GcObj {
    pub addr: u64,
    pub tag: u64,
    pub alive: bool,
    pub marked: bool,
}

/// Summary counters returned by `GcHeap::collect`.
#[derive(Copy, Clone, Eq)]
pub struct CollectStats {
    pub smap_entries: u32,
    pub frames_matched: u32,
    pub roots_marked: u32,
    pub swept_count: u32,
    pub live_after: u32,
}

/// Minimal deterministic heap supporting precise stackmap mark-and-sweep collection.
pub struct GcHeap {
    objs: Vec<GcObj>,
    base_addr: u64,
}

impl Drop for GcHeap {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GcHeap { objs, base_addr: _ } = self;
        let _ = objs;
    }
}

impl GcHeap {
    /// Creates an empty GC heap with pre-reserved descriptor capacity.
    pub fn new() -> GcHeap with Alloc {
        GcHeap {
            objs: Vec::with_capacity(64usize),
            base_addr: 0x0000_0007_0000_1000u64,
        }
    }

    /// Allocates an object slot and returns its raw `u64` address (NOT tracked as a `GcRoot`).
    pub fn alloc_raw(&mut self, tag: u64) -> u64 with Alloc {
        let idx = self.objs.len() as u64;
        let addr = self.base_addr.wrapping_add(idx.wrapping_mul(32u64));
        self.objs.push(GcObj { addr, tag, alive: true, marked: false });
        addr
    }

    /// Allocates an object slot and wraps its address in a tracked `GcRoot`.
    pub fn alloc_root(&mut self, tag: u64) -> GcRoot with Alloc {
        let obj_addr = self.alloc_raw(tag);
        GcRoot { obj_addr }
    }

    /// Returns `true` iff an object at `addr` exists and has not been swept.
    pub fn is_alive(&self, addr: u64) -> bool {
        for i in 0usize..self.objs.len() {
            if self.objs[i].addr == addr {
                return self.objs[i].alive;
            }
        }
        false
    }

    /// Returns the tag stored in the object at `addr`, or `0` if not found.
    pub fn tag_of(&self, addr: u64) -> u64 {
        for i in 0usize..self.objs.len() {
            if self.objs[i].addr == addr {
                return self.objs[i].tag;
            }
        }
        0u64
    }

    /// Walks the active AArch64 `(x29, lr)` call chain, matches each return PC against
    /// `__TEXT,__tl_smap`, marks every live `GcRoot` slot found, and sweeps unreachable objects.
    pub fn collect(&mut self) -> CollectStats with div {
        for i in 0usize..self.objs.len() {
            self.objs.update(i, |o| {
                o.marked = false;
            });
        }

        let base: u64 = smap_start();
        let end: u64 = smap_end();
        let hdr_len: u64 = SMAP_HEADER_BYTES as u64;
        let rec_hdr_len: u64 = SMAP_REC_HEADER_BYTES as u64;

        if end < base.wrapping_add(hdr_len) {
            return CollectStats {
                smap_entries: 0u32,
                frames_matched: 0u32,
                roots_marked: 0u32,
                swept_count: 0u32,
                live_after: 0u32,
            };
        }

        let magic: u32 = load_u32_raw(base);
        let ver: u32 = load_u32_raw(base.wrapping_add(4u64));
        let entry_count: u32 = load_u32_raw(base.wrapping_add(8u64));
        if magic != SMAP_MAGIC || ver != SMAP_VERSION {
            return CollectStats {
                smap_entries: 0u32,
                frames_matched: 0u32,
                roots_marked: 0u32,
                swept_count: 0u32,
                live_after: 0u32,
            };
        }

        let mut frames_matched: u32 = 0u32;
        let mut roots_marked: u32 = 0u32;
        let mut fp: u64 = read_fp();

        for _depth in 0usize..64usize {
            if fp == 0u64 {
                break;
            }
            let saved_fp: u64 = load_u64_raw(fp);
            let saved_lr: u64 = load_u64_raw(fp.wrapping_add(8u64));
            if saved_fp == 0u64 || saved_fp <= fp {
                break;
            }

            let mut cursor: u64 = base.wrapping_add(hdr_len);
            for _ei in 0u32..entry_count {
                if cursor.wrapping_add(rec_hdr_len) > end {
                    break;
                }
                let rel_pc_raw: u32 = load_u32_raw(cursor);
                let rel_pc = rel_pc_raw.cast_signed();
                let root_count: u32 = load_u32_raw(cursor.wrapping_add(8u64));
                let rec_len: u64 = rec_hdr_len.wrapping_add((root_count as u64).wrapping_mul(4u64));
                if cursor.wrapping_add(rec_len) > end {
                    break;
                }

                let entry_pc: u64 = resolve_runtime_pc(base, rel_pc);
                if entry_pc == saved_lr {
                    frames_matched = frames_matched.saturating_add(1u32);
                    for ri in 0u32..root_count {
                        let off_raw: u32 = load_u32_raw(
                            cursor.wrapping_add(rec_hdr_len).wrapping_add((ri as u64).wrapping_mul(4u64)),
                        );
                        let slot_addr: u64 = resolve_slot_addr(saved_fp, off_raw.cast_signed());
                        let obj_addr: u64 = load_u64_raw(slot_addr);
                        for oi in 0usize..self.objs.len() {
                            if self.objs[oi].alive
                                && self.objs[oi].addr == obj_addr
                                && !self.objs[oi].marked
                            {
                                self.objs.update(oi, |o| {
                                    o.marked = true;
                                });
                                roots_marked = roots_marked.saturating_add(1u32);
                            }
                        }
                    }
                }
                cursor = cursor.wrapping_add(rec_len);
            }
            fp = saved_fp;
        }

        let mut swept_count: u32 = 0u32;
        let mut live_after: u32 = 0u32;
        for i in 0usize..self.objs.len() {
            if self.objs[i].alive && !self.objs[i].marked {
                self.objs.update(i, |o| {
                    o.alive = false;
                });
                swept_count = swept_count.saturating_add(1u32);
            } else if self.objs[i].alive {
                live_after = live_after.saturating_add(1u32);
            }
        }

        CollectStats {
            smap_entries: entry_count,
            frames_matched,
            roots_marked,
            swept_count,
            live_after,
        }
    }
}
