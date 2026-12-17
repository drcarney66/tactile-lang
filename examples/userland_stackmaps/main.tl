//! End-to-end 100% userland precise stackmap & GC demonstration (`userland_stackmaps/main.tl`).
//!
//! Allocates two rooted `GcRoot` objects and two unrooted objects whose raw `u64` addresses are
//! held live in stack frames across nested calls (`outer_frame` -> `inner_frame` -> `collect`),
//! proving that the userland post-RA `StackmapPass` + AArch64 `(x29, lr)` walker preserves both
//! `GcRoot`s while sweeping both unreachable objects despite live integer false pointers.

mod format;
mod precise_gc;
mod stackmap_pass;

use crate::format::{SMAP_REC_HEADER_BYTES, record_byte_len};
use crate::precise_gc::{GcHeap, GcRoot};
use lang::bool::bool;
use lang::int::{u8, u32, u64};
use std::alloc::alloc::Alloc;

/// Pure helper validating that a record with `roots` entries is at least one record header wide
/// and remains 4-byte aligned.
pub open(pub) fn smap_layout_ok(roots: u32) -> (ok: bool)
    requires roots <= 1024u32
    ensures ok
{
    let len = record_byte_len(roots);
    len >= (SMAP_REC_HEADER_BYTES as u64) && (len % 4u64 == 0u64)
}

/// Proves `smap_layout_ok` for every valid call-site root count up to 1024.
pub law smap_layout_valid(roots: u32)
    requires roots <= 1024u32
    ensures smap_layout_ok(roots)
    by crush([smap_layout_ok, record_byte_len, SMAP_REC_HEADER_BYTES]);

/// Inner call frame holding one live `GcRoot` (`root_b`) and one deliberate integer false pointer
/// (`false_ptr_inner`) across `heap.collect()`.
fn inner_frame(
    heap: &mut GcHeap,
    outer_root_addr: u64,
    false_ptr_outer: u64,
) -> (bool, u64) with Alloc + div {
    let root_b: GcRoot = heap.alloc_root(202u64);
    let false_ptr_inner: u64 = heap.alloc_raw(902u64);
    let stats = heap.collect();

    let ok = stats.smap_entries >= 2u32
        && stats.frames_matched >= 2u32
        && stats.roots_marked == 2u32
        && stats.swept_count == 2u32
        && stats.live_after == 2u32
        && heap.is_alive(outer_root_addr)
        && heap.is_alive(root_b.obj_addr)
        && heap.tag_of(root_b.obj_addr) == 202u64
        && !heap.is_alive(false_ptr_outer)
        && !heap.is_alive(false_ptr_inner);

    let sink = root_b.obj_addr ^ false_ptr_outer ^ false_ptr_inner;
    (ok, sink)
}

/// Outer call frame holding one live `GcRoot` (`root_a`) and one deliberate integer false pointer
/// (`false_ptr_outer`) across the nested call into `inner_frame`.
fn outer_frame(heap: &mut GcHeap) -> bool with Alloc + div {
    let root_a: GcRoot = heap.alloc_root(101u64);
    let false_ptr_outer: u64 = heap.alloc_raw(901u64);
    let (ok_inner, sink) = inner_frame(heap, root_a.obj_addr, false_ptr_outer);

    ok_inner
        && heap.is_alive(root_a.obj_addr)
        && heap.tag_of(root_a.obj_addr) == 101u64
        && !heap.is_alive(false_ptr_outer)
        && sink != 0u64
}

/// Runs the two-frame precise stackmap GC test and exits with `0` on success or `1` on failure.
pub fn main() -> u8 with Alloc + div {
    let mut heap = GcHeap::new();
    if outer_frame(&mut heap) {
        0u8
    } else {
        1u8
    }
}
