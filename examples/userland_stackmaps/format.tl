//! Deterministic binary stackmap section format (`__TEXT,__tl_smap`) shared between the
//! userland post-RA compiler pass (`stackmap_pass.tl`) and the userland precise GC runtime
//! (`precise_gc.tl`).
//!
//! Section header (`SMAP_HEADER_BYTES = 16`):
//!   `[0..4]`   `magic: u32`       = `SMAP_MAGIC` (`"SMAP"` = `0x534d_4150`)
//!   `[4..8]`   `version: u32`     = `SMAP_VERSION` (`1`)
//!   `[8..12]`  `entry_count: u32` = number of call-site records following the header
//!   `[12..16]` `reserved: u32`    = `0`
//!
//! Per-call-site record (`SMAP_REC_HEADER_BYTES = 16` + `root_count * 4` bytes):
//!   `[0..4]`   `rel_pc_off: i32`  = signed byte delta from `__tl_sect___tl_smap_start` to return PC
//!   `[4..8]`   `frame_bytes: u32` = stack frame size in bytes
//!   `[8..12]`  `root_count: u32`  = number of `GcRoot` stack slots live at this call site
//!   `[12..16]` `reserved: u32`    = `0`
//!   `[16..]`   `fp_offs: [i32; root_count]` = little-endian signed byte offsets from `x29` (`fp`)

use lang::int::{i32, i64, u32, u64, usize};

/// Four-byte little-endian magic identifying a Tactile userland stackmap section (`"SMAP"`).
pub const SMAP_MAGIC: u32 = 0x534d_4150u32;

/// Stackmap binary wire format version.
pub const SMAP_VERSION: u32 = 1u32;

/// Fixed byte length of the stackmap section header (`magic`, `version`, `entry_count`, `reserved`).
pub const SMAP_HEADER_BYTES: usize = 16usize;

/// Fixed byte length of each call-site record header before its `i32` FP-offset array.
pub const SMAP_REC_HEADER_BYTES: usize = 16usize;

/// Total byte length of one call-site record carrying `root_count` `i32` root offsets.
pub open(pub) fn record_byte_len(root_count: u32) -> (len: u64)
    requires root_count <= 1024u32
    ensures len == 16u64 + (root_count as u64) * 4u64
{
    16u64 + (root_count as u64) * 4u64
}

/// Resolves a signed 32-bit section-relative return-PC offset against `__tl_sect___tl_smap_start`.
///
/// Sign-extends `rel_off: i32` to `i64` before wrapping addition so negative offsets (e.g.,
/// `__TEXT,__text` placed before `__TEXT,__tl_smap`) compute the exact runtime return PC.
pub open(pub) fn resolve_runtime_pc(section_base: u64, rel_off: i32) -> (pc: u64)
    ensures pc == section_base.wrapping_add((rel_off as i64).cast_unsigned())
{
    section_base.wrapping_add((rel_off as i64).cast_unsigned())
}

/// Resolves a signed 32-bit `x29` (`fp`)-relative stack slot offset to its runtime stack address.
pub open(pub) fn resolve_slot_addr(frame_fp: u64, fp_off: i32) -> (addr: u64)
    ensures addr == frame_fp.wrapping_add((fp_off as i64).cast_unsigned())
{
    frame_fp.wrapping_add((fp_off as i64).cast_unsigned())
}

/// Every valid call-site record length is 4-byte aligned.
pub law record_len_aligned_4(root_count: u32)
    requires root_count <= 1024u32
    ensures record_byte_len(root_count) % 4u64 == 0u64
    by crush([record_byte_len]);

/// Both the section header and per-record header are non-empty 16-byte descriptors.
pub law header_size_nonzero()
    ensures SMAP_HEADER_BYTES == 16usize
        && SMAP_REC_HEADER_BYTES == 16usize
        && SMAP_HEADER_BYTES > 0usize
    by crush([SMAP_HEADER_BYTES, SMAP_REC_HEADER_BYTES]);

/// A zero FP offset resolves directly to the frame pointer `frame_fp`.
pub law resolve_slot_zero_is_fp(frame_fp: u64)
    ensures resolve_slot_addr(frame_fp, 0i32) == frame_fp
    by crush([resolve_slot_addr]);
