//! Userland post-RA compiler pass (`[pipeline] post_ra`) emitting a custom `__TEXT,__tl_smap`
//! binary stackmap section containing precise `GcRoot` stack-slot offsets for every call site.

use compiler::passes::plugin_wire::{ExtraSection, ExtraSectionReloc, FunFrameLayout, PostRaPass};
use crate::format::{SMAP_MAGIC, SMAP_VERSION};
use lang::bool::bool;
use lang::int::{i32, i64, u8, u32, u64, usize};
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Appends `v` in little-endian byte order to `out`.
fn push_u32_le(out: &mut Vec<u8>, v: u32) with Alloc {
    out.push(u8::truncate(v));
    out.push(u8::truncate(v >> 8u32));
    out.push(u8::truncate(v >> 16u32));
    out.push(u8::truncate(v >> 24u32));
}

/// Checks whether `offs` already contains `needle`.
fn contains_i32(offs: &[i32], needle: i32) -> bool {
    for i in 0usize..offs.len() {
        if offs[i] == needle {
            return true;
        }
    }
    false
}

/// Userland post-RA pass that scans lowered call-site frame layouts for live
/// `userland_stackmaps::precise_gc::GcRoot` locals and serializes them into `__TEXT,__tl_smap`.
pub struct StackmapPass;

impl PostRaPass for StackmapPass {
    fn run_post_ra(&self, layouts: &[FunFrameLayout]) -> Result<Vec<ExtraSection>, String> with Alloc {
        let mut bytes: Vec<u8> = Vec::with_capacity(128usize);
        push_u32_le(&mut bytes, SMAP_MAGIC);
        push_u32_le(&mut bytes, SMAP_VERSION);
        push_u32_le(&mut bytes, 0u32);
        push_u32_le(&mut bytes, 0u32);

        let mut relocs: Vec<ExtraSectionReloc> = Vec::new();
        let mut entry_count: u32 = 0u32;

        for fi in 0usize..layouts.len() {
            let fl = &layouts[fi];
            for ci in 0usize..fl.call_sites.len() {
                let cs = &fl.call_sites[ci];
                let mut root_offs: Vec<i32> = Vec::new();
                for si in 0usize..cs.live_slots.len() {
                    let slot = &cs.live_slots[si];
                    if slot.type_path.as_str() == "userland_stackmaps::precise_gc::GcRoot" {
                        if !contains_i32(root_offs.as_slice(), slot.fp_offset) {
                            root_offs.push(slot.fp_offset);
                        }
                    }
                }
                if root_offs.len() > 0usize {
                    let rec_off = bytes.len() as u64;
                    relocs.push(ExtraSectionReloc {
                        offset: rec_off,
                        target_sym: fl.sym_name.clone(),
                        sub_sym: String::from_str("__tl_sect___tl_smap_start"),
                        addend: cs.ret_pc_off as i64,
                    });
                    push_u32_le(&mut bytes, 0u32);
                    push_u32_le(&mut bytes, cs.frame_bytes);
                    push_u32_le(&mut bytes, u32::truncate(root_offs.len()));
                    push_u32_le(&mut bytes, 0u32);
                    for ri in 0usize..root_offs.len() {
                        push_u32_le(&mut bytes, root_offs[ri].cast_unsigned());
                    }
                    entry_count = entry_count.saturating_add(1u32);
                }
            }
        }

        if bytes.len() >= 12usize {
            bytes.update(8usize, |b| *b = u8::truncate(entry_count));
            bytes.update(9usize, |b| *b = u8::truncate(entry_count >> 8u32));
            bytes.update(10usize, |b| *b = u8::truncate(entry_count >> 16u32));
            bytes.update(11usize, |b| *b = u8::truncate(entry_count >> 24u32));
        }

        Result::Ok(Vec::from([ExtraSection {
            segname: String::from_str("__TEXT"),
            sectname: String::from_str("__tl_smap"),
            align_log2: 3u32,
            bytes,
            relocs,
        }]))
    }
}
