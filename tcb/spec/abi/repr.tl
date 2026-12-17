//! Value-to-bytes representation relation `Repr` over a checked `LayoutTable` (`tcb/spec/abi/repr.tl`).

use crate::spec::abi::layout_wf::{FieldList, FieldListNode, LayoutId, LayoutTable, ScalarKind, TypeLayout, TypeLayoutKind, VariantLayout, VariantList, VariantListNode, layout_get, wf_layout};
use crate::spec::obj::reloc::{read_u16_le, read_u32_le, read_u64_le};

/// Partial byte-memory view (`Some(byte)` when mapped with read permission, `None` otherwise).
pub ghost type MemView = ghost fn(u64) -> Option<u8>;
/// Canonical ABI value tree carried across exported C and imported foreign/syscall boundaries.
pub ghost enum AbiVal { Unit, Bool(bool), Word { bits: u8, val: u64 }, Char(u32), Ptr(u64), Slice { ptr: u64, len: u64, elems: Seq<AbiVal> }, Array(Seq<AbiVal>), Struct(Seq<AbiVal>), Enum { variant_ix: Nat, payload: Seq<AbiVal> } }
/// Reads `len` contiguous mapped bytes `[addr..addr + len)` from `mem`, returning `None` on wrap or unmapped bytes.
pub open(pub) ghost fn read_mem_slice(mem: MemView, addr: u64, len: Nat) -> (res: Option<Seq<u8>>) ensures match res { Some(bs) => bs.len() == len, None => true } decreases len {
    if len == 0 { Some(Seq::empty()) } else if (addr as Nat) + len > (u64::MAX as Nat) + 1 { None } else { let Some(b0) = mem(addr) else { return None; }; if len == 1 { Some(Seq::from([b0])) } else { match read_mem_slice(mem, u64::narrow((addr as Nat) + 1), (len - 1) as Nat) { Some(rest) => Some(Seq::from([b0]) ++ rest), None => None } } }
}
/// Reads an unsigned integer of `width` bytes (`0`, `1`, `2`, `4`, or `8`) in little-endian from `bytes[off..]`.
pub open(pub) ghost fn read_uint_width(bytes: Seq<u8>, off: Nat, width: u8) -> (res: Option<u64>) ensures (width == 0u8) ==> res == Some(0u64) {
    if width == 0u8 { Some(0u64) } else if width == 1u8 { if off + 1 <= bytes.len() { Some(bytes[off] as u64) } else { None } } else if width == 2u8 { match read_u16_le(bytes, off) { Some(v) => Some(v as u64), None => None } } else if width == 4u8 { match read_u32_le(bytes, off) { Some(v) => Some(v as u64), None => None } } else if width == 8u8 { read_u64_le(bytes, off) } else { None }
}
/// Exact scalar byte encoding check for `ScalarKind`.
pub open(pub) ghost fn repr_scalar(sk: ScalarKind, v: &AbiVal, bytes: Seq<u8>) -> (ok: bool) ensures (sk == ScalarKind::Unit && ok) ==> bytes.len() == 0 {
    match (sk, v) {
        (ScalarKind::Unit, AbiVal::Unit) => bytes.len() == 0,
        (ScalarKind::Bool, AbiVal::Bool(b)) => bytes.len() == 1 && bytes[0] == (if *b { 1u8 } else { 0u8 }),
        (ScalarKind::U8, AbiVal::Word { bits, val }) | (ScalarKind::I8, AbiVal::Word { bits, val }) => *bits == 8u8 && *val <= 0xffu64 && bytes.len() == 1 && (bytes[0] as u64) == *val,
        (ScalarKind::U16, AbiVal::Word { bits, val }) | (ScalarKind::I16, AbiVal::Word { bits, val }) => *bits == 16u8 && *val <= 0xffffu64 && bytes.len() == 2 && read_u16_le(bytes, 0) == Some(u16::truncate(*val)),
        (ScalarKind::U32, AbiVal::Word { bits, val }) | (ScalarKind::I32, AbiVal::Word { bits, val }) => *bits == 32u8 && *val <= 0xffff_ffffu64 && bytes.len() == 4 && read_u32_le(bytes, 0) == Some(u32::truncate(*val)),
        (ScalarKind::U64, AbiVal::Word { bits, val }) | (ScalarKind::I64, AbiVal::Word { bits, val }) => *bits == 64u8 && bytes.len() == 8 && read_u64_le(bytes, 0) == Some(*val),
        (ScalarKind::Char, AbiVal::Char(c)) => (*c <= 0x10_ffffu32) && !(*c >= 0xd800u32 && *c <= 0xdfffu32) && bytes.len() == 4 && read_u32_le(bytes, 0) == Some(*c),
        (ScalarKind::Ptr, AbiVal::Ptr(p)) => bytes.len() == 8 && read_u64_le(bytes, 0) == Some(*p),
        _ => false,
    }
}
/// Looks up variant `ix` in `vs`.
pub open(pub) ghost fn variant_at(vs: &VariantList, ix: Nat) -> (res: Option<VariantLayout>) ensures (match &vs.node { VariantListNode::Nil => res.is_none(), _ => true }) decreases vs.len { match &vs.node { VariantListNode::Nil => None, VariantListNode::Cons(v, tail) => if ix == 0 { Some(*v) } else if tail.len < vs.len { variant_at(tail, (ix - 1) as Nat) } else { None } } }
/// Structural value-to-bytes representation relation over `ty_id`.
pub open(pub) ghost fn repr_at(table: &LayoutTable, ty_id: u32, v: &AbiVal, bytes: Seq<u8>, mem: MemView) -> Prop decreases (ty_id as Nat, 1 as Nat, 0 as Nat) {
    match layout_get(table, LayoutId(ty_id)) {
        None => false,
        Some(entry) => bytes.len() == (entry.size as Nat) && match entry.kind {
            TypeLayoutKind::Scalar(sk) => repr_scalar(sk, v, bytes),
            TypeLayoutKind::Array { elem, count, stride } => elem.0 < ty_id && match v { AbiVal::Array(xs) => xs.len() == (count as Nat) && forall i: Nat { i < (count as Nat) ==> { let (lo, hi) = (i * (stride as Nat), (i + 1) * (stride as Nat)); hi <= bytes.len() && repr_at(table, elem.0, &xs[i], bytes[lo..hi], mem) } }, _ => false },
            TypeLayoutKind::Slice { elem } => elem.0 < ty_id && match (layout_get(table, elem), v) {
                (Some(ce), AbiVal::Slice { ptr, len, elems }) => {
                    let (esz, eal) = (ce.size as Nat, ce.align);
                    read_u64_le(bytes, 0) == Some(*ptr) && read_u64_le(bytes, 8) == Some(*len) && elems.len() == (*len as Nat) && eal > 0u64 && ((*ptr % eal) == 0u64) && ((*ptr as Nat) + ((*len as Nat) * esz) <= (u64::MAX as Nat) + 1)
                        && forall i: Nat { i < (*len as Nat) ==> { let ea = if esz == 0 { *ptr } else { u64::narrow((*ptr as Nat) + (i * esz)) }; match read_mem_slice(mem, ea, esz) { Some(ebs) => repr_at(table, elem.0, &elems[i], ebs, mem), None => false } } }
                }
                _ => false,
            },
            TypeLayoutKind::Struct { fields, .. } => match v { AbiVal::Struct(fvals) => fvals.len() == fields.len && repr_fields(table, ty_id, &fields, *fvals, bytes, mem), _ => false },
            TypeLayoutKind::Enum { tag_offset, tag_width, niche, variants, .. } => match v {
                AbiVal::Enum { variant_ix, payload } => match variant_at(&variants, *variant_ix) {
                    None => false,
                    Some(vl) => (if vl.uses_niche { match niche { Some(ns) => read_uint_width(bytes, ns.offset as Nat, ns.width) == Some(vl.discr), None => false } } else { tag_width == 0u8 || read_uint_width(bytes, tag_offset as Nat, tag_width) == Some(vl.discr) })
                        && match vl.payload { None => payload.len() == 0, Some(pty) => pty.0 < ty_id && payload.len() == 1 && match layout_get(table, pty) { None => false, Some(pe) => { let (lo, psz) = (vl.payload_offset as Nat, pe.size as Nat); lo + psz <= bytes.len() && repr_at(table, pty.0, &payload[0], bytes[lo..lo + psz], mem) } } },
                },
                _ => false,
            },
        },
    }
}
/// Checks every struct field in `fs` against its logical value in `fvals`.
pub open(pub) ghost fn repr_fields(table: &LayoutTable, parent_id: u32, fs: &FieldList, fvals: Seq<AbiVal>, bytes: Seq<u8>, mem: MemView) -> Prop decreases (parent_id as Nat, 0 as Nat, fs.len) {
    match &fs.node { FieldListNode::Nil => fs.len == 0, FieldListNode::Cons(f, tail) => tail.len < fs.len && f.ty.0 < parent_id && (f.field_ix as Nat) < fvals.len() && match layout_get(table, f.ty) { None => false, Some(ce) => { let (lo, csz) = (f.offset as Nat, ce.size as Nat); lo + csz <= bytes.len() && repr_at(table, f.ty.0, &fvals[f.field_ix as Nat], bytes[lo..lo + csz], mem) && repr_fields(table, parent_id, tail, fvals, bytes, mem) } } }
}
/// Top-level `Repr` predicate over a checked `LayoutTable`.
pub open(pub) ghost fn Repr(table: &LayoutTable, ty: LayoutId, v: &AbiVal, bytes: Seq<u8>, mem: MemView) -> Prop { wf_layout(table) && repr_at(table, ty.0, v, bytes, mem) }
/// Convenience wrapper stating `v` of type `ty` is represented in memory at `addr` (properly aligned).
pub open(pub) ghost fn repr_in_mem(table: &LayoutTable, ty: LayoutId, v: &AbiVal, addr: u64, mem: MemView) -> Prop { wf_layout(table) && match layout_get(table, ty) { None => false, Some(e) => e.align > 0u64 && ((addr % e.align) == 0u64) && match read_mem_slice(mem, addr, e.size as Nat) { Some(bs) => repr_at(table, ty.0, v, bs, mem), None => false } } }
/// Every value satisfying `Repr` encodes into the exact byte size recorded in `LayoutTable`.
pub law repr_byte_len_matches_layout(table: LayoutTable, ty: LayoutId, e: TypeLayout, v: AbiVal, bs: Seq<u8>, mem: MemView) requires Repr(&table, ty, &v, bs, mem) && layout_get(&table, ty) == Some(e) ensures bs.len() == (e.size as Nat) by crush([Repr, repr_at]);
