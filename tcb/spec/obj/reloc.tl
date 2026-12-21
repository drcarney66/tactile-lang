//! Symbol IDs, segment/symbol carriers, static relocations, Mach-O fixups, and LE byte helpers (`tcb/spec/obj/reloc.tl`).

use lang::cmp::Ord;
use lang::ordering::Ordering;

/// Dense index into an object file's or executable image's symbol table.
#[derive(Copy)] pub struct SymId(pub u32);
impl Eq for SymId { open(pub) fn eq(&self, o: &SymId) -> bool { self.0 == o.0 } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for SymId { open(pub) fn cmp(&self, o: &SymId) -> Ordering { self.0.cmp(&o.0) } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
/// Exact equality on `SymId`.
pub open(pub) fn sym_id_eq(a: SymId, b: SymId) -> (eq: bool) ensures eq <==> (a.0 == b.0) { a.0 == b.0 }
/// Runtime page permissions of a mapped image segment (`W+X` is unrepresentable).
#[derive(Copy)]
pub enum SegPerm { RX, R, RW }
impl Eq for SegPerm { open(pub) fn eq(&self, o: &SegPerm) -> bool { match (self, o) { (SegPerm::RX, SegPerm::RX) | (SegPerm::R, SegPerm::R) | (SegPerm::RW, SegPerm::RW) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// One loadable segment of an `Image`, zero-extended in memory to `mem_size`.
pub ghost struct Segment { pub vaddr: u64, pub mem_size: u64, pub bytes: Seq<u8>, pub perm: SegPerm }
/// One symbol table entry in an `Image` (defined item or undefined foreign `libSystem` import).
pub ghost struct Symbol { pub id: SymId, pub name: Seq<u8>, pub vaddr: u64, pub size: u64, pub defined: bool }
/// Static relocation kind checked by `pcb`'s `link_check`.
#[derive(Copy)]
pub enum RelocKind { A64Call26, A64AdrpHi21, A64AddLo12, A64LdrLo12(u8), X64Pc32, X64Plt32, Abs64 }
impl Eq for RelocKind { open(pub) fn eq(&self, o: &RelocKind) -> bool { match (self, o) { (RelocKind::A64Call26, RelocKind::A64Call26) | (RelocKind::A64AdrpHi21, RelocKind::A64AdrpHi21) | (RelocKind::A64AddLo12, RelocKind::A64AddLo12) | (RelocKind::X64Pc32, RelocKind::X64Pc32) | (RelocKind::X64Plt32, RelocKind::X64Plt32) | (RelocKind::Abs64, RelocKind::Abs64) => true, (RelocKind::A64LdrLo12(a), RelocKind::A64LdrLo12(b)) => *a == *b, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// One static relocation entry in a relocatable object section.
pub ghost struct ObjReloc { pub offset: u64, pub sym: SymId, pub kind: RelocKind, pub addend: i64 }
/// One load-time pointer fixup extracted from Mach-O `LC_DYLD_CHAINED_FIXUPS`.
pub ghost enum Fixup { Rebase64 { vaddr: u64, target_vaddr: u64, addend: u64 }, Bind64 { vaddr: u64, sym: SymId, addend: i64 } }
/// Decidable pointwise equality on `Seq<u8>` (`Seq<T>` intentionally omits `Eq` in `lang`).
pub open(pub) ghost fn seq_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> (eq: bool) ensures eq ==> a.len() == b.len() { a.len() == b.len() && forall i in 0..a.len() { a[i] == b[i] } }
/// Decidable byte-by-byte equality between `Seq<u8>` and a static byte slice `&[u8]`.
pub open(pub) ghost fn seq_eq_slice(a: Seq<u8>, b: &[u8]) -> (eq: bool) ensures eq ==> a.len() == (b.len() as Nat) { a.len() == (b.len() as Nat) && forall i in 0usize..b.len() { a[i as Nat] == b[i] } }
/// Reads a little-endian `u16` from `bytes[at..at + 2]`.
pub open(pub) ghost fn read_u16_le(bytes: Seq<u8>, at: Nat) -> (res: Option<u16>) ensures res.is_some() <==> (at + 2 <= bytes.len()) { if at + 2 > bytes.len() { None } else { Some((bytes[at] as u16) | ((bytes[at + 1] as u16) << 8u32)) } }
/// Reads a little-endian `u32` from `bytes[at..at + 4]`.
pub open(pub) ghost fn read_u32_le(bytes: Seq<u8>, at: Nat) -> (res: Option<u32>) ensures res.is_some() <==> (at + 4 <= bytes.len()) { if at + 4 > bytes.len() { None } else { Some((bytes[at] as u32) | ((bytes[at + 1] as u32) << 8u32) | ((bytes[at + 2] as u32) << 16u32) | ((bytes[at + 3] as u32) << 24u32)) } }
/// Reads a little-endian `u64` from `bytes[at..at + 8]`.
pub open(pub) ghost fn read_u64_le(bytes: Seq<u8>, at: Nat) -> (res: Option<u64>) ensures res.is_some() <==> (at + 8 <= bytes.len()) { let (Some(lo), Some(hi)) = (read_u32_le(bytes, at), read_u32_le(bytes, at + 4)) else { return None; }; Some((lo as u64) | ((hi as u64) << 32u32)) }
/// Encodes `v` as an 8-byte little-endian sequence.
pub open(pub) ghost fn encode_u64_le(v: u64) -> (out: Seq<u8>) ensures out.len() == 8 { Seq::from([u8::truncate(v), u8::truncate(v >> 8u32), u8::truncate(v >> 16u32), u8::truncate(v >> 24u32), u8::truncate(v >> 32u32), u8::truncate(v >> 40u32), u8::truncate(v >> 48u32), u8::truncate(v >> 56u32)]) }
/// Overwrites `8` bytes of `buf` at `at` with little-endian `v`.
pub open(pub) ghost fn write_u64_le(buf: Seq<u8>, at: Nat, v: u64) -> (out: Option<Seq<u8>>) ensures match out { Some(s) => s.len() == buf.len() && at + 8 <= buf.len(), None => at + 8 > buf.len() } { if at + 8 > buf.len() { None } else { Some(buf[..at] ++ encode_u64_le(v) ++ buf[at + 8..]) } }
/// Reads a NUL-terminated byte string starting at `off` within `[off, limit)`.
pub open(pub) ghost fn read_cstr_bounded(bytes: Seq<u8>, off: Nat, limit: Nat) -> (res: Option<Seq<u8>>) requires off <= limit && limit <= bytes.len() ensures match res { Some(s) => s.len() < limit - off, None => true } decreases limit - off { if off >= limit { None } else if bytes[off] == 0u8 { Some(Seq::empty()) } else { match read_cstr_bounded(bytes, off + 1, limit) { Some(t) => Some(Seq::from([bytes[off]]) ++ t), None => None } } }
/// Range-checked 32-bit instruction relocation patch (never masks out-of-range offsets).
pub open(pub) ghost fn check_reloc_patch32(kind: RelocKind, orig_word: u32, site_vaddr: u64, target_vaddr: u64, addend: i64) -> (patched: Option<u32>) ensures kind == RelocKind::Abs64 ==> patched.is_none() {
    let target: Int = (target_vaddr as Int) + (addend as Int);
    if target < 0 || target > (u64::MAX as Int) { return None; }
    match kind {
        RelocKind::A64Call26 => { let d: Int = target - (site_vaddr as Int); if (d % 4) != 0 || d < -134_217_728 || d >= 134_217_728 { None } else { Some((orig_word & 0xfc00_0000u32) | (u32::narrow((d / 4).rem_euclid(67_108_864)) & 0x03ff_ffffu32)) } }
        RelocKind::A64AdrpHi21 => { let pd: Int = target.div_euclid(4096) - (site_vaddr as Int).div_euclid(4096); if pd < -1_048_576 || pd >= 1_048_576 { None } else { let raw21 = u32::narrow(pd.rem_euclid(2_097_152)) & 0x001f_ffffu32; Some((orig_word & 0x9f00_001fu32) | ((raw21 & 0x3u32) << 29u32) | (((raw21 >> 2u32) & 0x7_ffffu32) << 5u32)) } }
        RelocKind::A64AddLo12 => Some((orig_word & 0xffc0_03ffu32) | ((u32::narrow(target.rem_euclid(4096)) & 0xfffu32) << 10u32)),
        RelocKind::A64LdrLo12(scale) => if scale > 3u8 { None } else { let (gran, poff): (Int, Int) = (2.pow(scale as Nat) as Int, target.rem_euclid(4096)); if (poff % gran) != 0 { None } else { Some((orig_word & 0xffc0_03ffu32) | ((u32::narrow(poff / gran) & 0xfffu32) << 10u32)) } },
        RelocKind::X64Pc32 | RelocKind::X64Plt32 => { let d: Int = target - (site_vaddr as Int); if d < (i32::MIN as Int) || d > (i32::MAX as Int) { None } else { Some(u32::narrow(d.rem_euclid(4_294_967_296))) } }
        RelocKind::Abs64 => None,
    }
}
/// Out-of-range A64 `bl` displacements (`> 128 MiB`) are rejected rather than masked.
pub law a64_call26_rejects_out_of_range(orig: u32) ensures check_reloc_patch32(RelocKind::A64Call26, orig, 0x1000u64, 0x2000_1000u64, 0i64) == None by crush([check_reloc_patch32]);
