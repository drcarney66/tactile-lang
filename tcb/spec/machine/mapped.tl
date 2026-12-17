//! Address-space permission map and stack-guard fault classification (`tcb/spec/machine/mapped.tl`).
//! Models `r-x`/`r`/`rw`/unmapped byte permissions: unmapped or permission-violating accesses are
//! `Fault` (never excused), ANY data access touching the stack guard with no non-guard fault is
//! `Exhausted`, and an instruction `Fetch` in the guard is always `Fault`.

use crate::spec::machine::word::{Word, word_nat};

/// Per-byte page/segment permission in the process address space (`W^X` across all variants).
pub ghost enum Perm { Unmapped, R, RW, RX }
impl Eq for Perm { open(pub) fn eq(&self, o: &Perm) -> bool { match (self, o) { (Perm::Unmapped, Perm::Unmapped) | (Perm::R, Perm::R) | (Perm::RW, Perm::RW) | (Perm::RX, Perm::RX) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Kind of memory access performed by fetch or instruction execution.
pub ghost enum AccessKind { Fetch, Load, Store }
impl Eq for AccessKind { open(pub) fn eq(&self, o: &AccessKind) -> bool { match (self, o) { (AccessKind::Fetch, AccessKind::Fetch) | (AccessKind::Load, AccessKind::Load) | (AccessKind::Store, AccessKind::Store) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Result of checking a memory access against the mapped set and stack guard.
pub ghost enum AccessCheck { Ok, Exhausted, Fault }
impl Eq for AccessCheck { open(pub) fn eq(&self, o: &AccessCheck) -> bool { match (self, o) { (AccessCheck::Ok, AccessCheck::Ok) | (AccessCheck::Exhausted, AccessCheck::Exhausted) | (AccessCheck::Fault, AccessCheck::Fault) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Half-open byte-address interval `[base, base + len)`.
pub ghost struct AddrRange { pub base: Nat, pub len: Nat }
/// Process memory mapping: per-byte permissions together with the stack and its guard below it.
pub ghost struct Mapped { pub perm_fn: ghost fn(Nat) -> Perm, pub stack: AddrRange, pub guard: AddrRange }
/// Whether `a` lies in `[r.base, r.base + r.len)`.
pub open(pub) ghost fn range_contains(r: AddrRange, a: Nat) -> (inside: bool) ensures inside <==> (r.base <= a && a < r.base + r.len) { r.base <= a && a < r.base + r.len }
/// Whether two half-open byte intervals `[a.base, a.base + a.len)` and `[b.base, b.base + b.len)` are disjoint.
pub open(pub) ghost fn ranges_disjoint(a: AddrRange, b: AddrRange) -> (disj: bool) ensures disj <==> (a.len == 0 || b.len == 0 || a.base + a.len <= b.base || b.base + b.len <= a.base) { a.len == 0 || b.len == 0 || a.base + a.len <= b.base || b.base + b.len <= a.base }
/// Whether permission `p` allows an access of `kind` (`W^X` holds across all variants).
pub open(pub) ghost fn perm_allows(p: Perm, kind: AccessKind) -> (ok: bool) ensures (p == Perm::Unmapped || (p == Perm::RX && kind == AccessKind::Store) || (p == Perm::RW && kind == AccessKind::Fetch)) ==> !ok { match (p, kind) { (Perm::RX, AccessKind::Fetch) | (Perm::R | Perm::RW | Perm::RX, AccessKind::Load) | (Perm::RW, AccessKind::Store) => true, _ => false } }
/// Permission assigned to byte address `a` in `m`.
pub open(pub) ghost fn perm_at(m: &Mapped, a: Nat) -> (p: Perm) ensures p == (m.perm_fn)(a) { (m.perm_fn)(a) }
/// Address space with all pages unmapped and the given `stack` / `guard` descriptors.
pub open(pub) ghost fn mapped_empty(stack: AddrRange, guard: AddrRange) -> (m: Mapped) ensures m.stack == stack && m.guard == guard { Mapped { perm_fn: |_a: Nat| Perm::Unmapped, stack, guard } }
/// Updates `[r.base, r.base + r.len)` in `m` to permission `p`, leaving other addresses unchanged.
pub open(pub) ghost fn map_range(m: Mapped, r: AddrRange, p: Perm) -> (out: Mapped) ensures out.stack == m.stack && out.guard == m.guard { let prev = m.perm_fn; Mapped { perm_fn: move |a: Nat| if range_contains(r, a) { p } else { prev(a) }, stack: m.stack, guard: m.guard } }
/// Unmaps `[r.base, r.base + r.len)` in `m`.
pub open(pub) ghost fn unmap_range(m: Mapped, r: AddrRange) -> (out: Mapped) ensures out.stack == m.stack && out.guard == m.guard { map_range(m, r, Perm::Unmapped) }
/// Structural invariant of a loaded address space: `guard` is `>= 4096` unmapped bytes below `RW` `stack`.
pub open(pub) ghost fn mapped_wf(m: &Mapped) -> Prop {
    m.guard.len >= 4096 && m.guard.base + m.guard.len == m.stack.base && m.stack.base + m.stack.len <= 2.pow(64)
        && (forall a: Nat { range_contains(m.guard, a) ==> perm_at(m, a) == Perm::Unmapped })
        && (forall a: Nat { range_contains(m.stack, a) ==> perm_at(m, a) == Perm::RW })
        && (forall a: Nat { a >= 2.pow(64) ==> perm_at(m, a) == Perm::Unmapped })
}
/// Classifies a `bytes`-wide access at `addr` into `Ok`, `Exhausted`, or `Fault`.
pub open(pub) ghost fn check_access(m: &Mapped, kind: AccessKind, addr: Word, bytes: Nat) -> (res: AccessCheck) ensures (kind == AccessKind::Fetch) ==> res != AccessCheck::Exhausted {
    let base = word_nat(addr);
    if base + bytes > 2.pow(64) { AccessCheck::Fault }
    else if forall i in 0..bytes { perm_allows(perm_at(m, base + i), kind) } { AccessCheck::Ok }
    else if kind != AccessKind::Fetch && (exists i in 0..bytes { range_contains(m.guard, base + i) }) && (forall i in 0..bytes { perm_allows(perm_at(m, base + i), kind) || range_contains(m.guard, base + i) }) { AccessCheck::Exhausted } else { AccessCheck::Fault }
}
/// Text mapped `Perm::RX` can never be overwritten by a data `Store`.
pub law text_rx_is_immutable() ensures !perm_allows(Perm::RX, AccessKind::Store) by crush([perm_allows]);
/// An instruction fetch in or overlapping the stack guard is always `Fault`, never `Exhausted`.
pub law fetch_in_guard_never_exhausted(m: Mapped, addr: Word, bytes: Nat) ensures check_access(&m, AccessKind::Fetch, addr, bytes) != AccessCheck::Exhausted by crush([check_access]);
