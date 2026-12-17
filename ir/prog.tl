//! Program-level executable IR mirrors (`ExternSig`, `ProgArena<D>`, `NatInf`, `BoundaryLoc`,
//! `MachIface`, and sorted `MachIfaces`) (`ir/prog.tl`).
//!
//! Hand-written executable mirrors of `pcb/blk/syntax.tl` (`ExternSig`, `Prog`) and `pcb/check.tl`
//! (`NatInf`, `BoundaryLoc`, `MachIface`, and callee interface map `Tree<FunId, MachIface>`).
//!
//! Every mirror carries `#[derive(Quote)]` + `#[quote_of(pcb::..)]` checked 1-to-1 against its
//! `pcb` ghost counterpart; `MachIfaces` maintains its strictly-sorted `Vec<(FunId, MachIface)>`
//! invariant and quotes directly to balanced `pcb::tree::Tree<FunId, MachIface>`.

use crate::dialect::{BitSet, Dialect, ExtRef, ExternId, FunId, Tree, tree_entries_sorted};
use crate::fun::{Clause, Contract, FunArena};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use std::mem::replace;
use tactics_api::attrs::simp;

// ---- `ExternSig` & `ProgArena<D>` (`pcb/blk/syntax.tl` Exec Mirrors) --------------------------------

/// Executable mirror of `pcb::blk::syntax::ExternSig` (imported foreign or syscall signature).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::ExternSig)]
pub struct ExternSig {
    /// Expected argument count of the extern call.
    pub arity: u32,
    /// Whether the extern mints linear permission tokens (requiring `SpecOp::FreshTok`).
    pub returns_token: bool,
    /// Assumed or verified contract of the extern operation.
    pub contract: Contract,
    /// Digest reference to the ghost answer function `g_e(trace, args)` witnessing `ext_satisfiable`.
    pub answer: ExtRef,
}

impl Drop for ExternSig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExternSig { arity: _, returns_token: _, contract, answer: _ } = self;
        let _ = contract;
    }
}

impl ExternSig {
    /// Constructs an `ExternSig` from `(arity, returns_token, contract, answer)`.
    pub fn new(
        arity: u32,
        returns_token: bool,
        contract: Contract,
        answer: ExtRef,
    ) -> (sig: ExternSig)
        ensures sig.arity == arity
            && sig.returns_token == returns_token
            && sig.answer == answer
    {
        ExternSig { arity, returns_token, contract, answer }
    }
}

/// Executable whole-program arena mirroring `pcb::blk::syntax::Prog<D>`.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::Prog)]
pub struct ProgArena<D: Dialect> {
    /// Sorted map of internal `FunId`s to dialect function arenas (quoted to `pcb::tree::Tree`).
    pub funs: Tree<FunId, FunArena<D>>,
    /// Sorted map of imported `ExternId`s to extern signatures (quoted to `pcb::tree::Tree`).
    pub externs: Tree<ExternId, ExternSig>,
}

impl<D: Dialect> Drop for ProgArena<D> {
    effect E = Alloc + D::ValX::Drop + D::SpecX::Drop;

    fn drop(self) with Alloc + D::ValX::Drop + D::SpecX::Drop {
        let ProgArena { funs, externs } = self;
        let _ = (funs, externs);
    }
}

impl<D: Dialect> Default for ProgArena<D> {
    fn default() -> (p: ProgArena<D>)
        ensures p.fun_count() == 0usize && p.extern_count() == 0usize
    {
        ProgArena::new()
    }
}

impl<D: Dialect> ProgArena<D> {
    /// Constructs an empty `ProgArena<D>` without allocating.
    pub fn new() -> (p: ProgArena<D>)
        ensures p.fun_count() == 0usize && p.extern_count() == 0usize
    {
        ProgArena {
            funs: Tree::new(),
            externs: Tree::new(),
        }
    }

    /// Number of internal functions stored in `self.funs`.
    pub fn fun_count(&self) -> (n: usize)
        ensures n == self.funs.len()
    {
        self.funs.len()
    }

    /// Number of imported extern signatures stored in `self.externs`.
    pub fn extern_count(&self) -> (n: usize)
        ensures n == self.externs.len()
    {
        self.externs.len()
    }

    /// Looks up internal function `id` in `self.funs`.
    pub fn get_fun(&self, id: FunId) -> (r: Option<&FunArena<D>>)
        requires tree_entries_sorted(self.funs.view())
        ensures r.is_some() <==> self.funs.contains_key(&id)
    {
        self.funs.get(&id)
    }

    /// Whether internal function `id` is defined in `self.funs`.
    pub fn has_fun(&self, id: FunId) -> (present: bool)
        requires tree_entries_sorted(self.funs.view())
        ensures present <==> self.funs.contains_key(&id)
    {
        self.funs.contains_key(&id)
    }

    /// Inserts or replaces internal function `id -> f` in `self.funs`.
    pub fn insert_fun(&mut self, id: FunId, f: FunArena<D>) -> (prev: Option<FunArena<D>>)
        with Alloc
        requires tree_entries_sorted(self.funs.view())
        ensures tree_entries_sorted(self.funs.view())
        ensures self.funs.contains_key(&id)
    {
        self.funs.insert(id, f)
    }

    /// Looks up imported extern signature `id` in `self.externs`.
    pub fn get_extern(&self, id: ExternId) -> (r: Option<&ExternSig>)
        requires tree_entries_sorted(self.externs.view())
        ensures r.is_some() <==> self.externs.contains_key(&id)
    {
        self.externs.get(&id)
    }

    /// Inserts or replaces imported extern signature `id -> sig` in `self.externs`.
    pub fn insert_extern(&mut self, id: ExternId, sig: ExternSig) -> (prev: Option<ExternSig>)
        with Alloc
        requires tree_entries_sorted(self.externs.view())
        ensures tree_entries_sorted(self.externs.view())
        ensures self.externs.contains_key(&id)
    {
        self.externs.insert(id, sig)
    }

    /// Collects all defined `FunId`s in ascending canonical order.
    pub fn fun_ids(&self) -> (ids: Vec<FunId>) with Alloc
        requires tree_entries_sorted(self.funs.view())
        ensures ids.len() == self.fun_count()
    {
        let funs = self.funs.as_slice();
        let mut ids: Vec<FunId> = Vec::with_capacity(funs.len());
        for i in 0usize..funs.len()
            invariant ids.len() == i
        {
            ids.push(funs[i].0);
        }
        ids
    }
}

// ---- `NatInf`, `BoundaryLoc`, `MachIface`, and Sorted `MachIfaces` (`pcb/check.tl` Mirrors) ---------

/// Executable mirror of `pcb::check::NatInf` (extended natural bound for `stack_bound`).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::check::NatInf)]
pub enum NatInf {
    /// Finite stack bound in bytes.
    Fin(u64),
    /// Unbounded / recursive bound (`∞`).
    Inf,
}

impl Default for NatInf {
    open(pub) fn default() -> (n: NatInf)
        ensures n == NatInf::Fin(0u64)
    {
        NatInf::Fin(0u64)
    }
}

impl NatInf {
    /// Whether `self` is finite (`NatInf::Fin(_)`).
    pub open(pub) fn is_finite(self) -> bool {
        match self {
            NatInf::Fin(_) => true,
            NatInf::Inf => false,
        }
    }

    /// Saturating addition on `NatInf` (`Inf` absorbs any operand; overflowing `u64` saturates to `Inf`).
    pub open(pub) fn add(self, other: NatInf) -> (sum: NatInf)
        ensures match (self, other) {
            (NatInf::Fin(a), NatInf::Fin(b)) => match a.checked_add(b) {
                Option::Some(s) => sum == NatInf::Fin(s),
                Option::None => sum == NatInf::Inf,
            },
            _ => sum == NatInf::Inf,
        }
    {
        match (self, other) {
            (NatInf::Fin(a), NatInf::Fin(b)) => match a.checked_add(b) {
                Option::Some(s) => NatInf::Fin(s),
                Option::None => NatInf::Inf,
            },
            _ => NatInf::Inf,
        }
    }

    /// Maximum of two `NatInf` bounds (`Inf` is top).
    pub open(pub) fn max(self, other: NatInf) -> (m: NatInf)
        ensures match (self, other) {
            (NatInf::Fin(a), NatInf::Fin(b)) => m == NatInf::Fin(if a >= b { a } else { b }),
            _ => m == NatInf::Inf,
        }
    {
        match (self, other) {
            (NatInf::Fin(a), NatInf::Fin(b)) => NatInf::Fin(if a >= b { a } else { b }),
            _ => NatInf::Inf,
        }
    }
}

/// Executable mirror of `pcb::check::BoundaryLoc` (ABI placement for one argument or return slot).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::check::BoundaryLoc)]
pub enum BoundaryLoc {
    /// Physical or ABI register index.
    Reg(u32),
    /// Caller/frame stack slot `(byte_offset, byte_size)`.
    StackSlot(u32, u32),
    /// Indirect pointer in register `(reg_index, byte_size)` for large aggregates.
    IndPtr(u32, u32),
    /// Erased linear ghost token at the ABI boundary.
    Ghost,
}

/// Executable mirror of `pcb::check::MachIface`.
///
/// Field layout matches `pcb::check::MachIface` 1-to-1 in exact order so `#[derive(Quote)]`
/// verifies shape fidelity and quotes directly to the kernel `MachIface` literal.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::check::MachIface)]
pub struct MachIface {
    /// Logical entry parameter count.
    pub arity: u32,
    /// Logical return value count.
    pub ret_arity: u32,
    /// Entry `requires` clauses evaluated over canonical Core arguments and trace.
    pub pre_clauses: Vec<Clause>,
    /// Boundary argument locations under the ISA calling convention.
    pub arg_locs: Vec<BoundaryLoc>,
    /// Boundary return locations under the ISA calling convention.
    pub ret_locs: Vec<BoundaryLoc>,
    /// Packed bitset of callee-saved registers/slots.
    pub callee_saved: BitSet,
    /// Packed region/capability memory footprint mask.
    pub footprint: BitSet,
    /// Certified local stack frame bound (`NatInf::Inf` if unbounded).
    pub stack_bound: NatInf,
    /// Content digest of the function's public model contract.
    pub contract_hash: u64,
    /// Whether this function is exported under the canonical platform ABI.
    pub exported: bool,
    /// ABI convention selector (`0` = canonical platform ABI; `> 0` = internal convention).
    pub abi_id: u64,
}

impl Drop for MachIface {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MachIface {
            arity: _,
            ret_arity: _,
            pre_clauses,
            arg_locs,
            ret_locs,
            callee_saved,
            footprint,
            stack_bound: _,
            contract_hash: _,
            exported: _,
            abi_id: _,
        } = self;
        let _ = (pre_clauses, arg_locs, ret_locs, callee_saved, footprint);
    }
}

impl MachIface {
    /// Whether this interface describes a canonical exported entry point (`exported && abi_id == 0`).
    pub open(pub) fn is_canonical_exported(&self) -> bool {
        self.exported && self.abi_id == 0u64
    }

    /// Structural comparison of the machine-level ABI fields of `self` and `other`
    /// (mirroring `pcb::check::MachIface::abi_beq`).
    pub fn abi_eq(&self, other: &MachIface) -> (eq: bool)
        ensures eq <==> (self.arity == other.arity
            && self.ret_arity == other.ret_arity
            && self.arg_locs == other.arg_locs
            && self.ret_locs == other.ret_locs
            && self.callee_saved == other.callee_saved
            && self.footprint == other.footprint
            && self.stack_bound == other.stack_bound
            && self.contract_hash == other.contract_hash
            && self.exported == other.exported
            && self.abi_id == other.abi_id)
    {
        self.arity == other.arity
            && self.ret_arity == other.ret_arity
            && self.arg_locs == other.arg_locs
            && self.ret_locs == other.ret_locs
            && self.callee_saved == other.callee_saved
            && self.footprint == other.footprint
            && self.stack_bound == other.stack_bound
            && self.contract_hash == other.contract_hash
            && self.exported == other.exported
            && self.abi_id == other.abi_id
    }
}

/// Ghost predicate asserting that `(FunId, MachIface)` entries are strictly sorted by `FunId`,
/// guaranteeing duplicate-free balanced BST quoting to `pcb::tree::Tree<FunId, MachIface>`.
pub open(pub) ghost fn mach_ifaces_sorted(entries: Seq<(FunId, MachIface)>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < entries.len()) ==> entries.index_at(i).0 < entries.index_at(j).0
    }
}

/// Ghost lookup of `id` in a `MachIfaces` sequence.
pub open(pub) ghost fn mach_ifaces_lookup(
    entries: Seq<(FunId, MachIface)>,
    id: FunId,
) -> Option<MachIface>
    decreases entries.len()
{
    if entries.len() == 0 {
        Option::None
    } else if entries.index_at(0).0 == id {
        Option::Some(entries.index_at(0).1)
    } else {
        mach_ifaces_lookup(entries.subrange(1, entries.len()), id)
    }
}

/// Callee machine-interface table sorted strictly by `FunId`.
///
/// Backed by a private sorted `Vec<(FunId, MachIface)>` with struct invariant `mach_ifaces_sorted`
/// and annotated with `#[derive(Quote)]` + `#[quote_of(pcb::tree::Tree)]` so `door` quotes it
/// directly into a balanced `pcb::tree::Tree<FunId, MachIface>` literal.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::tree::Tree)]
pub struct MachIfaces {
    entries: Vec<(FunId, MachIface)>,
} invariant {
    mach_ifaces_sorted(self.entries.view())
}

impl View for MachIfaces {
    ghost type V = Seq<(FunId, MachIface)>;

    ghost fn view(&self) -> Seq<(FunId, MachIface)> {
        self.entries.view()
    }
}

impl Drop for MachIfaces {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MachIfaces { entries } = self;
        let _ = entries;
    }
}

impl Default for MachIfaces {
    fn default() -> (m: MachIfaces)
        ensures m.len() == 0usize && m.view() == Seq::empty()
    {
        MachIfaces::new()
    }
}

impl MachIfaces {
    /// Creates an empty `MachIfaces` table without allocating.
    pub fn new() -> (m: MachIfaces)
        ensures m.len() == 0usize && m.view() == Seq::empty()
    {
        MachIfaces { entries: Vec::new() }
    }

    /// Wraps an already strictly-sorted `Vec<(FunId, MachIface)>` as a `MachIfaces` table.
    pub fn from_sorted(entries: Vec<(FunId, MachIface)>) -> (m: MachIfaces)
        requires mach_ifaces_sorted(entries.view())
        ensures m.view() == entries.view()
    {
        MachIfaces { entries }
    }

    /// Number of callee interfaces recorded in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.entries.len()
    }

    /// Whether `self` holds zero callee interfaces.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.entries.len() == 0usize
    }

    /// Borrows the strictly-sorted `(FunId, MachIface)` entries as a slice.
    pub fn as_slice(&self) -> (s: &[(FunId, MachIface)])
        ensures s.view() == self.view()
    {
        self.entries.as_slice()
    }

    /// Binary-search lookup of callee `id` in `self`.
    pub fn get(&self, id: FunId) -> (r: Option<&MachIface>)
        ensures match r {
            Option::Some(mi) => mach_ifaces_lookup(self.view(), id) == Option::Some(*mi),
            Option::None => mach_ifaces_lookup(self.view(), id) == Option::None,
        }
    {
        let entries = self.entries.as_slice();
        let mut lo: usize = 0usize;
        let mut hi: usize = entries.len();
        while lo < hi
            invariant lo <= hi && hi <= entries.len()
            invariant forall i in 0usize..lo { entries[i].0 < id }
            invariant forall j in hi..entries.len() { id < entries[j].0 }
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match entries[mid].0.cmp(&id) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Option::Some(&entries[mid].1),
            }
        }
        Option::None
    }

    /// Whether callee `id` is recorded in `self`.
    pub fn contains(&self, id: FunId) -> (present: bool)
        ensures present <==> self.get(id).is_some()
    {
        self.get(id).is_some()
    }

    /// Inserts or replaces `(id, iface)` while maintaining strict `FunId` sort order, returning
    /// the previously bound `MachIface` if `id` already existed.
    pub fn insert(&mut self, id: FunId, iface: MachIface) -> (prev: Option<MachIface>) with Alloc
        ensures mach_ifaces_lookup(self.view(), id) == Option::Some(iface)
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.entries.len();
        while lo < hi
            invariant lo <= hi && hi <= self.entries.len()
            invariant forall i in 0usize..lo { self.entries[i].0 < id }
            invariant forall j in hi..self.entries.len() { id < self.entries[j].0 }
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.entries[mid].0.cmp(&id) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => {
                    let old_iface = self.entries.update(mid, |entry| replace(&mut entry.1, iface));
                    return Option::Some(old_iface);
                }
            }
        }
        self.entries.insert(lo, (id, iface));
        Option::None
    }

    /// Clones `self`'s sorted entries into a generic `Tree<FunId, MachIface>`.
    pub fn to_tree(&self) -> (t: Tree<FunId, MachIface>) with Alloc
        ensures t.view() == self.view() && tree_entries_sorted(t.view())
    {
        let src = self.entries.as_slice();
        let mut out: Vec<(FunId, MachIface)> = Vec::with_capacity(src.len());
        for i in 0usize..src.len()
            invariant out.len() == i
            invariant out.view() == self.view().subrange(0, i as Nat)
        {
            out.push((src[i].0, src[i].1.clone()));
        }
        Tree::from_sorted(out)
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `NatInf::add` is commutative.
pub law nat_inf_add_comm(a: NatInf, b: NatInf)
    ensures a.add(b) == b.add(a)
    by crush([NatInf::add]);

/// `NatInf::max` is idempotent.
#[simp]
pub law nat_inf_max_idem(a: NatInf)
    ensures a.max(a) == a
    by crush([NatInf::max]);

/// `ProgArena::new()` has zero functions and zero externs.
#[simp]
pub law prog_arena_new_empty<D: Dialect>()
    ensures ProgArena::<D>::new().fun_count() == 0usize
        && ProgArena::<D>::new().extern_count() == 0usize
    by crush([ProgArena::<D>::new::ensures()]);

/// `MachIfaces::new()` is empty.
#[simp]
pub law mach_ifaces_new_empty()
    ensures MachIfaces::new().len() == 0usize
    by crush([MachIfaces::new::ensures()]);

/// Strictly sorted `MachIfaces` entries have pairwise distinct `FunId` keys.
pub law mach_ifaces_sorted_unique(entries: Seq<(FunId, MachIface)>, i: Nat, j: Nat)
    requires mach_ifaces_sorted(entries) && i < entries.len() && j < entries.len() && i != j
    ensures entries.index_at(i).0 != entries.index_at(j).0
    by crush([mach_ifaces_sorted, FunId::cmp_eq]);
