//! Kernel-verified A64 4 KB stride stack-clash probe soundness theorems
//! (`machine/a64/probe_sound.tl`).
//!
//! Binds every machine-checked theorem in `machine/lean/Probe.lean` (`{propext, Quot.sound}`
//! only, 0 `sorry`, `numNested == 0`) 1-to-1 via `#[kernel("Machine...")]` (`machine/lock.toml` `[theorems] probe`).
//!
//! 100% ghost-only: zero executable items.

use crate::a64::dialect::{A64PhysD, A64PhysOp, A64PhysSt, a64_phys_step_op, in_stack_guard};
use crate::a64::isa::{A64Insn, a64_decode_word};
use crate::a64::probes::{
    PROBE_STRIDE, PROBE_WORD_BNE_LOOP, PROBE_WORD_STR_SP, PROBE_WORD_SUB_SP, PROBE_WORD_SUBS_X9,
    ProbeOutcome, a64_probe_loop_insns, addr_in_guard, probe_loop_count, probe_loop_run,
    probe_page_addrs, probe_prologue_run, probe_rem_bytes, strictly_descending,
};
use crate::a64::ra::{A64_GUARD_MIN, RaWitness, ra_check_fun};
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;
use pcb::blk::syntax::Fun;
use pcb::check::MachIface;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::Val;
use pcb::dialect::{FunId, Step};
use pcb::sim::witness::SimWitness;
use pcb::tree::Tree;

// ---- Decode Verification & Decomposition Lemmas (`Probe.lean`) -----------------------------------

/// **Decode Verification of the A64 Probe Loop (`Machine.a64_probe_loop_decode_sound`):**
/// The 4 encoded machine words decode via `a64_decode_word` to the exact 4 instructions of
/// `a64_probe_loop_insns()` (`sub sp, sp, #1, lsl #12; str xzr, [sp]; subs x9, x9, #1; b.ne -3`).
#[kernel("Machine.a64_probe_loop_decode_sound")]
pub law a64_probe_loop_decode_sound()
    ensures a64_probe_loop_insns().len() == 4
        && a64_decode_word(PROBE_WORD_SUB_SP) == Option::Some(a64_probe_loop_insns().index_at(0))
        && a64_decode_word(PROBE_WORD_STR_SP) == Option::Some(a64_probe_loop_insns().index_at(1))
        && a64_decode_word(PROBE_WORD_SUBS_X9) == Option::Some(a64_probe_loop_insns().index_at(2))
        && a64_decode_word(PROBE_WORD_BNE_LOOP) == Option::Some(a64_probe_loop_insns().index_at(3));

/// Exact page-stride decomposition `probe_loop_count(n) * 4096 + probe_rem_bytes(n) == n`
/// (`Machine.probe_decomp`).
#[kernel("Machine.probe_decomp")]
pub law probe_decomp(frame_bytes: Nat)
    ensures probe_loop_count(frame_bytes) * PROBE_STRIDE + probe_rem_bytes(frame_bytes)
        == frame_bytes;

/// Sub-page remainder bound `probe_rem_bytes(frame_bytes) < PROBE_STRIDE` (`Machine.probeRemBytes_lt`).
#[kernel("Machine.probeRemBytes_lt")]
pub law probe_rem_bytes_lt(frame_bytes: Nat)
    ensures probe_rem_bytes(frame_bytes) < PROBE_STRIDE;

// ---- Guard Non-Skip Arithmetic & `A64PhysD` Bridge (`Probe.lean`) -----------------------------------

/// Any positive-size touch at `addr_in_guard(st, addr)` triggers `in_stack_guard == true`
/// (`Machine.inStackGuard_of_addrInGuard`).
#[kernel("Machine.inStackGuard_of_addrInGuard")]
pub law in_stack_guard_of_addr_in_guard(st: A64PhysSt, addr: Nat, sz: Nat)
    requires 0 < sz
    requires addr_in_guard(st, addr)
    ensures in_stack_guard(st, addr, sz) == true;

/// An `addr_in_guard` probe touch steps to `Step::Exhausted` in `A64PhysD`
/// (`Machine.probe_touch_phys_exhausts`).
#[kernel("Machine.probe_touch_phys_exhausts")]
pub law probe_touch_phys_exhausts<X: Exts>(st: A64PhysSt, addr: Nat)
    requires addr_in_guard(st, addr)
    ensures a64_phys_step_op::<X>(
        A64PhysOp::ProbeTouch(8),
        Seq::singleton(Val::Ptr(addr)),
        st,
    ) == Step::Exhausted;

/// A touch strictly at or above `st.guard_base + st.guard_len` does not hit the guard
/// (`Machine.inStackGuard_false_above`).
#[kernel("Machine.inStackGuard_false_above")]
pub law in_stack_guard_false_above(st: A64PhysSt, addr: Nat, sz: Nat)
    requires st.guard_base + st.guard_len <= addr
    ensures in_stack_guard(st, addr, sz) == false;

/// A mapped-stack probe touch succeeds with `Step::Next([Val::Unit], st)` in `A64PhysD`
/// (`Machine.probe_touch_phys_ok`).
#[kernel("Machine.probe_touch_phys_ok")]
pub law probe_touch_phys_ok<X: Exts>(st: A64PhysSt, addr: Nat)
    requires st.guard_base + st.guard_len <= addr
    ensures a64_phys_step_op::<X>(
        A64PhysOp::ProbeTouch(8),
        Seq::singleton(Val::Ptr(addr)),
        st,
    ) == Step::Next(Seq::singleton(Val::Unit), st);

/// **Core Guard Non-Skip Lemma (`Machine.stride_no_guard_skip`):**
/// Decrementing `sp >= st.guard_base + st.guard_len` by any `delta <= 4096` (with `guard_len >= 4096`)
/// NEVER skips past the guard: `sp - delta` either stays in mapped stack or lands inside the guard
/// with `in_stack_guard(st, sp - delta, 8) == true`.
#[kernel("Machine.stride_no_guard_skip")]
pub law stride_no_guard_skip(st: A64PhysSt, sp: Nat, delta: Nat)
    requires PROBE_STRIDE <= st.guard_len
    requires st.guard_base + st.guard_len <= sp
    requires delta <= PROBE_STRIDE
    ensures st.guard_base <= sp - delta
        && (st.guard_base + st.guard_len <= sp - delta
            || (addr_in_guard(st, sp - delta) && in_stack_guard(st, sp - delta, 8) == true));

// ---- Descending Page-Address Sequence & Loop/Prologue Soundness (`Probe.lean`) ----------------------

/// Appending a strictly smaller element preserves `strictly_descending`
/// (`Machine.strictlyDescending_append_lt`).
#[kernel("Machine.strictlyDescending_append_lt")]
pub law strictly_descending_append_lt(xs: Seq<Nat>, z: Nat)
    requires strictly_descending(xs)
    requires forall i: Nat { i < xs.len() ==> z < xs.index_at(i) }
    ensures strictly_descending(xs.push(z));

/// Length of `probe_page_addrs(sp0, n)` is `n` (`Machine.probePageAddrs_length`).
#[kernel("Machine.probePageAddrs_length")]
pub law probe_page_addrs_length(sp0: Nat, n: Nat)
    ensures probe_page_addrs(sp0, n).len() == n;

/// Every `sp0 - k * 4096` for `1 <= k <= n` occurs in `probe_page_addrs(sp0, n)`
/// (`Machine.probePageAddrs_mem_of_le`).
#[kernel("Machine.probePageAddrs_mem_of_le")]
pub law probe_page_addrs_mem_of_le(sp0: Nat, n: Nat, k: Nat)
    requires 1 <= k && k <= n
    ensures exists i: Nat {
        i < probe_page_addrs(sp0, n).len()
            && probe_page_addrs(sp0, n).index_at(i) == sp0 - k * PROBE_STRIDE
    };

/// Step relation for `probe_page_addrs` (`Machine.probePageAddrs_step`).
#[kernel("Machine.probePageAddrs_step")]
pub law probe_page_addrs_step(sp0: Nat, n: Nat)
    requires PROBE_STRIDE <= sp0
    ensures Seq::cons((sp0 - PROBE_STRIDE) as Nat, probe_page_addrs((sp0 - PROBE_STRIDE) as Nat, n))
        == probe_page_addrs(sp0, n + 1);

/// Every element of `probe_page_addrs(sp0, n)` is `sp0 - k * 4096` for some `1 <= k <= n`
/// (`Machine.probePageAddrs_mem_spec`).
#[kernel("Machine.probePageAddrs_mem_spec")]
pub law probe_page_addrs_mem_spec(sp0: Nat, n: Nat, a: Nat)
    requires exists i: Nat {
        i < probe_page_addrs(sp0, n).len() && probe_page_addrs(sp0, n).index_at(i) == a
    }
    ensures exists k: Nat { 1 <= k && k <= n && a == sp0 - k * PROBE_STRIDE };

/// `probe_page_addrs(sp0, n)` is strictly descending (`Machine.probePageAddrs_descending`).
#[kernel("Machine.probePageAddrs_descending")]
pub law probe_page_addrs_descending(sp0: Nat, n: Nat)
    requires n * PROBE_STRIDE <= sp0
    ensures strictly_descending(probe_page_addrs(sp0, n));

/// **4 KB Probe-Loop Soundness (`Machine.probeLoop_sound`):**
/// Either all `count` pages land in mapped stack and `sp` reaches `sp - count * 4096`, or the loop
/// terminates in `ProbeOutcome::ExhaustedAt` on the exact first 4 KB page inside the guard.
#[kernel("Machine.probeLoop_sound")]
pub law probe_loop_sound(st: A64PhysSt, count: Nat, sp: Nat, acc: Seq<Nat>)
    requires PROBE_STRIDE <= st.guard_len
    requires st.guard_base + st.guard_len <= sp
    ensures (st.guard_base + st.guard_len <= sp - count * PROBE_STRIDE
        ==> (probe_loop_run(st, count, sp, acc)
                == ProbeOutcome::Completed(sp - count * PROBE_STRIDE, acc ++ probe_page_addrs(sp, count))
            && forall i: Nat {
                i < probe_page_addrs(sp, count).len()
                    ==> st.guard_base + st.guard_len <= probe_page_addrs(sp, count).index_at(i)
            }))
        && (sp - count * PROBE_STRIDE < st.guard_base + st.guard_len
            ==> exists hit_addr: Nat, m: Nat {
                m < count
                    && hit_addr == sp - (m + 1) * PROBE_STRIDE
                    && addr_in_guard(st, hit_addr)
                    && in_stack_guard(st, hit_addr, 8) == true
                    && probe_loop_run(st, count, sp, acc)
                        == ProbeOutcome::ExhaustedAt(
                            hit_addr,
                            (acc ++ probe_page_addrs(sp, m)).push(hit_addr),
                        )
            });

/// **Main Theorem `probe_sound` (`Machine.probe_sound`):**
/// For ANY stack geometry with `G = st.guard_len >= 4096`, mapped entry `sp0`, and ANY `frame_bytes`,
/// the A64 4 KB stride probe prologue touches every page in strictly descending order and NEVER
/// skips the guard page.
#[kernel("Machine.probe_sound")]
pub law probe_sound(st: A64PhysSt, sp0: Nat, frame_bytes: Nat)
    requires A64_GUARD_MIN <= st.guard_len
    requires st.guard_base + st.guard_len <= sp0
    ensures (st.guard_base + st.guard_len <= sp0 - frame_bytes
        ==> exists touched: Seq<Nat> {
            probe_prologue_run(st, sp0, frame_bytes)
                == ProbeOutcome::Completed(sp0 - frame_bytes, touched)
                && strictly_descending(touched)
                && (forall i: Nat {
                    i < touched.len() ==> st.guard_base + st.guard_len <= touched.index_at(i)
                })
                && (forall k: Nat {
                    (1 <= k && k <= probe_loop_count(frame_bytes))
                        ==> exists j: Nat {
                            j < touched.len() && touched.index_at(j) == sp0 - k * PROBE_STRIDE
                        }
                })
        })
        && (sp0 - frame_bytes < st.guard_base + st.guard_len
            ==> exists hit_addr: Nat, pre_touched: Seq<Nat> {
                probe_prologue_run(st, sp0, frame_bytes)
                    == ProbeOutcome::ExhaustedAt(hit_addr, pre_touched.push(hit_addr))
                    && addr_in_guard(st, hit_addr)
                    && in_stack_guard(st, hit_addr, 8) == true
                    && strictly_descending(pre_touched.push(hit_addr))
                    && forall i: Nat {
                        i < pre_touched.len()
                            ==> st.guard_base + st.guard_len <= pre_touched.index_at(i)
                    }
            });

/// **Combined RA + Probe End-to-End Guard-Safety Theorem (`Machine.ra_and_probe_sound`):**
/// Every `ra_check_fun`-accepted physical A64 function (whether small unprobed `<= 4096` B or
/// probed `> 4096` B) NEVER skips past the stack guard page.
#[kernel("Machine.ra_and_probe_sound")]
pub law ra_and_probe_sound<Wo: Oracle, X: Exts>(
    fp: &Fun<A64PhysD<Wo, X>>,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    ra: &RaWitness,
    st: A64PhysSt,
    sp0: Nat,
)
    requires ra_check_fun(fp, w, callees, ra) == true
    requires A64_GUARD_MIN <= st.guard_len
    requires st.guard_base + st.guard_len <= sp0
    ensures (fp.spec.has_probe == true
        ==> ((st.guard_base + st.guard_len <= sp0 - fp.spec.frame_bytes
                ==> exists touched: Seq<Nat> {
                    probe_prologue_run(st, sp0, fp.spec.frame_bytes)
                        == ProbeOutcome::Completed(sp0 - fp.spec.frame_bytes, touched)
                })
            && (sp0 - fp.spec.frame_bytes < st.guard_base + st.guard_len
                ==> exists hit_addr: Nat, pre_touched: Seq<Nat> {
                    probe_prologue_run(st, sp0, fp.spec.frame_bytes)
                        == ProbeOutcome::ExhaustedAt(hit_addr, pre_touched.push(hit_addr))
                        && addr_in_guard(st, hit_addr)
                        && a64_phys_step_op::<X>(
                            A64PhysOp::ProbeTouch(8),
                            Seq::singleton(Val::Ptr(hit_addr)),
                            st,
                        ) == Step::Exhausted
                })))
        && (fp.spec.has_probe == false
            ==> (fp.spec.frame_bytes <= A64_GUARD_MIN
                && st.guard_base <= sp0 - fp.spec.frame_bytes));
