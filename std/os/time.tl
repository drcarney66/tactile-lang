//! Monotonic and wall-clock time via pinned `clock_gettime` (`std/os/time.tl`).
//!
//! Binds `tcb/spec/abi/syscall`'s `"clock_gettime"` contract (`SyscallKey::ClockGettime`) by
//! refinement (`weakens_syscall`) over `#[repr(C)] Timespec` (exact 16-byte,
//! 8-byte-aligned layout) and provides `Duration`, `Instant`, `monotonic_ns`, and `realtime_ns`.
//! All trait impls are written by hand without `#[derive]`.

use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::fmt::{Debug, Display, FmtError, Write};
use crate::hash::{Hash, Hasher};
use crate::mem::{align_of, size_of};
use crate::os::io::{EIO, EINVAL, OsError};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i32, i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::world::World;
use tactics_api::attrs::simp;
use tcb::spec::abi::import::MemRange;
use tcb::spec::abi::repr::{MemView, read_mem_slice};
use tcb::spec::abi::syscall::{
    SyscallArgs, SyscallKey, fixed_buf_ens, pinned_syscall, weakens_syscall,
};

// ---- Time constants ---------------------------------------------------------------------------------

/// Number of nanoseconds per second (`1_000_000_000`).
pub const NANOS_PER_SEC: u64 = 1_000_000_000u64;

/// Number of nanoseconds per second as `u32` (`1_000_000_000`).
pub const NANOS_PER_SEC_U32: u32 = 1_000_000_000u32;

/// Number of nanoseconds per millisecond (`1_000_000`).
pub const NANOS_PER_MILLI: u64 = 1_000_000u64;

/// Number of nanoseconds per microsecond (`1_000`).
pub const NANOS_PER_MICRO: u64 = 1_000u64;

/// Number of milliseconds per second (`1_000`).
pub const MILLIS_PER_SEC: u64 = 1_000u64;

/// POSIX `CLOCK_REALTIME` identifier (`0`).
pub const CLOCK_REALTIME: i32 = 0i32;

/// POSIX `CLOCK_MONOTONIC` identifier (`1`).
pub const CLOCK_MONOTONIC: i32 = 1i32;

// ---- C-ABI `Timespec`, `Duration`, and `Instant` ----------------------------------------------------

/// POSIX `struct timespec` (16 bytes, 8-byte aligned), matching `SyscallKey::ClockGettime` in
/// `tcb/spec/abi/syscall.tl`.
#[repr(C)]
pub struct Timespec {
    /// Whole seconds component.
    pub tv_sec: i64,
    /// Sub-second nanoseconds component (`0..1_000_000_000` on kernel return).
    pub tv_nsec: i64,
}

impl Copy for Timespec {
    open(pub) fn copy(&self) -> (r: Timespec)
        ensures r == *self
    {
        Timespec { tv_sec: self.tv_sec, tv_nsec: self.tv_nsec }
    }
}

impl Clone for Timespec {
    open(pub) fn clone(&self) -> (c: Timespec)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Timespec {
    open(pub) fn eq(&self, other: &Timespec) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.tv_sec == other.tv_sec && self.tv_nsec == other.tv_nsec
    }
    law eq_spec(a, b) by crush([Timespec::eq]);
}

impl Default for Timespec {
    open(pub) fn default() -> (t: Timespec)
        ensures t.tv_sec == 0i64 && t.tv_nsec == 0i64
    {
        Timespec { tv_sec: 0i64, tv_nsec: 0i64 }
    }
}

/// Non-negative span of time with nanosecond resolution (`secs * 10^9 + nanos`).
pub struct Duration {
    secs: u64,
    nanos: u32,
} invariant {
    self.nanos < NANOS_PER_SEC_U32
}

impl View for Duration {
    ghost type V = Nat;

    ghost fn view(&self) -> Nat {
        ((self.secs as Nat) * (NANOS_PER_SEC as Nat)) + (self.nanos as Nat)
    }
}

impl Copy for Duration {
    open fn copy(&self) -> (r: Duration)
        ensures r == *self
    {
        Duration { secs: self.secs, nanos: self.nanos }
    }
}

impl Clone for Duration {
    open fn clone(&self) -> (c: Duration)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Duration {
    open fn eq(&self, other: &Duration) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.secs == other.secs && self.nanos == other.nanos
    }
    law eq_spec(a, b) by crush([Duration::eq]);
}

impl Ord for Duration {
    open fn cmp(&self, other: &Duration) -> (ord: Ordering)
        ensures ord == self.as_secs().cmp(&other.as_secs()).then(self.subsec_nanos().cmp(&other.subsec_nanos()))
    {
        self.secs.cmp(&other.secs).then(self.nanos.cmp(&other.nanos))
    }
    law cmp_eq(a, b) by crush([Duration::cmp]);
    law cmp_antisym(a, b) by crush([Duration::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Duration::cmp]);
}

impl Hash for Duration {
    open fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u64(self.secs).write_u32(self.nanos)
    }
}

impl Default for Duration {
    open fn default() -> (d: Duration)
        ensures d.view() == 0
    {
        Duration::ZERO
    }
}

impl Display for Duration {
    ghost fn display_text(&self) -> Seq<u8> {
        self.secs.display_text() ++ "s+".view() ++ self.nanos.display_text() ++ "ns".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(&self.secs, f)?;
        f.write_str("s+")?;
        Display::fmt(&self.nanos, f)?;
        f.write_str("ns")
    }
}

impl Debug for Duration {
    ghost fn debug_text(&self) -> Seq<u8> {
        "Duration(".view() ++ self.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("Duration(")?;
        Display::fmt(self, f)?;
        f.write_char(')')
    }
}

impl Duration {
    /// Zero-length duration (`0s + 0ns`).
    pub const ZERO: Duration = Duration { secs: 0u64, nanos: 0u32 };

    /// Constructs a `Duration` from whole seconds and sub-second nanoseconds `< 1_000_000_000`.
    pub open fn new(secs: u64, nanos: u32) -> (d: Duration)
        requires nanos < NANOS_PER_SEC_U32
        ensures d.as_secs() == secs && d.subsec_nanos() == nanos
        ensures d.view() == ((secs as Nat) * (NANOS_PER_SEC as Nat)) + (nanos as Nat)
    {
        Duration { secs, nanos }
    }

    /// Constructs a `Duration` of `secs` whole seconds.
    pub open fn from_secs(secs: u64) -> (d: Duration)
        ensures d.as_secs() == secs && d.subsec_nanos() == 0u32
        ensures d.view() == (secs as Nat) * (NANOS_PER_SEC as Nat)
    {
        Duration { secs, nanos: 0u32 }
    }

    /// Constructs a `Duration` of `millis` milliseconds.
    pub open fn from_millis(millis: u64) -> (d: Duration)
        ensures d.view() == (millis as Nat) * (NANOS_PER_MILLI as Nat)
    {
        let secs = millis / MILLIS_PER_SEC;
        let rem_ms = millis % MILLIS_PER_SEC;
        let nanos = u32::narrow(rem_ms * NANOS_PER_MILLI);
        Duration { secs, nanos }
    }

    /// Constructs a `Duration` of `nanos` nanoseconds.
    pub open fn from_nanos(nanos: u64) -> (d: Duration)
        ensures d.view() == (nanos as Nat)
    {
        let secs = nanos / NANOS_PER_SEC;
        let sub = u32::narrow(nanos % NANOS_PER_SEC);
        Duration { secs, nanos: sub }
    }

    /// Whole seconds contained in `self`.
    pub open fn as_secs(&self) -> (s: u64)
        ensures (s as Nat) == self.view() / (NANOS_PER_SEC as Nat)
    {
        self.secs
    }

    /// Sub-second nanoseconds component (`< 1_000_000_000`).
    pub open fn subsec_nanos(&self) -> (ns: u32)
        ensures ns < NANOS_PER_SEC_U32 && (ns as Nat) == self.view() % (NANOS_PER_SEC as Nat)
    {
        self.nanos
    }

    /// Whether `self` represents zero time.
    pub open fn is_zero(&self) -> (z: bool)
        ensures z <==> (self.view() == 0)
    {
        self.secs == 0u64 && self.nanos == 0u32
    }

    /// Whole milliseconds contained in `self`, returning `Option::None` on `u64` overflow.
    pub fn as_millis_checked(&self) -> (r: Option<u64>)
        ensures match r {
            Option::Some(ms) => (ms as Nat) == self.view() / (NANOS_PER_MILLI as Nat),
            Option::None => self.view() / (NANOS_PER_MILLI as Nat) > (u64::MAX as Nat),
        }
    {
        let Option::Some(sec_ms) = self.secs.checked_mul(MILLIS_PER_SEC) else {
            return Option::None;
        };
        let sub_ms = (self.nanos as u64) / NANOS_PER_MILLI;
        sec_ms.checked_add(sub_ms)
    }

    /// Exact total nanoseconds when it fits in `u64`, or `Option::None` otherwise.
    pub fn as_nanos_checked(&self) -> (r: Option<u64>)
        ensures match r {
            Option::Some(ns) => (ns as Nat) == self.view(),
            Option::None => self.view() > (u64::MAX as Nat),
        }
    {
        let Option::Some(sec_ns) = self.secs.checked_mul(NANOS_PER_SEC) else {
            return Option::None;
        };
        sec_ns.checked_add(self.nanos as u64)
    }

    /// Checked addition of two `Duration`s, returning `Option::None` on `u64` second overflow.
    pub fn checked_add(self, rhs: Duration) -> (r: Option<Duration>)
        ensures match r {
            Option::Some(sum) => sum.view() == self.view() + rhs.view(),
            Option::None => self.view() + rhs.view() >= ((u64::MAX as Nat) + 1) * (NANOS_PER_SEC as Nat),
        }
    {
        let Option::Some(mut secs) = self.secs.checked_add(rhs.secs) else {
            return Option::None;
        };
        let mut nanos = self.nanos + rhs.nanos;
        if nanos >= NANOS_PER_SEC_U32 {
            nanos -= NANOS_PER_SEC_U32;
            let Option::Some(s2) = secs.checked_add(1u64) else {
                return Option::None;
            };
            secs = s2;
        }
        Option::Some(Duration { secs, nanos })
    }

    /// Checked subtraction `self - rhs`, returning `Option::None` when `self < rhs`.
    pub fn checked_sub(self, rhs: Duration) -> (r: Option<Duration>)
        ensures match r {
            Option::Some(diff) => self.view() >= rhs.view() && diff.view() + rhs.view() == self.view(),
            Option::None => self.view() < rhs.view(),
        }
    {
        if (self.secs < rhs.secs) || (self.secs == rhs.secs && self.nanos < rhs.nanos) {
            return Option::None;
        }
        if self.nanos >= rhs.nanos {
            Option::Some(Duration { secs: self.secs - rhs.secs, nanos: self.nanos - rhs.nanos })
        } else {
            Option::Some(Duration {
                secs: (self.secs - rhs.secs) - 1u64,
                nanos: (self.nanos + NANOS_PER_SEC_U32) - rhs.nanos,
            })
        }
    }

    /// Saturating subtraction `self - rhs`, clamping at `Duration::ZERO`.
    pub fn saturating_sub(self, rhs: Duration) -> (d: Duration)
        ensures (self.view() >= rhs.view() ==> (d.view() + rhs.view() == self.view()))
            && (self.view() < rhs.view() ==> (d.view() == 0))
    {
        match self.checked_sub(rhs) {
            Option::Some(d) => d,
            Option::None => Duration::ZERO,
        }
    }
}

/// Monotonic timestamp sample in nanoseconds (`CLOCK_MONOTONIC`).
pub struct Instant {
    ns: u64,
}

impl Copy for Instant {
    open fn copy(&self) -> (r: Instant)
        ensures r == *self
    {
        Instant { ns: self.ns }
    }
}

impl Clone for Instant {
    open fn clone(&self) -> (c: Instant)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Instant {
    open fn eq(&self, other: &Instant) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.ns == other.ns
    }
    law eq_spec(a, b) by crush([Instant::eq]);
}

impl Ord for Instant {
    open fn cmp(&self, other: &Instant) -> (ord: Ordering)
        ensures ord == self.as_nanos().cmp(&other.as_nanos())
    {
        self.ns.cmp(&other.ns)
    }
    law cmp_eq(a, b) by crush([Instant::cmp]);
    law cmp_antisym(a, b) by crush([Instant::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Instant::cmp]);
}

impl Instant {
    /// Captures the current monotonic clock reading via `monotonic_ns()`.
    pub fn now() -> (r: Result<Instant, OsError>) with World
        ensures match r {
            Result::Ok(_) => true,
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        let ns = monotonic_ns()?;
        Result::Ok(Instant { ns })
    }

    /// Raw monotonic nanosecond counter backing `self`.
    pub open fn as_nanos(&self) -> (ns: u64) {
        self.ns
    }

    /// Returns the duration elapsed from `earlier` to `self`, or `Option::None` if `self < earlier`.
    pub open fn checked_duration_since(&self, earlier: Instant) -> (r: Option<Duration>)
        ensures match r {
            Option::Some(d) => earlier.as_nanos() <= self.as_nanos()
                && d.view() == ((self.as_nanos() - earlier.as_nanos()) as Nat),
            Option::None => self.as_nanos() < earlier.as_nanos(),
        }
    {
        if self.ns < earlier.ns {
            Option::None
        } else {
            Option::Some(Duration::from_nanos(self.ns - earlier.ns))
        }
    }

    /// Returns the duration elapsed from `earlier` to `self`, saturating at `Duration::ZERO`.
    pub open fn saturating_duration_since(&self, earlier: Instant) -> (d: Duration)
        ensures (earlier.as_nanos() <= self.as_nanos()
            ==> (d.view() == ((self.as_nanos() - earlier.as_nanos()) as Nat)))
            && (self.as_nanos() < earlier.as_nanos() ==> (d.view() == 0))
    {
        match self.checked_duration_since(earlier) {
            Option::Some(d) => d,
            Option::None => Duration::ZERO,
        }
    }

    /// Computes time elapsed since `self` using a fresh `Instant::now()` reading.
    pub fn elapsed(&self) -> (r: Result<Duration, OsError>) with World
        ensures match r {
            Result::Ok(_) => true,
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        let now = Instant::now()?;
        Result::Ok(now.saturating_duration_since(*self))
    }
}

// ---- Pinned `#[syscall("clock_gettime")]` binding (`tcb/spec/abi/syscall.tl`) -----------------------

/// Queries OS clock `clk_id` into 16-byte 8-byte-aligned `tp` (`SyscallKey::ClockGettime`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::ClockGettime)`.
#[syscall("clock_gettime")]
pub fn sys_clock_gettime(clk_id: i32, tp: &mut Timespec) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32;

// ---- High-level clock queries -----------------------------------------------------------------------

/// Reads raw `Timespec` from OS clock `clk_id`.
pub fn clock_gettime(clk_id: i32) -> (r: Result<Timespec, OsError>) with World
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut ts = Timespec::default();
    let rc = sys_clock_gettime(clk_id, &mut ts);
    if rc == 0i32 {
        Result::Ok(ts)
    } else if rc >= -4095i32 {
        Result::Err(OsError::from_neg_i32(rc))
    } else {
        Result::Err(OsError::from_errno(EIO))
    }
}

/// Converts a non-negative `Timespec` to total nanoseconds in `u64`, or returns `EINVAL` on
/// negative fields or `u64` overflow.
pub fn timespec_to_nanos(ts: Timespec) -> (r: Result<u64, OsError>)
    ensures match r {
        Result::Ok(ns) => ts.tv_sec >= 0i64 && ts.tv_nsec >= 0i64 && (ts.tv_nsec as Int) < (NANOS_PER_SEC as Int)
            && (ns as Nat) == (((ts.tv_sec as Nat) * (NANOS_PER_SEC as Nat)) + (ts.tv_nsec as Nat)),
        Result::Err(e) => e.raw_errno() == EINVAL,
    }
{
    if ts.tv_sec < 0i64 || ts.tv_nsec < 0i64 || ts.tv_nsec.cast_unsigned() >= NANOS_PER_SEC {
        return Result::Err(OsError::from_errno(EINVAL));
    }
    let secs: u64 = ts.tv_sec.cast_unsigned();
    let nsec: u64 = ts.tv_nsec.cast_unsigned();
    let Option::Some(sec_ns) = secs.checked_mul(NANOS_PER_SEC) else {
        return Result::Err(OsError::from_errno(EINVAL));
    };
    match sec_ns.checked_add(nsec) {
        Option::Some(total) => Result::Ok(total),
        Option::None => Result::Err(OsError::from_errno(EINVAL)),
    }
}

/// Reads the monotonic system clock (`CLOCK_MONOTONIC`) in nanoseconds.
pub fn monotonic_ns() -> (r: Result<u64, OsError>) with World
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let ts = clock_gettime(CLOCK_MONOTONIC)?;
    timespec_to_nanos(ts)
}

/// Reads the wall-clock Unix epoch timestamp (`CLOCK_REALTIME`) in nanoseconds.
pub fn realtime_ns() -> (r: Result<u64, OsError>) with World
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let ts = clock_gettime(CLOCK_REALTIME)?;
    timespec_to_nanos(ts)
}

// ---- Ghost syscall refinement specifications & laws -------------------------------------------------

/// Precondition of `sys_clock_gettime` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_clock_gettime_req(args: SyscallArgs, pre: MemView) -> Prop {
    ((args.a1 & 7u64) == 0u64) && read_mem_slice(pre, args.a1, 16).is_some()
}

/// Postcondition of `sys_clock_gettime` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_clock_gettime_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    fixed_buf_ens(pre, post, ret, args.a1, 16)
}

/// `sys_clock_gettime` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::ClockGettime)`.
pub law sys_clock_gettime_weakens_pinned()
    ensures weakens_syscall(SyscallKey::ClockGettime, sys_clock_gettime_req, sys_clock_gettime_ens)
    by crush([weakens_syscall, pinned_syscall, sys_clock_gettime_req, sys_clock_gettime_ens]);

/// `Timespec` is 16 bytes with 8-byte alignment, matching `tcb/spec/abi/syscall.tl`.
pub law timespec_layout_matches_tcb()
    ensures size_of::<Timespec>() == 16usize
    ensures align_of::<Timespec>() == 8usize
{
    by crush([size_of::ensures, align_of::ensures])
}

/// `Duration::ZERO` has view `0`.
#[simp]
pub law duration_zero_view()
    ensures Duration::ZERO.view() == 0
    by simp([Duration::ZERO, Duration::view]);

/// `Duration::from_nanos(ns).view() == (ns as Nat)` for every `ns: u64`.
#[simp]
pub law duration_from_nanos_view(ns: u64)
    ensures Duration::from_nanos(ns).view() == (ns as Nat)
    by crush([Duration::from_nanos, Duration::view]);
