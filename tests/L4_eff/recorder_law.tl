//! L4_eff: `#[derive(Recorder)]` trace laws on a tail-resumptive `effect`, combined with a `ctl`
//! `Fail` handler inside `observe`.

#![oracle(pass)]
#![run(0)]

use derive::copy::derive;
use derive::recorder::Recorder;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::fail::Fail;
use lang::ghost_num::Nat;
use lang::int::{u8, usize};
use lang::result::Result;
use lang::seq::Seq;
use std::clone::Clone;
use std::cmp::View;

/// Diagnostic payload emitted by `Diag::report` for each skipped junk byte.
#[derive(Copy, Clone, Eq)]
pub struct Warn {
    pub pos: usize,
    pub byte: u8,
}

/// Tail-resumptive diagnostic effect whose ghost recorder `Diag::recorder()` is derived by
/// item-comptime `#[derive(Recorder)]`.
#[derive(Recorder)]
pub effect Diag {
    fn report(w: Warn);

    open(pub) ghost fn is_clean(log: Seq<Warn>) -> bool {
        log.len() == 0
    }
}

/// Scans `xs`: reports `b'!'` bytes via `Diag::report`, aborts via `Fail::fail(i)` on `0u8`, and
/// counts all remaining clean bytes.
pub fn scan_stream(xs: &[u8]) -> (good: usize) with Diag + Fail<usize>
    ensures good <= xs.len()
{
    let mut good: usize = 0usize;
    for i in 0usize..xs.len()
        invariant good <= i
    {
        let b = xs[i];
        if b == 0u8 {
            Fail::fail(i);
        } else if b == b'!' {
            Diag::report(Warn { pos: i, byte: b });
        } else {
            good += 1usize;
        }
    }
    good
}

/// Ghost specification counting `b'!'` bytes strictly before the first `0u8` in `xs`.
pub open(pub) ghost fn junk_before_bad(xs: Seq<u8>) -> Nat
    decreases xs.len()
{
    if xs.len() == 0 {
        0
    } else if xs.index_at(0) == 0u8 {
        0
    } else if xs.index_at(0) == b'!' {
        1 + junk_before_bad(xs.subrange(1, xs.len()))
    } else {
        junk_before_bad(xs.subrange(1, xs.len()))
    }
}

/// One diagnostic warning is recorded per `b'!'` strictly before the first `0u8`, whether or not
/// `Fail::fail` fires.
pub law junk_reported(xs: &[u8])
    ensures Diag::recorder()
        .observe(|| handle Result::Ok(scan_stream(xs)) with {
            Fail::fail(pos) => Result::Err(pos),
        })
        .log
        .len()
        == junk_before_bad(xs.view())
    by crush([scan_stream::body, junk_before_bad]);

/// A stream containing neither `0u8` nor `b'!'` completes cleanly with an empty `Diag` log.
pub law clean_stream_has_empty_log(xs: &[u8])
    requires forall i in 0usize..xs.len() { xs[i] != 0u8 && xs[i] != b'!' }
    ensures {
        let obs = Diag::recorder().observe(|| handle Result::Ok(scan_stream(xs)) with {
            Fail::fail(pos) => Result::Err(pos),
        });
        Diag::is_clean(obs.log) && obs.value == Result::Ok(xs.len())
    }
    by crush([scan_stream::body, Diag::is_clean]);

/// Executes `scan_stream` under a counting `Diag` handler and a catching `Fail` handler.
pub fn scan_and_count(xs: &[u8]) -> (res: (Result<usize, usize>, usize)) {
    let mut warns: usize = 0usize;
    let r = handle Result::Ok(scan_stream(xs)) with {
        Diag::report(_w) => {
            if warns < usize::MAX {
                warns += 1usize;
            }
            resume
        }
        Fail::fail(pos) => Result::Err(pos),
    };
    (r, warns)
}

/// Runs `scan_and_count` on both a clean buffer and a buffer with warnings before a `0u8` terminator.
pub fn main() -> u8 {
    let clean: [u8; 4usize] = [b'a', b'b', b'c', b'd'];
    let (r_clean, w_clean) = scan_and_count(clean.as_slice());

    let mixed: [u8; 6usize] = [b'a', b'!', b'b', b'!', 0u8, b'!'];
    let (r_mixed, w_mixed) = scan_and_count(mixed.as_slice());

    let clean_ok = r_clean == Result::Ok(4usize) && w_clean == 0usize;
    let mixed_ok = r_mixed == Result::Err(4usize) && w_mixed == 2usize;

    if clean_ok && mixed_ok {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body, scan_and_count::body, scan_stream::body]);
