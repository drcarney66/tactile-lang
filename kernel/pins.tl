//! Reads of the fields of `tcb::spec::prims` structs. The verified files of the crate call these
//! instead: the back end cannot compile a read of a field of another crate's struct, whose layout
//! it does not know, so no `--file` run verifies this file.

use lang::bool::bool;
use lang::int::{u8, u64, usize};
use tcb::spec::prims::{Digest256, KernelName, NameSeg, PinEntry, bytes_eq};

/// The number of segments of `n`.
pub fn kernel_name_len(n: &KernelName) -> u8 {
    n.len
}

/// Whether segment `i` of `n` is the string `s`.
pub fn kernel_name_seg_is_str(n: &KernelName, i: usize, s: &[u8]) -> bool {
    if i >= 4usize { return false; }
    match &n.segs[i] { NameSeg::Str(w) => bytes_eq(*w, s), NameSeg::Num(_) => false }
}

/// Whether segment `i` of `n` is the number `v`.
pub fn kernel_name_seg_is_num(n: &KernelName, i: usize, v: u64) -> bool {
    if i >= 4usize { return false; }
    match &n.segs[i] { NameSeg::Num(w) => *w == v, NameSeg::Str(_) => false }
}

/// The name of row `e`.
pub fn pin_kernel_name(e: &PinEntry) -> &KernelName {
    &e.kernel_name
}

/// The pinned definition hash of row `e`.
pub fn pin_def_hash(e: &PinEntry) -> &Digest256 {
    &e.def_hash
}
