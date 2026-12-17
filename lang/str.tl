//! Unsized UTF-8 string slice `str` (`!Sized`, prim `"str"`, `#[lang("str")]`, `lang/str.tl`).
//! Binds prim `"str"`, `"str.len"`, `"str.as_bytes"`, and `"str.sub_slice_chk"` with O(1) UTF-8
//! character-boundary preconditions.

use crate::cmp::{Eq, Ord};
use crate::ops::Index;
use crate::ordering::Ordering;
use crate::range::{Range, RangeFrom, RangeFull, RangeTo};

/// Unsized validated UTF-8 text slice (`String` in the kernel, `!Sized`; prim `"str"`, `#[lang("str")]`).
#[lang("str")]
#[prim("str")]
pub type str;

impl str {
    /// UTF-8 byte length of `self` (`String.utf8ByteSize`, prim `"str.len"`).
    #[prim("str.len")]
    pub fn len(&self) -> (n: usize) ensures n == self.as_bytes().len();

    /// Views `self` as its underlying validated UTF-8 byte slice (`String.toUTF8`, prim `"str.as_bytes"`).
    #[prim("str.as_bytes")]
    pub fn as_bytes(&self) -> &[u8];

    /// Checked UTF-8 sub-slice `&self[lo..hi]` on valid character boundaries (`String.extract`, prim `"str.sub_slice_chk"`).
    #[prim("str.sub_slice_chk")]
    pub fn sub_slice(&self, lo: usize, hi: usize) -> (s: &str)
        requires lo <= hi && hi <= self.len() && self.is_char_boundary(lo) && self.is_char_boundary(hi)
        ensures s.len() == (hi - lo) && forall i in 0usize..(hi - lo) { s.as_bytes()[i] == self.as_bytes()[lo + i] };

    /// Whether `self` is empty (`len() == 0`).
    pub open(pub) fn is_empty(&self) -> (empty: bool) ensures empty <==> (self.len() == 0usize) { self.len() == 0usize }

    /// Whether byte offset `idx` lies at the start of a UTF-8 scalar or at `self.len()`.
    pub open(pub) fn is_char_boundary(&self, idx: usize) -> (ok: bool)
        ensures (idx == 0usize ==> ok) && (idx == self.len() ==> ok) && (idx > self.len() ==> !ok)
    {
        if idx == self.len() { true } else if idx < self.len() { (self.as_bytes()[idx] & 0xc0u8) != 0x80u8 } else { false }
    }
}

impl Index<Range<usize>> for str {
    type Output = str;
    open(pub) fn index_ok(&self, r: Range<usize>) -> (ok: bool) ensures ok <==> (r.start <= r.end && r.end <= self.len() && self.is_char_boundary(r.start) && self.is_char_boundary(r.end)) {
        r.start <= r.end && r.end <= self.len() && self.is_char_boundary(r.start) && self.is_char_boundary(r.end)
    }
    fn index(&self, r: Range<usize>) -> (s: &str) ensures s.len() == (r.end - r.start) { self.sub_slice(r.start, r.end) }
}
impl Index<RangeFrom<usize>> for str {
    type Output = str;
    open(pub) fn index_ok(&self, r: RangeFrom<usize>) -> (ok: bool) ensures ok <==> (r.start <= self.len() && self.is_char_boundary(r.start)) { r.start <= self.len() && self.is_char_boundary(r.start) }
    fn index(&self, r: RangeFrom<usize>) -> (s: &str) ensures s.len() == (self.len() - r.start) { self.sub_slice(r.start, self.len()) }
}
impl Index<RangeTo<usize>> for str {
    type Output = str;
    open(pub) fn index_ok(&self, r: RangeTo<usize>) -> (ok: bool) ensures ok <==> (r.end <= self.len() && self.is_char_boundary(r.end)) { r.end <= self.len() && self.is_char_boundary(r.end) }
    fn index(&self, r: RangeTo<usize>) -> (s: &str) ensures s.len() == r.end { self.sub_slice(0usize, r.end) }
}
impl Index<RangeFull> for str {
    type Output = str;
    fn index(&self, _r: RangeFull) -> (s: &str) ensures s.len() == self.len() { self }
}
impl Eq for str {
    open(pub) fn eq(&self, other: &str) -> (eq: bool) ensures eq <==> (self.as_bytes() == other.as_bytes()) { self.as_bytes().eq(other.as_bytes()) }
    law eq_spec(a, b) by crush([Self::eq]);
}
impl Ord for str {
    open(pub) fn cmp(&self, other: &str) -> Ordering { self.as_bytes().cmp(other.as_bytes()) }
    law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]);
}
