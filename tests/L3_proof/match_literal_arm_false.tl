//! A literal arm tests its literal. Read as `_`, the first arm would take every value and this
//! false contract would prove.
#![oracle(refuted("pick.ensures"))]

pub fn pick(x: u64) -> (r: u64)
    ensures x == 1u64 || r == 7u64
{
    match x {
        0u64 => 7u64,
        _ => 8u64,
    }
}
