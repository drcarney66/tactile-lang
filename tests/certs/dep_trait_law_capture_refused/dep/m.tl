use lang::int::u64;
pub open(pub) fn zero() -> u64 { 1u64 }

pub trait Z {
    law zero_is_zero(a: Self) ensures zero() == 0u64;
}
