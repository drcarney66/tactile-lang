use lang::int::u64;
use dep::m::*;

pub trait Z {
    law zero_is_zero(a: Self) ensures zero() == 0u64;
}
