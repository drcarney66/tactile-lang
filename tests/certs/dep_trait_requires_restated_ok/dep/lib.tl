use lang::int::{u64, usize};

pub const ZZ_LIM: usize = 10usize;

pub trait ZzSmall {
    fn zz_small(&self, x: usize) -> u64
        requires x < ZZ_LIM;
}
