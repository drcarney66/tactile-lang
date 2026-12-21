use lang::int::{u64, usize};

pub trait ZzLookup {
    fn zz_lookup(&self, x: usize) -> u64;
}

pub fn zz_generic_probe<T: ZzLookup>(t: &T) -> u64 {
    t.zz_lookup(1000000usize)
}
