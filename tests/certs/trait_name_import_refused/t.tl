use lang::int::u64;
pub trait Tr {
    fn get(&self) -> u64;
    law get_law(a: Self) ensures a.get() == 0u64;
}
