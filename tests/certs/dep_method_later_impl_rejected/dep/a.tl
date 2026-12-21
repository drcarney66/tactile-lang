pub trait Step {
    fn step(&self, n: u64) -> u64;
}
