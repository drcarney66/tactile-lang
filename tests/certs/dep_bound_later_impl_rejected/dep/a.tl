pub trait Step {
    fn step(&self, n: u64) -> u64;
}

pub fn drive<T: Step>(t: &T, n: u64) -> u64 {
    t.step(n)
}
