use crate::a::Step;
use crate::b::S;
use crate::b::go;

impl Step for S {
    fn step(&self, n: u64) -> u64 {
        go(n)
    }
}
