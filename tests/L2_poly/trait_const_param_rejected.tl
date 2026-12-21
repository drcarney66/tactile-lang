//! A trait with a constant parameter is refused: `impl Cap<3>` met the bound `X: Cap<4>`, since which
//! constant each writes was not checked.
#![oracle(check_err("unsupported-const-trait-param"))]

trait Cap<const N: usize> {
    fn cap(&self) -> usize;
}

struct A;

impl Cap<3> for A {
    fn cap(&self) -> usize { 3usize }
}

fn need4<X: Cap<4>>(x: &X) -> usize {
    x.cap()
}

fn main() {
    let a = A;
    let _n = need4(&a);
}
