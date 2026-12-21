#[derive(Copy, Eq)]
pub struct S {
    pub v: u8,
}

pub fn quiet() -> bool {
    let a = S { v: 1u8 };
    let b = S { v: 2u8 };
    a.eq(&b)
}
