//! Arguments of a method call are checked against its parameters: the machine converts what is
//! passed, so `id(1000u64)` would return 232 where a proof read 1000.
#![oracle(check_err("type-mismatch"))]

pub struct L { pub z: u32 }

impl L {
    fn id(&self, x: u8) -> (r: u8)
        ensures r == x
    { x }
}

pub fn f() -> (r: u64)
    ensures r == 1000u64
{
    let l = L { z: 0u32 };
    l.id(1000u64) as u64
}
