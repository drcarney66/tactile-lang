use lang::int::u32;

pub linear struct Tok { pub n: u32 }
pub fn mk() -> Tok { Tok { n: 1u32 } }
pub fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub linear enum E { A(Tok), B(Tok) }
pub fn mk_b() -> E { E::B(mk()) }
