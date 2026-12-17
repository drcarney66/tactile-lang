//! Minimal shared NDJSON base loader and mode constants (`compiler/driver/prove_cli.tl`).

use lang::int::{u8, u64, usize};
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::os::fs::read as fs_read;
use tcb::checker::precheck::{PinnedBaseSpec, sha256_bytes};

pub const MODE_CHECK: u8 = 0u8;
pub const MODE_LEAVES: u8 = 1u8;
pub const MODE_PROVE: u8 = 2u8;

fn count_lines(bs: &[u8]) -> usize {
    let mut n: usize = 0usize;
    for i in 0usize..bs.len() {
        if bs[i] == 10u8 {
            n += 1usize;
        }
    }
    n
}

pub fn load_base_ndjson(base_path: &str) -> Result<(Vec<u8>, PinnedBaseSpec), String> with World + Alloc + div {
    let bytes = match fs_read(base_path) {
        Result::Ok(b) => b,
        Result::Err(_) => return Result::Err(String::from_str("failed to read base ndjson")),
    };
    let sha = sha256_bytes(bytes.as_slice());
    let recs = count_lines(bytes.as_slice()) as u64;
    let spec = PinnedBaseSpec {
        ndjson_sha256: sha,
        ndjson_records_count: recs,
        decl_records_count: 481u64,
    };
    Result::Ok((bytes, spec))
}
