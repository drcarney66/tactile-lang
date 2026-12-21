//! Minimal compile-only pure Tactile seed compiler CLI (`compiler/driver/seed_cli.tl`).
//!
//! Reachability-minimal entry point for `compiler/seed_tl.toml` and the checked-in modular
//! plain-ASCII C seed (`seeds/c/`). Excludes all proving, tactic, `--prove-spec`, accelerator,
//! in-process CIC kernel, and binary PCC code from the call graph so the C seed stays compact,
//! fast to compile under `clang -std=c99` / `TinyCC`, and immune to proof/kernel churn.

use crate::a64_lower::compile_entry_to_a64_macho;
use crate::c_lower::{compile_entry_to_c99, compile_entry_to_c_dir};
use lang::bool::bool;
use lang::char::char;
use lang::int::{isize, u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::env;
use std::os::fs::{create_dir_all as fs_create_dir_all, read as fs_read, write as fs_write};
use std::os::io::{Fd, STDERR, STDOUT, write_all};
use std::tools::blake3::{Digest, hash as blake3_hash};

fn seed_write_line(fd: Fd, s: &str) with World + div {
    let bytes = s.as_bytes();
    let max_len: usize = isize::MAX.cast_unsigned();
    if bytes.len() <= max_len {
        if bytes.len() > 0usize {
            let _ = write_all(fd, bytes);
        }
        let _ = write_all(fd, b"\n");
    }
}

fn seed_push_u64_dec(out: &mut String, mut n: u64) with Alloc {
    if n == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: Vec<u8> = Vec::with_capacity(20usize);
    while n > 0u64
        decreases n
    {
        let d = u8::truncate(n % 10u64);
        digits.push(b'0' + d);
        n = n / 10u64;
    }
    let mut i = digits.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        out.push(digits[i] as char);
    }
}

fn seed_digest_to_hex(d: &Digest) -> String with Alloc {
    let hex = b"0123456789abcdef";
    let mut out = String::with_capacity(64usize);
    for i in 0usize..32usize {
        let b = d.bytes[i];
        out.push(hex[(b >> 4u32) as usize] as char);
        out.push(hex[(b & 0xfu8) as usize] as char);
    }
    out
}

fn seed_write_usage(fd: Fd) with World + div {
    seed_write_line(fd, "Usage: tlc-seed <COMMAND> [OPTIONS]");
    seed_write_line(fd, "");
    seed_write_line(fd, "Commands:");
    seed_write_line(fd, "  --no-certify --emit-obj <manifest> [--extra <mod> <file>] [--entry <mod::fn>] [--sym <sym>] -o <out.o>");
    seed_write_line(fd, "  --no-certify <manifest> --emit-obj <out.o> [--extra <mod> <file>] [--entry <mod::fn>] [--sym <sym>]");
    seed_write_line(fd, "  --no-certify --target <c|c-dir|aarch64-macos> <manifest> [--extra <mod> <file>] [--entry <mod::fn>] [--sym <sym>] -o <out>");
    seed_write_line(fd, "  --blake3 <file>");
    seed_write_line(fd, "  --help | -h");
}

fn seed_usage_err(msg: &str) -> u8 with World + div {
    seed_write_line(STDERR, msg);
    seed_write_usage(STDERR);
    2u8
}

fn seed_is_flag(s: &str) -> bool {
    let bs = s.as_bytes();
    bs.len() > 0usize && bs[0usize] == b'-'
}

fn seed_collect_argv() -> Result<Vec<String>, String> with World + Alloc {
    let mut it = env::args();
    let n = it.len();
    let max_bytes: usize = isize::MAX.cast_unsigned();
    let mut out: Vec<String> = Vec::with_capacity(n);
    for _i in 0usize..n {
        match it.next() {
            Option::None => break,
            Option::Some(raw) => {
                if raw.len() > max_bytes {
                    return Result::Err(String::from_str("error: command-line argument exceeds maximum size"));
                }
                let mut bytes: Vec<u8> = Vec::with_capacity(raw.len());
                bytes.extend_from_slice(raw);
                match String::from_utf8(bytes) {
                    Result::Ok(s) => out.push(s),
                    Result::Err(_) => {
                        return Result::Err(String::from_str("error: command-line argument is not valid UTF-8"));
                    }
                }
            }
        }
    }
    Result::Ok(out)
}

fn seed_dispatch_no_certify(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + World {
    let mut positional = String::new();
    let mut emit_obj_val = String::new();
    let mut dash_o_val = String::new();
    let mut target_val = String::new();
    let mut extra_mod = String::new();
    let mut extra_file = String::new();
    let mut entry_path = String::new();
    let mut sym_name = String::from_str("tl_main");

    let mut idx: usize = start_idx;
    while idx < args.len()
        decreases args.len() - idx
    {
        let arg = args[idx].as_str();
        if arg == "--emit-obj" {
            if (idx + 1usize) >= args.len() {
                return seed_usage_err("error: `--emit-obj` requires a path argument");
            }
            emit_obj_val = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--target" {
            if (idx + 1usize) >= args.len() {
                return seed_usage_err("error: `--target` requires `<c|c-dir|aarch64-macos>`");
            }
            target_val = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "-o" {
            if (idx + 1usize) >= args.len() {
                return seed_usage_err("error: `-o` requires an output path");
            }
            dash_o_val = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--extra" {
            if (idx + 2usize) >= args.len() {
                return seed_usage_err("error: `--extra` requires `<mod> <file>`");
            }
            extra_mod = args[idx + 1usize].clone();
            extra_file = args[idx + 2usize].clone();
            idx += 3usize;
        } else if arg == "--entry" {
            if (idx + 1usize) >= args.len() {
                return seed_usage_err("error: `--entry` requires a `<mod::fn>` path");
            }
            entry_path = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--sym" {
            if (idx + 1usize) >= args.len() {
                return seed_usage_err("error: `--sym` requires a symbol name");
            }
            sym_name = args[idx + 1usize].clone();
            idx += 2usize;
        } else if seed_is_flag(arg) {
            let mut msg = String::from_str("error: unknown option for `--no-certify`: ");
            msg.push_str(arg);
            return seed_usage_err(msg.as_str());
        } else if positional.is_empty() {
            positional = args[idx].clone();
            idx += 1usize;
        } else {
            return seed_usage_err("error: unexpected extra positional argument for `--no-certify`");
        }
    }

    let mut manifest = String::new();
    let mut out_path = String::new();
    if !dash_o_val.is_empty() && positional.is_empty() && !emit_obj_val.is_empty() {
        manifest = emit_obj_val.clone();
        out_path = dash_o_val.clone();
    } else if dash_o_val.is_empty() && !positional.is_empty() && !emit_obj_val.is_empty() {
        manifest = positional.clone();
        out_path = emit_obj_val.clone();
    } else if !dash_o_val.is_empty() && !positional.is_empty() && emit_obj_val.is_empty() {
        manifest = positional.clone();
        out_path = dash_o_val.clone();
    } else if !dash_o_val.is_empty() && !positional.is_empty() && !emit_obj_val.is_empty() {
        return seed_usage_err("error: ambiguous `--no-certify` arguments");
    } else {
        return seed_usage_err("error: `--no-certify` requires a manifest and output path");
    }

    let is_c_target = target_val.as_str() == "c";
    let is_c_dir_target = target_val.as_str() == "c-dir";
    if !target_val.is_empty() && !is_c_target && !is_c_dir_target && target_val.as_str() != "aarch64-macos" {
        let mut msg = String::from_str("error: unsupported `--target` value: ");
        msg.push_str(target_val.as_str());
        return seed_usage_err(msg.as_str());
    }

    if is_c_dir_target {
        let out = match compile_entry_to_c_dir(
            manifest.as_str(),
            extra_mod.as_str(),
            extra_file.as_str(),
            entry_path.as_str(),
            sym_name.as_str(),
            Option::None,
        ) {
            Result::Ok(o) => o,
            Result::Err(msg) => {
                let mut err = String::from_str("error: ");
                err.push_str(msg.as_str());
                seed_write_line(STDERR, err.as_str());
                return 1u8;
            }
        };
        if !out_path.is_empty() {
            if let Result::Err(_) = fs_create_dir_all(out_path.as_str()) {
                seed_write_line(STDERR, "error: failed to create C99 output directory");
                return 1u8;
            }
            for i in 0usize..out.files.len() {
                let mut fpath = String::with_capacity(out_path.len() + 1usize + out.files[i].0.len());
                fpath.push_str(out_path.as_str());
                fpath.push('/');
                fpath.push_str(out.files[i].0.as_str());
                if let Result::Err(_) = fs_write(fpath.as_str(), out.files[i].1.as_bytes()) {
                    seed_write_line(STDERR, "error: failed to write C99 module file");
                    return 1u8;
                }
            }
        }
        let mut line = String::from_str("C_DIR_EMIT out=");
        line.push_str(out_path.as_str());
        line.push_str(" files=");
        seed_push_u64_dec(&mut line, out.files.len() as u64);
        line.push_str(" bytes=");
        seed_push_u64_dec(&mut line, out.total_bytes as u64);
        line.push_str(" lines=");
        seed_push_u64_dec(&mut line, out.total_lines as u64);
        line.push_str(" funs=");
        seed_push_u64_dec(&mut line, out.fun_count as u64);
        line.push_str(" unique_funs=");
        seed_push_u64_dec(&mut line, out.unique_fun_count as u64);
        line.push_str(" rodata=");
        seed_push_u64_dec(&mut line, out.rodata_bytes as u64);
        line.push_str(" mono_us=");
        seed_push_u64_dec(&mut line, out.mono_us);
        line.push_str(" emit_us=");
        seed_push_u64_dec(&mut line, out.emit_us);
        line.push_str(" verdict=pass");
        seed_write_line(STDOUT, line.as_str());
        return 0u8;
    }

    if is_c_target {
        let out = match compile_entry_to_c99(
            manifest.as_str(),
            extra_mod.as_str(),
            extra_file.as_str(),
            entry_path.as_str(),
            sym_name.as_str(),
            Option::None,
        ) {
            Result::Ok(o) => o,
            Result::Err(msg) => {
                let mut err = String::from_str("error: ");
                err.push_str(msg.as_str());
                seed_write_line(STDERR, err.as_str());
                return 1u8;
            }
        };
        if !out_path.is_empty() {
            if let Result::Err(_) = fs_write(out_path.as_str(), out.c_source.as_bytes()) {
                seed_write_line(STDERR, "error: failed to write C99 output file");
                return 1u8;
            }
        }
        let mut line = String::from_str("C_EMIT out=");
        line.push_str(out_path.as_str());
        line.push_str(" bytes=");
        seed_push_u64_dec(&mut line, out.c_source.len() as u64);
        line.push_str(" lines=");
        seed_push_u64_dec(&mut line, out.line_count as u64);
        line.push_str(" funs=");
        seed_push_u64_dec(&mut line, out.fun_count as u64);
        line.push_str(" rodata=");
        seed_push_u64_dec(&mut line, out.rodata_bytes as u64);
        line.push_str(" mono_us=");
        seed_push_u64_dec(&mut line, out.mono_us);
        line.push_str(" emit_us=");
        seed_push_u64_dec(&mut line, out.emit_us);
        line.push_str(" verdict=pass");
        seed_write_line(STDOUT, line.as_str());
        return 0u8;
    }

    let out = match compile_entry_to_a64_macho(
        manifest.as_str(),
        extra_mod.as_str(),
        extra_file.as_str(),
        entry_path.as_str(),
        sym_name.as_str(),
        Option::None,
    ) {
        Result::Ok(o) => o,
        Result::Err(msg) => {
            let mut err = String::from_str("error: ");
            err.push_str(msg.as_str());
            seed_write_line(STDERR, err.as_str());
            return 1u8;
        }
    };
    if !out_path.is_empty() {
        if let Result::Err(_) = fs_write(out_path.as_str(), out.obj_bytes.as_slice()) {
            seed_write_line(STDERR, "error: failed to write Mach-O object file");
            return 1u8;
        }
    }
    let mut line = String::from_str("A64_EMIT out=");
    line.push_str(out_path.as_str());
    line.push_str(" bytes=");
    seed_push_u64_dec(&mut line, out.obj_bytes.len() as u64);
    line.push_str(" funs=");
    seed_push_u64_dec(&mut line, out.fun_count as u64);
    line.push_str(" insns=");
    seed_push_u64_dec(&mut line, out.total_insns as u64);
    line.push_str(" rodata=");
    seed_push_u64_dec(&mut line, out.rodata_bytes as u64);
    line.push_str(" mono_us=");
    seed_push_u64_dec(&mut line, out.mono_us);
    line.push_str(" emit_us=");
    seed_push_u64_dec(&mut line, out.emit_us);
    line.push_str(" macho_us=");
    seed_push_u64_dec(&mut line, out.macho_us);
    line.push_str(" verdict=pass");
    seed_write_line(STDOUT, line.as_str());
    0u8
}

fn seed_dispatch_blake3(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + World {
    if start_idx >= args.len() {
        return seed_usage_err("error: `--blake3` requires a file path");
    }
    if (start_idx + 1usize) < args.len() {
        return seed_usage_err("error: unexpected extra argument for `--blake3`");
    }
    let file_path = args[start_idx].as_str();
    if seed_is_flag(file_path) {
        let mut msg = String::from_str("error: unknown option for `--blake3`: ");
        msg.push_str(file_path);
        return seed_usage_err(msg.as_str());
    }
    match fs_read(file_path) {
        Result::Ok(bytes) => {
            let dig = blake3_hash(bytes.as_slice());
            let hex = seed_digest_to_hex(&dig);
            seed_write_line(STDOUT, hex.as_str());
            0u8
        }
        Result::Err(_) => {
            let mut err = String::from_str("error: failed to read file: ");
            err.push_str(file_path);
            seed_write_line(STDERR, err.as_str());
            1u8
        }
    }
}

/// Minimal compile-only pure Tactile seed CLI entrypoint (`tl_main`).
pub fn main() -> u8 with Alloc + div + World {
    let args = match seed_collect_argv() {
        Result::Ok(v) => v,
        Result::Err(msg) => {
            seed_write_line(STDERR, msg.as_str());
            return 2u8;
        }
    };
    if args.len() <= 1usize {
        return seed_usage_err("error: missing command");
    }
    let cmd = args[1usize].as_str();
    if cmd == "--help" || cmd == "-h" {
        seed_write_usage(STDOUT);
        return 0u8;
    }
    if cmd == "--no-certify" {
        return seed_dispatch_no_certify(&args, 2usize);
    }
    if cmd == "--blake3" {
        return seed_dispatch_blake3(&args, 2usize);
    }
    let mut msg = String::from_str("error: unknown command: ");
    msg.push_str(cmd);
    seed_usage_err(msg.as_str())
}
