//! Leaf string, path and source-text helpers of the back ends. It imports no other module of the
//! compiler, so that `a64_mono` and `checker_names` can both use it.

use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use lang::world::World;
use std::os::time::monotonic_ns;
use compiler::front::lex::Span;

/// The key of the path `segs` written in module `mod_path`, in the table `checker_names` builds.
pub fn checked_key(mod_path: &str, segs: &Vec<String>) -> String with Alloc {
    let mut s = String::from_str(mod_path);
    s.push('#');
    for i in 0usize..segs.len() {
        if i > 0usize {
            s.push_str("::");
        }
        s.push_str(segs[i].as_str());
    }
    s
}

pub fn mono_now_ns() -> u64 with World {
    match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(_) => 0u64,
    }
}

pub fn mono_slice_string(bs: &[u8], lo: usize, hi: usize) -> String with Alloc {
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    let mut buf: Vec<u8> = Vec::with_capacity(hi - lo);
    buf.extend_from_slice(bs.sub_slice(lo, hi));
    match String::from_utf8(buf) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

pub fn mono_join_segs(segs: &Vec<String>, lo: usize, hi: usize) -> String with Alloc {
    let mut out = String::new();
    for i in lo..hi {
        if i > lo {
            out.push_str("::");
        }
        out.push_str(segs[i].as_str());
    }
    out
}

pub fn mono_join_two(a: &str, b: &str) -> String with Alloc {
    if a.len() == 0usize {
        return String::from_str(b);
    }
    if b.len() == 0usize {
        return String::from_str(a);
    }
    let mut out = String::with_capacity(a.len() + b.len() + 2usize);
    out.push_str(a);
    out.push_str("::");
    out.push_str(b);
    out
}

pub fn mono_join_three(a: &str, b: &str, c: &str) -> String with Alloc {
    let mut out = String::with_capacity(a.len() + b.len() + c.len() + 4usize);
    out.push_str(a);
    out.push_str("::");
    out.push_str(b);
    out.push_str("::");
    out.push_str(c);
    out
}

pub fn mono_split_path(path: &str) -> Vec<String> with Alloc {
    let bs = path.as_bytes();
    let mut segs: Vec<String> = Vec::new();
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len()
        decreases bs.len() - i
    {
        if i + 1usize < bs.len() && bs[i] == b':' && bs[i + 1usize] == b':' {
            if i > start {
                segs.push(mono_slice_string(bs, start, i));
            }
            i += 2usize;
            start = i;
        } else {
            i += 1usize;
        }
    }
    if start < bs.len() {
        segs.push(mono_slice_string(bs, start, bs.len()));
    }
    segs
}

pub fn mono_sanitize_sym_part(out: &mut String, name: &str) with Alloc {
    let bs = name.as_bytes();
    for i in 0usize..bs.len() {
        let c = bs[i];
        let ok = (c >= b'a' && c <= b'z')
            || (c >= b'A' && c <= b'Z')
            || (c >= b'0' && c <= b'9')
            || c == b'_';
        if ok {
            out.push(c as char);
        } else {
            out.push('_');
        }
    }
}

/// Extracts string content from a string or raw-string literal token span.
pub fn mono_unquote_str_lit(src: &str, sp: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo + 2usize > hi || hi > bs.len() {
        return String::new();
    }
    // Raw string r#"..."#
    if bs[lo] == b'r' {
        let mut p = lo + 1usize;
        while p < hi && bs[p] == b'#'
            decreases hi - p
        {
            p += 1usize;
        }
        let hashes = p - (lo + 1usize);
        if p < hi && bs[p] == b'"' && hi >= p + 1usize + 1usize + hashes {
            return mono_slice_string(bs, p + 1usize, hi - 1usize - hashes);
        }
        return String::new();
    }
    // Ordinary "..." string
    if bs[lo] != b'"' || bs[hi - 1usize] != b'"' {
        return mono_slice_string(bs, lo, hi);
    }
    let mut out = String::with_capacity(hi - lo);
    let mut i = lo + 1usize;
    let end = hi - 1usize;
    while i < end
        decreases end - i
    {
        if bs[i] == b'\\' && i + 1usize < end {
            let nx = bs[i + 1usize];
            if nx == b'n' {
                out.push('\n');
            } else if nx == b't' {
                out.push('\t');
            } else if nx == b'r' {
                out.push('\r');
            } else if nx == b'\\' {
                out.push('\\');
            } else if nx == b'"' {
                out.push('"');
            } else if nx == b'0' {
                out.push('\0');
            } else {
                out.push(nx as char);
            }
            i += 2usize;
        } else {
            out.push(bs[i] as char);
            i += 1usize;
        }
    }
    out
}
