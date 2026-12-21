/* Differential test of compiler/proved/cc_expr.tl against the CPU.
 *
 *   harness gen SEED N CASES    writes N random programs to CASES (the driver's input)
 *   harness run SEED N CODE     regenerates them, runs each compiled function in CODE (the
 *                               driver's output) on random arguments and compares with the
 *                               reference evaluator below
 *
 * Case 0 is `sum_u32_widened`, `fold(param 1, 0, wrapping_add(var 0, get(var 1)))`, also run on
 * longer slices. With a fifth argument `tail`, those are checked against the sum of the slice
 * without its first element: the control, which must fail. Every other case is a random expression over u64 parameters and constants with +, -,
 * `wrapping_add`, comparisons, `if`, `let`, `fold` and, in a quarter of them, `get` on a slice passed as the first
 * argument, weighted towards values where the additions overflow and the subtractions underflow. It must
 * return the value of the expression, or die with SIGILL on a ud2 of its own code where the
 * expression traps. */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

#define MAXN 255

static uint64_t rng_state;
static uint64_t rnd(void) { /* splitmix64 */
    uint64_t z = (rng_state += 0x9E3779B97F4A7C15u);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9u;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBu;
    return z ^ (z >> 31);
}

/* Set for every other program: small values, so that deep expressions mostly have one. */
static int tame;

static uint64_t edge_value(void) {
    if (tame) return rnd() % 16 == 0 ? rnd() % 3 : (UINT64_C(1) << 40) + rnd() % 1000;
    switch (rnd() % 8) {
    case 0: return rnd() % 4;
    case 1: return UINT64_MAX - rnd() % 4;
    case 2: return (UINT64_C(1) << 63) + rnd() % 5 - 2;
    case 3: return (UINT64_C(1) << 32) + rnd() % 5 - 2;
    case 4: return UINT64_C(1) << (rnd() % 64);
    case 5: return rnd() % 1000;
    case 6: return rnd() >> (rnd() % 64);
    default: return rnd();
    }
}

struct prog {
    int n;
    uint8_t tags[MAXN];
    uint64_t vals[MAXN];
    int params; /* parameters used: 0..6 */
    int idx[MAXN]; /* of a bound value: which `let`, innermost 0; the reference reads this */
    int sliced;    /* reads the slice passed in rdi and rsi */
};

/* The slice a sliced program reads: it ends at an unmapped page, so a read past it faults. */
static uint32_t *slice;
static uint64_t slice_len;
#define SLICE_MAX 16384

/* While generating: which values are on the stack where the next code runs, bottom first, 1 for a
 * `let`'s value or a `fold`'s accumulator, 2 for a `fold`'s index and 0 for a pending operand. */
static uint8_t shape[MAXN];
static int depth, bound, looping;

static void gen_expr(struct prog *p, int budget);

static void mark(struct prog *p, int tag, uint64_t val) {
    p->tags[p->n] = (uint8_t)tag;
    p->vals[p->n++] = val;
}

/* The bound value `k` from the top. */
static void gen_bound(struct prog *p, int k) {
    int seen = 0, j = depth - 1;
    for (;; j--)
        if (shape[j] && seen++ == k) break;
    p->idx[p->n] = k;
    mark(p, 9, (uint64_t)(depth - 1 - j));
}

/* The count of a `fold`, in at most `max` nodes and small by construction, so that programs end: a
 * small constant, a comparison (which may trap), or the index of the only loop around. */
static void gen_count(struct prog *p, int max) {
    if (max >= 3 && rnd() % 4 == 0) {
        gen_expr(p, (max - 1) / 2);
        shape[depth++] = 0;
        gen_expr(p, (max - 1) / 2);
        depth--;
        mark(p, 4, rnd() % 6);
    } else if (p->sliced && !looping && rnd() % 3 == 0) {
        mark(p, 1, 1); /* over the slice */
    } else if (looping == 1 && rnd() % 4 == 0) {
        int k = 0;
        for (int j = depth - 1; shape[j] != 2; j--) k += shape[j] != 0;
        gen_bound(p, k);
    } else {
        mark(p, 0, looping ? rnd() % 4 : rnd() % 8 ? rnd() % 5 : rnd() % 40);
    }
}

/* The index of a `get`, often in range. */
static void gen_index(struct prog *p, int max) {
    int c = (int)(rnd() % 4);
    if (c == 0 && looping) { /* the innermost `fold`'s */
        int k = 0;
        for (int j = depth - 1; shape[j] != 2; j--) k += shape[j] != 0;
        gen_bound(p, k);
    } else if (c <= 1) {
        mark(p, 0, rnd() % 9);
    } else {
        gen_expr(p, max);
    }
}

static void gen_expr(struct prog *p, int budget) {
    /* budget: nodes this subtree may use (odd) */
    if (p->sliced && budget >= 2 && rnd() % 6 == 0) { /* i 14 */
        gen_index(p, budget - 1);
        mark(p, 14, rnd()); /* ignored */
        return;
    }
    if (budget < 3 || rnd() % 8 == 0) {
        if (bound && rnd() % 2 == 0) {
            gen_bound(p, (int)(rnd() % (uint64_t)bound));
            return;
        }
        int i = p->n++;
        if (rnd() % 2 == 0) {
            p->tags[i] = 0;
            p->vals[i] = edge_value();
        } else {
            uint64_t k = rnd() % 6;
            p->tags[i] = 1;
            p->vals[i] = k;
            if ((int)k + 1 > p->params) p->params = (int)k + 1;
        }
        return;
    }
    if (budget >= 7 && looping < 3 && rnd() % 4 == 0) { /* n init 10 11 12 body 13 */
        int before = p->n;
        gen_count(p, budget - 6);
        int rest = budget - 4 - (p->n - before);
        int bi = 1 + (int)(rnd() % (uint64_t)(rest - 1));
        shape[depth++] = 0; /* the count */
        gen_expr(p, bi);
        depth--;
        for (int k = 10; k <= 12; k++) mark(p, k, rnd()); /* ignored */
        const uint8_t frame[4] = {0, 2, 1, 0}; /* count, index, accumulator, return address */
        memcpy(shape + depth, frame, 4);
        depth += 4;
        bound += 2;
        looping++;
        gen_expr(p, rest - bi);
        depth -= 4;
        bound -= 2;
        looping--;
        mark(p, 13, rnd()); /* ignored */
        return;
    }
    if (rnd() % 5 == 0) { /* e body 8 */
        int rest = budget - 1;
        int be = 1 + 2 * (int)(rnd() % (uint64_t)(rest / 2));
        gen_expr(p, be);
        shape[depth++] = 1;
        bound++;
        gen_expr(p, rest - be);
        depth--;
        bound--;
        int m = p->n++;
        p->tags[m] = 8;
        p->vals[m] = rnd(); /* ignored */
        return;
    }
    if (budget >= 6 && rnd() % 5 == 0) { /* c 5 a 6 b 7 */
        int rest = budget - 3;
        int bc = 1 + (int)(rnd() % (uint64_t)(rest / 2));
        int ba = 1 + (int)(rnd() % (uint64_t)(rest - bc - 1));
        int part[3] = {bc, ba, rest - bc - ba};
        for (int k = 0; k < 3; k++) {
            gen_expr(p, part[k]);
            int m = p->n++;
            p->tags[m] = (uint8_t)(5 + k);
            p->vals[m] = rnd(); /* ignored */
        }
        return;
    }
    int rest = budget - 1;
    int minus = rnd() % (tame ? 4 : 2) == 0;
    int compare = !minus && rnd() % 4 == 0;
    /* mostly a small subtrahend in tame programs, so that their `-` mostly has a value */
    int small = minus && tame && rnd() % 4 != 0;
    int left = 1 + 2 * (int)(rnd() % (uint64_t)(rest / 2));
    if (rnd() % 4 == 0) left = rest - 1; /* deep left spines */
    if (rnd() % 4 == 0) left = 1;        /* deep right spines: deep stacks */
    if (small) {
        gen_expr(p, rest - 1);
        int k = p->n++;
        p->tags[k] = 0;
        p->vals[k] = rnd() % 3;
    } else {
        gen_expr(p, left);
        shape[depth++] = 0;
        gen_expr(p, rest - left);
        depth--;
    }
    int i = p->n++;
    p->tags[i] = minus ? 3 : compare ? 4 : rnd() % 3 == 0 ? 15 : 2;
    p->vals[i] = compare ? rnd() % 6 : rnd(); /* +, wrapping_add and - ignore it */
}

static void gen(struct prog *p, long c) {
    if (c == 0) {
        static const uint8_t tags[10] = {1, 0, 10, 11, 12, 9, 9, 14, 15, 13};
        static const uint64_t vals[10] = {1, 0, 0, 0, 0, 1, 3, 0, 0, 0};
        static const int idx[10] = {0, 0, 0, 0, 0, 0, 1, 0, 0, 0};
        p->n = 10;
        memcpy(p->tags, tags, sizeof tags);
        memcpy(p->vals, vals, sizeof vals);
        memcpy(p->idx, idx, sizeof idx);
        p->sliced = 1;
        tame = 0;
        return;
    }
    tame = (int)(rnd() % 2);
    p->sliced = rnd() % 4 == 0;
    p->n = 0;
    p->params = 0;
    int budget = 1 + 2 * (int)(rnd() % (rnd() % 16 == 0 ? 127 : 12));
    gen_expr(p, budget);
}

/* How often each comparison (`<`, `<=`, `>`, `>=`, `==`, `!=`) was false and true. */
static long compared[6][2];
/* How often an `if` took `else` and `then`, and how often the branch it did not take traps. */
static long branched[2], shielded;
/* How often a bound value was read, and from below the top, and how often a `let` whose body reads
 * none trapped in the bound expression. */
static long reads, deep_reads, unused_traps;
/* `fold`s run and their rounds, those with none, those inside another, and traps after a first
 * round. */
static long folds, rounds, empty_folds, nested_folds, late_traps;
/* Elements read by `get`. */
static long gets;
/* `wrapping_add`s that wrapped, where `+` traps. */
static long wraps;
static int folding;
/* The reference's bound values, innermost last. */
static uint64_t env[MAXN];
static int envn;

/* The first entry of the subexpression that ends before entry `end`. */
static int start_of(const struct prog *p, int end) {
    int t = p->tags[end - 1];
    if (t < 2 || t == 9) return end - 1;
    if (t == 7) return start_of(p, start_of(p, start_of(p, end - 1) - 1) - 1);
    if (t == 13) return start_of(p, start_of(p, start_of(p, end - 1) - 3));
    if (t == 14) return start_of(p, end - 1);
    return start_of(p, start_of(p, end - 1));
}

/* The reference, by recursion on the expression that ends before `end`: 0 and the value, or the
 * tag of the operator that trapped. `count` is 0 for a branch that is not taken. */
static int eval(const struct prog *p, int end, const uint64_t args[6], uint64_t *out, int count) {
    int t = p->tags[end - 1];
    if (t == 0) return *out = p->vals[end - 1], 0;
    if (t == 1) return *out = args[p->vals[end - 1]], 0;
    if (t == 9) {
        if (count) {
            reads++;
            deep_reads += p->vals[end - 1] > 0;
        }
        return *out = env[envn - 1 - p->idx[end - 1]], 0;
    }
    int trap;
    if (t == 8) {
        int body = start_of(p, end - 1);
        uint64_t x;
        if ((trap = eval(p, body, args, &x, count))) {
            if (count && !memchr(p->tags + body, 9, (size_t)(end - 1 - body))) unused_traps++;
            return trap;
        }
        env[envn++] = x;
        trap = eval(p, end - 1, args, out, count);
        envn--;
        return trap;
    }
    if (t == 14) {
        uint64_t i;
        if ((trap = eval(p, end - 1, args, &i, count))) return trap;
        if (i >= slice_len) return t;
        if (count) gets++;
        return *out = slice[i], 0;
    }
    if (t == 13) {
        int body = start_of(p, end - 1), init = start_of(p, body - 3);
        uint64_t times, acc;
        if ((trap = eval(p, init, args, &times, count))) return trap;
        if ((trap = eval(p, body - 3, args, &acc, count))) return trap;
        if (count) {
            folds++;
            empty_folds += times == 0;
            nested_folds += folding > 0;
        }
        for (uint64_t i = 0; i < times; i++) {
            env[envn++] = i;
            env[envn++] = acc;
            folding += count;
            trap = eval(p, end - 1, args, &acc, count);
            folding -= count;
            envn -= 2;
            if (count) rounds++;
            if (trap) {
                if (count && i > 0) late_traps++;
                return trap;
            }
        }
        return *out = acc, 0;
    }
    if (t == 7) {
        int b = start_of(p, end - 1), a = start_of(p, b - 1);
        uint64_t c, ignored;
        if ((trap = eval(p, a - 1, args, &c, count))) return trap;
        if (count) {
            branched[c != 0]++;
            if (eval(p, c ? end - 1 : b - 1, args, &ignored, 0)) shielded++;
        }
        return eval(p, c ? b - 1 : end - 1, args, out, count);
    }
    uint64_t x, y;
    if ((trap = eval(p, start_of(p, end - 1), args, &x, count))) return trap;
    if ((trap = eval(p, end - 1, args, &y, count))) return trap;
    if (t == 4) {
        uint64_t op = p->vals[end - 1];
        int holds[6] = {x < y, x <= y, x > y, x >= y, x == y, x != y};
        if (count) compared[op][holds[op]]++;
        return *out = (uint64_t)holds[op], 0;
    }
    if (t == 15) { /* wrapping_add */
        if (__builtin_add_overflow(x, y, out) && count) wraps++;
        return 0;
    }
    return (t == 3 ? __builtin_sub_overflow(x, y, out) : __builtin_add_overflow(x, y, out)) ? t : 0;
}

static sigjmp_buf trap_env;
static uint8_t *volatile trap_at;
static void on_sigill(int sig, siginfo_t *si, void *ctx) {
    (void)sig;
    (void)si;
    trap_at = (uint8_t *)((ucontext_t *)ctx)->uc_mcontext.gregs[REG_RIP];
    siglongjmp(trap_env, 1);
}

typedef uint64_t (*fn6)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static void die(const char *msg, long c) {
    fprintf(stderr, "harness: case %ld: %s\n", c, msg);
    exit(1);
}

int main(int argc, char **argv) {
    int tail = argc == 6 && strcmp(argv[5], "tail") == 0;
    if (argc != 5 && !tail) {
        fprintf(stderr, "usage: harness gen|run SEED N FILE [tail]\n");
        return 2;
    }
    uint64_t seed = strtoull(argv[2], 0, 10);
    long n = strtol(argv[3], 0, 10);
    int running = strcmp(argv[1], "run") == 0;
    FILE *f = fopen(argv[4], running ? "rb" : "wb");
    if (!f) die("cannot open file", -1);
    static struct prog p;
    if (!running) {
        rng_state = seed;
        for (long c = 0; c < n; c++) {
            gen(&p, c);
            fputc(p.n, f);
            fwrite(p.tags, 1, (size_t)p.n, f);
            for (int i = 0; i < p.n; i++)
                for (int b = 0; b < 8; b++) fputc((int)((p.vals[i] >> (8 * b)) & 0xff), f);
            for (int j = 0; j < 16; j++) rnd(); /* the arguments of `run` */
        }
        return fclose(f) ? 1 : 0;
    }

    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_sigill;
    sa.sa_flags = SA_SIGINFO | SA_NODEFER;
    if (sigaction(SIGILL, &sa, 0)) die("sigaction", -1);
    size_t cap = 1 << 16;
    uint8_t *mem = mmap(0, cap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) die("mmap", -1);
    uint8_t *data = mmap(0, 4 * SLICE_MAX + 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (data == MAP_FAILED || mprotect(data + 4 * SLICE_MAX, 4096, PROT_NONE)) die("mmap slice", -1);
    uint32_t *slice_end = (uint32_t *)(data + 4 * SLICE_MAX);
    rng_state = seed;
    long traps = 0, calls = 0, add_traps = 0, sub_traps = 0, sub_values = 0, cmp_values = 0;
    long get_traps = 0, sums = 0;
    for (long c = 0; c < n; c++) {
        gen(&p, c);
        uint64_t args_seed[16];
        for (int j = 0; j < 16; j++) args_seed[j] = rnd();
        uint8_t h[4];
        if (fread(h, 1, 4, f) != 4) die("short output", c);
        size_t len = (size_t)h[0] | (size_t)h[1] << 8 | (size_t)h[2] << 16 | (size_t)h[3] << 24;
        if (len == 0 || len > cap) die("bad length", c);
        if (mprotect(mem, cap, PROT_READ | PROT_WRITE)) die("mprotect rw", c);
        memset(mem, 0xCC, cap);
        if (fread(mem, 1, len, f) != len) die("short code", c);
        if (mprotect(mem, cap, PROT_READ | PROT_EXEC)) die("mprotect rx", c);
        fn6 fun = (fn6)(uintptr_t)mem;
        /* several argument vectors per program */
        uint64_t saved = rng_state;
        rng_state = args_seed[0];
        for (int t = 0; t < 8; t++) {
            uint64_t a[6];
            for (int j = 0; j < 6; j++) a[j] = edge_value();
            if (p.sliced) {
                slice_len = rnd() % 9;
                slice = slice_end - slice_len;
                for (uint64_t k = 0; k < slice_len; k++) slice[k] = (uint32_t)edge_value();
                a[0] = (uint64_t)(uintptr_t)slice;
                a[1] = slice_len;
            }
            uint64_t want = 0;
            int traps_want = eval(&p, p.n, a, &want, 1);
            calls++;
            if (sigsetjmp(trap_env, 1) == 0) {
                uint64_t got = fun(a[0], a[1], a[2], a[3], a[4], a[5]);
                if (traps_want) die("returned where the expression traps", c);
                if (got != want) die("wrong value", c);
                if (memchr(p.tags, 3, (size_t)p.n)) sub_values++;
                if (memchr(p.tags, 4, (size_t)p.n)) cmp_values++;
            } else {
                traps++;
                if (!traps_want) die("trapped where the expression has a value", c);
                if (trap_at < mem || trap_at >= mem + len) die("trapped outside its code", c);
                if (trap_at[0] != 0x0F || trap_at[1] != 0x0B) die("SIGILL was not a ud2", c);
                /* `add rax, r10` or `sub rax, r10` before the `jnc`, `cmp rax, rsi` before `jb` */
                uint8_t op = traps_want == 3 ? 0x29 : traps_want == 14 ? 0x39 : 0x01;
                if (trap_at - mem < 4 || trap_at[-4] != op) die("trapped on the other operator", c);
                if (traps_want == 3) sub_traps++;
                else if (traps_want == 14) get_traps++;
                else add_traps++;
            }
        }
        if (c == 0) { /* sum_u32_widened on longer slices */
            static const uint64_t lens[] = {0, 1, 2, 7, 8, 9, 63, 64, 65, 1000, 4096, SLICE_MAX};
            for (size_t l = 0; l < sizeof lens / sizeof *lens; l++) {
                slice_len = lens[l];
                slice = slice_end - slice_len;
                uint64_t want = 0;
                for (uint64_t k = 0; k < slice_len; k++) {
                    slice[k] = l % 2 ? UINT32_MAX - (uint32_t)(k % 3) : (uint32_t)rnd();
                    want += slice[k];
                }
                if (tail && slice_len) want -= slice[0];
                if (sigsetjmp(trap_env, 1)) die("sum_u32_widened trapped", c);
                if (fun((uint64_t)(uintptr_t)slice, slice_len, 0, 0, 0, 0) != want)
                    die("sum_u32_widened is wrong", c);
                sums++;
            }
        }
        rng_state = saved;
    }
    if (fgetc(f) != EOF) die("extra output", n);
    printf("harness: %ld programs, %ld calls, %ld traps (%ld on +, %ld on -), %ld values through -, "
           "%ld through comparisons, all as the reference says\n",
           n, calls, traps, add_traps, sub_traps, sub_values, cmp_values);
    if (!add_traps || !sub_traps || !sub_values) die("an outcome was never exercised", n);
    for (int k = 0; k < 6; k++)
        if (!compared[k][0] || !compared[k][1]) die("a comparison never went both ways", n);
    printf("harness: `if` took `else` %ld and `then` %ld times, %ld untaken branches would trap\n",
           branched[0], branched[1], shielded);
    if (!branched[0] || !branched[1] || !shielded) die("`if` was not exercised", n);
    printf("harness: `let` values read %ld times (%ld below the top), %ld traps in an unused binding\n",
           reads, deep_reads, unused_traps);
    if (!reads || !deep_reads || !unused_traps) die("`let` was not exercised", n);
    printf("harness: sum_u32_widened right on %ld slices up to %d elements; `get` read %ld elements, "
           "%ld traps past the end\n",
           sums, SLICE_MAX, gets, get_traps);
    if (!sums || !gets || !get_traps) die("`get` was not exercised", n);
    printf("harness: `wrapping_add` wrapped %ld times, where `+` traps\n", wraps);
    if (!wraps) die("`wrapping_add` never wrapped", n);
    printf("harness: %ld `fold`s ran %ld rounds, %ld none, %ld nested, %ld trapped after a first round\n",
           folds, rounds, empty_folds, nested_folds, late_traps);
    if (!rounds || !empty_folds || !nested_folds || !late_traps) die("`fold` was not exercised", n);
    return 0;
}
