/* Native side of the x86_64 differential test (see Gen.lean for the record format).
 *
 * The instruction under test sits at CODE+0x800 in an RX page filled with int3.
 * State is installed by rewriting the signal context of a self-raised SIGUSR1, so any
 * register value (including rsp) is fine; the next fault or trap records the state and
 * returns to the harness. Handlers run on an alternate stack. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <ucontext.h>
#include <unistd.h>

#define CODE 0x10000000ull
#define CODE_OFF 0x800
#define DATA 0x20000000ull
#define RO 0x30000000ull
#define PAGE 4096
#define WIN 64
#define FLAG_BITS (0x1 | 0x4 | 0x40 | 0x80 | 0x800)

static const int greg_of[16] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP, REG_RSI,
                                REG_RDI, REG_R8,  REG_R9,  REG_R10, REG_R11, REG_R12, REG_R13,
                                REG_R14, REG_R15};
static const char *reg_name[16] = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
                                   "r8",  "r9",  "r10", "r11", "r12", "r13", "r14", "r15"};

static uint8_t *code_rw;
static uint64_t in_regs[16], out_regs[16], out_rip;
static uint32_t in_flags, out_flags;
static int out_sig;
static greg_t saved[NGREG];
static volatile sig_atomic_t in_test;

static void enter(int sig, siginfo_t *si, void *ctx) {
    (void)sig, (void)si;
    ucontext_t *uc = ctx;
    memcpy(saved, uc->uc_mcontext.gregs, sizeof saved);
    for (int r = 0; r < 16; r++) uc->uc_mcontext.gregs[greg_of[r]] = (greg_t)in_regs[r];
    uc->uc_mcontext.gregs[REG_EFL] = (greg_t)(in_flags | 0x202);
    uc->uc_mcontext.gregs[REG_RIP] = (greg_t)(CODE + CODE_OFF);
    in_test = 1;
}

static void leave(int sig, siginfo_t *si, void *ctx) {
    (void)si;
    ucontext_t *uc = ctx;
    if (!in_test) {
        static const char msg[] = "runner: fault outside a test\n";
        (void)!write(2, msg, sizeof msg - 1);
        _exit(3);
    }
    in_test = 0;
    out_sig = sig;
    for (int r = 0; r < 16; r++) out_regs[r] = (uint64_t)uc->uc_mcontext.gregs[greg_of[r]];
    out_rip = (uint64_t)uc->uc_mcontext.gregs[REG_RIP];
    out_flags = (uint32_t)uc->uc_mcontext.gregs[REG_EFL];
    memcpy(uc->uc_mcontext.gregs, saved, sizeof saved);
}

static void die(const char *what) { perror(what); exit(2); }

static void *map_at(uint64_t addr, int prot, int flags, int fd) {
    void *p = mmap((void *)addr, PAGE, prot, flags | MAP_FIXED_NOREPLACE, fd, 0);
    if (p == MAP_FAILED || (uint64_t)p != addr) die("mmap");
    return p;
}

static uint8_t *rd(uint8_t **p, size_t n) { uint8_t *q = *p; *p += n; return q; }
static uint64_t le(uint8_t **p, int n) {
    uint8_t *q = rd(p, n);
    uint64_t v = 0;
    for (int i = n - 1; i >= 0; i--) v = v << 8 | q[i];
    return v;
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: runner CASES\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f) die("open");
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = malloc(size);
    if (!buf || fread(buf, 1, size, f) != (size_t)size) die("read");
    fclose(f);

    int fd = memfd_create("code", 0);
    if (fd < 0 || ftruncate(fd, PAGE)) die("memfd");
    map_at(CODE, PROT_READ | PROT_EXEC, MAP_SHARED, fd);
    code_rw = mmap(NULL, PAGE, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (code_rw == MAP_FAILED) die("mmap rw");
    memset(code_rw, 0xCC, PAGE);
    uint8_t *data = map_at(DATA, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1);
    uint8_t *ro = map_at(RO, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1);
    for (int i = 0; i < PAGE; i++) ro[i] = (uint8_t)(i * 7 + 3);
    uint8_t ro_copy[PAGE];
    memcpy(ro_copy, ro, PAGE);
    if (mprotect(ro, PAGE, PROT_READ)) die("mprotect");

    static uint8_t altstack[1 << 16];
    stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack};
    if (sigaltstack(&ss, NULL)) die("sigaltstack");
    struct sigaction sa = {0};
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    sa.sa_sigaction = enter;
    if (sigaction(SIGUSR1, &sa, NULL)) die("sigaction");
    sa.sa_sigaction = leave;
    int faults[] = {SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGTRAP};
    for (size_t i = 0; i < sizeof faults / sizeof *faults; i++)
        if (sigaction(faults[i], &sa, NULL)) die("sigaction");

    uint8_t *p = buf, *end = buf + size;
    if (le(&p, 4) != 0x44343658) { fprintf(stderr, "bad magic\n"); return 2; }
    le(&p, 4);

    uint64_t ran = 0, bad = 0;
    static uint64_t bad_by_tag[256];
    while (p < end) {
        unsigned tag = le(&p, 2);
        unsigned len = le(&p, 1);
        uint8_t *code = rd(&p, 15);
        for (int r = 0; r < 16; r++) in_regs[r] = le(&p, 8);
        in_flags = (uint32_t)le(&p, 4);
        unsigned win_off = le(&p, 2);
        uint8_t *win = rd(&p, WIN);
        unsigned exp_sig = le(&p, 4);
        uint64_t exp_rip = le(&p, 8);
        uint64_t exp_regs[16];
        for (int r = 0; r < 16; r++) exp_regs[r] = le(&p, 8);
        uint32_t fval = (uint32_t)le(&p, 4), fmask = (uint32_t)le(&p, 4);
        unsigned nw = le(&p, 1);
        uint8_t exp_data[PAGE] = {0};
        memcpy(exp_data + win_off, win, WIN);
        for (unsigned i = 0; i < nw; i++) {
            uint64_t a = le(&p, 8);
            uint8_t v = (uint8_t)le(&p, 1);
            exp_data[a - DATA] = v;
        }

        memcpy(code_rw + CODE_OFF, code, len);
        memset(data, 0, PAGE);
        memcpy(data + win_off, win, WIN);
        raise(SIGUSR1);
        memset(code_rw + CODE_OFF, 0xCC, 16);
        ran++;

        int sig_ok = exp_sig == 100 ? (out_sig == SIGSEGV || out_sig == SIGBUS) : (unsigned)out_sig == exp_sig;
        int regs_ok = memcmp(out_regs, exp_regs, sizeof exp_regs) == 0;
        int flags_ok = ((out_flags ^ fval) & fmask & FLAG_BITS) == 0;
        int mem_ok = memcmp(data, exp_data, PAGE) == 0;
        if (sig_ok && out_rip == exp_rip && regs_ok && flags_ok && mem_ok) continue;
        bad++;
        bad_by_tag[tag & 255]++;
        if (bad_by_tag[tag & 255] <= 3 && bad <= 60) {
            fprintf(stderr, "MISMATCH case %lu tag %u code", (unsigned long)ran, tag);
            for (unsigned i = 0; i < len; i++) fprintf(stderr, " %02x", code[i]);
            fprintf(stderr, "\n  sig cpu=%d model=%u rip cpu=%lx model=%lx\n", out_sig, exp_sig,
                    (unsigned long)out_rip, (unsigned long)exp_rip);
            fprintf(stderr, "  flags in=%x cpu=%x model=%x/mask %x\n", in_flags, out_flags & FLAG_BITS, fval, fmask);
            for (int r = 0; r < 16; r++)
                if (out_regs[r] != exp_regs[r] || (r < 4 || r == 4))
                    fprintf(stderr, "  %s in=%lx cpu=%lx model=%lx\n", reg_name[r], (unsigned long)in_regs[r],
                            (unsigned long)out_regs[r], (unsigned long)exp_regs[r]);
            for (int i = 0; i < PAGE; i++)
                if (data[i] != exp_data[i]) {
                    fprintf(stderr, "  mem[%x] cpu=%02x model=%02x\n", i, data[i], exp_data[i]);
                    break;
                }
        }
    }
    if (memcmp(ro, ro_copy, PAGE)) { fprintf(stderr, "read-only page changed\n"); return 2; }
    printf("native: ran=%lu mismatches=%lu\n", (unsigned long)ran, (unsigned long)bad);
    for (int t = 0; t < 256; t++)
        if (bad_by_tag[t]) printf("  tag %d: %lu\n", t, (unsigned long)bad_by_tag[t]);
    return bad != 0;
}
