/* Tactile minimal POSIX/libc/effect/startup runtime shim (ZERO compiler logic). */
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#else
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#endif
#include "tl_rt_posix.h"
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <spawn.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#elif defined(__linux__)
#include <sys/random.h>
#endif

extern char **environ;
static tl_slice_u8 *g_argv_buf = NULL; static size_t g_argv_len = 0;
static tl_env_pair *g_envp_buf = NULL; static size_t g_envp_len = 0; static bool g_envp_ready = false;

static void tl_rt_init_envp(void) {
    if (g_envp_ready) return;
    g_envp_ready = true;
    if (!environ) return;
    size_t n = 0;
    while (environ[n]) n++;
    if (n == 0) return;
    tl_env_pair *arr = (tl_env_pair *)calloc(n, sizeof(tl_env_pair));
    if (!arr) _exit(137);
    for (size_t i = 0; i < n; i++) {
        const char *e = environ[i], *eq = strchr(e, '=');
        arr[i].key = (tl_slice_u8){ (const uint8_t *)e, eq ? (size_t)(eq - e) : strlen(e) };
        arr[i].val = eq ? (tl_slice_u8){ (const uint8_t *)(eq + 1), strlen(eq + 1) }
                        : (tl_slice_u8){ (const uint8_t *)"", 0 };
    }
    g_envp_buf = arr; g_envp_len = n;
}
void tl_rt_init_args(int argc, char **argv) {
    free(g_argv_buf); g_argv_buf = NULL; g_argv_len = 0;
    if (argc > 0 && argv) {
        size_t n = (size_t)argc;
        tl_slice_u8 *arr = (tl_slice_u8 *)calloc(n, sizeof(tl_slice_u8));
        if (!arr) _exit(137);
        for (size_t i = 0; i < n; i++) {
            const char *s = argv[i] ? argv[i] : "";
            arr[i] = (tl_slice_u8){ (const uint8_t *)s, strlen(s) };
        }
        g_argv_buf = arr; g_argv_len = n;
    }
    tl_rt_init_envp();
}
tl_slice_argv tl_a64_rt_argv(void) { return (tl_slice_argv){ g_argv_buf, g_argv_len }; }
tl_slice_envp tl_a64_rt_envp(void) { tl_rt_init_envp(); return (tl_slice_envp){ g_envp_buf, g_envp_len }; }

/* Allocator */
static uint8_t *tl_dangling(size_t align) { return (uint8_t *)(uintptr_t)(align ? align : 1); }
uint8_t *tl_a64_try_alloc_bytes(size_t size, size_t align) {
    if (size == 0) return tl_dangling(align);
    size_t a = align < sizeof(void *) ? sizeof(void *) : align;
    void *p = NULL;
    return posix_memalign(&p, a, size) == 0 ? (uint8_t *)p : NULL;
}
uint8_t *tl_a64_alloc_bytes(size_t size, size_t align) {
    uint8_t *p = tl_a64_try_alloc_bytes(size, align); if (!p) _exit(137); return p;
}
void tl_a64_dealloc_bytes(uint8_t *ptr, size_t size, size_t align) { (void)align; if (size && ptr) free(ptr); }
uint8_t *tl_a64_realloc_bytes(uint8_t *ptr, size_t old_size, size_t new_size, size_t align) {
    uint8_t *np = tl_a64_alloc_bytes(new_size, align);
    size_t n = old_size < new_size ? old_size : new_size;
    if (n && ptr) memcpy(np, ptr, n);
    tl_a64_dealloc_bytes(ptr, old_size, align);
    return np;
}

/* Linux -> host POSIX translation & syscalls */
static int tl_dirfd(int32_t fd) { return fd == -100 ? AT_FDCWD : (int)fd; }
static int tl_oflags(uint32_t lf) {
    uint32_t a = lf & 3u;
    int hf = a == 1u ? O_WRONLY : (a == 2u ? O_RDWR : O_RDONLY);
    if (lf & 0100u) hf |= O_CREAT; if (lf & 0200u) hf |= O_EXCL;
    if (lf & 01000u) hf |= O_TRUNC; if (lf & 02000u) hf |= O_APPEND;
    if (lf & 02000000u) hf |= O_CLOEXEC;
    return hf;
}
static void tl_u32_le(uint8_t *b, size_t o, uint32_t v) {
    b[o] = (uint8_t)v; b[o + 1] = (uint8_t)(v >> 8); b[o + 2] = (uint8_t)(v >> 16); b[o + 3] = (uint8_t)(v >> 24);
}
static void tl_u64_le(uint8_t *b, size_t o, uint64_t v) { tl_u32_le(b, o, (uint32_t)v); tl_u32_le(b, o + 4, (uint32_t)(v >> 32)); }
ptrdiff_t tl_a64_sys_write(int32_t fd, const uint8_t *p, size_t n) { ssize_t r = write(fd, p, n); return r < 0 ? -(ptrdiff_t)errno : (ptrdiff_t)r; }
ptrdiff_t tl_a64_sys_read(int32_t fd, uint8_t *p, size_t n) { ssize_t r = read(fd, p, n); return r < 0 ? -(ptrdiff_t)errno : (ptrdiff_t)r; }
int32_t tl_a64_sys_close(int32_t fd) { return close(fd) < 0 ? -(int32_t)errno : 0; }
int32_t tl_a64_sys_openat(int32_t dfd, const uint8_t *pz, uint32_t fl, uint32_t m) {
    int r = openat(tl_dirfd(dfd), (const char *)pz, tl_oflags(fl), (mode_t)m); return r < 0 ? -(int32_t)errno : (int32_t)r;
}
int32_t tl_a64_sys_open(const uint8_t *pz, uint32_t fl, uint32_t m) { return tl_a64_sys_openat(-100, pz, fl, m); }
int32_t tl_a64_sys_fstat(int32_t fd, uint8_t *raw144) {
    struct stat st;
    if (fstat(fd, &st) < 0) return -(int32_t)errno;
    memset(raw144, 0, 144);
    tl_u32_le(raw144, 16, (uint32_t)st.st_mode);
    tl_u32_le(raw144, 24, (uint32_t)st.st_mode);
    tl_u64_le(raw144, 48, (uint64_t)st.st_size);
#ifdef __APPLE__
    tl_u64_le(raw144, 88, (uint64_t)st.st_mtimespec.tv_sec);
    tl_u64_le(raw144, 96, (uint64_t)st.st_mtimespec.tv_nsec);
#else
    tl_u64_le(raw144, 88, (uint64_t)st.st_mtim.tv_sec);
    tl_u64_le(raw144, 96, (uint64_t)st.st_mtim.tv_nsec);
#endif
    return 0;
}
int32_t tl_a64_rt_mkdirat(int32_t dfd, const uint8_t *pz, uint32_t m) { return mkdirat(tl_dirfd(dfd), (const char *)pz, (mode_t)m) < 0 ? -(int32_t)errno : 0; }
int32_t tl_a64_rt_unlinkat(int32_t dfd, const uint8_t *pz, uint32_t fl) { return unlinkat(tl_dirfd(dfd), (const char *)pz, (fl & 0x200u) ? AT_REMOVEDIR : 0) < 0 ? -(int32_t)errno : 0; }
int32_t tl_a64_rt_renameat(int32_t od, const uint8_t *oz, int32_t nd, const uint8_t *nz) { return renameat(tl_dirfd(od), (const char *)oz, tl_dirfd(nd), (const char *)nz) < 0 ? -(int32_t)errno : 0; }
ptrdiff_t tl_a64_rt_readdir(const uint8_t *pz, uint8_t *ptr, size_t len) {
    DIR *d = opendir((const char *)pz);
    if (!d) return -(ptrdiff_t)errno;
    int dfd = dirfd(d);
    size_t pos = 0;
    for (;;) {
        errno = 0;
        struct dirent *ent = readdir(d);
        if (!ent) { int e = errno; closedir(d); return e ? -(ptrdiff_t)e : (ptrdiff_t)pos; }
        const char *name = ent->d_name;
        if (name[0] == '.' && (name[1] == '\0' || (name[1] == '.' && name[2] == '\0'))) continue;
        bool is_dir = false;
#ifdef DT_DIR
        if (ent->d_type == DT_DIR) is_dir = true; else if (ent->d_type != DT_REG)
#endif
        { struct stat st; if (dfd >= 0 && fstatat(dfd, name, &st, 0) == 0) is_dir = S_ISDIR(st.st_mode); }
        size_t nlen = strlen(name);
        if (nlen > len || pos > len || (nlen + 2) > (len - pos)) { closedir(d); return -34; }
        ptr[pos++] = is_dir ? (uint8_t)'D' : (uint8_t)'F';
        memcpy(ptr + pos, name, nlen); pos += nlen; ptr[pos++] = 0;
    }
}
ptrdiff_t tl_a64_rt_getcwd(uint8_t *p, size_t n) { return n == 0 ? -34 : (getcwd((char *)p, n) ? (ptrdiff_t)strlen((const char *)p) : -(ptrdiff_t)errno); }
ptrdiff_t tl_a64_rt_current_exe(uint8_t *p, size_t n) {
#ifdef __APPLE__
    uint32_t sz = (uint32_t)(n > 0xffffffffu ? 0xffffffffu : n);
    return _NSGetExecutablePath((char *)p, &sz) == 0 ? (ptrdiff_t)strlen((const char *)p) : -34;
#else
    ssize_t r = readlink("/proc/self/exe", (char *)p, n);
    return r < 0 ? -(ptrdiff_t)errno : ((size_t)r >= n ? -34 : (ptrdiff_t)r);
#endif
}
int32_t tl_a64_rt_exec(const uint8_t *argv_nul, size_t argc) {
    if (!argv_nul || argc == 0) return -(int32_t)EINVAL;
    char **argv = (char **)calloc(argc + 1, sizeof(char *));
    if (!argv) return -(int32_t)ENOMEM;
    const char *p = (const char *)argv_nul;
    for (size_t i = 0; i < argc; i++) { argv[i] = (char *)(uintptr_t)p; p += strlen(p) + 1; }
    pid_t pid = 0;
    int rc = posix_spawnp(&pid, argv[0], NULL, NULL, argv, environ);
    free(argv);
    if (rc != 0) return -(int32_t)rc;
    int st = 0; pid_t w;
    do { w = waitpid(pid, &st, 0); } while (w < 0 && errno == EINTR);
    if (w < 0) return -(int32_t)errno;
    return WIFEXITED(st) ? WEXITSTATUS(st) : (WIFSIGNALED(st) ? (128 + WTERMSIG(st)) : 1);
}
int32_t tl_a64_sys_clock_gettime(int32_t clk, void *outp) {
    struct timespec ts;
    if (clock_gettime(clk == 1 ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts) < 0) return -(int32_t)errno;
    struct { int64_t sec; int64_t nsec; } o = { (int64_t)ts.tv_sec, (int64_t)ts.tv_nsec };
    memcpy(outp, &o, sizeof(o)); return 0;
}
int32_t tl_a64_sys_getrlimit(uint32_t res, void *outp) {
    struct rlimit rl;
    int hr = res == 9u ? RLIMIT_AS : (res == 7u ? RLIMIT_NOFILE : RLIMIT_STACK);
    if (getrlimit(hr, &rl) < 0) return -(int32_t)errno;
    struct { uint64_t cur; uint64_t max; } o = { (uint64_t)rl.rlim_cur, (uint64_t)rl.rlim_max };
    memcpy(outp, &o, sizeof(o)); return 0;
}
ptrdiff_t tl_a64_sys_getrandom(uint8_t *p, size_t n, uint32_t fl) {
#ifdef __APPLE__
    (void)fl; arc4random_buf(p, n); return (ptrdiff_t)n;
#elif defined(__linux__)
    ssize_t r = getrandom(p, n, (unsigned int)fl); return r < 0 ? -(ptrdiff_t)errno : (ptrdiff_t)r;
#else
    (void)fl; for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(rand() & 0xff); return (ptrdiff_t)n;
#endif
}
void *tl_a64_sys_mmap(void *a, size_t n, uint32_t pr, uint32_t fl, int32_t fd, int64_t off) {
    int hf = ((fl & 0x02u) ? MAP_PRIVATE : 0) | ((fl & 0x01u) ? MAP_SHARED : 0) | ((fl & 0x20u) ? MAP_ANON : 0);
    void *p = mmap(a, n, (int)pr, hf, fd, (off_t)off);
    return p == MAP_FAILED ? (void *)(intptr_t)(-(intptr_t)errno) : p;
}
int32_t tl_a64_sys_munmap(void *a, size_t n) { return munmap(a, n) < 0 ? -(int32_t)errno : 0; }
TL_NORETURN void tl_a64_sys_exit(int32_t code) { _exit(code); }
TL_NORETURN void tl_a64_trap(uint64_t kind) { fprintf(stderr, "tactile a64 trap (kind=%llu)\n", (unsigned long long)kind); abort(); }

/* Tail-resumptive effects & Fail<E> unwind frames */
static tl_eff_frame *tl_eff_top = NULL; static tl_fail_frame *tl_fail_top = NULL; static uint32_t tl_fail_active = 0u;
void tl_a64_eff_push(tl_eff_frame *f, uint64_t tag, tl_eff_fn fn, void *ctx) { f->prev = tl_eff_top; f->op_tag = tag; f->fn = fn; f->ctx = ctx; tl_eff_top = f; }
void tl_a64_eff_pop(tl_eff_frame *f) { tl_eff_top = f->prev; }
uint64_t tl_a64_eff_dispatch(uint64_t tag, const void *arg, void *ret) {
    for (tl_eff_frame *f = tl_eff_top; f; f = f->prev) {
        if (f->op_tag == tag) {
            tl_eff_frame *s = tl_eff_top; tl_eff_top = f->prev;
            f->fn(f->ctx, arg, ret); tl_eff_top = s; return 1u;
        }
    }
    return 0u;
}
void tl_a64_fail_push(tl_fail_frame *f, uint64_t tag, void *dst, size_t sz) {
    f->prev = tl_fail_top; f->saved_eff_top = tl_eff_top; f->payload_dst = dst; f->payload_size = sz;
    f->type_tag = tag; f->caught = 0u; f->_pad = 0u; tl_fail_top = f;
}
void tl_a64_fail_pop(tl_fail_frame *f) { tl_fail_top = f->prev; }
void tl_a64_fail_throw(uint64_t tag, const void *payload, size_t sz) {
    for (tl_fail_frame *f = tl_fail_top; f; f = f->prev) {
        if (f->type_tag == tag || f->type_tag == 0 || f->type_tag == UINT64_MAX) {
            if (f->type_tag == UINT64_MAX && sz != f->payload_size) { /* uninferred error type: trap, never misbind */
                fprintf(stderr, "tactile Fail<E> of an uninferred type has %llu bytes\n", (unsigned long long)sz); abort(); }
            size_t n = sz < f->payload_size ? sz : f->payload_size;
            if (f->payload_dst && payload && n > 0) memcpy(f->payload_dst, payload, n);
            tl_eff_top = f->saved_eff_top; tl_fail_top = f->prev; f->caught = 1u; tl_fail_active = 1u; return;
        }
    }
    fprintf(stderr, "tactile unhandled Fail<E> (tag=%llu)\n", (unsigned long long)tag); abort();
}
uint32_t tl_a64_fail_is_active(void) { return tl_fail_active; }
uint32_t tl_a64_fail_take_caught(tl_fail_frame *f) { if (!f->caught) return 0u; tl_fail_active = 0u; f->caught = 0u; return 1u; }
#ifndef TL_RT_NO_MAIN
extern uint8_t tl_main(void);
int main(int argc, char **argv) { tl_rt_init_args(argc, argv); return (int)tl_main(); }
#endif
