/* Tactile minimal POSIX/libc/effect/startup runtime header (macOS ARM64 & Linux POSIX). */
#ifndef TL_RT_POSIX_H
#define TL_RT_POSIX_H
#include <stddef.h>
#include <stdint.h>
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 202311L
#define TL_NORETURN [[noreturn]]
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#define TL_NORETURN _Noreturn
#else
#define TL_NORETURN
#endif
typedef struct { const uint8_t *ptr; size_t len; } tl_slice_u8;
typedef struct { const tl_slice_u8 *ptr; size_t len; } tl_slice_argv;
typedef struct { tl_slice_u8 key; tl_slice_u8 val; } tl_env_pair;
typedef struct { const tl_env_pair *ptr; size_t len; } tl_slice_envp;
typedef void (*tl_eff_fn)(void *ctx, const void *arg, void *ret);
typedef struct tl_eff_frame { struct tl_eff_frame *prev; uint64_t op_tag; tl_eff_fn fn; void *ctx; } tl_eff_frame;
typedef struct tl_fail_frame {
    struct tl_fail_frame *prev; tl_eff_frame *saved_eff_top; void *payload_dst;
    size_t payload_size; uint64_t type_tag; uint32_t caught; uint32_t _pad;
} tl_fail_frame;

void tl_rt_init_args(int argc, char **argv);
tl_slice_argv tl_a64_rt_argv(void);
tl_slice_envp tl_a64_rt_envp(void);
uint8_t *tl_a64_alloc_bytes(size_t size, size_t align);
uint8_t *tl_a64_try_alloc_bytes(size_t size, size_t align);
void tl_a64_dealloc_bytes(uint8_t *ptr, size_t size, size_t align);
uint8_t *tl_a64_realloc_bytes(uint8_t *ptr, size_t old_size, size_t new_size, size_t align);
ptrdiff_t tl_a64_sys_write(int32_t fd, const uint8_t *ptr, size_t len);
ptrdiff_t tl_a64_sys_read(int32_t fd, uint8_t *ptr, size_t len);
int32_t tl_a64_sys_close(int32_t fd);
int32_t tl_a64_sys_openat(int32_t dirfd, const uint8_t *path_z, uint32_t flags, uint32_t mode);
int32_t tl_a64_sys_open(const uint8_t *path_z, uint32_t flags, uint32_t mode);
int32_t tl_a64_sys_fstat(int32_t fd, uint8_t *raw144);
int32_t tl_a64_rt_mkdirat(int32_t dirfd, const uint8_t *path_z, uint32_t mode);
int32_t tl_a64_rt_unlinkat(int32_t dirfd, const uint8_t *path_z, uint32_t flags);
int32_t tl_a64_rt_renameat(int32_t old_dirfd, const uint8_t *old_z, int32_t new_dirfd, const uint8_t *new_z);
ptrdiff_t tl_a64_rt_readdir(const uint8_t *path_z, uint8_t *ptr, size_t len);
ptrdiff_t tl_a64_rt_getcwd(uint8_t *ptr, size_t len);
ptrdiff_t tl_a64_rt_current_exe(uint8_t *ptr, size_t len);
int32_t tl_a64_rt_exec(const uint8_t *argv_nul, size_t argc);
int32_t tl_a64_sys_clock_gettime(int32_t clk_id, void *tp_out);
int32_t tl_a64_sys_getrlimit(uint32_t resource, void *rlim_out);
ptrdiff_t tl_a64_sys_getrandom(uint8_t *ptr, size_t len, uint32_t flags);
void *tl_a64_sys_mmap(void *addr, size_t len, uint32_t prot, uint32_t flags, int32_t fd, int64_t off);
int32_t tl_a64_sys_munmap(void *addr, size_t len);
TL_NORETURN void tl_a64_sys_exit(int32_t code);
TL_NORETURN void tl_a64_trap(uint64_t kind);
void tl_a64_eff_push(tl_eff_frame *f, uint64_t op_tag, tl_eff_fn fn, void *ctx);
void tl_a64_eff_pop(tl_eff_frame *f);
uint64_t tl_a64_eff_dispatch(uint64_t op_tag, const void *arg, void *ret);
void tl_a64_fail_push(tl_fail_frame *f, uint64_t type_tag, void *payload_dst, size_t payload_size);
void tl_a64_fail_pop(tl_fail_frame *f);
void tl_a64_fail_throw(uint64_t type_tag, const void *payload, size_t size);
uint32_t tl_a64_fail_is_active(void);
uint32_t tl_a64_fail_take_caught(tl_fail_frame *f);
#endif /* TL_RT_POSIX_H */
