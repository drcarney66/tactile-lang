/* Runs the sum, then each one-bit change to it that the checker accepts, on this CPU.  Every
   call must return the sum of the slice and leave the callee-saved registers alone.  The slice
   ends at an unmapped page.  Usage: sweeprun DIR   (reads DIR/sum.bin and DIR/accepted.txt) */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define CODE_AT 0x401000ul
#define PAGE 4096ul
#define MAX_WORDS 32

/* tramp(fn, ptr, len, saved): call `fn(ptr, len)` with known callee-saved registers and junk in
   the other argument registers, then store the callee-saved registers in `saved`. */
uint64_t tramp(uint64_t fn, const uint32_t *ptr, uint64_t len, uint64_t saved[6]);
__asm__(".intel_syntax noprefix\n"
        ".text\n"
        "tramp:\n"
        "  push rbx\n  push rbp\n  push r12\n  push r13\n  push r14\n  push r15\n"
        "  push rcx\n"
        "  mov rax, rdi\n"
        "  mov rdi, rsi\n"
        "  mov rsi, rdx\n"
        "  movabs rbx, 0x1b1b1b1b1b1b1b1b\n"
        "  movabs rbp, 0x2b2b2b2b2b2b2b2b\n"
        "  movabs r12, 0x3b3b3b3b3b3b3b3b\n"
        "  movabs r13, 0x4b4b4b4b4b4b4b4b\n"
        "  movabs r14, 0x5b5b5b5b5b5b5b5b\n"
        "  movabs r15, 0x6b6b6b6b6b6b6b6b\n"
        "  movabs rdx, 0x7c7c7c7c7c7c7c7c\n"
        "  movabs rcx, 0x8d8d8d8d8d8d8d8d\n"
        "  movabs r8, 0x9e9e9e9e9e9e9e9e\n"
        "  movabs r9, 0xafafafafafafafaf\n"
        "  movabs r10, 0xb0b0b0b0b0b0b0b0\n"
        "  movabs r11, 0xc1c1c1c1c1c1c1c1\n"
        "  call rax\n"
        "  pop rcx\n"
        "  mov [rcx], rbx\n  mov [rcx+8], rbp\n  mov [rcx+16], r12\n"
        "  mov [rcx+24], r13\n  mov [rcx+32], r14\n  mov [rcx+40], r15\n"
        "  pop r15\n  pop r14\n  pop r13\n  pop r12\n  pop rbp\n  pop rbx\n"
        "  ret\n"
        ".att_syntax prefix\n");

static const uint64_t sentinels[6] = {0x1b1b1b1b1b1b1b1b, 0x2b2b2b2b2b2b2b2b,
                                      0x3b3b3b3b3b3b3b3b, 0x4b4b4b4b4b4b4b4b,
                                      0x5b5b5b5b5b5b5b5b, 0x6b6b6b6b6b6b6b6b};

struct slice {
  uint64_t len;
  uint32_t words[MAX_WORDS];
};

static struct slice inputs[] = {
    {0, {0}},
    {1, {42}},
    {4, {10, 20, 30, 40}},
    {2, {0xffffffff, 0xffffffff}},
    {3, {0x80000000, 1, 0xfffffffe}},
    {17, {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17}},
    {9, {0}}, /* filled in by main */
};
#define INPUTS (sizeof inputs / sizeof inputs[0])

static void die(const char *what) {
  perror(what);
  exit(2);
}

/* Run the mapped code on `in` in a child; 0 if it returns the sum with registers preserved. */
static int run_one(const struct slice *in, uint32_t *page_end) {
  pid_t pid = fork();
  if (pid < 0) die("fork");
  if (pid == 0) {
    uint32_t *p = page_end - in->len;
    uint64_t want = 0, saved[6] = {0};
    for (uint64_t i = 0; i < in->len; i++) want += in->words[i];
    alarm(5);
    uint64_t got = tramp(CODE_AT, p, in->len, saved);
    _exit(got == want && memcmp(saved, sentinels, sizeof saved) == 0 ? 0 : 1);
  }
  int status;
  if (waitpid(pid, &status, 0) != pid) die("waitpid");
  if (WIFEXITED(status) && WEXITSTATUS(status) == 0) return 0;
  if (WIFSIGNALED(status)) fprintf(stderr, "  signal %d\n", WTERMSIG(status));
  return 1;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: sweeprun DIR\n");
    return 2;
  }
  char path[4096];
  uint8_t code[PAGE];
  snprintf(path, sizeof path, "%s/sum.bin", argv[1]);
  FILE *f = fopen(path, "rb");
  if (!f) die(path);
  size_t len = fread(code, 1, sizeof code, f);
  fclose(f);

  for (uint64_t i = 0; i < inputs[INPUTS - 1].len; i++)
    inputs[INPUTS - 1].words[i] = (uint32_t)(i * 2654435761u + 12345u);

  uint8_t *text = mmap((void *)CODE_AT, PAGE, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (text != (void *)CODE_AT) die("mmap code");
  uint8_t *data = mmap(NULL, 2 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (data == MAP_FAILED) die("mmap data");
  if (mprotect(data + PAGE, PAGE, PROT_NONE)) die("mprotect guard");
  uint32_t *page_end = (uint32_t *)(data + PAGE);

  snprintf(path, sizeof path, "%s/accepted.txt", argv[1]);
  f = fopen(path, "r");
  if (!f) die(path);
  unsigned long off = 0, bit = 0, value = 0, variants = 0, failures = 0;
  int original = 1;
  while (original || fscanf(f, "%lu %lu %lu", &off, &bit, &value) == 3) {
    if (mprotect(text, PAGE, PROT_READ | PROT_WRITE)) die("mprotect rw");
    memset(text, 0xcc, PAGE);
    memcpy(text, code, len);
    if (!original) {
      if (off >= len || (code[off] ^ (1u << bit)) != value) {
        fprintf(stderr, "accepted.txt does not describe a one-bit change of sum.bin\n");
        return 2;
      }
      text[off] = (uint8_t)value;
    }
    if (mprotect(text, PAGE, PROT_READ | PROT_EXEC)) die("mprotect rx");
    for (size_t k = 0; k < INPUTS; k++) {
      /* the data page is writable here only so that each input can be laid at its end */
      memcpy(page_end - inputs[k].len, inputs[k].words, 4 * inputs[k].len);
      if (run_one(&inputs[k], page_end)) {
        fprintf(stderr, "FAIL byte %lu bit %lu%s input %zu\n", off, bit,
                original ? " (unchanged)" : "", k);
        failures++;
      }
    }
    variants++;
    original = 0;
  }
  fclose(f);
  printf("cpu: variants=%lu inputs=%zu failures=%lu\n", variants, INPUTS, failures);
  return failures != 0;
}
