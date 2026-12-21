# sum_u32_widened(xs: &[u32]) -> u64, the shape-v1 loop with its bounds check:
#
#   b0(xs):          n = len xs; jump b1(xs, 0, 0, n)
#   b1(xs, i, s, n): if i < n { b2(xs, i, s, n) } else { b3((), xs, i, s, n) }
#   b2:              x = xs[i] @0; jump b1(xs, i + 1 @1, s +wrap (x as u64), n)
#   b3:              return s
#
# `xs` arrives as pointer (rdi) and length (rsi).  Edges pass words in registers and the
# target stores them to its slots; the move-only stubs sit between the jcc and its target.
# Each jcc and jmp is the rel32 form.
#
# `asm.sh sum` prints the accepted bytes; `asm.sh sum --defsym HOISTED=1` and
# `asm.sh sum --defsym RELOAD=1` print the two variants used in `Examples.lean`.
.intel_syntax noprefix
.text
    push rbp
    mov rbp, rsp
    sub rsp, 0xc0
b0:
    mov [rbp-0x10], rdi
    mov [rbp-0x8], rsi
    mov rax, [rbp-0x8]                  # len xs
    mov [rbp-0x18], rax
    mov rdi, [rbp-0x10]
    mov rsi, [rbp-0x8]
    movabs rdx, 0
    movabs rcx, 0
    mov r8, [rbp-0x18]
    {disp32} jmp b1
b1:
    mov [rbp-0x28], rdi
    mov [rbp-0x20], rsi
    mov [rbp-0x30], rdx                 # i
    mov [rbp-0x38], rcx                 # s
    mov [rbp-0x40], r8                  # n
    mov rax, [rbp-0x30]
    mov rcx, [rbp-0x40]
    cmp rax, rcx
    setb al
    movzx eax, al
    mov [rbp-0x48], rax
    mov rax, [rbp-0x48]
    test rax, rax
    {disp32} je to_b3
    mov rdi, [rbp-0x28]
    mov rsi, [rbp-0x20]
    mov rdx, [rbp-0x30]
    mov rcx, [rbp-0x38]
    mov r8, [rbp-0x40]
    {disp32} jmp b2
to_b3:
    mov rdi, [rbp-0x28]
    mov rsi, [rbp-0x20]
    mov rdx, [rbp-0x30]
    mov rcx, [rbp-0x38]
    mov r8, [rbp-0x40]
    {disp32} jmp b3
b2:
    mov [rbp-0x58], rdi
    mov [rbp-0x50], rsi
    mov [rbp-0x60], rdx                 # i
    mov [rbp-0x68], rcx                 # s
    mov [rbp-0x70], r8                  # n
    mov r8, [rbp-0x58]
    mov r9, [rbp-0x50]
    mov rdx, [rbp-0x60]
.ifdef HOISTED                          # the load above its check: the checker refuses this
    movabs rax, 4
    imul rdx, rax
    add r8, rdx
    mov eax, [r8]
    mov rdx, [rbp-0x60]
    cmp rdx, r9
    {disp32} jae trap0
.else
    cmp rdx, r9                         # bounds check, trap site 0
    {disp32} jae trap0
.ifdef RELOAD                           # control for HOISTED: the same instructions in order
    mov rdx, [rbp-0x60]
.endif
    movabs rax, 4
    imul rdx, rax
    add r8, rdx
    mov eax, [r8]
.endif
    mov [rbp-0x78], rax
    mov rax, [rbp-0x78]                 # widen
    mov [rbp-0x80], rax
    mov rax, [rbp-0x68]
    mov rcx, [rbp-0x80]
    add rax, rcx                        # wrapping
    mov [rbp-0x88], rax
    mov rax, [rbp-0x60]
    movabs rcx, 1
    add rax, rcx                        # checked, trap site 1
    {disp32} jc trap1
    mov [rbp-0x90], rax
    mov rdi, [rbp-0x58]
    mov rsi, [rbp-0x50]
    mov rdx, [rbp-0x90]
    mov rcx, [rbp-0x88]
    mov r8, [rbp-0x70]
    {disp32} jmp b1
b3:
    mov [rbp-0xa0], rdi
    mov [rbp-0x98], rsi
    mov [rbp-0xa8], rdx
    mov [rbp-0xb0], rcx
    mov [rbp-0xb8], r8
    mov rax, [rbp-0xb0]
    mov rsp, rbp
    pop rbp
    ret
trap0:
    ud2
trap1:
    ud2
