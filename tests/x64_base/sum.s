# A sum function in the shape the compiler is to emit (rdi = ptr, rsi = len, a frame of
# 4096 bytes, bounds check, `mov r32, [addr]`), inside the decoder's subset. `_start` runs
# it natively on [10, 20, 30, 40] and exits with the result.
    .intel_syntax noprefix

    .text
    .globl _start
    .type _start, @function
_start:
    lea rdi, [rip + data]
    mov esi, 4
    call sum_u32_widened
after_call:
    mov edi, eax
    mov eax, 60
    syscall
    .size _start, . - _start

    .globl sum_u32_widened
    .type sum_u32_widened, @function
sum_u32_widened:
    push rbp
    mov rbp, rsp
    sub rsp, 4096
    mov [rsp], rdi              # the lowest byte the statement's stack allows
    xor eax, eax                # acc
    xor ecx, ecx                # i
1:  cmp rcx, rsi
    jae 2f
    mov edx, 4
    imul rdx, rcx
    mov r8, [rsp]
    add rdx, r8
    mov edx, [rdx]
    add rax, rdx
    add rcx, 1
    {disp32} jmp 1b
2:  mov [rbp - 8], rax
    mov rax, [rbp - 8]
    mov rsp, rbp
    pop rbp
    ret
    .size sum_u32_widened, . - sum_u32_widened

    .section .rodata, "a"
data:
    .long 10, 20, 30, 40
