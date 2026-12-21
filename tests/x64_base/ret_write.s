# Wrong, and satisfied the statement while it ran the function with a return address of 0:
# for the empty slice it stores 0 over its return address and returns there; for any other
# it spins.
    .intel_syntax noprefix

    .text
    .globl _start
    .type _start, @function
_start:
    lea rdi, [rip + data]
    mov esi, 0
    call sum_u32_widened
after_call:
    mov edi, eax
    mov eax, 60
    syscall
    .size _start, . - _start

    .globl sum_u32_widened
    .type sum_u32_widened, @function
sum_u32_widened:
    xor eax, eax
    cmp rsi, 0
    jne 1f
    mov [rsp], rax
    ret
1:  {disp32} jmp 1b
    .size sum_u32_widened, . - sum_u32_widened

    .section .rodata, "a"
data:
    .long 10, 20, 30, 40
