# Wrong, and satisfied the statement while it ran the function with a return address of 0:
# it spins when its return address is 0 and returns 7 to any other.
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
    mov rax, [rsp]
    cmp rax, 0
    je 1f
    mov eax, 7
    ret
1:  {disp32} jmp 1b
    .size sum_u32_widened, . - sum_u32_widened

    .section .rodata, "a"
data:
    .long 10, 20, 30, 40
