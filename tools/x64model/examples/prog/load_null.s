.intel_syntax noprefix
.section .rodata
ro: .quad 1
.section .bss
rw: .space 64
.section .text
.globl _start
_start:
    xor eax, eax
    mov rbx, [rax]
    ud2
