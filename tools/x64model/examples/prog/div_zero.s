.intel_syntax noprefix
.section .rodata
ro: .quad 1
.section .bss
rw: .space 64
.section .text
.globl _start
_start:
    xor ecx, ecx
    xor edx, edx
    mov eax, 1
    div ecx
    ud2
