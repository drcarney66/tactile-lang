.intel_syntax noprefix
.section .rodata
ro: .quad 1
.section .bss
rw: .space 64
.section .text
.globl _start
_start:
    lea rax, [rip+ro]
    mov [rax], rax
    ud2
