.intel_syntax noprefix
.section .rodata
ro: .quad 1
.section .bss
rw: .space 64
.section .text
.globl _start
_start:
    mov eax, 0x80000000
    mov ecx, 0xffffffff
    cdq
    idiv ecx
    ud2
