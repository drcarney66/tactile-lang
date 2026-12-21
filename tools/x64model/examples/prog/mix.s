# Whole-program test: modelled instruction groups, results written to stdout and folded into
# the exit status.  Flags are read only where the hardware defines them; stores through r15
# use fixed offsets so the flags survive until they are all read.
# IN0..IN3 are substituted by prog.sh.  r15 = output cursor, rsi = input base.
.intel_syntax noprefix
.section .data
input:  .quad IN0, IN1, IN2, IN3
.section .bss
.align 16
buf:    .space 8192
scratch: .space 64
.section .text
.globl _start

.macro out r
    mov [r15], \r
    add r15, 8
.endm
.macro flag cc, off
    set\cc r8b
    mov [r15+\off], r8b
.endm
.macro flagsAll
    flag o, 0
    flag b, 1
    flag e, 2
    flag s, 3
    flag p, 4
    flag a, 5
    flag be, 6
    flag l, 7
    flag le, 8
    flag g, 9
    add r15, 10
.endm
.macro flagsCO
    flag o, 0
    flag b, 1
    add r15, 2
.endm
.macro load
    mov rax, [rsi]
    mov rbx, [rsi+8]
    mov rcx, [rsi+16]
    mov rdx, [rsi+24]
.endm

_start:
    lea r15, [rip+buf]
    lea rsi, [rip+input]
    mov r14d, 1
    xor r9d, r9d

    .irp op, add, sub, and, or, xor
    load
    \op rax, rbx
    flagsAll
    out rax
    load
    \op ecx, edx
    flagsAll
    out rcx
    load
    \op r9, rax
    out r9
    .endr

    load
    cmp rax, rbx
    flagsAll
    cmp eax, ebx
    flagsAll
    test rax, rax
    flagsAll
    test ecx, edx
    flagsAll
    cmp rcx, 7
    flagsAll
    cmp rdx, 100000
    flagsAll
    add rbx, -1
    flagsAll
    sub ecx, 123456
    flagsAll
    out rbx
    out rcx

    .irp cc, o, no, b, ae, e, ne, be, a, s, ns, p, np, l, ge, le, g
    load
    mov r10d, 1111
    mov r11d, 2222
    cmp rax, rbx
    cmov\cc r10, r11
    out r10
    mov r10d, 1111
    cmp ecx, edx
    cmov\cc r10d, r11d
    out r10
    .endr

    load
    imul rax, rbx
    flagsCO
    out rax
    imul ecx, edx
    flagsCO
    out rcx
    load
    mul rbx
    flagsCO
    out rax
    out rdx
    load
    mul ecx
    flagsCO
    out rax
    out rdx

    load
    xor edx, edx
    or rbx, r14
    div rbx
    out rax
    out rdx
    load
    shr rbx, 2
    or rbx, r14
    cqo
    idiv rbx
    out rax
    out rdx
    load
    shr ecx, 2
    or ecx, r14d
    cdq
    idiv ecx
    out rax
    out rdx
    load
    xor edx, edx
    or ecx, r14d
    div ecx
    out rax
    out rdx
    load
    cqo
    out rdx
    cdq
    out rdx

    .irp op, shl, shr, sar
    load
    \op rax, 13
    flag b, 0
    flag e, 1
    flag s, 2
    add r15, 3
    out rax
    \op ebx, 31
    flag b, 0
    add r15, 1
    out rbx
    \op rdx, 63
    flag b, 0
    add r15, 1
    out rdx
    load
    mov ecx, 3
    \op rax, cl
    flag b, 0
    add r15, 1
    out rax
    mov ecx, 64
    \op rbx, cl
    out rbx
    mov ecx, 33
    \op edx, cl
    out rdx
    .endr

    load
    popcnt r9, rax
    flag e, 0
    flag b, 1
    add r15, 2
    out r9
    lzcnt r9, rbx
    flag e, 0
    flag b, 1
    add r15, 2
    out r9
    tzcnt r9, rcx
    flag e, 0
    flag b, 1
    add r15, 2
    out r9
    popcnt r9d, edx
    out r9
    lzcnt r9d, eax
    out r9
    tzcnt r9d, ebx
    out r9
    bswap rax
    out rax
    bswap ebx
    out rbx
    not rcx
    out rcx
    not edx
    out rdx

    load
    crc32 r9d, al
    crc32 r9d, bx
    crc32 r9d, ecx
    crc32 r9, rdx
    out r9

    load
    lea rdi, [rbx+rcx*4+100]
    out rdi
    lea rdi, [rax+rdx*8]
    out rdi
    lea rdi, [rax+rax*2-7]
    out rdi
    movzx edi, al
    out rdi

    # narrow loads and stores through bss
    load
    lea rdi, [rip+scratch]
    mov [rdi], rax
    mov [rdi+8], rbx
    mov [rdi+3], cl
    mov [rdi+5], dx
    mov [rdi+9], ebx
    mov rax, [rdi]
    out rax
    mov rax, [rdi+8]
    out rax
    movabs rax, 0xfedcba9876543210
    mov al, [rdi+1]
    out rax
    mov ax, [rdi+2]
    out rax
    mov eax, [rdi+4]
    out rax

    # stack, calls, loops
    load
    push rax
    push rbx
    pop rcx
    pop rdx
    out rcx
    out rdx
    sub rsp, 32
    mov [rsp+8], rcx
    mov rbp, [rsp+8]
    add rsp, 32
    out rbp
    mov ebx, 1000
    xor eax, eax
1:  add rax, rbx
    sub rbx, 1
    jne 1b
    out rax
    mov rdi, [rsi]
    mov rbx, [rsi+8]
    call gcd
    out rax
    lea r13, [rip+gcd]
    mov rdi, [rsi+16]
    mov rbx, [rsi+24]
    call r13
    out rax

    # fold the output into the exit status, then write it
    lea rbx, [rip+buf]
    xor edi, edi
2:  mov rax, [rbx]
    xor rdi, rax
    add rbx, 8
    cmp rbx, r15
    jb 2b
    mov rbx, rdi
    mov rdx, r15
    lea rsi, [rip+buf]
    sub rdx, rsi
    mov edi, 1
    mov eax, 1
    syscall
    out rax             # the count returned
    mov edx, 8
    mov rsi, r15
    sub rsi, 8
    mov edi, 1
    mov eax, 1
    syscall
    mov rdi, rbx
    mov eax, 60
    syscall

# a bounded loop with both branch directions
gcd:
    or rdi, r14
    or rbx, r14
    mov ecx, 200
3:  cmp rdi, rbx
    je 5f
    jb 4f
    sub rdi, rbx
    shr rdi, 2
    or rdi, r14
    sub rcx, 1
    jne 3b
    {disp32} jmp 5f
4:  sub rbx, rdi
    shr rbx, 2
    or rbx, r14
    sub rcx, 1
    jne 3b
5:  mov rax, rdi
    ret
