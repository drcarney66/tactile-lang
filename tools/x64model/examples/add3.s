# checked_add3(a, b, c: u32) -> u32, laid out as machine/x64/emit.tl does:
# prologue, block code falling through, out-of-line `mov edi, code; ud2` stubs.
.intel_syntax noprefix
.text
    push rbp
    mov rbp, rsp
    push rbx
    sub rsp, 8
    mov ebx, edi
b0:
    mov eax, ebx
    add eax, esi
    {disp32} jc trap0
    mov ecx, eax
    add ecx, edx
    {disp32} jc trap1
    mov eax, ecx
    add rsp, 8
    pop rbx
    pop rbp
    ret
trap0:
    mov edi, 101
trap0_ud2:
    ud2
trap1:
    mov edi, 101
trap1_ud2:
    ud2
