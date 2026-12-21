# absdiff(a, b: u64) -> u64 = if a < b { b - a } else { a - b }, frameless leaf.
.intel_syntax noprefix
.text
b0:
    cmp rdi, rsi
    setb al
    movzx eax, al
    test rax, rax
    {disp32} jne b1
    {disp32} jmp b2
b1:
    mov rax, rsi
    sub rax, rdi
    ret
b2:
    mov rax, rdi
    sub rax, rsi
    ret
