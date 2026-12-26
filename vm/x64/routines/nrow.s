# The runtime procedure nrow of vm/runtime/numbers.gamma, the loop over
# the limbs of integers, in x64 with the variables that change in
# registers and the product of two limbs in RDX:RAX. Same results and
# same order of writes as the Gamma text. Gamma convention: the last
# argument in RAX, earlier ones pushed by the caller (the first at the
# highest address), result in RAX, R15 the arena base. Offsets have 64 bits. Limb
# counts fit 32 bits. RBX and R12 to R14 are kept, since slow
# has its variables there.
        .intel_syntax noprefix
        .text
        .globl nrow_fast
nrow_fast:
        push rbp
        mov rbp, rsp
        xchg ecx, eax             # n
        mov rdi, [rbp + 56]       # p
        mov rsi, [rbp + 48]       # x
        mov r10, [rbp + 40]       # y
        mov rdx, [rbp + 16]       # c
        sub rsi, rdi              # x and y as distances from p
        sub r10, rdi
        add rdi, r15
        jrcxz done
limb:
        mov r9, rdx
        mov rax, [r10 + rdi]
        mul qword ptr [rbp + 32]  # d
        mov r11, [rsi + rdi]
        xor r11, [rbp + 24]       # m
        add rax, r11
        adc rdx, 0
        add rax, r9
        adc rdx, 0                # the next c
        xor rax, [rbp + 24]
        mov [rdi], rax
        add rdi, 8
        dec ecx
        jnz limb
done:
        xchg rax, rdx
        leave
        ret
