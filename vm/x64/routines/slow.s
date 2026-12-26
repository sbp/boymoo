# The runtime procedure slow of vm/runtime/execute.gamma (the entry to
# the primitive evaluator from generated code), in x64 with
# every variable in a register, and with operand, value, sample and the
# first test of primitive of the Gamma text written in place. Before it
# calls arithmetic it does the small cases itself, from pair to large. It
# still calls the Gamma procedures arithmetic, primitive, collect and report.
# The emitter puts their addresses in place of the four constants below.
# Globals at R15 + offset: resume 16,
# frame 24, free 32, peak 48, threshold 56, quota 64, ceiling 72, constants 168,
# nc 192 (the order of the global declarations).
        .intel_syntax noprefix
        .text

        .macro OPERAND
        test rax, rax
        js 1f
        shl rax, 3
        add rax, [r15 + 24]
        mov rax, [r15 + rax]
        jmp 2f
1:
        not rax                   # -i - 1
        cmp rax, [r15 + 192]
        jge stop2
        shl rax, 3
        add rax, [r15 + 168]
        mov rax, [r15 + rax]
2:
        .endm

        .globl slow_fast
slow_fast:
        push rbp
        mov rbp, rsp
        push rbx
        push r12
        push r13
        push r14
        mov rbx, rax
        mov r12, rax
        and r12, 1                # post
        sub rbx, r12              # row
        mov rax, [r15 + rbx + 56]
        mov rax, [r15 + rax + 16]
        shl rax, 3
        add rax, [r15 + 24]
        mov r13, rax              # top
        test r12, r12
        jnz check
        mov rcx, r13              # sample(top)
        sub rcx, [r15 + 72]
        add rcx, [r15 + 32]
        add rcx, [r15 + 64]
        sub rcx, [r15 + 56]
        cmp [r15 + 48], rcx
        jge sampled
        mov [r15 + 48], rcx
sampled:
        mov r14, [r15 + rbx + 8]  # op
        cmp r14, 46               # trap
        je trap
        push r14
        mov rax, [r15 + rbx + 24]
        OPERAND
        push rax                  # x
        mov rax, [r15 + rbx + 32]
        OPERAND
        cmp r14, 2                # negate
        je unary
        cmp r14, 4                # inverse
        jne binary
unary:
        mov eax, 1
binary:
        cmp r14, 8                # less
        jg other

# The small cases of arithmetic(op, x, y), with the same results: X and Y
# are integers of at most two limbs, that is of at most 128 bits, and so
# is the result. Of products only those of one limb by one, neither
# negative, and of shifts those by 127 bits to the right to 64 to the left.
# Everything else jumps to gamma, before anything has been allocated, and
# the Gamma procedure gets the arguments as they came.
#
# A number is three words in two's complement: two limbs and the sign, 0
# or -1. First Y goes to R8, R9, R10, then X to RAX, RDI, RDX by the same
# text. R12, which is zero here, tells the two apart.
pair:
        push rax                  # y
number:
        test al, 7
        jz 1f
        sar rax, 1                # a small integer, or no number
        jnc fail
        cqo
        mov rdi, rdx
        jmp 4f
1:      cmp rax, 8                # NIL and T are no addresses: the words at
        jbe fail                  # 0 and 8 are globals
        mov rcx, [r15 + rax]
        sub cl, 14                # 14 or, for a negative number, 22
        btr rcx, 3
        sbb rdx, rdx
        xor edi, edi
        dec ch                    # one limb,
        jz 2f
        dec ch                    # or two
        mov rdi, [r15 + rax + 16]
2:      jrcxz 3f
fail:   jmp gamma
3:      mov rax, [r15 + rax + 8]
        xor rax, rdx
        xor rdi, rdx
        sub rax, rdx
        sbb rdi, rdx
4:      xor r12d, 1               # leaves no carry
        jz ready
        xchg r8, rax
        mov r9, rdi
        mov r10, rdx
        mov rax, [rbp - 48]       # x
        jmp number

ready:
        mov ecx, r14d             # DEC keeps the carry clear
        dec ecx
        jz sum
        dec ecx
        jz minus
        dec ecx
        jz product
        sub ecx, 3
        jb 5f                     # reciprocal, complex: not zero, so to gamma
        jz shift
        dec ecx
        jz bitxor
        cmp rax, r8               # less: the sign of x - y
        sbb rdi, r9
        sbb rdx, r10
        and edx, 8
        xchg eax, edx
        jmp 6f

bitxor:
        xor rax, r8
        xor rdi, r9
        xor rdx, r10
        jmp pack

minus:                            # -x is not x, plus 1; y is zero
        not rax
        not rdi
        not rdx
        stc
sum:
        adc rax, r8
        adc rdi, r9
        adc rdx, r10

# The value of the number RAX, RDI, RSI, whose sign is RDX. The third
# word of a sum may be 1 or -2.
pack:
        mov rsi, rdx
        sar rdx, 1
signed:
        xor rax, rdx              # the magnitude, less one if negative
        xor rdi, rdx
        xor rsi, rdx
        mov rcx, rax
        shr rcx, 62
        or rcx, rdi
        or rcx, rsi
        jnz large
        xor rax, rdx              # a small integer
        lea rax, [rax + rax + 1]
6:      jmp 7f

product:
        or rdi, rdx               # one limb each and no sign?
        or rdi, r9
        or rdi, r10
5:      jnz gamma
        mul r8
        .byte 0x48, 0x87, 0xd7    # xchg rdi, rdx, which has two encodings; RDI was zero
        jmp pack

# With five words in memory, zero, the number and its sign twice more, a
# shift by N bits to the right begins N / 64 words above the number, or
# one word below it if N is negative. Y is 1 - 2 * N. If it is no small
# integer, ROR makes the count too large.
shift:
        pop rcx                   # y, which gamma wants to find again
        push rcx
        mov esi, 129
        sub rsi, rcx
        ror rsi, 1                # N + 64
        mov ecx, esi
        shr rsi, 6
        cmp rsi, 2
        ja gamma
        push rdx
        push rdx
        push rdi
        push rax
        push 0
        lea rsp, [rsp + 8 * rsi]
        pop rax
        pop rdi
        pop rsi
        shrd rax, rdi, cl         # by the low six bits of CL
        shrd rdi, rsi, cl
        shrd rsi, rdx, cl
        jmp signed

gamma:
        lea rsp, [rbp - 56]
        pop rax
        mov rcx, 0x16f18          # arithmetic(op, x, y)
        call rcx
7:      jmp result

large:
        sub rax, rdx              # the magnitude
        sbb rdi, rdx
        sbb rsi, rdx
        jnz gamma                 # three limbs
        imul ecx, edx, -8
        cmp rdi, 1
        sbb ch, -2                # the count of limbs
        movzx edx, ch
        add cl, 14                # the header
        mov rsi, [r15 + 32]
        lea rdx, [rsi + 8 * rdx + 8]
        cmp rdx, [r15 + 72]
        jae gamma                 # no room, or only without the word of RDI
        mov [r15 + 32], rdx
        mov [r15 + rsi], rcx
        mov [r15 + rsi + 8], rax
        mov [r15 + rsi + 16], rdi
        xchg rax, rsi
        jmp result

other:
        push rax                  # y
        mov rax, [r15 + rbx + 40]
        OPERAND                   # z
        mov rcx, 0x17dc4          # primitive(op, x, y, z)
        call rcx
        cmp rax, 6                # full
        je repeat
result:
        lea rsp, [rbp - 32]
        mov rcx, [r15 + rbx + 16]
        shl rcx, 3
        add rcx, [r15 + 24]
        mov [r15 + rcx], rax
check:
        mov rax, [r15 + 32]
        cmp rax, [r15 + 56]
        jl resumed
        mov rax, r13
        mov rcx, 0x1161c          # collect(top)
        call rcx
resumed:
        mov rax, [r15 + rbx + 64]
        mov [r15 + 16], rax
        xor eax, eax
out:
        pop r14
        pop r13
        pop r12
        pop rbx
        leave
        ret
repeat:
        mov rax, r13
        mov rcx, 0x18ad0          # again(top)
        call rcx
        jmp sampled
trap:
        mov eax, 1
        mov rcx, 0x18acc          # report(1)
        call rcx
        jmp out
stop2:
        mov edi, 2
        mov eax, 60
        syscall
