# The runtime procedures same (structural equality, with samebytes
# written in place) and copybytes of vm/runtime, in x64 with every
# variable in a register. Same algorithm, same results and same order of
# writes as the Gamma text. Gamma's convention: the
# last argument in RAX, earlier ones pushed by the caller (the first at
# the highest address), result in RAX, R15 the arena base.
# Generated code calls same itself and has its state in registers there:
# same may change RAX and RCX only.
        .intel_syntax noprefix
        .text
        .globl same_fast
same_fast:
        push rbp
        mov rbp, rsp
        push rbx
        push rdx
        push rsi
        push rdi
        push r8
        push r9
        push r10
        mov rdx, rax              # y
        mov rax, [rbp + 16]       # x
        mov r8d, 0x30000000       # sp = work
top:
        cmp rax, rdx
        je popnext                # done
        mov rcx, rax
        or rcx, rdx
        test cl, 5
        jnz false
        cmp rax, 8
        jle false
        cmp rdx, 8
        jle false
        mov rcx, rax
        xor rcx, rdx
        test cl, 2
        jnz false
        mov rsi, rax
        and rsi, -8               # p
        mov rdi, rdx
        and rdi, -8               # q
        test al, 2
        jnz fields                # a cons: two value fields
        mov rcx, [r15 + rsi]
        cmp rcx, [r15 + rdi]
        jne false                 # different headers
        add rsi, 8
        add rdi, 8
        cmp cl, 30
        jae fields                # fraction, complex, symbol: two fields
        mov r9, rcx               # n = size(x)
        shr r9, 8
        cmp cl, 6
        je words
        shl r9, 3                 # limbs are words
words:
        cmp r9, 8
        jl rest
        mov r10, [r15 + rsi]
        cmp r10, [r15 + rdi]
        jne false
        add rsi, 8
        add rdi, 8
        sub r9, 8
        jmp words
rest:
        test r9, r9
        jz popnext
        mov r10, [r15 + rsi]
        xor r10, [r15 + rdi]
        shl r9, 3
        mov ecx, 64
        sub ecx, r9d
        shl r10, cl
        test r10, r10
        jnz false
        jmp popnext
fields:
        mov rcx, [r15 + rsi]
        cmp rcx, [r15 + rdi]
        jne save
        mov rax, [r15 + rsi + 8]  # equal first fields: compare the second
        mov rdx, [r15 + rdi + 8]
        jmp top
save:
        cmp r8, 0x40000000
        jge overflow
        mov r10, [r15 + rsi + 8]
        mov [r15 + r8], r10
        mov r10, [r15 + rdi + 8]
        mov [r15 + r8 + 8], r10
        add r8, 16
        mov rax, rcx
        mov rdx, [r15 + rdi]
        jmp top
popnext:
        cmp r8, 0x30000000
        je true
        sub r8, 16
        mov rax, [r15 + r8]
        mov rdx, [r15 + r8 + 8]
        jmp top
true:
        mov eax, 1
        jmp out
false:
        xor eax, eax
out:
        pop r10
        pop r9
        pop r8
        pop rdi
        pop rsi
        pop rdx
        pop rbx
        leave
        ret
overflow:
        mov edi, 3
        mov eax, 60
        syscall

        .globl copybytes_fast
copybytes_fast:
        push rbp
        mov rbp, rsp
        push rsi
        push rdi
        test rax, rax
        jle copied
        mov rcx, rax              # n
        mov rdi, [rbp + 24]       # dest
        mov rsi, [rbp + 16]       # from
        add rdi, r15
        add rsi, r15
        rep movsb                 # forward, one byte at a time in meaning
copied:
        xor eax, eax
        pop rdi
        pop rsi
        leave
        ret
