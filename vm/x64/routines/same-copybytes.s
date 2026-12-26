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
        jnz odd                   # an immediate or a near pair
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
        mov rcx, [r15 + rsi]      # the first words
        mov r9, [r15 + rdi]
        cmp rcx, r9
        jne packed
        mov r10d, ecx
        and r10d, 7
        cmp r10d, 6
        jne popnext               # two packed pairs of the same halves
        add rsi, 8
        add rdi, 8
        cmp cl, 30
        jae whole                 # fraction, complex, symbol, wide pair
        shr r9, 8                 # n = size(x)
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
whole:
        mov rax, [r15 + rsi]
        mov rdx, [r15 + rdi]
        mov rsi, [r15 + rsi + 8]
        mov rdi, [r15 + rdi + 8]
        jmp fields
packed:
        mov r10d, ecx
        and r10d, 7
        cmp r10d, 6
        je firstwide
        mov r10d, r9d
        and r10d, 7
        cmp r10d, 6
        je pairs
        mov eax, ecx              # the halves
        mov edx, r9d
        mov rsi, rcx
        shr rsi, 32
        mov rdi, r9
        shr rdi, 32
fields:                           # first fields RAX and RDX, second RSI and RDI
        cmp rax, rdx
        jne save
        mov rax, rsi              # equal first fields: compare the second
        mov rdx, rdi
        jmp top
save:
        cmp r8, 0x40000000
        jge overflow
        mov [r15 + r8], rsi
        mov [r15 + r8 + 8], rdi
        add r8, 16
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
# X | Y is RCX. A near pair can equal any pair. Characters are below 2048.
odd:    test cl, 1
        jnz false
        cmp rax, 2048
        jl false
        cmp rdx, 2048
        jl false
        mov rcx, rax
        xor rcx, rdx
        test cl, 2
        jnz false
        jmp pairs
# When both values are pairs and their first words differ, and one is wide or
# near, equal ones may still have different forms. An immediate equals nothing
# but itself.
firstwide:
        test al, 2
        jz false
pairs:  push rdx
        mov r10, rax
        call split
        mov rsi, r10
        pop r10
        push rcx
        call split
        mov rdi, r10
        mov rdx, rcx
        pop rax
        cmp rsi, rdi
        je 1f
        mov rcx, rsi
        or rcx, rdi
        test cl, 1
        jnz false
        cmp rsi, 2048
        jl false
        cmp rdi, 2048
        jl false
1:      cmp rax, rdx
        je fields
        mov rcx, rax
        or rcx, rdx
        test cl, 1
        jnz false
        cmp rax, 2048
        jl false
        cmp rdx, 2048
        jl false
        jmp fields

# The fields of the pair with the reference R10, in RCX and R10. RAX and RBX
# are lost.
split:  bt r10d, 2
        jc 2f
        mov rcx, [r15 + r10 - 2]
        cmp cl, 54
        je 1f
        mov r10, rcx
        shr r10, 32
        mov ecx, ecx
        ret
1:      mov rcx, [r15 + r10 + 6]
        mov r10, [r15 + r10 + 14]
        ret
2:      mov eax, [r15 + r10 - 6]
        call field
        mov rbx, rax
        mov eax, [r15 + r10 - 2]
        call field
        mov r10, rax
        mov rcx, rbx
        ret
# The field for the half EAX of the near pair with the reference R10.
# Among even halves with bit 2 set, characters stop at 2044 and
# distances begin above them. Dividing by four leaves a bias of 513.
field:  test al, 4
        jz 1f
        test al, 1
        jnz 1f
        cmp eax, 2048
        jb 1f
        shr eax, 2
        neg rax
        lea rax, [r10 + rax + 513]
1:      ret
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
