# The procedure compact of vm/runtime/base.gamma, with the same results.
# R15 addresses the arena. The caller passes endframe in RAX. All registers
# but RAX, RCX, RDX, RSI, RDI and R8 to R11 are kept.
#
#   R9 the address of the heap    R13 free - heap    R14 the marks
#   RDI the object that is visited, from the start of the heap
#   RSI the bytes that live, then the place of the object
#   RBP the charge
#
# The globals free and ceiling are at R15 + 32 and 72. A block is 512 bytes of
# the heap, 64 words with one word of marks. The goal of a block is the place of
# the first object that starts in it, in words, counted from the base of its
# 1024 blocks: the place of the first object that starts in those. An object has
# marks for all its words in the block in which it starts, and none beyond.
#
# Every loop over objects is there twice, with HIGH 0 for those below 4 GiB, in
# which no reference to a near pair can lie, and with HIGH 1 for those above.
        .intel_syntax noprefix
        .text
        .equ heap, 0x40000000
        .equ work, 0x30000000
        .equ goals, -0x17f00000
        .equ bases, -0x18000000
        .equ behind, 0x40000000   # from the end of the heap to the marks of a large one

# Mark the first word of the object that the value RAX refers to, if it
# refers to one. Characters lie below the heap.
        .macro MARK
        test al, 1
        jnz 9f
        mov rcx, rax
        sub rcx, heap
        jb 9f
        mov rdx, rcx
        shr rdx, 9
        shr ecx, 3
        mov eax, 1
        shl rax, cl
        or [r14 + 8 * rdx], rax
9:
        .endm

# If the value RAX refers to an object, give it the new place: the base, the
# goal, and the distance from the start of the block less the words without a
# mark on the way. A near pair that comes to lie below 4 GiB is one no more.
        .macro SETTLE high
        test al, 1
        jnz 9f
        mov rcx, rax
        sub rcx, heap
        jb 9f
        and eax, 511
        mov rdx, rcx
        shr rdx, 9
        shr ecx, 3
        not ecx
        mov r11, [r14 + 8 * rdx]
        not r11
        shl r11, cl               # up to its own
        test r11, r11
        jz 6f
        call ones
        shl r11, 3
        sub rax, r11
6:      movzx ecx, word ptr [r14 + 2 * rdx + goals]
        shr rdx, 10
        lea rax, [rax + 8 * rcx]
        add rax, [r14 + 8 * rdx + bases]
        .if \high
        mov rcx, rax
        shr rcx, 32
        jz 7f
        test al, 2                # above 4 GiB a pair of one word is near
        jz 9f
        cmp byte ptr [r15 + rax - 2], 54
        je 9f
        or al, 4
        jmp 9f
7:      and al, 0xfb              # and below it is not
        .endif
9:
        .endm

# The same by a call in the loops above 4 GiB, to save room.
        .macro MARKS high
        .if \high
        call mark
        .else
        MARK
        .endif
        .endm

        .macro PLACE high
        .if \high
        call settle
        .else
        SETTLE 0
        .endif
        .endm

# Go down to the next marked object. What lies above it is done.
        .macro DOWN high
down\high:
        sub rdi, 8
        jb below
        mov rdx, rdi
        shr rdx, 9
        mov ecx, edi
        shr ecx, 3
        not ecx                   # 63 less the number of the bit
        mov rax, [r14 + 8 * rdx]
        shl rax, cl
        bsr rcx, rax
        jz empty\high
        lea rdi, [rdi + 8 * rcx - 504]
        .if \high
        cmp rdi, [rip + low]
        jb found0
        .endif
found\high:
        mov r12, [r9 + rdi]       # the first word
        lea eax, [r12 - 6]
        test al, 7
        jz boxed\high
        add rbp, 16               # a pair of one word
        add rsi, 8
        mov eax, r12d
        .if \high
        call widen
        .endif
        MARKS \high
        mov rax, r12
        shr rax, 32
        .if \high
        call widen
        .endif
        MARKS \high
        jmp down\high
empty\high:
        and rdi, -512
        jmp down\high
boxed\high:
        mov rcx, r12
        call width
        add rsi, rcx
        add rbp, rcx
        cmp r12b, 30
        jb extent\high
        mov rbx, rcx
        cmp r12b, 54
        jne 1f
        sub rbp, 8                # a wide pair
        .if \high
        call fits
        .else
        mov rax, [r9 + rdi + 8]
        or rax, [r9 + rdi + 16]
        shr rax, 32
        .endif
        jnz 1f
        sub rsi, 16               # that will take one word
        mov ebx, 8
1:      mov rax, [r9 + rdi + 8]
        MARKS \high
        mov rax, [r9 + rdi + 16]
        MARKS \high
        mov rcx, rbx

# Mark the other words of the object at RDI, which has RCX bytes.
extent\high:
        lea r11, [rdi + rcx]
        mov rbx, rdi
        or rbx, 511
        mov rdx, rdi
        shr rdx, 9
        mov ecx, edi
        shr ecx, 3
        mov rax, -2
        shl rax, cl
        cmp r11, rbx
        ja 1f                     # up to the end of the block
        mov ecx, r11d             # or of the object
        shr ecx, 3
        mov r12, -1
        shl r12, cl
        not r12
        and rax, r12
1:      or [r14 + 8 * rdx], rax
        jmp down\high
        .endm

# Move the objects that start in the block at RBX and have marks in R12.
        .macro NEXT high
next\high:
        bsf rcx, r12
        jz leave
        lea rax, [r12 - 1]
        and r12, rax              # remove the lowest mark
        lea rdi, [rbx + 8 * rcx]
        mov eax, [r9 + rdi]
        lea ecx, [rax - 6]
        test cl, 7
        jz boxes\high
        .if \high
        call widen                # a pair of one word
        call settle
        call narrow
        push rax
        mov eax, [r9 + rdi + 4]
        call widen
        call settle
        call narrow
        mov [r15 + rsi + 4], eax
        pop rax
        mov [r15 + rsi], eax
        .else
        SETTLE 0
        mov [r15 + rsi], eax
        mov eax, [r9 + rdi + 4]
        SETTLE 0
        mov [r15 + rsi + 4], eax
        .endif
        add rsi, 8
        jmp next\high
boxes\high:
        mov rcx, [r9 + rdi]
        cmp cl, 30
        jb plain
        cmp cl, 54
        je wides\high
fields\high:
        mov [r15 + rsi], rcx      # two fields in words
        mov rax, [r9 + rdi + 8]
        PLACE \high
        mov [r15 + rsi + 8], rax
        mov rax, [r9 + rdi + 16]
        PLACE \high
        mov [r15 + rsi + 16], rax
        add rdi, 24
        add rsi, 24
        jmp up
wides\high:
        .if \high
        call fits
        mov rcx, [r9 + rdi]
        jnz fields1
        mov rax, [r9 + rdi + 8]
        call settle
        call narrow
        push rax
        mov rax, [r9 + rdi + 16]
        call settle
        call narrow
        pop rcx
        .else
        mov rax, [r9 + rdi + 8]
        or rax, [r9 + rdi + 16]
        shr rax, 32
        jnz fields0
        mov eax, [r9 + rdi + 8]
        call settle
        push rax
        mov eax, [r9 + rdi + 16]
        call settle
        pop rcx
        .endif
        mov [r15 + rsi], ecx
        mov [r15 + rsi + 4], eax
        add rdi, 24
        add rsi, 8
        jmp up
        .endm

        .macro FRAMES high
1:      mov rax, [r15 + rbx]
        PLACE \high
        mov [r15 + rbx], rax
        add rbx, 8
        cmp rbx, [rsp + 8]
        jb 1b
        .endm

        .globl compact
compact:
        push rbx
        push rbp
        push r12
        push r13
        push r14
        push rax
        push -1                   # the 512 KiB of the last base
        mov r8, rax
        lea r9, [r15 + heap]
        mov r13, [r15 + 32]
        sub r13, heap
        lea r14, [r15 + work]
        mov rax, r13
        shr rax, 34
        jz 1f                     # less than 16 GiB in use
        mov r14, [r15 + 72]
        lea r14, [r15 + r14 + behind]
1:      xor eax, eax              # clear the marks in groups of 64 bytes
        lea rcx, [r13 + 4095]
        shr rcx, 12
        jz cleared
        mov rsi, r14
        lea rdi, [r14 + 64]
        dec rcx
        shl rcx, 6
        .irp displacement, 8, 16, 24, 32, 40, 48, 56, 64
        mov [rdi - \displacement], rax
        .endr
        # The forward copy reads from the preceding group, already zero.
        # The mark area holds a whole number of groups.
        rep movsb
cleared:
        mov rbx, [r15 + 72]       # the foot of the stack
1:      mov rax, [r15 + rbx]
        MARK
        add rbx, 8
        cmp rbx, r8
        jb 1b
        xor ebp, ebp
        xor esi, esi
        mov rdi, r13
        cmp r13, [rip + low]
        jbe down0
        DOWN 1
        DOWN 0

below:  cmp rsi, r13
        je ready                  # nothing died

# Close the gaps from the bottom up. RBX is the start of a block, R12 has the
# marks still to visit in it, and R10 the number of the last goal.
        xor edi, edi
        mov esi, heap
        mov r10, -1
up:     cmp rdi, r13
        jae frames
        mov rdx, rdi
        shr rdx, 9
        mov ecx, edi
        shr ecx, 3
        mov r12, [r14 + 8 * rdx]
        shr r12, cl
        shl r12, cl
        mov rbx, rdi
        and rbx, -512
        test r12, r12
        jz leave
        cmp rdx, r10
        je 3f
        mov r10, rdx
        mov rcx, rdx
        shr rcx, 10
        cmp rcx, [rsp]
        je 2f
        mov [rsp], rcx            # the first survivor in these 512 KiB
        mov [r14 + 8 * rcx + bases], rsi
2:      mov rax, rsi
        sub rax, [r14 + 8 * rcx + bases]
        shr rax, 3
        mov [r14 + 2 * rdx + goals], ax
3:      cmp rbx, [rip + low]
        jb next0
        NEXT 1
leave:  lea rdi, [rbx + 512]
        jmp up
        NEXT 0
plain:  call width                # bytes and limbs move as they are
        lea rax, [r9 + rdi]
        lea rdx, [r15 + rsi]
        add rdi, rcx
        add rsi, rcx
        cmp rax, rdx
        je up
4:      mov r11, [rax]
        mov [rdx], r11
        add rax, 8
        add rdx, 8
        sub rcx, 8
        jnz 4b
        jmp up

frames: mov [r15 + 32], rsi
        mov rbx, [r15 + 72]
        cmp r13, [rip + low]
        ja 7f
        FRAMES 0
ready:  mov rax, rbp
        pop rcx
        pop rcx
        pop r14
        pop r13
        pop r12
        pop rbp
        pop rbx
        ret
7:      FRAMES 1
        jmp ready

mark:   MARK
        ret
settle: SETTLE 1
        ret

# The bytes of an object with the header RCX that is no pair of one word.
width:  mov eax, ecx
        cmp al, 30
        jae 2f
        shr rcx, 8
        cmp al, 6
        jne 1f
        add rcx, 7
        shr rcx, 3
1:      lea rcx, [8 * rcx + 8]
        ret
2:      mov ecx, 24
        ret

# The zero flag says whether halves could hold both fields of the wide pair at
# RDI. RAX and RCX are lost.
fits:   mov rax, [r9 + rdi + 8]
        call 1f
        jnz 2f
        mov rax, [r9 + rdi + 16]
1:      mov rcx, rax
        shr rcx, 32
        jz 2f
        test al, 1
        jnz 2f
        lea rcx, [rdi + heap]
        sub rcx, rax
        lea rcx, [4 * rcx + 2076]
        shr rcx, 32
2:      ret

# The field for the half EAX of the pair at RDI. RCX is lost.
widen:  mov ecx, eax
        and ecx, 7
        cmp ecx, 4
        jne 1f
        cmp eax, 2048
        jb 1f                     # a character
        shr eax, 2
        neg rax
        lea rcx, [rdi + heap]
        lea rax, [rax + rcx + 519]
1:      ret

# The half for the field RAX of the pair that comes to lie at RSI. RCX is
# lost.
narrow: test al, 1
        jnz 1f
        mov rcx, rax
        shr rcx, 32
        jz 1f
        sub rax, rsi
        neg rax
        lea rax, [4 * rax + 2076]
1:      ret

# The number of bits that are set in R11, in R11. RCX is lost.
ones:   mov rcx, r11
        shr rcx, 1
        and rcx, [rip + m1]
        sub r11, rcx
        mov rcx, r11
        shr rcx, 2
        and r11, [rip + m2]
        and rcx, [rip + m2]
        add r11, rcx
        mov rcx, r11
        shr rcx, 4
        add r11, rcx
        and r11, [rip + m4]
        imul r11, [rip + m8]
        shr r11, 56
        ret
        .balign 8
low:    .quad 0x100000000 - heap
m1:     .quad 0x5555555555555555
m2:     .quad 0x3333333333333333
m4:     .quad 0x0f0f0f0f0f0f0f0f
m8:     .quad 0x0101010101010101
