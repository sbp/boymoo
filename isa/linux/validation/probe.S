// These calls use the Linux AArch64 register convention from syscall(2).
// The native runner redirects the streams to files and closes descriptor 9.

.text
.p2align 2

// Invoke a numbered Linux system call with its arguments already set.
.macro call number
    mov x8, #\number
    svc #0
.endm

// Report an unexpected value through a distinct process exit status.
.macro require condition, status
    b.\condition 99f
    mov x0, #\status
    b .Lexit_group
99:
.endm

// Map a private anonymous interval with the hint already in X0.
.macro map length, protection, flags
    mov x1, #\length
    mov x2, #\protection
    mov x3, #\flags
    mov x4, #-1
    mov x5, #0
    call 222
.endm

// Require a positive, page-aligned mapping base.
.macro mapped status
    cmp x0, #0
    require gt, \status
    tst x0, #0xfff
    require eq, \status
.endm

// Consume one mode byte before exercising the selected operation.
.globl _start
_start:
    sub sp, sp, #32
    mov x0, #0
    mov x1, sp
    mov x2, #1
    call 63
    cmp x0, #1
    require eq, 100
    ldrb w9, [sp]
    cmp w9, #82
    b.eq .Lstreams
    cmp w9, #77
    b.eq .Lmappings
    cmp w9, #70
    b.eq .Lfault
    cmp w9, #69
    b.eq .Lexit
    cmp w9, #73
    b.eq .Limmediate
    mov x0, #101
    b .Lexit_group

// Compare the read and write counts across pages and at end of input.
.Lstreams:
    mov x0, #0
    mov x1, #0
    mov x2, #1
    call 63
    cmn x0, #14
    require eq, 102

    // The read descriptor is an unsigned int even when its register is wider.
    mov x0, #1
    lsl x0, x0, #32
    add x1, sp, #8
    mov x2, #2
    call 63
    cmp x0, #2
    require eq, 103

    mov x0, #0
    map 8193, 3, 0x22
    mapped 104
    mov x19, x0
    add x20, x19, #2, lsl #12

    mov x0, #0
    mov x1, x19
    mov x2, #8192
    call 63
    cmp x0, #2, lsl #12
    require eq, 105

    mov x0, #0
    mov x1, x20
    mov x2, #16
    call 63
    cmp x0, #3
    require eq, 106

    mov x0, #0
    mov x1, #0
    mov x2, #100
    call 63
    cmp x0, #0
    require eq, 107

    mov x0, #9
    mov x1, x19
    mov x2, #1
    call 64
    cmn x0, #9
    require eq, 108

    mov x0, #1
    mov x1, #0
    mov x2, #1
    call 64
    cmn x0, #14
    require eq, 109

    mov x0, #1
    mov x1, #0
    mov x2, #0
    call 64
    cmp x0, #0
    require eq, 110

    mov x0, #1
    add x1, sp, #8
    mov x2, #2
    call 64
    cmp x0, #2
    require eq, 111

    mov x0, #1
    mov x1, x19
    mov x2, #8192
    call 64
    cmp x0, #2, lsl #12
    require eq, 112

    mov x0, #2
    mov x1, x20
    mov x2, #3
    call 64
    cmp x0, #3
    require eq, 113
    mov x0, #0x225
    b .Lexit_group

// Check ordinary mapping, a reusable hint and a colliding hint.
.Lmappings:
    mov x0, #0
    map 0, 3, 0x22
    cmn x0, #22
    require eq, 114

    mov x0, #0
    map 8193, 3, 0x22
    mapped 115
    mov x19, x0
    add x21, x19, #1, lsl #12
    add x22, x19, #2, lsl #12
    mov w9, #85
    strb w9, [x19]
    strb w9, [x19, #4095]
    strb w9, [x21]
    strb w9, [x21, #4095]
    strb w9, [x22]

    mov x0, #0
    map 4096, 3, 0x4022
    mapped 116
    mov x20, x0
    cmp x20, x19
    b.lo .Lseparate
    add x10, x19, #3, lsl #12
    cmp x20, x10
    require hs, 117
.Lseparate:
    ldrb w9, [x20, #4095]
    cmp w9, #0
    require eq, 118

    mov x0, x20
    mov x1, #1
    call 215
    cmp x0, #0
    require eq, 119
    mov x0, x20
    mov x1, #1
    mov x2, #4
    call 233
    cmn x0, #12
    require eq, 120

    mov x0, x20
    map 1, 3, 0x4022
    cmp x0, x20
    require eq, 121
    mov x0, x20
    map 4096, 0, 0x22
    mapped 122
    cmp x0, x20
    require ne, 123
    mov x1, x0
    mov x0, #1
    mov x2, #1
    call 64
    cmn x0, #14
    require eq, 124

    // A fixed one-byte request replaces the entire middle page.
    mov x0, x21
    map 1, 1, 0x4032
    cmp x0, x21
    require eq, 125
    ldrb w9, [x21]
    ldrb w10, [x21, #4095]
    orr w9, w9, w10
    cmp w9, #0
    require eq, 126
    ldrb w9, [x19]
    ldrb w10, [x22]
    and w9, w9, w10
    cmp w9, #85
    require eq, 127

    // Advice rounds the length up and preserves the adjacent mapping.
    mov x0, x19
    mov x1, #1
    mov x2, #4
    call 233
    cmp x0, #0
    require eq, 128
    ldrb w9, [x19]
    ldrb w10, [x19, #4095]
    orr w9, w9, w10
    cmp w9, #0
    require eq, 129
    mov w9, #42
    strb w9, [x19]
    ldrb w9, [x22]
    cmp w9, #85
    require eq, 130

    add x0, x19, #1
    mov x1, #1
    mov x2, #4
    call 233
    cmn x0, #22
    require eq, 131

    add x0, x21, #1
    mov x1, #1
    call 215
    cmn x0, #22
    require eq, 132
    mov x0, x21
    mov x1, #1
    call 215
    cmp x0, #0
    require eq, 133
    mov x0, x19
    mov x1, #8193
    call 215
    cmp x0, #0
    require eq, 134
    mov x0, x19
    mov x1, #8193
    mov x2, #4
    call 233
    cmn x0, #12
    require eq, 135

    mov w9, #77
    strb w9, [sp, #8]
    mov x0, #1
    add x1, sp, #8
    mov x2, #1
    call 64
    cmp x0, #1
    require eq, 136
    mov x0, #0
    b .Lexit_group

// Access a mapped byte after removing its page.
.Lfault:
    mov x0, #0
    map 1, 3, 0x22
    mapped 137
    mov x19, x0
    mov w9, #70
    strb w9, [x19]
    mov x0, #1
    mov x1, x19
    mov x2, #1
    call 64
    cmp x0, #1
    require eq, 138
    mov x0, x19
    mov x1, #1
    call 215
    cmp x0, #0
    require eq, 140
    ldrb w9, [x19]
    mov x0, #141
    b .Lexit_group

// The single-thread exit uses only the low eight bits of its argument.
.Lexit:
    mov x0, #-257
    call 93
    mov x0, #142
    b .Lexit_group

// This call checks whether Linux dispatch depends on the SVC immediate.
.Limmediate:
    mov x0, #0x142
    mov x8, #94
    svc #0x55
    mov x0, #143

// The process exit path also serves the probe's assertions.
.Lexit_group:
    call 94
    b .Lexit_group
