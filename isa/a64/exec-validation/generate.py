import json
from pathlib import Path
import re
import sys

work = Path(sys.argv[1])
cases = []


def add(name, body, mode='sample'):
    cases.append((name, body, mode))


conditions = 'eq ne hs lo mi pl vs vc hi ls ge lt gt le al nv'.split()
for width, reg in [(32, 'w'), (64, 'x')]:
    maximum = width - 1
    immediate_shifts = (0, 1, 31) if width == 32 else (0, 1, 31, 32, 63)
    for op in ('add', 'sub', 'adds', 'subs', 'adc', 'sbc', 'adcs', 'sbcs'):
        add(f'{op}-{width}-register', f'{op} {reg}0, {reg}1, {reg}2',
            'pair' if op in ('adds', 'subs', 'adcs', 'sbcs') else 'sample')
        if op.startswith(('add', 'sub')):
            for immediate, shift in [(0, 0), (1, 0), (4095, 0), (1, 12), (4095, 12)]:
                add(f'{op}-{width}-immediate-{immediate}-{shift}',
                    f'{op} {reg}0, {reg}1, #{immediate}, lsl #{shift}')
            for shift in ('lsr', 'asr', 'lsl'):
                add(f'{op}-{width}-{shift}', f'{op} {reg}0, {reg}1, {reg}2, {shift} #{maximum}')
    for op in ('and', 'orr', 'eor', 'ands', 'bic', 'orn', 'eon', 'bics'):
        for shift, count in [('lsl', 0), ('lsr', 1), ('asr', maximum), ('ror', min(31, maximum))]:
            add(f'{op}-{width}-{shift}', f'{op} {reg}0, {reg}1, {reg}2, {shift} #{count}')
        if op in ('and', 'orr', 'eor', 'ands'):
            for mask in (0xff, 0xff00ff, (1 << maximum) | 1):
                if mask == 0xff00ff:
                    mask *= 0x100000001 if width == 64 else 1
                add(f'{op}-{width}-mask-{mask:x}', f'{op} {reg}0, {reg}1, #{mask}')
    for op in ('movz', 'movn', 'movk'):
        for shift in range(0, width, 16):
            for value in (0, 1, 32768, 65535):
                add(f'{op}-{width}-{shift}-{value}', f'{op} {reg}0, #{value}, lsl #{shift}')
    for op in ('lsl', 'lsr', 'asr', 'ror'):
        add(f'{op}v-{width}', f'{op}v {reg}0, {reg}1, {reg}2', 'shift')
        if op != 'ror':
            for count in immediate_shifts:
                add(f'{op}-{width}-{count}', f'{op} {reg}0, {reg}1, #{count}')
    add(f'clz-{width}', f'clz {reg}0, {reg}1')
    for op in ('madd', 'msub'):
        add(f'{op}-{width}', f'{op} {reg}0, {reg}1, {reg}2, {reg}4', 'pair')
        add(f'{op}-{width}-zero-accumulator', f'{op} {reg}0, {reg}1, {reg}2, {reg}zr')
    for op in ('sdiv', 'udiv'):
        add(f'{op}-{width}', f'{op} {reg}0, {reg}1, {reg}2', 'pair')
    for opcode in ('sbfm', 'ubfm', 'bfm'):
        choices = { (0, 0), (0, maximum), (maximum, 0), (maximum, maximum),
                    (1, 0), (1, 1), (1, maximum), (maximum, 1),
                    (7, 15), (15, 7), (23, 15), (8, 14), (16, 30), (31, 31) }
        if width == 64:
            choices.update({(32, 31), (31, 32), (32, 32), (32, 63), (63, 32), (47, 7), (7, 47)})
        for rotate, last in sorted(choices):
            add(f'{opcode}-{width}-{rotate}-{last}', f'{opcode} {reg}0, {reg}1, #{rotate}, #{last}')
    for opcode in ('ubfx', 'sbfx', 'ubfiz', 'sbfiz', 'bfi', 'bfxil'):
        add(f'{opcode}-{width}', f'{opcode} {reg}0, {reg}1, #7, #13')
    for index, condition in enumerate(conditions):
        for opcode in ('csel', 'csinc', 'csinv', 'csneg'):
            add(f'{opcode}-{width}-{condition}', f'{opcode} {reg}0, {reg}1, {reg}2, {condition}', 'flags')
        for opcode in ('ccmp', 'ccmn'):
            add(f'{opcode}-{width}-register-{condition}',
                f'{opcode} {reg}1, {reg}2, #{index}, {condition}', 'flags')
            add(f'{opcode}-{width}-immediate-{condition}',
                f'{opcode} {reg}1, #{index}, #{15 - index}, {condition}', 'flags')
    for opcode in ('cbz', 'cbnz'):
        add(f'{opcode}-{width}', f'{opcode} {reg}1, 1f\nmovz x0, #17\n1:')

for opcode in ('umulh', 'smulh'):
    add(opcode, f'{opcode} x0, x1, x2', 'pair')
for opcode in ('uxtb', 'uxth', 'sxtb', 'sxth'):
    add(f'{opcode}-w', f'{opcode} w0, w1')
for opcode in ('sxtb', 'sxth', 'sxtw', 'uxtw'):
    add(f'{opcode}-x', f'{opcode} x0, w1')
add('bfc-x', 'bfc x0, #15, #33')

for condition in conditions:
    add(f'b-{condition}', f'b.{condition} 1f\nmovz x0, #17\n1:', 'flags')
for op in ('tbz', 'tbnz'):
    for bit in (0, 1, 31, 32, 63):
        reg = 'w' if bit < 32 else 'x'
        add(f'{op}-{bit}', f'{op} {reg}1, #{bit}, 1f\nmovz x0, #17\n1:')
add('branch-direct', 'b 1f\nmovz x0, #17\n1:')
add('branch-link', 'mov x7, x30\nbl 1f\nbr x7\n1:\nmov x0, x30\nret')
add('branch-register', 'adr x4, 1f\nbr x4\nmovz x0, #17\n1:')
add('branch-link-register-overlap', 'mov x7, x30\nadr x30, 1f\nblr x30\nbr x7\n1:\nmov x0, x30\nret')
add('return-register', 'mov x7, x30\nret x7')
add('adr-forward-back', '1:\nadr x0, 2f\nadr x1, 1b\n2:')
add('adrp-page', 'adrp x0, L_audit_first_page@PAGE\nadrp x1, L_audit_other_page@PAGE\n'
    'adrp x2, _a64_audit_later_page@PAGE')
add('nop', 'nop')

for size, reg, suffix, scale in [(1, 'w', 'b', 0), (2, 'w', 'h', 1), (4, 'w', '', 2), (8, 'x', '', 3)]:
    for op in ('ldr', 'str'):
        mnemonic = op + suffix
        # The scratch span starts at X3, so each immediate below stays inside it.
        modes = {'offset': f'[x3, #{size}]', 'pre': '[x3, #8]!', 'post': '[x3], #8'}
        for mode, address in modes.items():
            add(f'{mnemonic}-{size}-{mode}', f'{mnemonic} {reg}1, {address}', 'memory')
        unscaled = ('ldur' if op == 'ldr' else 'stur') + suffix
        add(f'{unscaled}-{size}', f'add x3, x3, #32\n{unscaled} {reg}1, [x3, #-3]', 'memory')
        for extension, index_reg, item in [('uxtw', 'w', 1), ('sxtw', 'w', -1), ('sxtx', 'x', -1), ('lsl', 'x', 1)]:
            for shift in sorted({0, scale}):
                high = 'movk x4, #0x8001, lsl #48\n' if index_reg == 'w' else ''
                add(f'{mnemonic}-{size}-{extension}-{shift}',
                    f'add x3, x3, #32\nmov x4, #{item}\n{high}'
                    f'{mnemonic} {reg}1, [x3, {index_reg}4, {extension} #{shift}]', 'memory')
        add(f'{mnemonic}-{size}-sp-zero', f'{mnemonic} {reg}zr, [sp, #0]', 'memory')

for reg, size in [('w', 4), ('x', 8)]:
    for op in ('ldp', 'stp'):
        for mode, address in [('offset', f'[x3, #{size}]'), ('pre', '[x3, #16]!'),
                              ('post', '[x3], #16'), ('sp-pre-negative', '[sp, #-16]!'),
                              ('sp-post', '[sp], #-16'), ('ordinary-unaligned', '[x3, #0]')]:
            adjust = 'add x3, x3, #1\n' if mode == 'ordinary-unaligned' else ''
            add(f'{op}-{size}-{mode}', f'{adjust}{op} {reg}1, {reg}2, {address}', 'memory')
        add(f'{op}-{size}-zero', f'{op} {reg}zr, {reg}1, [x3, #{size}]', 'memory')

add('sp-ldr-pre-unaligned-result', 'ldr x1, [sp, #-8]!', 'memory')
add('sp-ldp-pre-unaligned-result', 'ldp x1, x2, [sp, #-8]!', 'memory')
add('sp-str-post-unaligned-result', 'str x1, [sp], #8', 'memory')

for name, body in {
    'sp-context-immediate': 'add x0, sp, #12\nsub sp, sp, #16\nadds xzr, sp, #4\nsubs xzr, sp, #7',
    'wsp-context-immediate': 'add w0, wsp, #12\nsub wsp, wsp, #16\nadds wzr, wsp, #4\nsubs wzr, wsp, #7',
    'sp-context-logical': 'and sp, x1, #0xff\norr wsp, w2, #0xff00\neor x0, xzr, #0x1\nands xzr, x0, #0x3',
    'zero-context-arithmetic': 'add x0, xzr, x2\nadds xzr, x1, x2\nadcs x0, xzr, xzr\nsbcs xzr, x1, xzr',
    'zero-context-register': 'orr x0, xzr, x2\nlsl x1, xzr, x2\nclz w2, wzr\nmovz xzr, #65535',
    'zero-context-multiply': 'madd x0, xzr, x2, x4\nmsub xzr, x1, x2, x4\nsmulh x4, xzr, x1\numulh x2, xzr, x1',
    'zero-context-select-compare': 'csel x0, xzr, x2, eq\ncsinc xzr, x1, x2, ne\nccmp xzr, x1, #6, hs',
    'zero-context-shift': 'lsl xzr, x1, #63\nasr w0, wzr, #31\nlsrv x2, x1, xzr',
    'zero-context-branch': 'cbnz xzr, 1f\ntbz xzr, #63, 1f\nmovz x0, #17\n1:',
    'zero-context-adr': 'adr xzr, 1f\n1:',
    'read-platform-register': 'mov x0, x18',
}.items():
    add(name, body)

assert len({name for name, _, _ in cases}) == len(cases)
capture_source = Path('isa/a64/native-cases.s').read_text()
first_case = re.search(r'^a64_case [A-Za-z0-9_]+$', capture_source, re.MULTILINE)
assert first_case is not None
source = capture_source[:first_case.start()]
source += '\nL_audit_first_page:\n'
output = ['/* Generated native snippet declarations. */']
array = []
manifest = ['id\tname\tinput plan\tinstructions\n']
for i, (name, body, mode) in enumerate(cases):
    tag = f'depth_{i}'
    if name == 'adrp-page':
        source += '\n.p2align 12\nL_audit_other_page:\n'
    source += f'a64_case {tag}\n{body}\na64_end {tag}\n\n'
    output.append(f'extern const unsigned char a64_native_{tag}[], a64_native_{tag}_end[];')
    array.append(f'  {{a64_native_{tag}, a64_native_{tag}_end, {mode.upper()}}},')
    manifest.append(f'{i}\t{name}\t{mode}\t{json.dumps(body)}\n')
output.extend(['static const struct audit_snippet snippets[] = {', *array, '};', ''])
source += '\n.p2align 12\n.globl _a64_audit_later_page\n_a64_audit_later_page:\n  nop\n'
(work / 'depth-cases.s').write_text(source)
(work / 'depth-cases.h').write_text('\n'.join(output))
(work / 'depth-cases.tsv').write_text(''.join(manifest))
print(f'{len(cases)} native snippets')
