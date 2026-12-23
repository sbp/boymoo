"""Compare native captures with scalar Arm operation equations."""
from collections import Counter
from pathlib import Path
import json
import re
import struct
import sys

work = Path(sys.argv[1])
data = (work / 'depth-captures.bin').read_bytes()
cases = {}
for row in (work / 'depth-cases.tsv').read_text().splitlines()[1:]:
    index, name, plan, body = row.split('\t', 3)
    cases[int(index)] = (name, plan, json.loads(body))


def low(width, value):
    return value % (1 << width)


def signed(width, value):
    value = low(width, value)
    high_bit = 1 << (width - 1)
    return value - (2 * high_bit) if value >= high_bit else value


def shifted(kind, width, value, amount):
    value = low(width, value)
    if kind == 'lsl':
        return low(width, value * (1 << amount))
    if kind == 'lsr':
        return value // (1 << amount)
    if kind == 'asr':
        return low(width, signed(width, value) // (1 << amount))
    assert kind == 'ror'
    return value // (1 << amount) + (value % (1 << amount)) * (1 << (width - amount))


def add_with_carry(width, left, right, carry_in):
    left, right = low(width, left), low(width, right)
    total = left + right + carry_in
    result = low(width, total)
    signed_total = signed(width, left) + signed(width, right) + carry_in
    negative = result >= (1 << (width - 1))
    zero = result == 0
    carry = total != result
    overflow = signed_total != signed(width, result)
    return result, 8 * negative + 4 * zero + 2 * carry + overflow


def condition_holds(condition, nzcv):
    negative, zero, carry, overflow = (bool(nzcv & mask) for mask in (8, 4, 2, 1))
    return (zero, not zero, carry, not carry, negative, not negative, overflow, not overflow,
            carry and not zero, not carry or zero, negative == overflow, negative != overflow,
            not zero and negative == overflow, zero or negative != overflow, True, True)[condition]


def rotate_mask_operation(word, old, source):
    width = 32 if word < 2**31 else 64
    opc = (word >> 29) & 3
    immr = (word >> 16) & 63
    imms = (word >> 10) & 63
    rotated = shifted('ror', width, source, immr)
    wmask = shifted('ror', width, 2**(imms + 1) - 1, immr)
    d = (imms - immr) % width
    tmask = 2**(d + 1) - 1
    if opc == 1:
        bottom = (old & ~wmask) | (rotated & wmask)
        top = old
    else:
        bottom = rotated & wmask
        top = -1 if opc == 0 and ((source >> imms) & 1) else 0
    return low(width, (top & ~tmask) | (bottom & tmask))


def operand(snapshot, name):
    if name.endswith('zr'):
        return 0
    if name in ('sp', 'wsp'):
        return low(32, snapshot[8]) if name == 'wsp' else snapshot[8]
    return low(32, snapshot[int(name[1:])]) if name.startswith('w') else snapshot[int(name[1:])]


def write_operand(snapshot, name, value):
    if name.endswith('zr'):
        return
    index = 8 if name in ('sp', 'wsp') else int(name[1:])
    snapshot[index] = low(32 if name.startswith('w') else 64, value)


def expected_transfer(body, before, scratch):
    snapshot = list(before)
    memory = bytearray(struct.pack('<8Q', *snapshot[11:]))
    for source in body.splitlines():
        if source.startswith('add x3, x3, #'):
            snapshot[3] += int(source.split('#')[1], 0)
        elif source.startswith('mov x4, #'):
            snapshot[4] = low(64, int(source.split('#')[1], 0))
        elif source == 'movk x4, #0x8001, lsl #48':
            snapshot[4] = low(48, snapshot[4]) + (0x8001 << 48)
        else:
            m = re.fullmatch(r'(\w+) (.*), \[(.*)\](.*)', source)
            assert m, source
            mnemonic, regs, address, mode = m.groups()
            targets = regs.split(', ')
            size = 1 if mnemonic.endswith('b') else 2 if mnemonic.endswith('h') else 4 if targets[0].startswith('w') else 8
            address_parts = address.split(', ')
            base_name = address_parts[0]
            base = operand(snapshot, base_name)
            if mode.startswith(', '):
                offset = int(mode.split('#')[1], 0)
                effective = base
            else:
                if len(address_parts) == 1:
                    offset = 0
                elif address_parts[1].startswith('#'):
                    offset = int(address_parts[1][1:], 0)
                else:
                    index_name, extension = address_parts[1:]
                    kind, amount = extension.split(' #')
                    value = operand(snapshot, index_name)
                    if kind in ('sxtw', 'sxtx'):
                        value = signed(32 if kind == 'sxtw' else 64, value)
                    offset = value * (1 << int(amount, 0))
                effective = low(64, base + offset)
            start = effective - scratch
            assert 0 <= start and start + len(targets) * size <= len(memory), source
            for i, target in enumerate(targets):
                at = start + i * size
                if mnemonic.startswith('ld'):
                    write_operand(snapshot, target, int.from_bytes(memory[at:at + size], 'little'))
                else:
                    value = low(8 * size, operand(snapshot, target))
                    memory[at:at + size] = value.to_bytes(size, 'little')
            if mode:
                write_operand(snapshot, base_name, base + offset)
    snapshot[11:] = struct.unpack('<8Q', memory)
    return tuple(snapshot)


def check(name, plan, body, code, pc, scratch, x18, before, after):
    opcode = name.split('-')[0]
    word = code[0]
    width = 64 if (word >> 31) else 32
    if opcode in ('adds', 'subs', 'adcs', 'sbcs'):
        left = before[1]
        right = before[2]
        carry = 0
        if opcode in ('adcs', 'sbcs'):
            carry = (before[10] >> 1) & 1
        elif 'immediate' in name:
            right = (word >> 10) & 4095
            right *= 4096 if (word >> 22) & 1 else 1
        else:
            kind = ('lsl', 'lsr', 'asr', 'ror')[(word >> 22) & 3]
            right = shifted(kind, width, right, (word >> 10) & 63)
        if opcode in ('subs', 'sbcs'):
            right = ~right
            if opcode == 'subs':
                carry = 1
        result, flags = add_with_carry(width, left, right, carry)
        assert (after[0], after[10]) == (result, flags)
        return 'AddWithCarry'
    if opcode in ('lslv', 'lsrv', 'asrv', 'rorv'):
        assert after[0] == shifted(opcode[:-1], width, before[1], low(width, before[2]) % width)
        assert after[10] == before[10]
        return 'Variable shifts'
    if (word >> 23) & 0x3f == 0x26 and len(code) == 2 and word & 31 == 0:
        rn = (word >> 5) & 31
        source = 0 if rn == 31 else before[rn]
        assert after[0] == rotate_mask_operation(word, before[0], source)
        assert after[10] == before[10]
        return 'DecodeBitMasks and bitfield operations'
    if opcode in ('csel', 'csinc', 'csinv', 'csneg'):
        alternative = {'csel': before[2], 'csinc': before[2] + 1,
                       'csinv': ~before[2], 'csneg': -before[2]}[opcode]
        result = before[1] if condition_holds((word >> 12) & 15, before[10]) else alternative
        assert after[0] == low(width, result) and after[10] == before[10]
        return 'Conditional selects'
    if opcode == 'b' and name.startswith('b-'):
        assert after[0] == (before[0] if condition_holds(word & 15, before[10]) else 17)
        assert after[10] == before[10]
        return 'Conditional branches'
    if opcode in ('madd', 'msub', 'smulh', 'umulh'):
        if opcode == 'umulh':
            result = (before[1] * before[2]) // 2**64
        elif opcode == 'smulh':
            result = (signed(64, before[1]) * signed(64, before[2])) // 2**64
        else:
            accumulator = 0 if 'zero-accumulator' in name else before[4]
            product = signed(width, before[1]) * signed(width, before[2])
            result = accumulator + (product if opcode == 'madd' else -product)
        assert after[0] == low(width, result) and after[10] == before[10]
        return 'Multiply and high halves'
    if opcode in ('sdiv', 'udiv'):
        if opcode == 'sdiv':
            numerator, denominator = (signed(width, v) for v in before[1:3])
        else:
            numerator, denominator = (low(width, v) for v in before[1:3])
        quotient = (abs(numerator) // abs(denominator)) if denominator else 0
        if (numerator < 0) != (denominator < 0):
            quotient = -quotient
        assert after[0] == low(width, quotient) and after[10] == before[10]
        return 'Integer division'
    if plan == 'memory':
        assert after == expected_transfer(body, before, scratch)
        return 'Load/store addressing and writeback'
    if name in ('adr-forward-back', 'adrp-page', 'zero-context-adr'):
        for offset, word in enumerate(code[:-1]):
            imm = ((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3)
            rd = word & 31
            address = pc + offset * 4
            if (word >> 31) & 1:
                address = (address // 4096 + signed(21, imm)) * 4096
            else:
                address += signed(21, imm)
            if rd == 31:
                assert after == before
            else:
                assert after[rd] == low(64, address)
        return 'PC-relative addresses'
    if name == 'read-platform-register':
        assert after[0] == x18 and after[10] == before[10]
        return 'Platform X18 read'
    if name in ('sp-context-immediate', 'wsp-context-immediate'):
        width = 32 if name.startswith('wsp') else 64
        base = low(width, before[8])
        adjusted = low(width, base - 16)
        _, flags = add_with_carry(width, adjusted, ~7, 1)
        assert after[0] == low(width, base + 12) and after[8] == adjusted and after[10] == flags
        return 'SP and zero-register operands'
    if name == 'sp-context-logical':
        assert after[8] == (low(32, before[2]) | 0xff00) and after[0] == 1 and after[10] == 0
        return 'SP and zero-register operands'
    if name == 'zero-context-arithmetic':
        _, after_add = add_with_carry(64, before[1], before[2], 0)
        result, after_adc = add_with_carry(64, 0, 0, (after_add >> 1) & 1)
        _, flags = add_with_carry(64, before[1], -1, (after_adc >> 1) & 1)
        assert after[0] == result and after[10] == flags and after[8] == before[8]
        return 'SP and zero-register operands'


counts = Counter()
seek = 0
while seek < len(data):
    index, trial, length, _, pc, _, scratch, x18 = struct.unpack_from('<4I4Q', data, seek)
    start = seek + 48
    code = struct.unpack_from(f'<{length}I', data, start)
    before_at = start + 4 * length
    before = struct.unpack_from('<19Q', data, before_at)
    after = struct.unpack_from('<19Q', data, before_at + 152)
    name, plan, body = cases[index]
    try:
        group = check(name, plan, body, code, pc, scratch, x18, before, after)
        if group:
            counts[group] += 1
    except AssertionError:
        raise AssertionError((name, trial, hex(pc), code, before, after)) from None
    seek += 352 + 4 * length
assert seek == len(data)
for group, count in sorted(counts.items()):
    print(f'{group}: {count:,} native results agree')
