"""Generate the instruction templates for the x86-64 Rosetta comparisons."""

from pathlib import Path
import sys


def generate():
    rows = []
    def case(name, kind, width, profile, argument, asm, shape="single", setup="ordinary"):
        macro = {
            "single": "X64_DEPTH",
            "short": "X64_DEPTH_SHORT",
            "branch": "X64_DEPTH_BRANCH",
        }[shape]
        rows.append(f"{macro}(depth_{name}, {kind}, {width}, {profile}, {argument}, {setup}, {asm})")
    registers = {
        8: ("b", "%al", "%r9b"),
        16: ("w", "%ax", "%r9w"),
        32: ("l", "%eax", "%r9d"),
        64: ("q", "%rax", "%r9"),
    }
    for width in (8, 16, 32, 64):
        suffix, dst, src = registers[width]
        for op in ("add", "adc", "sub", "sbb", "cmp", "and", "or", "xor", "test"):
            kind = ("logic" if op in {"and", "or", "xor", "test"} else
                    "carry_input" if op in {"adc", "sbb"} else "ordinary_flags")
            case(f"{op}_{width}_reg", kind, width, "pairs", 0, f"{op}{suffix} {src}, {dst}")
            case(f"{op}_{width}_mem", kind, width, "values", 0,
                 f"{op}{suffix} {src}, 0(%r13)")
            case(f"{op}_{width}_imm", kind, width, "values", 0, f"{op}{suffix} $-1, {dst}")
        for op in ("inc", "dec", "neg", "not"):
            case(f"{op}_{width}", "ordinary_flags", width, "values", 0, f"{op}{suffix} {dst}")
            case(f"{op}_{width}_mem", "ordinary_flags", width, "values", 0,
                 f"{op}{suffix} 0(%r13)")
        case(f"mov_{width}_load", "ordinary_flags", width, "values", 0,
             f"mov{suffix} 0(%r13), {dst}")
        case(f"mov_{width}_store", "ordinary_flags", width, "values", 0,
             f"mov{suffix} {dst}, 0(%r13)")
        case(f"mov_{width}_reg", "ordinary_flags", width, "values", 0,
             f"mov{suffix} {src}, {dst}")
        case(f"xchg_{width}", "ordinary_flags", width, "values", 0, f"xchg{suffix} {src}, {dst}")
        for op, kind in (("shl", "shift_left"), ("shr", "shift_right"), ("sar", "shift_arithmetic")):
            case(f"{op}_{width}_cl", kind, width, "count_cl", 0, f"{op}{suffix} %cl, {dst}")
            case(f"{op}_{width}_cl_mem", kind, width, "count_cl", 0, f"{op}{suffix} %cl, 0(%r13)")
            case(f"{op}_{width}_cl_read_only", "fault_write", width, "count_cl", 0,
                 f"{op}{suffix} %cl, 0(%r13)")
            for count in (0, 1, 31, 32, 63, 64, 65, 255):
                case(f"{op}_{width}_imm{count}", kind, width, "count_immediate", count,
                     f"{op}{suffix} ${count}, {dst}")
                case(f"{op}_{width}_imm{count}_read_only", "fault_write", width,
                     "count_immediate", count, f"{op}{suffix} ${count}, 0(%r13)")
    for width in (8, 16, 32, 64):
        suffix, dst, _ = registers[width]
        for op, kind in (("rol", "rotate_left"), ("ror", "rotate_right"),
                         ("rcl", "rotate_carry_left"), ("rcr", "rotate_carry_right")):
            case(f"{op}_{width}_cl", kind, width, "count_cl", 0, f"{op}{suffix} %cl, {dst}")
            for count in (0, 1, 31, 32, 63, 64, 65, 255):
                case(f"{op}_{width}_imm{count}", kind, width, "count_immediate", count,
                     f"{op}{suffix} ${count}, {dst}")
    for width in (8, 16, 32, 64):
        suffix, dst, src = registers[width]
        for op in ("mul", "imul"):
            case(f"{op}_{width}_one", "product", width, "pairs", 0, f"{op}{suffix} {src}")
            case(f"{op}_{width}_one_mem", "product", width, "values", 0,
                 f"{op}{suffix} 0(%r13)")
        for op, kind in (("div", "divide_u"), ("idiv", "divide_s")):
            case(f"{op}_{width}_reg", kind, width, "divide_pairs", 0, f"{op}{suffix} {src}")
            case(f"{op}_{width}_mem", kind, width, "divide_pairs", 1, f"{op}{suffix} 0(%r13)")
        if width == 8:
            continue
        case(f"imul_{width}_two", "product", width, "pairs", 0, f"imul{suffix} {src}, {dst}")
        extent = 1 << (min(width, 32) - 1)
        for value in (-extent, -129, -128, -1, 0, 1, 127, 128, extent - 1):
            case(f"imul_{width}_three_{'n' if value < 0 else 'p'}{abs(value)}",
                 "product", width, "values", 0, f"imul{suffix} ${value}, {src}, {dst}")
        for op in ("bsf", "bsr"):
            case(f"{op}_{width}_reg", "scan", width, "values", 0, f"{op}{suffix} {src}, {dst}")
            case(f"{op}_{width}_mem", "scan", width, "values", 0, f"{op}{suffix} 0(%r13), {dst}")
        for bit in (0, 1, 31, 32, 63, 64, 65, 255):
            case(f"bt_{width}_{bit}", "bit_test", width, "values", 0, f"bt{suffix} ${bit}, {dst}")
            case(f"bt_{width}_{bit}_mem", "bit_test", width, "values", 0,
                 f"bt{suffix} ${bit}, 0(%r13)")
        case(f"lea_{width}_index", "ordinary_flags", width, "pairs", 0,
             f"lea{suffix} -13(%r9,%r10,8), {dst}")
        case(f"lea_{width}_rip", "ordinary_flags", width, "values", 0,
             f"lea{suffix} _x64_scratch+23(%rip), {dst}")
        case(f"lea_{width}_rip_negative", "ordinary_flags", width, "values", 0,
             f"lea{suffix} Ldepth_rip_origin(%rip), {dst}")
        case(f"mov_{width}_rip", "ordinary_flags", width, "values", 0,
             f"mov{suffix} _x64_scratch+16(%rip), {dst}")
        case(f"cmp_{width}_rip_immediate", "ordinary_flags", width, "values", 0,
             f"cmp{suffix} $-129, _x64_scratch+16(%rip)")
        case(f"mov_{width}_rip_immediate", "ordinary_flags", width, "values", 0,
             f"mov{suffix} $-129, _x64_scratch+16(%rip)")
    for condition in ("o", "no", "b", "ae", "e", "ne", "be", "a",
                      "s", "ns", "p", "np", "l", "ge", "le", "g"):
        case(f"set_{condition}", "ordinary_flags", 8, "condition_flags", 0, f"set{condition} %r8b")
        case(f"cmov_{condition}_16", "ordinary_flags", 16, "condition_flags", 0,
             f"cmov{condition}w %r9w, %ax")
        case(f"cmov_{condition}_32", "ordinary_flags", 32, "condition_flags", 0,
             f"cmov{condition}l %r9d, %eax")
        case(f"cmov_{condition}_mem", "ordinary_flags", 64, "condition_flags", 0,
             f"cmov{condition}q 0(%r13), %rax")
        case(f"cmov_{condition}_bad_address", "fault_read", 64, "condition_flags", 0,
             f"cmov{condition}q 0(%r13), %rax")
        case(f"branch_{condition}", "ordinary_flags", 64, "condition_flags", 0,
             f"j{condition} Lx64_depth_branch_{condition}_target", shape="short")
    for name, asm in (
        ("mov_high_byte", "movb %ah, %cl"),
        ("mov_low_byte_rex", "movb %spl, %cl"),
        ("mov_to_high_byte", "movb %cl, %ah"),
        ("mov_to_low_byte_rex", "movb %cl, %spl"),
        ("movzx_high_byte", "movzbl %ah, %edx"),
        ("movzx_rex_byte", "movzbl %spl, %edx"),
        ("movzx_word_dest", "movzbw %ah, %ax"),
        ("movzx_word_src", "movzwq 0(%r13), %rax"),
        ("movzx_mem", "movzbq 0(%r13), %rax"),
        ("movzx_rex_extended", "movzbq %r9b, %r8"),
        ("xchg_high_bytes", "xchgb %ah, %ch"),
        ("cqo", "cqto"),
        ("nop", "nop"),
        ("cld", "cld"),
        ("lodsb", "lodsb"),
        ("push_reg", "pushq %rax"),
        ("push_rsp", "pushq %rsp"),
        ("push_immediate8", "pushq $-128"),
        ("push_immediate32", "pushq $-129"),
        ("pop_reg", "popq %rax"),
        ("leave", "leaveq"),
    ):
        case(name, "ordinary_flags", 64, "values", 0, asm)
    case("pop_rsp", "ordinary_flags", 64, "stack_data", 0, "popq %rsp")
    case("rep_movsb", "ordinary_flags", 64, "string_count", 0, "rep movsb")
    case("rep_movsb_overlap", "ordinary_flags", 64, "string_count", 1, "rep movsb")
    case("rep_movsb_source_fault", "partial_copy", 64, "string_count", 0, "rep movsb")
    for name, asm, shape, setup in (
        ("jmp", "jmp Lx64_depth_jmp_target", "short", "ordinary"),
        ("jmp_reg", "jmpq *%r10", "branch", "branch_register"),
        ("call", "callq _x64_depth_call_target", "branch", "ordinary"),
        ("call_reg", "callq *%r10", "branch", "branch_register"),
        ("ret", "retq", "branch", "return_to_target"),
    ):
        case(name, "ordinary_flags", 64, "values", 0, asm, shape, setup)
    return rows


if __name__ == "__main__":
    rows = generate()
    Path(sys.argv[1]).write_text("\n".join(rows) + "\n")
    print(f"{len(rows)} instruction templates")
