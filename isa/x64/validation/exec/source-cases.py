"""Generate x86-64 coverage cases from the assembler and bootstrap sources."""

import argparse
import itertools
from pathlib import Path
import re
import struct
import subprocess


def source_function(source, name):
    start = re.search(r"^\(defun " + re.escape(name) + r"\s", source, re.M)
    if not start:
        raise ValueError(f"missing assembler function {name}")
    next_form = re.search(r"^\(defun ", source[start.end():], re.M)
    stop = start.end() + next_form.start() if next_form else len(source)
    return source[start.start():stop]


def writer_items(source, name):
    body = source_function(source, name)
    clauses = list(re.finditer(r"^ {6}\(:([a-z0-9-]+)\s", body, re.M))
    result = {}
    for i, clause in enumerate(clauses):
        stop = clauses[i + 1].start() if i + 1 < len(clauses) else len(body)
        arity = re.search(r"\(x64-fields-p item ([0-9]+)\)", body[clause.end():stop])
        if not arity:
            raise ValueError(f"no arity for {clause[1]}")
        result[clause[1]] = int(arity[1])
    if not result:
        raise ValueError(f"empty dispatch: {name}")
    return result


def integer(value):
    return str(value) if value < 0 else f"#x{value:x}"


def lisp_list(values):
    return "(" + " ".join(values) + ")"


def lisp_bytes(data):
    return lisp_list(map(integer, data))


def text(value):
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


def word(value, width=4):
    return (value % (1 << (8 * width))).to_bytes(width, "little")


def assembler_cases(source):
    registers = int(re.search(r"\(< x (\d+)\)", source_function(source, "x64-register-p"))[1])
    conditions = re.findall(r"\((:[a-z]+) \d+\)", source_function(source, "x64-condition"))
    scales = tuple(map(int, re.search(r"'\(([\d ]+)\)", source_function(source, "x64-memory-p"))[1].split()))
    displacement = (0, -1, 1, -128, 127, -129, 128, -(1 << 31), (1 << 31) - 1)
    immediate = tuple(dict.fromkeys(displacement + (
        2, 7, 8, 31, 32, 63, 64, 65, 254, 255, 256, -(1 << 31) - 1,
        1 << 31, (1 << 32) - 1, 1 << 32, -(1 << 63),
        (1 << 63) - 1, 1 << 63, (1 << 64) - 1,
    )))
    register = tuple(map(str, range(registers)))
    base = tuple(f"(:m {b} {d})" for b, d in itertools.product(range(registers), displacement))
    index_registers = tuple(r for r in range(registers) if r != 4)
    indexed = tuple(dict.fromkeys(
        f"(:m {b} {i} {s} {d})"
        for b, i in itertools.product(range(registers), index_registers)
        for s, d in ((scales[(b + i) % len(scales)], 0), (1, -129))
    )) + tuple(
        f"(:m {b} {i} {s} {d})"
        for b, i, s, d in itertools.product((0, 4, 5, 12, 13), (0, 8, 12), scales, displacement)
    )
    domains = {
        ":register": register, ":base": base, ":indexed": indexed,
        ":immediate": tuple(f"(:i {integer(x)})" for x in immediate),
        ":cl": (":cl",), ":condition": tuple(conditions),
        ":label": (":target", '"target"', "4", "(:label-key 7)"),
    }
    fixed = writer_items(source, "x64-encode")
    layout = writer_items(source, "x64-checked")
    branches = {"jmp", "j", "call", "lea-label"}
    directives = {"quad", "bytes", "align", "image"}
    if set(layout) != branches | directives:
        raise ValueError(f"unexpected layout operations: {layout}")
    if "(eq (car item) :label)" not in source_function(source, "x64-prepare"):
        raise ValueError("missing label dispatch")
    specs = []
    operand_kinds = tuple(k for k in domains if k != ":label")
    for op, arity in sorted((fixed | {k: layout[k] for k in branches}).items()):
        candidates = itertools.product(operand_kinds, repeat=arity - (op in branches))
        for signature in candidates:
            if op in branches:
                signature += (":label",)
            specs.append(lisp_list((":" + op, lisp_list(signature))))
    data = []
    data.append(("label", "((:label :begin) (:label :end))", [], 0))
    for n in (0, 1, 3, 4, 5, 9):
        contents = "BoymooABC"[:n]
        expected = contents.encode().ljust((n + 3) // 4 * 4, b"\0")
        data.append((f"bytes-{n}", f"((:bytes {text(contents)}) (:label :end))", expected, len(expected)))
    for index, n in enumerate((0, -1, -(1 << 63), (1 << 64) - 1)):
        data.append((f"quad-{index}", f"((:quad {integer(n)}) (:label :end))", word(n, 8), 8))
    for n in map(int, re.findall(r"\((\d+) \d+\)", source_function(source, "x64-checked"))):
        pad = (-3) % n
        data.append((f"align-{n}", f'((:image 3 ("abc")) (:align {n}) (:label :end))',
                     b"abc" + bytes(pad), 3 + pad))
    for strings in ((), ("a", "bc"), ("", "abcdefghijk", "", "lm")):
        flat = "".join(strings).encode()
        data.append((f"image-{len(flat)}", f"((:image {len(flat)} {lisp_list(map(text, strings))}) (:label :end))",
                     flat, len(flat)))
    domain_rows = [lisp_list((kind, *members)) for kind, members in domains.items()]
    data_rows = [lisp_list((text(name), layout, lisp_bytes(data), str(offset)))
                 for name, layout, data, offset in data]
    return specs, domain_rows, data_rows, len(fixed) + len(branches)


def elf_seed(path):
    file = path.read_bytes()
    if file[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", file, 18)[0] != 62:
        raise ValueError("expected a little-endian x86-64 ELF seed")
    entry, phoff = struct.unpack_from("<QQ", file, 24)
    entsize, headers = struct.unpack_from("<HH", file, 54)
    for n in range(headers):
        kind, flags, file_offset, va, _, filesz = struct.unpack_from("<IIQQQQ", file, phoff + n * entsize)
        if kind == 1 and flags & 1 and va <= entry < va + filesz:
            code = file[file_offset + entry - va:file_offset + filesz]
            break
    else:
        raise ValueError("seed entry is outside the executable segment")
    # The dispatch base is loaded into R14 by a RIP-relative LEA, immediately
    # before a short jump over its table. The byte range check bounds its size.
    table = re.search(rb"\x4c\x8d\x35(.{4})\xeb(.)", code, re.S)
    bound = re.search(rb"\x2c(.{1})\x3c(.{1})\x73.", code, re.S)
    if table is None or bound is None:
        raise ValueError("seed dispatch layout could not be identified")
    table_start = table.start() + 7 + int.from_bytes(table[1], "little", signed=True)
    table_end = table_start + bound[2][0]
    if table_start != table.end() or table_end >= len(code):
        raise ValueError("seed dispatch does not follow its initial jump")
    return [(f"seed_{0:04x}", 0, code[:table_start]),
            (f"seed_{table_end:04x}", table_end, code[table_end:])]


def expression(form, values):
    tokens = form.split()
    if not tokens:
        raise ValueError("empty Gamma expression")
    def value(token):
        return values[token] if token in values else int(token, 0)
    result = value(tokens[0])
    for op, rhs in zip(tokens[1::2], tokens[2::2], strict=True):
        other = value(rhs)
        if op == "+":
            result += other
        elif op == "-":
            result -= other
        elif op == "*":
            result *= other
        elif op == "%":
            result = int(result == other)
        else:
            raise ValueError(f"unexpected Gamma operator {op}")
    return result


def gamma_backend(path):
    source = path.read_text()
    backend = source.split("(== The x86-64 back end ==)", 1)[1].split("\n(== ", 1)[0]
    routines = {name: body for name, body in re.findall(
        r"^    (\w+) = \(\n(.*?)^    \)$", backend, re.M | re.S
    )}
    groups = []
    for name, body in routines.items():
        sequences = re.findall(r"(?:^[ ]+bytes [0-9a-f ]+\n)+", body, re.M)
        for index, lines in enumerate(sequences):
            octets = bytes.fromhex(re.sub(r"bytes\s+", "", lines))
            if name == "write_byte":
                formula = re.search(r"^\s*insn = (.*)$", body, re.M)[1]
                fd_formula = re.search(r"^\s*output_fd = (.*)$", source, re.M)[1]
                fds = {expression(fd_formula, {"token": token, "kw_err": 1})
                       for token in (0, 1)}
                for fd in sorted(fds):
                    groups.append((f"gamma_{name}_{fd}", 0, word(expression(formula, {"output_fd": fd})) + octets))
            else:
                groups.append((f"gamma_{name}_{index}", 0, octets))
    constants = {k: int(v, 0) for k, v in re.findall(r"^    (\w+) = (0x[0-9a-f]+)\s*(?:;.*)?$", backend, re.M)}
    for name in ("zero_value", "digit_base", "shift_byte"):
        groups.append((f"gamma_{name}", 0, word(constants[name])))
    digits = re.search(r"^\s*insn = ([^\n]*\bdigit_base\b[^\n]*)$", source, re.M)
    if digits:
        for n in (0, 1, 127, 128, 255):
            formula = digits[1]
            free_variables = set(re.findall(r"\b[a-z][a-z_0-9]*\b", formula)) - constants.keys()
            settings = constants | dict.fromkeys(free_variables, n)
            groups.append((f"gamma_digit_{n}", 0, word(expression(formula, settings))))
    for slot in range(16):
        for routine in ("local_load", "local_store"):
            body = routines[routine]
            disp = re.search(r"^\s*disp = (.*)$", body, re.M)[1]
            formula = re.search(r"^\s*insn = (.*)$", body, re.M)[1]
            stores = ("store_base", "zero_base") if routine == "local_store" else ("load_base",)
            for store in stores:
                values = constants | {"disp": expression(disp, {"slot": slot}), "store_op": constants[store]}
                groups.append((f"gamma_{store}_{slot}", 0, word(expression(formula, values))))
    cleanup = re.search(r"^\s*insn = (.*)$", routines["cleanup_args"], re.M)[1]
    for nargs in range(1, 17):
        groups.append((f"gamma_cleanup_{nargs}", 0, word(expression(cleanup, {"nargs": nargs}))))
    prefixes = re.findall(r"prefix = (0x[0-9a-f]+)", routines["reserve_jump"])
    patch = re.search(r"^\s*delta = (.*)$", routines["patch"], re.M)[1]
    for i, prefix in enumerate(prefixes):
        for target in (0, 2, 34, 4096):
            delta = expression(patch, {"target": target, "site": 1})
            groups.append((f"gamma_jump_{i}_{target}", 0, word(int(prefix, 0)) + word(delta)))
    if not groups:
        raise ValueError("no encodings found in the Gamma x86-64 back end")
    return groups


def disassemble(groups, work, group):
    symbols = {f"_x64_audit_{i}": (name, origin, data) for i, (name, origin, data) in enumerate(groups)}
    asm = work / (group + "-source-cases.s")
    obj = work / (group + "-source-cases.o")
    dump = work / (group + "-source-cases.dis")
    with asm.open("w") as handle:
        handle.write(".text\n")
        for symbol, (_, _, data) in symbols.items():
            handle.write(f"{symbol}:\n")
            for start in range(0, len(data), 16):
                handle.write(".byte " + ", ".join(map(str, data[start:start + 16])) + "\n")
    subprocess.run(["clang", "-arch", "x86_64", "-c", str(asm), "-o", str(obj)], check=True, timeout=20)
    output = subprocess.check_output(["objdump", "-d", str(obj)], text=True, timeout=20)
    dump.write_text(output)
    result = []
    name = None
    for line in output.splitlines():
        label = re.match(r"^\s*[0-9a-f]+ <([^>]+)>:", line)
        if label and label[1] in symbols:
            if name is not None and actual != data:
                raise ValueError(f"disassembly left bytes in {name}: {len(actual)}/{len(data)}")
            name, origin, data = symbols[label[1]]
            actual = bytearray()
            continue
        row = re.match(r"^\s*[0-9a-f]+:\s+((?:[0-9a-f]{2}\s+)+)", line)
        if row and name:
            insn = bytes.fromhex(row[1])
            label = f"{name}+{origin + len(actual):04x}"
            actual.extend(insn)
            result.append(lisp_list((text(label), lisp_bytes(insn))))
    if name is None or actual != data:
        raise ValueError("incomplete source disassembly")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("assembler", type=Path)
    parser.add_argument("seed", type=Path)
    parser.add_argument("gamma", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    specs, domains, directives, operations = assembler_cases(args.assembler.read_text())
    seed = elf_seed(args.seed)
    gamma = gamma_backend(args.gamma)
    constants = {
        "writer-specs": specs,
        "domains": domains,
        "directives": directives,
        "seed": disassemble(seed, args.work, "seed"),
        "gamma": disassemble(gamma, args.work, "gamma"),
    }
    with (args.work / "source-cases.lisp").open("w") as handle:
        handle.write('(in-package "BOYMOO-ISA")\n')
        for name, rows in constants.items():
            handle.write(f"(defconst *x64-audit-{name}*\n  '(\n    ")
            handle.write("\n    ".join(rows))
            handle.write("))\n")
    for name in ("seed", "gamma", "directives"):
        print(f"{name}: {len(constants[name])} cases")
    print(f"{operations} assembler instruction operations, {len(specs)} operand signatures to probe")


if __name__ == "__main__":
    main()
