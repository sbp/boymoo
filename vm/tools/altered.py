"""Build Kestrel from altered sources, for tests that need another rule of
collection, or a fault that a test must find.

    python3 -B vm/tools/altered.py OUT [--floor N] [--room N] [--gamma] [--heap START] [--memory UNITS]
        [--edit FILE OLD NEW]...

Run from the root of the repository. OUT becomes a root of its own: it gets
a copy of the sources of Kestrel's tools with the changes, and from these
vm/bootstrap.sh makes the tools. There

    sh vm/build.sh TARGET MODULE EXECUTABLE

links a module as usual, for any target. OUT must not exist, unless this
made it.

--floor N makes the first collection due when N bytes are in use, instead of
8 MiB. --room N makes every later one due when N bytes more than what
survived the last one are in use, instead of twice as much. With a small N
a program collects at nearly every allocation. --gamma leaves the Gamma text
of the collector in place on every target. --edit replaces the text OLD,
which must occur exactly once in FILE, a source in vm or in bootstrap.

--heap START makes the heap of a program begin at the address START, in
hexadecimal, a multiple of 512 from 80000000 to fffffe00. A start just below
4 GiB puts nearly all objects of a small program above it. The machine code
of the collector holds the start too, so it is assembled again. Where no
assembler for a native target is, that target gets the Gamma text.

--memory UNITS makes the start-up code of a native program ask for at most
this many units of 16 MiB, whatever memory the machine has. With 0 the heap
has 2,304 MiB, as on a machine with little memory, and with 389 it has 4 GiB.
"""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys

from host import MACHINE

BASE = "vm/runtime/base.gamma"
PARTS = "native runtime bootstrap compiler x64 a64 rv64 wasm".split()
SEED = "bootstrap/gamma-to-native.beta"
# For each native instruction set: the prefix of its assembler and the
# options, as in vm/native/routines.sh.
SETS = {"x64": ("x86_64-linux-gnu", ["--64"]), "a64": ("aarch64-linux-gnu", []),
        "rv64": ("riscv64-linux-gnu", ["-march=rv64i_zmmul", "-mno-relax"])}


def assembler(target):
    """The command that assembles for TARGET here, or nothing."""
    prefix, options = SETS[target]
    if MACHINE == target:
        return ["as", *options]
    if shutil.which(prefix + "-as"):
        return [prefix + "-as", *options]
    return ["cc", "--target=" + prefix, "-c"] if MACHINE == "macos" and target != "rv64" else None


def moved(out, start, gamma):
    """Make the heap of a program begin at START in the sources in OUT."""
    if start % 512 or not 1 << 31 <= start < 1 << 32:
        raise ValueError(f"No program can have its heap from {start:x}.")

    def rename(text):
        lines = text.split("\n")
        return "\n".join(x if x.lstrip().startswith("#") else re.sub(r"\bheap\b", "firstbyte", x) for x in lines)
    # The compiler has tables of its own at the usual start. All that the
    # shared text says of the heap of a program comes after INHEAP.
    file = out / BASE
    head, mark, rest = file.read_text().partition("proc inheap ")
    file.write_text(f"{head}const firstbyte = {start:#x}\n{rename(mark + rest)}")
    for name in ("execute", "main"):
        file = out / f"vm/runtime/{name}.gamma"
        file.write_text(rename(file.read_text()))
    for target in () if gamma else SETS:
        source, emitter = out / "vm" / target / "routines/compact.s", out / "vm" / target / "emit.gamma"
        text, n = re.subn(r"(\.equ heap, )0x40000000\b", rf"\g<1>{start:#x}", source.read_text())
        if n != 1:
            raise ValueError(f"{source} does not name the start of the heap once.")
        if target == "x64":
            # An instruction holds no number from 2^31 on, so it lies in memory.
            text = re.sub(r"\bsub (r\w+), heap\b", r"sub \1, [rip + first]", text)
            text = re.sub(r"\bmov esi, heap\b", "mov rsi, [rip + first]", text)
            text = re.sub(r"\blea (r\w+), \[(r\w+) \+ heap\]", r"mov \1, [rip + first]\n        add \1, \2", text)
            text += "        .balign 8\nfirst:  .quad heap\n"
        source.write_text(text)
        command, code = assembler(target), None
        if command:
            subprocess.run([*command, "-o", out / "object", source], check=True)
            code = subprocess.run([sys.executable, "-B", "vm/native/text.py", out / "object"],
                                  check=True, capture_output=True, text=True).stdout
            (out / "object").unlink()
        text, n = re.subn(r'(?m)^(.*overwrite\(\d+, ")[0-9a-f]+("\) # compact\n)',
                          rf"\g<1>{code}\2" if code else "", emitter.read_text())
        if n != 1:
            raise ValueError(f"{emitter} does not write the collector once.")
        emitter.write_text(text)


def believing(units):
    """The edits for a start-up code that finds that it can ask for UNITS of 16 MiB."""
    move = f"count : {0xd2800009 | units << 5:#x} + 1 ; (mov x9,#{units})"
    shift = "count : 0xd359fd29 + 1 ; (lsr x9,x9,#25)"
    high, low = (units + 2048) >> 12, (units + 2048) % 4096 - 2048
    pad = "\n" + 16 * " "
    return [(SEED, before + pad + shift, before + pad + move)
            for before in ("(b.cs fallback)", "(mul x9,x9,x11)")] + [
        (SEED, "| mul t1,t1,t3\n            | srli t1,t1,25", f"| lui t1,{high}\n            | addi t1,t1,{low}"),
        (SEED, "48 0f af d1 48 c1 ea 19", f"ba {units.to_bytes(4, 'little').hex(' ')} 90 90 90")]


def altered(out, edits=(), floor=None, room=None, gamma=False, heap=None, memory=None):
    """Make the root OUT. Each edit is a file, a text that occurs there once, and another."""
    # An emitter refuses a runtime that its machine code was not written for.
    edits = [("vm/native/routines.gamma", "    if h != sum\n", "    if 0\n"),
             ("vm/wasm/link.gamma", "    if h != sum\n", "    if 0\n"), *edits]
    if floor is not None:
        edits.append((BASE, "const floorbytes = 8388608\n", f"const floorbytes = {floor}\n"))
    if room is not None:
        edits.append(("vm/runtime/execute.gamma", "        due = 2 * used\n", f"        due = used + {room}\n"))
    if memory is not None:
        edits += believing(memory)
    if gamma:
        for file in ("vm/x64/emit.gamma", "vm/a64/emit.gamma", "vm/rv64/emit.gamma", "vm/wasm/link.gamma"):
            lines = Path(file).read_text().splitlines(True)
            edits += [(file, line, "") for line in lines if line.endswith("# compact\n")]
    out, mark = Path(out), Path(out, ".altered")
    if mark.is_file():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    mark.write_text("".join(f"{file}: {new!r} for {old!r}\n" for file, old, new in edits)
                    + (f"heap from {heap:x}\n" if heap else ""))
    for part in PARTS:
        shutil.copytree(Path("vm", part), out / "vm" / part)
    for file in Path("vm").glob("*.sh"):
        shutil.copy(file, out / file)
    (out / "spec").symlink_to(Path("spec").resolve())
    (out / "bootstrap").mkdir()
    for file in Path("bootstrap").iterdir():
        if str(file) != SEED:
            (out / file).symlink_to(file.resolve())
    shutil.copy(SEED, out / SEED)
    for file, old, new in edits:
        copy = (out / file).resolve()
        if not copy.is_relative_to(out.resolve()):
            raise ValueError(f"{file} is not in the copy")
        text = copy.read_text()
        if text.count(old) != 1:
            raise ValueError(f"{file} has the text {old!r} {text.count(old)} times")
        copy.write_text(text.replace(old, new))
    if heap:
        moved(out, heap, gamma)
    subprocess.run(["sh", "vm/bootstrap.sh"], cwd=out, check=True, stdout=subprocess.DEVNULL, timeout=600)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("out")
    parser.add_argument("--floor", type=int)
    parser.add_argument("--room", type=int)
    parser.add_argument("--gamma", action="store_true")
    parser.add_argument("--heap", type=lambda x: int(x, 16), metavar="START")
    parser.add_argument("--memory", type=int, metavar="UNITS")
    parser.add_argument("--edit", nargs=3, action="append", default=[], metavar=("FILE", "OLD", "NEW"))
    a = parser.parse_args()
    altered(a.out, [(f, *(x.encode().decode("unicode_escape") for x in edit)) for f, *edit in a.edit],
            a.floor, a.room, a.gamma, a.heap, a.memory)
