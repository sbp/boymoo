"""Inspect signed macOS images, or with --model run small AArch64 programs in the theory.

The inspection builds an image of each module of vm/test-compiler.py and
reads it with llvm-objdump, without running it. The other part submits
the small examples in model_examples to the compiled machine theory.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import struct
from subprocess import check_output
import sys

sys.path.insert(0, "vm/tools")
from host import KIT, executable  # noqa: E402
from programs import programs  # noqa: E402


out = Path("build/vm")
folder = out / "macos"
tools = out / "a64-tools"


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


def signature(path):
    report = check_output(["llvm-objdump", "--macho", "--private-headers", path], text=True)
    for field in ("ARM64", "EXECUTE", "PIE", "LC_MAIN", "entryoff 4096", "LC_CODE_SIGNATURE"):
        require(field in report, f"{path} lacks {field}")
    image = path.read_bytes()
    sig, size = struct.unpack_from("<II", image, 360)
    require(sig % 16384 == 0 and sig + size == len(image), f"{path} signature range")
    magic, blob_size, count, kind, offset = struct.unpack_from(">5I", image, sig)
    require((magic, count, kind, offset) == (0xfade0cc0, 1, 0, 20) and blob_size <= size,
            f"{path} signature header")
    cd = sig + offset
    magic, length, version, flags, hashes, name, extra, pages, limit, style = \
        struct.unpack_from(">10I", image, cd)
    require((magic, length + offset, version, flags, name, extra, pages * 4096, limit, style)
            == (0xfade0c02, blob_size, 0x20400, 0x20002, 88, 0, sig, sig, 0x2002000c)
            and hashes + 32 * pages == length, f"{path} code directory")
    for page in range(pages):
        at = cd + hashes + page * 32
        digest = sha256(image[page * 4096:(page + 1) * 4096]).digest()
        require(image[at:at + 32] == digest, f"{path} signature mismatch on page {page}")
    return image[4096:sig], pages


def replaced(runtime):
    """The Gamma runtime with the routines that vm/a64/emit.gamma writes over its procedures."""
    code, prologue = bytearray(runtime), struct.pack("<I", 0xd10283ff)
    starts = [i for i in range(0, len(code), 4) if code[i:i + 4] == prologue]
    ends, inside = starts[1:] + [len(code)], False
    for line in Path("vm/a64/emit.gamma").read_text().splitlines():
        routine = re.search(r'overwrite\((-?\d+), "(\w+)"\)', line)
        link = re.search(r"link\(at \+ (\d+), procedure\((-?\d+)\)(?: \+ (\d+))?\)", line)
        if routine:
            inside, at, digits = True, starts[int(routine[1])], bytes.fromhex(routine[2])
            room = ends[int(routine[1])] - at
            require(len(digits) <= room, "a routine is too long")
            code[at:at + room] = digits.ljust(room, b"\0")
        elif "write(at," in line:
            inside = False
        elif link and inside:
            site, to = at + int(link[1]), starts[int(link[2])] + int(link[3] or 0)
            branch = struct.unpack_from("<I", code, site)[0]
            struct.pack_into("<I", code, site, branch | ((to - site) >> 2) & 0x3ffffff)
    return bytes(code)


def check_images():
    """Build a macOS image of each module of vm/test-compiler.py and inspect it."""
    modules = programs(".vm")
    folder.mkdir(parents=True, exist_ok=True)
    total = 0
    for module in modules:
        path = folder / module.stem
        executable("macos", module, path)
        runtime = replaced(signature(KIT / "runtime.macos")[0])
        require(path.stat().st_mode & 0o111, f"{path} lacks execute permission")
        code, pages = signature(path)
        # Compare with the Gamma executable and its routines up to the exact
        # gate instruction and after it. The new direct branch must reach
        # the end of that text.
        gate = struct.unpack_from("<I", code, 252)[0]
        require(code[:252] == runtime[:252] and code[256:len(runtime)] == runtime[256:]
                and gate == 0x14000000 + (len(runtime) - 252) // 4, f"{module.stem} runtime")
        total += pages
    print(f"{len(modules)} Mach-O images verified, {total} signed pages.")


def model_examples():
    # The first example exercises normal calls, tail calls and the collector
    # interface. The second reports refusal with a charged branch and trap.
    refusal = tools / "refusal.vm"
    refusal.write_text("kestrel 1 2 0 1\nnil\nt\nfn 1 1 3\nbrnil -1 2\nret 0\ntrap\n")
    for arch in ("a64", "macos"):
        for module, data, result, status, steps, peak in (
                (Path("vm/resource/reverse.vm"), b"abcdefghi", b"ihgfedcba", 0, 61, 424),
                (refusal, b"", b"", 1, 2, 32)):
            path = tools / (module.stem + "." + arch)
            executable(arch, module, path)
            image = path.read_bytes()
            stats = f"{arch} instructions {steps} peak-bytes {peak}\n".encode()
            expected = b"EXIT\0" + struct.pack("<BQ", status, len(result)) + result + stats
            for base in ((0, 0x120004000) if arch == "macos" else (0,)):
                frame = struct.pack("<QQQ", 500000, base, len(image)) + image + data
                record = check_output([tools / "model"], input=frame, timeout=60)
                used, pc = struct.unpack_from("<QQ", record)
                require(record[16:] == expected, f"{arch} at {pc:x} gave {record[16:]!r}")
                print(f"{arch} {module.stem} base {base:x} ok, {used} A64 steps")


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--model", action="store_true", help="run the small examples in the theory instead")
args = parser.parse_args()
if args.model:
    model_examples()
else:
    check_images()
