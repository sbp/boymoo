"""Check the executable headers and compare every byte with its source."""
from pathlib import Path
import re
from struct import Struct


def require(ok, message):
    if not ok:
        raise SystemExit(message)


image = Path("build/vm/fast").read_bytes()
plain = Path("build/vm/account/plain.image").read_bytes()
header = Struct("<16sHHIQQQIHHHHHH")
program = Struct("<IIQQQQQQ")
fields = header.unpack_from(image)
magic, kind, machine, version, entry, offset = fields[:6]
require(magic[:7] == b"\x7fELF\x02\x01\x01" and (kind, machine, version) == (2, 62, 1),
        "Expected an x86-64 executable")
require(offset == header.size and fields[8:11] == (header.size, program.size, 1),
        "Expected exactly one program header")
kind, flags, start, base, _, size, memory, align = program.unpack_from(image, offset)
require((kind, flags, start) == (1, 5, 0), "Expected one readable, executable load segment")
require(size == memory == len(image), "Segment does not cover exactly the image")
require(entry == base + offset + program.size and base % align == 0,
        "Unexpected entry point or segment alignment")

# Read the literal byte list independently of the compiled Light gate.
text = Path("vm/fast/gate.lisp").read_text()
body = re.sub(r";[^\n]*", "", text).split("(body", 1)[1].split("'(", 1)[1].split(")", 1)[0]
gate = bytes(map(int, body.split()))
start = 208
prologue = bytes.fromhex("55 48 89 e5")
require(plain.startswith(prologue, start), "Missing initial Gamma procedure")
end = plain.index(prologue, start+4)
require(0 < len(gate) <= end-start, "Gate does not fit the first procedure")
require(image[:start] == plain[:start], "Unexpected bootstrap change")
require(image[start:start+len(gate)] == gate, "Gate differs from its literal byte list")
require(image[start+len(gate):] == plain[start+len(gate):], "Unexpected change after the gate")
print(len(image), "bytes in one read-execute load segment")
print(len(gate), "bytes at offset", start, "match the gate, all other bytes match Gamma")
