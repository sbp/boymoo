"""Inspect modules with the compiled WebAssembly theory and run small fixtures."""
from pathlib import Path
from struct import pack
from subprocess import run
from sys import argv

model = Path("build/vm/wasm/model")
examples = Path("build/vm/fast-tests/wasm")


def name(s):
    return pack("<I", len(s)) + s


# The decoder returns a length-prefixed list of imports and exports after O.
imports = b"".join(b"\0" + name(b"wasi_snapshot_preview1") + name(f)
                   for f in (b"fd_write", b"proc_exit", b"fd_read"))
exports = b"\2" + name(b"memory") + b"\0" + name(b"_start")
interface = b"O" + pack("<I", 3) + imports + pack("<I", 2) + exports


def validate(path):
    image = path.read_bytes()
    check = run([model / "validate"], input=image, capture_output=True,
                timeout=60, check=True)
    if check.stdout != interface or check.stderr:
        raise SystemExit(f"{path} failed validation or has unexpected imports or exports")
    return image


def example(label, data, result, steps, peak):
    location = model if label == "reverse" else examples
    image = validate(location / (label + ".wasm"))
    request = pack("<III", len(image), len(data), 1_000_000) + image + data
    response = run([model / "simulate"], input=request, capture_output=True,
                   timeout=120, check=True)
    status = int(result is None)
    stdout = result or b""
    stderr = f"wasm instructions {steps} peak-bytes {peak}\n".encode()
    expected = pack("<BIII", 0, status, len(stdout), len(stderr)) + stdout + stderr
    if response.stdout != expected or response.stderr:
        raise SystemExit(f"{label} failed in the ISA model with response {response.stdout!r}")
    print(label, "model ok", steps, peak)


example("reverse", b"abcdefghi", b"ihgfedcba", 61, 424)
example("permutation", b"B", b"B", 11, 72)
example("empty-frames", b"X", b"Y", 4, 56)
example("many-args", b"m", b"m", 772, 2632)
example("sequences", b"\0ZY", b"\0ZY\0\0", 5, 232)
example("symbols", b"A\0B", b"A\0B", 17, 144)
example("hidden-home", b"H", None, 3, 616)
example("refusal", b"X", None, 13, 56)
example("return-cons", b"x", None, 2, 56)

# The optional argument supplies files for static inspection only.
if len(argv) == 2:
    files = sorted(Path(argv[1]).glob("*.wasm"))
    if not files:
        raise SystemExit(f"no WebAssembly files in {argv[1]}")
    for path in files:
        validate(path)
    print(len(files), "files validated")
