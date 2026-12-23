"""Check independently tokenized Core inputs against the compiled document predicate."""

from pathlib import Path
import re
import struct
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MAGIC, for_host  # noqa: E402
from programs import programs  # noqa: E402


src = Path("vm/proofs/reader")
out = Path("build/vm/reader")
program = out / "witness.native"
translator = Path("build/light-to-native/light-to-core.native")

plain = r"[-+*/<=>!?$%&_^~.@a-zA-Z0-9]+"
part = rf"(?:\|(?:\\.|[^\\|])*\||{plain})"
symbols = re.compile(rf"({part})::({part})", re.S)
tokens = re.compile(rf'[()]|;[^\n]*|#\\.|#C\([^)]+\)|"(?:\\.|[^"\\])*"|{part}(?:::{part})?|\S', re.S)


def decode(s):
    if s[0] in '"|':
        return re.sub(r"\\(.)", r"\1", s[1:-1], flags=re.S)
    return s


def prefix(s):
    if re.fullmatch(plain, s) and s == s.upper():
        return s + "::"
    return "|" + s.replace("\\", "\\\\").replace("|", "\\|") + "|::"


def witness(data):
    """Emit the resolved spelling of each leaf and absolute end of each node."""
    packages = {}
    home, imports = "", {}
    stack = []
    output = bytearray()
    for match in tokens.finditer(data.decode("latin1")):
        x = match[0]
        if x.startswith(";"):
            continue
        if x == "(":
            stack.append([])
            output.append(0)
            continue
        if x == ")":
            output.extend(struct.pack("<BI", 1, match.end()))
            item = stack.pop()
            if stack:
                stack[-1].append(item)
                continue
            head = item[0].removeprefix("ACL2::")
            if head == "defpkg":
                names = item[2][1]
                if names == "COMMON-LISP::NIL":
                    names = []
                packages[decode(item[1])] = {symbols.fullmatch(a)[2]: a for a in names}
            elif head == "in-package":
                current = decode(item[1])
                home, imports = prefix(current), packages[current]
            continue
        if (home and (len(stack) > 1 or stack[0]) and x[0] not in '"#' and x != "."
                and not symbols.fullmatch(x) and not re.fullmatch(r"-?\d+(?:/\d+)?", x)):
            x = imports.get(x, home + x)
        stack[-1].append(x)
        output.extend(struct.pack("<BII", 2, match.end(), len(x)))
        output.extend(x.encode("latin1"))
    if stack:
        raise ValueError("Unclosed list in the source")
    return output


def test(name, data, corrupt=None):
    proof = witness(data)
    if corrupt == "offset":
        proof[-1] ^= 1
    elif corrupt == "import":
        i = proof.rindex(b"COMMON-LISP::CAR")
        proof[i] ^= 1
    request = struct.pack("<I", len(data)) + data + proof
    actual = sp.check_output([program], input=request, timeout=60)
    if actual != (b"syntax" if corrupt else b"ok"):
        raise ValueError(f"{name} returned {actual[:120]!r}")
    print(name, "rejected" if corrupt else "accepted",
          len(data), "source bytes,", len(proof), "witness bytes", flush=True)


def build():
    code = (out / "reader.statements").read_bytes() + b"\n" + (src / "witness.core").read_bytes()
    exe = sp.check_output(["build/compiler/compiler-2"], input=for_host(code), timeout=90)
    if not exe.startswith(MAGIC):
        raise ValueError(exe[:180])
    program.write_bytes(exe)
    program.chmod(0o700)


def translate(paths):
    data = b"".join(p.read_bytes() + b"\n" for p in paths)
    core = sp.check_output([translator], input=data, timeout=30)
    if core.startswith(b"!"):
        raise ValueError(core[:180])
    return core


def main():
    build()
    test("empty", b"")
    test("trailing-comment", b"; text with no newline")
    test("wrong-offset", b"(defmacro ACL2::X COMMON-LISP::NIL COMMON-LISP::NIL)", "offset")
    startup = Path("spec/ground.txt").read_bytes() + Path("bootstrap/startup-library.lisp").read_bytes()
    startup += b"\n"
    test("startup", startup)
    example = startup + b'(in-package "ACL2")\n(defun MAIN (X) (CAR (CONS X X)))\n'
    test("import", example)
    test("wrong-import", example, "import")
    octets = bytes(range(256))
    string = octets.replace(b"\\", b"\\\\").replace(b'"', b'\\"')
    barred = octets.replace(b"\\", b"\\\\").replace(b"|", b"\\|")
    chars = b" ".join(b"#\\" + bytes([byte]) for byte in octets)
    test("octets", startup + b'(in-package "ACL2")\n(defun |' + barred +
         b'| (X) (IF X (QUOTE "' + string + b'") (QUOTE (' + chars + b'))))\n')
    compiler = translate([Path("vm/compiler") / (name + ".lisp")
                          for name in ("reader", "data", "lower", "module")])
    test("compiler", startup + compiler)
    selected = set(sys.argv[1:])
    paths = programs(".core")
    if not selected <= {path.stem for path in paths}:
        raise ValueError("Name programs of vm/test-compiler.py")
    for path in paths:
        if not selected or path.stem in selected:
            test(path.stem, startup + path.read_bytes())


if __name__ == "__main__":
    main()
