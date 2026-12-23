"""Hit each diagnostic limit exactly, then exceed it by one unit."""

from pathlib import Path
from subprocess import run


out = Path("build/vm/account/limits")
start = 2**63 - 1 - 128
heap = 8 * 1024**2


def check(name, code, steps, peak, constants=(), width=1, callee=None):
    rows = [f"kestrel 1 {len(constants)+2} 0 {1 + int(callee is not None)}",
            "nil", "t", *constants, f"fn 1 {width} {len(code)}", *code]
    if callee is not None:
        rows.extend([f"fn 1 {callee} 1", "ret 0"])
    module = ("\n".join(rows) + "\n").encode()
    frame = module + b"x"
    full = run(["build/vm/fast"], input=frame, capture_output=True, timeout=30)
    report = f"fast instructions {steps} peak-bytes {peak}\n".encode()
    if (full.returncode, full.stdout, full.stderr) != (0, b"x", report):
        raise SystemExit(f"Wrong fixed machine result for {name}: {full}")
    p = run([out / "fast"], input=frame, capture_output=True, timeout=30)
    if name.endswith("-over"):
        expected = 3, b"", b""
    else:
        expected = 0, b"x", f"fast instructions {start+steps} peak-bytes {peak}\n".encode()
    if (p.returncode, p.stdout, p.stderr) != expected:
        raise SystemExit(f"Wrong diagnostic result for {name}: {p}")
    print(name, p.returncode)


for extra in (0, 1):
    label = "-over" if extra else "-exact"
    n = 128 + extra
    check("long" + label, ["mov 0 0"]*(n-1) + ["ret 0"], n, 40)
    check("short" + label, ["mov 0 0"]*126 + ["jmp 127"] + ["mov 0 0"]*extra + ["ret 0"],
          n, 40)
    check("call" + label, ["call 0 1 0", "ret 0"], 3, 144+8*extra, callee=11+extra)
    check("tail" + label, ["tail 1 0"], 2, 144+8*extra, callee=14+extra)

    # The first allocation becomes unreachable below the threshold.
    # An early collection could wrongly hide the shortage in the
    # diagnostic. The fixed VM can complete both instructions.
    code = ["subseq 1 -3 -4 -5", "mov 1 -1"]
    for op, row in (("pair", "cons 1 0 0"), ("string", "subseq 1 0 -4 -1")):
        constants = ["str -", "int 0", f"int {heap-40+8*extra}"]
        check(op + label, code + [row, "ret 0"], 4, heap+32+8*extra, constants, 2)

    # At every descent through a car, the cdr comparison must wait.
    depth = 8 + extra
    body = ["mov 1 0", "subseq 2 0 -3 -1"] + ["cons 1 1 0", "cons 2 2 0"]*depth
    body += ["equal 1 1 2", f"brnil 1 {len(body)+3}", "ret 0", "trap"]
    check("equal" + label, body, len(body)-1, 72+32*depth, ["int 0"], 3)
