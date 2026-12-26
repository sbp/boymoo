"""Check instruction positions, counts and byte charges in both compiled VMs."""
from pathlib import Path
from struct import Struct
import sys
from subprocess import run


out = Path("build/vm/account/paired")
limit = 30000


def instrument(name, *edits):
    text = (Path("vm") / name).read_text()
    for before, after in edits:
        if text.count(before) != 1:
            raise SystemExit(f"Cannot locate diagnostic site in {name} for {before!r}")
        text = text.replace(before, after)
    (out / Path(name).name).write_text(text)


def prepare():
    # Keep the location on each row of the predecoded instruction list.
    instrument("reference/load.lisp",
               ("(kd-code (kd-reverse body", "(kd-code (- i 1) (kd-reverse body"),
               ("(defun kd-code (backward", "(defun kd-code (index backward"),
               ("(kd-code (cdr backward)", "(kd-code index (cdr backward)"),
               ("(cons i code)", "(cons (cons (+ (* index 65536) pc) i) code)"))
    # The diagnostic timestamp contains both the count and the accumulated log.
    definitions = Path("vm/account/paired.lisp").read_text()
    instrument("reference/execute.lisp",
               ("(defun kd-run ", definitions + "\n(defun kd-run "),
               ("((i (car pc))", "((i (cdar pc))"),
               ("(count (+ steps 1))",
                "(count (kdt-record (caar pc) steps stack-size bytes limit high))"),
               ("        (case op\n",
                f"        (case (if (< {limit} (car count)) :pause op)\n"
                "          (:pause (kdt-output (cdr count) nil))\n"),
               ("(endp stack) (kd-finish ", "(endp stack) (kdt-finish "),
               ("(:trap (kd-finish ", "(:trap (kdt-finish "),
               ("(eq v :refuse) (kd-finish ", "(eq v :refuse) (kdt-finish "),
               ("0 (car input) 0 8388608", "(cons 0 nil) (car input) 0 8388608"))
    instrument("fast/emit.gamma",
               ("    if op >= call\n        return transfer",
                "    e = record(row, f)\n    if op >= call\n        return transfer"))
    # Both diagnostics also record the next position at a pause.
    # After recording that position, compare the new log cursor
    # with the boundary. On equality return two directly to Gamma.
    instrument("account/steps.gamma",
               ("return field(stepcursor)",
                "e = field(stepcursor)\n    e = emit(0x3d)\n"
                f"    e = field(stepbase + {limit+1} * 48)\n"
                "    return emit(0x7506b802000000c3)"))
    # Flush on refusal too. The diagnostic log is the only output in that case.
    instrument("runtime/execute.gamma",
               ("proc report status", "proc report status\n    if status == 1\n"
                "        done = endsteps(empty)\n    end"))
    instrument("fast/run.gamma",
               ("    while row\n",
                "    while row\n        if row == 2\n"
                "            done = endsteps(empty)\n            stop 0\n        end\n"),
               ("done = input(source, sourcetop)", "done = input(source, sourcetop)\n    done = beginsteps(0)"),
               ("done = output(answer)", "done = endsteps(answer)"))


def compare(name, module, data, result, steps, peak):
    from .marks import spans

    def require(ok, reason):
        if not ok:
            raise SystemExit(f"{name} at instruction {index}: {reason}")

    index = 0
    frame = module + data
    fast = run([out / "fast"], input=frame, capture_output=True, timeout=60)
    light = run([out / "light"], input=frame, capture_output=True, timeout=60, check=True)
    code = int(result is None)
    a, b = Struct("<6Q"), Struct("<5I")
    paused = steps > limit
    entries = limit+1 if paused else steps
    first = a.size*entries
    last = b.size*entries
    if paused:
        require(fast.returncode == 0 and not fast.stderr, "expected a pause")
        require((len(fast.stdout), len(light.stdout)) == (first, last), "wrong log sizes")
    else:
        require(fast.returncode == code, "wrong fast exit status")
        require(fast.stderr == f"fast instructions {steps} peak-bytes {peak}\n".encode(),
                "wrong final fast counters")
        require(fast.stdout[first:] == (result or b""), "wrong fast result")
        require(light.stdout[last:] == f"{code} {steps} {peak}\n".encode() + (result or b""),
                "wrong reference result or counters")
    lines = iter(module.splitlines())
    _, _, constants, packages, functions = next(lines).split()
    for _ in range(int(constants) + int(packages)):
        next(lines)
    widths, charges, debts = [], [], []
    for _ in range(int(functions)):
        _, _, width, count = next(lines).split()
        widths.append(8*int(width))
        costs = spans([next(lines).split() for _ in range(int(count))])
        charges.append(costs)
        # At a mark the preceding block is fully paid off. Elsewhere
        # the debt includes this instruction up to the next mark.
        debt = [0]*int(count)
        for start, span in costs.items():
            for offset in range(1, span):
                debt[start+offset] = span-offset
        debts.append(debt)
    paid = 0
    successor = None
    for index in range(entries):
        packed, ticks, saved, base, heap, quota_fast = a.unpack_from(fast.stdout, a.size*index)
        location, stack, occupied, quota, high = b.unpack_from(light.stdout, b.size*index)
        fn, pc = divmod(location, 65536)
        require(packed == (fn*40 << 16 | pc), "different instructions")
        height = base - 0xd0000000 + widths[fn]
        require(height == stack, "different stack charges")
        require((heap, quota_fast) == (occupied, quota), "different heap charge or quota")
        # A peak can be pending while the occupancy is nondecreasing.
        require(max(saved, height + heap) == high, "different prefix peaks")
        cost = charges[fn].get(pc, 0)
        require(paid == index + debts[fn][pc], "incorrect prefix debt")
        if not cost:
            require(location == successor, "entered the middle of a block")
        paid += cost
        successor = location + 1
        require(ticks == paid, "wrong block charge")
    if paused:
        debt = ticks - cost - limit
        print(name, limit, high, "debt", debt)
        return limit, debt
    require(paid == steps, "incomplete last block")
    print(name, steps, peak)
    return steps, 0


def examples():
    # Compile both Core examples afresh and compare their text with
    # the modules used in the resource proofs.
    src = Path("vm/resource")

    def build(name):
        program = (src / (name + ".core")).read_bytes()
        p = run(["sh", "vm/compile.sh", "--core"], input=program,
                capture_output=True, check=True, timeout=60)
        if p.stdout != (src / (name + ".vm")).read_bytes():
            raise SystemExit(f"Unexpected compiler output for {name}")
        return p.stdout

    reverse = build("reverse")
    for n in (0, 1, 7, 8, 9, 257, 4096):
        data = (bytes(range(256))*16)[:n]
        compare(f"reverse-{n}", reverse, data, data[::-1], 7+6*n, 104+32*n+16*((n+7)//8))
    floor = 8388608
    data = b"\0ABC\xffDE"
    compare("cycle", build("cycle"), data, data.ljust(floor-8, b"\0"), 40, 4*floor+48)
    b = floor//2
    for length in (b-16, b-8):
        data = bytes(length)
        peak = 24 + (length+8)*(3 if length == b-16 else 2)
        compare(f"threshold-{length}", (src/"threshold.vm").read_bytes(),
                data, data, 3, peak)
    compare("roots", (src/"roots.vm").read_bytes(), b"q"*(b-8), bytes(b-8), 11, 72+5*b)
    data = bytes(range(256))*4
    compare("mixed", Path("vm/account/trace.vm").read_bytes(), data, data, 6161, 25199888+176)
    data = (bytes(range(256))*32768)[:-24]
    compare("twice", Path("vm/account/twice.vm").read_bytes(), data, data, 4, 2*floor+32)


if __name__ == "__main__":
    prepare()
