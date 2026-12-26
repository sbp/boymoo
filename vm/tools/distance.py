"""Test both ends of a pair field at the limit of its reach.

Two consecutive pairs refer in one field or both to an object at 4 GiB.
The input length tells which fields and the tag of the object. The first
pair is as far from it as a pair of one word can be. The next needs
three words. The strings that fill the gaps have only their headers
written. The first collection brings all the objects below 4 GiB.
At the second, the wide pair fits in one word.
"""

from pathlib import Path
import subprocess

from altered import altered
from host import RUNNERS


MODULE = """kestrel 1 4 0 1
nil
t
int 1
str 6f6b
fn 1 10 10
cons 1 {a} {b}
cons 2 {a} {b}
cons 3 1 2
equal 4 1 2
car 5 1
cdr 6 1
car 7 2
cdr 8 2
nth 9 -3 3
ret -4
"""

# The first string leaves the cursor on the line. The second leaves it at
# the first pair. Charge only the object that the program receives.
PREPARE = """    if ceiling < 0x140000000
        stop 77
    end
    tag = size(word(frame)) & 7
    side = size(word(frame)) >> 3
    done = string(pairline - free - 8)
    if tag == 0
        v = string(0)
    else
        if tag == 2
            v = pair(-1, 0)
        else
            v = pair(8, 0)
        end
    end
    store frame, v
    charge = 8 + 8 * (tag != 0)
    first = pairline + 0x40000000 - 520
    done = string(first - free - 8)
    threshold = free + quota - charge
"""

# A half holds four times the difference of the tagged references plus
# 2052, or the integer 1 encoded as 3. The second pair holds full values.
# The first collection moves the wide pair within reach, saving two
# words at the next collection.
CHECK = """    h = 0xfffffffc - 4 * tag
    a = v
    b = v
    if side == 1
        a = 3
        h = 3 | (h << 32)
    else
        if side == 2
            b = 3
            h = h | (3 << 32)
        else
            h = h | (h << 32)
        end
    end
    if (word(frame + 8) != first + 6) | (word(first) != h)
        stop 11
    end
    if (word(frame + 16) != first + 10) | (word(first + 8) != widepair)
        stop 12
    end
    if (word(first + 16) != a) | (word(first + 24) != b) | (free != first + 40)
        stop 13
    end
    if word(frame + 32) != 8
        stop 14
    end
    if (word(frame + 40) != a) | (word(frame + 48) != b)
        stop 15
    end
    if (word(frame + 56) != a) | (word(frame + 64) != b) | (word(frame + 72) != a)
        stop 15
    end
    extra = 16
    while extra >= 0
        done = compact(frame + 80)
        if (done != charge + 48) | (free != heap + 24 + extra + 8 + 16 * (tag == 2))
            stop 16
        end
        v = heap + 2 * (tag != 0)
        first = heap + 8 + 16 * (tag == 2) + 2
        x = free - 6
        if (word(frame) != v) | (word(frame + 24) != x)
            stop 17
        end
        if (word(frame + 8) != first) | (word(frame + 16) != first + 8)
            stop 17
        end
        if (head(x) != first) | (tail(x) != first + 8)
            stop 18
        end
        if side != 1
            a = v
        end
        if side != 2
            b = v
        end
        if (head(head(x)) != a) | (tail(head(x)) != b)
            stop 18
        end
        if (head(tail(x)) != a) | (tail(tail(x)) != b)
            stop 18
        end
        extra = extra - 16
    end
"""


STAGES = {
    11: "the last pair that fits",
    12: "the first pair that needs three words",
    13: "the fields of the wide pair and the free offset",
    14: "structural equality across the two forms",
    15: "the projections and the list lookup",
    16: "the charge and the widths after collection",
    17: "the offsets and tags of the relocated roots",
    18: "the links between relocated objects",
}


def check(out, target):
    """Try both fields together and each alone, with all three tags."""
    main = "vm/runtime/main.gamma"
    start, finish = "    row = gate(text)\n    while row", "    if kind(answer) != 6"
    out = Path(out).resolve()
    edits = [(main, start, PREPARE + start), (main, finish, CHECK + finish)]
    # A heap of 4 GiB ends at arena offset 5 GiB. Ask for the smallest
    # mapping that covers it, 389 units of 16 MiB.
    root = altered(out / "distance", edits, memory=389)
    module, program = root / "distance.vm", root / "distance"
    for side, (a, b) in enumerate(((0, 0), (-3, 0), (0, -3))):
        module.write_text(MODULE.format(a=a, b=b))
        subprocess.run(["sh", "vm/build.sh", target, module, program], cwd=root, check=True, timeout=300)
        for tag in (0, 2, 6):
            data = bytes(8 * side + tag)
            result = subprocess.run([*RUNNERS[target], program], input=data, capture_output=True, timeout=90)
            if result.returncode == 77:
                raise SystemExit(f"{target} needs a heap of 4 GiB to test the distance limit. "
                                 "The start-up code did not obtain it.")
            peak = 152 if tag == 0 else 160
            expected = f"{target} instructions 10 peak-bytes {peak}\n".encode()
            if (result.returncode, result.stdout, result.stderr) != (0, b"ok", expected):
                stage = STAGES.get(result.returncode, "execution")
                fields = ("both fields", "the CDR", "the CAR")[side]
                raise SystemExit(f"{target} failed at {stage} with tag {tag} in {fields}. "
                                 f"Got status {result.returncode}, output {result.stdout!r} and report {result.stderr!r}. "
                                 f"Expected status 0, output b'ok' and report {expected!r}.")
    print(f"{target}: both sides of the distance limit and two collections agree for each field and tag.")
