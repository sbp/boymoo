"""Specialize the Kestrel instruction loop to a well-formed module."""
import sys

operations = set("""numberp neg recip car cdr charcode characterp codechar
    complexp consp denominator imagpart integerp numerator imports witness
    rationalp realpart stringp symbolname symbolpackage symbolp length zp
    badatom mul add lt complex coerce cons equal intern ash xor char nth subseq
    append join stringlt""".split())
numeric = set("mul add neg recip complex ash xor".split())
allocating = set("cons coerce intern witness subseq append join".split())
partial = set("imports witness symbolpackage intern trap".split())
transfer = set("jmp brnil ret trap call tail".split())


def row():
    return input().split()


def need(test):
    if not test:
        raise ValueError("invalid module")


def blob(s):
    return b"" if s == "-" else bytes.fromhex(s)


def quoted(s):
    return '"' + "".join("\\x%02x" % c for c in s) + '"'


def literal(i, kind, *args):
    if kind in ("int", "char", "nil", "t"):
        if kind == "int":
            n = int(args[0])
            if not -(2**62) <= n < 2**62:
                return f'DECIMAL,0,0,"{n}"', f"K[{i}]"
            value = (2 * n + 1) % (2**64)
        elif kind == "char":
            value = 8 * int(args[0]) + 4
        else:
            value = 8 if kind == "t" else 0
        return f"VALUE,{value}UL,0,0", f"{value}UL"
    if kind in ("sym", "str"):
        s = blob(args[0])
        t = blob(args[1]) if kind == "sym" else b""
        spec = f"{kind.upper()},{len(s)},{len(t)},{quoted(s+t)}"
    else:
        x, y = map(int, args)
        need(0 <= x < i and 0 <= y < i)
        tag = {"cons": "CONS", "frac": "FRAC", "complex": "CPLX"}[kind]
        spec = f"{tag},{x},{y},0"
    return spec, f"K[{i}]"


def instruction():
    op, *args = row()
    return (op, *map(int, args))


def read_image():
    name, version, *sizes = row()
    need(name == "kestrel" and version == "1")
    nc, np, nf = map(int, sizes)
    constants = [literal(i, *row()) for i in range(nc)]
    packages, functions = [], []
    for _ in range(np):
        tag, name, hidden, imports = row()
        s = blob(name)
        need(tag == "pkg" and 0 <= int(imports) < nc)
        packages.append(f"{int(hidden)},{len(s)},{int(imports)},{quoted(s)}")
    for _ in range(nf):
        tag, *sizes = row()
        arity, regs, n = map(int, sizes)
        need(tag == "fn" and 0 <= arity <= regs < 2**27 - 2 and n > 0)
        functions.append((arity, regs, [instruction() for _ in range(n)]))
    need(functions[0][0] == 1)
    return constants, packages, functions


def groups():
    """Only edges inside a strongly connected component can recur.
    A component is one C function. Its internal calls save explicit
    continuations, bounding host call depth by the number of components.
    """
    edges = [set() for _ in functions]
    back = [set() for _ in functions]
    for i, (_, _, code) in enumerate(functions):
        for op, *args in code:
            if op in ("tail", "call"):
                j = args[int(op == "call")]
                need(0 <= j < len(functions))
                edges[i].add(j)
                back[j].add(i)

    def visit(i, graph, order):
        if i not in seen:
            seen.add(i)
            for j in graph[i]:
                visit(j, graph, order)
            order.append(i)

    seen, order = set(), []
    for i in range(len(edges)):
        visit(i, edges, order)
    seen.clear()
    result = {}
    for i in reversed(order):
        if i not in seen:
            result[i] = []
            visit(i, back, result[i])
    return result


def emit_function(i):
    arity, n, code = functions[i]

    def source(x):
        need(-len(constants) <= x < n)
        return constants[-1-x][1] if x < 0 else f"r[{x}]"

    def label(pc):
        need(0 <= pc < len(code))
        return f"L{i}_{pc}"

    def store(d):
        need(0 <= d < n)
        return f"r[{d}]"

    print(f"F{i}: ;")
    if n > arity:
        print(f"memset(r+{arity}, 0, {8*(n-arity)});")
    # Count maximal straight-line blocks. A refusal must end its block.
    cuts = {0, len(code)}
    for pc, (op, *args) in enumerate(code):
        if op in transfer or op in partial:
            cuts.add(pc + 1)
        if op in ("brnil", "jmp"):
            cuts.add(args[-1])
    cuts = sorted(cuts)
    spans = {j: k-j for j, k in zip(cuts, cuts[1:])}
    for pc, (op, *args) in enumerate(code):
        if pc in spans:
            print(f"{label(pc)}: advance({spans[pc]});")
        if op in partial or op == "ret":
            print(f"sample(r+{n});")
        if op == "ret":
            print(f"result = {source(args[0])}; goto done;")
        elif op == "trap":
            print("fail(1);")
        elif op == "jmp":
            print(f"goto {label(args[0])};")
        elif op == "brnil":
            print(f"if ({source(args[0])} == NIL) goto {label(args[1])};")
        elif op == "mov":
            print(f"{store(args[0])} = {source(args[1])};")
        elif op in ("tail", "call"):
            tail = op == "tail"
            if not tail:
                dest = store(args.pop(0))
            j, *xs = args
            count, regs, _ = functions[j]
            need(len(xs) == count)
            local = group[i] == group[j]
            offset = 0 if tail else n + 2
            print("{")
            if regs + offset > n:
                print(f"if (unlikely((V)r + {8*(regs+offset)}UL > (V)(stack+STACK))) fail(3);")
            elif n > regs:
                print(f"sample(r+{n});")
            for k, x in enumerate(xs):
                print(f"V x{k} = {source(x)};")
            for k in range(count):
                print(f"r[{k+offset}] = x{k};")
            if not tail:
                cont = f"C{i}_{pc}"
                link = f"(V)&&{cont}" if local else "0"
                print(f"r[{n}] = {link}; r[{n+1}] = 0;")
            if local:
                print(f"r += {offset}; goto F{j};")
                if not tail:
                    print(f"{cont}: r -= {offset}; {dest} = result;")
            else:
                call = f"G{group[j]}(r+{offset}, {j})"
                if tail:
                    print(f"result = {call}; goto done;")
                else:
                    print(f"{dest} = {call};")
            print("}")
        else:
            need(op in operations)
            dest = store(args[0])
            operands = ", ".join(map(source, args[1:]))
            print(f"{dest} = op_{op}({operands});")
            if op in numeric:
                print(f"if (unlikely(!({dest} & 1))) check(r+{n});")
            elif op in allocating:
                print(f"check(r+{n});")
    need(code[-1][0] in ("ret", "trap", "tail", "jmp"))


if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
constants, packages, functions = read_image()
sys.setrecursionlimit(max(1000, len(functions) + 10))
components = groups()
group = {i: k for k, ids in components.items() for i in ids}
print(f"#define ENTRY_REGS {functions[0][1]}")
print('#include "fast.c"')
print("static void load_image(void) {")
print("static const Field cs[] = {")
for spec, _ in constants:
    print("{" + spec + "},")
print("}, ps[] = {")
for spec in packages:
    print("{" + spec + "},")
print("{0}};")
print(f"install({len(constants)}, cs, {len(packages)}, ps); }}")
for k, ids in components.items():
    print(f"SCOPE V G{k}(V *, int);")
for k, ids in components.items():
    print(f"SCOPE V G{k}(V *start, int id) {{")
    print("V *r = start, result; switch (id) {")
    for i in ids:
        print(f"case {i}: goto F{i};")
    print("default: fail(2); }")
    for i in ids:
        emit_function(i)
    print("done:")
    if any(op == "call" and group[xs[1]] == k
           for i in ids for op, *xs in functions[i][2]):
        print("if (r != start) goto *(void *)r[-2];")
    print("return result; }")
print(f"static V run(V *r) {{ return G{group[0]}(r, 0); }}")
