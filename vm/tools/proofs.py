"""Measure the proof tables from the repository root after the book checks.

Run with --check to compare every row against PROOF-SIZES.md. This counts
source files and generated certificates. Each book's own script runs
the compiled checker.
"""

import argparse
from pathlib import Path
import subprocess


root = Path("vm")
out = Path("build/vm")
compiler, resources = [], []


def sources(base, names):
    return [base / f"{name}.{ext}" for name in names.split()
            for ext in ("statements", "structured")]


def row(table, label, files, certificate):
    certs = sorted(out.glob(certificate + ".proofs")) if certificate else []
    if not files or (certificate and not certs):
        raise SystemExit(f"Run the check for {label} before measuring its size.")
    table.append((label, files, certs))


def book(table, label, package, names, certificate):
    row(table, label, sources(root / package, names), certificate)


def main_book(table, name, label):
    row(table, label, sources(out / "check", name), "check/" + name)


def reference(label, directory, certificate):
    files = [path for ext in ("statements", "structured")
             for path in sorted((root / directory).glob("*." + ext))]
    row(resources, label, files, certificate)


main_book(compiler, "compiler", "Main compiler book")
book(compiler, "Directory refinement", "lowering/index", "actual id", "lowering/index/directory")
book(compiler, "Nested lambda bodies and operand resolution",
     "proofs/nested", "chain physical", "proofs/nested/chain")
for title, path in [
        ("Frame width", "lowering/shape/frame"),
        ("Call dispatch", "lowering/shape/dispatch"),
        ("Function scheduling", "lowering/schedule/schedule"),
        ("Scheduling through term and argument recursion", "lowering/context/context"),
        ("Function numbering at image construction", "lowering/image/image"),
        ("Compiler register write bounds", "lowering/writes/writes")]:
    row(compiler, title, sources(root, path), path)
book(compiler, "Progress of the function scheduler", "lowering/progress",
     "progress", "lowering/progress/progress-audit")
book(compiler, "Reference execution of numeric addresses",
     "reference/absolute", "stream", "reference-absolute/stream")
book(compiler, "Single stream for nested applications",
     "reference/absolute", "flat", "reference-flat/flat")
book(compiler, "Expressions with lambdas in arbitrary positions",
     "reference/absolute", "tree", "reference-tree/tree")
book(compiler, "Numeric operand and argument bounds",
     "reference/absolute", "slots", "reference-slots/slots")
for title, name in [
        ("Stack execution of the single stream", "numeric"),
        ("Finite call graph construction", "graph"),
        ("Independence of the call list", "unique")]:
    book(compiler, title, "transfers", name, "transfers/" + name)

main_book(resources, "resources", "Main resource book")
book(resources, "Allocation identity, roots and sweep", "resource", "rename roots sweep", "rename/book")
book(resources, "Reversal histories, allocation sites and length",
     "resource", "history sites length", "check/history")
book(resources, "Repeated collection", "resource", "cycle", "cycle/book")
for title, name in [
        ("Fast instruction accounting", "blocks"),
        ("Partial block accounting", "prefix"),
        ("Instruction flow", "flow"),
        ("Early compaction", "early"),
        ("Block counts for a compiled expression", "branch"),
        ("Reversal block counting", "reversal"),
        ("Incremental collector", "cursor"),
        ("Sparse peak sampling", "sparse"),
        ("The account from the registers", "quota"),
        ("Packed and wide pairs", "pairs"),
        ("Space for each move of an object", "space"),
        ("Two collections with sharing", "twice")]:
    book(resources, title, "account", name, "account/" + name)
book(resources, "New places and the references to them", "account", "address", "account/address")
book(resources, "Collector tables and distances", "account", "distance tables", "account/distance")

book(resources, "Stack execution and every block prefix",
     "transfers", "price", "transfers/price")
book(resources, "Reversal freshness and combined accounting", "resource", "fresh valid", "check/physical")
row(resources, "Reversal translation and sparse sampling including source and listing",
    sources(root / "resource", "width actual") + [out / "check/input.statements"], "check/translation")
reference("Reference collector, registers and jumps", "reference", "reference-proofs/*")
reference("Reference equality", "reference/equality", "reference-equality/equality")
book(resources, "Joint counter proof", "resource", "counters queue reconcile", "counters/joint")
book(resources, "Joint example with two collections", "resource", "twice", "counters/twice/joint")


integrated = []
combined = out / "reader" / "complete"
for label, folder, name, library in [
        ("Event reader", "reader/source", "reader", "reader/source/kernel"),
        ("Reader, pool and lowering", "reader", "context", "reader/kernel"),
        ("Scheduling and module delivery", "", "context", "reader/kernel"),
        ("Execution of serialized code and constants", "", "full", "reader/kernel"),
        ("Translator within limits, derived maps and refusal", "", "integrated", "wide")]:
    base = combined / folder
    integrated.append((label, sources(base, name),
                       [base / (name + ".proofs"), combined / (library + ".proofs")]))
for folder, label in [
        ("scope", "Source checks, resolved entry and imports"),
        ("text", "Source forms, emitted bytes and frame safety"),
        ("direct", "Core to direct IR execution and finite replay")]:
    base = out / "reader" / folder
    integrated.append((label, sources(base, "integrated"),
                       [base / "integrated.proofs", base / "wide.proofs"]))
first, used = out / "reader" / "direct", out / "reader" / "used"
integrated.append(("The compiler's check and the theorem about the compiler",
                   [used / "integrated.statements", first / "integrated.structured", used / "new.structured"],
                   [used / "integrated.proofs", used / "library.proofs"]))
pilot = out / "a64-pilot"
integrated.append(("AArch64 CPU steps", sources(pilot, "pilot"),
                   [pilot / "pilot.proofs", pilot / "kernel.proofs"]))


def measure(paths, tool):
    for path in paths:
        if not path.is_file() or path.stat().st_size == 0:
            raise SystemExit(f"Missing or empty file {path}. Run the book checks first.")
    data = subprocess.check_output(["python3", "-B", root / "tools" / tool, *paths], text=True)
    records = [line.split(maxsplit=1) for line in data.splitlines()]
    result = {Path(path): int(count) for count, path in records[:-1]}
    if set(paths) != result.keys() or records[-1] != [str(sum(result.values())), "total"]:
        raise SystemExit("The size report did not cover exactly the requested files.")
    return result


def display(title, table, sizes):
    lines = [f"| {title} proofs | Source | Certificate |", "|---|---:|---:|"]
    for name, src, cert in table:
        n = sum(sizes[path] for path in src)
        m = f"{sum(sizes[path] for path in cert):,}" if cert else "—"
        lines.append(f"| {name} | {n:,} | {m} |")
    return "\n".join(lines)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="compare sizes with PROOF-SIZES.md")
options = parser.parse_args()
paths = sorted({f for _, src, cert in compiler + resources + integrated for f in src + cert})
sizes = measure(paths, "size.py")
tables = display("Compiler", compiler, sizes) + "\n\n" + display("Resource", resources, sizes)
combined_table = display("Integrated", integrated, sizes)
print(combined_table)
print()
print(tables)
total = sum(sizes[path] for _, src, _ in compiler for path in src)
print(f"\nThe compiler proof rows contain {total:,} source bytes.")
if options.check:
    text = (root / "PROOF-SIZES.md").read_text()
    if (combined_table + "\n\n" not in text or tables + "\n\n" not in text
            or f"table sum to {total:,} bytes" not in " ".join(text.split())):
        raise SystemExit("The reported proof sizes differ from the measurements.")
    print("All tables and the compiler source sum match the measurements.")
