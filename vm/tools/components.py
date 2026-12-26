"""Measure canonical source bytes from the repository root."""

import argparse
from pathlib import Path
import subprocess

vm = Path("vm")


def count(*patterns, base=vm):
    paths = []
    for pattern in patterns:
        files = sorted(base.glob(pattern))
        if not files:
            raise SystemExit(f"Empty source group {pattern}")
        paths.extend(files)
    result = 0
    for tool, group in (("size.py", {".lisp", ".lsp"}), ("count.py", {".sh", ".gamma", ".md"})):
        selected = [p for p in paths if p.suffix in group]
        if selected:
            data = subprocess.check_output(["python3", "-B", vm / "tools" / tool, *selected],
                                           text=True)
            result += int(data.splitlines()[-1].split()[0])
    return result


def tables():
    core = count("compiler/*.lisp")
    scripts = count("bootstrap.sh", "build.sh", "compile.sh", "native/tools.sh")
    first = count("bootstrap/compile.gamma")
    common = count("runtime/globals.gamma", "runtime/base.gamma", "runtime/numbers.gamma",
                   "runtime/layout.gamma")
    load = count("runtime/loader.gamma")
    digest = count("native/sha256.gamma")
    access = count("bootstrap/gate.gamma", "bootstrap/shim.gamma")
    run = count("runtime/gate.gamma", "runtime/primitives.gamma",
                "runtime/execute.gamma", "runtime/main.gamma")
    lines = ["| Component | Canonical bytes |", "|---|---:|"]
    for title, size in [
        ("Core compiler in Light", core),
        ("First compiler in Gamma", first),
        ("Scripts", scripts),
        ("Shared Gamma data and arithmetic", common),
        ("Module reader", load),
        ("Input and output of the build host", access),
        ("SHA-256", digest),
        ("Runtime primitives and execution loop", run),
        ("Specification", count("SPEC.md")),
    ]:
        lines.append(f"| {title} | {size:,} |")
    lines += ["", "| Target | Emitter | Back end | Runtime | Whole path |",
              "|---|---:|---:|---:|---:|"]
    for target in ("x64", "a64", "macos", "rv64", "wasm"):
        arm = target in {"a64", "macos"}
        # This file is part of the runtime for WebAssembly, not of the emitter.
        entry = count("wasm/enter.gamma") if target == "wasm" else 0
        emitter = count(("a64" if arm else target) + "/*.gamma") - entry
        if arm:
            emitter += digest
        elif target != "wasm":
            emitter += count("native/code.gamma", "native/link.gamma")
        if target != "wasm":
            emitter += count("native/routines.gamma")
        backend = emitter + common + load
        runtime = common + run + entry
        # The bootstrap uses SHA-256 for every target.
        total = (core + first + scripts + access + backend + runtime - common
                 + (0 if arm else digest))
        lines.append(f"| {target} | {emitter:,} | {backend:,} | {runtime:,} | {total:,} |")
    union = (core + first + scripts + access + common + load + digest + run
             + count("x64/*.gamma", "rv64/*.gamma", "a64/*.gamma", "wasm/*.gamma",
                     "native/code.gamma", "native/routines.gamma", "native/link.gamma"))
    lines.append(f"| all five | | | | {union:,} |")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    measured = tables()
    if args.check and measured not in (vm / "README.md").read_text():
        raise SystemExit("The published component sizes differ from the measurements.")
    print(measured)
