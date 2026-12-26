"""The programs that vm/test-compiler.py leaves in build/vm/compiler-tests."""

from pathlib import Path

FOLDER = Path("build/vm/compiler-tests")
COUNT = 27


def programs(suffix):
    """The path with SUFFIX of every program of the last complete run, in order."""
    try:
        names = (FOLDER / "names").read_text().split()
    except FileNotFoundError:
        raise SystemExit("Run python3 -B vm/test-compiler.py first.") from None
    paths = [FOLDER / (name + suffix) for name in sorted(names)]
    # Each program has a source and a module, neither of them empty.
    stored = {path.stem for path in FOLDER.glob("*.core") if path.stat().st_size}
    stored &= {path.stem for path in FOLDER.glob("*.vm") if path.stat().st_size}
    if not len(names) == len(stored) == COUNT or set(names) != stored:
        raise SystemExit(f"{FOLDER} is incomplete. Run python3 -B vm/test-compiler.py again.")
    return paths
