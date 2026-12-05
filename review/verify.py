"""Run the three execution paths on the same five certificate fields."""

import os
from pathlib import Path
import subprocess
import sys


GROUND = Path("spec/ground.txt")
CHECKER = Path("build/compiler/checker")
INPUTS = ("library", "statements", "proofs", "library-proofs")


def checker_sources():
    names = subprocess.check_output(["sh", "checker/build.sh", "--sources"], text=True)
    return tuple(Path(name) for name in names.splitlines())


def verdicts(directory, inputs, *, audit=False, limit=180):
    directory.mkdir(parents=True, exist_ok=True)
    frame = directory / "input.frame"
    paths = [str(p) for p in inputs]
    audit_flags = ["--startup-audit"] if audit else []
    commands = (
        ("compiled", [str(CHECKER)]),
        ("reference", ["sh", "checker/reference.sh", str(frame)]),
        ("javascript", ["sh", "checker-js/check.sh", *audit_flags, *paths, "node"]),
    )
    for source in (GROUND, *inputs):
        if not source.is_file():
            raise ValueError(f"The certificate input {source} is missing.")
    try:
        with frame.open("wb") as output:
            subprocess.run(["sh", "-eu", "-c", '''
              . compiler/frame.sh
              if [ "$1" = audit ]; then frame_startup_audit; fi
              shift
              for file do frame_field "$file"; done
            ''', "frame", "audit" if audit else "ordinary", str(GROUND), *paths],
                           stdout=output, check=True, timeout=limit)
        result = {}
        for name, command in commands:
            log = directory / (name + ".verdict")
            errors = directory / (name + ".errors")
            env = dict(os.environ, BOYMOO_GROUND=str(GROUND)) if name == "javascript" else None
            with frame.open("rb") as source, log.open("wb") as output, errors.open("wb") as error:
                process = subprocess.run(command, stdin=source if name == "compiled" else None,
                                         stdout=output, stderr=error, timeout=limit, env=env)
            if process.returncode:
                raise RuntimeError(f"The {name} checker did not complete. See {errors}.")
            with log.open("rb") as output:
                reply = output.readline()
            if len(reply) <= 1 or not reply.endswith(b"\n"):
                raise RuntimeError(f"The {name} checker did not give a complete verdict line. See {log}.")
            result[name] = reply[:-1].decode("ascii")
        return result
    finally:
        frame.unlink(missing_ok=True)


def agree(actual, expected=None):
    choices = set(actual.values())
    if len(choices) != 1 or (expected is not None and expected not in choices):
        values = ", ".join(f"{checker} gave {verdict}" for checker, verdict in actual.items())
        expectation = f" Expected {expected}." if expected is not None else ""
        raise RuntimeError(f"Checker verdicts disagree with the review input. {values}.{expectation}")
    return choices.pop()


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 -B review/verify.py SELF-OUTPUT")
    output = Path(sys.argv[1])
    files = [output / name for name in ("library.statements", "checker.statements",
                                        "checker.proofs", "library.proofs")]
    try:
        actual = verdicts(output, files, audit=True)
        for checker, verdict in actual.items():
            print(f"{checker} {verdict}")
        agree(actual, "accepted")
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
