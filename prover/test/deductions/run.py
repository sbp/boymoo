"""Check the certificates written for the fixture's prover step trees."""

import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


PROVER = Path("prover")
FILES = (
    "package.lsp",
    "basics.lisp",
    "siphash.lisp",
    "reader.lisp",
    "proof.lisp",
    "proof2.lisp",
    "driver/forms.lisp",
    "driver/worklist.lisp",
    "driver/prove.lisp",
    "test/deductions/proofs.lisp",
)


def emitted(text, field):
    _, found, remainder = text.partition(f"BEGIN {field}\n".encode())
    result, closed, _ = remainder.partition(f"END {field}\n".encode())
    if not found or not closed or not result:
        raise ValueError(f"missing {field.lower()}")
    return result


def main():
    commands = [
        "(set-ld-error-action '(:exit 1) state)",
        "(set-inhibit-output-lst '(proof-tree prove observation event history summary))",
        *(f'(ld "{PROVER / name}" :ld-error-action :error)' for name in FILES),
        "(boymoo-prover::writer-test-report state)",
        "(good-bye)",
    ]
    scratch = Path(os.environ.get("BOYMOO_SCRATCH") or "build/prover/driver")
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        work = Path(directory)
        result = subprocess.run(
            ["sh", "prover/tools/acl2.sh"],
            input=("\n".join(commands) + "\n").encode(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            env=dict(os.environ, TMPDIR=str(work.resolve())),
            timeout=90,
            check=False,
        )
        try:
            if result.returncode:
                raise ValueError("ACL2 stopped")
            statements = emitted(result.stdout, "STATEMENTS")
            proofs = emitted(result.stdout, "PROOFS")
        except ValueError as error:
            print(error, file=sys.stderr)
            sys.stderr.buffer.write(b"\n".join(result.stdout.splitlines()[-40:]) + b"\n")
            return 1

        ground = Path("spec/ground.txt").read_bytes()
        framed = work / "frame"
        fields = (ground, b"", statements, proofs, b"")
        framed.write_bytes(b"".join(struct.pack(">I", len(field)) + field for field in fields))
        library_file, statements_file, proofs_file = (work / name for name in ("library", "statements", "proofs"))
        library_file.write_bytes(b"")
        statements_file.write_bytes(statements)
        proofs_file.write_bytes(proofs)
        env = dict(os.environ, BOYMOO_GROUND="spec/ground.txt")
        checkers = (
            ("Compiled checker", ["build/compiler/checker"]),
            ("Reference runner", ["sh", "checker/reference.sh", framed]),
            ("JavaScript checker", ["sh", "checker-js/check.sh", library_file, statements_file, proofs_file, "node"]),
        )
        status = 0
        for name, args in checkers:
            with framed.open("rb") as source:
                reply = subprocess.run(args, stdin=source, stdout=subprocess.PIPE,
                                       env=env, timeout=60, check=False)
            print(f"{name} gave {reply.stdout.decode('ascii', 'backslashreplace').strip()}")
            if reply.returncode or not reply.stdout.startswith(b"accepted\n"):
                status = 1
        return status


if __name__ == "__main__":
    sys.exit(main())
