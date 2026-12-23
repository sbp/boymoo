#!/bin/sh
# Compare the execution theory with the edge-value and fixed-seed probes.
# NATIVE-BUILD compiles ordered ACL2 Light files for the local machine.

set -efu

if [ "$#" -ne 2 ]
then
  echo 'usage: sh isa/x64/validation/exec/depth.sh NATIVE-BUILD BUILD-DIRECTORY' >&2
  exit 2
fi

native=$1
work=$2
source=isa/x64/validation/exec
mkdir -p "$work"

run_probe()
{
  python3 -c '
import subprocess
import sys
subprocess.run(sys.argv[1:], check=True, timeout=90)
' "$@"
}

python3 "$source/depth-cases.py" "$work/depth-cases.h"
TMPDIR=$work clang -arch x86_64 -std=c11 -O2 -Wall -Wextra -Werror \
  -I isa/x64/validation -I "$work" "$source/depth.c" "$source/depth.S" -o "$work/depth-host"
run_probe arch -x86_64 "$work/depth-host" > "$work/depth.bin" 2> "$work/depth-host.log"

sh "$native" -e BOYMOO-ISA::X64-DEPTH-MAIN -o "$work/depth-model" \
  $(sh isa/x64/build.sh --files) isa/x64/validation/rosetta.lisp \
  "$source/audit-format.lisp" "$source/depth.lisp"
run_probe "$work/depth-model" < "$work/depth.bin" > "$work/depth-model.log"

tail -1 "$work/depth-host.log"
head -1 "$work/depth-model.log"
grep -Eq '^[1-9][0-9]* total observations, [1-9][0-9]* rotations, 0 rotation differences$' \
  "$work/depth-host.log"
grep -Eq '^observations matched 0x[1-9a-f][0-9a-f]* discrepancies 0x0$' \
  "$work/depth-model.log"
