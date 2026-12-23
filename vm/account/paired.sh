# Run from the repository root after building both VMs.
set -eu
. vm/native/tools.sh
need_tools
[ $# -eq 0 ] || { echo 'usage: sh vm/account/paired.sh' >&2; exit 2; }
out=build/vm/account/paired
mkdir -p "$out"
python3 -B vm/account/paired.py
sh bootstrap/light-to-native.sh -e ACL2::KD-MAIN \
    -o build/vm/account/paired/light vm/machine/read.lisp \
    vm/reference/values.lisp vm/reference/heap.lisp \
    build/vm/account/paired/load.lisp build/vm/account/paired/execute.lisp
{
  cat "$tools/gamma"
  printf '\0x64\n'
  cat "$out/runtime.gamma" vm/fast/numbers.gamma vm/fast/module.gamma vm/fast/primitives.gamma
  cat "$out/emit.gamma" "$out/steps.gamma" "$out/run.gamma"
} | run "$tools/alpha" > "$out/image"
build/vm/gate < "$out/image" > "$out/fast"
test -s "$out/fast"
chmod +x "$out/fast"
{
  python3 -B vm/test-fast.py --paired
  python3 -B vm/test-fast.py --paired --registers --arithmetic
} > "$out/results"
cat "$out/results"
awk 'NF == 3 {runs++; rows += $2} END {print runs, "runs,", rows, "instructions"}' "$out/results"
