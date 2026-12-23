# Compare A64 instruction effects with native arm64 macOS captures.

set -eu

source_dir=isa/a64/exec-validation
case $# in
  0)
    mkdir -p build/isa/a64
    work=$(mktemp -d build/isa/a64/exec-validation.XXXXXX)
    ;;
  1)
    work=$1
    mkdir -p "$work"
    ;;
  *)
    echo "usage: sh isa/a64/exec-validation/check.sh [OUTPUT-DIRECTORY]" >&2
    exit 2
    ;;
esac

python3 "$source_dir/generate.py" "$work"
TMPDIR=$(cd "$work" && pwd) \
  "${CC:-clang}" -arch arm64 -std=c11 -O2 -Wall -Wextra -Werror \
  -I "$work" "$source_dir/capture.c" "$work/depth-cases.s" -o "$work/depth-cases"
"$work/depth-cases" > "$work/depth-captures.bin"

sh isa/native.sh -e BOYMOO-ISA::A64-DEPTH-MAIN \
  -h 512 -o "$work/depth-model" isa/package.lsp isa/bits/bits.lisp \
  isa/memory/memory.lisp isa/elf/elf.lisp isa/a64/state.lisp isa/a64/decode.lisp \
  isa/a64/exec.lisp isa/a64/native-validation.lisp "$source_dir/compare.lisp"
"$work/depth-model" < "$work/depth-captures.bin" > "$work/depth-model.out"
python3 "$source_dir/report.py" "$work"
python3 "$source_dir/reference.py" "$work"
printf 'Capture and report directory: %s\n' "$work"
test "$(wc -l < "$work/depth-mismatches.tsv")" -eq 1
