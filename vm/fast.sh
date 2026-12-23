# sh vm/fast.sh MODULE EXECUTABLE
# Specialize the execution loop and compile it together with its runtime.
set -eu
mkdir -p build/vm
work=$(mktemp -d build/vm/fast.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
python3 -B vm/fast.py < "$1" > "$work/program.c"
TMPDIR=$work "${CC:-cc}" -std=gnu11 -O3 -Ivm "$work/program.c" \
    -l:libgmp.so.10 -o "$work/program"
mv "$work/program" "$2"
