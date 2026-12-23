# Run from the repository root after vm/test-compiler.py and
# vm/test-self.sh. Each target's build of the compiler must compile that
# test's programs to the same modules, all at the same cost.
set -eu
compiler=build/vm/self/compiler.vm
work=build/vm/hosted
mkdir -p "$work"
test -s "$compiler"

. vm/test-guest.sh
build_compilers

: > "$work/counts"
names=$(python3 -B -c 'import sys; sys.path.insert(0, "vm/tools")
from programs import programs; print(*(path.stem for path in programs(".core")))')
for name in $names
do
    source=build/vm/compiler-tests/$name.core
    module=build/vm/compiler-tests/$name.vm
    test -s "$module"
    {
        cat spec/ground.txt bootstrap/startup-library.lisp
        printf '\n'
        cat "$source"
    } > "$work/input"
    check_compilation
    printf '%s ' "$name" >> "$work/counts"
    cat "$work/$first.stats" >> "$work/counts"
done
cat "$work/counts"
awk '{ n += $4; if ($6 > peak) peak = $6 }
     END { print NR, "modules,", n, "instructions, peak", peak, "bytes" }' "$work/counts"
