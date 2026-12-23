# From the repository root, require the compiler, built by itself for every
# target that runs here, to reproduce its own module with the same
# instruction count and peak. Boymoo's own compiler, which has no part in
# building Kestrel, compiles the same source to native code. That must
# write the same module too.
set -eu
. vm/test-guest.sh
work=build/vm/self
mkdir -p "$work"
need_tools
need_light
set -- vm/compiler/reader.lisp vm/compiler/data.lisp vm/compiler/lower.lisp vm/compiler/module.lisp \
  vm/compiler/check.lisp
cat "$@" | run "$tools/light" > "$work/compiler.core" 2> "$work/report"
test "$(head -c 1 "$work/compiler.core")" != '!'
printf '\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::KC-COMPILE))\n' >> "$work/compiler.core"
compiler=$work/compiler.vm
module=$compiler
sh vm/compile.sh --core < "$work/compiler.core" > "$module"
cmp "$module" "$tools/compiler.vm"
{
    world
    cat "$work/compiler.core"
} > "$work/input"
wc -c "$work/compiler.core" "$compiler"
build_compilers
check_compilation
for target in $machines
do
    cat "$work/$target.stats"
done
sh bootstrap/light-to-native.sh -e ACL2::KC-COMPILE -o "$work/native" "$@"
"$work/native" < "$work/input" | cmp - "$module"
echo "Boymoo's compiler gives a compiler that writes the same module."
