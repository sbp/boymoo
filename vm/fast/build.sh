# Build the fixed Kestrel machine from the repository root. Kestrel itself
# compiles gate.lisp, which puts the machine's entry code into the image.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm
work=$(mktemp -d "$out/gamma.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
src=vm/fast
if test ! -x "$out/gate" || test "$src/gate.lisp" -nt "$out/gate"
then
  sh vm/compile.sh ACL2::MAIN "$src/gate.lisp" > "$work/module"
  sh vm/build.sh "$host" "$work/module" "$out/gate"
fi
{
  cat "$tools/gamma"
  printf '\0x64\n'
  cat "$src"/runtime.gamma "$src"/numbers.gamma "$src"/module.gamma \
      "$src"/primitives.gamma "$src"/emit.gamma "$src"/run.gamma
} | run "$tools/alpha" > "$work/machine"
"$out/gate" < "$work/machine" > "$work/executable" 2> "$work/report" || {
  cat "$work/report" >&2
  exit 1
}
test -s "$work/executable"
chmod +x "$work/executable"
mv "$work/executable" "$out/fast"
