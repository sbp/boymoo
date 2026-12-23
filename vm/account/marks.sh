# Run from the repository root after building the fixed machine. This separate
# diagnostic translates modules without entering the generated code.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm/account
mkdir -p "$out"
{
  cat "$tools/gamma"
  printf '\0x64\n'
  cat vm/fast/runtime.gamma vm/fast/numbers.gamma vm/fast/module.gamma \
      vm/fast/primitives.gamma vm/fast/emit.gamma vm/account/marks.gamma
} | run "$tools/alpha" > "$out/marks.image"
build/vm/gate < "$out/marks.image" > "$out/marks"
test -s "$out/marks"
chmod +x "$out/marks"
python3 -B vm/account/marks.py "$@"
