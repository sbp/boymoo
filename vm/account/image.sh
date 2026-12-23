# Run from the repository root after building the fixed executable. Keep the unmodified
# Gamma image as data for comparison with the installed machine.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm/account
mkdir -p "$out"
{
  cat "$tools/gamma"
  printf '\0x64\n'
  cat vm/fast/runtime.gamma vm/fast/numbers.gamma vm/fast/module.gamma \
      vm/fast/primitives.gamma vm/fast/emit.gamma vm/fast/run.gamma
} | run "$tools/alpha" > "$out/plain.image"
python3 -B vm/account/image.py
