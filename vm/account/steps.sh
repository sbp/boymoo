# Run from the repository root after building the fixed machine.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm/account
mkdir -p "$out"
{
  cat "$tools/gamma"
  printf '\0x64\n'
  cat vm/fast/runtime.gamma vm/fast/numbers.gamma vm/fast/module.gamma vm/fast/primitives.gamma
  sed '/^    if op >= call$/i\    e = record(row, f)' vm/fast/emit.gamma
  cat vm/account/steps.gamma
  sed -e '/^    done = input(0)$/a\    done = beginsteps(0)' \
      -e 's/done = output(answer)/done = endsteps(answer)/' vm/fast/run.gamma
} | run "$tools/alpha" > "$out/steps.image"
build/vm/gate < "$out/steps.image" > "$out/steps"
test -s "$out/steps"
chmod +x "$out/steps"
python3 -B vm/account/steps.py
