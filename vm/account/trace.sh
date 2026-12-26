# Run from the repository root after building both machines.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm/account
mkdir -p "$out"
{
  cat "$tools/gamma"
  printf '\0x64\n'
  sh vm/fast/source.sh
  cat vm/fast/emit.gamma vm/account/trace.gamma
  sed -e 's/done = collect(/done = probe(/' -e 's/done = output(/done = conclude(/' \
      vm/runtime/execute.gamma vm/fast/run.gamma
} | run "$tools/alpha" > "$out/trace.image"
build/vm/gate < "$out/trace.image" > "$out/trace"
test -s "$out/trace"
chmod +x "$out/trace"
python3 -B vm/account/trace.py
