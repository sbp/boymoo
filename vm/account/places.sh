# Run from the repository root after building the fixed machine. Its diagnostic
# for this test makes a collection due when 48 bytes more are charged than
# survived the last one.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm/account/places
mkdir -p "$out"
{
  cat "$tools/gamma"
  printf '\0x64\n'
  sh vm/fast/source.sh | sed -e 's/^const floorbytes = .*/const floorbytes = 48/'
  cat vm/fast/emit.gamma vm/account/trace.gamma
  sed -e 's/^        due = 2 \* used$/        due = used + 48/' \
      -e 's/done = collect(/done = probe(/' -e 's/done = output(/done = conclude(/' \
      vm/runtime/execute.gamma vm/fast/run.gamma
} | run "$tools/alpha" > "$out/image"
build/vm/gate < "$out/image" > "$out/machine"
test -s "$out/machine"
chmod +x "$out/machine"
python3 -B vm/account/places.py "$@"
