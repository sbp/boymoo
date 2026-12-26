# Run from the repository root after building the fixed VM. Use its code with 128
# stack bytes, eight pending comparisons, a 4 MiB heap and room
# for another 128 instructions before the signed counter overflows.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm/account/limits
mkdir -p "$out"
{
  cat "$tools/gamma"
  printf '\0x64\n'
  sh vm/fast/source.sh | sed \
      -e 's/^const stack = .*/const stack = 0x40400000/' \
      -e 's/^const topmost = .*/const topmost = 0x40400080/' \
      -e 's/if sp >= heap/if sp >= work + 128/'
  cat vm/runtime/execute.gamma vm/fast/emit.gamma
  sed -e '/^    done = load(0)$/a\    ticks = 0x7fffffffffffff7f' vm/fast/run.gamma
} | run "$tools/alpha" > "$out/image"
build/vm/gate < "$out/image" > "$out/fast"
test -s "$out/fast"
chmod +x "$out/fast"
python3 -B vm/account/limits.py
