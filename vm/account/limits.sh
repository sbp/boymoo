# Run from the repository root after building the fixed VM. Use its code with 128
# stack bytes, eight pending comparisons, two 8 MiB spaces and room
# for another 128 instructions before the signed counter overflows.
set -eu
. vm/native/tools.sh
need_tools
out=build/vm/account/limits
mkdir -p "$out"
{
  cat "$tools/gamma"
  printf '\0x64\n'
  sed -e 's/^const topmost = .*/const topmost = 0xd0000080/' \
      -e 's/^const work = .*/const work = 0x3fffff80/' \
      -e 's/^const second = .*/const second = 0x40800000/' vm/fast/runtime.gamma
  cat vm/fast/numbers.gamma vm/fast/module.gamma vm/fast/primitives.gamma vm/fast/emit.gamma
  sed '/^    done = load(0)$/a\    ticks = 0x7fffffffffffff7f' vm/fast/run.gamma
} | run "$tools/alpha" > "$out/image"
build/vm/gate < "$out/image" > "$out/fast"
test -s "$out/fast"
chmod +x "$out/fast"
python3 -B vm/account/limits.py
