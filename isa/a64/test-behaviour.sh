#!/bin/sh
# Compare process exits and both binary output streams with native runs.

set -eu

linux_native=no
if [ "${1-}" = --linux-native ]
then
  linux_native=yes
  shift
fi
if [ $# -lt 1 ] || [ $# -gt 3 ] || {
  [ "$linux_native" = yes ] && [ $# -ne 2 ]
}
then
  echo "usage: sh isa/a64/test-behaviour.sh MACOS-SEED [LINUX-SEED [LINUX-PROBE]]" >&2
  echo "       sh isa/a64/test-behaviour.sh --linux-native LINUX-SEED LINUX-PROBE" >&2
  exit 2
fi
macos_seed=$1
linux_seed=${2-}
linux_probe=${3-}

build=${A64_BUILD:-build/isa/a64}
mkdir -p "$build"
work=$(mktemp -d "$build/behaviour.XXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM

mkfifo "$work/out.pipe" "$work/err.pipe"

# Write one binary byte without putting a zero byte in a shell variable.
octet() {
  printf '%b' "\\0$(printf '%03o' "$1")"
}

# Write a little-endian 64-bit number.
word() {
  value=$1
  remaining=8
  while [ "$remaining" -gt 0 ]
  do
    octet "$((value % 256))"
    value=$((value / 256))
    remaining=$((remaining - 1))
  done
}

# Save the exit status and outputs. Both output descriptors are pipes.
native() {
  cat "$work/out.pipe" > "$work/$1.out" &
  out_pid=$!
  cat "$work/err.pipe" > "$work/$1.err" &
  err_pid=$!
  status=0
  "$2" < "$work/$1.in" > "$work/out.pipe" 2> "$work/err.pipe" || status=$?
  wait "$out_pid"
  wait "$err_pid"
  if [ "$status" -ne "$3" ]
  then
    echo "$1 exited with $status, expected $3" >&2
    exit 1
  fi
  cmp "$work/$1.out" "$work/$1.want"
  if [ "$#" -eq 4 ]
  then
    cmp "$work/$1.err" "$work/$1.want"
  else
    test ! -s "$work/$1.err"
  fi
  {
    printf 'EXIT\000'
    octet "$status"
    word "$(wc -c < "$work/$1.out")"
    cat "$work/$1.out" "$work/$1.err"
  } > "$work/$1.expected"
}

# Run the simulator with a file and byte input, then compare its result.
simulate() {
  {
    word 1000000
    word "$3"
    word "$(wc -c < "$2")"
    cat "$2" "$work/$1.in"
  } > "$work/input.frame"
  "$build/simulator" < "$work/input.frame" > "$work/result"
  if ! cmp -s "$work/result" "$work/$1.expected"
  then
    printf 'simulation differed for %s at base %s\n' "$1" "$3" >&2
    od -An -t x1 -N 64 "$work/result" >&2
    exit 1
  fi
}

printf 'count = 3\nloop = ()\n+ 65 + count .\ncount - 1 ? loop\n\000' \
  > "$work/alpha-loop.in"
printf 'DCB' > "$work/alpha-loop.want"
printf '128 " .\n129 " .\n130 " .\n' > "$work/alpha-binary.in"
bytes=$(wc -c < "$work/alpha-binary.in")
printf '%*s\000X\000\377' "$((127 - bytes))" '' >> "$work/alpha-binary.in"
printf 'X\000\377' > "$work/alpha-binary.want"
printf '65 .\n#\000' > "$work/alpha-error.in"
printf 'A' > "$work/alpha-error.want"

printf 'N\000\377' > "$work/compiler-binary.in"
printf 'A64 \316\200\177\n' > "$work/compiler-binary.want"
touch "$work/compiler-empty.in"
printf 'A64 \n' > "$work/compiler-empty.want"
printf 'M\000\377!' > "$work/darwin.in"
cp "$work/darwin.in" "$work/darwin.want"

if [ "$linux_native" = yes ]
then
  native alpha-loop "$1" 0
  native alpha-binary "$1" 0
  native alpha-error "$1" 1
  native compiler-binary "$2" 0
  native compiler-empty "$2" 0
  echo "5 native Linux runs agreed with the expected results"
  exit
fi

sh isa/a64/build.sh native
sh isa/native.sh -e ACL2::A64-EXECUTABLE-PROBE -h 2 \
  -o "$work/probe" isa/a64/executable-probe.lisp
TMPDIR=$(cd "$work" && pwd) \
  "${CC:-clang}" -arch arm64 -nostdlib -Wl,-e,_start -Wl,-no_uuid \
  -Wl,-adhoc_codesign -o "$work/darwin" isa/a64/darwin-case.s

native alpha-loop "$macos_seed" 0
native alpha-binary "$macos_seed" 0
native alpha-error "$macos_seed" 1
native compiler-binary "$work/probe" 0
native compiler-empty "$work/probe" 0
native darwin "$work/darwin" 42 stderr

for base in 0 4294983680
do
  for test in alpha-loop alpha-binary alpha-error
  do
    simulate "$test" "$macos_seed" "$base"
  done
  for test in compiler-binary compiler-empty
  do
    simulate "$test" "$work/probe" "$base"
  done
  simulate darwin "$work/darwin" "$base"
done
echo "12 macOS simulations agreed with 6 native runs"

if [ -n "$linux_seed" ]
then
  for test in alpha-loop alpha-binary alpha-error
  do
    simulate "$test" "$linux_seed" 0
  done
  echo "3 Linux seed simulations agreed with native macOS seed runs"
fi

if [ -n "$linux_probe" ]
then
  for test in compiler-binary compiler-empty
  do
    simulate "$test" "$linux_probe" 0
  done
  echo "2 Linux compiler output simulations agreed with native macOS runs"
fi
