# Compare a macOS executable against the measured A64 simulator.

set -eu
ulimit -c 0
LC_ALL=C
export LC_ALL

if [ "$#" -ne 4 ]
then
  echo 'usage: sh isa/a64/compare-executable.sh EXECUTABLE INPUT STEPS OUTPUT-DIR' >&2
  exit 2
fi
executable=$1
case $executable in
  */*) ;;
  *) executable=./$executable ;;
esac
input=$2
steps=$3
work=$4
build=${A64_BUILD:-build/isa/a64}
mkdir -p "$work"

# Write one little-endian 64-bit field without storing a zero byte in a variable.
word() {
  value=$1
  count=8
  while [ "$count" -gt 0 ]
  do
    printf '%b' "\\0$(printf '%03o' "$((value % 256))")"
    value=$((value / 256))
    count=$((count - 1))
  done
}

if ! command time -p timeout -k 2 12 sh -c '
  status=0
  env -i "$1" < "$2" > "$3" 2> "$4" || status=$?
  printf "%s\n" "$status"
' sh "$executable" "$input" "$work/native.out" "$work/native.err" \
  > "$work/native.status" 2> "$work/native.time"
then
  cat "$work/native.time" >&2
  exit 1
fi

{
  printf 'EXIT\000'
  printf '%b' "\\0$(printf '%03o' "$(cat "$work/native.status")")"
  word "$(wc -c < "$work/native.out")"
  cat "$work/native.out" "$work/native.err"
} > "$work/expected"

{
  word "$steps"
  word 0
  word "$(wc -c < "$executable")"
  cat "$executable" "$input"
} > "$work/input.frame"
if ! command time -p timeout -k 2 280 "$build/measured-simulator" \
  < "$work/input.frame" > "$work/measured" 2> "$work/simulated.time"
then
  cat "$work/simulated.time" >&2
  exit 1
fi

# The simulator and this harness run on a little-endian arm64 host.
set -- $(od -An -t u8 -N 16 "$work/measured")
if [ "$#" -ne 2 ]
then
  echo 'The measured result is missing its step count or final PC.' >&2
  exit 1
fi
dd if="$work/measured" of="$work/result" bs=16 skip=1 2> "$work/framing.log"
reason=$(tr '\000' '\n' < "$work/result" | head -n 1)
printf '%s after %s steps at PC 0x%x\n' "$reason" "$1" "$2"
awk '/^real / { print "native " $2 " s" }' "$work/native.time"
awk '/^real / { print "simulated " $2 " s" }' "$work/simulated.time"
cmp "$work/result" "$work/expected"
