# Compares one ACL2 Core program compiled for macOS and for x86-64 Linux.
# The Core file supplies its entry and has no target directive.

set -eu

if [ "$#" -ne 6 ]
then
  echo 'usage: sh isa/x64/validation/cross-target.sh COMPILER SIMULATOR CORE INPUT STEPS BUILD-DIRECTORY' >&2
  exit 2
fi

compiler=$1
simulator=$2
core=$3
input=$4
steps=$5
work=$6

case $steps in
  ''|*[!0-9]*|0[0-9]*)
    echo 'The instruction budget must be a decimal integer.' >&2
    exit 2
    ;;
esac

. isa/x64/validation/frame.sh
. compiler/target.sh
mkdir -p "$work"

{
  cat "$core"
  target_statement x64
} > "$work/x64.core"
(time -p "$compiler" < "$core" > "$work/native") 2> "$work/native-build.time"
(time -p "$compiler" < "$work/x64.core" > "$work/program.elf") 2> "$work/x64-build.time"
test -s "$work/native"
test -s "$work/program.elf"
chmod +x "$work/native"

status=0
(
  time -p "$work/native" < "$input" > "$work/native.stdout" 2> "$work/native.stderr"
) 2> "$work/native.time" || status=$?
x64_write_exit "$status" "$work/native.stdout" "$work/native.stderr" > "$work/expected"
x64_write_request "$work/program.elf" "$input" "$steps" > "$work/request"
(
  time -p "$simulator" < "$work/request" > "$work/reply" 2> "$work/simulator.stderr"
) 2> "$work/simulator.time"

if ! cmp -s "$work/expected" "$work/reply"
then
  printf '%s\n' 'The native and simulated observations differ.' >&2
  printf '%s\n' 'Expected reply prefix' >&2
  od -A n -t x1 -N 64 "$work/expected" >&2
  printf '%s\n' 'Simulated reply prefix' >&2
  od -A n -t x1 -N 64 "$work/reply" >&2
  exit 1
fi

printf 'Both targets matched with a budget of %s x86-64 instructions.\n' "$steps"
