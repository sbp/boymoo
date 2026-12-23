# Compiles a sample program for x86-64 Linux and checks its observation.

set -eu

if [ "$#" -ne 4 ]
then
  echo 'usage: sh isa/x64/validation/compiled.sh LIGHT-TO-CORE COMPILER SIMULATOR BUILD-DIRECTORY' >&2
  exit 2
fi

light=$1
compiler=$2
simulator=$3
work=$4
. isa/x64/validation/frame.sh
. compiler/target.sh
mkdir -p "$work"

"$light" < isa/x64/validation/sample.lisp > "$work/sample.core"
if [ "$(head -c 1 "$work/sample.core")" = '!' ]
then
  cat "$work/sample.core" >&2
  exit 1
fi
{
  cat "$work/sample.core"
  entry_statement ACL2::X64-VALIDATION-ENTRY
  target_statement x64
  printf '(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::HEAP-LIMIT 8)\n'
} | "$compiler" > "$work/sample.elf"
test -s "$work/sample.elf"

printf 'sample\000\351\n' > "$work/sample.in"
{
  printf 'Boymoo '
  cat "$work/sample.in"
} > "$work/sample.stdout"
: > "$work/sample.stderr"
x64_write_exit 0 "$work/sample.stdout" "$work/sample.stderr" > "$work/sample.expected"
x64_check_case "$simulator" "$work/sample.elf" "$work/sample.in" 1000000 "$work/sample"

printf '%s\n' 'The compiled x86-64 program observation matched.'
