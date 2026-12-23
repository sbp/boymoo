# Compares observations of the x86-64 Alpha seed with a native Alpha seed.
# The oracle is macOS or Linux seed code for the machine running the check.

set -eu

if [ "$#" -ne 4 ]
then
  echo 'usage: sh isa/x64/validation/seed.sh SIMULATOR ELF ORACLE BUILD-DIRECTORY' >&2
  exit 2
fi

simulator=$1
elf=$2
oracle=$3
work=$4
. isa/x64/validation/frame.sh
mkdir -p "$work"

printf '\000' > "$work/empty.in"
printf '65 .\n0 .\n255 .\n\000' > "$work/literal.in"
printf 'x = 3\nx * 22 .\n\000' > "$work/arithmetic.in"
printf '7 " .\n\000\351' > "$work/input.in"
printf '65 .\n\177\000' > "$work/invalid.in"

for name in empty literal arithmetic input invalid
do
  case_file=$work/$name
  status=0
  (
    ulimit -t 30
    "$oracle" < "$case_file.in" > "$case_file.stdout" 2> "$case_file.stderr"
  ) || status=$?
  x64_write_exit "$status" "$case_file.stdout" "$case_file.stderr" > "$case_file.expected"
  x64_check_case "$simulator" "$elf" "$case_file.in" 10000 "$case_file"
done

printf '%s\n' 'Five Alpha seed observations matched.'
