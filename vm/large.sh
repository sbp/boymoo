# sh vm/large.sh MODULE EXECUTABLE
# Compile one entry unit and batches of complete call graph components.
set -eu
mkdir -p build/vm
work=$(mktemp -d build/vm/large.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR=$work
python3 -B vm/fast.py < "$1" > "$work/code"
awk -v d="$work/" '
BEGIN {
  file = entry = d "entry.c"
  header = d "groups.h"
  print "#define SCOPE" >entry
}
/^SCOPE V G.*;$/ { print >header }
/^SCOPE V G.*\{$/ && (file == entry || bytes >= 4194304) {
  if (file != entry) close(file)
  file = d "batch" (++n) ".c"
  bytes = 0
  print "#define AUX\n#define SCOPE extern\n#include \"fast.c\"\n#include \"groups.h\"" >file
}
/^static V run\(/ { file = entry }
{ print >file; bytes += length($0) + 1 }
' "$work/code"
cc=${CC:-cc}
for unit in "$work"/*.c
do
  "$cc" -std=gnu11 -O0 -Ivm -c "$unit" -o "$unit.o"
done
"$cc" "$work"/*.o -l:libgmp.so.10 -o "$work/program"
mv "$work/program" "$2"
