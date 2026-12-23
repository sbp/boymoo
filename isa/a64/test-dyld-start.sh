# Inspect the native entry state of a file produced by the Mach-O writer.

set -eu
ulimit -c 0
LC_ALL=C
export LC_ALL

compiler_sources=${1:-compiler}
build=${A64_BUILD:-build/isa/a64}
mkdir -p "$build"
work=$(mktemp -d "$build/dyld-start.XXXXXX")
printf 'Entry captures and Mach-O metadata are in %s.\n' "$work"

TMPDIR=$(cd "$work" && pwd) \
  "${CC:-clang}" -arch arm64 -c isa/a64/dyld-start.s -o "$work/entry.o"
objdump -r "$work/entry.o" > "$work/relocations.txt"
if grep -q '^RELOCATION RECORDS' "$work/relocations.txt"
then
  echo 'The entry probe must contain only resolved instructions.' >&2
  exit 1
fi
objdump -s -j __text "$work/entry.o" \
  | awk '$1 ~ /^[[:xdigit:]]+$/ {
      hex = "0123456789abcdef"
      for (i = 2; i <= 5 && length($i) == 8 && $i ~ /^[[:xdigit:]]+$/; ++i)
        for (j = 1; j <= 8; j += 2) {
          high = index(hex, tolower(substr($i, j, 1))) - 1
          low = index(hex, tolower(substr($i, j + 1, 1))) - 1
          printf "%c", 16 * high + low
        }
    }' > "$work/entry.text"
test -s "$work/entry.text"

cat > "$work/write-image.lisp" <<'ACL2'
(in-package "BOYMOO-COMPILER")

; Write the already assembled probe with its entry at the first instruction.
(defun a64-dyld-entry-executable (text)
  (macho-executable text 0))
ACL2
sh isa/native.sh -e BOYMOO-COMPILER::A64-DYLD-ENTRY-EXECUTABLE \
  -h 2 -o "$work/writer" "$compiler_sources/package.lsp" "$compiler_sources/a64.lisp" \
  "$compiler_sources/sha256.lisp" "$compiler_sources/macos.lisp" "$work/write-image.lisp"
"$work/writer" < "$work/entry.text" > "$work/probe"
chmod +x "$work/probe"
otool -l "$work/probe" > "$work/load-commands.txt"
codesign --display --verbose=4 "$work/probe" > "$work/code-signature.txt" 2>&1

printf './probe\000' > "$work/expected-argument"
printf 'executable_path=' > "$work/expected-apple-prefix"
printf 'Process page size %s bytes, launcher stack limit %s KiB.\n' \
  "$(getconf PAGESIZE)" "$(ulimit -s)"
for sample in 1 2 3 4
do
  (cd "$work" && env -i ./probe) > "$work/entry-$sample.bin"
  od -An -v -t u8 "$work/entry-$sample.bin" \
    | awk -v sample="$sample" '
      { for (i = 1; i <= NF; ++i) words[++n] = $i + 0 }
      END {
        if (n != 44 || words[1] != 1 || words[2] == 0 || words[3] == 0 || words[4] == 0 ||
            words[32] % 16 != 0 || words[35] == 0 || words[36] != 0 || words[37] != 0 ||
            words[38] == 0 || words[41] < 4294967296 || words[41] % 16384 != 0 ||
            words[33] - words[41] != 4096 || words[42] != 4277009103)
          exit 1
        nonzero = 0
        for (i = 5; i <= 31; ++i)
          if (words[i] != 0) ++nonzero
        printf "Entry %d has slide %.0f, NZCV %d, %d nonzero registers in X4 through X30,\n", \
          sample, words[41] - 4294967296, words[34], nonzero
        printf "  X30 nonzero %d, additional Apple strings %d, argv minus SP %.0f.\n", \
          (words[31] != 0), (words[44] != 0), words[2] - words[32]
      }'
  dd if="$work/entry-$sample.bin" of="$work/argument" bs=8 skip=42 count=1 2> "$work/extract.log"
  dd if="$work/entry-$sample.bin" of="$work/apple-prefix" bs=16 skip=19 count=1 2>> "$work/extract.log"
  cmp "$work/expected-argument" "$work/argument"
  cmp "$work/expected-apple-prefix" "$work/apple-prefix"
done
