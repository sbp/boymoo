# Compare the assembler, disassembler and instruction codec from the repository root.
# ACL2 specifies the command that reads the certification and check scripts.

set -eu

LC_ALL=C
export LC_ALL
acl2=${ACL2:-acl2}
build=build/isa/rv64
cases=isa/rv64/decode-cases.txt
mkdir -p "$build"
work=$(mktemp -d "$build/decode.XXXXXX")
mkdir -p "$work/bits" "$work/rv64"

cp isa/package.lsp "$work/package.lsp"
cp isa/bits/bits.lisp "$work/bits/bits.lisp"
cp isa/rv64/decode.lisp "$work/rv64/decode.lisp"

for book in bits/bits rv64/decode
do
  printf '(ld "package.lsp")\n(certify-book "%s" 1)\n(good-bye)\n' "$book" \
    | (cd "$work" && sh -c "$acl2") > "$work/$book.log" 2>&1
  if [ ! -s "$work/$book.cert" ]
  then
    printf 'Certification failed. See %s/%s.log.\n' "$work" "$book" >&2
    exit 1
  fi
done

awk -F '[|]' '
  BEGIN { print ".text\n.option norvc\n.option norelax" }
  /^[[:space:]]*(#|$)/ { next }
  NF != 2 { exit 1 }
  { print $1 }
' "$cases" > "$work/cases.s"
riscv32-none-elf-as -march=rv64i_zmmul -mabi=lp64 \
  -o "$work/cases.o" "$work/cases.s"
riscv32-none-elf-objdump -d -M no-aliases,numeric "$work/cases.o" > "$work/cases.d"

# Compare disassembled operands to the source. Object addresses for the
# relative operations are converted back to signed byte displacements.
if ! awk '
  function trim(field) {
    sub(/^[[:space:]]+/, "", field)
    sub(/[[:space:]]+$/, "", field)
    return field
  }
  function hex_low32(field, i, value) {
    sub(/^0x/, "", field)
    if (length(field) > 8) {
      field = substr(field, length(field) - 7)
    }
    field = tolower(field)
    value = 0
    i = 1
    while (i <= length(field)) {
      value = 16 * value + index("0123456789abcdef", substr(field, i, 1)) - 1
      i++
    }
    return value
  }
  function relative(field, pc, n, parts, delta, rebuilt, i) {
    n = split(field, parts, ",")
    delta = hex_low32(parts[n]) - pc
    if (delta >= 2147483648) {
      delta -= 4294967296
    }
    rebuilt = ""
    i = 1
    while (i < n) {
      rebuilt = rebuilt parts[i] ","
      i++
    }
    return rebuilt sprintf(".%+d", delta)
  }
  FNR == NR {
    if ($0 !~ /^[[:space:]]*(#|$)/) {
      split($0, fields, "[|]")
      count++
      source[count] = trim(fields[1])
      syntax[count] = trim(fields[2])
    }
    next
  }
  $1 ~ /^[[:xdigit:]]+:$/ && $2 ~ /^[[:xdigit:]]+$/ {
    found++
    if (length($2) != 8 || found > count) {
      print "Unexpected disassembly row " $0
      exit 1
    }
    operands = $4
    if ($3 ~ /^(jal|beq|bne|blt|bge|bltu|bgeu)$/) {
      pc = hex_low32(substr($1, 1, length($1) - 1))
      operands = relative(operands, pc)
    }
    disassembled = trim($3 " " operands)
    if (disassembled != source[found]) {
      print "Disassembly of " source[found] " differs from " disassembled "."
      exit 1
    }
    printf "(assert-event (equal (rv64-decode-word #x%s) \047%s))\n", $2, syntax[found]
    printf "(assert-event (equal (rv64-decode \047(#x%s #x%s #x%s #x%s)) \047%s))\n", \
      substr($2, 7, 2), substr($2, 5, 2), substr($2, 3, 2), substr($2, 1, 2), syntax[found]
    printf "(assert-event (equal (rv64-encode-word \047%s) #x%s))\n", syntax[found], $2
  }
  END {
    if (found != count || count == 0) {
      print "Expected " count " disassembly rows and found " found "."
      exit 1
    }
  }
' "$cases" "$work/cases.d" > "$work/gnu-check.lsp"
then
  tail -8 "$work/gnu-check.lsp" >&2
  exit 1
fi

{
  printf '(ld "package.lsp")\n(include-book "rv64/decode")\n(in-package "BOYMOO-ISA")\n'
  cat "$work/gnu-check.lsp"
  cat <<'LISP'
(assert-event (equal (rv64-decode-word 0) '(:undefined)))
(assert-event (equal (rv64-decode-word #xffff0000) '(:undefined)))
(assert-event (equal (rv64-decode-word #xffffffff) '(:undefined)))
(assert-event (equal (rv64-decode-word -1) '(:undefined)))
(assert-event (equal (rv64-decode-word #x100000073) '(:undefined)))
(assert-event (equal (rv64-decode-word #x00000001) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x0000001f) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x0000100f) '(:unsupported)))
(assert-event (equal (rv64-decode-word #xc00022f3) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x30200073) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x000000f3) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x00108073) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x027342b3) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x027372b3) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x027342bb) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x027372bb) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x04011193) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x0201119b) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x4201519b) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x00002063) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x00004023) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x00007003) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x00001067) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x40001033) '(:unsupported)))
(assert-event (equal (rv64-decode-word #x0ff4808f) '(:fence 0 15 15)))
(assert-event (equal (rv64-decode-word #x7310000f) '(:fence 7 3 1)))
(assert-event (equal (rv64-decode-word #x0100000f) '(:fence 0 1 0)))
(assert-event (equal (rv64-encode-word (rv64-decode-word #x0ff4808f)) #x0ff0000f))
(assert-event (equal (rv64-encode-word '(:addi 32 0 0)) nil))
(assert-event (equal (rv64-encode-word '(:beq 0 0 1)) nil))
(assert-event (equal (rv64-decode '(115 0 0)) '(:truncated)))
(assert-event (equal (rv64-decode '(115 0 . 0)) '(:undefined)))
(assert-event (equal (rv64-decode '(115 0 0 256)) '(:undefined)))
(assert-event (equal (rv64-decode '(115 0 0 0 255)) '(:ecall)))
(value-triple :rv64-decode-checked)
(good-bye)
LISP
} > "$work/check.lsp"
(cd "$work" && sh -c "$acl2" < check.lsp) > "$work/check.log" 2>&1
if grep -Eq 'FAILED|ACL2 Error|ABORTING from raw Lisp' "$work/check.log" \
  || ! grep -Eq '(^|[[:space:]]):RV64-DECODE-CHECKED$' "$work/check.log"
then
  printf 'Instruction codec validation failed. See %s/check.log.\n' "$work" >&2
  exit 1
fi

count=$(awk '/^\(assert-event \(equal \(rv64-decode-word / { n++ } END { print n }' "$work/gnu-check.lsp")
printf 'Validated %s GNU instruction samples and the raw encoding checks.\n' "$count"
