#!/bin/sh

# From the repository root, certify the decoder and its correspondence
# to the compiler assembler. Compare the decoder cases with clang and
# objdump. The optional argument names the compiler source directory.

set -eu
LC_ALL=C
export LC_ALL

out=build/isa/a64
compiler_sources=${1:-compiler}
mkdir -p "$out"
work=$(mktemp -d "$out/decode-check.XXXXXX")
mkdir -p "$work/isa/bits" "$work/isa/a64" "$work/compiler" "$work/tmp"
TMPDIR=$PWD/$work/tmp
export TMPDIR

cases=isa/a64/decode-cases.txt
{
  printf '.text\n'
  awk -F '|' '!/^#/ && NF == 3 { print $1 }' "$cases"
} > "$work/cases.s"

clang -arch arm64 -c "$work/cases.s" -o "$work/cases.o"
objdump -d -M no-aliases "$work/cases.o" > "$work/cases.dump"

awk -v assertions="$work/assertions.lsp" '
  FILENAME == ARGV[1] {
    if ($0 ~ /^#/ || NF == 0) next
    if (split($0, fields, "|") != 3) {
      printf "Invalid decoder case on line %d.\n", FNR
      failed = 1
      next
    }
    allowed[++cases] = fields[2]
    expected[cases] = fields[3]
    source_line[cases] = FNR
    next
  }
  $1 ~ /^[[:xdigit:]]+:$/ && length($2) == 8 && $2 ~ /^[[:xdigit:]]+$/ {
    ++row
    if (!index("/" allowed[row] "/", "/" $3 "/")) {
      printf "Case line %d disassembled as %s. Expected %s.\n",
             source_line[row], $3, allowed[row]
      failed = 1
      next
    }
    result = expected[row]
    gsub(/@word/, "#x" $2, result)
    printf "(assert-event (equal (a64-decode #x%s) (quote %s)))\n",
           $2, result > assertions
  }
  END {
    if (row != cases || cases == 0) {
      printf "Disassembled %d instructions for %d cases.\n", row, cases
      failed = 1
    }
    exit failed
  }
' "$cases" "$work/cases.dump" >&2

cp isa/package.lsp "$work/isa/package.lsp"
cp isa/bits/bits.lisp "$work/isa/bits/"
cp isa/a64/decode.lisp isa/a64/decode-sweep.lisp isa/a64/assembler.lisp "$work/isa/a64/"
cp "$compiler_sources/package.lsp" "$compiler_sources/a64.lisp" "$work/compiler/"

{
  printf '%s\n' '(set-guard-checking :none)' '(in-package "BOYMOO-ISA")'
  cat "$work/assertions.lsp"
  cat <<'ACL2'
(assert-event
 (let* ((items '((:label "start")
                 (:adr-far 3 "target")
                 (:cmp 31 5)
                 (:subs 5 31 7)
                 (:b "target")
                 (:bytes "A")
                 (:label "target")
                 (:adr-far 31 "start")
                 (:svc 128)))
        (chars (coerce (boymoo-compiler::a64-bytes items) 'list)))
   (and (equal (a64-decode-emitted-pair chars)
               '((:adrp 3 0) (:add-imm 64 3 3 32)))
        (equal (a64-decode-emitted-pair (nthcdr 8 chars))
               '((:ands-reg 64 31 31 31 :lsl 0) (:ccmp-reg 64 31 31 1 8)))
        (equal (a64-decode-emitted-pair (nthcdr 16 chars))
               '((:movz 64 5 7 0) (:subs-reg 64 5 31 5 :lsl 0)))
        (equal (a64-decode (a64-assembler-read-word (nthcdr 24 chars))) '(:b 8))
        (equal (a64-decode-emitted-pair (nthcdr 32 chars))
               '((:adrp 31 0) (:orr-reg 64 31 31 31 :lsl 0)))
        (equal (a64-decode (a64-assembler-read-word (nthcdr 40 chars)))
               '(:svc 128)))))
(value-triple :a64-decode-validation-passed)
ACL2
} > "$work/validate.lsp"

cat > "$work/check.lsp" <<'ACL2'
(ld "isa/package.lsp")
(certify-book "isa/bits/bits" 1)
:u
(certify-book "isa/a64/decode" 1)
:u
(certify-book "isa/a64/decode-sweep" 1)
:u
(ld "compiler/package.lsp")
(certify-book "compiler/a64" 2)
:u
(certify-book "isa/a64/assembler" 2)
:u
(include-book "isa/a64/assembler")
(ld "validate.lsp" :ld-error-action :error)
(good-bye)
ACL2

# ACL2 is a command and may include arguments.
set -- ${ACL2:-acl2}
if (cd "$work" && "$@" < check.lsp > acl2.log 2>&1) \
  && test -s "$work/isa/a64/decode.cert" \
  && test -s "$work/isa/a64/decode-sweep.cert" \
  && test -s "$work/isa/a64/assembler.cert" \
  && awk '/ :A64-DECODE-VALIDATION-PASSED$/ {passed = 1}
          END {exit !passed}' "$work/acl2.log"
then
  count=$(awk 'END { print NR }' "$work/assertions.lsp")
  printf '%s\n' 'ACL2 certified the decoder, sweep driver and assembler correspondence.'
  printf '%s decoder cases agreed with clang and objdump.\n' "$count"
else
  printf 'Decoder validation failed. See %s/acl2.log.\n' "$work" >&2
  exit 1
fi
