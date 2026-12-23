# This test assembles x86-64 instructions with clang and compares the
# instruction syntax and lengths decoded from objdump's bytes. Run it
# from the repository root after certifying the decoder. BOOKS is the
# directory containing package.lsp and the certified x64/decode book.
# ACL2 names the ACL2 command. The optional second argument selects
# the directory for the assembly, object, disassembly and ACL2 log.
# A third argument names the Alpha x86-64 seed for a length and coverage
# check of its entire instruction stream.

set -eu
export LC_ALL=C

books=${1:?usage: sh isa/x64/test-decode.sh BOOKS [WORK [SEED]]}
work=${2:-build/isa/x64/decode-validation}
seed=${3-}
cases=isa/x64/decode-cases.txt
acl2_command=${ACL2:-acl2}

mkdir -p "$work"
work=$(cd "$work" && pwd)

awk -F ' *[|] *' '
  BEGIN {
    print ".intel_syntax noprefix"
    print ".text"
  }
  /^#/ || NF == 0 { next }
  NF != 3 { exit 1 }
  {
    printf "_x64_decode_case_%d:\n  %s\n", ++n, $1
    if ($2 != "-")
      printf "  .space %s, 0x90\n1:\n  nop\n", $2
  }
' "$cases" > "$work/cases.s"

clang -arch x86_64 -c "$work/cases.s" -o "$work/cases.o"
objdump -d "$work/cases.o" > "$work/cases.dis"

awk '
  BEGIN {
    print "(in-package \"BOYMOO-ISA\")"
  }
  NR == FNR {
    if ($0 !~ /^#/ && NF) {
      split($0, columns, / *[|] */)
      expected[++count] = columns[3]
    }
    next
  }
  /^[[:xdigit:]]+ <_x64_decode_case_[0-9]+>:/ {
    id = $2
    sub(/^<_x64_decode_case_/, "", id)
    sub(/>:$/, "", id)
    next
  }
  id && $1 ~ /^[[:xdigit:]]+:$/ {
    if (!(id in expected) || seen[id]++)
      exit 1
    for (i = 2; i <= NF && $i ~ /^[[:xdigit:]][[:xdigit:]]$/; i++)
      bytes[i] = $i
    if (i == 2)
      exit 1
    printf ";; %s\n", $0
    printf "(assert-event (equal (mv-list 3 (x64-decode (quote ("
    for (j = 2; j < i; j++)
      printf "#x%s ", bytes[j]
    printf "#x0f #x0b)))) (quote (:ok %s %d))))\n", expected[id], i - 2
    id = 0
  }
  END {
    for (i = 1; i <= count; i++)
      if (!seen[i]) {
        exit 1
      }
    printf "(value-triple %d)\n", count
  }
' "$cases" "$work/cases.dis" > "$work/cases.lsp"

if [ -n "$seed" ]
then
  # The seed has program headers and no section headers. Put the bytes
  # from its entry through the end of its executable segment in an
  # object. Symbols bound the dispatch table at entry offsets 52 to 83.
  od -An -v -t u1 "$seed" \
    | awk '
      {
        for (i = 1; i <= NF; i++)
          byte[count++] = $i + 0
      }
      function le(offset, size, i, value) {
        value = 0
        for (i = size - 1; i >= 0; i--)
          value = value * 256 + byte[offset + i]
        return value
      }
      END {
        if (count < 64 || byte[0] != 127 || byte[1] != 69 || byte[2] != 76 ||
            byte[3] != 70 || byte[4] != 2 || byte[5] != 1 || le(18, 2) != 62)
          exit 1
        entry = le(24, 8)
        head = le(32, 8)
        size = le(54, 2)
        headers = le(56, 2)
        if (size < 56 || head + size * headers > count)
          exit 1
        start = end = 0
        for (i = 0; i < headers; i++) {
          field = head + i * size
          offset = le(field + 8, 8)
          address = le(field + 16, 8)
          filesz = le(field + 32, 8)
          if (le(field, 4) == 1 && le(field + 4, 4) % 2 &&
              address <= entry && entry < address + filesz) {
            start = offset + entry - address
            end = offset + filesz
            break
          }
        }
        if (end > count || end - start <= 84)
          exit 1
        print ".text"
        print "_x64_seed_entry:"
        for (i = start; i < end; i++) {
          if (i == start + 52)
            print "_x64_seed_dispatch:"
          if (i == start + 84)
            print "_x64_seed_after_dispatch:"
          printf ".byte %d\n", byte[i]
        }
      }
    ' > "$work/seed.s"

  clang -arch x86_64 -c "$work/seed.s" -o "$work/seed.o"
  objdump -d "$work/seed.o" > "$work/seed.dis"

  awk '
    NR == FNR {
      if ($1 == "_x64_seed_dispatch:")
        inside_table = 1
      if ($1 == "_x64_seed_after_dispatch:")
        inside_table = 0
      if ($1 == ".byte" && !inside_table)
        expected++
      next
    }
    $2 == "<_x64_seed_entry>:" || $2 == "<_x64_seed_after_dispatch>:" {
      code = 1
      next
    }
    $2 == "<_x64_seed_dispatch>:" {
      code = 0
      next
    }
    code && $1 ~ /^[[:xdigit:]]+:$/ {
      printf ";; %s\n", $0
      printf "(assert-event (mv-let (status instruction length) (x64-decode (quote ("
      for (i = 2; i <= NF && $i ~ /^[[:xdigit:]][[:xdigit:]]$/; i++)
        printf "#x%s ", $i
      bytes_used = i - 2
      if (!bytes_used)
        exit 1
      printf "#x0f #x0b))) (and (eq status :ok) (consp instruction) (equal length %d))))\n", bytes_used
      decoded += bytes_used
    }
    END {
      if (decoded != expected || !decoded)
        exit 1
    }
  ' "$work/seed.s" "$work/seed.dis" >> "$work/cases.lsp"
fi

cat >> "$work/cases.lsp" <<'ACL2'
(assert-event (equal (mv-list 3 (x64-decode nil))
                     '(:need-more nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x48 #x8b #x04)))
                     '(:need-more nil 0)))
(assert-event (equal (mv-list 3 (x64-decode (make-list 15 :initial-element #x48)))
                     '(:overlong nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x0f #x0b)))
                     '(:invalid nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x48 #x8d #xc0)))
                     '(:invalid nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x0f . 5)))
                     '(:invalid nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x100)))
                     '(:invalid nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x67 #x90)))
                     '(:unsupported nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#xf3 #x90)))
                     '(:unsupported nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x48 #x49 #x90)))
                     '(:unsupported nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x66)))
                     '(:need-more nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x66 #x50)))
                     '(:unsupported nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x66 #x0f #x80)))
                     '(:unsupported nil 0)))
(assert-event (equal (mv-list 3 (x64-decode '(#x66 #xff #xd0)))
                     '(:unsupported nil 0)))
(value-triple :x64-decode-validated)
ACL2

(
  cd "$books"
  {
    printf '(ld "package.lsp" :ld-error-action :error)\n'
    printf '(include-book "x64/decode")\n'
    printf '(ld "%s/cases.lsp" :ld-error-action :error)\n' "$work"
    printf '(good-bye)\n'
  } | $acl2_command > "$work/acl2.log"
)

if ! grep -Eq '(^|[[:space:]]):X64-DECODE-VALIDATED$' "$work/acl2.log"
then
  tail -25 "$work/acl2.log" >&2
  exit 1
fi

count=$(awk '/^\(assert-event/ { n++ } END { print n }' "$work/cases.lsp")
printf '%s decoder checks passed.\n' "$count"
