# A shell function for compiler/compile.sh, the tests and
# compiler/model/a64-test.sh, which read this file with the command ".".
# It writes to standard output the bytes of the string that the reference
# runner printed into the file given as its argument.

# The runner prints a string as a double quote, its bytes, a double quote
# and a line feed, with a backslash before each double quote and each
# backslash among the bytes (spec/formats.md, section 2). od writes every
# byte as a number, so that awk never holds a byte of the string, which
# may be any byte from 0 to 255, in a record.
decode_string() {
  od -A n -v -t u1 "$1" \
    | LC_ALL=C awk '
      BEGIN { state = "open" }
      {
        for (i = 1; i <= NF; i++) {
          c = $i + 0
          if (state == "open") {
            if (c != 34) {
              bad = 1
              exit
            }
            state = "byte"
          } else if (state == "byte") {
            if (c == 92) state = "escaped"
            else if (c == 34) state = "closed"
            else printf "%c", c
          } else if (state == "escaped") {
            if (c != 34 && c != 92) {
              bad = 1
              exit
            }
            printf "%c", c
            state = "byte"
          } else if (state == "closed") {
            if (c != 10) {
              bad = 1
              exit
            }
            state = "ended"
          } else {
            bad = 1
            exit
          }
        }
      }
      END { if (bad || state != "ended") exit 1 }
    '
}
