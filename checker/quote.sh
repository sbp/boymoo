# Shell functions for the scripts of checker/ and others that run the
# checker on the reference runner, which read this file with the command
# ".".

# Writes, as a quoted constant, the string whose characters are the bytes
# of the file $1, in the text of spec/formats.md, section 2: the double
# quote is written as a backslash and a double quote, the backslash as two
# backslashes, and every other byte as itself.  sed writes the two escapes,
# which needs a sed that takes lines of any length and every byte, NUL
# among them, and that ends its output with a line feed only if the file
# ends with one, as canonicaliser/canonicalise.sh also needs.
quote() {
  printf '(COMMON-LISP::QUOTE "'
  LC_ALL=C sed -e 's/\\/\\\\/g' -e 's/"/\\"/g' "$1"
  printf '")'
}

# Runs CHECK-FOUR on the runner $RUNNER, with the runner's ground theory,
# the checker's startup definitions and the checker's program text. The
# runner's prelude (-j, runner/README.md) computes length and char: the
# checker reads each input by position with them
# (string-forms, checker/check.lisp). The quoted constants are files for
# spec/ground.txt, the library, the statements, the proofs and the
# library's proofs. An omitted fifth file gives an empty string. The two
# output lines give the verdict and a few words on what failed. A sixth
# argument of --startup-audit selects the audit of initial-world proofs.
run_check() {
    check_function=CHECK-FOUR
    if [ "${6-}" = --startup-audit ]; then
        check_function=CHECK-STARTUP-AUDIT
    fi
    out=$({ printf '(BOYMOO::%s ' "$check_function"
            cat "$1"; printf ' '
            cat "$2"; printf ' '
            cat "$3"; printf ' '
            cat "$4"; printf ' '
            if [ -n "${5-}" ]; then cat "$5"; else printf '(COMMON-LISP::QUOTE "")'; fi
            printf ')\n'; } |
          "$RUNNER" -j -w build/checker/library.statements \
              build/checker/checker.program)
    status=$?
    if [ $status -ne 0 ]; then
        echo "the runner stopped with status $status"
        return $status
    fi
    # The two strings hold no " and no \.
    printf '%s\n' "$out" | sed -n 's/^("\([^"]*\)" "\([^"]*\)")$/\1\
\2/p'
}
