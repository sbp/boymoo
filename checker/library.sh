#!/bin/sh
# Writes the checker's library for checker/build.sh: the define forms of a
# library that the checker needs, which the forms tool selects
# (forms/README.md).  From the root of the repository:
#
#     sh checker/library.sh GROUND STATEMENTS LIBRARY OUT
#
# It writes to OUT, in the order of LIBRARY, each define form of LIBRARY
# that defines a function that STATEMENTS calls, or that a form so written
# calls, and that neither GROUND nor STATEMENTS defines; of two define forms
# of LIBRARY for one function, the later.  A call is the function at the
# head of a term in the body of a definition, at any depth outside a quoted
# constant; the formals of a lambda are not terms.  The forms are written as
# canonical text.  LIBRARY is read first, so that its package statements are
# in force in GROUND and STATEMENTS.  It runs forms/forms.sh on the reference runner, RUNNER or
# build/runner/boymoo-run.  It prints nothing unless something fails, and
# then it exits with status 1.

if [ $# -ne 4 ]
then
  echo 'usage: sh checker/library.sh GROUND STATEMENTS LIBRARY OUT' >&2
  exit 2
fi

if ! sh forms/forms.sh reach "$3" -k "$1" -k "$2" -c "$2" > "$4.tmp"
then
  rm -f "$4.tmp"
  echo "checker/library.sh: the forms tool failed" >&2
  exit 1
fi
mv "$4.tmp" "$4"
