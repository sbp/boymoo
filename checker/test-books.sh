#!/bin/sh
# The checkers on exported books, from the root of the repository:
#
#   sh checker/test-books.sh BOOK...
#   sh checker/test-books.sh -r BOOK...
#
# Each BOOK is a name of export/books.txt, whose statements export/run.sh
# wrote to build/export/books/BOOK.statements. The checker starts with
# spec/ground.txt and build/export/library.statements. For each BOOK:
#
#   - three tools that write a skip for each obligation, checker/skips.py,
#     checker-js/skips.js and the forms tool (sh forms/forms.sh skips),
#     must write texts with the same canonical text
#     (canonicaliser/canonicalise.sh), each of which the canonicaliser
#     reads;
#   - the JavaScript checker under node (checker-js/check.sh), given the
#     skips of checker/skips.py, and the compiled checker,
#     build/compiler/checker, given those of the forms tool, must give the
#     same verdict, and the compiled checker that one line alone.
#
# With -r, for each BOOK, the checker of checker/ on the reference runner
# (checker/quote.sh), the JavaScript checker and the compiled checker, each
# given the skips of checker/skips.py, must give the same verdict, and the
# compiled checker that one line alone.  checker/runner-books.txt names the
# books that the tests give it.
#
# checker/skips.py runs once for all the books, so that it reads the library
# once.  It prints a line for each BOOK that fails and a last line that says
# whether all passed, and exits with status 1 if any failed.  It writes what
# each tool and checker gave to BOYMOO_SCRATCH, or to
# build/checker/test-books/.  It first builds what it uses: the compiled
# checker, with compiler/build-checker.sh, which builds the checker; and
# with -r, the runner, or uses the one that RUNNER names.  Under the commit
# suite (suite/README.md), which sets BOYMOO_SUITE, the suite has built
# them.  It needs node and python3.

export LC_ALL=C

runner=0
if [ "${1-}" = -r ]
then
  runner=1
  shift
fi
if [ $# -eq 0 ]
then
  echo 'usage: sh checker/test-books.sh [-r] BOOK...' >&2
  exit 2
fi

work=${BOYMOO_SCRATCH:-build/checker/test-books}
work=${work%/}
mkdir -p "$work/q" "$work/books" || exit 2
: > "$work/empty"

if [ -z "${BOYMOO_SUITE-}" ]
then
  if [ $runner -eq 1 ] && [ -z "${RUNNER-}" ]
  then
    make -s -f runner/Makefile > /dev/null || exit 2
  fi
  if ! sh compiler/build-checker.sh > "$work/build-checker.log" 2>&1
  then
    cat "$work/build-checker.log" >&2
    exit 2
  fi
fi
RUNNER=${RUNNER:-build/runner/boymoo-run}

library=build/export/library.statements
if [ ! -s "$library" ]
then
  echo "checker/test-books.sh: no $library; run sh export/run.sh" >&2
  exit 2
fi

. compiler/frame.sh
startup=$work/startup
{ cat spec/ground.txt && printf '\n' && cat "$library"; } > "$startup" || exit 2
frame_field "$startup" > "$work/ground.frame"
frame_field "$work/empty" > "$work/library.frame"
if [ $runner -eq 1 ]
then
  . checker/quote.sh
  quote "$startup" > "$work/q/ground"
  quote "$work/empty" > "$work/q/library"
  quote "$work/empty" > "$work/q/library-proofs"
fi

# Each book's files are named by its number among the arguments.
printf '%s\n' "$@" > "$work/books.list"
n=0
bad=0
set --
while read -r book
do
  n=$((n + 1))
  statements=build/export/books/$book.statements
  if [ -f "$statements" ]
  then
    set -- "$@" "$statements" "$work/books/$n.py"
  fi
done < "$work/books.list"
if [ $# -gt 0 ] && ! python3 checker/skips.py "$library" "$@" 2> "$work/skips.err"
then
  echo "  checker/skips.py failed:"
  sed 's/^/    /' "$work/skips.err"
  bad=1
fi

if [ $runner -eq 1 ]
then
  printf 'book\treference runner\tchecker-js\tcompiled\n' > "$work/verdicts"
else
  printf 'book\tchecker-js\tcompiled\n' > "$work/verdicts"
fi

# The loop reads the list from descriptor 3, so that no command in it can
# read the list from its standard input.
n=0
while read -r book <&3
do
  n=$((n + 1))
  statements=build/export/books/$book.statements
  if [ ! -f "$statements" ]
  then
    echo "  $book: not exported"
    bad=$((bad + 1))
    continue
  fi
  b=$work/books/$n
  failure=
  proofs=$b.py

  if [ $runner -eq 0 ]
  then
    # The three texts of skips.
    node checker-js/skips.js "$library" "$statements" > "$b.js" 2> "$b.js.err" \
      || failure="checker-js/skips.js failed"
    sh forms/forms.sh skips -k "$library" "$statements" > "$b.forms" 2> "$b.forms.err" \
      || failure="${failure:+$failure; }the forms tool failed"
    # Equal bytes have equal canonical text: the canonicaliser reads each
    # text that differs from the first.
    for t in py js forms
    do
      if [ "$t" = py ] || ! cmp -s "$b.py" "$b.$t"
      then
        sh canonicaliser/canonicalise.sh -p "$library" -p "$statements" "$b.$t" \
          > "$b.$t.canonical" 2> "$b.$t.canonical.err" \
          || failure="${failure:+$failure; }the canonicaliser does not read the skips of $t"
      else
        cp "$b.py.canonical" "$b.$t.canonical"
      fi
    done
    if ! cmp -s "$b.py.canonical" "$b.js.canonical" || ! cmp -s "$b.py.canonical" "$b.forms.canonical"
    then
      failure="${failure:+$failure; }the three tools write skips with different canonical texts"
    fi
    proofs=$b.forms
  fi

  # The verdicts.
  if [ $runner -eq 1 ]
  then
    quote "$statements" > "$work/q/statements"
    quote "$b.py" > "$work/q/proofs"
    one=$(run_check "$work/q/ground" "$work/q/library" "$work/q/statements" "$work/q/proofs" \
      "$work/q/library-proofs" | sed -n 1p)
  fi
  two=
  if BOYMOO_GROUND="$startup" sh checker-js/check.sh "$work/empty" "$statements" "$b.py" "$work/empty" node \
    > "$b.checker-js" 2> "$b.checker-js.err"
  then
    two=$(sed -n 1p "$b.checker-js")
  fi
  {
    cat "$work/ground.frame" "$work/library.frame"
    frame_field "$statements"
    frame_field "$proofs"
    frame_field "$work/empty"
  } | build/compiler/checker > "$b.compiled" 2> "$b.compiled.err"
  compiled_status=$?
  three=$(sed -n 1p "$b.compiled")
  printf '%s\n' "$two" > "$b.expected"
  if [ $runner -eq 1 ]
  then
    printf '%s\t%s\t%s\t%s\n' "$book" "$one" "$two" "$three" >> "$work/verdicts"
    if [ -z "$one" ] || [ "$one" != "$two" ] || [ $compiled_status -ne 0 ] ||
       ! cmp -s "$b.compiled" "$b.expected"
    then
      failure="${failure:+$failure; }the reference runner gives \"$one\", checker-js \"$two\", the compiled checker \"$three\" (status $compiled_status)"
    fi
  else
    printf '%s\t%s\t%s\n' "$book" "$two" "$three" >> "$work/verdicts"
    if [ -z "$two" ] || [ $compiled_status -ne 0 ] || ! cmp -s "$b.compiled" "$b.expected"
    then
      failure="${failure:+$failure; }checker-js gives \"$two\", the compiled checker \"$three\" (status $compiled_status)"
    fi
  fi

  if [ -n "$failure" ]
  then
    echo "  $book: $failure"
    bad=$((bad + 1))
  fi
done 3< "$work/books.list"

if [ $bad -eq 0 ] && [ $runner -eq 1 ]
then
  echo "the reference runner, checker-js and the compiled checker give the same verdict on all $n books"
elif [ $bad -eq 0 ]
then
  echo "the three tools write the same skips, and checker-js and the compiled checker give the same verdict, on all $n books"
else
  echo "FAILED on $bad of $n books"
  exit 1
fi
