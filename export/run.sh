#!/bin/sh
# The exporter of PLAN.md, step 2.  Run from the root of the repository:
#
#     sh export/run.sh [-j N] [-o DIR] [BOOK ...]
#     sh export/run.sh -l [-o DIR]
#     sh export/run.sh -b [-j N] [-o DIR] [BOOK ...]
#     sh export/run.sh -m [-j N] [-o DIR] [BOOK ...]
#
# It needs acl2 (ACL2 8.7 with its distributed books), python3, timeout,
# xargs and the usual POSIX tools on the PATH, and stops at once under
# any other version of ACL2 (checks/version.lsp).  For ACL2's built-in
# library and for each book named, or each book of export/books.txt if
# none is, it writes, under DIR, which is build/export unless -o names
# another, the statements, the program text, the prover's aids and the
# notes, has ACL2 read each file back (export/readback.lsp), and writes
# DIR/books.list, the books named.  Then export/measure.py reads every
# file with checks/reader.py, writing a line for each into DIR/reader.txt,
# and counts and measures them; the script writes DIR/summary.txt: the
# number of statements of each kind, the size in bytes of each file,
# which books were exported and confirmed, and why each of the others was
# not.  It runs N processes of ACL2 at a time, and N processes of Python,
# 2 unless -j gives N.
#
# With -l it only exports the library, and with -b only the books, not the
# library, which export/book.sh :library must have written; with either it
# reads nothing, and exits with status 1 if something named was not
# exported: its statements are missing, or its run of ACL2 did not end
# with status 0.  With -m it exports nothing, and only reads
# and measures what DIR holds, writing reader.txt and summary.txt into the
# directory BOYMOO_SCRATCH if that is set, as the commit suite
# (suite/README.md) sets it, and otherwise into DIR; it exits with status 1
# unless checks/reader.py read every file and every book was exported and
# confirmed.

usage() {
  echo "usage: sh export/run.sh [-l | -b | -m] [-j N] [-o DIR] [BOOK ...]" >&2
  exit 2
}

mode=all
jobs=2
dir=build/export
while getopts lbmj:o: option
do
  case $option in
    l)
      mode=library
      ;;
    b)
      mode=books
      ;;
    m)
      mode=measure
      ;;
    j)
      jobs=$OPTARG
      ;;
    o)
      dir=${OPTARG%/}
      ;;
    *)
      usage
      ;;
  esac
done
shift $((OPTIND - 1))
[ "$jobs" -gt 0 ] 2> /dev/null || usage

# No two runs of this script write DIR at once: each holds the lock DIR/run
# (export/lock.sh) to its end, and export/book.sh holds each book's own.
. export/lock.sh
lock_directory "$dir/run"

EXPORT_LIBRARY=$dir/library
EXPORT_BOOKS_DIR=$dir/books
export EXPORT_LIBRARY EXPORT_BOOKS_DIR

# The books, one name on each line.
books() {
  if [ $# -gt 0 ]
  then
    printf '%s\n' "$@"
  else
    sed 's/#.*//; s/[[:space:]]*$//; /^$/d' export/books.txt
  fi
}

# Reads and measures every file of the library and of the books named in
# the file $1, and writes into the directory $2 reader.txt and
# summary.txt, whose first line is $3.  Returns status 1 unless every
# file was read and every book exported and confirmed.
measure() {
  python3 export/measure.py -j "$jobs" -d "$dir" -r "$2/reader.txt" $(cat "$1") \
    > "$2/measure.txt"
  reader=$?
  {
    version=$(grep -a -m 1 -o 'ACL2 Version [0-9.]*' "$dir/library.log")
    echo "$3 with $version"
    echo
    cat "$2/measure.txt"
    echo
    if [ $reader -eq 0 ]
    then
      echo "checks/reader.py read every file"
    elif grep -q '^FAIL' "$2/reader.txt"
    then
      echo "checks/reader.py refused:"
      grep '^FAIL' "$2/reader.txt"
    else
      echo "export/measure.py failed"
    fi
  } > "$2/summary.txt"
  cat "$2/summary.txt"
  [ $reader -eq 0 ] \
    && ! grep -q -e 'NOT CONFIRMED' -e '^not exported: ' -e '^not confirmed: ' "$2/measure.txt"
}

# Whether the files whose prefix is $1 were exported: the statements are
# there, and export/book.sh recorded no status but 0 in the log.
exported() {
  [ -f "$1.statements" ] && ! grep -q '^(exit ' "$1.log"
}

if [ "$mode" = library ]
then
  sh export/book.sh :library || exit $?
  if ! exported "$dir/library"
  then
    echo "the library was not exported (see $dir/library.log)"
    exit 1
  fi
  exit 0
fi

if [ "$mode" = measure ]
then
  out=${BOYMOO_SCRATCH:-$dir}
  out=${out%/}
  mkdir -p "$out" || exit 2
  books "$@" > "$out/measure.list"
  measure "$out/measure.list" "$out" "sh export/run.sh -m, run on $(date +%Y-%m-%d)"
  exit $?
fi

mkdir -p "$dir/books" || exit 2
books "$@" > "$dir/books.list"

# The library is exported first, and export/book.sh writes
# build/export/ground-fns.lsp, the functions that the ground theory
# defines, before any book is exported.  Under any version of ACL2 but the
# one that checks/version.lsp names, export/book.sh stops at once with
# status 3, and so does this script.
start=$(date +%s)
if [ "$mode" = all ]
then
  sh export/book.sh :library || exit $?
fi

# The book build/outer, of checks/run.sh, includes a book locally and so
# holds a package that ACL2 keeps hidden.  It is certified here as there.
if grep -q '^build/outer$' "$dir/books.list"
then
  rm -f build/hidden.* build/outer.*
  # Each copy keeps its source's time, which its certificate records, so
  # that the certificate is the same bytes whenever the source is.
  cp -p checks/hidden.lisp build/hidden.lisp
  cp -p checks/outer.lisp build/outer.lisp
  timeout 600 acl2 < checks/hidden.lsp > build/hidden.log 2>&1
  timeout 600 acl2 < checks/outer.lsp > build/outer.log 2>&1
fi

# The book export/choice.lisp holds two cases that no certified book of
# ACL2's distribution keeps in its world.
if grep -q '^build/choice$' "$dir/books.list"
then
  rm -f build/choice.*
  cp -p export/choice.lisp build/choice.lisp
  echo '(certify-book "build/choice" 0 nil)' \
    | timeout 600 acl2 > build/choice.log 2>&1
fi

if [ "$jobs" -eq 1 ]
then
  while IFS= read -r book <&3
  do
    sh export/book.sh "$book" 3<&-
  done 3< "$dir/books.list"
else
  xargs -n 1 -P "$jobs" sh export/book.sh < "$dir/books.list"
fi
end=$(date +%s)

if [ "$mode" = books ]
then
  failed=0
  while read -r book
  do
    if ! exported "$dir/books/$book"
    then
      echo "not exported: $book (see $dir/books/$book.log)"
      failed=1
    fi
  done < "$dir/books.list"
  echo "sh export/run.sh -b: $(wc -l < "$dir/books.list" | tr -d ' ') books in $((end - start)) seconds"
  exit $failed
fi

measure "$dir/books.list" "$dir" "sh export/run.sh, run on $(date +%Y-%m-%d) in $((end - start)) seconds"
exit 0
