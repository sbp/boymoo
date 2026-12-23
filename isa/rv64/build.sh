#!/bin/sh
# Certify the shared and RV64 books from the repository root.
# ACL2 specifies the command that reads each certification script.
# An optional directory argument selects where the copies and logs go.

set -eu

build=${1:-build/isa/rv64/books}
acl2=${ACL2:-acl2}

mkdir -p "$build"
lock=$build/.certifying
if ! mkdir "$lock" 2>/dev/null
then
  printf 'The certification directory is in use: %s.\n' "$build" >&2
  exit 1
fi
trap 'rmdir "$lock"' EXIT
trap 'exit 1' HUP INT TERM

complete=$build/.complete
changed=1
if [ -f "$complete" ]
then
  rm "$complete"
  changed=0
fi

if ! cmp -s isa/package.lsp "$build/package.lsp"
then
  cp isa/package.lsp "$build/package.lsp"
  changed=1
fi

set -- bits/bits memory/memory elf/elf linux/linux \
  rv64/state rv64/decode rv64/execute rv64/syscall rv64/step \
  rv64/load rv64/behaviour

for book
do
  if ! cmp -s "isa/$book.lisp" "$build/$book.lisp"
  then
    mkdir -p "$build/${book%/*}"
    cp "isa/$book.lisp" "$build/$book.lisp"
    changed=1
  fi
done

for book
do
  if [ "$changed" -ne 0 ] || [ ! -s "$build/$book.cert" ]
  then
    changed=1
    rm -f "$build/$book.cert"
    printf '(ld "package.lsp")\n(certify-book "%s" 1)\n(good-bye)\n' "$book" \
      > "$build/$book.in"
    if ! (cd "$build" && sh -c "$acl2" < "$book.in" > "$book.log" 2>&1) \
      || [ ! -s "$build/$book.cert" ]
    then
      printf 'Certification failed for %s. See %s/%s.log.\n' \
        "$book" "$build" "$book" >&2
      exit 1
    fi
    printf 'Certified %s.\n' "$book"
  fi
done

if ! cmp -s isa/package.lsp "$build/package.lsp"
then
  echo 'isa/package.lsp changed during certification.' >&2
  exit 1
fi
for book
do
  if ! cmp -s "isa/$book.lisp" "$build/$book.lisp"
  then
    printf 'isa/%s.lisp changed during certification.\n' "$book" >&2
    exit 1
  fi
done

: > "$complete"
