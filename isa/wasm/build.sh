#!/bin/sh
# Certifies the WebAssembly theory into build/isa/wasm/acl2.
# With --files, prints the package and books in their ACL2 Light order.

set -eu

books='bits/bits
wasm/module-syntax
wasm/module-decode
wasm/module-validate
wasm/module-validation-regions
wasm/module-encode
wasm/module-check
wasm/module-encode-check
wasm/memory
wasm/state
wasm/numeric
wasm/wasi
wasm/exec
wasm/exec-effects
wasm/module-soundness
wasm/module-runtime-typing
wasm/module-call-soundness
wasm/module-control-soundness
wasm/module-activation-typing
wasm/host
wasm/writer
wasm/module-exec-check
wasm/simulator
wasm/exec-limit-check'

if [ "$#" -eq 1 ] && [ "$1" = --files ]
then
  printf '%s\n' isa/package.lsp
  for book in $books
  do
    printf 'isa/%s.lisp\n' "$book"
  done
  exit 0
fi
if [ "$#" -ne 0 ]
then
  printf '%s\n' 'Usage: sh isa/wasm/build.sh [--files]' >&2
  exit 2
fi

directory=build/isa/wasm/acl2
acl2_command=${ACL2:-acl2}
mkdir -p "$directory"

stale=0
if [ ! -f "$directory/complete" ]
then
  stale=1
fi
rm -f "$directory/complete"
if ! cmp -s isa/package.lsp "$directory/package.lsp"
then
  cp isa/package.lsp "$directory/package.lsp"
  stale=1
fi

for book in $books
do
  source=isa/$book.lisp
  destination=$directory/$book.lisp
  certificate=$directory/$book.cert
  log=$book.out
  if [ ! -f "$source" ]
  then
    printf 'Missing book %s\n' "$source" >&2
    exit 1
  fi
  if ! cmp -s "$source" "$destination"
  then
    mkdir -p "$(dirname "$destination")"
    cp "$source" "$destination"
    stale=1
  fi
  if [ "$stale" -eq 1 ] || [ ! -f "$certificate" ]
  then
    rm -f "$certificate"
    if ! (
      cd "$directory"
      printf '(ld "package.lsp")\n(certify-book "%s" 1)\n(good-bye)\n' "$book" \
        | sh -c "$acl2_command" > "$log" 2>&1
    ) || [ ! -f "$certificate" ]
    then
      printf 'ACL2 did not certify %s. See %s/%s.\n' "$source" "$directory" "$log" >&2
      exit 1
    fi
    stale=1
  fi
done

: > "$directory/complete"
printf '%s\n' 'Certified the WebAssembly theory.'
