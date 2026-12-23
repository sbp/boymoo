#!/bin/sh
# Certify the A64 books, check them with ACL2 Light, or build the simulator.

set -efu

mode=${1:-certify}
compiler_sources=${2-}
build=${A64_BUILD:-build/isa/a64}
set -- isa/package.lsp \
  isa/bits/bits.lisp isa/memory/memory.lisp isa/elf/elf.lisp isa/linux/linux.lisp \
  isa/a64/state.lisp isa/a64/decode.lisp isa/a64/darwin.lisp \
  isa/a64/system.lisp isa/a64/macho.lisp isa/a64/exec.lisp isa/a64/run.lisp \
  isa/a64/behaviour.lisp isa/a64/native-validation.lisp

case $mode in
  light)
    if [ -n "$compiler_sources" ]
    then
      set -- "$@" "$compiler_sources/package.lsp" "$compiler_sources/a64.lisp" \
        "$compiler_sources/sha256.lisp" "$compiler_sources/linux.lisp" \
        "$compiler_sources/macos.lisp" isa/a64/assembler.lisp \
        isa/a64/assembler-exec.lisp isa/a64/writer.lisp
    fi
    exec sh isa/light.sh "$@"
    ;;
  native|measure)
    mkdir -p "$build"
    if [ "$mode" = measure ]
    then
      entry=BOYMOO-ISA::A64-MEASURED-MAIN
      output=measured-simulator
    else
      entry=BOYMOO-ISA::A64-MAIN
      output=simulator
    fi
    exec sh isa/native.sh -e "$entry" \
      -h "${A64_SIMULATOR_HEAP:-128}" -o "$build/$output" "$@"
    ;;
  certify)
    ;;
  *)
    echo "usage: sh isa/a64/build.sh [certify|light|native|measure] [COMPILER-SOURCES]" >&2
    exit 2
    ;;
esac

acl2=${ACL2:-acl2}
work=$build/books
for source
do
  destination=$work/${source#isa/}
  mkdir -p "$(dirname "$destination")"
  cp "$source" "$destination"
done
shift

# Certify one book in the world with one or both packages defined.
certify_book() {
  book=$1
  world=$2
  {
    printf '(ld "package.lsp")\n'
    if [ "$world" -eq 2 ]
    then
      printf '(ld "../compiler/package.lsp")\n'
    fi
    printf '(certify-book "%s" %s)\n(good-bye)\n' "$book" "$world"
  } > "$work/$book.certify.in"
  if (cd "$work" && $acl2 < "$book.certify.in" > "$book.certify.log") \
    && test -f "$work/$book.cert" \
    && grep -q '^\* Step 4:  Write the certificate for' "$work/$book.certify.log" \
    && ! grep -Fq '******** FAILED ********' "$work/$book.certify.log"
  then
    printf 'certified %s\n' "$book"
  else
    echo "certification failed: $work/$book.certify.log" >&2
    exit 1
  fi
}

for source
do
  name=${source#isa/}
  certify_book "${name%.lisp}" 1
done

if [ -n "$compiler_sources" ]
then
  mkdir -p "$build/compiler"
  cp "$compiler_sources/package.lsp" "$build/compiler/"
  for name in a64 sha256 linux macos
  do
    cp "$compiler_sources/$name.lisp" "$build/compiler/"
    certify_book "../compiler/$name" 2
  done
  for name in assembler assembler-exec writer
  do
    cp "isa/a64/$name.lisp" "$work/a64/"
    certify_book "a64/$name" 2
  done
  if [ "$(uname -s)" = Darwin ]
  then
    sh isa/a64/test-decode.sh "$compiler_sources"
  else
    echo 'skip: the comparison of the decoder with clang and objdump needs macOS'
  fi
fi
