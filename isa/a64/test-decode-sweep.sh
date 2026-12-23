#!/bin/sh

# Run the A64 decoder sweep with Clang, LLVM objdump and the compiled
# decoder. The work directory holds the input corpus and both reports.

set -eu
LC_ALL=C
export LC_ALL

out=build/isa/a64
mkdir -p "$out"
work=$(mktemp -d "$out/decode-sweep.XXXXXX")
mkdir -p "$work/tmp"
TMPDIR=$PWD/$work/tmp
export TMPDIR
printf 'Decoder sweep files are in %s.\n' "$work"

clang -std=c11 -O2 -Wall -Wextra -Werror isa/a64/decode-sweep.c -o "$work/sweep"
"$work/sweep" generate "$work/words.bin" > "$work/corpus.txt"
printf '.text\n.incbin "%s/words.bin"\n' "$work" > "$work/corpus.s"
clang -arch arm64 -c "$work/corpus.s" -o "$work/corpus.o"

objdump -d "$work/corpus.o" > "$work/corpus.dump"
"$work/sweep" normalize "$work/words.bin" "$work/corpus.dump" \
  "$work/reference.bin" "$work/profile-refusals.tsv"

sh isa/native.sh -e BOYMOO-ISA::A64-SWEEP-MAIN \
  -o "$work/native-sweep" -h 256 isa/package.lsp isa/bits/bits.lisp \
  isa/a64/decode.lisp isa/a64/decode-sweep.lisp
"$work/native-sweep" < "$work/reference.bin" > "$work/differences.bin"
"$work/sweep" report "$work/corpus.dump" "$work/differences.bin" > "$work/disagreements.tsv"
