# This check compares the decoder with LLVM's x86-64 disassembler.
# Its library argument names the libLTO from the objdump toolchain.
# The standalone objdump also checks the saved fixed-stride witnesses.

set -eu
export LC_ALL=C

if [ "$#" -ne 3 ]
then
  echo 'usage: sh isa/x64/validation/decode/check-corpus.sh NATIVE-BUILD BUILD-DIRECTORY LIBLTO' >&2
  exit 2
fi

native_build=$1
work=$2
library=$3
source=isa/x64/validation/decode
mkdir -p "$work"

sh "$native_build" -e BOYMOO-ISA::X64-CORPUS-MAIN -h 384 -o "$work/model" \
  isa/package.lsp isa/bits/bits.lisp isa/x64/decode.lisp "$source/corpus.lisp"
clang -std=c11 -O3 -Wall -Wextra -Werror "$source/corpus.c" -o "$work/corpus"

status=0
"$work/corpus" "$work/model" "$work" "$library" || status=$?
if [ "$status" -gt 1 ]
then
  exit "$status"
fi

{
  printf '.text\n.globl _decoder_cases\n_decoder_cases:\n'
  printf '.incbin "%s"\n' "$work/sample-cases.bin"
} > "$work/sample-cases.s"
clang -arch x86_64 -c "$work/sample-cases.s" -o "$work/sample-cases.o"
objdump -d --x86-asm-syntax=intel --disassemble-zeroes "$work/sample-cases.o" \
  > "$work/objdump.txt"
"$work/corpus" --objdump "$work" < "$work/objdump.txt"
exit "$status"
