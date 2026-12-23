# sh vm/native/routines.sh x64|a64|rv64|wasm
# Run from the repository root. Assemble the routines of a target and
# compare them with the bytes in its emitter, vm/TARGET/emit.gamma or
# vm/wasm/link.gamma. A line that writes such bytes ends in the name of
# its source in vm/TARGET/routines. Lines with one name count as one.
# Then see that the emitter refuses a runtime of which one byte differs.
#
# The assembler is that of GNU binutils for the target or, for WebAssembly,
# wat2wasm. On Linux it must be there. A Mac without it assembles the
# routines of x64 and a64 with cc. Its cc has no RV64 or WebAssembly, so
# there the output says that the bytes of those two are not compared.
set -eu
export LC_ALL=C
. vm/native/tools.sh
fail() {
  echo "vm/native/routines.sh: $1" >&2
  exit 1
}

images=$1
emitter=vm/$1/emit.gamma
case $1 in
  x64) flags=--64 prefix=x86_64-linux-gnu ;;
  a64) flags= prefix=aarch64-linux-gnu images='a64 macos' ;;
  rv64) flags='-march=rv64i_zmmul -mno-relax' prefix=riscv64-linux-gnu ;;
  wasm) emitter=vm/wasm/link.gamma ;;
  *) exit 2 ;;
esac
case $1 in
  wasm) assembler=wat2wasm ;;
  "$(machine)") assembler=as ;;
  *) assembler=$prefix-as ;;
esac
missing=
if ! path=$(command -v "$assembler")
then
  case $(uname -s)-$1 in
    Darwin-x64|Darwin-a64) assembler="cc --target=$prefix -c" flags= ;;
    Darwin-*) missing="$assembler is not here, and cc on macOS does not assemble for $1" ;;
    *) fail "$assembler is missing. vm/DETAILS.md lists the tools." ;;
  esac
fi
need_tools
work=$(mktemp -d build/vm/routines.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

sed -n 's/^.*write([^"]*, "\([0-9a-f]*\)") # \([a-z-]*\)$/\2 \1/p' \
  "$emitter" > "$work/emitted"
[ "$(wc -l < "$work/emitted")" -eq "$(grep -c 'write(.*"' "$emitter")" ] ||
  fail "A line of $emitter writes machine code without the name of its source."
for source in "vm/$1/routines/"*
do
  name=${source##*/}
  name=${name%.*}
  sed -n "s/^$name //p" "$work/emitted" | tr -d '\n' > "$work/digits"
  [ -s "$work/digits" ] || fail "$emitter writes nothing with the name of $source."
  bytes=$(($(wc -c < "$work/digits") / 2))
  sed "/^$name /d" "$work/emitted" > "$work/rest"
  mv "$work/rest" "$work/emitted"
  if [ -n "$missing" ]
  then
    echo "$1 $name: its $bytes bytes are NOT COMPARED with $source: $missing."
    continue
  fi
  if [ "$1" = wasm ]
  then
    # A module of one function ends with their number, 1, the length of
    # the body in two bytes, and the body. The emitter keeps its last one.
    length=$((bytes + 1))
    wat2wasm -o "$work/object" "$source"
    tail -c $((length + 3)) "$work/object" | od -An -v -tx1 | tr -d ' \n' > "$work/assembled"
    {
      printf '01%02x%02x' $((length & 127 | 128)) $((length >> 7))
      cat "$work/digits"
      printf 0b
    } > "$work/whole"
    mv "$work/whole" "$work/digits"
  else
    $assembler $flags -o "$work/object" "$source"
    python3 -B vm/native/text.py "$work/object" > "$work/assembled"
  fi
  cmp "$work/assembled" "$work/digits" ||
    fail "$source gives other bytes than $emitter holds, by $assembler."
  echo "$1 $name: $bytes bytes are those of $source, by $assembler"
done
[ ! -s "$work/emitted" ] || fail "$emitter writes machine code that has no source in vm/$1/routines."

# A runtime that differs in one byte must be refused.
for image in $images
do
  runtime=$tools/runtime.$image
  {
    head -c 5000 "$runtime"
    head -c 5001 "$runtime" | tail -c 1 | tr '\000-\377' '\001-\377\000'
    tail -c +5002 "$runtime"
  } > "$work/altered"
  test "$(cmp -l "$runtime" "$work/altered" | wc -l)" -eq 1
  if cat "$work/altered" vm/resource/reverse.vm | run "$tools/emit.$1" > "$work/output" 2> "$work/message"
  then
    fail "The emitter accepted an altered runtime.$image."
  fi
  test ! -s "$work/output"
  grep -q 'runtime differs' "$work/message" || {
    cat "$work/message" >&2
    fail "The emitter failed on an altered runtime.$image for another reason."
  }
  echo "$1: the emitter refuses an altered runtime.$image"
done
