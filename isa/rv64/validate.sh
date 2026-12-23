#!/bin/sh
# Compare the RV64 seed in the simulator with the native macOS seed.
# Run from the repository root. Pass both seed files and the simulator.

set -eu

if [ "$#" -ne 3 ] && [ "$#" -ne 5 ]
then
  echo 'Usage: sh isa/rv64/validate.sh SIMULATOR RV64-SEED MACOS-SEED [BETA-TO-ALPHA GAMMA-TO-NATIVE]' >&2
  exit 2
fi

simulator=$1
rv64_seed=$2
macos_seed=$3
build=build/isa/rv64
mkdir -p "$build"
work=$(mktemp -d "$build/validate.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

write_octet()
{
  octal=$(printf '%03o' "$1")
  printf '%b' "\\0$octal"
}

write_word()
{
  word=$1
  octets=8
  while [ "$octets" -gt 0 ]
  do
    write_octet "$((word % 256))"
    word=$((word / 256))
    octets=$((octets - 1))
  done
}

check_file()
{
  name=$1
  guest=$2
  native=$3
  expected_status=$4
  steps=${5:-200000}

  status=0
  "$native" < "$work/input" > "$work/stdout" 2> "$work/stderr" || status=$?
  if [ "$status" -ne "$expected_status" ]
  then
    printf '%s native reference exited %s, expected %s.\n' \
      "$name" "$status" "$expected_status" >&2
    cat "$work/stderr" >&2
    exit 1
  fi
  {
    printf 'EXIT\n'
    write_octet "$status"
    write_word "$(wc -c < "$work/stdout")"
    cat "$work/stdout" "$work/stderr"
  } > "$work/expected"

  {
    write_word "$(wc -c < "$guest")"
    write_word "$steps"
    cat "$guest" "$work/input"
  } | "$simulator" > "$work/actual"

  if ! cmp -s "$work/expected" "$work/actual"
  then
    printf '%s differs. Expected and actual bytes follow.\n' "$name" >&2
    od -An -tx1 "$work/expected" "$work/actual" >&2
    exit 1
  fi
  printf '%s passed with exit status %s and %s standard output bytes.\n' \
    "$name" "$status" "$(wc -c < "$work/stdout" | tr -d '[:space:]')"
}

check_alpha()
{
  {
    printf '%s\n\000' "$2"
    printf '%b' "$3"
  } > "$work/input"
  check_file "$1" "$rv64_seed" "$macos_seed" "$4"
}

check_alpha literal '65 .
10 .' '' 0
check_alpha arithmetic '7 * 8 + 3 .' '' 0
check_alpha array '17 : 91
17 @ .' '' 0
check_alpha input '7 " .' '\0377\0200' 0
check_alpha bad-syntax '65 .
|' '' 1

if [ "$#" -eq 5 ]
then
  {
    cat "$4"
    printf '\000'
    cat <<'EOF'
(Write bytes from an instruction, a packed word, an octet, and a literal.)
count = 20
| addi a0,zero,65
bytes 42 00 00 00
octets 0a
+ 20 @ / 20 .
+ 21 @ .
0x43 .
+ 22 @ .
EOF
  } > "$work/input"
  check_file beta-to-alpha "$rv64_seed" "$macos_seed" 0 20000000

  {
    cat "$work/stdout"
    printf '\000'
  } > "$work/input"
  check_file beta-result "$rv64_seed" "$macos_seed" 0
  printf 'ABC\n' > "$work/beta-expected"
  cmp "$work/beta-expected" "$work/stdout"

  {
    cat "$4"
    printf '\000'
    cat "$5"
  } | "$macos_seed" > "$work/compiler.alpha"

  cat > "$work/io.gamma" <<'EOF'
proc main unused
    get datum
    poke 131072, datum
    put byte(131072)
    get datum
    if datum == -1
        err 33
        stop 37
    end
    stop 1
end
EOF

  for target in rv64 macos
  do
    {
      cat "$work/compiler.alpha"
      printf '\000%s\n' "$target"
      cat "$work/io.gamma"
    } | "$macos_seed" > "$work/io.$target"
  done
  chmod +x "$work/io.macos"
  printf '\377' > "$work/input"
  check_file gamma-streams "$work/io.rv64" "$work/io.macos" 37
fi

{
  printf 'STEPS\n'
  write_octet 0
  write_word 0
} > "$work/expected"

{
  write_word "$(wc -c < "$rv64_seed")"
  write_word 0
  cat "$rv64_seed"
} | "$simulator" > "$work/actual"

if ! cmp -s "$work/expected" "$work/actual"
then
  echo 'The zero-step run did not report exhaustion.' >&2
  exit 1
fi

echo 'The zero-step run reported exhaustion.'
