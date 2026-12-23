# These functions form simulator requests and compare their replies.

# Write a byte even when its value or its most significant bit is zero.
x64_write_byte() {
  printf '%b' "\\0$(printf '%03o' "$1")"
}

# Write a nonnegative shell integer as eight little-endian bytes.
x64_write_le64() {
  value=$1
  for octet in 1 2 3 4 5 6 7 8
  do
    x64_write_byte "$((value % 256))"
    value=$((value / 256))
  done
}

# File and standard input are binary files. The step budget is a decimal count.
x64_write_request() {
  x64_write_le64 "$3"
  x64_write_le64 "$(wc -c < "$1")"
  cat "$1" "$2"
}

# A successful observation includes the exit byte and both output streams.
x64_write_exit() {
  x64_write_byte 4
  printf 'EXIT'
  x64_write_byte "$1"
  x64_write_le64 "$(wc -c < "$2")"
  cat "$2" "$3"
}

# The inputs and outputs of each comparison are kept with the named case.
x64_check_case() {
  x64_write_request "$2" "$3" "$4" > "$5.request"
  (
    ulimit -t 180
    "$1" < "$5.request" > "$5.reply"
  )
  if ! cmp -s "$5.expected" "$5.reply"
  then
    printf '%s\n' "x64: $(basename "$5") differs" >&2
    printf '%s\n' 'Expected reply prefix' >&2
    od -A n -t x1 -N 64 "$5.expected" >&2
    printf '%s\n' 'Observed reply prefix' >&2
    od -A n -t x1 -N 64 "$5.reply" >&2
    return 1
  fi
}
