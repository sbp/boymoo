#!/bin/sh
# Build and replay a static AArch64 probe of the shared Linux model.

set -eu

# Extract the relocation-free text and place it in one read-execute ELF
# segment. Write the input, expected output and simulator frame for each case.
build()
{
  mkdir -p "$work"
  clang -target aarch64-linux-gnu -c isa/linux/validation/probe.S \
    -o "$work/probe.o"
  python3 - "$work" <<'PY'
from pathlib import Path
from struct import pack, unpack_from
import sys

work = Path(sys.argv[1])
obj = (work / 'probe.o').read_bytes()
header = '<16sHHIQQQIHHHHHH'
ident, kind, machine, _, _, _, section_offset, _, _, _, _, section_size, count, names = (
    unpack_from(header, obj)
)
if ident[:7] != b'\x7fELF\x02\x01\x01' or kind != 1 or machine != 183:
    raise SystemExit('Expected a little-endian AArch64 relocatable object.')
if section_size != 64:
    raise SystemExit('Expected 64-byte ELF section headers.')

sections = [
    unpack_from('<IIQQQQIIQQ', obj, section_offset + section_size * i)
    for i in range(count)
]
_, _, _, _, names_offset, names_size, _, _, _, _ = sections[names]
strings = obj[names_offset:names_offset + names_size]
text_index = next(i for i, section in enumerate(sections)
                  if strings[section[0]:].split(b'\0', 1)[0] == b'.text')
if any(s[1] in (4, 9) and s[5] and s[7] == text_index for s in sections):
    raise SystemExit('The text contains a relocation.')
offset, size = sections[text_index][4:6]
text = obj[offset:offset + size]
if not text or len(text) != size or size % 4:
    raise SystemExit('Expected whole AArch64 instructions in the text.')

base = 0x400000
file_size = 120 + len(text)
elf = (
    pack(header, ident, 2, machine, 1, base + 120, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    + pack('<IIQQQQQQ', 1, 5, 0, base, base, file_size, file_size, 4096)
    + text
)
(work / 'probe.a64').write_bytes(elf)

long = bytes((index * 29 + 7) & 255 for index in range(8192))
tail = b'\x00\xff\x80'
for name, input_bytes, stdout, stderr in (
    ('streams', b'Rxy' + long + tail, b'xy' + long, tail),
    ('mappings', b'M', b'M', b''),
    ('fault', b'F', b'F', b''),
    ('exit', b'E', b'', b''),
    ('immediate', b'I', b'', b''),
):
    (work / f'{name}.in').write_bytes(input_bytes)
    (work / f'{name}.stdout').write_bytes(stdout)
    (work / f'{name}.stderr').write_bytes(stderr)
    (work / f'{name}.frame').write_bytes(pack('<QQQ', 120000, 0, len(elf))
                                         + elf + input_bytes)
PY
  chmod +x "$work/probe.a64"
}

# Record the A64 theory's stop, exit byte and streams for the same file and input.
model()
{
  for name in streams mappings fault exit immediate
  do
    "$simulator" < "$work/$name.frame" > "$work/$name.model"
  done
  python3 - "$work" <<'PY'
from pathlib import Path
import sys

work = Path(sys.argv[1])
for name, expected in (
    ('streams', ('EXIT', 37)), ('mappings', ('EXIT', 0)),
    ('fault', ('FAULT', 0)), ('exit', ('EXIT', 255)), ('immediate', None),
):
    tag, payload = (work / f'{name}.model').read_bytes().split(b'\0', 1)
    status = payload[0]
    size = int.from_bytes(payload[1:9], 'little')
    stdout = payload[9:9 + size]
    stderr = payload[9 + size:]
    print(f'{name}: {tag.decode()} {status}, stdout {len(stdout)}, stderr {len(stderr)}',
          flush=True)
    if expected and (tag.decode(), status) != expected:
        raise SystemExit(f'{name}: expected {expected}')
    if (len(payload) < 9 or size != len(stdout)
            or stdout != (work / f'{name}.stdout').read_bytes()
            or stderr != (work / f'{name}.stderr').read_bytes()):
        raise SystemExit(f'{name}: unexpected model output')
PY
}

# Keep the process's output streams separate from the shell's signal report.
# The shell encodes a fatal SIGSEGV as status 139.
kernel()
{
  cd "$work"
  test "$(uname -m)" = aarch64
  test "$(getconf PAGESIZE)" -eq 4096
  printf 'Linux %s, page size %s\n' "$(uname -r)" "$(getconf PAGESIZE)"
  ulimit -c 0
  exec 9>&-

  failed=0
  for name in streams mappings fault exit immediate
  do
    case $name in
      streams) expected=37 ;;
      mappings) expected=0 ;;
      fault) expected=139 ;;
      exit) expected=255 ;;
      immediate) expected=66 ;;
    esac
    status=0
    (exec ./probe.a64) < "$name.in" > "$name.kernel.stdout" 2> "$name.kernel.stderr" \
      || status=$?
    printf '%s: status %s, stdout %s, stderr %s\n' \
      "$name" "$status" "$(wc -c < "$name.kernel.stdout")" \
      "$(wc -c < "$name.kernel.stderr")"
    if [ "$status" -ne "$expected" ] \
      || ! cmp "$name.stdout" "$name.kernel.stdout" \
      || ! cmp "$name.stderr" "$name.kernel.stderr"
    then
      printf '%s: expected status %s and the recorded streams\n' "$name" "$expected" >&2
      failed=1
    fi
  done
  return "$failed"
}

case ${1-} in
  build)
    work=$2
    build
    ;;
  model)
    work=$2
    simulator=$3
    model
    ;;
  kernel)
    work=$2
    kernel
    ;;
  *)
    printf 'usage: sh %s build|kernel DIR, or model DIR SIMULATOR\n' "$0" >&2
    exit 2
    ;;
esac
