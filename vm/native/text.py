"""Print the section .text of a 64-bit ELF object in hexadecimal digits.

vm/native/routines.sh reads the output of any assembler with this."""

import struct
import sys

with open(sys.argv[1], "rb") as file:
    data = file.read()
if data[:6] != b"\x7fELF\2\1":
    raise SystemExit("This is no little-endian ELF object for 64 bits.")
table, = struct.unpack_from("<Q", data, 40)
size, count, strings = struct.unpack_from("<3H", data, 58)
# Each header: name, type, flags, address, offset, length, link, info.
headers = [struct.unpack_from("<2I4Q2I", data, table + i * size) for i in range(count)]


def name(header):
    start = headers[strings][4] + header[0]
    return data[start:data.index(0, start)]


text, = (header for header in headers if name(header) == b".text")
sys.stdout.write(data[text[4]:text[4] + text[5]].hex())
