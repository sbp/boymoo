# ELF64 executable loading

`elf.lisp` reads the executable file header and program headers described by
the System V Application Binary Interface in “ELF Header” and “Program
Header”. It loads static, little-endian ELF64 files of type `ET_EXEC`. The
machine binding supplies the machine number and uses the resulting memory
and entry address to construct a process.

## Supported layout

Each `PT_LOAD` segment has congruent file and virtual addresses at both
the declared alignment and the chosen page size. Its file contents are
copied into the mapped pages. The model preserves the bytes before an
unaligned segment start within the same file page. A segment without a
zero-filled tail also gets any remaining file bytes in its final mapped
page. A writable segment with extra memory gets zeroes after its file
extent. Anonymous pages added beyond the file mapping require both read
and write permission. The permissions translate the ELF read, write and
execute flags to the shared memory book.

The supported page sizes are 4096, 16384 and 65536 bytes. The program-header
table fits in one page. Load segments are in virtual-address order and
occupy disjoint pages. The entry is within an executable segment.
`PT_GNU_STACK` can request an executable stack. `PT_NULL`, `PT_NOTE`,
`PT_PHDR` and `PT_GNU_EH_FRAME` supply no additional mappings. Dynamic linking,
position-independent `ET_DYN` images, thread-local storage, processor
properties and other program-header types outside the supported set give
an explicit stop. The section-table fields are retained as file metadata.

## Interface

A file is a byte string or a proper list of integers from 0 to 255.
`(elf-parse file)` returns `(mv stop image)`. `(elf-load file machine)`
returns `(mv stop image mem)` for 4096-byte pages.
`(elf-load-with-page-size file machine page-size)` takes the page size
explicitly. The stop is `nil` on success and a keyword on failure. On
failure the loader returns no image and an empty memory.

- `elf-entry`, `elf-machine`, `elf-flags`, `elf-phoff`, `elf-phent`
  and `elf-phnum` read the corresponding file-header fields.
- `elf-program-headers` gives the program headers in file order. The
  `elf-segment-*` accessors give their type, flags, offsets, addresses,
  sizes and alignment.
- `elf-phdr-address`, `elf-load-end` and `elf-stack-executable-p` read
  the loaded image. The first is `nil` if no load segment contains the
  entire table, the second is the exclusive end of the highest mapped
  page, and the last records the stack permission request.
- `(elf-file-string file)` converts a list of octets or returns a byte
  string directly. An invalid list gives `nil`. `(elf-read-le file
  offset width)` reads a checked little-endian field, and
  `(elf-span-bytes file end count tail)` reads the checked span ending at
  END into a list, followed by TAIL.

## Proofs and checks

`elf-load-on-parse-error` and `elf-load-on-machine-mismatch` characterize
loader failure. `elf-single-segment-header-p` checks the on-disk fields of
the common writer layout. `elf-parse-of-single-segment-header` connects
those fields to the decoded layout. `elf-load-of-single-segment-header`
gives the complete loaded image and memory from those byte fields and
the address and size conditions. It accepts an octet list or a byte
string. `elf-load-single-segment-writer-layout` gives the same mapping
from the decoded layout. The file starts at the segment base, the
program-header address is 64 bytes above it, and the remaining mapped
bytes are zero up to the next unmapped page. These layout results use
4096-byte pages. `elf-page-ceiling-covers-address` gives the rounding
bound for all three supported page sizes.

On 2026-11-30 the following command returned `accepted`. The RV64 build
certifies the loader with the memory book. The RV64 validation includes
the Alpha seed's writable segment with a zero-filled tail and a Gamma
executable whose single read-execute segment holds the file.
[RV64 certification and validation](../rv64/README.md#certification-and-validation)

```sh
sh isa/light.sh isa/package.lsp isa/memory/memory.lisp isa/elf/elf.lisp
```
