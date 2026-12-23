# Byte-addressed process memory

Memory maps natural addresses to octets and permission masks. The mask
bits are 1 for reading, 2 for writing and 4 for execution. Permission
zero still denotes a mapped byte. A permission check with request zero
tests whether the entire range is mapped.

| Operation | Result |
| --- | --- |
| `mem-empty` | An address space with no mappings |
| `mem-map addr len perm mem` | Install `len` zero bytes from `addr` with the given permissions |
| `mem-unmap addr len mem` | Remove the mappings in the range |
| `mem-allowed-p addr len perm mem` | Check whether every byte in the range has all the requested permissions |
| `mem-overlap-p addr len mem` | Check whether the range contains any mapped byte |
| `mem-read-byte addr mem`, `mem-write-byte addr byte mem` | Read or write one octet |
| `mem-read addr len mem`, `mem-write addr len value mem` | Read or write a little-endian integer |
| `mem-read-bytes addr len mem`, `mem-write-bytes addr bytes mem` | Read or write octets in increasing address order |
| `mem-zero addr len mem` | Clear the bytes in the range while keeping their mappings and permissions |

Reads of unmapped bytes give zero. Writes to unmapped bytes leave
memory unchanged. A numeric write uses the low `8 × len` bits of its
value. A byte or list write takes the low eight bits of each supplied
value. All writes preserve permissions. A machine uses `mem-allowed-p`
to enforce access rights before calling an unchecked memory operation.
Address arithmetic uses natural numbers. A machine with wrapping
addresses reduces them before calling memory. An empty range permits
every access request and has no overlap.

## Representation

A block of height `h` covers `2^h` bytes and starts at a multiple of
`2^h`. All its bytes have one permission mask. A binary search tree
indexes blocks by their starting addresses, with its two subtrees
split by block count. Within a block, a binary tree indexes the bytes
by offset. A zero leaf and an all-zero subtree are both represented
by `nil`.

Two aligned power-of-two intervals that intersect are nested. Every
mapped byte therefore belongs to a unique largest aligned interval
that lies entirely within its contiguous region of equal permissions.
The maximal blocks are those intervals. `mem-stack-block` combines
adjacent aligned halves with the same permissions. `mem-build-index`
takes the resulting ordered blocks and chooses the same root and
subtree sizes for a given block count. Within each block,
`mem-join-bytes` represents a pair of zero subtrees as `nil`. The
permissions determine the block layout, and the octets determine
the byte trees. Two memories produced by the interface are `equal`
exactly when they map the same addresses with the same permissions
and contents.

A point access follows one index path and, on a hit, one path in a block. With
`N` mapped bytes, there are at most `N` blocks, and the height of
each byte tree is at most `log₂ N` for `N > 0`. Each path therefore
visits at most a logarithmic number of nodes. Mapping changes clip
the affected blocks and rebuild the index. Range reads and writes
process the bytes of the range.

## Laws

`mem-ordered-p` checks the ordering and bounds of the index.
`mem-ordered-p-of-mem-empty` establishes it for the empty memory,
and the corresponding update rules preserve it.

- `mem-read-byte-type` and `mem-read-type` give the widths of byte
  and numeric reads. `mem-len-of-read-bytes` gives the length of a
  list read, and `mem-octets-of-read-bytes` says that its elements
  are already octets.
- `mem-read-byte-after-write`, `mem-read-after-write` and
  `mem-read-bytes-after-write-bytes` give read-back at the written
  address or interval. The range laws use a mapped destination.
  `mem-read-byte-after-write-other` and the disjoint read rules give
  preservation outside a write. `mem-read-after-disjoint-write` and
  `mem-read-bytes-after-disjoint-write-bytes` cover equal read and
  write forms. `mem-read-after-disjoint-write-bytes` and
  `mem-read-bytes-after-disjoint-write` cover the mixed forms.
- `mem-write-byte-after-write-byte`, `mem-write-after-write` and
  `mem-write-bytes-after-write-bytes` give the last write on a
  repeated destination. `mem-write-byte-commutes` gives commutation
  for distinct addresses. The opt-in `mem-write-commutes-with-disjoint-write`,
  `mem-write-bytes-commutes-with-disjoint-write-bytes` and
  `mem-write-commutes-with-disjoint-write-bytes` give commutation
  for intervals. `mem-write-byte-unmapped`, `mem-write-unmapped`
  and `mem-write-bytes-unmapped` leave memory unchanged when the
  whole destination is unmapped.
- `mem-allowed-p-after-write-byte`, `mem-allowed-p-after-write` and
  `mem-allowed-p-after-write-bytes` preserve permission checks.
  The corresponding `mem-overlap-p` rules preserve mapping overlap.
  `mem-read-byte-after-zero` gives the effect of clearing a byte
  range, and `mem-allowed-p-after-zero` preserves permissions.
- `mem-read-byte-after-map` and `mem-read-byte-after-unmap` give
  the exact effect of a mapping change at each address. The
  corresponding `mem-allowed-point` rules give the point permission
  effects. The opt-in `mem-allowed-p-after-map` and
  `mem-allowed-p-after-unmap-range` give the permission effects for
  arbitrary overlaps. The opt-in `mem-read-after-map-range`,
  `mem-read-after-unmap-range`, `mem-read-bytes-after-map` and
  `mem-read-bytes-after-unmap` give the read effects for arbitrary
  overlaps. There are separate rules for contained and disjoint reads.
- The opt-in `mem-allowed-p-append`, `mem-read-append` and
  `mem-read-bytes-append` split a query into two adjacent ranges.

## Certification

ACL2 certified the memory and benchmark books with verified guards
on 2026-11-30. The joined source passed ACL2 Light on the same date.
Run the commands from the root of the repository. `ACL2` names the ACL2
command, `acl2` when it is unset.

```sh
mkdir -p build/isa/rv64
work=$(mktemp -d build/isa/rv64/memory-check.XXXXXX)
mkdir "$work/memory"
cp isa/package.lsp "$work/"
cp isa/memory/memory.lisp isa/memory/benchmark.lisp "$work/memory/"
(
  set -eu
  cd "$work"
  printf '(ld "package.lsp")\n(certify-book "memory/memory" 1)\n(good-bye)\n' |
    ${ACL2:-acl2}
  test -s memory/memory.cert
  printf '(ld "package.lsp")\n(certify-book "memory/benchmark" 1)\n(good-bye)\n' |
    ${ACL2:-acl2}
  test -s memory/benchmark.cert
) &&
sh isa/light.sh isa/package.lsp isa/memory/memory.lisp isa/memory/benchmark.lisp
```

## Compiled point access

`sh isa/memory/benchmark.sh` took 4.08 seconds on 2026-11-30,
including compilation with Boymoo's compiler. One layout places a
nonzero byte at the far edge of a single aligned block. The other
maps isolated nonzero bytes in a balanced index and accesses its
leftmost byte. These layouts measure a full byte-tree path and a full
index path, respectively.

Each table entry is the median of five runs of 262,145 point operations
after subtracting the user CPU time of a matched setup-only run. The
driver checks the result of every run. Times are in nanoseconds per
operation.

| Layout | Mapped bytes | Path depth | Read | Write |
| --- | ---: | ---: | ---: | ---: |
| One block | 1 | 0 | 18.3 | 21.4 |
| One block | 256 | 8 | 57.5 | 62.9 |
| One block | 65,536 | 16 | 101.9 | 114.6 |
| One block | 16,777,216 | 24 | 144.4 | 158.3 |
| One block | 4,294,967,296 | 32 | 185.5 | 210.7 |
| Isolated bytes | 1 | 0 | 19.0 | 21.6 |
| Isolated bytes | 16 | 4 | 27.3 | 39.7 |
| Isolated bytes | 256 | 8 | 37.9 | 75.2 |
| Isolated bytes | 4,096 | 12 | 52.8 | 87.5 |
| Isolated bytes | 65,536 | 16 | 81.1 | 133.8 |

The timings grow with path depth, which is logarithmic in the mapped
byte count for both layouts. The sampled addresses fit in a machine
word. Wider ACL2 integers also incur the cost of wider arithmetic.
