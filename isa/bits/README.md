# Fixed-width bit operations

`bits.lisp` represents a string of N bits as its natural-number value in
the interval from zero through 2^N − 1. Bit zero is the least significant
bit. Widths, positions and shift counts are fixed with `nfix`. Arithmetic
operands are fixed with `ifix`.

| Operation | Value |
| --- | --- |
| `bits-u`, `bits-s` | Unsigned and signed interpretations of the low N bits. The signed interpretation uses two's complement and gives zero at width zero. |
| `bits-field`, `bits-bit` | A field starting at the given bit position, or a single bit. |
| `bits-and`, `bits-or`, `bits-xor`, `bits-not` | The bitwise operation restricted to N bits. |
| `bits-shl`, `bits-lshr`, `bits-ashr` | The N-bit result of a left shift, logical right shift or arithmetic right shift. |
| `bits-le-value`, `bits-le-bytes` | Conversion between octets in least-significant-first order and the natural number they encode. Each element read by `bits-le-value` contributes its low eight bits. |

The executable definitions use integer arithmetic and shifts, with
`logxor` for bitwise combination. For proofs, `bits-u-is-loghead`,
`bits-u-is-mod` and the other ACL2 equivalence rules relate the model
operations to `loghead`, `logext`, `logtail`, `logbitp` and ACL2's
bitwise operators. The range theorems give unsigned and signed bounds.
The reduction rules allow truncation of addends and factors, and the
little-endian round-trip rules relate octet lists to their numerical
values.

On 2026-11-30 the following command returned `accepted`. The RV64 build
certifies this book before its machine books.
[RV64 certification and validation](../rv64/README.md#certification-and-validation)

```sh
sh isa/light.sh isa/package.lsp isa/bits/bits.lisp
```
