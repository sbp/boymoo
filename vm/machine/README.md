# Reading modules and checking arithmetic

The common format is specified in `vm/SPEC.md`.
Both machines accept a module followed by raw input. They have separate
readers. In the [ACL2 Light reader](read.lisp), `KM-RECORDS` consumes
one group of rows and returns its records paired with the position of
the next byte. On a function header it first consumes the declared
instruction count as its own group. That makes the end of the last
function unambiguous. `KM-READ` returns the constants, packages, functions
and all remaining bytes in that order. `KM-DECIMAL` prints nonnegative
counter values by finding powers of ten and subtracting one place value
at a time.

## Guest numbers in the fixed machine

A signed 63-bit immediate x occupies the word 2x + 1. The bottom bit
is 1 even when x is negative. Larger integers occupy a header and
as many 64-bit limbs as are needed to hold the magnitude, least
significant limb first. A sign tag distinguishes the two kinds of
header. Rationals with a denominator greater than one and numbers
with nonzero imaginary part each require a further box with two fields.
The fields are recursively canonical values.

The Gamma procedures in `vm/fast/numbers.gamma` calculate in a
separate scratch region. They unpack each integer into base 2^32 digits,
one per 64-bit word. For base B = 2^32 a product of digits plus a
destination digit and a carry fits exactly, since
(B − 1)^2 + (B − 1) + (B − 1) = B^2 − 1. Addition and subtraction
use the larger magnitude first. A right shift of a negative number
increases the shifted magnitude by one if it dropped any set bit.
Exclusive-or extends the operands by a digit, converts to two's
complement, combines digits and converts back.

Intermediate ratios have positive denominators. The exported ratio
uses Euclid's algorithm to remove common factors. Division processes
one bit at a time. If the remainder is below the positive divisor d,
doubling it and adding a bit gives at most 2d − 1, so at most one
subtraction is required. A zero imaginary part or unit denominator
eliminates the enclosing box. Only the canonical result is written
to guest memory. A nonzero integer shifted left too far to fit, an
exhausted scratch area or a positive subsequence length exceeding
the arena capacity causes host failure. None is a guest refusal.

## Tests

Run from the root of the repository after building both machines.

```sh
python3 -B vm/machine/test.py
python3 -B vm/machine/test.py --wide
```

On 2026-12-15 the packed representations and charges matched on all
2,425 direct cases. Each complete machine also passed all 2,425 guest
operations. These include integers up to 4,096 bits as inputs.
On the same date the second command passed another 2,069 cases both
directly and as guests. It varies the shift around the nominal width
of each operand, exercises cancellation and exact division, and
includes rational and complex operations with large components.

The [test](test.py) compiles the arithmetic procedures with a
[Gamma test driver](numbers-test.gamma). That driver reads operands,
calls one procedure and writes the actual representations of both
inputs and the result, together with the increment of the allocation
pointer. Python integer and fraction calculations predict the values
and the exact bytes of each field. Passing `--words` stops after this
comparison.

The same test also builds small modules that mix constants, registers
and overwritten destinations. Each compares the computed result with a
constant and branches to a trap on inequality. Success returns all 256
input bytes in order. The module checks include `subseq` with rational
and complex endpoints whose difference is a positive integer. No
module reaches the first collection threshold, so the exact peak is
the 40-byte frame plus the 264-byte input allocation and the sum of
fresh result charges. Both machines must report that peak and the
length of the path to the successful return.
