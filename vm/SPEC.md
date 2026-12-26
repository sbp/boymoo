# Kestrel 1

Kestrel executes a fixed module on a finite byte string. Its observations
are the returned bytes or a refusal, the number of instructions executed
and the peak number of bytes of working storage. Each finite prefix also
has a time and a peak. Two equal input strings to the same module have
identical observations. Changing the code, including its register counts,
can change both costs.

## Module

A module consists of ASCII lines with single spaces between tokens and
a line feed after each line. A number is `0` or a positive decimal
integer without leading zeros, optionally preceded in the latter case
by `-`. Only integer constants and source operands may be negative.
A byte string is written with two lowercase hexadecimal digits per byte
in order, or as `-` when empty. Indices start at zero.
A compiler consumes the module through the final instruction's line
feed. A standalone executable reads the input alone, through the end
of the stream. It may contain all byte values, including line feeds
and zero bytes. For a machine accepting both in a single stream, the
input begins immediately after the final instruction's line feed.

* `kestrel 1 NC NP NF` gives the counts of constants, packages and functions.
* Constants occur in index order. The first two records are `nil` and `t`,
  the symbols of those names in uppercase in COMMON-LISP. Other records
  are `int N`, `char C` for a code from 0 to 255, `str BYTES`,
  `sym PACKAGE NAME` with both strings in byte notation, and
  `cons A B`, `frac A B`, or `complex A B` with earlier constant indices.
  A fraction has relatively prime integer fields and denominator greater
  than one. A complex number has rational fields and nonzero imaginary part.
* Each `pkg PACKAGE H I` supplies the package name in byte notation,
  a flag (0 open, 1 hidden), and the constant index of its proper list
  of imported symbols in declaration order. Package names are distinct,
  nonempty strings. A package imports at most one symbol of each name.
  A module using `intern` or `symbolpackage` must include records for
  every possible home package of the symbol operand, including any
  hidden package. A module using `imports` or `witness` must include
  the complete package table for its Core program, including the
  initial packages COMMON-LISP, ACL2 and KEYWORD. Package names
  can come from the input. A module that never inspects packages
  may omit the table entirely.
* Each `fn A R N` declares a function with A arguments, R registers
  (R at least A), and N instructions, followed by those N lines.
  Each function has at least one instruction. Its last instruction is
  `ret`, `tail`, `jmp` or `trap`, so fall-through stays in range.
  Function 0 takes one argument. Each function starts at instruction 0.
  A program counter (PC) indexes the instructions of one function.

A source operand is a local register number or the signed number
`-1-i` for constant i. Destinations are local registers. All indices,
jump targets and possible continuations must be in range. Calls must
supply exactly the declared arguments. Execution assumes a well-formed
module. Rejection of malformed text is outside this definition.

## Machine state

The module, including its constants, package names, witness names, imports
and the empty string, is immutable. Values are the data of ACL2 Core
as defined in `spec/language.md`, sections 1 to 4. In particular,
integers have no fixed bound and equality compares contents recursively.
Only the symbol NIL is false. An implementation must distinguish the
identity of allocations for accounting even when their values are equal.

A running state holds a nonempty stack of frames, a heap, a collection
threshold, a step count and a high-water mark. A frame holds a function,
a PC, its register vector, and the destination for a return to the
preceding frame (or an indication that this is the entry frame).
The last frame is active. The heap is a finite graph of immutable objects.
A reference points into the module or to a particular heap allocation.
Module objects refer only to module objects. Fresh allocations receive
distinct identities, for example their serial numbers in allocation order.
Every heap reference stored in an object points to an older object.
Sharing is observable in the byte account alone. Two values can be
equal even when they have different identities.

Start with zero steps, an empty heap, threshold 8,388,608 bytes and
peak zero. Install the entry frame with a fresh string containing all
input bytes in register 0. Account for this state, including collection
if due, before the first instruction. In every new frame, argument i
is in register i and the remaining registers contain NIL.

## Instructions

Each executed instruction costs **one** step, including a return, a trap
or an instruction that refuses. All sources are read from the incoming
state before any write. The ordinary successor is the next instruction.
The table specifies all frame changes. A transfer of a value preserves
its references. Only primitive instructions can add heap objects.

| Instruction | Transition |
|---|---|
| `mov D S` | Store S in D and advance. |
| `brnil S PC` | Jump to PC on NIL, otherwise advance. |
| `jmp PC` | Set the current PC to PC. |
| `call D F S...` | Advance the caller with all its registers unchanged. Push a new frame for F with the indicated arguments and return destination D. |
| `tail F S...` | Replace the active frame by a new frame for F, inheriting its return destination. This single transfer allows repeated and permuted sources. |
| `ret S` | Pop the active frame. Store S in the saved destination of the resumed caller. At the outermost return, deliver S as bytes if it is a string and otherwise refuse. |
| `trap` | Refuse. |
| `OP D S...` | Compute the primitive on the indicated arguments, store its result in D and advance. If refused, do neither. |

A refusal terminates without output. There is no guest output buffer.
Delivery reads the result directly. Terminal states require no further
working storage. The step count and peak survive termination. Thus a
trap reached immediately after a growing transfer still observes that
transfer's full stack. An implementation returns status 0 on delivery
and 1 on refusal, reporting both counts in either case. A host failure
is a separate outcome and cannot be reported as a guest refusal.

## Primitives

Each row gives mnemonics, arity and the corresponding ACL2 operation
or rule. The primitive table in `spec/language.md`, section 3, defines
the logical completions even outside guards. Section 4 defines refusals.
Branched control implements IF. All listed primitive operands are strict.

| Mnemonics | Arity | Meaning |
|---|---:|---|
| `consp characterp stringp symbolp integerp rationalp` | 1 | The corresponding type predicates. |
| `numberp complexp` | 1 | ACL2-NUMBERP and COMPLEX-RATIONALP. |
| `badatom equal lt` | 2 | BAD-ATOM<=, EQUAL and <. |
| `add mul complex` | 2 | BINARY-+, BINARY-* and COMPLEX. |
| `neg recip` | 1 | UNARY-- and UNARY-/. |
| `numerator denominator realpart imagpart` | 1 | The corresponding numeric projections. |
| `cons coerce` | 2 | CONS and COERCE. |
| `car cdr charcode codechar` | 1 | CAR, CDR, CHAR-CODE and CODE-CHAR. |
| `symbolname symbolpackage` | 1 | SYMBOL-NAME and SYMBOL-PACKAGE-NAME. |
| `intern` | 2 | INTERN-IN-PACKAGE-OF-SYMBOL, resolving imports by name. |
| `imports witness` | 1 | PKG-IMPORTS and PKG-WITNESS. |
| `zp` | 1 | True unless the argument is a positive integer. |
| `ash xor` | 2 | ASH and BINARY-LOGXOR. Replace nonintegers by zero. ASH rounds toward negative infinity when shifting right. XOR uses infinite sign extension. |
| `length` | 1 | Number of bytes of a string, otherwise number of successive conses along the cdr chain. |
| `char` | 2 | Read a string at a zero-based index. Use index zero unless the index is a positive integer. Return NIL past the end or for a nonstring. |
| `nth` | 2 | For index then list, use the index rule of `char`. Return the element at that position, or NIL on reaching an atom. |
| `subseq` | 3 | Take a subsequence as defined below. |
| `append` | 2 | STRING-APPEND: the bytes of the first string, then those of the second. A nonstring counts as the empty string. |
| `join` | 1 | STRING-APPEND-LST: the bytes of the strings in the cars of the successive conses along the cdr chain, in order. A nonstring counts as the empty string. |
| `stringlt` | 2 | STRING<: the first index at which the two strings differ if the first comes before the second in the order of their bytes, otherwise NIL. A string comes before every longer one that begins with it, and the index is then its length. A nonstring counts as the empty string. |

For `subseq x start end` the end defaults to the length on NIL.
Use the positive integer part in the sense of ZP, that is, retain a
positive integer and map everything else to zero. Apply this rule to
start for the number of elements to skip, and separately to the ACL2
difference of end and start for the number to take. For strings pad
past the end with code zero, for lists with NIL. Treat any nonstring
as a list ending at its first atom. The result is a string for a string
input and a proper list otherwise.

## Byte charges

The account measures occupied working storage of the abstract machine.
A byte has eight bits. A word has eight bytes. Let `pad(n) = 8 ceil(n/8)`.
The storage of a state is the sum of all frame and allocated heap object
charges below. References occupy their containing words. Following one
never adds the target twice. Unreachable objects stay charged until
collection.

| Item | Bytes | Contents |
|---|---:|---|
| Frame of R registers | 16 + 8R | Two control words and R value words, including unused registers. |
| Cons | 16 | Two value words. |
| String of n bytes | 8 + pad(n) | Header and padded bytes, even for an empty string. |
| Integer outside the immediate range | 8 + 8 ceil(b/64) | Sign and length header, then magnitude in base 2^64. Here b is the bit length of the absolute value. |
| Fraction, complex number or symbol | 24 | Header and two value words. |

Characters and integers in the inclusive range −2^62 through 2^62−1
are immediate. They need no heap space. Module objects use zero working
bytes. The threshold, time and peak are mathematical counters of the
observer. Module decoding, host code, allocator metadata, spare capacity,
primitive scratch, collection workspace and host I/O have no guest
charge. An instruction is atomic even when its implementation takes
many operations. This is a guest storage bound. A host running the
machine must separately provide room for its representation and scratch.

The following list is exhaustive for allocation.

* Input always creates one string. `cons` creates one pair containing
  the two operand references or immediates.
* `coerce` to COMMON-LISP::LIST creates one fresh cons per character
  of a string, ending in NIL. For a nonstring it returns NIL without
  allocation. Any other target type creates a fresh string. `subseq` creates
  one fresh string or one fresh cons per result element, reusing element
  values. Construct lists from the end.
* `append` and `join` create one fresh string, even if there is nothing to join.
* `add mul neg recip complex ash xor length`, and `stringlt` for an index,
  construct their canonical result afresh. For a fraction construct
  numerator then denominator, for a complex number real then imaginary
  part, recursively, followed by the pair. Even a result equal to an
  operand obeys this rule.
  Numeric projections instead return existing parts or immediates.
* `intern` returns the static symbol for NIL or T, including NIL for
  ill-typed arguments. In all other cases it creates a symbol with
  the supplied name string and the static resolved package name.
  A successful `witness` creates a symbol referring to two static
  strings. `imports` returns the static list or NIL. Symbol projections
  return existing strings or the static empty string. A refusal by
  `imports`, `witness` or `symbolpackage` creates no objects.

No other instruction allocates. No intermediate result of the algorithm
used to compute a primitive appears in the account.

## Peak and collection

Apply this rule at initialization and after each successful instruction
that leaves a running state. Write H for total allocated heap bytes,
S for stack bytes and L for the current threshold.

1. Set the peak to `max(peak, S + H)` **before** reclamation.
2. If `H < L`, leave the heap and threshold alone.
3. Otherwise retain exactly the heap objects reachable from every
   register of every frame, following all object fields transitively.
   This includes the old value of a suspended call's destination and
   any registers no future instruction will read. There is no hidden
   reference to the input. If the retained objects occupy B bytes, set
   `L = max(8388608, 2B)`. Collection costs zero additional steps.

Peak sampling includes frame growth without heap allocation. Tail
transfer samples only the replacement frame. There is no sample between
allocations within one instruction. A large instruction may exceed L by
any amount and causes at most one collection.

## Conformance

For each transition, relate the implementation's registers and references
to the abstract ones, preserving the allocation identities that affect
future reachability. Initial states correspond directly. A transfer reads
equal values and preserves their sharing. Each allocating instruction
extends the correspondence with its fresh objects. It adds the same byte
charges, so both peak updates and threshold tests agree. Taking the
transitive closure from corresponding roots preserves that correspondence
on the surviving objects. Induction therefore gives the same costs for
each prefix independently of addresses or order of traversal.

A compiler can charge a block at its entry if the block has one
entry, all branches and possible refusals end their blocks, and the
unexecuted suffix is deducted to recover each prefix count. An
implementation can defer peak samples where usage cannot decrease.
Both schemes must preserve the step sum, all potentially maximal
samples, collection points and roots, and the first refusal. A host
limit or counter overflow must be reported as an implementation
failure if it prevents this contract.
On success write exactly the returned bytes to standard output.
On both guest outcomes write one line to standard error in the form
`IMPLEMENTATION instructions N peak-bytes P`, using decimal integers.

## Accounting examples

These are predictions for any conforming implementation. From the
repository root, run `python3 -B vm/resource/test.py` to compare the
four locally executable targets with the predictions. The
[worked proofs](resource/README.md) explain the calculations.

| Module | Input bytes | Steps | Peak bytes | Reason for the peak |
|---|---:|---:|---:|---|
| `reverse.vm` | 9 | 61 | 424 | Two frames, two padded strings and eighteen conses coexist. |
| `threshold.vm` | 4,194,288 | 3 | 12,582,912 | Three strings coexist before the first collection. |
| `threshold.vm` | 4,194,296 | 3 | 8,388,632 | Two strings now reach the threshold, so the first dies before the third is made. |
| `roots.vm` | 4,194,296 | 11 | 20,971,592 | A suspended destination retains the input across collections. |
