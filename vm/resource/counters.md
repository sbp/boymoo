# Why the two heap counters agree

The [joint theorem](reconcile.statements) compares two ways of accounting
for an entire run. The reference counter keeps the number of bytes
allocated so far and the number reclaimed so far. The copying collector
keeps the number of bytes occupied in its current space. They can
enumerate roots in different orders, use different names for heap objects
and visit the objects in different orders.

Run `sh vm/resource/check-counters.sh` from the repository root.
On 2026-12-15 the compiled checker accepted the book. Its additional
statements and structured proofs measured 19,357 canonical bytes. The
whole book measured 242,460 bytes and its certificate measured 371,348.

## What the theorem compares

A history supplies one row per instruction start. A row gives the stack
charge, the fresh allocations since the preceding row and the root
identities. The first row includes the input. The [general account](identity.md)
maintains a heap in reverse allocation order, with a record of the
identity, size and outgoing references of each object. At a collection it
visits this list and retains exactly the marked records.

The reference counter takes a second input, a sequence of snapshots.
At each collection it needs the heap records just before collection,
the active registers and the suspended frames. All other snapshots can
be NIL. The reference calculation passes only the counters and threshold
from one instruction to the next. It does not carry the marked list or
use the general account to decide when to collect.

The assumptions of `KRV-EXACT` are the following.

* `KRV-VALID` requires the heap in the general account to satisfy
  `KH-ORDERED` before every collection test. A new identity cannot
  occur in its own fields or in any earlier record.
* At each due collection the snapshot must contain those same records.
  The hypotheses of the priority queue proof must hold. Object
  identities are numeric, references lead to earlier records and
  the dynamic references in all frames are valid. The roots extracted
  from the frames and the roots given by the history must reach the
  same objects. Root lists can contain repeats.
* `KAS-WIDTHS` requires the total new allocation on each row to be
  nonnegative. Only the sparse peak proof needs this assumption.

These are conditions on the input records. None requires agreement
between the two counters, collectors or sample sequences.

## How the proof works

1. [Counter arithmetic](counters.structured) gives `KRV-ALLOCATION`.
   If the difference of the two cumulative counters is the heap charge,
   adding the new allocation to the first counter preserves that relation.
   The test against 4,194,304 surviving bytes implements the same threshold
   as taking the larger of 8,388,608 and twice the surviving bytes.
2. [Collection](queue.structured) gives `KRV-CHARGE`. The reference
   traversal starts with the priority queue of all frames. By
   `KD-FRAMES-EXACT`, it drains that queue and counts exactly the bytes
   in the marked set. `KV-RETAIN-TOTAL` equates this sum to the size of
   the surviving heap. `KRV-SNAPSHOT` permits replacing the frame roots
   with those of the history by mutual reachability.
3. If cumulative allocation is A and live bytes are L, collection sets
   cumulative reclamation to A − L. `KRV-RESET-EXACT` proves that this
   restores a difference of L and sets the specified threshold.
   `KRV-STEP` and `KRV-OBSERVATION` include both possible outcomes of
   the threshold test.
4. [Induction on the history](reconcile.structured) gives
   `KRV-FINAL` for the final charge and threshold. `KRV-HISTORY` proves
   equality of the count, peak and all samples. Each sample includes
   pre-collection occupancy, the collection decision, the final heap
   charge and the next threshold.
5. `KRV-PHYSICAL` uses `KAC-PHYSICAL` to replace the general account
   with the forwarding collector. The comparison allows the same address,
   layout and root choices as that theorem. With empty initial heaps,
   `KRV-EXACT` also applies `KAS-REDUCED` to the copying collector.
   Observations at collections, before stack decreases and at the last
   instruction give the same peak as observing every instruction.

The proof starts with the rows and snapshots. Proving that every executed
module produces valid rows in both implementations would also require
proofs about the interpreter, code generator, allocation sites and
extraction of edges from concrete object representations.

## Two collections with repeated references

The [four-row example](twice.statements) uses the module
`vm/account/twice.vm`. Its input has 8,388,584 bytes. At entry,
register 0 holds the input and register 1 holds NIL. The two-register
frame costs 32 bytes. The table shows the state before each instruction.

| Instruction | Cumulative allocation | Reclaimed so far | Heap before collection | Collection due |
|---|---:|---:|---:|---|
| `cons 1 0 0` | 8,388,592 | 0 | 8,388,592 | No |
| `subseq 0 0 -3 -1` | 8,388,608 | 0 | 8,388,608 | Yes |
| `cons 1 0 -1` | 16,777,200 | 0 | 16,777,200 | No |
| `ret 0` | 16,777,216 | 0 | 16,777,216 | Yes |

At the second row, both fields of the cons and register 0 reference
the same input. The first collection keeps it just once. The next two
writes replace both roots. At the final row, the first two objects die
and cumulative reclamation becomes 8,388,608. The heap charge falls
to 8,388,608 as well. Peak occupancy is the last row's charge before
collection plus the frame.

`KRT-RENAME` relates identities numbered from one to four to the
cumulative byte offsets used in the reference machine. The two
snapshots include the complete records and the register identities.
The [proof](twice.structured) discharges the validity conditions and
uses the general theorems to obtain the reference and fast reports.

On 2026-12-15 `sh vm/resource/check-counters.sh --twice` checked
`KRT-REFERENCE`, `KRT-COPY` and `KRT-SPARSE` at the repository root.
Both full reports give four steps, 16,777,248 peak bytes and identical
samples. The sparse peak is also 16,777,248. The example adds 5,400
canonical bytes beyond the joint and two-collection books. The full
source measured 253,314 and the certificate 667,181.
