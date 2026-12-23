# Independence from allocation names and redundant roots

An implementation can use any names for the objects in the abstract
heap. The [theorem book](rename.statements) states this property for
a complete history of allocations and register roots. It covers an
arbitrary number of collections. The observation includes every
threshold decision, so equal peaks alone would be insufficient.

Run `sh vm/resource/check-rename.sh` from the repository root.
On 2026-12-15 the compiled checker accepted the [permutation
proof](rename.structured), [root proof](roots.structured) and
[sweep proof](sweep.structured).
Together with their statements they measured 31,438 canonical bytes
in addition to the sampling, heap and collection definitions and
theorems used by the worked examples.

## Histories

Each row describes a running state just before its next instruction.
The first row includes the input allocation. The others include
precisely the allocations of the instruction leading to that row.

| Field | Meaning |
|---|---|
| Stack | Total frame charge in bytes at this point. |
| Allocations | Fresh heap records, newest first. Each contains an identity, its charge and the identities of dynamic children. |
| Roots | All dynamic identities held in physical registers of active and suspended frames. |

Each row contributes one step for the instruction it supplies. A
complete execution has one such row per instruction, including the
return or refusal at the end. The terminal state itself has no row.
Every finite prefix ending just after a step can be studied by taking
rows through the next running state if one exists. In that case the
sample for that state is included and one is subtracted from the length
to obtain the number of completed steps.

`KV-BEFORE` appends the previous heap to the fresh records.
`KV-SAMPLE` records total occupancy before reclamation, whether a
collection occurs, heap bytes afterwards and the resulting threshold.
`KV-ACCOUNT` combines these samples with the instruction count and
the maximum occupancy. `KV-RUN` starts with an empty heap and the
8,388,608-byte threshold. This account can be applied independently of
the instruction tape, provided the rows describe its actual execution.

## Permutations

An exchange interchanges two names everywhere. A list of exchanges
represents a permutation. This suffices even for an implementation
whose names have no overlap with those of the abstract machine. On a
finite history, take one name whose current image differs from its
required image and swap those two images. No already correct image is
disturbed because the prescribed images are distinct. Repeating this
for each name realizes any one-to-one assignment on the history.

A machine that moves objects or reuses addresses can use a separate
identity for each allocation lifetime, keeping that identity through
moves. The heap order is the order of guest allocations, independent
of their locations. A permutation changes every record name, field
reference and register root consistently. It leaves byte charges and
the order of the records unchanged.

## Proof of independence from names

1. An exchange undoes itself. By induction on the list of exchanges,
   `KV-INJECTIVE` shows that distinct names remain distinct.
   `KV-MEMBER` lifts this result to membership in any list of identities.
2. `KV-STEP` applies membership preservation to one marking step.
   `KV-MARK`, `KV-SCAN` and `KV-RETAIN` follow by induction on the heap.
   The renamed survivors have the same total charge.
3. `KV-COLLECT` relates the entire retained heap and next threshold.
   `KV-TRANSITION` handles both sides of the threshold test.
   `KV-OBSERVATION` establishes equality of every sample field.
4. `KV-EQUIVARIANT` combines the transitions for a history of any
   length, from corresponding starting states. The empty initial heap
   is invariant. Thus `KV-ADDRESS-INDEPENDENT` gives identical step
   counts, peak bytes and sample sequences from the initial state.

## Reordering and omitting roots

The [root theorems](roots.statements) allow different root lists on
the same heap. Lists X and Y cover one another if every member of X
is reachable from Y and every member of Y is reachable from X. This
includes permutations, duplicate roots and the omission of a root
already reachable through another one.

1. For a heap in allocation order, the marked set is the least closed
   set containing the roots. Thus every identity marked from X is
   marked from Y, and conversely. Two inductions on the heap then
   show equality of both the charge and the ordered list of survivors.
   `KV-ROOT-INDEPENDENT` concludes that collection produces the same
   heap and threshold.
2. `KV-MATCH` requires equal stack charges and the same fresh objects.
   It checks mutual coverage only when a collection is due. There is
   no condition on the roots between collections. The step then gives
   the same sample and the same accounting state for the next row.
3. `KV-ADAPT` accepts a proposed row if it passes that check, otherwise
   retaining the original. By induction on the history, `KV-ROOT-HISTORY`
   proves equality of the complete accounts. The checks concern the
   roots supplied to collection only. An implementation still has to
   supply every value that a later instruction reads.

In [shared.vm](shared.vm), 8,388,584 input bytes occupy 8,388,592 bytes.
A cons pointing to this string brings the heap exactly to the threshold.
Both registers hold references. `KV-SHARED-ROOT` checks that the cons
alone is sufficient as a root, and `KV-SHARED-PEAK` checks both samples.
With a 32-byte frame, the two instructions reach a peak of 8,388,640
bytes. The next threshold is 16,777,216. The rows are supplied
explicitly. On 2026-12-15 both machines agreed with the step and peak
predictions under `python3 -B vm/resource/test.py --native` from the
repository root.

For a particular implementation, establishing agreement on the stack
and allocation events and proving mutual coverage of the proposed
roots remain separate obligations.

## Checks between allocations

The [sweep theorems](sweep.statements) justify a collector that checks
the threshold only after instructions that can allocate, and at entry.

* Filtering a heap preserves its allocation order. Filtering by a fixed
  set of identities gives exactly the sum of their charges.
* Marking again from the same roots after filtering by the marks gives
  the same list of marks, even with repeated references. Each object
  dropped by the filter would also have been skipped when marking.
  `KV-COLLECT-TWICE` proves that immediate repetition of a collection
  with unchanged roots preserves both the heap and threshold.
* `KV-THRESHOLD` expresses the new threshold in terms of the bytes
  actually retained. For a positive total, twice that total is larger.
  For zero, the minimum threshold suffices. Thus `KV-RESERVE` gives a
  strict inequality between the retained charge and the new threshold.
* After every accounting step the charge is strictly below threshold,
  even on a step that triggered collection. Consequently `KV-QUIET`
  and `KV-IDLE` show that the next row, if it makes no allocations,
  requires no collection and leaves the heap and threshold unchanged.
  Its register roots can be arbitrary. The stack charge may still
  increase and must still contribute to the peak.
