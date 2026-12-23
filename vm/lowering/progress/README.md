# How many steps does the scheduler need?

Consider KSG-RUN in `vm/lowering/image`. It starts with one
resolved entry, a bound on the number of scheduler steps and a
separate bound on the depth of expression compilation. A pending
state has a pair in its first field. Its second field P lists the
names of the functions already processed, newest first. Each step
compiles one body, reloads the queue, produces the image arguments
or refuses an entry of the wrong arity.

**KSP-PROGRESS** in the [statements](progress.statements) says
that if the run is still pending after n steps and has processed
p names then n ≤ 2p + 1. Consequently, if B is an upper bound
on the number of names processed in any pending state, then
2B + 2 steps suffice to leave the pending states. The proof
requires no condition on intermediate queues or expression depth.

## Counting in unary

The [proof](progress.structured) represents each unit by a list
cell. KSP-COVER N K means that N has at most as many cells along
its cdr chain as K. It removes one cell from each list until N
runs out, accepting the comparison, or K runs out first, rejecting
it. KSP-DOUBLE P makes two cells per name. KSP-TICKS N B adds
one cell to B for every step in N.

KSP-LIMIT assigns each pending state a number of cells based on
the phase of the scheduler.

| Phase | Limit |
|---|---:|
| The current batch is empty and another batch is waiting. | 2p |
| The current batch contains a name to process. | 2p + 1 |
| The current batch and the waiting field are empty. | 2p + 2 |

The limit starts at one. Processing a name adds two cells to
the base, so the limit increases by at least one regardless of
the next phase. Reloading a batch empties the waiting field, so it
moves to the second or third phase. A step out of the third phase
exits. An arity refusal also exits.

KSP-BOUND compares the elapsed steps plus one against this limit,
accepting either exit unconditionally. KSP-STEP handles the three
phases. KSP-ADVANCE extends the result to states that have exited.
KSP-RUN proves the invariant by induction on the list of steps.
KSP-PROGRESS specializes it to the initial state, comparing n + 1
with 2p + 2.

This argument bounds scheduler steps alone. For a text without a fault,
`KCF-FINISHES` in the
[theorem's book](../../proofs/used/README.md#where-limits-stand-in-the-definitions)
gives a number of steps, and a recursion depth for the body of each
function, that suffice.

## Reproduction

From the repository root run `sh vm/lowering/progress/check.sh`.
On 2026-12-15 the compiled checker accepted the selected events
with an empty library. The statements and proof occupy 10,248
canonical bytes. Including dependencies the selected source
occupies 24,396 bytes and the certificate occupies 9,793 bytes.
These files have the stem
`build/vm/lowering/progress/progress-audit`.

After building both VMs and running the check above, run
`sh vm/test-checker.sh --fast --progress-proofs` from the
repository root. On 2026-12-22 the native checker and the checker
running on each VM accepted the certificate. Each guest reported
25,553,419 instructions and 7,999,976 peak bytes.
