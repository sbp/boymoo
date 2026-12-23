# Shared proof obligations

## Contract

Take a well-formed module and input under `vm/SPEC.md`. Relate an
abstract machine state to an arena and control state at each generated
block boundary. Require an initial zeroed arena, enough space for every
region and scratch operation, no counter overflow and successful host
I/O. The target proof supplies these conditions at startup or records
the corresponding implementation limit as a hypothesis. The result
should cover these observations.

* At every boundary the two machines have executed the same number
  of steps, with the same logical maximum up to that point. Represent
  a pending maximum by the larger of the stored peak and present
  occupancy. Inside a block a separate index records how many steps of
  its prepaid charge remain.
* Returning a string produces exactly those bytes and status zero.
  Refusal produces no output bytes and status one. In either case
  the diagnostic consists of the target label, the prescribed decimal
  counters and a line feed.
* Every finite prefix that fits the implementation extends this relation,
  including executions that repeatedly replace the top frame. Host
  exhaustion is a separate outcome. A fixed finite arena cannot support
  an unconditional termination or divergence equivalence.

The common theorem is conditional on a correct target interface. That
interface includes entry, generated control flow, fast primitive paths,
calls into Gamma, reentry, the two streams and exit. A proof for actual
files needs a target theorem discharging these conditions, including the
meaning of each emitted Gamma body. The code with a source in
`vm/TARGET/routines` is [machine
code](../FAST.md#machine-code-in-place-of-gamma) in place of compiled
Gamma, or an addition to it on AArch64 and RV64. A proof there must relate
the first to the Gamma text of its procedure. For the short way with
integers of one and two limbs, which is another algorithm, and is in Gamma
on WebAssembly, it must show that the result is that of `arithmetic`, with
the same words at the same place and the same charge.

## Components and estimate

A kLOC here is a thousand lines of maintained definitions, statements
and proof scripts. Generated certificates are excluded. Person-weeks
use a planning assumption of 250 reviewed lines per week. The ranges
are estimates for a mechanization with reusable arithmetic rewrites
and symbolic execution rules. Charge these components once across
all targets.

| Component | kLOC | Person-weeks | Main result |
|---|---:|---:|---|
| Gamma subset | 5–9 | 20–36 | Model procedure calls, locals, loops, globals, 64-bit arithmetic, memory and effects. Relate the shared source files to their parsed definitions. |
| Module image and blocks | 3–6 | 12–24 | Relate well-formed text to values, descriptors and operand vectors. Show that every transfer lands on a leader and each charge ends at the next leader or terminal operation. |
| Representation and allocation | 5–9 | 20–36 | Establish disjoint regions, exact widths, canonical tags, fresh identity and preservation under disjoint writes. |
| Collector | 7–13 | 28–52 | Verify forwarding, the queue of copied objects, root coverage, eventual completion and threshold reset. |
| Arithmetic | 12–24 | 48–96 | Prove signed limb operations, division, gcd, shifts, infinite signed xor, rational normalization, complex arithmetic and exact allocation of results. |
| Other primitives | 6–12 | 24–48 | Prove structural equality, strings and lists, character codes, symbol construction, package lookup, sharing and refusal. |
| Accounting | 3–6 | 12–24 | Relate deferred maxima and block charges to instruction samples, including refusal and suspended frames. |
| Runtime protocol | 3–5 | 12–20 | Compose startup, input string, call and result protocol, partial writes, decimal output, status and the induction over block runs. |
| **Shared total** | **44–84** | **176–336** | |

The estimate includes a semantic model of the Gamma subset used here.
A checked correspondence between that model and each target's
runtime bytes belongs to the target estimate. A verified compiler for
arbitrary Gamma programs, or a proof of the tools that built the host
compiler, would have wider scope. An alternative for a file theorem
is to check the emitted code and data against the module and a fixed
runtime contract after each translation. That approach can remove the
host compiler from the trusted base of each accepted instance. It
requires a separate completeness argument to show every compiler
success is accepted.

## Invariants behind the estimate

Associate each current abstract allocation with exactly one occupied
interval of the right size. Relabeling that interval changes neither
the represented value nor its identity. A collection temporarily uses
two maps, from each identity to its source and, after discovery, to
its unique copy. The source first word changes to a forwarding word
only after preserving the original contents needed to construct the
copy. Every slot behind the scan cursor has its final address, every
copied object has a reachable predecessor or a root, and the unscanned
suffix is an explicit work queue. Progress follows from the finite
sum of all source widths and monotone movement of the scan cursor.
At completion, show that following all register roots discovers exactly
the retained set. The scan must skip limb and string payloads, distinguish
control words from heap pointers and preserve the pair tag through a move.

The abstract exchange, root and reachability results described in
`vm/resource/identity.md` allow different concrete addresses and orders.
The missing bridge is from the actual words and loops to that account.
As a scale check, seven books for parts of this abstract problem
occupy 1,909 lines. The collector estimate allows several times that
size for the memory representation, loop invariants, copying proof
and composition. The 33 procedures of `numbers.gamma` have separate exactness,
normalization and space obligations. A few hundred lines apiece plus
larger inductions for the greatest common divisor, signed operations and
normalization give the arithmetic range. The lower estimates assume
common loop and memory lemmas work across procedures.

Run from the repository root. On 2026-12-23 the eight Gamma sources
occupied 1,776 lines with 84 procedure definitions. WebAssembly adds the
154 lines and two procedures of `vm/wasm/enter.gamma`. The last command
group measures the seven abstract proof books. Canonical source sizes
and build sequences are in `vm/runtime/README.md`.

```sh
wc -l vm/runtime/*.gamma vm/wasm/enter.gamma
grep -c '^proc ' vm/runtime/*.gamma vm/wasm/enter.gamma
for book in queue valid roots rename sweep threshold width
do
  cat "vm/resource/$book.statements" "vm/resource/$book.structured"
done | wc -l
```
