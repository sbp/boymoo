# Executing the serialized module

From the repository root, run

```sh
sh vm/proofs/module/check.sh
```

On 2026-12-15 the compiled checker accepted 1,201,733 canonical
source bytes and 1,176,478 certificate bytes including startup.
The command checks all the dependencies in one logical context.
Further arguments are paths to additional book stems.

## The claim

[KHM-EXECUTE](execution.statements) starts from a completed
bounded scheduler run. Suppose the resolved entry call F on
arguments B has a finite successful evaluation of depth D.
Then the following computation returns exactly the same tagged
answer, even if the answer contains NIL.

1. Extract the order of distinct calls from the source evaluation.
   Each key is a function number and its argument values. A key
   does not contain its result.
2. Run `KHM-RUN` with that list, the entry call, the text
   produced by `KC-IMAGE`, a symbol interpretation V and primitive
   facts Q. Read the functions and constants from this text.
   Each user answer comes from executing the decoded instruction
   rows on the actual arguments with a fresh register file.

The two computations in the conclusion are `KHM-EVAL` and
`KHM-RUN`. The latter gets the emitted module text as its sole
source of code and constants. D bounds the source computation
and is independent of the compilation bounds N and DEPTH.

## How the parts fit

* `KFD-MODULE-EQUAL`
  identifies the decoded function table, projected to numbered
  bodies, with the result of compiling every scheduled definition.
* [KHM-LOAD](data.statements) identifies the negative address
  store built from the serialized constant section with the
  store of the final pool after inserting package imports.
* `KHM-ENTRY` uses `KCP-ALL` and `KCP-VECTOR` to establish
  `KHD-READY`. `KHD-EXECUTE`
  then discharges the call and row execution obligation.
  The source directory uses the same schedule with resolved
  terms, lexical entries and pool values.

## Hypotheses and scope

`KFI-STEPS` supplies the typing and serialization conditions
of each scheduled body. `KHM-READY` asks for lexical package
records, a valid constant pool before inserting imports,
`KCP-DIRECTORY` with respect to the final pool, and a proper
primitive table that supplies no answers for user functions
or reserved instructions. These conditions concern the inputs
of the execution theorem. None assumes agreement of results.

The source semantics at this boundary is `KUE-EVAL` on
expressions after name resolution, literal resolution and binding
expansion. The result is a finite evaluation theorem under V
and Q. Its scope excludes validating the entire source grammar,
implementing primitives, native execution and resource counts.
The key order witnesses the finite derivation. It imposes no
requirement that executables memoize calls.
