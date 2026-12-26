# Sizes of the compiler and resource books

Source sizes include the ACL2 statements and structured proofs in
each group, excluding shared dependencies unless marked as a total.
Certificate sizes include dependencies, so separate certificates may
contain some of the same proofs. All sizes are canonical bytes, without
what a file says to ACL2 alone. That is the settings by which it allows
unused variables, the measure of one function, and the calls that make a
list of the several values of a choice.
A dash indicates a subset checked as part of the row below it.
The [choice and ladder tests](EVIDENCE.md#compiler-proofs-and-limits)
report the sizes of their concrete examples separately.

## Integrated compiler and machine books

Each row measures a full check. The compiler rows are cumulative, with
overlapping dependencies. The final row uses the AArch64 instruction
theory. The certificate column includes the audited library. The source
column counts the combined statements and structured text, excluding
the library. These rows overlap with the individual books below.

| Integrated proofs | Source | Certificate |
|---|---:|---:|
| Event reader | 123,778 | 136,891 |
| Reader, pool and lowering | 605,113 | 590,938 |
| Scheduling and module delivery | 768,286 | 759,076 |
| Execution of serialized code and constants | 1,201,843 | 1,176,687 |
| Translator within limits, derived maps and refusal | 1,396,434 | 1,568,315 |
| Source checks, resolved entry and imports | 1,549,667 | 1,744,388 |
| Source forms, emitted bytes and frame safety | 1,846,126 | 2,005,458 |
| Core to direct IR execution and finite replay | 2,124,707 | 2,909,313 |
| The compiler's check and the theorem about the compiler | 3,828,196 | 6,835,963 |
| AArch64 CPU steps | 263,190 | 406,926 |

## Individual compiler and resource books

| Compiler proofs | Source | Certificate |
|---|---:|---:|
| Main compiler book | 119,233 | 119,678 |
| Directory refinement | 13,924 | 41,589 |
| Nested lambda bodies and operand resolution | 19,252 | 90,184 |
| Frame width | 10,813 | 62,344 |
| Call dispatch | 10,602 | 89,896 |
| Function scheduling | 14,740 | 55,053 |
| Scheduling through term and argument recursion | 18,396 | 125,334 |
| Function numbering at image construction | 11,944 | 138,515 |
| Compiler register write bounds | 25,515 | 170,180 |
| Progress of the function scheduler | 10,248 | 9,793 |
| Reference execution of numeric addresses | 21,418 | 148,138 |
| Single stream for nested applications | 23,785 | 172,215 |
| Expressions with lambdas in arbitrary positions | 43,934 | 207,730 |
| Numeric operand and argument bounds | 11,289 | 218,858 |
| Stack execution of the single stream | 13,966 | 222,207 |
| Finite call graph construction | 14,197 | 236,370 |
| Independence of the call list | 21,355 | 261,210 |

| Resource proofs | Source | Certificate |
|---|---:|---:|
| Main resource book | 87,191 | 166,363 |
| Allocation identity, roots and sweep | 31,438 | 182,761 |
| Reversal histories, allocation sites and length | 44,275 | 306,882 |
| Repeated collection | 26,102 | 223,079 |
| Fast instruction accounting | 5,100 | 5,247 |
| Partial block accounting | 1,897 | 8,282 |
| Instruction flow | 14,657 | 18,286 |
| Early compaction | 33,442 | 281,207 |
| Block counts for a compiled expression | 16,313 | 204,016 |
| Reversal block counting | 8,266 | 281,720 |
| Incremental collector | 16,851 | 200,631 |
| Sparse peak sampling | 12,514 | 212,738 |
| The account from the registers | 43,332 | 249,513 |
| Packed and wide pairs | 45,046 | 90,505 |
| Space for each move of an object | 2,289 | 214,431 |
| Two collections with sharing | 5,450 | 361,660 |
| New places and the references to them | 27,864 | 247,771 |
| Collector tables and distances | 247,630 | 584,323 |
| Stack execution and every block prefix | 6,381 | 265,659 |
| Reversal freshness and combined accounting | 21,203 | 549,112 |
| Reversal translation and sparse sampling including source and listing | 14,724 | 684,827 |
| Reference collector, registers and jumps | 118,646 | 215,156 |
| Reference equality | 49,217 | 58,697 |
| Joint counter proof | 19,378 | 331,685 |
| Joint example with two collections | 5,415 | 627,521 |

The compiler rows in this table sum to 404,611 bytes. The
[composition proof](proofs/README.md) is measured separately.

## Reproducing the sizes

The checks below ran from the repository root on 2026-12-25. The last
command measures source and generated certificate files, checks all
tables and verifies the compiler proof sum. Certificates are checked by
the compiled Boymoo checker in each book's script.

```sh
sh vm/proofs/reader/verified.sh
sh vm/proofs/reader/scope.sh
sh vm/proofs/reader/text.sh
sh vm/proofs/reader/used.sh
sh vm/a64/pilot/check.sh
sh vm/check.sh
sh vm/lowering/index/check.sh
sh vm/proofs/nested/check.sh
sh vm/lowering/shape/check.sh
sh vm/lowering/schedule/check.sh
sh vm/lowering/context/check.sh
sh vm/lowering/image/check.sh
sh vm/lowering/writes/check.sh
sh vm/lowering/progress/check.sh
sh vm/reference/check.sh --absolute
sh vm/reference/check.sh --flat
sh vm/reference/check.sh --tree
sh vm/reference/check.sh --slots
sh vm/transfers/check.sh --numeric
sh vm/transfers/check.sh --graph
sh vm/transfers/check.sh --unique
sh vm/transfers/check.sh --price
sh vm/check.sh --history
sh vm/check.sh --physical
sh vm/check.sh --translation
sh vm/resource/check-rename.sh
sh vm/resource/check-cycle.sh
sh vm/account/check.sh
sh vm/account/check.sh --early
sh vm/account/check.sh --prefix
sh vm/account/check.sh --sparse
sh vm/account/check.sh --space
sh vm/account/check.sh --address
sh vm/account/check.sh --distance
sh vm/account/check.sh --twice
sh vm/account/check-reversal.sh
sh vm/account/check-branch.sh
sh vm/reference/check.sh
sh vm/reference/check.sh --equality
sh vm/resource/check-counters.sh
sh vm/resource/check-counters.sh --twice
python3 -B vm/tools/proofs.py --check
```
