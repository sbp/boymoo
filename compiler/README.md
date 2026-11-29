# The compiler

The compiler of `PLAN.md`, step 7: a program in ACL2 Light (the subset of ACL2 that the header of `bootstrap/light-to-core.core` defines, whose definitions are ACL2 Core once ACL2 has expanded their macros) that turns ACL2 Core program text into an executable for aarch64, for macOS or for Linux, or for x86-64 Linux, through a series of small passes: from resolved terms to an SSA intermediate language like QBE's, optimised there, and only in its last passes into the instructions of the target. It writes every byte of the executable itself, the code signature that macOS requires included, and uses no assembler, linker or library; the executable makes its system calls directly. The executable computes the 32 primitive functions on every datum, numbers of every kind included, and the five functions of the reference runner's prelude (`runner/README.md`), and gives the values that the reference runner gives with `-j`. ACL2 certifies the compiler; the reference runner runs it once, to compile it; the compiled compiler, compiling its own input, gives its own bytes again.

`compiler/DESIGN.md` gives the design of the compiler: the passes, their languages and the calling convention. This document describes the parts of the compiler; how the passes are joined; the back end (passes P6 to P9) and its language MIR in detail; the commands that build, bootstrap, test and measure the compiler; and the results, with what is still missing. Paths are given from the root of the repository, from which every command is run.

## The parts

| File | What it is |
|---|---|
| `DESIGN.md` | The design: the passes, the languages L1, QIR-A, QIR-M and QIR-L, and the calling convention. |
| `package.lsp` | The package `BOYMOO-COMPILER`, in which the compiler's books are written. |
| `read.lisp` | The reader: it reads the forms of the input, laid out freely with comments, resolves bare symbols in the current package that `in-package` sets, writes each quoted datum as its canonical text, and decodes strings and symbols written between delimiters. |
| `index.lisp` | The index of definitions and attachments, which also follows attachment chains and lists the primitives and the functions of the prelude. |
| `data.lisp` | The data builder: it lays out the constants, symbols and packages of the program in the static block. |
| `a64.lisp` | The assembler, which turns assembly items into A64 instructions and data, and the tables that the compiler looks names up in. It compares two integer or two string keys of its tables directly. |
| `x64.lisp` | The assembler for x86-64, which turns the items of x86-64 into instructions and data: integer instructions of the original x86-64, with `cmov`, in the forms that the system's assembler chooses for them. |
| `macos.lisp`, `sha256.lisp` | The system routines for macOS, and the writer of the signed Mach-O file, with SHA-256 for its signature. |
| `linux.lisp` | The system routines for Linux, for aarch64 and for x86-64, and the writer of the ELF64 file for each. |
| `runtime.lisp` | The runtime for aarch64, as assembly items: memory and its collector, the primitives, the functions of the prelude, reading and writing. Its collector keeps a nursery that grows with the heap, and collects the old generation in full when it passes a threshold ("The runtime", below). |
| `x64-runtime.lisp`, `x64-runtime-memory.lisp`, `x64-runtime-numbers.lisp`, `x64-runtime-primitives.lisp` | The runtime for x86-64: the routines of `runtime.lisp`, under the same labels and in the same order, written for x86-64 in three parts, memory with symbols and stops, numbers, and primitives with sequences, which `x64-runtime.lisp` joins ("The runtime on x86-64", below). |
| `rt-qir.lisp` | Routines of the runtime written as QIR-M functions (`rt-qir:LENGTH`, `rt-qir:EQUAL` and others), which P4 calls and the back end compiles like any function. |
| `qir.lisp` | What the passes on QIR share: recognisers of well-formed QIR, predecessors, reverse post-order, dominators, liveness, a printer and the table of the runtime's routines. |
| `resolve.lisp` | P1: definitions to L1, resolved terms. |
| `simplify.lisp` | P2: L1 to L1: inlining of small definitions by one rule for all, folding of constants, removal of dead bindings. |
| `lower.lisp` | P3: L1 to QIR-A, SSA form, a self tail call becoming a loop. |
| `expand.lisp` | P4: QIR-A to QIR-M: each primitive expanded into word operations on the data representation, with calls of the runtime for the slow cases. |
| `opt.lisp` | P5: QIR-M to QIR-M: value numbering, folding, removal of dead code, simplification of the graph, sinking, jump threading and loop-invariant code motion. |
| `abi.lisp` | P6: QIR-M to QIR-L: out of SSA form, and the collector's frame. |
| `isel.lisp` | P7: QIR-L to MIR. |
| `rega.lisp` | P8: register assignment on MIR, with the registers of the target. |
| `emit.lisp` | P9 for aarch64: MIR to assembly items. |
| `x64-emit.lisp` | P9 for x86-64: MIR to the assembly items of `x64.lisp`. |
| `compile.lisp` | `COMPILE-TEXT`, which joins the passes. |
| `proofs/` | Proofs about the passes; proofs about the reader, the index, the data builder, the assembler and the writers of executables, in `proofs/foundations/`, `proofs/assembly/`, `proofs/data/` and `proofs/linux/`; and `proofs/rega-check.lisp`, the validator of register assignment that the driver runs on every function (`compiler/proofs/README.md`). |
| `build.sh` | Certifies and exports the books. |
| `bootstrap.sh` | Builds the compiler, has the reference runner compile it, has the result compile it again, and compares the two. |
| `compile.sh` | Compiles an input with the compiler on the reference runner. |
| `bench/` | Benchmarks of the executables that the compiler writes (`compiler/bench/README.md`). |
| `checker-entry.lisp` | The entry by which the compiled checker reads its five inputs from one string ("The compiled checker", below). |
| `build-checker.sh`, `check.sh`, `frame.sh` | `build-checker.sh` builds the compiled checker; `check.sh` runs it on four files, as `checker/check.sh` runs the checker on the reference runner; `frame.sh` holds the shell function that writes a file as one field of its input. |
| `prover-entry.lisp`, `build-prover.sh` | The framed entry and build command for the executable described in `prover/README.md` ("The compiled prover", below). |
| `decode.sh` | The shell function that turns the string that the reference runner prints, which may hold any byte and span lines, into its bytes, for `compiler/compile.sh`, the tests and `compiler/model/a64-test.sh`. |
| `target.sh` | The shell functions that name this machine's target, write the target statement for it and choose the compiled compiler, for `bootstrap/run.sh` and for the scripts that compile a program and run what they compile ("The machine's target", below). |
| `readback.sh` | The shell function that checks a readback file of the exporter, reading its forms with the forms tool, for the scripts that export books. |
| `test-front.sh`, `test-a64.sh`, `test-x64.sh`, `test-numbers.sh`, `test-symbols.sh` with `test-symbols.txt`, `test-targets.sh`, `test-checker.sh` | The tests ("Tests", below). |
| `model/` | Models in ACL2 of ACL2 Core and of A64, the machine, with their tests (`compiler/model/README.md`). |

## Building, bootstrapping and testing

```
sh compiler/bootstrap.sh
```

has `compiler/build.sh` certify the books in `build/compiler/acl2/` and export them, and writes the compiler's input `build/compiler/compiler.input`, whose entry is `BOYMOO-COMPILER::COMPILE-TEXT`. The reference runner then runs the compiler on that input, through `compiler/compile.sh` with a limit of 1,024 megabytes, and writes `build/compiler/compiler-1`; `compiler-1` compiles the same input to `build/compiler/compiler-2`. The script prints the time of each step and compares `compiler-1` with `compiler-2`, which must be identical. It needs `acl2`, `build/runner/boymoo-run` (or the runner that `RUNNER` names) and `build/export/library.statements`. Each executable is written under a temporary name and then renamed, so that a copy still running from an earlier bootstrap is not changed under it (macOS stops a program whose signed file is rewritten in place). `compiler/build.sh` writes each of its files in the same way. Under the suite of `suite/README.md` (`BOYMOO_SUITE` set), the job `compiler.build` runs `compiler/build.sh`, which then exports the compiler's last book every time it runs, and the job `compiler.bootstrap` runs `compiler/bootstrap.sh`, which then does not run `compiler/build.sh` itself.

**The machine's target.** The compiler writes an executable for arm64 macOS unless its input holds a target statement. The scripts that compile a program and then run what they compiled, `bootstrap.sh`, `build-checker.sh`, `build-prover.sh`, `test-front.sh`, `test-numbers.sh`, `test-symbols.sh`, `canonicaliser/build.sh` and `bootstrap/light-to-native.sh`, and the tests of `bootstrap/test/` that compile, add to each input the target statement for the machine they run on, which `target.sh` writes: none on macOS for arm64, `(target x64)` on Linux for x86-64, and `(target linux)` on Linux for aarch64. On any other machine they stop with status 2. `bootstrap/run.sh` takes the machine's target from the same file. `canonicaliser/build.sh` and `bootstrap/light-to-native.sh` take their compiler from it too (`need_compiler`): the one that `COMPILER` names, or `build/compiler/compiler-2`, or else the bootstrap's `build/bootstrap/core-to-native.macos`, `.x64` or `.a64`, which needs no ACL2.

```
sh compiler/compile.sh [-v] [-m MEGABYTES] INPUT > EXECUTABLE
```

compiles an input with the compiler on the reference runner, with its prelude, after `sh compiler/build.sh`; with `-v` the runner also prints its time and peak of memory, and with `-m` it holds at most `MEGABYTES` megabytes (`runner/README.md`). It keeps its working files in a new directory under `build/compiler/`, or under `BOYMOO_SCRATCH` if that is set, as the tests below do with theirs.

Beside the compiler's statements and program text, `compiler.statements` and `compiler.program`, `compiler/build.sh` writes `ground.program`, the definitions of the ground theory, and `library.statements`, the forms of ACL2's library that the compiler calls; the canonicaliser (`sh canonicaliser/canonicalise.sh -w define`) and `checker/library.sh` pick them out by reading the forms, whatever their layout. The library leaves out the definitions of `ACL2::HARD-ERROR` and `ACL2::THROW-NONEXEC-ERROR`, since the statements that `compiler/build.sh` gives `checker/library.sh` define both before the compiler's own: ACL2 defines each to return `NIL`, but runs each as an error that ends the computation. With no definition, a call of either stops, as in ACL2; with its definition, it would return `NIL`, and the compiler would go on as if there were no error. Every script of this directory that needs the package statements of a text, to put them before program text, has the canonicaliser pick them out (`sh canonicaliser/canonicalise.sh -w package -w hidden-package`), and joins texts with a line feed between them. `build-prover.sh` takes the define and attach forms that the prover's entry reaches with the forms tool, `sh forms/forms.sh reach`. The canonicaliser and the forms tool run compiled by this compiler; `build.sh` and `bootstrap.sh`, which run before any compiler exists, set `TOOLS_ON_RUNNER`, by which the two run on the reference runner instead (`canonicaliser/README.md`).

```
build/compiler/compiler-2 < INPUT > EXECUTABLE
```

compiles an input; `chmod +x EXECUTABLE` makes the result executable.

**The list of books.** The books of the compiler are written out by hand in four scripts, which must all name the same books: the default list of `compiler/build.sh` and the list of `compiler/bootstrap.sh`, in an order in which each book comes after the books it includes; and the lists of `bootstrap/run.sh` and `bootstrap/test/light-text.sh`, in the order in which ACL2 takes the books when it includes `compile.lisp`, each book's `include-book` forms depth first, which is the order of the events that the exporter writes. A book added to the compiler goes into all four, or the bootstrap's compiler is not made from the same program text as the compiler that `compiler/bootstrap.sh` makes. `compiler/proofs/certify.sh` lists, in its variable `compiler_books`, only the books that the proofs include. The suite reads the lists of `compiler/build.sh` and `bootstrap/run.sh` for the inputs of its jobs (`suite/jobs/compiler.py`, `suite/jobs/bootstrap.py`).

## The input and the executable

The input is program text in the format of `spec/formats.md`: the `package` and `hidden-package` statements (section 5), and the `define` and `attach` forms of the program and of every function it calls, those of the ground theory and of ACL2's library included; one form `(entry NAME)`, which names the function, of one argument, to which the executable gives its standard input; and, for aarch64 Linux, one form `(target linux)`, or, for x86-64 Linux, one form `(target x64)`, whose second element is a word like the first. With no target form the executable is for macOS on aarch64, and an input names at most one target. `index-forms` reads `(target linux)`; the driver takes `(target x64)` out of the forms before it indexes them (`x64-target-forms` in `compile.lisp`). As the reference runner does, the compiler takes the last definition and the last attachment of each name. The entry form may stand anywhere among the others.

The input is read as `spec/formats.md` says any text of ACL2 Core is read. Its forms may be laid out freely: whitespace is a run of spaces, line feeds and comments, a comment runs from `;` to the end of its line, and a form ends where its outermost parenthesis closes. A symbol may be written without its package after an `in-package` statement, which sets the current package for the forms after it; the input starts with none. A string, a part between bars and a character hold any byte as itself. The reader gives every symbol its package and every quoted datum its canonical text before anything else sees them, so that a text and its canonical text compile to the same executable, byte for byte; `test-front.sh` checks that for programs laid out over many lines, with comments, bare symbols and strings of any bytes.

An optional form `(heap-limit N)` gives the size of each of the copying collector's two spaces in mebibytes (MiB, or 2<sup>20</sup> bytes). `N` is a decimal integer from 1 through 4096. The compiler accepts one such form. The default is 4096 MiB. The static block, the two stacks, standard input and separately mapped strings each have their own storage, so peak resident memory can exceed this limit.

The executable reads all of its standard input as one string, applies the entry function to it, writes the value, which must be a string, to standard output, and exits with status 0. Where it has no value to write, it writes a line to standard error and exits: with status 1 where there is no value (a call of a function with no definition and no attachment, `pkg-imports`, `pkg-witness` or `symbol-package-name` where they give none, or a value that is not a string), with status 2 where it cannot read its input or write its output, or the package `ACL2` is not declared, and with status 3 where memory is exhausted.

## What the compiler accepts

The compiler rejects, at compile time, program text that is not in the format, as the reference runner does, and computes from the rest the values that the runner computes. Among the texts that both reject, `test-front.sh` ("Tests", below) checks these:

- a package declared twice with different imports (a package declared more than once is visible if any of its statements is a `package` statement);
- a symbol written with a package other than its home package, as `ACL2::CAR` for `COMMON-LISP::CAR`, which `ACL2` imports;
- a string, or a symbol between bars, with a backslash before a byte that is neither its closing delimiter nor a backslash;
- a character written with more than its one byte, as `#\41` or `#\Space`;
- a lambda with the same formal twice;
- a formal whose name begins with `&`, or begins and ends with `*`, which the variable rule of `spec/language.md`, section 5, excludes;
- a form `(attach F COMMON-LISP::IF)`, which ACL2 refuses: `IF` is not called with its arguments evaluated;
- a number not in the text of `spec/formats.md`, section 2, such as `+5`, `007`, `-0`, `2/4` or `1/0`, and any other run of plain characters that holds a digit and begins with a digit, `+`, `-`, `.`, `^` or `_`, or that is made only of dots; a complex rational whose parts are not so written, or whose imaginary part is 0;
- two forms with no whitespace between them, whitespace after `(` or before `)`, and a form that the text ends before it is finished;
- a tab, a carriage return or a byte above 126 anywhere but inside a string, a part between bars or a character, a comment included;
- a lower-case letter in a symbol outside bars, a bare symbol with no current package, and a bare symbol between bars that needs none;
- an `in-package` statement whose datum is not a string, or that names a package that is not declared before it or is hidden.

`quote` is recognised only where a term is expected, so that `COMMON-LISP::QUOTE` may be a formal and a variable. An entry function with no definition and no attachment is compiled, and the executable stops when it calls it, as the runner does. A rejected text stops the compiler with status 1 and the line `no value: a call of a function that has no definition and no attachment: ACL2::HARD-ERROR` ("Building, bootstrapping and testing", above), where the runner stops with status 2 and says what is wrong.

## The data

A datum is a word of 64 bits. A reference to an object is its offset in bytes from the base of the heap, which `x28` holds (`r15` on x86-64), so that the runtime can copy the static block to the base and use it with no relocation.

| Low bits | Datum |
|---|---|
| `...1` | an integer `n`, from -2<sup>62</sup> to 2<sup>62</sup> - 1, as `2n + 1` |
| `...000` | a cons: the offset of two words, its `car` and its `cdr` |
| `...010` | an object with a header: its offset plus 2 |
| `...100` | a character of code `c`, as `8c + 4` |

An object with a header begins with the word `(size << 8) | type`, where `size` counts the bytes after the header before any padding; objects are aligned to 8 bytes.

| Type | What follows the header |
|---|---|
| 1 | a string: its bytes |
| 2 | a symbol: its name, a string, and the number of its package, an integer |
| 3 | an integer outside the range above: its sign, 0 or 1 for negative, then the digits of its magnitude in base 2<sup>32</sup>, one to a word, the least significant first, the most significant not 0 |
| 4 | a fraction in lowest terms: its numerator and its denominator |
| 5 | a complex rational: its real part and its imaginary part, which is not 0 |
| 6 | a vector: its words |

Every number is held in one way only, so that two numbers are equal exactly when they are held alike.

**The static block** holds the program's constants, the symbols it names and its packages. It stays at the base of the heap and is never moved, and only its word at offset 24 refers to the rest of the heap. Its first words:

| Offset | Word |
|---:|---|
| 0 | the size of the static block in bytes |
| 8 | the package table: entry `p` is a vector of the name of package `p`, its imports and its symbol `ACL2-PKG-WITNESS`, or `NIL` in place of that symbol for a hidden package |
| 16 | the symbol table: a vector of 4,096 buckets, each a list of conses of a key and a symbol |
| 24 | the table of the symbols made while the program runs, a vector, or `NIL` before the first is made; the collector takes this word as a root |
| 32 | the symbol `COMMON-LISP::NIL`, whose datum is therefore 34 |
| 56 | the symbol `COMMON-LISP::T`, whose datum is therefore 58 |

The packages are numbered from 0 in the order of their first declaration, by a `package` or a `hidden-package` statement. A symbol is in the bucket of its name in its own package and in that of every package that imports it, under the key of that package: the cons of the package's number and the name. The bucket of a name in package `p`: let `h` be 0, and for each byte `b` of the name let `h` be the low 24 bits of `33h + b`; the bucket is the low 12 bits of `h + 7919p`.

When the input specifies a heap limit, a word holding the limit as an immediate integer follows the symbol buckets at the end of the static block. The runtime distinguishes it by its low bit. A bucket holds an even word, either a cons reference or the datum for `NIL`.

## The runtime

`runtime.lisp` provides the routines below, with the contracts that it gives in a comment before each; "Memory", below, describes its collector.

| Register | Use, once `rt:start` has set up the runtime |
|---|---|
| `x28` | the base of the heap, which never changes |
| `x27`, `x26` | the next free address for objects with a header, and the limit of that address; allocating an object with a header raises `x27`, allocating a cons lowers `x26`, and a collection can change both |
| `x25`, `x24` | the next free word of the value stack and its limit; growing the stack can raise `x24` within a fixed reservation |
| `x23` | the lowest value that `sp` may take in the prologue of a compiled function |
| `x19` to `x22`, `x29` | kept by the routines of the runtime that return |
| `x0` to `x17`, `NZCV` | free across calls of the routines; the runtime states where a routine keeps more |
| `x18` | never used; the system reserves it |
| `sp`, `x30` | the machine stack pointer, a multiple of 16, and the link; a call that returns restores the caller's `sp` and returns through the link it was given |

Compiled functions keep `x23` to `x28` and `sp`; what else they keep, and how they pass arguments and results, is given in `compiler/DESIGN.md`, section 4.

**The value stack** holds the data of the calls in progress that the collector must see. **The collector** finds every datum in use among the words of the value stack below `x25` and the word at offset 24 of the static block, and moves the objects of the heap outside the static block. A datum that must live across a call, or across a routine that can allocate, is kept on the value stack and loaded again after it: a register keeps its bits, but the object they refer to may have moved. The static block, and strings mapped apart from the heap ("Memory", below), keep their addresses. The words of the machine stack are not roots.

**The routines of the runtime** take their arguments in `x0` onwards and return a datum in `x0`. Those in the table below that return keep `x19` to `x23`, `x25`, `x28`, `x29` and `sp`, and change `x24`, `x26` and `x27` only as the table says. The routines that only the runtime calls have their contracts in `runtime.lisp`, in a comment before each.

**The natives.** The only functions that the compiler computes otherwise than by their definitions are the 32 primitives and the five functions of the prelude listed in `index.lisp`, chosen by name. A call of one of the five computes what the routine `jet:NAME` computes, whatever the program text says of the function, as with the reference runner's `-j`, and a call of a primitive what its routine `prim:NAME` computes, where `NAME` is the symbol as written; the compiler computes some of these calls in the compiled function's own code and makes the rest calls of the routines. It never recognises a function of a program by its name or by the shape of its definition and replaces it with other code. `compiler/DESIGN.md`, section 3, "QIR-M", gives which calls it computes in its own code.

**The program's entry.** `rt:start` copies the static block from the label `data:static`, reads standard input, pushes the string on the value stack, calls the label `rt:entry`, writes the string it returns, and exits. The compiler writes `rt:entry` as an adapter that calls the entry function ("P9, emission", below).

The routines that compiled code calls, and their contracts. A primitive or a function of the prelude is named here without its package, which `index.lisp` gives. The free set is `x0` to `x17` and `NZCV`. "Changes" lists what a routine may change apart from its result. A routine that allocates may collect.

| Routine | Takes | Gives in `x0`, or does | Changes | Allocates |
|---|---|---|---|---|
| `prim:BAD-ATOM<=` | two arguments, not read | `NIL` | nothing | no |
| `prim:CAR`, `prim:CDR` | one argument | a field of a cons, or `NIL` | `NZCV` | no |
| `prim:CONSP`, `CHARACTERP`, `STRINGP`, `SYMBOLP`, `INTEGERP`, `RATIONALP`, `COMPLEX-RATIONALP`, `ACL2-NUMBERP` | one argument | `T` or `NIL` | `x1`, `x2`, `NZCV` | no |
| `prim:CHAR-CODE`, `CODE-CHAR` | one argument | a code or a character | `NZCV`, and `x1` for `CHAR-CODE` | no |
| `prim:NUMERATOR`, `DENOMINATOR`, `REALPART`, `IMAGPART` | one argument | a part of a number | `x3` to `x5`, `NZCV` | no |
| `prim:EQUAL` | two arguments | `T` or `NIL` | `x1` to `x12`, `NZCV`, `x24` | no |
| `prim:PKG-IMPORTS`, `PKG-WITNESS` | one argument | the imports or the witness, or a stop | `x1` to `x9`, `NZCV` | no |
| `prim:SYMBOL-NAME`, `SYMBOL-PACKAGE-NAME` | one argument | a string, or a stop | the free set, `x26`, `x27` | only for the empty string given for an argument that is not a symbol |
| `prim:CONS`, `COERCE`, `INTERN-IN-PACKAGE-OF-SYMBOL` | two arguments | a cons, a string or list, or a symbol | the free set, `x24`, `x26`, `x27` | yes |
| `prim:BINARY-+`, `BINARY-*`, `<`, `COMPLEX` | two arguments | a number, or for `<` `T` or `NIL` | the free set, `x24`, `x26`, `x27` | yes |
| `prim:UNARY--`, `UNARY-/` | one argument | a number | the free set, `x24`, `x26`, `x27` | yes |
| `jet:LENGTH` | one argument | a length | `x1` to `x3`, `NZCV` | no |
| `jet:CHAR` | two arguments | a character or `NIL` | `x1` to `x5`, `NZCV` | no |
| `jet:ASH`, `jet:BINARY-LOGXOR` | two arguments | an integer | the free set, `x24`, `x26`, `x27` | yes |
| `jet:SUBSEQ` | three arguments | a string or list | the free set, `x24`, `x26`, `x27` | yes |
| `rt:grow` | in `x0`, the address that the next free word must be able to reach | raises `x24` to cover it, or stops; keeps `x0` | `x8` to `x12`, `NZCV`, `x24` | no |
| `rt:deep` | nothing | stops with status 3 | does not return | no |
| `rt:undefined` | in `x0`, the symbol of a function with no definition | stops with status 1 | does not return | no |
| `rt:alloc` | in `x0`, a number of bytes, a multiple of 8 | the address of that many free bytes | the free set, `x26`, `x27` | yes |
| `rt:stop` | the status in `x0`, and the address and length of a message in `x1` and `x2` | writes the message and a line feed to standard error and exits | does not return | no |
| `rt:start` | the static block | sets up memory, runs the program and exits | does not return | yes |

`prim:CAR`, `prim:CDR` and `prim:CONSP` are part of this interface, although the compiler computes those primitives in the function's own code. The private routine `rt:ensure-stack` takes in `x8` the address that the value stack must reach, keeps `x0` to `x8` and cannot collect; the slow path of `CONS` calls it while its arguments are still in registers, then pushes both before calling `rt:alloc`, and loads them again from the value stack before it writes the cons.

The length in a string's header counts its bytes and not the padding after them. A hidden package has `NIL` in place of its witness in the package table, and its imports are in the symbol table, for interning. The collector copies the digits of an integer of type 3 as bytes, and follows both words of a fraction or a complex rational.

**Symbols made while the program runs.** Interning looks first in the static symbol table, which also resolves imports, and then in the table at offset 24: a vector of the number of its entries and its buckets, each a list of entries that hold a symbol and the hash of its name. A table of 2<sup>k</sup> buckets uses the low `k` bits of the hash of "The data", with the package's number added as there. The table starts with 16 buckets and doubles before an insertion into a full table, placing each entry again by its hash. Through the table, the collector reaches every symbol made and its name, which are never collected.

**Memory.** Each of the two spaces of the collector reserves 4 GiB of addresses by default, or the size specified by `heap-limit`, and the objects of both generations together fit in the capacity of one space. Objects are made in a nursery, objects with a header from one end and conses from the other, within a budget: 1 MiB while the old generation holds less than 128 MiB, and otherwise an eighth of the old generation, up to 32 MiB; always at least the pending request, and at most what the space has left. When the budget is spent, a minor collection copies the objects of the nursery that are in use into the old generation, which grows by bump allocation in the other space, objects with a header from one end and conses from the other. The data of ACL2 Core are never changed after they are made, so an object can refer only to objects older than itself, except in the table of symbols made while the program runs, where interning and the doubling of the table write; the runtime records those writes, and a minor collection takes as roots the value stack, the word at offset 24 of the static block, and the entries of the table so written. A full collection, which copies the old generation into the nursery's space and makes the old generation's space the nursery, follows a minor one when the pending request does not fit, when the old generation has reached its threshold, or, while the old generation holds less than 128 MiB, when the nursery has taken 32 MiB since the last full collection or a request of more than 1 MiB comes while the strings mapped apart take much memory. After a full collection, the threshold is twice the bytes that survived, three halves of them when 128 MiB or more survived, three times them when from 1 to 8 MiB survived and the collection freed at most an eighth of what it copied from, and at least 1 MiB. An allocation that does not fit after a full collection stops with status 3. A collection gives back to the system the pages it used at both ends of the space it leaves, rounded out to 64 KiB. Standard input is read into a mapping of its own, and every string of 256 KiB or more is allocated in one; such strings keep their addresses, and a full collection marks those it reaches, unmaps the rest, and sets a budget for further mappings. The value stack reserves 1 GiB of addresses, and the machine stack is a mapping of 64 MiB.


### The runtime on x86-64

`x64-runtime.lisp` joins the runtime for x86-64 from `x64-runtime-memory.lisp` (memory and its collector, symbols, and the stops), `x64-runtime-primitives.lisp` (the primitives and the sequences) and `x64-runtime-numbers.lisp` (integers, division, bits and rationals). They hold the routines of `runtime.lisp`, under the same labels and in the same order, each with its contract for x86-64 in a comment before it. The data, the static block, the 128 bytes of runtime state below the base of the heap, the collector and its policy are as on aarch64. The runtime uses the integer instructions of the original x86-64 and `cmov`, and no later extension. x86-64's `div` and `idiv` stop the process for a divisor of 0 or a quotient that does not fit, where A64's divisions give 0, so each division of the runtime for x86-64 has a comment before it that shows why its divisor is not 0 and its quotient fits.

| Register | Use, once `rt:start` has set up the runtime (the aarch64 register in brackets) |
|---|---|
| `r15` | the base of the heap, which never changes (`x28`) |
| `r12`, `r13` | the next free address for objects with a header, and the limit of that address (`x27`, `x26`) |
| `r14` | the next free word of the value stack (`x25`) |
| the word at `[r15 - 136]` | the limit of the value stack (`x24`) |
| the word at `[r15 - 144]` | the lowest value that `rsp` may take in the prologue of a compiled function (`x23`) |
| `rbx`, `rbp` | kept by the routines of the runtime that return (`x19` to `x22`, `x29`) |
| `rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8` to `r11`, the flags | the volatile set, free across calls of the routines (`x0` to `x17`, `NZCV`) |
| `rsp` | the machine stack, which `call` and `ret` use for the return address; nothing needs it aligned to 16 (`sp`, `x30`) |

A routine takes its arguments in `rax`, `rdi`, `rsi`, `rdx`, `r8` and `r9`, in that order, the argument that is in `xK` on aarch64 in the K-th of these, and gives its result in `rax`. Every routine that returns keeps `rbx`, `rbp`, `r14`, `r15` and `rsp`, and keeps `r12`, `r13` and the limit at `[r15 - 136]` unless it allocates or grows the value stack. The back end takes every routine of the table above to change the whole volatile set (`x64-emit-routine-changes` in `x64-emit.lisp`); the comment before a routine says where it changes less. `rt:ensure-stack` takes in `r11` the address that the value stack must reach, raises the limit to cover it or stops with status 3, changes only `r11` and the flags, and never collects; `rt:stop` takes the status in `rax` and the address and length of the message in `rdi` and `rsi`; `prim:COMMON-LISP::CONS` takes the car and the cdr in `rax` and `rdi`, and its fast path is the one that the back end writes inline. The routines of `rt-qir.lisp` keep `rbx`, `rbp`, `r12` to `r15` and `rsp`. As on aarch64, the runtime keeps 16 KiB of machine stack below the limit at `[r15 - 144]` for the routines.

## Numbers

The numeric primitives compute on integers, fractions and complex rationals, with ACL2's completions: arithmetic takes an argument that is not a number as 0, and the reciprocal of 0 is 0; `complex` takes an argument that is not rational as 0; `<` orders numbers by their real parts, and then by their imaginary parts.

Integers outside the immediate range are added and subtracted digit by digit with a carry or a borrow, and multiplied by the schoolbook method with 64-bit products. Division is long division: the divisor is normalised, and each digit of the quotient is estimated from the two leading digits of the part of the dividend under it; a divisor of one digit uses the machine's division directly. A fraction is reduced by the greatest common divisor, found by Euclid's algorithm of successive remainders. Complex rationals are computed by the rational operations on their parts.

`ash` shifts by whole digits and then by the remaining bits, rounding toward negative infinity on a shift to the right. `binary-logxor` converts the digits to and from two's complement as it goes. Both take an argument that is not an integer as 0. `length` counts the bytes of a string or the conses of a list. `char` and `subseq` take an index that is not a positive integer as 0; `subseq` takes its length from the difference of its end and its start, and a `NIL` end as the length of the sequence.

Arithmetic on immediate integers uses the machine's operations when the result is immediate too. The general routines for integers reserve the storage for their digits with `rt:alloc`, find their operands again after it, and finish the result before they can allocate again; those for fractions and complex rationals keep their intermediate data on the value stack.

## The system

The runtime uses these routines on both systems. Each that returns gives its result in `x0`.

| Routine | What it does |
|---|---|
| `sys:map` | maps the number of bytes in `x0` as zero bytes that can be read and written, and gives their address, or 0 |
| `sys:release` | gives back to the system the pages of the page-aligned address in `x0` and the number of bytes in `x1`, which then read as zero bytes at the same addresses; gives 0, or a negative number on an error |
| `sys:unmap` | removes the mapping at the address in `x0` of the number of bytes in `x1`; gives what `sys:release` gives |
| `sys:read` | reads from the file descriptor in `x0` into the address in `x1` up to the number of bytes in `x2`; gives the number read, or a negative number on an error |
| `sys:write` | writes to the file descriptor in `x0`, from the address in `x1`, up to the number of bytes in `x2`; gives the number written, or a negative number on an error |
| `sys:exit` | ends the process with the status in `x0` |
| `os:main` | the place where the system starts the program, which calls `rt:start` |

On macOS (`macos.lisp`, `SYSTEM-CODE`), a system call is `svc #0x80` with its number in `x16`, and the carry flag shows an error; `sys:release` maps fresh private pages over the range with `MAP_FIXED`. Dyld, the system's loader, starts the program at `os:main`.

On Linux (`linux.lisp`, `LINUX-SYSTEM-CODE`), a system call is `svc #0` with its number in `x8`, and an error is a negative result. `sys:map` calls `mmap` with `MAP_PRIVATE`, `MAP_ANONYMOUS` and `MAP_NORESERVE`: the runtime reserves 8 GiB of addresses by default for its two spaces and touches only the pages it uses, and in its default mode of overcommitting Linux refuses a mapping larger than its memory and swap together unless it is marked so. `sys:release` calls `madvise` with `MADV_DONTNEED`, `sys:unmap` calls `munmap`, and `sys:exit` calls `exit_group`. The kernel starts the program at `os:main` with the program's arguments on the stack.

On x86-64 Linux (`linux.lisp`, `X64-LINUX-SYSTEM-CODE`), the routines take their arguments in `rax`, `rdi` and `rsi` in place of `x0` to `x2`, give their result in `rax`, and change only the volatile set ("The runtime on x86-64", above). A system call is the instruction `syscall`, with its number in `rax` (`read` 0, `write` 1, `mmap` 9, `munmap` 11, `exit_group` 231) and its arguments in `rdi`, `rsi`, `rdx`, `r10`, `r8` and `r9`; it changes `rcx` and `r11`, and an error is a result from -4095 to -1. `sys:map` calls `mmap` as on aarch64 Linux, `sys:unmap` calls `munmap` and `sys:exit` calls `exit_group`. `sys:release` maps fresh private pages over the range with `MAP_FIXED`, as on macOS, and does not call `madvise`: the runtime relies on released pages reading as zero, which a new mapping guarantees, while `madvise` with `MADV_DONTNEED` may be taken as a mere hint, as an emulator of x86-64 may take it. The kernel starts the program at `os:main`, which calls `rt:start`.

## The back end

### P6, frames (`abi.lisp`)

`ABI-PROGRAM` takes QIR-M functions to QIR-L functions `(:fn NAME PARAMS BLOCKS NSLOTS)`, whose blocks keep the shape `(LABEL PHIS INSTS JUMP)` with `PHIS` empty. For each function it:

1. makes a conditional jump with two equal targets a jump;
2. splits each edge from a block with two successors to a block with phis, by a new block that jumps to the target;
3. replaces the phis of each block by a parallel copy at the end of each predecessor, made a sequence of `:copy` instructions in which a fresh temporary breaks each cycle;
4. computes the data temporaries live at each point, and finds those live across an instruction that may collect (`qir-inst-may-collect-p`), the spilled temporaries;
5. gives each spilled temporary a slot of the value-stack frame: two spilled temporaries interfere when one is live just after a definition of the other, or both are parameters live on entry, and each takes the lowest slot that no temporary it interferes with has taken;
6. before each instruction that may collect, stores (`(NIL :spill I T)`) each temporary live across it whose slot does not hold its value on every path, and after the instruction loads (`(T :reload I)`) each of them again; a load whose value is not used is then dropped;
7. before each instruction that may collect, sets to the datum 1 (the immediate integer 0) each slot that may hold anything but the value of a temporary live across it: a slot not yet written since the function began (the prologue leaves the frame's words as they were), or one holding a datum whose temporaries are dead, which the collector would otherwise keep alive.

P9 may make the stores, clearing stores and loads around a `:cons` only on the cons's slow path (below), so a `:cons` adds nothing to the set of temporaries whose slot holds their value and takes nothing from the set of slots that may hold a datum, and the loads right after a `:cons` count as uses at the `:cons` when dead loads are dropped. Steps 6 and 7 are forward analyses over the blocks: the set of spilled temporaries whose slot holds their value, which a store adds to, a definition removes from, and the meet of two paths intersects; and the set of slots that may hold something other than the datum 1, every slot on entry, which the meet of two paths unites. After the pass, no data temporary is live across an instruction that may collect, and a temporary is kept in the frame only on the paths that reach such an instruction.

### MIR (`isel.lisp`)

MIR is A64 instructions over registers, for every target: the conditions of `:bc`, `:csel` and `:cset` are those of A64, of the flags of the instruction that set them, and P9 for x86-64 translates them. A MIR function is `(:mfn NAME PARAMS NSLOTS BLOCKS NEXT)`: `PARAMS` are the registers that hold the parameters on entry, `NSLOTS` the size of the value-stack frame, `NEXT` a number above that of every register, and each block `(LABEL INSTS TERM)` a list of instructions and one terminator. Before P8 a register is a virtual register, a temporary of QIR, `(:d . N)` or `(:w . N)`; after P8 it is a home, `(:x . R)` for the machine register `xR`, or for x86-64 the register that x86-64 numbers `R`, or `(:m . K)` for slot `K` of the machine stack. An operand of a call, a tail call or a return may also be a constant `(:k . W)`. `W` below is a word from 0 to 2<sup>64</sup> - 1, and a condition is one of those of the assembly language.

| Instruction | Meaning |
|---|---|
| `(:mov D S)` | `D` := `S` |
| `(:li D W)` | `D` := `W` |
| `(:rrr OP D A B)` | `D` := `A OP B`, `OP` one of `:add-reg :sub-reg :mul :and-reg :orr-reg :eor-reg :lslv :lsrv :asrv` |
| `(:rri OP D A N)` | `D` := `A OP N`: `:add` and `:sub` with `N` from 0 to 4095, `:lsl`, `:lsr` and `:asr` with `N` from 0 to 63, and `:and-mask` with the mask of the low `N` bits |
| `(:cmp A B)`, `(:cmn A B)` | the flags of `A - B` or `A + B` |
| `(:cmpi A N)`, `(:cmni A N)` | the same with `N` from 0 to 4095 |
| `(:cset D C)` | `D` := 1 if `C` holds, else 0 |
| `(:csel D A B C)` | `D` := `A` if `C` holds, else `B`; `A` or `B` may be the constant `(:k . 0)`, written as the zero register |
| `(:tst A N)` | the flags of `A` and the mask of the low `N` bits |
| `(:ld D A N)`, `(:ldb D A N)` | `D` := the word, or the byte, at the heap base plus `A` plus the integer `N` |
| `(:vld D I)`, `(:vst S I)` | load `D` from, or store `S` in, slot `I` of the value-stack frame |
| `(:call F ARGS D)` | call the compiled function `F` with the operands `ARGS`; its result goes in `D`, or nowhere if `D` is `NIL` |
| `(:rt R ARGS D)` | the same for the routine of the runtime with the label `R`; a call of `prim:COMMON-LISP::CONS` has a fifth field, the registers that the loads right after it load, which count as its uses |

| Terminator | Meaning |
|---|---|
| `(:b L)` | go to block `L` |
| `(:bc C L1 L0)` | go to `L1` if `C` holds of the flags set by the last instruction of the block, else to `L0` |
| `(:cbnz A L1 L0)` | go to `L1` if `A` is not 0, else to `L0` |
| `(:tbnz A N L1 L0)` | go to `L1` if bit `N` of `A` is 1, else to `L0` |
| `(:ret A)` | return `A` |
| `(:tail F ARGS)` | return the value of the call of `F` with `ARGS` |
| `(:undef W)` | stop with status 1 for the function whose symbol has the word `W` |

### P7, instruction selection (`isel.lisp`)

`ISEL-PROGRAM` takes each instruction of QIR-L to MIR. A constant that an instruction needs in a register is loaded into a new word temporary by `:li`. An addition or subtraction of a constant whose word, or whose negation, is below 4096 takes the immediate form, as does a shift by a constant and a conjunction with a mask of low bits; the operands of a commutative operation are swapped to put a constant second. A comparison sets the flags with `:cmp`, `:cmpi` or `:cmni` (swapping its operands and its condition to put a constant second); `:ovadd` and `:ovsub` set them by `:cmn` and `:cmp`, whose overflow flag is that of the addition or subtraction, with the condition `:vs`. The pass follows which comparison the flags hold within a block: a selection or a `:jnz` whose condition is that comparison's temporary reads the flags (`:csel`, `:bc`), and a comparison all of whose uses do so gets no `:cset`. A selection on any other word compares it with 0, and later selections on the same word reuse those flags. A conjunction with a mask of low bits whose only use is a comparison with 0 later in the block becomes `:tst`; a test of bit 0 that a `:jnz` reads becomes `:tbnz`, in a function of fewer than 1,000 instructions, so that the branch stays within its range. A `:jnz` otherwise becomes `:cbnz`. `:cons` becomes a call of the routine `prim:COMMON-LISP::CONS`.

### P8, register assignment (`rega.lisp`)

`REGA-ALLOCATION` computes, for one function, the virtual registers live on entry to each block, and gives each virtual register one interval: with the instruction of index `I`, counting from 1 in the order of the blocks, reading its sources at `2I` and writing its destination at `2I + 1`, and the parameters written at 1, the interval spans every place at which the register is defined, used, or live on entry to or exit from a block. The kinds of a register: one live across a `:call` must live in a slot of the machine stack, since a call of a compiled function may change every register; one live across a `:rt` only may get `x19` to `x22` or `x29`, which every routine keeps; one stored just before or loaded just after a call of `prim:COMMON-LISP::CONS` is kept out of `x0` and `x1`; any other gets one of `x0` to `x15`, `x19` to `x22` and `x29`.

Before the scan, the two sides of each copy between virtual registers are coalesced, given one home, when neither is live just after a definition of the other (the copy itself included) and neither crosses a call (at most 256 copies are tried in a function); the copy then moves a register to itself and is dropped. Linear scan visits the intervals of the groups in order of their start; when no register is free, the interval with the furthest end among the active ones and the new one goes to a slot of the machine stack. Slots are reused once their intervals have ended, except that a register put out of its register by a later one takes a new slot. A group is first offered the registers of its hints that are free: the registers of the virtual registers it is copied to or from, then `xI` for the `I`-th parameter, `xI` for an argument of a call or tail call, from 0 to 7, and `x0` for the result of a call and the operand of a return.

`REGA-APPLY` replaces each virtual register by its home, and drops a move from a register to itself; `REGA-FUNCTION` is the two together. The driver calls `REGA-VALIDATED-PROGRAM` of `proofs/rega-check.lisp` instead, which checks each assignment (every register has a home, the live-in sets are a fixed point, no two registers live at once share a home, and each register live across a call is in a home that the call keeps) before applying it, and stops the compiler if a check fails. `x16` and `x17` are never assigned: P9 uses them.

P8 takes the registers of the target as a parameter, `*REGA-A64*` or `*REGA-X64*` (`REGA-ALLOCATION-FOR`): the registers that it may assign, in order of preference, those that the routines keep, those that an inline cons leaves alone, and the registers of the arguments and of a result, which give the hints. What is said above is aarch64's, and `REGA-ALLOCATION` is `REGA-ALLOCATION-FOR` with `*REGA-A64*`. On x86-64, P8 assigns `rcx`, `r9`, `r8`, `rdx`, `rsi`, `rdi`, `rax`, `rbx` and `rbp`, in that order; a register live across a `:rt` only gets `rbx` or `rbp`, which the routines keep, and the routines of `rt-qir.lisp` are assigned without them; a register stored before or loaded after an inline cons is kept out of `rax` and `rdi`; the hints are `rax`, `rdi`, `rsi`, `rdx`, `r8` and `r9` for the arguments and `rax` for a result; and `r10` and `r11`, which P9 uses, `rsp` and `r12` to `r15` are never assigned. The driver checks an x86-64 assignment with `REGA-VALIDATED-PROGRAM-FOR` of `proofs/rega-check.lisp`. It renames each register home one-to-one: a register that the routines keep onto one of `x19` to `x22` and `x29`, another register of the pool onto one of `x0` to `x15`, and any other register `R` onto `R + 64`, outside both. The checks of `REGA-VALIDATE` compare homes only for equality and for membership in those two sets, so they decide the renamed assignment as they would decide the x86-64 one with its own registers; the assignment applied is the one before renaming.

### P9, emission (`emit.lisp`)

`EMIT-PROGRAM` writes assembly items. The frame of a function:

| | |
|---|---|
| Machine stack | when the function calls (a `:call` or `:rt`, or a tail call with more than eight arguments) or has slots of its own: `FRAME` bytes, 16 for the link at `[sp]` and 8 for each slot `K` at `[sp, 8 + 8K]`, rounded up to a multiple of 16, checked against `x23` (`rt:deep`) |
| Value stack | `NSLOTS` words above the arguments; with the arguments that its calls push on the value stack, checked against `x24` by `rt:ensure-stack`, which takes the required address in `x8` and keeps `x0` to `x8`; `x25` is raised over them, and P6 makes sure each is stored or cleared before anything can collect |
| Parameters | the first eight from `x0` to `x7`, the rest from the value stack below the frame, moved to their homes: first those whose home is a slot, then the parallel moves between registers, then those on the value stack |

A call of `prim:COMMON-LISP::CONS` is written inline, as the routine's own fast path is: when `x26 - x27` leaves 16 bytes, the next cons address, kept at `x28 - 112`, and `x26` go down by 16, and the two data in `x0` and `x1` are stored there; otherwise a slow path after the function's code calls the routine and comes back.

Slot `I` of the value-stack frame is at `x25 - 8(NSLOTS - I)`. A call stores its arguments after the eighth at `x25` upward and raises `x25` over them, moves the first eight into `x0` to `x7` by a parallel move (with `x16` to break a cycle), calls, and moves `x0` to the home of its result. A return moves its operand into `x0`, lowers `x25` by the frame and the arguments on the value stack, restores the link and `sp`, and returns. A tail call puts its arguments after the eighth above `x25`, its first eight in `x0` to `x7`, copies the first group down to the place of the caller's own arguments, sets `x25` above them, removes the machine frame and jumps. A function that makes no call and has no slot has no frame. Blocks are laid out in their order, and a jump to the next block is left out; a conditional jump whose second target is next becomes one conditional branch, and one whose first target is next the opposite branch.

Further, P9:

- writes a function whose only calls are of routines, with no slots of either stack and nothing passed on the value stack, with no frame: it keeps its link on the machine stack around each such call;
- writes the arguments of an inline cons that are in registers straight from them, and its result straight into its home, leaving the moves into `x0` and `x1` to the slow path;
- moves the stores just before an inline cons and the loads just after it to the cons's slow path, when no stored or loaded home is `x0` or `x1` and no loaded home is that of the result: the fast path cannot collect and leaves those homes as they were;
- leaves out a block other than the first that has no instruction and only jumps, and sends every jump to it to its target;
- puts the calls of `rt:deep` and `rt:ensure-stack` after the function's code, so that a prologue whose checks pass takes no branch;
- leaves out the check of `sp` against `x23` in a function that is on no cycle of the call graph, when every chain of calls from it through such functions takes at most 8 KiB of the machine stack, half the 16 KiB that the runtime keeps below `x23`. A cycle is found, in a search of the call graph, as an edge to a function on the search's path, whose target is then made to check; so every cycle has a function that checks.

`EMIT-ENTRY-ADAPTER` writes `rt:entry`: it takes the argument that `rt:start` pushed on the value stack into `x0`, removes it, calls the entry function, and returns to `rt:start`.

### P9 for x86-64 (`x64-emit.lisp`)

`X64-EMIT-PROGRAM` writes the items of `x64.lisp` from MIR with x86-64 homes, as `EMIT-PROGRAM` does for aarch64, which it follows in the layout of blocks, the threading of jumps, the cons groups and their slow paths, and the choice of the functions that may leave out the check of the machine stack. A compiled function takes its first six arguments in `rax`, `rdi`, `rsi`, `rdx`, `r8` and `r9` and the rest on the value stack, as on aarch64 after the eighth, and gives its result in `rax`; a call keeps `r12` to `r15` and `rsp`. The frame of a function:

| | |
|---|---|
| Machine stack | on entry, `[rsp]` holds the return address that `call` pushed; a function with slots lowers `rsp` by 8 bytes for each, slot `K` at `[rsp + 8K]`; a function that calls or has slots checks `rsp`, less its frame, against the word at `[r15 - 144]` (`rt:deep`), unless it may leave the check out as on aarch64, where the bytes of a function are its frame and its return address |
| Value stack | as on aarch64, with `r14` for `x25`; the address required goes in `r11`, and when it is above the word at `[r15 - 136]`, `rt:ensure-stack` raises the limit |
| Parameters | the first six from their registers, the rest from the value stack below the frame, moved as on aarch64, with `r11` to break a cycle of moves |

`r10` and `r11` are P9's scratch registers. An instruction of three operands becomes x86-64's two: the first operand goes into the destination's register, or into `r11` when the destination is a slot or the second operand, and the operation takes the second operand from its register or its slot; an addition of two registers, or of a register and an immediate, is a `lea`. A shift by a register needs its count in `cl`: when the count is not in `rcx`, the value is shifted in `r11` while `rcx` is kept in `r10`. The inline cons is that of aarch64, with `r13` for `x26`, `r12` for `x27`, `r15` for `x28`, and its data in `rax` and `rdi` or in their own registers. `X64-EMIT-ENTRY-ADAPTER` writes `rt:entry`, which keeps `rbx` and `rbp` on the machine stack around its call of the entry function.

**Conditions** are translated by the instruction that set the flags. `:cmp`, `:cmpi`, and `:cmni` with an immediate above 0, become `cmp` (`:cmni A N` as `cmp A, -N`), after which x86-64's carry flag is the borrow, the opposite of A64's carry: `:hs`, `:lo`, `:hi` and `:ls` become `:ae`, `:b`, `:a` and `:be`. `:cmn` becomes `add`, `:tst` becomes `test`, and `:cmni A 0` becomes `cmp A, 0`, after each of which the carry flag is A64's, so that `:hs` is `:b` and `:lo` is `:ae`; P7 writes no `:hi` or `:ls` after them. The other conditions are the same after either.

**Saved conditions.** On A64 only the comparisons change the flags, and P7 may keep the flags of a comparison across arithmetic until a later `:csel`, `:cset` or `:bc` reads them; on x86-64 most arithmetic changes them. When an instruction that changes the flags comes while they are still to be read, P9 first saves the condition that the next reader reads, as 1 or 0, in the word at `[rsp - 8]`, and each reader after it compares that word with 0 and reads `:ne`; a reader of another condition stops the compiler. The word is safe there: it lies below the machine stack in use; between a comparison and its readers there is no call, which would push a return address there; and the program installs no handler of signals, so the system writes nothing below `rsp`. A subtraction of the values that the last `:cmp` compared needs no saving, since x86-64's `sub` sets the flags as that `cmp` did; P9 follows the constants that `:li` puts in the homes of a block to see that two operands hold the same values.

## The assembly language

The back end and the runtime write assembly items, lists that `a64.lisp` lays out, finding the place of every label, and then writes as bytes. A register is a number from 0 to 31: 31 is `sp` in `:mov-sp`, `:add` and `:sub` and as the base of a load or a store, and the zero register elsewhere; an immediate form that sets the flags and has 31 as its source takes it as 0, in two instructions. A condition is one of `:eq :ne :hs :lo :mi :pl :vs :vc :hi :ls :ge :lt :gt :le :al`. Labels are compared with `equal`: the code generators use `(:fn NAME)` for a function and a list for a place within one. The assembler rejects a label defined twice or not at all, and a field out of its range.

| Item | Meaning, on 64-bit registers |
|---|---|
| `(:label L)` | the place `L` |
| `(:movz rd imm16 shift)`, `(:movk ...)`, `(:movn ...)` | with `shift` 0, 16, 32 or 48 |
| `(:mov rd rm)` | `orr rd, xzr, rm` |
| `(:mov-sp rd rn)` | `add rd, rn, #0`, to or from `sp` |
| `(:add rd rn imm12)`, `(:sub ...)`, `(:adds ...)`, `(:subs ...)` | with `imm12` from 0 to 4095 |
| `(:cmp rn imm12)`, `(:cmn rn imm12)` | the flags of a subtraction or an addition |
| `(:add-reg rd rn rm sh)`, `(:sub-reg ...)`, `(:adds-reg ...)`, `(:subs-reg ...)` | with `rm` shifted left by `sh` |
| `(:cmp-reg rn rm)`, `(:neg rd rm)` | a comparison of two registers; a negation |
| `(:and-reg rd rn rm)`, `(:orr-reg ...)`, `(:eor-reg ...)`, `(:ands-reg ...)`, `(:tst-reg rn rm)`, `(:mvn rd rm)` | bitwise operations on registers |
| `(:and-mask rd rn k)`, `(:tst-mask rn k)` | with the mask of the low `k` bits, `k` from 1 to 63 |
| `(:lsl rd rn n)`, `(:lsr ...)`, `(:asr ...)` | shifts by `n` |
| `(:lslv rd rn rm)`, `(:lsrv ...)`, `(:asrv ...)` | shifts by a register |
| `(:clz rd rn)` | the number of leading zero bits of `rn` |
| `(:mul rd rn rm)`, `(:smulh rd rn rm)`, `(:sdiv rd rn rm)`, `(:udiv rd rn rm)`, `(:msub rd rn rm ra)` | a product, the high half of a signed product, a signed or unsigned quotient, and `ra` less a product |
| `(:csel rd rn rm cond)`, `(:cset rd cond)` | a choice of register by the flags; 1 or 0 by the flags |
| `(:ldr rt rn off)`, `(:str rt rn off)` | with `off` a multiple of 8 from 0 to 32760 |
| `(:ldr-reg rt rn rm)`, `(:str-reg rt rn rm)` | at the address `rn + rm` |
| `(:ldrb rt rn off)`, `(:strb ...)`, `(:ldrb-reg rt rn rm)`, `(:strb-reg ...)` | one byte, with `off` from 0 to 4095 |
| `(:ldur rt rn off)`, `(:stur ...)`, `(:ldurb ...)` | a word, or a byte, at `rn + off`, with `off` from -256 to 255 |
| `(:ldp rt rt2 rn off)`, `(:stp ...)` | with `off` a multiple of 8 from -512 to 504 |
| `(:ldp-post rt rt2 rn off)`, `(:stp-pre rt rt2 rn off)` | the same, writing back `rn` |
| `(:b L)`, `(:bl L)`, `(:b-cond cond L)`, `(:cbz rt L)`, `(:cbnz rt L)` | to a label |
| `(:tbz rt bit L)`, `(:tbnz rt bit L)` | to `L` when bit `bit` of `rt` is 0, or is 1, with `bit` from 0 to 63 and `L` within 32 KiB |
| `(:adr rd L)` | the address of `L`, within a megabyte |
| `(:adr-far rd L)` | the address of `L`, by `adrp` and `add` |
| `(:br rn)`, `(:blr rn)`, `(:ret)`, `(:svc imm16)` | a branch or a call through a register, a return, a system call |
| `(:bytes S)` | the bytes of the string `S`, then zero bytes to a multiple of 4 |
| `(:quad N)` | a word of 64 bits, the least significant byte first |
| `(:image SIZE FRAGMENTS)` | `SIZE` bytes, held as a list of strings in order |

Of these, only the back end writes `:ldur`, `:stur`, `:ldurb`, `:tbz` and `:tbnz`; the runtime and the system routines do not. In the package `BOYMOO-COMPILER`, `(A64-ASSEMBLE ITEMS ENTRY)` gives the bytes as a string and the offset of the label `ENTRY` as two values; `(A64-ASSEMBLE-IMAGE ITEMS ENTRY)` gives the bytes as an image, their number with a list of strings in order, and that offset; and `(A64-BYTES ITEMS)` gives the bytes alone. The code begins on a boundary of 4,096 bytes in the executable, which `:adr-far` relies on.

**For x86-64**, `x64.lisp` assembles the items that its header gives in full. An operand is a register, numbered from 0 to 15 as x86-64 encodes it (0 `rax`, 1 `rcx`, 2 `rdx`, 3 `rbx`, 4 `rsp`, 5 `rbp`, 6 `rsi`, 7 `rdi`, 8 to 15 `r8` to `r15`), an immediate `(:i N)`, memory `(:m B D)` or `(:m B X S D)`, a label, or a condition of x86-64, one of `:o :no :b :ae :e :ne :be :a :s :ns :l :ge :le :g`. The items are integer instructions of the original x86-64, with `cmov`, in the forms that `clang` chooses for them: moves, arithmetic and logic of two operands, multiplication and division, shifts, `setcc` and `cmov`, jumps, which it writes short where they reach, calls, and `:label`, `:bytes`, `:quad` and `:image`, which mean what they mean to `a64.lisp`, so that the static block lays out alike. It rejects a label defined twice or not at all, an item it does not know and an operand out of its range. `(X64-ASSEMBLE-IMAGE ITEMS ENTRY)` gives the image and the offset of `ENTRY`, as `A64-ASSEMBLE-IMAGE` does, and the code begins on a boundary of 4,096 bytes in the executable.

## The driver (`compile.lisp`)

`COMPILE-TEXT` reads the input (`read-program`), indexes it (`index-forms`) and lays out the static block (`data-build`). It gives the entry its definition (`entry-definitions`): the entry must name a function of one argument; a defined function that the entry names itself keeps its definition, and otherwise the entry gets a definition that applies what it resolves to, through attachments or a routine of the runtime, to the input. P1 (`resolve-definitions`) resolves every definition, and P2's analysis (`simplify-analyze`, `simplify-inlinees`) chooses the definitions to inline, from the whole program. Then each definition in turn goes through P2, P3 (`lower-def`), P4 (`expand-fn`), P5 (`opt-function`), P6, P7 and P8 with its validation, and only its MIR with homes is kept; the routines of `rt-qir.lisp` follow, from P5 on. P9 then writes every function, and the executable holds the system's routines, the runtime, `rt:entry`, the compiled functions and the static block, laid out by `a64.lisp` and written by `macos.lisp` or `linux.lisp`. For x86-64, P8 takes the registers of x86-64 and is checked by `REGA-VALIDATED-PROGRAM-FOR`, and the executable holds the x86-64 system routines of `linux.lisp`, the runtime of `x64-runtime.lisp`, `rt:entry` and the functions as `x64-emit.lisp` writes them, and the static block, which begins on a word, laid out by `x64.lisp` and written by `linux.lisp`. `COMPILE-TEXT-WITH` takes two more arguments, which leave out P2 and P5; `*SIMPLIFY-ENABLED*` and `*OPTIMIZE-ENABLED*`, both true, are those that `COMPILE-TEXT` gives.

## The executable files

**For macOS**, `macos.lisp` writes a Mach-O file for arm64 that dyld loads as position-independent code. Its three segment commands reserve `__PAGEZERO`, map `__TEXT` to be read and run and `__LINKEDIT` to be read. The code starts at offset 4,096 in the file, and `__TEXT` is filled with zero bytes to a multiple of 16,384 bytes. `LC_MAIN` gives the entry, `LC_DYLD_INFO_ONLY` empty streams of relocations, bindings and exports, and `LC_LOAD_DYLINKER` the loader; the file names no library. `LC_CODE_SIGNATURE` locates the signature in `__LINKEDIT`: a SuperBlob holding one ad-hoc CodeDirectory, with a SHA-256 hash of each page of 4,096 bytes of the file before the signature, the header and padding included. The fields of Mach-O are little-endian, and those of the signature big-endian. The writer gives an empty string if the entry is not a multiple of 4 within the code or the offset of the signature does not fit in 32 bits.

**For Linux**, `linux.lisp` writes an ELF64 file of type `ET_EXEC` for `EM_AARCH64`, in the little-endian formats of the System V Application Binary Interface and of *ELF for the Arm 64-bit Architecture (AArch64)*. Its one `PT_LOAD` segment maps the whole file at the address `0x400000`, to be read and run, aligned to 64 KiB. The code starts at offset `0x1000` in the file, and the entry is at `0x401000` plus its offset in the code. The file has no section table, interpreter, dynamic section or signature. The writer gives an empty string if the entry is not a multiple of 4 within the code.

**For x86-64 Linux**, `linux.lisp` writes the same file with `e_machine` `EM_X86_64` (62), of *System V Application Binary Interface: AMD64 Architecture Processor Supplement*, and the entry at `0x401000` plus its offset in the code, which may be any offset within the code (`X64-ELF-IMAGE-EXECUTABLE`).

## Tests

Each test compares a compiler with the reference runner, the system's tools, or a fixed expectation, and prints what it found. All need `build/runner/boymoo-run`, or the runner that `RUNNER` names in the environment, which `compiler/compile.sh` and `compiler/bootstrap.sh` also take. `test-front.sh` and `test-targets.sh` with no argument use the compiled compiler, `build/compiler/compiler-2`, which `sh compiler/bootstrap.sh` makes; `test-numbers.sh`, `test-front.sh` with `--reference` and `test-symbols.sh` with no argument use the compiler on the reference runner, `compiler/compile.sh`, which needs what `sh compiler/build.sh` writes; `test-a64.sh`, `test-x64.sh` and `test-checker.sh` build what they need. A compiled compiler named as the argument of `test-front.sh`, `test-symbols.sh` or `test-targets.sh` takes the place of the default. Under the suite of `suite/README.md` (`BOYMOO_SUITE` set), `test-symbols.sh`, `test-a64.sh` and `test-x64.sh` build nothing: the suite's jobs `compiler.build`, `compiler.a64` and `compiler.x64` run `compiler/build.sh` for them.

- `sh compiler/test-front.sh [-s I/N] [--reference | COMPILER]` runs the reference runner and the compiler on each case of "What the compiler accepts", runs the executable when one is made, and compares the statuses and values. It also compiles programs laid out over many lines, with comments, bare symbols after `in-package` and strings and characters of any bytes, each with its entry form, and requires the same executable as for their canonical text; and it requires the compiler to reject an input whose last form is unfinished. With `-s I/N` it runs only the cases numbered I, I + N, I + 2N and so on, so that N runs, with I from 1 to N, run each case once; the suite runs `--reference` in three such slices.
- `sh compiler/test-a64.sh` certifies and exports the assembler alone, with `sh compiler/build.sh -d build/compiler/a64 -x a64`, and compares the bytes of its test items, among which is an instance of each instruction of "The assembly language", with those of the system assembler, `clang -arch arm64 -c`, read with `otool`.
- `sh compiler/test-x64.sh` certifies the two assemblers alone, with `sh compiler/build.sh -d build/compiler/x64 a64 x64`, assembles its test items in ACL2, among which is an instance of each item and each form of operand of the header of `x64.lisp`, with jumps whose targets lie just within and just beyond the reach of the short form, and compares their bytes with those of the system assembler, `clang -arch x86_64 -c`, read with `otool`.
- `sh compiler/test-numbers.sh` compiles one program that computes every numeric primitive and the jets on a fixed set of operands, among them the bounds of the immediate integers, 2<sup>64</sup>, 2<sup>128</sup>, fractions, complex rationals and data that are not numbers, with a collection in the midst of the arithmetic, and compares the text of its results with the reference runner's.
- `sh compiler/test-symbols.sh [COMPILER]` compiles `test-symbols.txt`, which interns 4,000 names, two with the same hash, and interns each again, and asks about imports, witnesses and hidden packages, and compares the results with the reference runner's.
- `sh compiler/test-targets.sh [--macos] [COMPILER]` compiles a program that gives back its input, for macOS, for aarch64 Linux and for x86-64 Linux, checks the headers of the three files with `od` and `awk` and the signature with `codesign -v --strict`, and runs the macOS executable. With `--macos` it stops there and runs no `docker` command; the suite runs it so. Otherwise, when `docker` reaches a running Colima, it also runs each Linux executable: it makes a local image that holds only that executable, with `docker import` from a `tar` archive, for `linux/arm64` or for `linux/amd64`, which Colima runs under its emulation of x86-64, runs it in a named container with no network, a root that cannot be written, no log and its processor time capped at 10 seconds by the kernel, kills each container on every way out of the script, and removes each image; otherwise it says so and skips those runs.
- `sh compiler/test-checker.sh` is described under "The compiled checker", below.

On 2026-11-28, `sh compiler/test-a64.sh` printed `A64 assembler agrees with the system assembler on 304 bytes.`

## The compiled checker

`checker-entry.lisp` defines the entry of the checker of `PLAN.md`, step 4, as an executable. Its standard input holds five strings, each after its length in bytes as four bytes, the most significant first: the ground theory, the library, the statements, the proofs and the library's proofs. It gives them to `BOYMOO::CHECK-FOUR` and writes the verdict and a line feed, or `invalid checker input frame` and a line feed if the input is not five such strings.

```
sh compiler/build-checker.sh
COMPILER=EXECUTABLE sh compiler/build-checker.sh
sh compiler/check.sh LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]
```

`build-checker.sh` has `checker/build.sh` build the checker, has ACL2 certify the entry beside the checker's books and the exporter export it, writes the compiler's input, `build/compiler/checker-test/checker.input`, and compiles it to `build/compiler/checker`. The variable `COMPILER` chooses the compiler: unset or empty, the many-pass compiler, `build/compiler/compiler-2`, compiles the input, and the script first runs `sh compiler/bootstrap.sh` when that executable is missing or older than a book of the compiler; set to another compiled compiler, that executable compiles it. `check.sh` takes the arguments of `checker/check.sh`, gives the compiled checker `spec/ground.txt` and the four files as its five strings, and writes the verdict line; unlike `checker/check.sh`, it writes no second line saying what failed in a rejection.

The library check of `PLAN.md`, step 6, gives the compiled checker the library as the first input, the second and third empty, and the library's proofs as the fourth:

```
: > build/empty
sh compiler/check.sh build/export/library.statements build/empty build/empty build/prover/library.proofs
```

"Results", below, gives its time and memory.

`sh compiler/test-checker.sh [N]` builds the compiled checker with `build-checker.sh`, with the compiler that `COMPILER` names, and runs it, and the checker on the reference runner, on `spec/example` and on every case of `checker/cases/` and `checker-js/cases/` whose verdict is recorded, comparing the verdicts with each other and with the record. Then it runs the compiled checker on each book of `export/books.txt` that has been exported, with proofs that skip every obligation, which the forms tool writes (`sh forms/forms.sh skips`), and the reference runner on the first `N` of them, 20 if `N` is not given. It writes each result to `build/compiler/checker-test/results.tsv`, and the books with no export to `build/compiler/checker-test/missing-books.txt`. It exits with status 1 if a book has no export, if the compiled checker stops on an input, or if, on an input with a reference run, the compiled checker's verdict, the reference runner's and the recorded one are not all the same. Each run of either checker is stopped after 60 seconds. It needs `acl2`, `timeout` and `zsh`, whose `time` measures each run, and runs on macOS.

The commit suite (`suite/README.md`) makes these comparisons with `checker/test-cases.sh` and `checker/test-books.sh`: the compiled checker, the checker on the reference runner and checker-js on every case; the compiled checker and checker-js on all 460 books; and the reference runner as well on the 28 books of `checker/runner-books.txt`, a fixed set of large and varied books, in place of the first `N`. Under it, `build-checker.sh`, its job `checker.compiled`, runs neither `checker/build.sh`'s build nor `compiler/bootstrap.sh`, whose jobs come first, and writes its working files under `BOYMOO_SCRATCH`.


## The compiled prover

`prover-entry.lisp` defines the entry of the prover's driver as an executable, which reads its inputs as framed fields as the compiled checker does (`prover/README.md`, "Executable driver").

```
sh compiler/build-prover.sh
COMPILER=EXECUTABLE sh compiler/build-prover.sh
```

needs `sh prover/build-all.sh` to have been run. It has ACL2 certify the entry beside the driver's books and the exporter export it, writes the compiler's input, `build/compiler/prover-build/prover.input`, from the definitions that the entry reaches, with the heap limit that `PROVER_HEAP_LIMIT` gives in MiB, 1024 by default, and compiles it to `build/compiler/prover`. The variable `COMPILER` chooses the compiler: unset or empty, the many-pass compiler, `build/compiler/compiler-2`, compiles the input, and the script first runs `sh compiler/bootstrap.sh` when that executable is missing or older than a book of the compiler; set to another compiled compiler, that executable compiles it. The executable is `build/compiler/prover` either way, which `PROVER_DRIVER=compiled` has the prover's scripts run.

## Results

All of the following were run on 2026-11-27, 2026-11-28 or 2026-11-29, as each says, on Apple silicon, on a machine doing other work, one at a time; times are elapsed seconds and memory the most bytes resident under `/usr/bin/time -l`, unless said otherwise.

**Bootstrap.** On 2026-11-28, `sh compiler/bootstrap.sh` had the reference runner compile the compiler in 118.75 s (106.42 s of the runner's processor time, with 899 definitions compiled, 221 collections and at most 105,995 KB held, by the runner's own count), and `compiler-1` compile the same input in 2.89 s to the same 1,832,960 bytes.

**Tests.** On 2026-11-28, `sh compiler/test-a64.sh` printed `A64 assembler agrees with the system assembler on 304 bytes.`, `sh compiler/test-numbers.sh` printed `Numeric primitives and jets agree on 16281 bytes of results.`, `sh compiler/test-front.sh`, with the compiled compiler and with `--reference`, printed `All front-end cases agree.` after its 50 cases compared with the runner, its 4 programs laid out freely and its unfinished last form, `sh compiler/test-symbols.sh`, with `build/compiler/compiler-2` and on the reference runner, passed its 5 cases, and `sh compiler/test-targets.sh`, which checked both files' headers and the signature and ran the macOS executable and, in Colima, the Linux one, passed. On 2026-11-28, `sh compiler/test-checker.sh` printed `Inputs run: 1311. Compiled checker matched 871 expected verdicts and agreed with the reference runner on 871. Compiled checker stops: 0.` and `Reference runner matched 871 expected verdicts on 871 inputs in 120.89 s elapsed, 538902528 bytes peak RSS.` On 2026-11-28, `sh compiler/model/core-test.sh` and `sh compiler/model/a64-test.sh` passed. On 2026-11-27, `COMPILER=build/compiler/compiler-2 sh compiler/test-checker.sh 460` printed `Reference runner matched 1233 expected verdicts on 1233 inputs in 1059.69 s elapsed, 565641216 bytes peak RSS.` and `Compiled checker, same 1233 inputs: 103.17 s elapsed.` With the prover that the compiler writes, `PROVER_TEST_JOBS=1 sh prover/test-all.sh --compare` printed `All prover tests passed.`

**The library check.** On 2026-11-27, with the checker that `sh compiler/build-checker.sh` writes, `sh compiler/check.sh build/export/library.statements build/empty build/empty build/prover/library.proofs` gave `accepted` in 13.25 s and 12.85 s, with at most 331,808,768 bytes resident.

**The executables that the compiler writes**, measured on 2026-11-27 with `sh compiler/bench/run.sh` and `sh compiler/bench/prover.sh PROVER-INPUT EXPORT misc/dft-ex build/choice misc/hidden-defpkg-checks/top arithmetic/equalities std/basic/arith-equivs` (`compiler/bench/README.md`), the prover's input written as `compiler/build-prover.sh` writes it:

| Program and input | Time and peak bytes resident |
|---|---:|
| the compiled checker on the library check | 13.06 s, 331,808,768 |
| the compiled prover on `misc/dft-ex` | 137.07 s, 1,129,086,976 |
| the compiled prover on `std/basic/arith-equivs` | 206.00 s, 794,116,096 |
| the compiled prover on `arithmetic/equalities` | 43.92 s, 628,129,792 |
| the compiled prover on `build/choice` | 13.02 s, 641,007,616 |
| the compiled prover on `misc/hidden-defpkg-checks/top` | 14.86 s, 581,615,616 |
| the program of calls of `compiler/bench/` | 0.00 s, 1,081,344 |
| the program of arithmetic | 0.04 s, 2,146,304 |
| the program of conses | 0.02 s, 3,801,088 |
| the program of strings | 0.00 s, 1,114,112 |

On 2026-11-28, `sh compiler/bench/run.sh --quick` gave 1.97 s and 58,851,328 bytes for the compiled compiler compiling its own input.

**The compiler itself.** On 2026-11-28, `sh compiler/build-prover.sh`, with `RUNNER` naming the reference runner run with `-m 7000`, compiled the prover in 91.81 s, and the prover that the compiler writes is 36,144,896 bytes. The forms tool, which picks the prover's program out of 118 MB of program text, needs more than the runner's default of 4,096 megabytes: on its own it ran for 168.5 s with at most 3,127,410,688 bytes resident (`/usr/bin/time -l`). Measured in ACL2 on `build/compiler/compiler.input`, the passes that allocate most are P5 (703 MB), P8 (341 MB), P6 (214 MB) and P4 (118 MB).

**x86-64.** On 2026-11-29, `sh compiler/test-x64.sh` printed `x64 assembler agrees with the system assembler on 1693 bytes.` The same day, executables for x86-64 that the compiler wrote were run under QEMU 7.0's user emulation of x86-64 Linux, in `linux/amd64` containers of Colima, and gave what the executables for macOS give; times are elapsed seconds under the emulation. Each is compiled with `(target x64)` added to its input, and its output compared with `cmp`. The commands below make the executables on macOS, and run them on an x86-64 Linux machine from the root of a copy of the repository that holds the files of the build on macOS that they name:

```
# On macOS, after sh compiler/bootstrap.sh, sh bootstrap/run.sh and sh compiler/build-checker.sh:
{ cat build/compiler/compiler.input; printf '\n(target x64)\n'; } | build/compiler/compiler-2 > compiler.x64
{ cat build/bootstrap/core-to-native.core; printf '\n(entry BOYMOO-COMPILER::COMPILE-TEXT)\n'; } > compiler.core
{ cat compiler.core; printf '(target x64)\n'; } > compiler-x64.core
build/compiler/compiler-2 < compiler.core > compiler-core.macos
build/compiler/compiler-2 < compiler-x64.core > compiler-core.x64
{ cat bootstrap/light-to-core.core; printf '\n(target x64)\n'; } | build/compiler/compiler-2 > light-to-core.x64
{ cat build/compiler/checker-test/checker.input; printf '\n(target x64)\n'; } | build/compiler/compiler-2 > checker.x64

# On x86-64 Linux:
chmod +x compiler.x64 compiler-core.x64 light-to-core.x64 checker.x64
./compiler.x64 < build/compiler/compiler.input > compiler-2.copy
cmp compiler-2.copy build/compiler/compiler-2
./compiler-core.x64 < compiler-x64.core > compiler-core-again.x64
cmp compiler-core-again.x64 compiler-core.x64
./compiler-core.x64 < compiler.core > compiler-core-again.macos
cmp compiler-core-again.macos compiler-core.macos
./light-to-core.x64 < build/bootstrap/core-to-native.light > core-to-native.copy
cmp core-to-native.copy build/bootstrap/core-to-native.core
cp checker.x64 build/compiler/checker
: > build/empty
sh compiler/check.sh build/export/library.statements build/empty build/empty build/prover/library.proofs
```

The compiler for x86-64 made from `build/compiler/compiler.input` wrote `build/compiler/compiler-2` from that input byte for byte, in 13 s. The one made from `compiler.core`, the program text that `light-to-core.core` writes for the compiler's books, wrote itself from `compiler-x64.core`, byte for byte, in 15 s, and from `compiler.core` what the compiler writes from it on macOS, in 17 s. `light-to-core.core` for x86-64 turned the compiler's books into the same program text as on macOS, in 4 s, and the compiled checker for x86-64, given the library check with a `build/prover/library.proofs` that did not match `build/export/library.statements`, wrote the verdict that the compiled checker for macOS wrote, `rejected library-proofs 485`, in 13 s, where the one for macOS took 1.27 s.

The compiler compiles the prover for x86-64 as well. On 2026-11-30, on macOS, the compiler made from its books, joined as `bootstrap/run.sh` joins them into `build/bootstrap/core-to-native.light`, by `sh bootstrap/light-to-native.sh -e BOYMOO-COMPILER::COMPILE-TEXT -o compiler build/bootstrap/core-to-native.light`, compiled the prover's input of 71,839,971 bytes into an executable for x86-64 of 42,886,592 bytes, by `{ cat build/compiler/prover-build/prover.input; printf '\n(target x64)\n'; } | /usr/bin/time -l ./compiler > prover.x64`, in 80 s with at most 2,257,354,752 bytes resident; with `(target linux)` in place of `(target x64)`, `build/compiler/compiler-2` took 54 s and 1,439,907,840 bytes. The compilation for x86-64 takes longer because each of the rounds in which `x64.lisp` lengthens the short jumps that do not reach passes over every item. The assembler counts the items with `length`, which compiled code computes in a loop, since `len`, computed by its definition, takes a frame of the machine stack for each item, and the prover's millions of items would exhaust the compiler's 64 MiB of machine stack (`memory exhausted: the recursion is too deep`).

## What is missing

- **The compiler's own speed and memory on huge inputs.** On the prover's input the compiler takes 62.52 s, and the whole build holds at most 1,357,037,568 bytes ("Results", "The compiler itself"). The time goes mostly to collection, driven by the allocation of P5, P8 and P6; the peak follows the size of the code being assembled, because the assembler holds every item of the program at once. A streaming assembler, and fewer rebuilt maps in P5 and P8, are the next steps.
- **Large proofs.** `std/basic/arith-equivs` takes 206 s with the prover that the compiler writes, well beyond the other books measured.
- **Code size.** Inline expansions of primitives and inlining make executables large: the prover is 36 MB.
- **Proofs about the x86-64 back end.** The validator of `proofs/rega-check.lisp` checks every assignment of P8 for x86-64, through its renaming of registers; but no proof is about `x64-emit.lisp`, `x64.lisp`, the runtime for x86-64 or the writer of its ELF file, and no model of x86-64 is in `compiler/model/`.
- **The saved conditions.** P7 writes the comparisons of A64, whose flags survive arithmetic, so P9 for x86-64 saves a condition in memory and compares it again wherever arithmetic comes between a comparison and its reader ("P9 for x86-64", above). An instruction selection for x86-64 would put the comparison next to its reader, or use the flags that the arithmetic sets.
- **Code for x86-64.** P8 has nine registers to assign on x86-64, two of them kept by the routines, against 21 and five on aarch64, so more values live in slots of the machine stack; and P7's immediates are A64's, below 4,096, and P9 adds moves to write three operands as two.
- **The runtime written twice.** `runtime.lisp` and the three books of the runtime for x86-64 hold the same routines, each written by hand for its machine. Written once, in QIR, as the routines of `rt-qir.lisp` are, they would serve every target.
