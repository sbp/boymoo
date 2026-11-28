# The fast runner

The fast runner is the reference runner of `runner/` made faster for development work. It takes the same arguments as `boymoo-run`, reads the same files and standard input, and must give the same standard output and the same exit status. Before it computes, it translates the definitions that the terms on standard input can reach into C, compiles them with the system's C compiler, keeps the objects in a cache named by a hash of their text, and loads them; everything else is the reference runner's own code.

Nothing trusts it. No result of the repository depends on it, and wherever its output matters the reference runner is the judge: `sh runner-fast/test.sh` compares the two, and a difference is a bug in the fast runner.

Paths below are given from the root of the repository, from which every command is run.

## Building

```
make -f runner-fast/Makefile
```

writes `build/runner-fast/boymoo-run-fast`. The `Makefile` is for the `make` of POSIX.1-2001 and calls the compiler as `cc`, with `-std=c99 -O2 -Wall -Wextra`; `CC`, `CFLAGS`, `LDFLAGS`, `LIBS` (default `-lpthread`) and `OUT`, the directory written, may be given on the command line. Of the reference runner's sources, it compiles `runner/heap.c` and `runner/prelude.c` and includes `runner/run.h` and `runner/prelude.h` as they are; `eval.c`, `sys.c`, `num.c` and `data.c` are in this directory, each the reference runner's file of that name with the differences listed under "How it works", point 5.

The fast runner needs more than ISO C99, in these places:

- `jit.c` uses POSIX: `posix_spawn` and `wait` to run the compiler, `realpath`, `mkdir` and `stat`, and `dlopen` and `dlsym` to load the compiled code; `sys.c` uses POSIX threads.
- `num.c` uses the type `__int128`, and `fastrt.h`, which the compiled code includes too, uses `__builtin_frame_address` and `__attribute__((musttail))`. These are extensions of C that Clang provides.
- `jit.c` links the compiled code into a shared library with the options `-dynamiclib -undefined dynamic_lookup`, which are those of the compiler and linker of macOS.

## Running

```
build/runner-fast/boymoo-run-fast [-l] [-v] [-j] [-m megabytes] [-p packages] ... program ...
```

The arguments, the input, the output, the stops and their statuses are those of `runner/README.md`. With `-j` it starts with the reference runner's prelude, five functions that it computes by the same code, `runner/prelude.c` and the reference runner's `ash` and `binary-logxor`, which `num.c` holds too; a define form for one of them is read and not used. They have no define form, so they are never compiled nor inlined: the interpreter runs each as one instruction, and compiled code calls it through its entry. The messages of a stop name the program as `boymoo-run`, as the reference runner's do; only the standard output and the status are meant to be the same. With `-v`, the times of reading and of computing leave out the time spent preparing compiled code, which `BOYMOO_FAST_VERBOSE` reports.

The first run that reaches a definition compiles it, which costs the time of the compiler (for the call of `runner/bench/library.lisp`, under "Speed", about 1.5 seconds of processor time more than a run that finds it in the cache); a later run that reaches the same definitions finds them in the cache and calls no compiler.

The places it uses are found when it runs, from the root of the repository. The root is the value of `BOYMOO_FAST_ROOT`, or the current directory if that is not set. The C it writes includes `fastrt.h` from `ROOT/runner-fast` and `run.h` from `ROOT/runner`, and the cache is `ROOT/build/runner-fast/cache`, which it makes if it is missing. If the root, the two headers or the cache cannot be found, or the compiler or the loading fails, the run is left to the interpreter, which gives the same values more slowly.

| Variable | Effect |
|---|---|
| `BOYMOO_FAST_ROOT=DIR` | The root of the repository (default: the current directory). |
| `BOYMOO_FAST_CACHE=DIR` | The cache (default: `build/runner-fast/cache` under the root). |
| `BOYMOO_FAST=0` | Nothing is compiled: the interpreter runs everything, with the changes to `num.c` and `data.c` of point 5. |
| `BOYMOO_FAST_NOINLINE` | When set, to any value, no call is inlined in the C written. The C differs, and so do its names in the cache. |
| `BOYMOO_FAST_VERBOSE` | When set, to any value but `0`: on standard error, the number of functions reached and of units, the bytes of C written, every command run, and the time taken. |
| `BOYMOO_FAST_KEEP` | When set, to any value: the C files written for a compilation are kept in `obj/tmpPID` in the cache, `PID` being the number of the process. |
| `BOYMOO_FAST_NAMES` | When set, to any value: each C function written is given the name of its definition, with every character that a C name may not hold written as `_`, so that a profile by a sampler of the system names the definitions. The C differs, and so do its names in the cache. |

## How it works

The sources of this directory are `eval.c`, `sys.c`, `num.c` and `data.c` (point 5); `gen.c`, which writes C from the machine's code; `jit.c`, which finds the definitions to compile, writes their C into the cache, runs the compiler and loads the result; `fastrt.h`, what the compiled C sees of the runner; and `fast.h`, the declarations that the files of the runner share.

1. **Which functions.** Standard input is read whole before the first term is computed, and then taken term by term exactly as the reference runner takes it. Every symbol of it written with its package that names a defined function starts a closure: each function in it is built, that is, read and compiled to the stack machine's code as at its first call, and every function its code calls is added. Strings, characters and comments are passed over. A function that standard input names only by a bare symbol, after an `in-package`, starts no closure, and the interpreter runs it unless another function's code reaches it. A definition that cannot be built, because it is not a term or its define form is not in the format, is left unbuilt, and the stop that building it caused is caught, so that the interpreter stops at its call where the reference runner stops.
2. **C for each function, from the machine's code** (`gen.c`). The depth of the operand stack is known at every operation, so every slot is `stk[fp + n]` with `n` a number written into the C. The frame stays on the reference runner's own value stack, below its top at every point at which memory can be collected, so the collector finds and moves every datum in use as it does for the interpreter. A jump is a `goto`; a call is a C call; a call of the function itself in the last position is a jump to its start, and any other call in the last position is a tail call that does not grow the C stack (`musttail`). The primitives `car`, `cdr`, `cons`, `equal`, the recognizers, and `+`, `*`, unary `-` and `<` on immediate integers are done inline, by the machine's own fast paths; every other case calls the reference runner's code for the primitive. A call of a function whose code has at most 48 words is replaced by that code, to a depth of 3. Constants that are symbols, conses or boxes, and the functions called, are found by their ordinal in the function's code, through tables that are filled when the code is loaded, so that the C depends only on the shape of the code.
3. **Deep recursion.** The work runs on a thread with a stack of 256 MB. Before every call that is not in the last position, the compiled code compares its stack pointer with a floor 4 MB above the end of that stack; below the floor, the call, and everything under it, runs in the interpreter, whose stacks are in the heap and counted against `-m`. If the thread cannot be made, the work runs on the first thread, whose stack is taken to be 8 MB.
4. **The cache.** The unit of compilation is a define form. The C of each unit is named by a hash of 128 bits of its text and of a stamp, and compiled once, to `obj/HASH.o` in the cache, by `cc -O2 -w -fPIC`, in batches of up to 200 units, or of about 1,500,000 bytes of C, to a command, two commands at a time. The objects of a run are linked into `set/HASH.dylib`, named by a hash of the stamp and the names of its units, and loaded; the loading checks the name of every function of every unit and the numbers of its constants and calls against the code built in this process before it fills any table. Files are written into a folder of the process and then renamed into place, so that runs at the same time never see half of a file. The stamp is a hash of the text of `runner-fast/fastrt.h` and `runner/run.h`, read when the runner runs, and of the compiler's options: these, with the C itself, are all that the compiled code depends on. A change to either header changes every name in the cache; the fast runner itself must then be built again, which the `Makefile` does, since both headers are among its prerequisites. The key does not cover the compiler: after a change of `cc`, empty the cache. The cache is never emptied by the runner.
5. **The differences of the four files from the reference runner's.**
   - `eval.c` declares the machine's code, its operations and the table of functions in `fast.h`, to share them with `gen.c` and `jit.c`. It keeps a table of entry points, one for each function, which runs the function in the interpreter until compiled code replaces it. The machine is a function that runs until it returns to a given point, so that compiled code can call the interpreter and the interpreter compiled code; at a call it uses the callee's entry point when the callee has compiled code and the C stack is above the floor. It adds `try_build`, which builds a definition and, at a stop, leaves it unbuilt, and functions by which compiled code calls a primitive and grows the value stack.
   - `sys.c` reads standard input whole before the first term, prepares the compiled code unless `BOYMOO_FAST=0`, and then takes the input term by term as the reference runner does, reading each term where it lies, and lets the input go once nothing but whitespace follows the term just read. It runs the work on the thread of point 3. Its `stop` returns to `try_build` when that is building a definition, and otherwise stops as the reference runner's does.
   - `num.c` adds, multiplies and compares integers and fractions whose numerator and denominator are below 10<sup>18</sup> in magnitude in machine words, with products of 128 bits and Euclid's algorithm in 64 bits, and holds nothing in the heap until the result is complete. A result that does not fit is left to the reference runner's code. Every rational has one representation, so the result is the one that code gives.
   - `data.c`: `equal` passes over a part that is the same object on both sides without comparing it or putting it on its stack.

**What it computes itself.** Nothing but what the reference runner computes itself: the 32 primitives and, under `-j`, the five functions of the prelude, chosen by their names as the reference runner chooses them. Every other function, `string-append`, `floor` and `binary-logand` among them, runs by its definition in the program text, compiled.

## Testing

```
sh runner-fast/test.sh
```

builds the fast runner, and the reference runner if it is not up to date, and compares the two on the inputs below; it needs no ACL2, but reads files that `sh runner/test.sh` and `sh checker/build.sh` write, which must have been run first. Its cache of compiled code is `build/runner-fast/test/cache`. It prints one line for each set and ends with `all fast runner tests passed` or `some fast runner tests failed`.

`runner-fast/test/gen.awk`, a program for the `awk` of POSIX, writes the calls of four sets, which it names `arith`, `library`, `large` and `loop`. Each set has a fixed seed, and the numbers are drawn by a generator written in the file, not by `rand`, in whole numbers that every awk computes exactly, so that the calls are the same on every run and under every awk. On 2026-11-23, the awk of macOS 14.4.1 (version 20200816) and GNU Awk 5.3.2, as `gawk` and as `gawk --posix`, wrote the same files for the sets `arith` and `large`: for each, `awk -v set=SET -f runner-fast/test/gen.awk | cksum` printed the same under each. The sets `library` and `loop` were checked on 2026-11-28 under the awk of macOS alone.

The definitions do not finish on most calls of the set `large`, so neither runner is given them; its calls of `ash` and `binary-logxor`, which the prelude computes under `-j`, are among the reference runner's cases, which both runners are given. `runner-fast/test/expected/large.txt` holds ACL2's value of each call of the set, one a line, which `sh runner/test.sh` compares with the reference runner's. `sh runner-fast/test/record.sh`, which needs ACL2 and stops under any version but that of `checks/version.lsp`, records it again: ACL2 reads the calls that `gen.awk` writes, writes each back in the text of `spec/formats.md`, which must give the same bytes, and evaluates each as its top level does, with guard checking `:none`. `cksum.txt`, beside it, holds what `cksum` prints for the calls that were recorded.

Run on 2026-11-28, it printed `ok` for each of its 30 lines and ended with `all fast runner tests passed`. Every line below compares standard output and exit status:

| Set | Result |
|---|---|
| The reference runner's cases, as `sh runner/test.sh` last wrote them: the calls of `checks/expected/facts.txt` and `edge.txt`, of `runner/test/book.lisp`, of 86 functions of the library and of the arithmetic primitives, and, under `-j`, of the five functions of the prelude and of `ash` and `binary-logxor` on large integers, each file whole and each call that has no value alone | 153 and 4, 75 and 1, 11 and 7, 2,150, 4,000, 3,349 and 996 terms: the same |
| The reference runner's cases of the runner alone: a recursion a million calls deep, terms nested a thousand and twenty thousand levels deep, a datum nested a million levels deep, numbers of a million digits, memory exhausted by a recursion and by a list under `-m 64`, 25 texts that are not in the format or terms that are not terms, three program texts (one with no line feed at its end, one whose definition uses a variable that is not bound, called after a term that has a value, and one that defines a primitive), `-l` and `-l -j` on the library, and the functions of the prelude called from a term and from a definition, without `-j`, with it, and with it and define forms for `ash` and `char` | the same, with statuses 0, 0, 2, 0, 0, 3 and 3, then 2 for each text, 0, 2 and 2 for the program texts, 0 for `-l` and `-l -j`, and 1, 0 and 0 |
| The 65 cases of the text of ACL2 Core that `sh runner/test.sh` keeps in `build/runner/test/`, each a program text and a standard input: layout, comments, strings, names between bars and characters, bare symbols, `in-package`, and texts that stop | the same, each with the status that the reference runner must give |
| 20,000 calls of `binary-+`, `binary-*`, `<`, `unary--` and `unary-/` on integers and fractions near 2<sup>29</sup>, 10<sup>9</sup>, 2<sup>32</sup>, 10<sup>18</sup> and 2<sup>63</sup>, every fraction in lowest terms | the same, with status 0 |
| 10,000 calls of `length`, `char`, `subseq`, `string-append`, `string<`, `nonnegative-integer-quotient`, the four bitwise functions and `ash`, and of `string>`, `string<=`, `string>=`, `floor`, `mod`, `truncate`, `rem`, `lognand`, `logorc1`, `logandc1` and `lognor` through them, on which the definitions finish quickly, about a quarter of them on arguments outside the functions' guards | the same, with status 0 |
| 12 calls of `explode-nonnegative-integer` on integers of six digits, of `logcount` on integers of 20 bits and of `string-append-lst` on 200 strings, which call the quotient and `string-append` again and again while they hold data of their own, with memory collected many times | the same, with status 0 |
| The checker, `BOYMOO::CHECK-FOUR`, on the 850 cases of `checker/cases/` and `checker-js/cases/` | the same |
| The checker's reader of the forms of its inputs, `BOYMOO::TEXT-FORMS`, on five texts: empty, one form with no final line feed, forms with blank lines, a comment, a form over two lines and a return, two line feeds, and every byte | the same, with status 0 |
| A recursion ten million calls deep, which goes below the floor of point 3 and is finished in the interpreter | `10000000` from both |

## Speed

```
sh runner-fast/bench.sh
```

has ACL2 certify and the exporter export the eleven books of `runner/bench/` into `build/runner-fast/bench/` and `build/export/books/build/runner-fast/bench/`, unless that is done already, and runs the call `(bench-BOOK)` of each in both runners: the whole process, which reads the library's program text and the book's and makes the call. The fast runner runs it once first, so that its code is in its cache. Times are seconds of processor time, user and system, medians of three runs; the ratio is the reference runner's time over the fast runner's, and both runners must give the same output and status. Run on 2026-11-28, while other work kept the machine busy (a load average of 13 at the start and 98 at the end), which slows both runners:

| Book | Reference runner | Fast runner | Ratio | Value |
|---|---:|---:|---:|---|
| `fib` | 0.40 | 0.11 | 3.6 | same |
| `loop` | 1.32 | 0.23 | 5.7 | same |
| `lists` | 0.95 | 0.22 | 4.3 | same |
| `sort` | 1.06 | 0.21 | 5.0 | same |
| `alist` | 0.53 | 0.13 | 4.1 | same |
| `fact` | 0.14 | 0.13 | 1.1 | same |
| `power` | 0.69 | 0.70 | 1.0 | same |
| `fractions` | 0.11 | 0.10 | 1.1 | same |
| `chars` | 0.82 | 0.23 | 3.6 | same |
| `symbols` | 0.38 | 0.18 | 2.1 | same |
| `library` | 1.74 | 0.22 | 7.9 | same |

Every process includes the reading of the library's program text, 45,875,415 bytes, so a call that computes for a small fraction of a second is bounded by it. `fact`, `power` and `fractions` spend their time in arithmetic on large integers, which is the reference runner's code in both.

The first run of `library` with an empty cache, which compiles its 35 units, 85,315 bytes of C, took 2.15 seconds of elapsed time and 1.72 of processor time, the compiler's included; the second took 0.27 and 0.23. Measured on 2026-11-28, on the busy machine, with:

```
echo '(ACL2::BENCH-LIBRARY)' |
  BOYMOO_FAST_CACHE=build/runner-fast/empty-cache BOYMOO_FAST_VERBOSE=1 env time -p \
    build/runner-fast/boymoo-run-fast -p spec/ground.txt -p build/export/library.statements \
    -p build/export/books/build/runner-fast/bench/library.statements \
    build/export/library.program build/export/books/build/runner-fast/bench/library.program
```

run twice, after `sh runner-fast/bench.sh` and with no folder `build/runner-fast/empty-cache`.

## What it was tested on

Everything above was run on one machine, under macOS 14.4.1 on an Apple M1, with Apple clang 15.0.0 as `cc`, both to build the fast runner and to compile the code it writes. It has been built and run on no other system and with no other compiler; the options it gives the linker are those of macOS.

## What is not done

- It has not been built or run on any system other than macOS, nor with any compiler other than Apple clang.
- The address and undefined-behaviour sanitizers, under which the reference runner's tests have passed, have not been run on it.
- Each term of standard input is run by the interpreter, which then calls the compiled code; only definitions are compiled.
- The cache is never emptied, and its key does not cover the compiler.
