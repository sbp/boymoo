# The reference runner

The reference runner of `PLAN.md`, step 3: a small program in C that reads program text in the text of ACL2 Core, `spec/formats.md`, and computes the value of a term by `spec/language.md`, section 4. It holds the seven kinds of data, with integers of any size, computes the 32 primitive functions by the table of `spec/language.md`, section 3, runs defined functions and attachments, and stops where ACL2 Core gives no value. At each edge it does what `EDGE-CASES.md` says a runner does.

Paths below are given from the root of the repository, from which every command is run.

## Building

```
make -f runner/Makefile
```

writes `build/runner/boymoo-run`. The `Makefile` is for the `make` of POSIX.1-2001 and calls the compiler by its POSIX name, `c99`, with `-O1`, the option and its argument in one word, which POSIX requires every `c99` to accept; `CC`, `CFLAGS`, `LDFLAGS` and `OUT`, the directory written, may be given on the command line. Nothing but a C compiler and its library is needed to build or run the runner.

## Running

```
build/runner/boymoo-run [-l] [-v] [-j] [-m megabytes] [-p packages] ... program ...
```

The runner reads its files in the order given. A file named by `-p` is the ground theory or a file of statements, from which it takes the `package` and `hidden-package` statements and skips every other form; every other file is program text, of `define` and `attach` forms. Then it reads standard input, a sequence of terms, each in the text of a datum, and writes the value of each term on a line of standard output, in canonical text: the text that ACL2 prints through `checks/canon.lsp`. To run a term on ACL2's library and a book, whose exported files `export/run.sh` writes:

```
echo '(ACL2::BINARY-APPEND (COMMON-LISP::QUOTE (1 2)) (COMMON-LISP::QUOTE (3)))' |
  build/runner/boymoo-run -p spec/ground.txt -p build/export/library.statements \
    -p BOOK.statements build/export/library.program BOOK.program
```

prints `(1 2 3)`. The packages are needed because `intern-in-package-of-symbol`, `pkg-imports`, `pkg-witness` and `symbol-package-name` depend on them (`spec/formats.md`, section 5); `ACL2-PC`, for one, is declared only in the library's statements.

**Reading text.** Each file, and standard input, is a text of ACL2 Core (`spec/formats.md`, section 1): a sequence of forms with whitespace between them, which is spaces, line feeds and comments, a comment running from `;` to the end of its line. A form runs from its `(` to the `)` that closes it, over as many lines as it takes. Outside strings, names between bars and characters every byte is a line feed or from 32 to 126; inside them every byte from 0 to 255 stands for itself, but for the escapes `\"` and `\\` in a string and `\|` and `\\` between bars, and a character is `#\` followed by its one byte (`spec/formats.md`, section 2). Standard input is a sequence of terms in the same way, each a datum that ends where its text ends: at the parenthesis that closes it, or, for an atom, before the whitespace or the end of the input that follows it. A symbol may be written without its package, as a bare symbol, which is read in the current package. Each text begins with no current package, and the statement `(in-package "NAME")`, which may stand wherever a form may, in every file and on standard input, makes the package `NAME`, which must be declared and not hidden, current for the forms after it in the same text. On standard input it writes no line. The values the runner writes are in canonical text whatever the layout of what it read; a string or a character that holds a line feed writes it as itself, so a value may take more than one line.

| Option | Meaning |
|---|---|
| `-l` | Read and compile every definition when the files are read, not when each is first called. |
| `-v` | At the end, write to standard error the processor time taken to read the files and to compute, the number of definitions compiled and of collections, and the peak of memory held. |
| `-j` | Start with the prelude, below: `ash`, `binary-logxor`, `length`, `char` and `subseq`, defined. |
| `-m N` | Hold at most `N` megabytes (default 4096): the heap, the stacks, the program text and every table. |

The exit status is 0 when every term has a value, and otherwise that of the first stop, below.

## The prelude

With `-j` the runner starts with five functions defined: `COMMON-LISP::ASH` and `ACL2::BINARY-LOGXOR`, of two arguments each, `COMMON-LISP::LENGTH`, of one, `COMMON-LISP::CHAR`, of two, and `COMMON-LISP::SUBSEQ`, of three. It computes them itself, the first two in `num.c` and the other three in `prelude.c`, and gives for every argument the value that the function's definition in ACL2 gives:

- `(ash i c)` is the greatest integer not above `i` times 2 to the power `c`, where an argument that is not an integer counts as 0.
- `(binary-logxor i j)` is the integer whose bits, in two's complement, are those in which `i` and `j` differ, where an argument that is not an integer counts as 0.
- `(length x)` is the number of characters of `x` if it is a string, and otherwise the number of conses in the chain of its `cdr`s.
- `(char s n)` is the character of the string `s` at the index `n`, counted from 0, and `nil` if `s` is not a string or has no character there; an `n` that is not a positive integer counts as 0.
- `(subseq seq start end)` takes the elements of `seq`, the characters of a string or the elements of any other datum as a list: of what is left after the first `start` of them, the first `e` minus `start`, where `e` is `end`, or the length of `seq` if `end` is `nil`, and where the elements run out it goes on with `nil`. Each count that is not a positive integer counts as 0. If `seq` is a string, the result is the string of those elements, with the character of code 0 for each `nil`; otherwise it is their list. These are the definitions of `subseq-list`, `take` and `nthcdr`.

**A define form for one of them is read and not used.** With `-j` the runner computes the five functions itself whatever the program text says, as ACL2 computes them by the code of the Lisp under it and not by their definitions (`EDGE-CASES.md`, entry 3.3). It needs no test of such a form, because in program text made from inputs that a checker admits, a definition of one of them can only be ACL2's own: no book may define a function of the package `COMMON-LISP` (`spec/language.md`, section 6), which leaves `ash`, `length`, `char` and `subseq` to the ground theory and the library, which are ACL2's; and `binary-logxor`, of the package `ACL2`, is defined by the library, after which no book may take its name. So the library's program text, which defines all five, is given as it stands: with `-j` the runner computes the five itself, and without it, by their definitions. An `attach` form names one as it names any function.

**Why these five.** ACL2 defines `ash` as the `floor` of a product with a power of 2, and `binary-logxor` through functions that halve their arguments with `floor` once for each bit; and it defines `floor` through `nonnegative-integer-quotient`, which subtracts the divisor once for each unit of the quotient and returns through as many calls. Run by those definitions, a shift to the right, or a call of `binary-logxor`, on integers of ordinary size takes memory in proportion to a quotient, and does not finish. A program that hashes text needs both. ACL2 defines `length`, `char` and `subseq` on a string through the list of its characters, which `coerce` makes, so that each call takes time and memory in proportion to the length of the string, and a program that reads a string by position, as the checker reads its inputs, takes time in proportion to the square of the length. `sh runner/prelude.sh` times calls of each function both ways; run on 2026-11-25 it printed, in microseconds of processor time a call, with 1,000 megabytes given to a run:

| Function | Arguments | By its definition | By the prelude |
|---|---|---:|---:|
| `ash` | an integer of 64 bits, left by 13 bits | 1.7 | 0.33 |
| `ash` | an integer of 64 bits, right by 51 bits | 1935 | 0.58 |
| `ash` | an integer of 64 bits, right by 43 bits | 479000 | 0.57 |
| `ash` | an integer of 64 bits, right by 32 bits | 1,000 megabytes exhausted | 0.47 |
| `binary-logxor` | two integers of 8 bits | 182 | 0.09 |
| `binary-logxor` | two integers of 16 bits | 11440 | 0.09 |
| `binary-logxor` | two integers of 24 bits | 2377000 | 0.09 |
| `binary-logxor` | two integers of 64 bits | 1,000 megabytes exhausted | 0.11 |
| `length` | a string of 1,000 characters | 23.0 | 0.02 |
| `length` | a string of 100,000 characters | 2350 | 0.01 |
| `char` | a string of 1,000 characters, at its end | 83.5 | 0.02 |
| `char` | a string of 100,000 characters, at its end | 8300 | 0.01 |
| `subseq` | a string of 1,000 characters, 10 from its middle | 28.0 | 0.06 |
| `subseq` | a string of 100,000 characters, 10 from its middle | 2750 | 0.06 |

`floor` itself is not in the prelude: the runner runs it by its definition, so a call of `floor` or of `mod` takes time and memory in proportion to its quotient ("Where it and ACL2 part", below).

**What it asks a reader to trust.** Without `-j` the runner computes nothing itself but the 32 primitives. With `-j` it is also trusted that the five functions of `num.c` and `prelude.c` compute what ACL2's definitions define, as ACL2 trusts the code of the Lisp under it for these functions; the tests below compare them with ACL2. The checker calls `length` and `char`, and `checker/check.sh` gives `-j`.

## The stops

Every run ends in values or in a stop: a message on standard error, and one of three statuses. The message names the file, or standard input, and the line on which the form or term in error begins; for a byte that may stand in no text, found in the whitespace before a form, it names the line of that byte. The values written before a stop stand: a term is computed before the text after it is read.

| Status | Stop | Where the specification says so |
|---|---|---|
| 1 | A call of a function that has no definition and no attachment: a function of a `constrain` or a `choose` statement with no `attach` form, `hard-error` and `throw-nonexec-error`, and so `illegal`, `er hard` and every function that is not executable, and every function for which the program text holds no definition. | `spec/language.md`, sections 4 and 7; `EDGE-CASES.md`, entries 2.1 to 2.3, 1.4, 3.2 and 10.3 |
| 1 | `pkg-imports` or `pkg-witness` of a string that names no package or names a hidden one. | `spec/language.md`, section 4; entry 2.8 |
| 1 | `symbol-package-name` of a symbol of a hidden package. | entry 2.9 |
| 2 | Text that is not in the format: a byte other than the line feed and 32 to 126 outside strings, names between bars and characters, in a comment as anywhere else; a form that is not a text of its data, such as one with whitespace after `(` or before `)`, a symbol in lower case, a bare symbol where no package is current, a run of plain characters that is neither a number in its one text nor the name of a bare symbol, such as `007`, `1.5` or `..`, a `\` in a string or between bars that escapes neither the closing byte nor `\`, or a character whose byte is not followed by whitespace or `)`; an `in-package` statement whose datum is not a string naming a declared package that is not hidden; two forms or two terms with no whitespace between them; a form or term that the text ends before it is finished; a form whose word may not stand in its file; a symbol of a package that is not declared or that does not exist (`spec/language.md`, section 2); a package declared again with other imports. A term that is not a term: a variable that is not bound, a call with the wrong number of arguments, a lambda or a definition whose formals are not distinct variables, in which a variable is no keyword, `T` or `NIL`, and its name neither begins with `&` nor begins and ends with `*`. A define form that defines a primitive, or one function twice; an `attach` form whose second symbol is `COMMON-LISP::IF`; attachments that form a cycle; a term nested more than 10,000 levels deep. A file that cannot be read; a wrong command line. | `spec/formats.md`, sections 1, 2 and 5; `spec/language.md`, sections 2 and 5 |
| 3 | Memory exhausted: the limit of `-m` is reached, or the system refuses memory. | entry 2.6 |

## How it works

The sources are `run.h`, the declarations; `heap.c`, memory; `num.c`, numbers; `data.c`, symbols, packages and the text of data; `eval.c`, definitions, the compiler and the machine; `prelude.c` and `prelude.h`, the functions of the prelude on strings and lists; and `sys.c`, the only file that touches the system. The size, in lines that are neither blank nor wholly comment, is printed by `sh runner/size.sh`.

**Data.** A datum is a word of 32 bits. Its low bits tell an immediate integer from -2<sup>29</sup> to 2<sup>29</sup> - 1, a character, a symbol (an index into a table of symbols that is never collected), a cons (an index into the space of conses) or a box (an offset into the space of boxes, which holds larger integers, fractions, complex rationals and strings). Every datum has one representation, so data that are not conses or boxes are equal exactly when their words are. A larger integer holds its magnitude in base 10<sup>9</sup>, so that reading and writing a number takes time in proportion to its length; multiplication and division are the schoolbook's and Knuth's, greatest common divisors are Euclid's, and fractions are added and multiplied by Knuth's method, which divides out only what can be common.

**Memory.** The two spaces are collected by copying, by Cheney's method, which needs no stack however deep the data. The roots are the machine's value stack, on which every datum in use is kept, and the table of the program's constants. After a collection each space is made large enough that at least half of it is free. The program text, the compiled code and the symbols are kept to the end. A term of standard input is held only until it is read: the runner reads standard input a byte at a time, up to the end of the next term, and lets its buffer go before it computes the term. The text of a string is read twice, once to check it and count its characters and once to put them into the string made in the heap, so that a long string, such as an input of the checker, is held in no other copy. Every block the runner holds is counted against the limit of `-m`.

**Loading.** The library's program text is 45,875,415 bytes in 5,879 forms. Reading a file finds where each form ends, checking every byte outside strings, names between bars and characters, and finding the end of each string and name with `memchr`; it indexes each define form, by reading the names of its functions and counting their arguments, notes the current package in force where it stands, and passes over its bodies; and it keeps the text. A define form is read in full, with that current package, and compiled when one of its functions is first called. Measured with `-v` on 2026-11-28 (the command at the end of this section; the median of seven runs, with the machine's load average about 6), reading the library and its packages this way took 0.08 seconds of processor time and a peak of 66 MB, nearly all of it the text; with `-l`, which reads and compiles all 6,187 definitions, it took 0.40 seconds and a peak of 224 MB. The runner therefore compiles each definition when it is first called.

**Computing.** A body is compiled to code for a stack machine: a variable is a slot of the frame, an `if` is a jump, a call in the last position of a body reuses the frame, and a lambda application in the last position replaces it. The machine keeps its own stack of return points, so the depth of a program's recursion is bounded by memory and not by the C stack: a recursion a million calls deep runs. The reader, the printer, `equal` and the collector keep their own stacks too, so a datum nested a million levels deep is read and written. Only the compiler recurses in C, once for each level of nesting of a term, and it stops at 10,000 levels; ACL2's library nests well below that, and every definition of the library and of the 460 exported books compiles (the test below). An `attach` form is followed when a call is compiled; of two `define` forms for one function, or two `attach` forms for one, the later is in force (`spec/formats.md`, section 5). The second argument of `(return-last 'mbe1-raw x y)` is checked to be a term and not run.

The measurements of loading come from:

```
echo '(COMMON-LISP::QUOTE 0)' | build/runner/boymoo-run -v -p spec/ground.txt \
  -p build/export/library.statements build/export/library.program
```

and the same with `-l`.

## Where it and ACL2 part

The runner gives ACL2 Core's value. Where ACL2's own evaluator differs, `EDGE-CASES.md` gives the reasons; these are the places a user of the runner meets.

- **Depth.** ACL2 exhausts its stack on a deep recursion (entry 2.6); the runner computes it, in memory.
- **The executable half of an `mbe`** in a function whose guards are verified, which ACL2 runs and the runner does not (entry 2.5).
- **ACL2's own functions in program mode.** ACL2 runs the functions in program mode that it starts with as their Common Lisp code even with guard checking `:none`, where `eq` of two strings with the same characters can be false: `(first-assoc-eq '("") '(("" . -2)))` gives `NIL` in ACL2, and `("" . -2)` by the definitions. A function in program mode defined in a book does not do this (entry 10.2). The tests call such functions within their guards.
- **Speed.** ACL2 computes functions such as `floor`, `mod` and `nonnegative-integer-quotient` with code of the Lisp under it (entry 3.3); the runner runs their definitions, by which `(nonnegative-integer-quotient i j)` subtracts `j` from `i` once for each unit of the quotient. With `-j` it computes five functions of that kind itself (the prelude, above).
- **A shift of 0.** By its definition `(ash 0 c)` is 0 for every `c`, and the prelude gives 0. The Lisp under ACL2, whose code ACL2 relies on for `ash` (entry 3.3), does not shift by every count: on `(ash 0 100000000000000000000)` ACL2 8.7 aborts with the message of that Lisp, `can't represent result of left shift` (`EDGE-CASES.md`, entry 2.10).
- **A start beyond every list.** `(subseq x start end)` drops the first `start` elements of `x` with `nthcdr`, which by its definition takes one step for each unit of `start`, after the list has run out as before. When `x` is neither a string nor a list that ends in `nil`, the guard of `nthcdr` fails and ACL2 runs that definition: for a `start` of 2<sup>64</sup> it takes 2<sup>64</sup> steps and does not finish. The prelude gives the definition's value at once (`EDGE-CASES.md`, entry 2.11).

## Conformance

- **ISO C99** (ISO/IEC 9899:1999), hosted, with no variable-length array, no extension and nothing that the standard leaves undefined or unspecified. It uses only the library of ISO C, and so builds on every system of POSIX.1-2001 and later, whose `c99` is an ISO C99 compiler; it defines no feature-test macro, because it needs nothing of POSIX. It relies on these behaviours that the standard leaves to the implementation:
  1. the characters of the source and of execution are those of ASCII, so that the bytes read can be compared with character constants such as `'('`;
  2. standard input and output, which are text streams, carry every byte unchanged, and a line ends with the byte 10, as POSIX requires;
  3. the statuses 1, 2 and 3 given to `exit` reach the caller as those numbers, as POSIX requires.
- **Evidence.** The machine on which it was written has one C compiler, Apple clang 15.0.0, under the names `cc`, `gcc`, `clang` and `c99`. On 2026-11-28 it built with no diagnostic under `-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wvla -O2` as `cc`, `gcc` and `clang`, and by the `Makefile` with `c99 -O 1`, whose driver accepts only the options of POSIX; and `sh runner/test.sh` passed in full both with that build and with a build by `clang` with `-fsanitize=address,undefined -fno-sanitize-recover=all` added to those options. On 2026-11-29 the `Makefile` wrote the same executable, byte for byte, with `c99 -O1` as with `c99 -O 1` (`make -f runner/Makefile OUT=DIR`, once more with `CFLAGS='-O 1'`, and `cmp`).
- **The build and the tests** use the `make` of POSIX.1-2001, POSIX `sh` and POSIX utilities. ACL2 and `python3` are needed only by the tests that compare with ACL2.

## Testing

```
sh runner/test.sh [-o values|text|books] [-s I/N] [RUNNER]
```

builds the runner, unless one is named, and compares it with ACL2 8.7. It needs the library's exported files, which it writes with `export/book.sh` if they are missing. It writes into `build/runner/test/`, and the export of its book under `build/export/books/`; with `BOYMOO_SCRATCH` set, it writes both into that directory. It runs:

- the calls of `checks/expected/facts.txt` and of `checks/expected/edge.txt`, forms `value` and `no-value`: the runner must give each value and stop at each call that has none;
- the calls of `runner/test/book.lisp`, a book that ACL2 certifies and the exporter exports: a constrained function with no attachment and one that calls it, an attachment in force, `hard-error` and `illegal` reached and not, a function that is not executable, one introduced by choice, an `mbe`, deep and mutual recursion, a loop, and a function in program mode;
- 2,150 calls of 86 functions of ACL2's library, in logic mode and in program mode, on arguments that `runner/test/gen.py` generates with a fixed seed, run from the library's program text;
- 4,000 calls of the arithmetic primitives on generated integers of up to 120 digits, fractions and complex rationals, and a few arguments that are not numbers;
- 3,349 calls of the five functions of the prelude, run with `-j` from the library's program text, which defines all five: 2,244 of `ash` and `binary-logxor` on integers at the edges of the runner's representations (2<sup>29</sup>, 10<sup>9</sup>, 2<sup>32</sup>, 10<sup>18</sup>, 2<sup>64</sup> and 2<sup>128</sup>), on fractions, on complex rationals and on data that are not numbers, with shifts of up to 200 bits and, for an integer, of more bits than it has; and 1,105 of `length`, `char` and `subseq` on strings, lists, an improper list and data that are neither, with indices within and beyond the data, negative, above 2<sup>64</sup>, fractions, complex rationals and data that are not numbers, and ends past the data, a start above 2<sup>64</sup> only on a string or a list that ends in `nil` ("Where it and ACL2 part", above);
- 996 calls of `ash` and `binary-logxor` on integers of up to 200 bits: those of the calls that `runner-fast/test/gen.awk` writes for the fast runner, with the values of ACL2 that `runner-fast/test/expected/large.txt` records;
- cases of the runner alone: a recursion a million calls deep, a term nested a thousand levels deep, one nested twenty thousand levels deep (a stop), a datum nested a million levels deep, numbers of a million digits, memory exhausted by a recursion and by a list under `-m 64`, texts that are not in the format and terms that are not terms, and the prelude: without `-j` its functions have no definition; with it they are called from a term and from a definition, define forms for `ash` and `char` are read and not used, a call with one argument is no term, and `(ash 0 c)` is 0 for a `c` that ACL2 does not compute;
- cases of the text of ACL2 Core, each a program text and a standard input, kept in `build/runner/test/` for `runner-fast/test.sh`: forms and terms laid out over lines, with comments and with no final line feed, and statements read with `-p` laid out so; strings, names between bars and characters with their escapes and their raw bytes; `in-package` on standard input, in statements and in program text, where a define form read when first called is read in the package in force where it stands; and texts that stop with status 2: two forms or terms with no whitespace between them, one that the text ends before it is finished, a `)` that closes nothing, a tab, a carriage return or a byte above 126 between data or in a comment, whitespace after `(` or before `)`, a symbol in lower case, a bare symbol where no package is current or where only another text set one, bars that need none, runs that look like numbers or are made only of dots, `#|`, a needless or hexadecimal escape, a character in hexadecimal or by its name, `in-package` of a package that is not declared or is hidden or of a datum that is not a string, and a bare symbol in a body, which stops when its function is first called or, with `-l`, when the text is read; and the line that a stop names;
- the reading and compiling (`-l`) of every definition of the library, alone and after the prelude, and of every book that `export/run.sh` has exported.

With `-o` it runs one part: `values`, the comparisons with ACL2 and the cases of the runner alone; `text`, the cases of the text and the library's definitions; or `books`, the exported books, which needs `build/export/books.list`. With `-s I/N`, `books` takes only the books on lines I, I + N, I + 2N and so on of that list, so that N runs, with I from 1 to N, take each book once. The suite of `suite/README.md` runs the three parts as separate jobs, the books in eight slices; under it (`BOYMOO_SUITE`) the script fails, rather than export the library, if the library's files are missing.

ACL2 computes the expected values of the generated calls with `runner/test/expect.lsp`, at its top level, with attachments in force and guard checking `:none`, and writes them through `checks/canon.lsp`. `runner/test/split.py` reads the forms of `facts.txt` and `edge.txt` with the reader of `checks/reader.py`. Run on 2026-11-28, all 95 lines were `ok`: 153 values and 4 stops of `facts.txt`, 75 values and 1 stop of `edge.txt`, 11 values and 7 stops of the book, 2,150 library calls, 4,000 arithmetic calls, 3,349 calls of the prelude's functions and 996 calls on integers of up to 200 bits agreed with ACL2; the cases of the runner alone and of the text gave their statuses and values; and the program text of the library and of all 460 exported books compiled.

## Benchmarks

```
sh runner/bench.sh [RUNNER]
```

certifies the eleven books of `runner/bench/`, exports them, and times the same call in ACL2 and in the runner. `PLAN.md`, step 3, records the table.
