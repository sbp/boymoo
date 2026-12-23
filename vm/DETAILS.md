# Tools for Kestrel

Kestrel is built on any of its five targets: x86-64 Linux, AArch64 Linux,
macOS on Apple silicon, RV64 Linux, and WebAssembly under a WASI engine
that a shell can call. The build needs only the tools of the first row.
The tests also use Boymoo's compiled tools, which run on the first three.
All source and build paths are relative to the repository, and every
command runs from its root. Commands are looked up on the search path.
The Boymoo compiler, checker and structured proof tools are repository
build products.

| Tools | Purpose |
|---|---|
| `sh`, `cat`, `chmod`, `cksum`, `cp`, `mkdir`, `mktemp`, `mv`, `rm`, `uname` | Build Kestrel from the seeds in `bootstrap/`, compile programs and write their executables. |
| `node` (22 or later), or another WASI engine that allows several memories | On a WebAssembly build host, run the seed `bootstrap/alpha.wasm`. Kestrel's own WebAssembly programs have one memory. |
| `sha256sum` or `shasum`, `pwd`, `ln`, `env`, `sed`, `awk`, `cmp`, `diff`, `grep`, `find`, `head`, `tail`, `wc`, `timeout`, `tr`, `sort`, `xargs` | Assemble proof books, run tests and compare results. |
| `python3` (3.10 or later) and its standard library | Compute the expected results of tests, check signatures, read the code in object files and count source bytes. |
| `sh bootstrap/light-to-native.sh`, `build/compiler/compiler-2` | Compile the reference machine, the comparison programs and the machine models of the tests. |
| `build/light-to-native/light-to-core.native` | Translate Light programs to Core for the tests and proofs. |
| `qemu-aarch64`, `qemu-riscv64 -cpu rv64i,zmmul=true` | Run the Linux executables of the two targets on another machine. |
| `node` (20 or later) | Run WebAssembly programs with WASI preview 1 through `vm/wasm/run.mjs`. Another engine, such as `wasmedge`, runs the same files. |
| `llvm-objdump` | Read the headers of the signed macOS images in `vm/a64/check.py`. |
| `aarch64-linux-gnu-objdump`, `riscv64-linux-gnu-objdump`, `wasm-objdump`, `wasm-validate` | Optional inspection and debugging of target files. |
| `cc`, `c++`, `libgmp.so.10` | Build the two test oracles in C and C++ for `vm/test-compiler.py --c`. The declarations are in `vm/gmp.h`, so GMP's own header is not needed. The C program keeps two values in the registers `r14` and `r15` throughout, which GCC supports and Clang does not. Nothing else uses these tools, but for `cc` on a Mac, as below. |
| `as` of GNU binutils, as `as` for the processor of the machine and as `x86_64-linux-gnu-as`, `aarch64-linux-gnu-as` or `riscv64-linux-gnu-as` for another | Assemble the [sources](FAST.md#sources-and-checks) of an emitter's machine code for `vm/native/routines.sh`, which compares the result with the bytes in the emitter. On Linux the script fails without the one for its target. On a Mac without them `cc` assembles for x64 and a64, and the script reports that it does not compare the bytes for rv64. Building does not need them. |
| `wat2wasm` of WABT, `od` | The same for WebAssembly. The script fails on Linux without `wat2wasm`, and reports on a Mac without it that it does not compare the bytes. |
| `sh prover/driver/prove.sh`, `build/compiler/prover` | Generate certificates for library definitions. |
| `build/structured/bin/compiler.native`, `build/compiler/checker` | Compile structured proofs and check their certificates. |

The AArch64 model check compiles the Light books in `isa` with
`sh vm/a64/model.sh` from the repository root. No assembler or
linker is used to make any of the executable images.

The supplied startup theory is in `spec/ground.txt`. The library
definitions are in `bootstrap/startup-library.lisp`. Build products go
under `build/vm`, and proof compilation also uses `build/structured`.
