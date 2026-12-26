# The commit suite

`sh test.sh`, run from the root of the repository, runs the registered tests, checks, proofs and builds. It schedules jobs within the core and memory budgets and skips each job whose inputs, dependencies and tools are unchanged since it passed. It ends with `suite: all passed` and status 0, or with `suite: failed` and a non-zero status.

```
sh test.sh [--all] [--jobs N] [--mem MB] [--list] [--only PATTERN]... [--keep-going] [--verbose]
```

| Option | What it does |
|---|---|
| `--all` | Runs every selected job, whatever the records say. |
| `--jobs N` | Uses at most N cores at once. The default is every core. |
| `--mem MB` | Uses at most MB megabytes (of 10^6 bytes) at once. The default is three quarters of physical memory, and at most 12,000. |
| `--list` | Prints each job, whether it would run and why, and runs nothing. |
| `--only PATTERN` | Runs only the jobs that PATTERN selects, and their deps. PATTERN is a glob if it holds `*`, `?` or `[`; otherwise it selects the job of that name and every job whose name begins with it and a dot, or, if it ends with a dot, every job whose name begins with it. It may be given more than once. |
| `--keep-going` | After a failure, runs every job that does not depend on the failed one. The suite always does so; the option is accepted for those who expect it. |
| `--verbose` | Also prints each job as it starts or is skipped, with the reason, the running jobs once a minute, and at the end the critical path of the run. |

## What it runs

Run `sh test.sh --list` from the repository root to see the registered jobs. Each `suite/jobs/AREA.py` supplies the jobs for one area. To list the forms test and all its prerequisites, run `sh test.sh --list --only forms.test`. To run that selection with one job at a time, use `sh test.sh --jobs 1 --only forms.test`.

On 2026-12-05, `sh test.sh --jobs 1 --list --only forms.test` listed the forms test with its six prerequisites. `sh test.sh --jobs 1 --list --only checker.admission` listed the checker jobs through the final ACL2 source check.

| Area | Scripts and checks |
|---|---|
| Startup and event admission | `checks/run.sh` checks startup agreement and compares the specified behavior with ACL2. Admission jobs check repository texts, certified Light books, exported books and generated native texts. The canonical reader comparison uses `checks/texts.sh`. |
| Checker | `checker.build` compiles the ACL2 Core checker. `checker.cases.*` compares expected case verdicts with the compiled checker, the same source on the reference runner and the independent JavaScript checker. `checker.self` checks the closure and verdict of its own statement projection. `checker.admission` checks the Core sources in fresh ACL2. |
| Exported books | `checker.books.*` uses `checker/test-books.sh` for the book verdicts. The Python, JavaScript and forms skip writers must agree on the certificate. The compiled and JavaScript checkers must agree on the verdict. The `checker.books.runner.*` jobs also check the selected books through the reference runner. |
| Export and exporter proofs | The export jobs certify the exporter, write the startup library and export the manifest books with readback. The proof jobs run the ACL2 proof sets described in the exporter guide. |
| Prover and review | The prover jobs certify its books, compile the driver and run its proof tables. The review jobs check the self certificate, replay deductions in ACL2 and compare termination obligations with ACL2's conjectures. |
| Runner, compiler and tools | The jobs build the reference runner, the compiler, the canonicaliser and the forms tool. They compare the compiled tools with the reference runner, exercise the compiler's targets and ACL2 models and certify compiler proof books. |
| Bootstrap | The jobs build the seed chain and test the native Core runner, Light-to-Core translation and compiler self-compilation. |
| Structured proof language | `structured.build` builds the structured proof compiler with `structured/build.sh`. `structured.test` runs `structured/tests/run.sh`: the prelude, the hand-written kernel proofs of the examples, every example and test source compiled, with the compiled checker's verdict or the expected error, and the same kernel proofs compiled with `--trace`. |
| Kestrel | The `vm.bootstrap.*` jobs build Kestrel for all five targets from the seed of one build host, in a folder that holds only what that needs. There is one for each host whose seed runs on this machine. `vm.build` builds Kestrel's tools for this machine and its reference machine. `vm.programs` compares the reference machine with native code on the test programs and tests the parts of the compiler, `vm.machine` tests the reference machine and the accounts of resources, and `vm.tools` runs Boymoo's checker, prover, Light translator and compiler on Kestrel. The `vm.proofs.*` jobs compile the structured proofs, which the compiled checker must accept. The `vm.proofs.resources` job also requires the checker to reject changes to the collector theorems with their certificates held fixed. The `vm.targets.*` jobs build and run executables for every target that runs on this machine and compare their counts. They also check the pilots of the back-end proofs and run executables in the theories of `isa/`. `vm.targets.arithmetic-TARGET` and `vm.targets.ceiling-TARGET` compare arithmetic on integers of any size, fractions and complex numbers with Python's, the second where the heap is full. For that it has Kestrel choose the smallest heap, 2,304 MiB, however much memory the machine has. `vm.targets.heap-TARGET` compares random programs with a model of the heap and its account, also in Kestrels that collect at nearly every allocation. On this machine's own target it also puts faults into the runtime and checks that the programs find them. `vm.targets.large-TARGET`, for the native targets, tests what is particular to a heap above 4 GiB: the choice of its size, pairs that refer to objects there, collections that bring objects below that address, and a program whose heap is full. Its programs take a few MiB, because it moves the start of the heap. `vm.targets.routines` assembles the sources of the machine code that the emitters write over the runtime, compares it with their bytes, and checks that each emitter refuses an altered runtime. A Mac without assemblers for RV64 and WebAssembly does not compare the bytes of those two: the job passes, and its log names each source that it did not compare. On Linux a missing assembler is a failure. On x86-64 Linux the jobs cover the fixed machine too, the comparison with C++ and the signed macOS images. The `vm.acl2.*` jobs have ACL2 admit the Light programs, assembled with their books in order, and the statements of the proofs. ACL2 may take a theorem there without proof, as `vm/acl2.py` says. |
| Theories of machines | `isa.light` checks that the books of `isa/` are ACL2 Light. `isa.simulators` compiles each theory as a simulator and compares it with real executions. `isa.rv64`, `isa.x64`, `isa.a64` and `isa.wasm` have ACL2 certify each theory. |

`sh test.sh --only suite.` selects the suite scheduler's own tests, described below.

Run `sh checks/agree.sh` for reference execution on every exported book. The suite uses reference execution on the books selected by its checker job definitions. The guides of `vm/` and `isa/` give further commands: runs of the checker on Kestrel with single proofs, the partial proof books, whose theorems the larger books repeat, and the comparisons of the theories with real machines. Prover runs that generate the startup certificate or regenerate all book proofs, compiler and runner benchmarks, the fast runner tests and the container runs of `compiler/test-targets.sh` have separate commands in their component guides.

## How it decides what to skip

Every job has a key: the SHA-256 of

- its definition: its name, command, kind, extra environment, inputs as written, deps, outputs and tools;
- the source of `suite/suite.py` and of its own file of jobs;
- the path and the SHA-256 of the content of each of its input files;
- for each dep that is a check, its key; for each dep that is a build, the SHA-256 of every file of its shared outputs, and not its key, so that a build that runs again and writes the same bytes leaves the jobs after it skipped. A build's shared outputs are all its outputs unless it names, as `shared`, the part of them that the jobs after it read; the rest, such as a log or the certificate of a book that only the build itself uses, is checked and removed with the others but enters no other key. This is sound because a job reads of a build only its shared outputs, which the suite checks for every input under `build/`;
- the identity of each tool it names;
- the `PATH` and the variables of the locale (`LANG` and `LC_*`).

A check is skipped exactly when a passing run with the same key is recorded, and is then reported as unchanged since a passing run. A build is skipped exactly when, besides, every output still has the SHA-256 recorded at that run; a build whose output was changed or removed runs again. A failure is never recorded, and a job's record is removed when it starts, so a job stopped half way leaves none. `--all` ignores the records.

A build that runs either builds on its outputs as they are or starts from nothing. Many build scripts decide for themselves what to make again, by comparing each source with its copy or by the times of files, and so would make nothing again after a change to a flag, a package file, an order of books, the script itself, a tool or the exporter. A build therefore starts from nothing, with every one of its outputs removed first and `BOYMOO_FRESH=1` in its environment, unless a passing run is recorded and, since that run, its definition, `suite/suite.py`, the `PATH` and the locale, its tools, the outputs of every build it depends on and its own outputs are all unchanged, and every input file that changed is among its `incremental` inputs: those whose changes its own script is known to find and handle, such as the sources of the books it certifies. A build that names no incremental inputs starts from nothing whenever it runs.

An input is a path or a glob, relative to the root. A glob (`*` and `?` within one part of a path, `**` across parts, `[...]`) is matched against the files that git tracks or would add (`git ls-files --cached --others --exclude-standard`). A path names those of these files that are at or under it; if there are none, it names an existing file, or every file under an existing directory. A file that git tracks and the working tree lacks enters the key as missing. Hashes are kept in `build/suite/hashes.json` with each file's size, modification and change times, inode and device, and a hash is used again only if all five are as they were; a file changed less than two seconds before it was read is read again next time, since a later change within the clock's resolution could leave all five unchanged.

The identity of a tool is what it prints when asked for its version, with the size and modification time of its executable and of the files that executable names. For `cc`, these are `cc`, `c99`, `clang`, the compiler that `cc --version` names and, on macOS, the system's headers. For `acl2`, they are the launcher found on the `PATH` and its content, each file and directory it names (the Lisp and the saved image), the variables `ACL2*` and `SBCL*`, any `acl2-customization.lsp` that ACL2 would load, and the certificate of every book under ACL2's directory of books, which ACL2 is asked for at run time, with the source, compiled file and port file beside each. No path to any of them is written in the repository.

A job runs in an environment of its own: only `PATH`, `HOME`, `USER`, `LOGNAME`, `SHELL`, `TERM`, `LANG`, `LC_*`, `ACL2*` and `SBCL*` pass from whoever runs the suite, then the job's own `env`, then `BOYMOO_SUITE=1`, `BOYMOO_SCRATCH`, `TMPDIR`, `PYTHONDONTWRITEBYTECODE=1` and, for a build that starts from nothing, `BOYMOO_FRESH=1`. So a variable that could change what a job does either enters its key or does not reach it. Its standard input is empty.

Within a run, the suite guards what it skips and records:

- when a job ends, the outputs of every build it depends on, directly or not, must be as they were; at the end of the run, the outputs of every build must be. If one is not, that job, the build and every job of the run that depends on the build fail, and none of them is recorded;
- a job whose inputs changed while it ran is not recorded, and the run fails, though the jobs after it run;
- only one run of the suite is under way at a time: a second waits for the first to end, and says so once a minute. The lock is an exclusive `flock` on `build/suite/lock`, which the system releases when the run that holds it ends, however it ends. `--list` does not wait.

Two runs of the suite never run a job at once. A script run outside the suite is kept apart by the scripts themselves: each script that certifies books in a shared directory of `build/` or writes its files takes that directory's lock with `export/lock.sh` and holds it while it writes, so a script run by hand waits for a job of the suite that writes the same directory, and the other way round. A script whose ancestor holds the lock goes on under it, and a lock whose holder has ended is taken over.

Besides the files that its inputs name, a job's inputs hold every file of the repository that a shell script among them sources with a line `. PATH`, and so on through those files.

Before it runs anything, it refuses, with status 2, a job file that fails to load, two jobs of one name, an unknown dep, a cycle of deps, two jobs whose outputs overlap, a check with outputs or a build without, an input outside `build/` that names no file, an input inside another job's outputs when that job is not among its deps or does not share them, and a shared output that is not among the build's outputs. With `--only`, only faults among the selected jobs and their deps stop it.

## How it runs

The scheduler runs a job once all its deps have passed or been skipped. The cores of the running jobs never add up to more than the budget of `--jobs`, and their memory, by each job's own estimate, never more than that of `--mem`; a job that asks for more than a budget runs alone. Among the jobs that may run, the one with the longest critical path, its own expected time and the longest chain of jobs after it, starts first. If it does not fit, a later job starts only if it is expected to end before enough is free for the first, or if it fits in what the first will leave free. Expected times are those of the last passing run, in `build/suite/times.json`, or each job's own estimate.

Each job runs from the root of the repository in a session of its own, with an empty scratch directory, `BOYMOO_SCRATCH`, which is `build/suite/scratch/NAME/` relative to the root, and its log, `build/suite/logs/NAME.log`, which takes its standard output and its standard error. When a job ends, every process left in its session is killed, even one that moved to a process group of its own, as GNU `timeout` does. A job fails on a non-zero status, or when it passes its timeout: every process of its session is then sent `SIGTERM`, and `SIGKILL` five seconds later. After a failure every job that does not depend on the failed one still runs, so that one run shows every failure; a job whose dep failed is not run.

At the end it prints a line for each job that failed or was not run, the last 20 lines of the log of each failed job, the counts of jobs passed, unchanged since a passing run, failed and not run, the wall time, and `suite: all passed` or `suite: failed`.

On `SIGINT` (Ctrl-C), `SIGTERM` or `SIGHUP`, it sends `SIGTERM` to every process of every running job's session, then `SIGKILL` five seconds later or at a second signal, waits for them, records none of them, and ends with status 130. If the suite itself is killed, the next run stops the jobs it left running, when their leaders are still there with the same commands.

## Writing jobs

A file `suite/jobs/AREA.py` writes `from suite import Job` and defines `jobs(ctx)`, which returns a list of

```python
Job(name,            # unique and dotted: "checker.cases.3"
    run,             # the command, a list of strings, run from the root
    kind,            # "build" or "check"
    inputs=(),       # paths or globs, as above
    deps=(),         # names of jobs that must pass first
    outputs=(),      # for a build, the files or directories it writes under build/
    tools=(),        # any of "acl2", "cc", "make", "node", "python3"
    env=None,        # extra environment, a dict of strings
    cpu=1,           # cores the job uses
    mem=500,         # peak memory in MB, an honest upper estimate
    est=10,          # expected seconds, until a run is timed
    timeout=1800,    # seconds
    incremental=(),  # for a build, the inputs whose changes its script handles
    shared=None)     # for a build, the outputs that the jobs after it read (None: all)
```

`ctx.root` is the root of the repository, `ctx.cpus` the number of cores, `ctx.git_files(path)` the sorted files that git tracks or would add at or under a path, and `ctx.shard(items, n)` the items, sorted, in n slices whose sizes differ by at most one. The file must not import another file of the repository, since only its own source enters the keys of its jobs.

Every file a job reads must be among its inputs or reach it through its deps; a file missing from the inputs is the one way the suite could pass a change it should have tested, so when in doubt a job lists the whole directory. A file of the repository that the command names, such as its script, must be among the inputs, and so must every incremental input. Only the builds write the shared outputs under `build/`, each its own; a check writes under its `BOYMOO_SCRATCH` alone. A build may also keep its outputs in its own scratch directory. A build's outputs must hold every file by which its script decides what is current, such as the copies of sources and the certificates, so that removing them makes it start from nothing; and a build names as incremental only the inputs whose every change its script is known to handle. Every script run by the suite sees `BOYMOO_SUITE=1`; where a script would rebuild a shared output or write to a fixed path, it does neither then, and with `BOYMOO_SUITE` unset it does for a person what it always did.

## Files

Everything the suite writes is under `build/suite/`:

| Path | What it holds |
|---|---|
| `records/NAME.json` | The key of the last passing run of each job, with its parts, the hash of each input file and, for a build, of each of its output files and of the outputs of each build it depends on. |
| `logs/NAME.log` | The output of the last run of each job. |
| `scratch/NAME/` | Each job's scratch directory, emptied before the job runs, with `tmp/`, its `TMPDIR`. |
| `times.json` | The seconds that the last passing run of each job took. |
| `hashes.json` | The cache of hashes of files. |
| `last-run.json` | The state of each job in the last run, why it ran or was skipped, when it started and how long it took, and the critical path of the run. |
| `lock`, `running.json` | The lock that keeps a second run waiting, and the process groups of the running jobs. |

## Its own tests

`python3 suite/selftest.py`, or `sh test.sh --only suite.`, tests `suite.py` on tiny jobs, each test in a repository of its own made with `git init` (under the job's scratch directory when the suite runs it), and never on a job of the repository. The tests show that an identical run skips everything; that `--all` runs everything; that a change to an input reruns the job and its dependants and nothing else, whether the file is changed, added or removed, and even when its size and modification time are kept; that a build whose output was changed or removed runs again; that a failing job stops only its dependants; that the budgets of cores and memory are never exceeded, and are used; that the longest critical path starts first; that every fault in the definitions above stops the suite; that `--only` selects as described; that `SIGINT`, `SIGTERM` and `SIGHUP` leave no process running; that a timeout stops a job's processes, by `SIGKILL` if they ignore `SIGTERM`; that a process a job leaves behind is killed, even in a process group of its own; that a job whose inputs change while it runs is not recorded; that a job which changes a build's output fails with the jobs that depend on that build; that a change to a tool reruns the jobs that name it; that a job sees only the environment described above; that a file which an input script sources is an input; that only a build's shared outputs enter the keys after it; that a build builds on its outputs when only its incremental inputs changed, and starts from nothing when a setting, its script, its outputs or the outputs of a build it depends on changed; and that a second run waits for the first, while a run killed by `SIGKILL` leaves no lock and the next run stops the jobs it left running. On 2026-11-29, `python3 suite/selftest.py` printed `selftest: 18 tests, 0 failed` in 29 seconds.

## What it does not catch

- A file that a job reads but does not name, directly or through its deps. This is the duty of each file of jobs.
- A tool other than the five named in `tools`, such as `sed`, `awk` or `timeout`, can change at the same location without changing the job key. The `PATH` still enters every key.
- A process that a job starts in a new session of its own (with `setsid`), which the suite cannot find to stop.
- A build stopped half way, by a timeout or an interrupt, leaves its outputs as they were when it stopped, which may be incomplete, until the suite runs it again; scripts run by hand meanwhile see them so.
- A test whose result depends on time or load, such as a time limit inside a script, can pass or fail on the same key; the suite records a pass and does not repeat it.

## Run measurements

`sh test.sh --verbose` reports jobs as they start and gives the critical path when the run finishes. `build/suite/times.json` records the last passing duration of each job, and `build/suite/last-run.json` records the measured critical path for the run. Run `sh test.sh --all --verbose` to measure every selected job without reuse of passing records.
