# The commit suite

`sh test.sh`, run from the root of the repository, is the one test to pass before a commit. It runs every test, check, proof and build of the repository as a set of jobs, in parallel, and skips each job whose inputs, deps and tools are unchanged since it passed. It ends with `suite: all passed` and status 0, or with `suite: failed` and a non-zero status.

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

Each file `suite/jobs/AREA.py` defines a function `jobs(ctx)` that returns the jobs of one part of the repository, and `sh test.sh --list` prints them all. Together they run every check that these scripts make, at least once and on the same inputs:

- `checks/run.sh` checks the startup sources and runs fresh ACL2 admission for repository texts (`checks.admission.texts.*`), certified Light books (`checks.admission.books.*`), exported books (`checks.admission.exports.*`) and build products (`checks.admission.products`). The suite also runs `checks/texts.sh` and `checks/agree.sh`.
- `export/run.sh`, with its read-back and its measure, and `export/prove.sh` with its five sets of proofs;
- `runner/test.sh`, `canonicaliser/test.sh` and `forms/test.sh`;
- `checker/test.sh`, `checker/proofs/guards.sh` and `checker-js/test.sh`, with the stress test and the oracle of `checker-js/README.md`;
- `review/termination/run.sh`, `review/self/run.sh` and `review/steps/run.sh`;
- `prover/test-all.sh`, after `prover/build-all.sh` and `compiler/build-prover.sh`;
- the compiler's proofs (`compiler/proofs/certify.sh` and `certify-sets.sh`), its bootstrap, `compiler/test-front.sh` compiled and with `--reference`, `test-symbols.sh`, `test-numbers.sh`, `test-a64.sh`, `test-x64.sh`, `test-checker.sh`, the part of `test-targets.sh` that runs no container, and `compiler/model/core-test.sh` and `a64-test.sh`;
- the bootstrap, `bootstrap/run.sh` for each of its five targets, the tests of its macOS `core.native` (`bootstrap/test/programs.py`, `features.py` and `text.py`), the tests of `bootstrap/light-to-core.core` (`bootstrap/test/light-test.sh` and the prover's comparison of `light-run.sh`) and its end-to-end check (`bootstrap/test/light-bootstrap.sh`).

Work that several scripts repeat is done once, but every distinct comparison is made: every case by the checker on the reference runner, by the compiled checker, by `checker-js` and by the checker's functions inside ACL2, against its `verdict.txt`; every book of `export/books.txt` by the compiled checker and by `checker-js`, and the books of `checker/runner-books.txt` also by the checker on the reference runner, which must all agree; and the skips of every book written by `checker/skips.py`, `checker-js/skips.js` and the forms tool, which must have the same canonical text. Long scripts run in slices: each slice is a job, so that the slices run at once and a change reruns only the slices it touches.

`sh test.sh --only suite.` runs `suite/selftest.py`, the tests of the suite itself (see below).

The suite leaves out, and nothing it runs replaces:

- the Linux run of `compiler/test-targets.sh`, which needs docker;
- the runs of the bootstrap's `core.native` for its targets other than macOS, which need Linux, an emulator or a WebAssembly runtime;
- the prover's run on the library (`prover/library.sh`);
- `prover/books.sh` with `-f`;
- the benchmarks (`runner/bench.sh`, `runner/prelude.sh`, `compiler/bench/`);
- the fast runner (`runner-fast/`), which nothing in the repository runs;
- the checker on the reference runner on every book: `checks/agree.sh` runs it on all the books of `export/books.txt`, and the suite only on those of `checker/runner-books.txt`, which that file says how it chose; on every book the compiled checker and `checker-js` must agree, and the reference runner runs every case.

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
- A tool other than the five named in `tools`, such as `sed`, `awk`, `timeout` or `zsh`, beyond its place on the `PATH`, which enters every key: a tool changed in place under the same path is not seen.
- A process that a job starts in a new session of its own (with `setsid`), which the suite cannot find to stop.
- A build stopped half way, by a timeout or an interrupt, leaves its outputs as they were when it stopped, which may be incomplete, until the suite runs it again; scripts run by hand meanwhile see them so.
- A test whose result depends on time or load, such as a time limit inside a script, can pass or fail on the same key; the suite records a pass and does not repeat it.

## How long it takes

The times below are those of runs on an Apple M1 (4 performance and 4 efficiency cores) with 16 GB of memory.

**From nothing.** `sh test.sh --all --verbose`, run on 2026-11-29 from 03:20 to 03:41 with nothing else running, when every build's definition had changed since its last pass, so that every build started from nothing: 199 jobs passed in 1,235 seconds of wall time. The jobs took 9,626 core-seconds (the seconds of each job times the cores it declares), which is 1,203 seconds on 8 cores, and fewer than 7 of the 8 cores were busy in one minute of the run alone: the run is bound by the amount of work, not by its longest chain. That chain, by the times measured in the run, is 826 seconds:

| Job | Seconds |
|---|---:|
| `export.certify` | 185 |
| `export.library` | 4 |
| `prover.build` | 333 |
| `prover.compiled` | 178 |
| `prover.test.h2.3` | 127 |

Times for selected groups of jobs:

| Jobs | Number | Core-seconds |
|---|---:|---:|
| `checker.books.*` | 86 | 1,737 |
| `prover.build` | 1 | 1,331 |
| `proofs.export.faithful.*` | 3 | 833 |
| `export.books` | 1 | 778 |
| `prover.test.*` | 14 | 765 |
| `review.termination.*` | 9 | 593 |
| `checker.cases.*` | 12 | 327 |
| `proofs.export.guards` | 1 | 318 |
| `proofs.export.well-formed` | 1 | 268 |

The longest single jobs were `proofs.export.faithful.2` (456 seconds), `prover.build` (333), `proofs.export.faithful.1` (326), `proofs.export.guards` (318) and `proofs.export.well-formed` (268); each ends well before the run does. ACL2 runs two to five times more slowly with eight jobs at once than alone, since four of the eight cores are efficiency cores and memory is shared.

**Unchanged.** `time -p sh test.sh`, run at once after that run: all 199 jobs unchanged since a passing run, in 3.9 seconds for the whole command.

**One change.** Each of these runs, on 2026-11-29, followed a run that passed with nothing changed. A comment line was added at the end of one file, `sh test.sh --verbose` was run, the file was restored byte for byte (`cmp`), and `sh test.sh --verbose` was run again; the second run reran the same jobs.

| Change | Jobs that ran | Wall time | On restoring |
|---|---:|---:|---:|
| a comment in `runner/eval.c` | 1 | 4 s | 4 s |
| a comment in `export/export.lsp` | 45 | 556 s | 564 s |
| a comment in `checker/base.lisp` | 37 | 227 s | 242 s |
| a comment in `compiler/compile.lisp` | 1 | 25 s | 25 s |

- `runner/eval.c`: `runner.build` alone. The runner came out the same bytes, so no job after it ran.
- `export/export.lsp`: the 11 jobs that read it (`export.library`, `export.books`, `checker.build`, `compiler.build`, `compiler.a64`, `prover.build`, `proofs.export.guards`, `proofs.export.structure`, `proofs.export.well-formed`, `proofs.model.a64` and `runner.values`). The library and the books came out the same bytes, so no job that reads them ran again. The checker's, the compiler's and the prover's builds, which start from nothing on such a change, wrote new certificates, so the 33 jobs that use the checker's books ran again, with `prover.compiled`. The compiler's two builds, `compiler.build` and `compiler.a64`, share only the four program texts that the jobs after them give the reference runner (`compiler.statements`, `compiler.program`, `ground.program` and `library.statements`), and these came out the same bytes, so no job after them ran. The compiled checker and the compiled prover came out the same bytes, so no job after them ran either.
- `checker/base.lisp`: `checker.build`, `proofs.export.round-trip` and `prover.build`, which built on its outputs (46 seconds), then the same 33 jobs that use the checker's books, and `prover.compiled`. The compiled checker and the compiled prover came out the same bytes, so the 80 jobs `checker.books.1` to `checker.books.80` and the 14 jobs `prover.test.*` did not run.
- `compiler/compile.lisp`: `compiler.build` alone. Its new certificates are not among its shared outputs, and its four program texts came out the same bytes, so no job after it ran.

**Nothing changed.** `time -p sh test.sh`, after those runs: all 199 jobs unchanged since a passing run, in 3.9 seconds.
