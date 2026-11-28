# H2 tools and inputs

The commands in [README.md](README.md) start in the repository root.
Programs are found on the `PATH`.

| Tool | Use |
|---|---|
| ACL2 through `sh prover/tools/acl2.sh` | Certify H2, run the certified exporter and its readback, or evaluate calls through `acl2-run.sh`. |
| The compiled driver, `build/compiler/prover`, and the compiled checker, `build/compiler/checker` | Write and judge the proof files of the test. `sh compiler/build-prover.sh` and `sh compiler/build-checker.sh` build them. |
| Node.js through `node` | Run the JavaScript checker in the test. |
| `sh`, `awk`, `grep`, `sed`, `cmp`, `cp`, `cat`, `mkdir`, `mv`, `rm`, `wc`, `date` | Build bookkeeping. |
| `timeout` from GNU coreutils | Bound certificate and export invocations. |

The build reads the certified shared prover books in `build/prover/acl2/`,
the certified exporter in `build/export/acl2/`, and the exported ground
function list in `build/export/ground-fns.lsp`. H2 certificates and exports
live under `build/prover/h2/`.

`acl2-run.sh` includes the certified H2 books. The test is the driver's
(`prover/driver/test.sh`), which reads the exported library and books in
`build/export/`.
