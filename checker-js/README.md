# JavaScript checker

The checker in `checker-js/check.js` implements the ACL2 Core statement and
Boymoo proof formats in ECMAScript 5.1. It admits the library and book in
order and writes the verdict specified in
[spec/formats.md](../spec/formats.md#9-the-verdict). A rejection can include
an explanation after the verdict line.

## Command line

Run from the repository root.

```sh
sh checker-js/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [ENGINE]
sh checker-js/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS LIBRARY-PROOFS ENGINE
```

Each input is a file. The first form of the command supplies an empty
library proofs field. For the second form, pass an empty string as the
engine to use the default. The command looks for Node.js, Duktape,
QuickJS and JavaScriptCore, in that order, unless `ENGINE` or
`BOYMOO_ENGINE` selects one. `BOYMOO_GROUND` selects the ground theory
and defaults to `spec/ground.txt`. The option `--startup-audit` selects
the initial-library audit.

The adapters load each byte as a JavaScript character of the same value.
In JavaScript, call `checkBoymoo(ground, library, statements, proofs,
libraryProofs, startupAudit)`. The four fields after the ground theory
are strings. The library proofs default to an empty string and the
startup audit flag defaults to false.

## Browser

Open `checker-js/index.html` in a browser with `FileReader`. Choose
`spec/ground.txt` and the input files. An unselected input field after
the ground theory supplies an empty string.

## Checks

```sh
sh checker-js/test.sh node
sh checker/test-cases.sh
```

The first command checks the [JavaScript cases](cases/) and the
[example](../spec/example/). The second uses the written verdicts for both
case directories and checks them on all three execution paths. See
[checker/README.md](../checker/README.md) for the build commands.

On 2026-12-05, `sh checker-js/test.sh node` matched the expected verdicts
of the 419 JavaScript cases and the example.
