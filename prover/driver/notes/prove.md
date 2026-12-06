# Prover data and assembly

The driver reads native ACL2 statements and passes their logical records
to `prove-prover-run`, one qualified record and line feed at a time
(`prover/driver/forms.lisp`). The records let it find repeated statements
by their data. The original statement text goes to the checker when the
driver checks a certificate. The driver makes rows for statements absent
from the library and the earlier statements. Each proof obligation uses
the same statement number as the checker's verdict. A selected obligation
also gets a target with its aid forms in input order, tactic order and
time bounds in rational seconds.

The prefix keeps the earlier statements' forms in reverse order for
constant-time additions. `prove-prefix-forms` gives them in input order.
`cache-subset-dependencies` takes the name and package digest maps from the
caller and scans the certificate and statement for named declarations.
The symbol scan skips strings and characters, whose bytes are data. The presence of a package operation's
name anywhere in the text adds every package declaration to the dependency set.

`prove-valid-blocks` checks the main entry opening, the helper openings,
terminal line feeds, and embedded skip entries. Assembly emits the main
block for each certified entry and emits each distinct helper block at its
first use. It writes a skip entry for each uncertified entry and returns the
proof text with cumulative counts of its forms (`forms-count`), which is how
a checker numbers the forms of the proofs.

The blocks keep canonical text, in which the tactic sets find and rename
names and from which the driver reads entries back. The proof text is in
package `ACL2` (`spec/formats.md`, section 2): it begins with
`(in-package "ACL2")`, which has no form number, and `forms-acl2-text` of
`prover/driver/forms.lisp` writes each symbol of a block's entries whose
name, read alone in `ACL2`, gives that symbol by its name alone.

`prove-prover-checked` returns the zero-based position of the certificate
to drop. A rejection of the proofs uses the first cumulative count of
proof forms at or beyond the location. A rejection of the statements uses the last
statement number at or before the location. In either case the decision
uses the latest certified entry in that prefix or, if the prefix has none,
the latest certified entry overall. An unclassified verdict with an
unconfirmed skip count uses the largest certificate and breaks ties by
input order. `prove-prover-checked-halve` uses certificate byte sizes in
descending order to bring the total to at most half its original size.
