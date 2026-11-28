# Statement worlds and proof export

A world holds the prover, the statements already admitted, and the names
declared by those statements. Each proof attempt starts from the world for
its supplied library and prefix. Each input other than the statement is a
list of forms, and any other value is a failure. A form is compared and
parsed without its final carriage returns and newlines.

Export selects the entries needed by the conclusion in dependency order.
A definition and its measure stay together. Export assigns the generated
names using the full SipHash-2-4 digest of the auxiliary group text, a
zero character, and the name being replaced. It applies names already
assigned to dependencies before computing the group's digest.
