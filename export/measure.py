"""Counts and sizes of the files that export/run.sh writes.

Usage, from the root of the repository: python3 export/measure.py BOOK ...

It reads build/export/library.* and build/export/books/BOOK.* for each
BOOK named, and prints a summary: for each statements file, the number of
statements of each kind and the size in bytes of each file; whether the
read-back check confirmed every form; for each book that was not
exported, the cause; and what writing every symbol with its package
costs.  checks/reader.py reads the files into their forms, so that the
counts do not depend on how a writer lays out its text; the sizes are of
the files as written, and of their canonical texts.
"""

import gzip
import os
import re
import sys

sys.path.insert(0, "checks")
import reader  # noqa: E402

KINDS = ["package", "hidden-package", "define", "constrain", "choose",
         "theorem", "axiom", "reserve"]


def size(path):
    return os.path.getsize(path) if os.path.exists(path) else 0


GROUND = open("spec/ground.txt", "rb").read()
PACKAGES = reader.packages_of(GROUND)


def packages(table):
    """A copy of a table of packages, which reading a text may extend."""
    return {name: list(entry) for name, entry in table.items()}


def forms(path, table=None):
    """The forms of the file, read with the packages of TABLE in force (by
    default those of the ground theory); none if it does not exist."""
    if not os.path.exists(path):
        return []
    return reader.forms(open(path, "rb").read(),
                        packages(PACKAGES if table is None else table))


def text(form):
    """The canonical text of a form."""
    return reader.canonical([form])


def symbol_costs(fs):
    """Of the bytes of the canonical text of the forms FS: those of the
    package statements; of the other forms, the bytes of package names and
    their "::", and of these the bytes of ACL2:: and COMMON-LISP::; and the
    size of the canonical text compressed by gzip."""
    prefix = common = package_bytes = 0
    for word, args in fs:
        if word in (b"package", b"hidden-package"):
            package_bytes += len(text((word, args)))
            continue
        todo = list(args)
        while todo:
            x = todo.pop()
            if isinstance(x, list):
                todo.extend(x)
            elif isinstance(x, tuple) and x[0] == "dot":
                todo.append(x[1])
            elif isinstance(x, tuple) and x[0] == "sym":
                n = len(reader.part(x[1])) + 2
                prefix += n
                if x[1] in (b"ACL2", b"COMMON-LISP"):
                    common += n
    return prefix, common, package_bytes, len(gzip.compress(reader.canonical(fs), 9))


def counts(fs):
    c = dict.fromkeys(KINDS, 0)
    for word, args in fs:
        if word.decode() in c:
            c[word.decode()] += 1
    return len(fs), c


def readback(path, table=None):
    """The forms (readback ...) and the number of (mismatch ...) forms of
    the file PATH, read with the packages of TABLE in force."""
    result = {}
    mismatches = 0
    for word, args in forms(path, table):
        if word == b"readback" and len(args) == 3:
            result[args[0][1].decode()] = (args[1], args[2])
        if word == b"mismatch":
            mismatches += 1
    return result, mismatches


def cause(log):
    """Why a book was not exported, from the log of its run."""
    if not os.path.exists(log):
        return "not run"
    text = open(log, "rb").read().decode("latin-1")
    if "(exit 124)" in text:
        return "time limit of 30 minutes passed"
    if "Heap exhausted" in text or "exhausted" in text.lower():
        return "out of memory"
    for pattern, what in [
            (r"is uncertified|no certificate|not certified|certificate file",
             "no valid certificate"),
            (r"does not exist", "book not found"),
            (r"ttag", "trust tag refused"),
            (r"ACL2 Error[^\n]*", None)]:
        m = re.search(pattern, text)
        if m:
            return what or " ".join(m.group(0).split())[:120]
    return "unknown"


def describe(prefix, name, out, totals, table=None):
    """Appends to OUT the summary of the files PREFIX.*, adds its counts to
    TOTALS, and returns whether the read-back check confirmed them, the
    forms of PREFIX.statements, read with the packages of TABLE in force (by
    default those of the ground theory), and the table of packages in force
    after them, for the other files of PREFIX."""
    st = prefix + ".statements"
    in_force = packages(PACKAGES if table is None else table)
    fs = reader.forms(open(st, "rb").read(), in_force) if os.path.exists(st) else []
    nstatements, c = counts(fs)
    rb, mismatches = readback(prefix + ".readback", in_force)
    s_count, s_ok = rb.get("statements", (0, 0))
    p_count, p_ok = rb.get("program", (0, 0))
    confirmed = (bool(rb) and s_count == nstatements and s_ok == nstatements and
                 p_ok == p_count and mismatches == 0)
    pre, common, pk, gz = symbol_costs(fs)
    out.append("%s: %d statements (%s); bytes: statements %d, program %d,"
               " aids %d; read back: statements %d of %d, program %d of %d"
               " confirmed%s"
               % (name, nstatements,
                  ", ".join("%s %d" % (k, c[k]) for k in KINDS),
                  size(st), size(prefix + ".program"), size(prefix + ".aids"),
                  s_ok, nstatements, p_ok, p_count,
                  "" if confirmed else " (NOT CONFIRMED)"))
    for k in KINDS:
        totals[k] = totals.get(k, 0) + c[k]
    for k, v in [("statements", nstatements), ("bytes", len(reader.canonical(fs))),
                 ("prefix", pre),
                 ("common", common), ("package-bytes", pk), ("gzip", gz),
                 ("program", size(prefix + ".program")),
                 ("aids", size(prefix + ".aids"))]:
        totals[k] = totals.get(k, 0) + v
    return confirmed, fs, in_force


def costs(what, t):
    if not t.get("bytes"):
        return "%s: no statements" % what
    b = t["bytes"]
    pk = t["package-bytes"]
    rest = b - pk
    return ("%s: %d bytes of statements in canonical text, compressed by gzip -9 to %d"
            " (%.1f%%).  The package statements are %d bytes (%.1f%%).  Of the"
            " other %d bytes, package names and their \"::\" are %d"
            " (%.1f%%), and ACL2:: and COMMON-LISP:: alone %d (%.1f%%)."
            % (what, b, t["gzip"], 100.0 * t["gzip"] / b,
               pk, 100.0 * pk / b, rest,
               t["prefix"], 100.0 * t["prefix"] / max(rest, 1),
               t["common"], 100.0 * t["common"] / max(rest, 1)))


def distinct(groups):
    """The canonical texts of the distinct forms of the lists of forms
    GROUPS, and how many there are of each word."""
    seen, c = {}, {}
    for fs in groups:
        for form in fs:
            t = text(form)
            if t not in seen:
                seen[t] = form
                w = form[0].decode()
                c[w] = c.get(w, 0) + 1
    return seen, c


def made_names(fs):
    """Of the names of the functions and formulas of the constrain
    statements among the forms FS, those that the exporter made
    (spec/formats.md has no other name for them)."""
    n = 0
    made = re.compile(rb"[^|]* (?:definition|choice|constraint [0-9]+)(?: [0-9]+)?")
    for word, args in fs:
        if word == b"constrain" and len(args) == 2:
            for group in args:
                for x in group if isinstance(group, list) else []:
                    if (isinstance(x, list) and isinstance(x[0], tuple)
                            and x[0][0] == "sym" and made.fullmatch(x[0][2])):
                        n += 1
    return n


def program_counts(path, statements, table):
    """The define forms of a library's program text that are not
    statements, after the 37 of the ground theory; the functions they
    define; and the attach forms."""
    stm = set(text(form) for form in statements)
    prog = fns = attach = 0
    for i, form in enumerate(forms(path, table)):
        if form[0] == b"attach":
            attach += 1
        elif i >= 37 and text(form) not in stm:
            prog += 1
            fns += len(form[1]) - 1
    return prog, fns, attach


def notes(prefixes):
    """For each kind of note, the number of the files that have one.
    PREFIXES is a list of pairs (PREFIX, TABLE): the notes of PREFIX are
    read with the packages of TABLE in force."""
    c = {}
    for prefix, table in prefixes:
        kinds = set(args[0][1].decode() for word, args in forms(prefix + ".notes", table)
                    if word == b"note")
        for k in kinds:
            c[k] = c.get(k, 0) + 1
    return c


def main(books):
    out = []
    lib = {}
    _, library, _ = describe("build/export/library", "library", out, lib)
    with_library = packages(PACKAGES)
    reader.forms(open("build/export/library.statements", "rb").read(), with_library)
    for form in forms("build/export/library.readback", with_library):
        if form[0] == b"complete":
            out.append("library read back: " + text(form).decode().strip())
    out.append("")
    totals, done, failed, in_force = {}, [], [], {}
    for name in books:
        prefix = "build/export/books/" + name
        if os.path.exists(prefix + ".statements"):
            ok, fs, in_force[name] = describe(prefix, name, out, totals, with_library)
            done.append((name, ok, fs))
        else:
            failed.append((name, cause(prefix + ".log")))
    out.append("")
    out.append("books: %d chosen, %d exported, %d read back and confirmed,"
               " %d not exported"
               % (len(books), len(done), sum(1 for _, ok, _ in done if ok),
                  len(failed)))
    out.append("statements of the books, each book with those of the books"
               " it includes: %d (%s)"
               % (totals.get("statements", 0),
                  ", ".join("%s %d" % (k, totals.get(k, 0)) for k in KINDS)))
    out.append("bytes of the books: statements %d, program %d, aids %d"
               % (totals.get("bytes", 0), totals.get("program", 0),
                  totals.get("aids", 0)))
    for name, why in failed:
        out.append("not exported: %s: %s" % (name, why))
    for name, ok, _ in done:
        if not ok:
            out.append("not confirmed: %s" % name)
    seen, c = distinct(fs for _, _, fs in done)
    out.append("distinct statements over all the books: %d (%s)"
               % (len(seen), ", ".join("%s %d" % (k, c.get(k, 0))
                                       for k in KINDS)))
    library_distinct, _ = distinct([library])
    out.append("names of functions and formulas of a constraint made by the"
               " exporter: library %d, books %d (distinct statements)"
               % (made_names(library_distinct.values()), made_names(seen.values())))
    aids, a = distinct(forms("build/export/books/%s.aids" % b, in_force[b])
                       for b, _, _ in done)
    declared = sum(1 for form in aids.values() if form[0] == b"measure"
                   and len(form[1]) == 4 and form[1][3] == ("str", b"declared"))
    out.append("distinct forms of the aids over all the books: %s; measures"
               " declared %d, default %d"
               % (", ".join("%s %d" % (k, v) for k, v in sorted(a.items())),
                  declared, a.get("measure", 0) - declared))
    prog, fns, attach = program_counts("build/export/library.program",
                                       library, with_library)
    out.append("program text of the library: %d definitions of %d functions"
               " in program mode, %d attach forms" % (prog, fns, attach))
    lib_notes = [args[0][1].decode()
                 for word, args in forms("build/export/library.notes", with_library)
                 if word == b"note"]
    for k in sorted(set(lib_notes)):
        out.append("notes of the library: %s: %d" % (k, lib_notes.count(k)))
    for k, v in sorted(notes([("build/export/books/" + b, in_force[b])
                              for b, _, _ in done]).items()):
        out.append("notes of the books: %s: in %d book%s"
                   % (k, v, "" if v == 1 else "s"))
    out.append("")
    out.append(costs("library", lib))
    out.append(costs("books", totals))
    print("\n".join(out))


if __name__ == "__main__":
    main(sys.argv[1:])
