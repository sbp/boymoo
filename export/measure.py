"""Counts and sizes of the files that export/run.sh writes, and a reading of
every one of them.

Usage, from the root of the repository:

    python3 export/measure.py [-j N] [-d DIR] [-r FILE] BOOK ...

It reads DIR/library.* and DIR/books/BOOK.* for each BOOK named, where DIR
is build/export unless -d names another, and prints a summary: for each
statements file, the number of statements of each kind and the size in
bytes of each file; whether the read-back check confirmed every form; for
each book that was not exported, the cause; and what writing every symbol
with its package costs.  checks/reader.py reads the files into their forms,
so that the counts do not depend on how a writer lays out its text; the
sizes are of the files as written, and of their canonical texts.

It reads every file there is of the library and of each book once, as
checks/reader.py -c reads a list of files: the library's statements,
program text, notes and read-back record after spec/ground.txt, and each
book's statements, program text, aids, notes and read-back record after
spec/ground.txt and the library's statements, the package statements of
each file in force in the files after it.  The counts are those of the
forms so read.  With -r it writes to FILE a line for each file, "ok FILE:
N forms" or "FAIL FILE: form N: REASON", as checks/reader.py -c writes;
a file that is refused counts as one with no forms.  It exits with status
1 if it refuses a file, and otherwise with status 0.  It reads the library
and the books in N processes at once, 1 unless -j gives N; what it writes
does not depend on N.
"""

import gzip
import hashlib
import multiprocessing
import os
import re
import sys

sys.path.insert(0, "checks")
import reader  # noqa: E402

KINDS = ["package", "hidden-package", "define", "verify-termination", "defstobj",
         "constrain", "choose", "theorem", "axiom", "reserve"]


def size(path):
    return os.path.getsize(path) if os.path.exists(path) else 0


GROUND = open("spec/ground.txt", "rb").read()
PACKAGES = reader.packages_of(GROUND)

# The packages in force after spec/ground.txt and the library's
# statements, which each process that reads a book is given.
WITH_LIBRARY = None


def packages(table):
    """A copy of a table of packages, which reading a text may extend."""
    return {name: list(entry) for name, entry in table.items()}


def read_files(prefix, kinds, table):
    """Reads the files PREFIX.KIND, for each of KINDS that exists, in order,
    with the packages of TABLE in force, which each file's package
    statements extend for the files after it.  Returns the lines that
    checks/reader.py -c writes for them, whether one was refused, and the
    forms of each, a list, empty for a file that is missing or refused."""
    lines, refused, read = [], False, {}
    for kind in kinds:
        path = prefix + "." + kind
        read[kind] = []
        if not os.path.exists(path):
            continue
        try:
            read[kind] = reader.forms(open(path, "rb").read(), table)
            lines.append("ok %s: %d forms" % (path, len(read[kind])))
        except reader.ReadError as e:
            lines.append("FAIL %s: %s" % (path, e))
            refused = True
    return lines, refused, read


def text(form):
    """The canonical text of a form."""
    return reader.canonical([form])


def digest(t):
    """A digest of the canonical text T of a form, by which forms are told
    apart without keeping their texts."""
    return hashlib.sha256(t).digest()


def symbol_costs(fs, statements, texts):
    """Of the bytes of the canonical text of the forms FS, whose texts are
    TEXTS: those of the package statements; of the other forms, the bytes
    of package names and their "::", and of these the bytes of ACL2:: and
    COMMON-LISP::; and the size of the canonical text compressed by
    gzip."""
    prefix = common = package_bytes = 0
    for (_, args), (kind, _), t in zip(fs, statements, texts):
        if kind in (b"package", b"hidden-package"):
            package_bytes += len(t)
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
    return prefix, common, package_bytes, len(gzip.compress(b"".join(texts), 9))


def counts(fs):
    c = dict.fromkeys(KINDS, 0)
    for word, _ in fs:
        kind = word.decode()
        if kind in c:
            c[kind] += 1
    return sum(c.values()), c


def readback(fs):
    """The forms (readback ...) and the number of (mismatch ...) forms of a
    read-back record whose forms are FS."""
    result = {}
    mismatches = 0
    for word, args in fs:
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


def describe(prefix, name, fs, statements, texts, rb_forms):
    """The line of the summary for the files PREFIX.*, whose statements are
    the forms FS, with the canonical texts TEXTS, and whose read-back
    record holds the forms RB_FORMS; whether the read-back check confirmed
    them; and their counts, which the totals add up."""
    st = prefix + ".statements"
    nstatements, c = counts(statements)
    rb, mismatches = readback(rb_forms)
    s_count, s_ok = rb.get("statements", (0, 0))
    p_count, p_ok = rb.get("program", (0, 0))
    confirmed = (bool(rb) and s_count == nstatements and s_ok == nstatements and
                 p_ok == p_count and mismatches == 0)
    pre, common, pk, gz = symbol_costs(fs, statements, texts)
    line = ("%s: %d statements (%s); bytes: statements %d, program %d,"
            " aids %d; read back: statements %d of %d, program %d of %d"
            " confirmed%s"
            % (name, nstatements,
               ", ".join("%s %d" % (k, c[k]) for k in KINDS),
               size(st), size(prefix + ".program"), size(prefix + ".aids"),
               s_ok, nstatements, p_ok, p_count,
               "" if confirmed else " (NOT CONFIRMED)"))
    part = dict(c)
    for k, v in [("statements", nstatements), ("bytes", sum(len(t) for t in texts)),
                 ("prefix", pre),
                 ("common", common), ("package-bytes", pk), ("gzip", gz),
                 ("written", size(st)),
                 ("program", size(prefix + ".program")),
                 ("aids", size(prefix + ".aids"))]:
        part[k] = v
    return line, confirmed, part


def add(totals, part):
    for k, v in part.items():
        totals[k] = totals.get(k, 0) + v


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


MADE = re.compile(rb"[^|]* (?:definition|choice|constraint [0-9]+)(?: [0-9]+)?")


def made_names(form):
    """Of the names of the functions and formulas of the form, if it is a
    constrain statement, the number that the exporter made
    (spec/formats.md has no other name for them)."""
    n = 0
    word, args = form
    if word == b"constrain" and len(args) == 2:
        for group in args:
            for x in group if isinstance(group, list) else []:
                if (isinstance(x, list) and isinstance(x[0], tuple)
                        and x[0][0] == "sym" and MADE.fullmatch(x[0][2])):
                    n += 1
    return n


def definition_names(forms):
    return {item[0] for word, args in forms if word == b"define" for item in args[1:]}


def program_counts(program, statements):
    """Count the library's program-only definitions and attachments."""
    known = definition_names(statements) | definition_names(reader.ground_records(reader.forms(GROUND)))
    prog = fns = attach = 0
    for form in program:
        kind, args = reader.semantic(form)
        if kind == b"attach":
            attach += 1
        elif kind == b"define":
            new = sum(item[0] not in known for item in args[1:])
            prog += bool(new)
            fns += new
    return prog, fns, attach


def library_part(d):
    """What the summary needs of the library in the directory D."""
    prefix = d + "/library"
    table = packages(PACKAGES)
    lines, refused, read = read_files(
        prefix, ["statements", "program", "notes", "readback"], table)
    library = read["statements"]
    statements = [reader.semantic(form, table) for form in library]
    texts = [text(form) for form in library]
    line, confirmed, part = describe(prefix, "library", library, statements, texts,
                                     read["readback"])
    complete = ["library read back: " + text(form).decode().strip()
                for form in read["readback"] if form[0] == b"complete"]
    seen = {}
    for form, t in zip(statements, texts):
        seen.setdefault(t, made_names(form))
    return {"lines": lines, "refused": refused, "line": line, "part": part,
            "complete": complete, "made": sum(seen.values()),
            "program": program_counts(read["program"], statements),
            "notes": [args[0][1].decode() for word, args in read["notes"]
                      if word == b"note"]}


def set_library(table):
    global WITH_LIBRARY
    WITH_LIBRARY = table


def book_part(task):
    """What the summary needs of one book: TASK is the directory and the
    book's name."""
    d, name = task
    prefix = d + "/books/" + name
    if not os.path.exists(prefix + ".statements"):
        return {"name": name, "cause": cause(prefix + ".log"), "lines": [],
                "refused": False}
    table = packages(WITH_LIBRARY)
    lines, refused, read = read_files(
        prefix, ["statements", "program", "aids", "notes", "readback"], table)
    fs = read["statements"]
    statements = [reader.semantic(form, table) for form in fs]
    texts = [text(form) for form in fs]
    line, confirmed, part = describe(prefix, name, fs, statements, texts,
                                     read["readback"])
    aids = []
    for form in read["aids"]:
        aids.append((digest(text(form)), form[0].decode(),
                     form[0] == b"measure" and len(form[1]) == 4
                     and form[1][3] == ("str", b"declared")))
    return {"name": name, "cause": None, "lines": lines, "refused": refused,
            "line": line, "confirmed": confirmed, "part": part,
            "statements": [(digest(t), form[0].decode(), made_names(form))
                           for form, t in zip(statements, texts)
                           if form[0].decode() in KINDS],
            "aids": aids,
            "notes": sorted(set(args[0][1].decode() for word, args in read["notes"]
                                if word == b"note"))}


def main(argv):
    jobs, d, readings, books, i = 1, "build/export", None, [], 0
    while i < len(argv):
        if argv[i] in ("-j", "-d", "-r") and i + 1 < len(argv):
            if argv[i] == "-j":
                jobs = max(1, int(argv[i + 1]))
            elif argv[i] == "-d":
                d = argv[i + 1].rstrip("/")
            else:
                readings = argv[i + 1]
            i += 2
        else:
            books.append(argv[i])
            i += 1

    with_library = packages(PACKAGES)
    try:
        reader.forms(open(d + "/library.statements", "rb").read(), with_library)
    except reader.ReadError:
        pass
    tasks = [(d, name) for name in books]
    if jobs == 1:
        set_library(with_library)
        lib = library_part(d)
        parts = [book_part(task) for task in tasks]
    else:
        pool = multiprocessing.get_context("spawn").Pool(
            jobs, initializer=set_library, initargs=(with_library,))
        pending = pool.apply_async(library_part, (d,))
        parts = pool.map(book_part, tasks, chunksize=1)
        lib = pending.get()
        pool.close()
        pool.join()

    out = [lib["line"]]
    lib_totals = {}
    add(lib_totals, lib["part"])
    out.extend(lib["complete"])
    out.append("")
    totals, done, failed = {}, [], []
    for p in parts:
        if p["cause"] is None:
            out.append(p["line"])
            add(totals, p["part"])
            done.append(p)
        else:
            failed.append((p["name"], p["cause"]))
    out.append("")
    out.append("books: %d chosen, %d exported, %d read back and confirmed,"
               " %d not exported"
               % (len(books), len(done), sum(1 for p in done if p["confirmed"]),
                  len(failed)))
    out.append("statements of the books, each book with those of the books"
               " it includes: %d (%s)"
               % (totals.get("statements", 0),
                  ", ".join("%s %d" % (k, totals.get(k, 0)) for k in KINDS)))
    out.append("bytes of the books as written: statements %d, program %d,"
               " aids %d"
               % (totals.get("written", 0), totals.get("program", 0),
                  totals.get("aids", 0)))
    for name, why in failed:
        out.append("not exported: %s: %s" % (name, why))
    for p in done:
        if not p["confirmed"]:
            out.append("not confirmed: %s" % p["name"])

    # The distinct statements over all the books, each counted once, by
    # its canonical text.
    seen, c = {}, {}
    for p in done:
        for key, word, made in p["statements"]:
            if key not in seen:
                seen[key] = made
                c[word] = c.get(word, 0) + 1
    out.append("distinct statements over all the books: %d (%s)"
               % (len(seen), ", ".join("%s %d" % (k, c.get(k, 0))
                                       for k in KINDS)))
    out.append("names of functions and formulas of a constraint made by the"
               " exporter: library %d, books %d (distinct statements)"
               % (lib["made"], sum(seen.values())))
    aids, a = {}, {}
    for p in done:
        for key, word, declared in p["aids"]:
            if key not in aids:
                aids[key] = declared
                a[word] = a.get(word, 0) + 1
    declared = sum(1 for v in aids.values() if v)
    out.append("distinct forms of the aids over all the books: %s; measures"
               " declared %d, default %d"
               % (", ".join("%s %d" % (k, v) for k, v in sorted(a.items())),
                  declared, a.get("measure", 0) - declared))
    prog, fns, attach = lib["program"]
    out.append("program text of the library: %d definitions of %d functions"
               " in program mode, %d attach forms" % (prog, fns, attach))
    for k in sorted(set(lib["notes"])):
        out.append("notes of the library: %s: %d" % (k, lib["notes"].count(k)))
    note_books = {}
    for p in done:
        for k in p["notes"]:
            note_books[k] = note_books.get(k, 0) + 1
    for k, v in sorted(note_books.items()):
        out.append("notes of the books: %s: in %d book%s"
                   % (k, v, "" if v == 1 else "s"))
    out.append("")
    out.append(costs("library", lib_totals))
    out.append(costs("books", totals))
    print("\n".join(out))

    lines = list(lib["lines"])
    for p in parts:
        lines.extend(p["lines"])
    if readings is not None:
        with open(readings, "w") as f:
            f.write("".join(line + "\n" for line in lines))
    return 1 if lib["refused"] or any(p["refused"] for p in parts) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
