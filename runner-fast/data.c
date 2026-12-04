/* Symbols, packages, strings, and the text of data (spec/formats.md):
   whitespace and comments, the scanner that finds where a form ends, the
   reader, which accepts a datum only in its text, and the printer, which
   writes the canonical text of a datum.  None of them, nor equal(), uses
   the C stack in proportion to the depth of a datum: each keeps its own
   stack, or only a count.

   Whitespace is a run of spaces, line feeds and comments; a comment runs
   from ';' to the next line feed or to the end of the text.  Inside a
   datum, whitespace stands where its canonical text has a single space,
   and nowhere else.  Outside strings, names between bars and characters,
   every byte is a line feed or from 32 to 126; inside them every byte
   from 0 to 255 stands for itself, but for the escapes \" and \\ in a
   string and \| and \\ between bars.

   A symbol is an entry of a table that is never collected.  A hash
   table maps a package and a name to the symbol that the name gives in
   that package: the package's own symbol of that name, or the symbol it
   imports.  This is exactly intern-in-package-of-symbol; reading the
   text PKG::NAME also requires that the symbol found belongs to PKG,
   which is the rule of existence (spec/language.md, section 2).  A bare
   symbol, a name written without its package, is the symbol that its
   name gives in the current package, which the reader holds and the
   statement (in-package NAME) sets; a text in which no package is
   current has no bare symbol. */

#include <string.h>
#include "run.h"

Sym *syms;
size_t nsyms;
static size_t syms_cap;
Pkg *pkgs;
static size_t npkgs, pkgs_cap;
V S_QUOTE = NOV, S_LAMBDA = NOV, S_IF = NOV, S_LIST = NOV, S_MV = NOV,
  S_RETURN_LAST = NOV, S_MBE1_RAW = NOV;
V S_LET = NOV, S_MV_LET = NOV, S_STATE = NOV, S_DECLARE = NOV,
  S_IGNORE = NOV, S_IGNORABLE = NOV;

typedef struct { long pkg, sym; } Ent;   /* sym < 0: empty */
static Ent *tab;
static size_t tab_cap, tab_n;

static void *grow(void *p, size_t *cap, size_t size, size_t want)
{
    size_t c = *cap ? *cap : 64;
    while (c < want) {
        if (c > ((size_t)-1 / size) / 2)
            stop(S_MEMORY, "memory exhausted: a table is too large", NOV);
        c *= 2;
    }
    if (c != *cap) {
        p = xalloc(p, *cap * size, c * size);
        *cap = c;
    }
    return p;
}

static unsigned long hash(long pkg, const unsigned char *s, size_t n)
{
    unsigned long h = 2166136261UL ^ (unsigned long)pkg;
    while (n-- > 0)
        h = ((h ^ *s++) * 16777619UL) & 0xFFFFFFFFUL;
    return h;
}

static size_t slot(long pkg, const unsigned char *s, size_t n)
{
    size_t i = hash(pkg, s, n) & (tab_cap - 1);
    Sym *y;
    while (tab[i].sym >= 0) {
        y = &syms[tab[i].sym];
        if (tab[i].pkg == pkg && y->len == n && memcmp(y->name, s, n) == 0)
            break;
        i = (i + 1) & (tab_cap - 1);
    }
    return i;
}

static void tab_insert(long pkg, long sym)
{
    size_t i, old = tab_cap;
    Ent *t = tab;
    if (2 * (tab_n + 1) > tab_cap) {
        tab_cap = old ? 2 * old : 4096;
        tab = xalloc(NULL, 0, tab_cap * sizeof(Ent));
        for (i = 0; i < tab_cap; i++)
            tab[i].sym = -1;
        for (i = 0; i < old; i++)
            if (t[i].sym >= 0)
                tab[slot(t[i].pkg, syms[t[i].sym].name, syms[t[i].sym].len)] = t[i];
        xalloc(t, old * sizeof(Ent), 0);
    }
    i = slot(pkg, syms[sym].name, syms[sym].len);
    tab[i].pkg = pkg;
    tab[i].sym = sym;
    tab_n++;
}

static int is(const unsigned char *s, size_t n, const char *z)
{
    return strlen(z) == n && memcmp(s, z, n) == 0;
}

static V sym_new(long pkg, const unsigned char *s, size_t n)
{
    Sym *y;
    int i;
    const Pkg *k = &pkgs[pkg];
    V v = MKSYM(nsyms);
    if (nsyms >= 0x1FFFFFFEUL)
        stop(S_MEMORY, "memory exhausted: too many symbols", NOV);
    syms = grow(syms, &syms_cap, sizeof(Sym), nsyms + 1);
    y = &syms[nsyms];
    y->name = xalloc(NULL, 0, n + 1);
    memcpy(y->name, s, n);
    y->len = n;
    y->pkg = (int)pkg;
    y->prim = -1;
    y->startup = 0;
    y->fn = -1;
    for (i = 0; i < NPRIMS; i++)
        if (is(k->name, k->len, prim_pkg[i]) && is(s, n, prim_name[i]))
            y->prim = i;
    if (is(k->name, k->len, "COMMON-LISP")) {
        if (is(s, n, "QUOTE")) S_QUOTE = v;
        if (is(s, n, "LAMBDA")) S_LAMBDA = v;
        if (is(s, n, "IF")) S_IF = v;
        if (is(s, n, "LIST")) S_LIST = v;
        if (is(s, n, "LET")) S_LET = v;
        if (is(s, n, "DECLARE")) S_DECLARE = v;
        if (is(s, n, "IGNORE")) S_IGNORE = v;
        if (is(s, n, "IGNORABLE")) S_IGNORABLE = v;
    } else if (is(k->name, k->len, "ACL2")) {
        if (is(s, n, "MV")) S_MV = v;
        if (is(s, n, "MV-LET")) S_MV_LET = v;
        if (is(s, n, "STATE")) S_STATE = v;
        if (is(s, n, "RETURN-LAST")) S_RETURN_LAST = v;
        if (is(s, n, "MBE1-RAW")) S_MBE1_RAW = v;
    }
    tab_insert(pkg, (long)nsyms);
    nsyms++;
    return v;
}

static long last_pkg = -1;

long pkg_find(const unsigned char *name, size_t len)
{
    size_t i;
    if (last_pkg >= 0 && pkgs[last_pkg].len == len && memcmp(pkgs[last_pkg].name, name, len) == 0)
        return last_pkg;
    for (i = 0; i < npkgs; i++)
        if (pkgs[i].len == len && memcmp(pkgs[i].name, name, len) == 0)
            return last_pkg = (long)i;
    return -1;
}

static long pkg_add(const unsigned char *name, size_t len)
{
    Pkg *k;
    pkgs = grow(pkgs, &pkgs_cap, sizeof(Pkg), npkgs + 1);
    k = &pkgs[npkgs];
    k->name = xalloc(NULL, 0, len + 1);
    memcpy(k->name, name, len);
    k->len = len;
    k->declared = k->hidden = k->startup = 0;
    k->imports = 0;
    return (long)npkgs++;
}

/* The bytes at which form_end (1) and skip_datum (2) must stop and look:
   all others they pass over. */
static unsigned char look[256];

static void look_init(void)
{
    const char *s;
    int c;
    for (c = 0; c < 256; c++)
        look[c] = c != '\n' && (c < 32 || c > 126);
    for (s = "\n()\"|;#"; *s != '\0'; s++)
        look[(unsigned char)*s] |= 1;
    for (s = "\"|() \n;#"; *s != '\0'; s++)
        look[(unsigned char)*s] |= 2;
}

#define SPACE(c) ((c) == ' ' || (c) == '\n' || (c) == ';')

/* COMMON-LISP::NIL and COMMON-LISP::T exist from the start, so that the
   ground theory's first line, which declares COMMON-LISP with the
   imports NIL, can be read. */
void data_init(void)
{
    look_init();
    pkg_add((const unsigned char *)"COMMON-LISP", 11);
    pkg_add((const unsigned char *)"ACL2", 4);
    pkg_add((const unsigned char *)"KEYWORD", 7);
    sym_new(0, (const unsigned char *)"NIL", 3);
    sym_new(0, (const unsigned char *)"T", 1);
}

/* The symbol that NAME gives in the package PKG. */
V intern_in(int pkg, const unsigned char *name, size_t len)
{
    size_t i = slot(pkg, name, len);
    return tab[i].sym >= 0 ? MKSYM(tab[i].sym) : sym_new(pkg, name, len);
}

static const char hidden_symbol[] = "not in the format: a symbol of a hidden package";

/* The symbol written PKG::NAME, which must exist. */
static V intern_text(const unsigned char *p, size_t pl, const unsigned char *s, size_t n)
{
    long k = pkg_find(p, pl);
    size_t i;
    if (k < 0)
        stop(S_INPUT, "not in the format: a symbol of a package that is not declared", NOV);
    if (pkgs[k].hidden)
        stop(S_INPUT, hidden_symbol, NOV);
    i = slot(k, s, n);
    if (tab[i].sym >= 0) {
        if (syms[tab[i].sym].pkg != k)
            stop(S_INPUT, "not in the format: a symbol that does not exist, since its package imports one of that name", NOV);
        return MKSYM(tab[i].sym);
    }
    if (!pkgs[k].declared)
        stop(S_INPUT, "not in the format: a symbol of a package that is not declared", NOV);
    return sym_new(k, s, n);
}

/* The current package: the package whose symbols a bare symbol names,
   or -1 when there is none.  It is state of the reader, which each text
   begins with none and the statement (in-package NAME) sets for the
   forms after it; the definition events of program text, which are read when
   first called, are read with the current package in force where each
   stands (eval.c). */
static long cur_pkg = -1;

long current_package(void)
{
    return cur_pkg;
}

void set_current_package(long pkg)
{
    cur_pkg = pkg;
}

int current_package_has_symbol(const unsigned char *name, size_t len,
                               const char *package, size_t package_len)
{
    long home, sym;
    if (cur_pkg < 0)
        return 0;
    home = pkg_find((const unsigned char *)package, package_len);
    if (cur_pkg == home)
        return 1;
    sym = tab[slot(cur_pkg, name, len)].sym;
    return sym >= 0 && syms[sym].pkg == home;
}

static unsigned char *buf1, *buf2;   /* names being read */
static size_t cap1, cap2;

static size_t strbytes(V v, unsigned char **b, size_t *cap);

/* The statement (in-package NAME), whose datum is on the stack: NAME
   must be a string that names a package that is declared and not
   hidden, which becomes the current package. */
void in_package(void)
{
    V name = stk[--sp];
    size_t n;
    long k;
    if (!IS_STRING(name))
        stop(S_INPUT, "not in the format: an in-package statement whose datum is not a string:", name);
    n = strbytes(name, &buf1, &cap1);
    k = pkg_find(buf1, n);
    if (k < 0 || !pkgs[k].declared)
        stop(S_INPUT, "an in-package statement that names a package that is not declared:", name);
    if (pkgs[k].hidden)
        stop(S_INPUT, "an in-package statement that names a hidden package:", name);
    cur_pkg = k;
}

/* The bare symbol NAME: the symbol that the current package imports
   with that name, if it imports one, and otherwise its own symbol of
   that name, which then follows the rule of existence as if it were
   written with its package. */
static V intern_bare(const unsigned char *s, size_t n)
{
    size_t i;
    if (cur_pkg < 0)
        stop(S_INPUT, "not in the format: a symbol written without its package, where no package is current", NOV);
    i = slot(cur_pkg, s, n);
    if (tab[i].sym >= 0) {
        if (pkgs[syms[tab[i].sym].pkg].hidden)
            stop(S_INPUT, hidden_symbol, NOV);
        return MKSYM(tab[i].sym);
    }
    if (!pkgs[cur_pkg].declared)
        stop(S_INPUT, "not in the format: a symbol of a package that is not declared", NOV);
    return sym_new(cur_pkg, s, n);
}

static size_t strbytes(V v, unsigned char **b, size_t *cap)
{
    size_t i, n = STRLEN(v);
    *b = grow(*b, cap, 1, n + 1);
    for (i = 0; i < n; i++)
        (*b)[i] = (unsigned char)STRBYTE(v, i);
    return n;
}

/* Declares a package; its name and its list of imports are on the stack. */
void declare_package(int hidden, int startup)
{
    V name = stk[sp - 2], imps = stk[sp - 1], x;
    size_t n, i;
    long k;
    if (!IS_STRING(name) || STRLEN(name) == 0)
        stop(S_INPUT, "a package's name must be a string that is not empty", name);
    n = strbytes(name, &buf1, &cap1);
    k = pkg_find(buf1, n);
    if (k >= 0 && pkgs[k].declared) {
        if (!startup && pkgs[k].startup)
            stop(S_INPUT, "an event redeclares an initial package:", name);
        if (!equal(consts[pkgs[k].imports], imps))
            stop(S_INPUT, "a package declared again with other imports:", name);
        if (!hidden)
            pkgs[k].hidden = 0;
        sp -= 2;
        return;
    }
    if (k < 0)
        k = pkg_add(buf1, n);
    for (x = imps; IS_CONS(x); x = CDR(x)) {
        const Sym *y;
        if (!IS_SYM(CAR(x)))
            stop(S_INPUT, "a package's imports must be symbols:", name);
        y = &syms[SYMIDX(CAR(x))];
        if (is(y->name, y->len, "ACL2-PKG-WITNESS"))
            stop(S_INPUT, "a package may not import a symbol named ACL2-PKG-WITNESS:", name);
        i = slot(k, y->name, y->len);
        if (tab[i].sym >= 0)
            stop(S_INPUT, "a package imports two symbols of one name:", name);
        tab_insert(k, (long)SYMIDX(CAR(x)));
    }
    if (x != NIL)
        stop(S_INPUT, "a package's imports must be a true list:", name);
    pkgs[k].declared = 1;
    pkgs[k].hidden = hidden;
    pkgs[k].startup = startup;
    if (hidden)
        look[':'] |= 1;
    pkgs[k].imports = add_const(imps);
    sp -= 2;
}

V mkstring(const unsigned char *s, size_t len)
{
    size_t i, nw = 1 + (len + 3) / 4;
    V v;
    need(0, nw + 1);
    v = mkbox(B_STRING, nw);
    for (i = 1; i <= nw; i++)
        BOX(v)[i] = 0;
    BOX(v)[1] = (V)len;
    for (i = 0; i < len; i++)
        BOX(v)[2 + i / 4] |= (V)((unsigned long)s[i] << (8 * (i % 4)));
    return v;
}

/* Whitespace.  skip_space returns the first byte at or after P that is
   not whitespace, adding to *LINES (if LINES is not NULL) the line feeds
   it passes.  It stops at a byte that may stand in no text (one other
   than the line feed and 32 to 126), inside a comment or not, so that
   the caller rejects it. */
const unsigned char *skip_space(const unsigned char *p, const unsigned char *e, long *lines)
{
    while (p < e) {
        if (*p == ' ')
            p++;
        else if (*p == '\n') {
            p++;
            if (lines != NULL)
                ++*lines;
        } else if (*p == ';') {
            for (p++; p < e && *p != '\n'; p++)
                if (*p < 32 || *p > 126)
                    return p;
        } else
            break;
    }
    return p;
}

static void bad(const char *what)
{
    stop(S_INPUT, what, NOV);
}

static const char bad_escape[] =
    "not in the format: a '\\' in a string or a name between bars that escapes neither its closing byte nor '\\'";
static const char bad_char[] =
    "not in the format: a character followed by a byte that does not end it";

/* The line feeds from P up to E. */
static long feeds(const unsigned char *p, const unsigned char *e)
{
    long n = 0;
    while ((p = memchr(p, '\n', (size_t)(e - p))) != NULL) {
        n++;
        p++;
    }
    return n;
}

/* The place of the byte D that closes the string or the name between
   bars whose characters begin at P, before E; NULL if there is none.  A
   '\\' takes the byte after it, which, if CHECK, must be D or '\\'.  It
   adds to *LINES, if LINES is not NULL, the line feeds it passes.  It
   finds each byte it looks for with memchr, since most of the bytes of
   ACL2's library are in strings. */
static const unsigned char *closing(const unsigned char *p, const unsigned char *e, unsigned d,
                                    int check, long *lines)
{
    const unsigned char *q, *b;
    for (;;) {
        q = memchr(p, (int)d, (size_t)(e - p));
        if (q == NULL)
            return NULL;
        b = memchr(p, '\\', (size_t)(q - p));
        if (b == NULL) {
            if (lines != NULL)
                *lines += feeds(p, q);
            return q;
        }
        if (lines != NULL)
            *lines += feeds(p, b + 1);
        if (e - b < 2)
            return NULL;
        if (check && b[1] != d && b[1] != '\\')
            bad(bad_escape);
        p = b + 2;
    }
}

static int plain(int c);

/* Checks the package prefix finishing at COLON. The form scanner passes
   over strings, comments and character literals before it sees '::'. */
static void check_readable_symbol(const unsigned char *start, const unsigned char *colon,
                                  const unsigned char *bar_start, const unsigned char *bar_end)
{
    const unsigned char *name = colon;
    size_t len;
    long k;
    if (bar_end != NULL && bar_end + 1 == colon) {
        const unsigned char *p;
        buf1 = grow(buf1, &cap1, 1, (size_t)(bar_end - bar_start));
        for (p = bar_start + 1, len = 0; p < bar_end; p++) {
            if (*p == '\\')
                p++;
            buf1[len++] = *p;
        }
        name = buf1;
    } else {
        while (name > start && plain(name[-1]))
            name--;
        len = (size_t)(colon - name);
    }
    k = pkg_find(name, len);
    if (k >= 0 && pkgs[k].hidden)
        bad(hidden_symbol);
}

/* The place after the form that begins with the '(' at P and ends where
   that parenthesis closes; NULL if the text ends first.  It adds the
   line feeds of the form to *LINES.  On the way it rejects every byte
   outside strings, names between bars and characters that may not stand
   there, a '\' in a string or a name between bars that does not escape
   its closing byte or '\', a '#' that begins neither a character nor a
   complex rational, and a character whose next byte does not end it.
   So it divides the text into strings, names between bars, characters,
   comments and parentheses exactly as the reader does, and a form that
   the reader later rejects cannot hide the forms after it.  The byte at
   E must be one that may stand in no text, such as 0, put there by the
   caller, so that the scan needs no other test for the end. */
const unsigned char *form_end(const unsigned char *p, const unsigned char *e, long *lines)
{
    const unsigned char *start = p, *bar_start = NULL, *bar_end = NULL;
    size_t depth = 0;
    unsigned c;
    for (; p < e; p++) {
        while (!(look[*p] & 1))
            p++;
        if (p == e)
            break;
        c = *p;
        if (c == '\n') {
            ++*lines;
            continue;
        }
        if (c < 32 || c > 126)
            bad("not in the format: a byte that is neither a line feed nor from 32 to 126");
        if (c == '(')
            depth++;
        else if (c == ')') {
            if (--depth == 0)
                return p + 1;
        } else if (c == '"' || c == '|') {
            const unsigned char *open = p;
            p = closing(p + 1, e, c, 1, lines);
            if (p == NULL)
                return NULL;
            if (c == '|') {
                bar_start = open;
                bar_end = p;
            }
        } else if (c == ':' && e - p >= 2 && p[1] == ':') {
            check_readable_symbol(start, p, bar_start, bar_end);
            p++;
        } else if (c == ';') {
            for (p++; p < e && *p != '\n'; p++)
                if (*p < 32 || *p > 126)
                    bad("not in the format: a byte that is neither a line feed nor from 32 to 126");
            p--;
        } else if (c == '#') {
            if (e - p >= 3 && p[1] == '\\') {
                if (p[2] == '\n')
                    ++*lines;
                if (e - p > 3 && !SPACE(p[3]) && p[3] != ')')
                    bad(bad_char);
                p += 2;
            } else if (e - p >= 3 && p[1] == 'C' && p[2] == '(')
                p++;
            else
                bad("not in the format: a '#' that begins neither a character nor a complex rational");
        }
    }
    return NULL;
}

/* The reader.  It reads the text between rp and rend, and pushes each
   datum it reads on the stack. */

static const unsigned char *rp, *rend;
#define AT(k) ((rend - rp) > (k) ? rp[k] : 0)

static int plain(int c)
{
    return (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
           (c != 0 && strchr("-+*/<=>!?$%&_^~.@", c) != NULL);
}

/* The characters of a string or of a name between bars, up to DELIM:
   each byte stands for itself, but '\' and the byte after it stand for
   that byte, which must be DELIM or '\'.  Returns their number, and puts
   them in *B unless B is NULL. */
static size_t escaped(int delim, unsigned char **b, size_t *cap)
{
    size_t n = 0;
    int c;
    rp++;
    for (;;) {
        if (rp >= rend)
            bad("not in the format: a string or a name between bars with no end");
        c = *rp++;
        if (c == delim)
            break;
        if (c == '\\') {
            if (rp >= rend || (*rp != delim && *rp != '\\'))
                bad(bad_escape);
            c = *rp++;
        }
        if (b != NULL) {
            *b = grow(*b, cap, 1, n + 1);
            (*b)[n] = (unsigned char)c;
        }
        n++;
    }
    return n;
}

/* One part of a symbol: a run of plain characters, or a name between
   bars that cannot be written as such a run. */
static size_t part(const unsigned char **s, unsigned char **b, size_t *cap)
{
    size_t i, n;
    if (AT(0) == '|') {
        n = escaped('|', b, cap);
        for (i = 0; i < n && plain((*b)[i]); i++)
            ;
        if (n > 0 && i == n)
            bad("not in the format: a part of a symbol between bars that needs none");
        *s = *b;
        return n;
    }
    *s = rp;
    while (plain(AT(0)))
        rp++;
    if (rp == *s)
        bad("not in the format: a part of a symbol is missing");
    return (size_t)(rp - *s);
}

/* Whether a run of plain characters that is not a number in its one
   text may not be the name of a bare symbol: if it holds a digit and
   begins with a digit, '+', '-', '.', '^' or '_', or if it is made only of
   dots.  Such a run is a number of another text, or a token that the
   Common Lisp standard (section 2.3.1.1) calls a potential number, or the
   dot, in the reader of ACL2, which reads ACL2 Core text as the same data
   only without them.  A symbol of such a name is written with its
   package. */
static int number_like(const unsigned char *s, size_t n)
{
    size_t i;
    int digit = 0, dots = 1;
    for (i = 0; i < n; i++) {
        if (s[i] >= '0' && s[i] <= '9')
            digit = 1;
        if (s[i] != '.')
            dots = 0;
    }
    return dots || (digit && strchr("0123456789+-.^_", s[0]) != NULL);
}

static void read_number(void)
{
    const unsigned char *s = rp;
    V v;
    while (plain(AT(0)))
        rp++;
    v = num_read(s, rp);
    if (v == NOV)
        bad("not in the format: a number that is not in its one text");
    push(v);
}

static void read_atom(void)
{
    const unsigned char *p, *q;
    size_t n, pl;
    int c = AT(0);
    V v;
    if (c == '"') {
        /* The text of a string is read twice: once to check it and count
           its characters, and once to put them into the string made in the
           heap, so that a long string is held in no other copy. */
        const unsigned char *start = rp;
        size_t i, nw;
        n = escaped('"', NULL, NULL);
        rp = start + 1;
        nw = 1 + (n + 3) / 4;
        need(0, nw + 1);
        v = mkbox(B_STRING, nw);
        for (i = 1; i <= nw; i++)
            BOX(v)[i] = 0;
        BOX(v)[1] = (V)n;
        for (i = 0; i < n; i++) {
            if (*rp == '\\')
                rp++;
            BOX(v)[2 + i / 4] |= (V)((unsigned long)*rp++ << (8 * (i % 4)));
        }
        rp++;
        push(v);
    } else if (c == '#' && AT(1) == '\\') {
        /* A character: its one byte, which must be followed by the end
           of the text, whitespace or ')'. */
        if (rend - rp < 3)
            bad("not in the format: a character with no byte");
        v = MKCHAR(rp[2]);
        rp += 3;
        if (rp < rend && !SPACE(*rp) && *rp != ')')
            bad(bad_char);
        push(v);
    } else if (c == '#' && AT(1) == 'C' && AT(2) == '(') {
        rp += 3;
        read_number();
        if (AT(0) != ' ')
            bad("not in the format: a complex rational");
        rp++;
        read_number();
        if (AT(0) != ')' || stk[sp - 1] == MKFIX(0))
            bad("not in the format: a complex rational");
        rp++;
        v = num_complex(stk[sp - 2], stk[sp - 1]);
        sp -= 2;
        push(v);
    } else if (c == '|' || plain(c)) {
        /* A part: the package name of a symbol if '::' follows it.
           Otherwise a part between bars is the name of a bare symbol; and
           a run of plain characters that is the text of an integer or a
           fraction is that number, one that looks like a number or is
           made only of dots is an error, and any other is the name of a
           bare symbol. */
        pl = part(&p, &buf1, &cap1);
        if (AT(0) == ':' && AT(1) == ':') {
            rp += 2;
            n = part(&q, &buf2, &cap2);
            push(intern_text(p, pl, q, n));
        } else if (c == '|')
            push(intern_bare(p, pl));
        else if ((v = num_read(p, rp)) != NOV)
            push(v);
        else if (number_like(p, pl))
            bad("not in the format: a run of plain characters that looks like a number, or is made only of dots, and is neither a number in its one text nor a symbol");
        else
            push(intern_bare(p, pl));
    } else
        bad("not in the format: a datum was expected");
}

static size_t *lists;   /* the number of elements read of each open list */
static size_t lists_cap;

static void build_list(size_t n, int dotted)
{
    V tail;
    need(n, 0);
    tail = dotted ? stk[--sp] : NIL;
    while (n-- > 0)
        tail = mkcons(stk[--sp], tail);
    push(tail);
}

/* Reads one datum, which begins at P and ends at or before E; pushes it,
   and returns the place after it.  Between the elements of a list, and
   on either side of the '.' of a dotted list, stands whitespace; none
   stands after '(' or before ')'.  A '.' alone is the dot of a dotted
   list when whitespace stands on both sides of it after an element;
   anywhere else it is a run made only of dots, which read_atom
   rejects. */
const unsigned char *read_datum(const unsigned char *p, const unsigned char *e)
{
    size_t depth = 0;
    rp = p;
    rend = e;
    for (;;) {
        if (AT(0) == '(') {
            rp++;
            if (SPACE(AT(0)))
                bad("not in the format: whitespace after '('");
            lists = grow(lists, &lists_cap, sizeof(size_t), depth + 1);
            lists[depth++] = 0;
            continue;
        }
        read_atom();
        for (;;) {
            if (depth == 0)
                return rp;
            lists[depth - 1]++;
            if (AT(0) == ')') {
                rp++;
                build_list(lists[--depth], 0);
                continue;
            }
            if (!SPACE(AT(0)))
                bad("not in the format: whitespace or ')' was expected");
            rp = skip_space(rp, rend, NULL);
            if (AT(0) == ')')
                bad("not in the format: whitespace before ')'");
            if (AT(0) != '.' || !SPACE(AT(1)))
                break;
            rp = skip_space(rp + 1, rend, NULL);
            if (AT(0) == '(')
                bad("not in the format: a list after ' . '");
            read_atom();
            if (stk[sp - 1] == NIL || AT(0) != ')')
                bad("not in the format: what follows ' . '");
            rp++;
            build_list(lists[--depth], 1);
        }
    }
}

/* The place after the datum that begins at P, found without reading it,
   in a text that form_end has passed; NULL if the text ends first.  A
   '\' in a string or between bars, and '#\', take the byte after them
   as a character. */
const unsigned char *skip_datum(const unsigned char *p, const unsigned char *e)
{
    size_t depth = 0;
    unsigned char c;
    for (; p < e; p++) {
        while (!(look[*p] & 2) && ++p < e)
            ;
        if (p == e)
            break;
        c = *p;
        if (c == '"' || c == '|') {
            p = closing(p + 1, e, c, 0, NULL);
            if (p == NULL)
                return NULL;
        } else if (c == '#') {
            if (e - p >= 3 && p[1] == '\\')
                p += 2;
        } else if (c == '(')
            depth++;
        else if (c == ')') {
            if (depth == 0)
                return p;
            if (--depth == 0)
                return p + 1;
        } else if (SPACE(c) && depth == 0)
            return p;
        else if (c == ';') {
            for (p++; p < e && *p != '\n'; p++)
                ;
            if (p == e)
                return NULL;
        }
    }
    return depth > 0 ? NULL : p;
}

/* equal, with a stack of the pairs still to compare. */

static V *pairs;
static size_t npairs, pairs_cap;

static int same_string(V a, V b)
{
    size_t i;
    if (BOX(a)[0] != BOX(b)[0])
        return 0;
    for (i = 1; i <= BSIZE(a); i++)
        if (BOX(a)[i] != BOX(b)[i])
            return 0;
    return 1;
}

int equal(V a, V b)
{
    size_t base = npairs;
    for (;;) {
        if (a != b) {
            if (IS_CONS(a) && IS_CONS(b)) {
                /* For the fast runner: a part that is the same object
                   needs no comparison and no entry on the stack. */
                if (CAR(a) == CAR(b)) {
                    a = CDR(a);
                    b = CDR(b);
                    continue;
                }
                if (CDR(a) == CDR(b)) {
                    a = CAR(a);
                    b = CAR(b);
                    continue;
                }
                if (npairs + 2 > pairs_cap)
                    pairs = grow(pairs, &pairs_cap, sizeof(V), npairs + 2);
                pairs[npairs++] = CDR(a);
                pairs[npairs++] = CDR(b);
                a = CAR(a);
                b = CAR(b);
                continue;
            }
            if (!IS_BOX(a) || !IS_BOX(b) ||
                !(IS_STRING(a) ? IS_STRING(b) && same_string(a, b) : big_equal(a, b))) {
                npairs = base;
                return 0;
            }
        }
        if (npairs == base)
            return 1;
        npairs -= 2;
        a = pairs[npairs];
        b = pairs[npairs + 1];
    }
}

/* The printer, which appends to out. */

char *out;
size_t out_len;
static size_t out_cap;

void out_put(const char *s, size_t n)
{
    out = grow(out, &out_cap, 1, out_len + n + 1);
    memcpy(out + out_len, s, n);
    out_len += n;
}

/* A character of a string or of a name between bars, which DELIM
   closes: itself, but DELIM and '\' after a '\'. */
static void put_char(unsigned c, int delim)
{
    char b[2];
    b[0] = '\\';
    b[1] = (char)c;
    if ((int)c == delim || c == '\\')
        out_put(b, 2);
    else
        out_put(b + 1, 1);
}

static void put_part(const unsigned char *s, size_t n)
{
    size_t i;
    for (i = 0; i < n && plain(s[i]); i++)
        ;
    if (n > 0 && i == n) {
        out_put((const char *)s, n);
        return;
    }
    out_put("|", 1);
    for (i = 0; i < n; i++)
        put_char(s[i], '|');
    out_put("|", 1);
}

static void print_atom(V v)
{
    char b[4];
    size_t i;
    if (IS_SYM(v)) {
        const Sym *y = &syms[SYMIDX(v)];
        put_part(pkgs[y->pkg].name, pkgs[y->pkg].len);
        out_put("::", 2);
        put_part(y->name, y->len);
    } else if (IS_CHAR(v)) {
        b[0] = '#';
        b[1] = '\\';
        b[2] = (char)CHARCODE(v);
        out_put(b, 3);
    } else if (IS_STRING(v)) {
        out_put("\"", 1);
        for (i = 0; i < STRLEN(v); i++)
            put_char(STRBYTE(v, i), '"');
        out_put("\"", 1);
    } else
        num_print(v);
}

static V *todo;   /* pairs of a step and a datum: 0 print it, 1 print the
                     rest of a list, 2 close a dotted list */
static size_t ntodo, todo_cap;

static void later(V step, V v)
{
    todo = grow(todo, &todo_cap, sizeof(V), ntodo + 2);
    todo[ntodo++] = step;
    todo[ntodo++] = v;
}

void print_datum(V v)
{
    V step;
    later(0, v);
    while (ntodo > 0) {
        ntodo -= 2;
        step = todo[ntodo];
        v = todo[ntodo + 1];
        if (step == 2)
            out_put(")", 1);
        else if (step == 1 && IS_CONS(v)) {
            out_put(" ", 1);
            later(1, CDR(v));
            later(0, CAR(v));
        } else if (step == 1 && v == NIL)
            out_put(")", 1);
        else if (step == 1) {
            out_put(" . ", 3);
            later(2, NIL);
            later(0, v);
        } else if (IS_CONS(v)) {
            out_put("(", 1);
            later(1, CDR(v));
            later(0, CAR(v));
        } else
            print_atom(v);
    }
}
