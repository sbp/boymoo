/* The runner's contact with the system: its arguments, the files it
   reads, standard input and output, and the stops.  It uses only the
   library of ISO C.  README.md in this directory gives the usage. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#include "fast.h"

static char **files;
static int place_file = -1;
static long place_line, term_line;
static int stopping;

void set_place(int file, long line)
{
    place_file = file;
    place_line = line;
}

/* Ends the run: a message on standard error, and STATUS. */
void stop(int status, const char *msg, V v)
{
    if (trap_active)
        longjmp(stop_trap, 1);
    fflush(stdout);
    if (place_file >= 0)
        fprintf(stderr, "boymoo-run: %s, line %ld: ", files[place_file], place_line);
    else if (term_line > 0)
        fprintf(stderr, "boymoo-run: standard input, line %ld: ", term_line);
    else
        fputs("boymoo-run: ", stderr);
    fputs(msg, stderr);
    if (v != NOV && !stopping) {
        stopping = 1;
        out_len = 0;
        print_datum(v);
        fputc(' ', stderr);
        fwrite(out, 1, out_len > 2000 ? 2000 : out_len, stderr);
        if (out_len > 2000)
            fputs(" ...", stderr);
    }
    fputc('\n', stderr);
    exit(status);
}

#define SPACE(c) ((c) == ' ' || (c) == '\n' || (c) == ';')
#define ALLOWED(c) ((c) == '\n' || ((c) >= 32 && (c) <= 126))

static const char bad_byte[] = "not in the format: a byte that is neither a line feed nor from 32 to 126";

/* Whether the form P..E has the word W: '(' and W, then whitespace or
   ')'. */
static int word(const unsigned char *p, const unsigned char *e, const char *w)
{
    size_t n = strlen(w);
    return (size_t)(e - p) > n + 1 && memcmp(p + 1, w, n) == 0 && (SPACE(p[n + 1]) || p[n + 1] == ')');
}

/* Reads the data of the form P..E after its word, which is SKIP bytes
   with its '(', and checks that there are COUNT of them. */
static void form_data(const unsigned char *p, const unsigned char *e, size_t skip, int count)
{
    p += skip;
    while (count-- > 0) {
        if (!SPACE(*p))
            stop(S_INPUT, "not in the format: a form has too few data", NOV);
        p = skip_space(p, e, NULL);
        if (*p == ')')
            stop(S_INPUT, "not in the format: whitespace before ')'", NOV);
        p = read_datum(p, e);
    }
    if (e - p != 1 || *p != ')')
        stop(S_INPUT, SPACE(*p) && *skip_space(p, e, NULL) == ')'
             ? "not in the format: whitespace before ')'" : "not in the format: a form has too many data", NOV);
}

/* The words of the ground theory and of statements other than those
   that declare packages. */
static const char *const skipped[] = {
    "primitive", "specials", "clause", "define", "constrain", "choose",
    "theorem", "axiom", "reserve", NULL};

/* Reads a file: program text, whose define and attach forms it takes;
   or, if PACKAGES, the ground theory or statements, whose package and
   hidden-package statements it takes.  The file is a sequence of forms, each
   from its '(' to where that parenthesis closes, with whitespace between
   them and whitespace or none before the first and after the last.  A
   stop names the line on which the form in error begins, or, for a byte
   that may stand in no text in the whitespace before a form, the line of
   that byte.  The file begins with no current package; the statement
   (in-package NAME) sets it for the forms after it (data.c). */
static void load(int file, int packages)
{
    FILE *f = fopen(files[file], "rb");
    unsigned char *text = NULL, *end;
    const unsigned char *p, *q, *e;
    size_t n = 0, cap = 0, got;
    long line = 1;
    int i;
    if (f == NULL) {
        set_place(-1, 0);
        fprintf(stderr, "boymoo-run: cannot open %s\n", files[file]);
        exit(S_INPUT);
    }
    do {
        if (cap - n < 65536) {
            size_t c = cap ? 2 * cap : 1 << 20;
            text = xalloc(text, cap, c);
            cap = c;
        }
        got = fread(text + n, 1, cap - n, f);
        n += got;
    } while (got > 0);
    if (ferror(f)) {
        fprintf(stderr, "boymoo-run: cannot read %s\n", files[file]);
        exit(S_INPUT);
    }
    fclose(f);
    end = text + n;
    text[n] = 0;   /* form_end stops at it */
    set_current_package(-1);
    for (p = text; ; p = e) {
        q = skip_space(p, end, &line);
        set_place(file, line);
        if (q < end && !ALLOWED(*q))
            stop(S_INPUT, bad_byte, NOV);
        if (q == end)
            break;
        if (q == p && p != text)
            stop(S_INPUT, "not in the format: two forms with no whitespace between them", NOV);
        if (*q != '(')
            stop(S_INPUT, "not in the format: a form must begin with '('", NOV);
        p = q;
        e = form_end(p, end, &line);
        if (e == NULL)
            stop(S_INPUT, "not in the format: a form that the text ends before it is finished", NOV);
        if (word(p, e, "in-package")) {
            form_data(p, e, 11, 1);
            in_package();
        } else if (!packages && word(p, e, "define"))
            index_define(p, e, file, place_line);
        else if (!packages && word(p, e, "attach")) {
            form_data(p, e, 7, 2);
            set_attach();
        } else if (packages && word(p, e, "package")) {
            form_data(p, e, 8, 2);
            declare_package(0);
        } else if (packages && word(p, e, "hidden-package")) {
            form_data(p, e, 15, 2);
            declare_package(1);
        } else {
            for (i = 0; packages && skipped[i] != NULL && !word(p, e, skipped[i]); i++)
                ;
            if (!packages || skipped[i] == NULL)
                stop(S_INPUT, "a form whose word may not stand in this file", NOV);
        }
    }
    if (packages)
        xalloc(text, cap, 0);
    set_place(-1, 0);
}

/* Standard input, read whole: a sequence of terms, with whitespace
   between them and whitespace or none before the first and after the
   last, and the statements (in-package NAME) among them.  next_term
   finds the next term or statement as the reference runner's next_term
   does, where it lies in IN[*POS..N): it sets *START to its first byte
   and *POS to the place after its last, and returns that place, or NULL
   if no term remains. */
static long in_line = 1;      /* the line of standard input being read */

static void in_stop(const char *msg)
{
    term_line = in_line;
    stop(S_INPUT, msg, NOV);
}

static const char unfinished[] = "not in the format: a term that the input ends before it is finished";

static const unsigned char *next_term(const unsigned char *in, size_t n, size_t *pos,
                                      const unsigned char **start, int first)
{
    const unsigned char *p = in + *pos, *e = in + n;
    size_t depth = 0;
    unsigned c = 0, d;
    int spaced = first;
    for (; p < e; p++) {
        c = *p;
        if (c == ';') {
            for (; p + 1 < e && p[1] != '\n'; p++)
                if (!ALLOWED(p[1]))
                    in_stop(bad_byte);
        } else if (c == '\n')
            in_line++;
        else if (c != ' ')
            break;
        spaced = 1;
    }
    if (p == e)
        return NULL;
    if (!ALLOWED(c))
        in_stop(bad_byte);
    term_line = in_line;
    if (!spaced)
        stop(S_INPUT, "not in the format: two terms with no whitespace between them", NOV);
    *start = p;
    for (;;) {
        c = *p++;
        if (c == '"' || c == '|') {
            /* A string or a name between bars, to its closing byte: every
               byte is a character, and '\\' takes the byte after it. */
            for (d = c; p < e && *p != d; p++) {
                if (*p == '\n')
                    in_line++;
                else if (*p == '\\' && ++p < e && *p == '\n')
                    in_line++;
            }
            if (p >= e)
                stop(S_INPUT, unfinished, NOV);
            p++;
        } else if (c == '#' && p < e && *p == '\\') {
            /* "#\\" and the byte after it, a character, whatever it is. */
            if (e - p < 2)
                stop(S_INPUT, unfinished, NOV);
            if (p[1] == '\n')
                in_line++;
            p += 2;
        } else if (c == ';') {
            /* A comment inside a list, which the reader passes over. */
            for (; p < e && *p != '\n'; p++)
                if (!ALLOWED(*p))
                    stop(S_INPUT, bad_byte, NOV);
            if (p == e)
                stop(S_INPUT, unfinished, NOV);
        } else if (c == '\n')
            in_line++;
        else if (c == '(')
            depth++;
        else if (c == ')' && depth > 0 && --depth == 0)
            break;
        if (p == e) {
            if (depth > 0)
                stop(S_INPUT, unfinished, NOV);
            break;
        }
        if (!ALLOWED(*p))
            stop(S_INPUT, bad_byte, NOV);
        if (depth == 0 && SPACE(*p))
            break;
    }
    *pos = (size_t)(p - in);
    return p;
}

static int usage(void)
{
    fputs("usage: boymoo-run [-l] [-v] [-j] [-m megabytes] [-p packages] ... program ...\n"
          "Reads the packages of each file named by -p and the program text of each\n"
          "other file, in order; then computes the value of each term of standard\n"
          "input and writes it on a line of standard output.  With -j it starts with\n"
          "the prelude: ash, binary-logxor, length, char and subseq, defined.\n", stderr);
    return S_INPUT;
}

static int real_main(int argc, char **argv)
{
    int i = 1, eager = 0, stats = 0, nprog = 0;
    unsigned long mb = 4096;
    char *rest;
    clock_t t0, t1, t2;
    for (; i < argc && argv[i][0] == '-' && strcmp(argv[i], "-p") != 0; i++) {
        if (strcmp(argv[i], "-l") == 0)
            eager = 1;
        else if (strcmp(argv[i], "-v") == 0)
            stats = 1;
        else if (strcmp(argv[i], "-j") == 0)
            prelude = 1;
        else if (strcmp(argv[i], "-m") == 0 && i + 1 < argc) {
            mb = strtoul(argv[++i], &rest, 10);
            if (*rest != '\0' || mb == 0)
                return usage();
        } else
            return usage();
    }
    files = argv;
    mem_limit = mb > ((size_t)-1) / 1048576 ? (size_t)-1 : (size_t)mb * 1048576;
    heap_init();
    data_init();
    t0 = clock();
    for (; i < argc; i++) {
        if (strcmp(argv[i], "-p") == 0 && i + 1 < argc)
            load(++i, 1);
        else if (argv[i][0] != '-') {
            load(i, 0);
            nprog++;
        } else
            return usage();
    }
    if (nprog == 0)
        return usage();
    if (eager)
        build_all();
    t1 = clock();
    {
        /* Standard input is read whole first, so that the functions its
           terms name can be compiled; it is then taken term by term
           exactly as the reference does, each term read where it lies, and
           let go once nothing but whitespace follows the term just read. */
        unsigned char *in = NULL;
        const unsigned char *start, *end;
        size_t in_n = 0, in_cap = 0, got, pos = 0;
        const char *e = getenv("BOYMOO_FAST");
        do {
            if (in_cap - in_n < 65536) {
                size_t m = in_cap ? 2 * in_cap : 1 << 16;
                unsigned char *q = realloc(in, m);
                if (q == NULL)
                    stop(S_MEMORY, "memory exhausted: the system refused more", NOV);
                in = q;
                in_cap = m;
            }
            got = fread(in + in_n, 1, in_cap - in_n, stdin);
            in_n += got;
        } while (got > 0);
        if (e == NULL || strcmp(e, "0") != 0) {
            const char *vb = getenv("BOYMOO_FAST_VERBOSE");
            jit_prepare(in, in_n, vb != NULL && strcmp(vb, "0") != 0);
        }
        t1 = clock();
        set_current_package(-1);
        while ((end = next_term(in, in_n, &pos, &start, term_line == 0)) != NULL) {
            if (word(start, end, "in-package")) {
                form_data(start, end, 11, 1);
                in_package();
                continue;
            }
            if (read_datum(start, end) != end)
                stop(S_INPUT, "not in the format: a term followed by text that is not whitespace", NOV);
            if (skip_space(end, in + in_n, NULL) == in + in_n) {
                free(in);
                in = NULL;
                in_n = pos = 0;
            }
            out_len = 0;
            print_datum(run_term());
            out_put("\n", 1);
            fwrite(out, 1, out_len, stdout);
        }
    }
    t2 = clock();
    if (fflush(stdout) != 0 || ferror(stdout)) {
        fputs("boymoo-run: cannot write the output\n", stderr);
        return S_INPUT;
    }
    if (stats)
        fprintf(stderr, "boymoo-run: load %.3f s, run %.3f s (processor time); "
                "%lu definitions compiled; %lu collections; peak memory %lu KB\n",
                (double)(t1 - t0) / CLOCKS_PER_SEC, (double)(t2 - t1) / CLOCKS_PER_SEC,
                defs_built, gc_count, (unsigned long)(mem_peak / 1024));
    return S_VALUE;
}

/* The work runs on a thread with a large stack, so that compiled code can
   recurse deeply before it falls back to the interpreter. */
#define STACK_BYTES ((size_t)256 << 20)
#define STACK_MARGIN ((size_t)4 << 20)
static int g_argc, g_status;
static char **g_argv;

static void *thread_main(void *arg)
{
    char here;
    (void)arg;
    stack_floor = &here - (STACK_BYTES - STACK_MARGIN);
    g_status = real_main(g_argc, g_argv);
    return NULL;
}

int main(int argc, char **argv)
{
    pthread_attr_t attr;
    pthread_t th;
    g_argc = argc;
    g_argv = argv;
    if (pthread_attr_init(&attr) != 0 || pthread_attr_setstacksize(&attr, STACK_BYTES) != 0 ||
        pthread_create(&th, &attr, thread_main, NULL) != 0) {
        char here;
        stack_floor = &here - ((size_t)8 << 20) + STACK_MARGIN;
        return real_main(argc, argv);
    }
    pthread_join(th, NULL);
    return g_status;
}
