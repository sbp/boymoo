/* Kestrel runtime for a specialized module. All roots live on the VM
   stack at instruction boundaries. Addresses are private to a run. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include "gmp.h"

typedef unsigned long V;
typedef unsigned char Byte;
/* The ordinary build uses one translation unit. In a split build
   the entry unit defines the shared state and each auxiliary unit
   imports it. Each unit declares the same two global registers. */
#ifndef SCOPE
#define SCOPE static
#endif
#ifdef AUX
#define PRIM static V
#else
#define PRIM static inline __attribute__((always_inline)) V
#endif
#define unlikely(x) __builtin_expect(!!(x), 0)

static void report(void);
static __attribute__((cold)) _Noreturn void fail(int status)
{
    if (status == 1) { report(); exit(1); }
    fputs(status == 2 ? "input or output error\n" : "out of memory\n", stderr);
    exit(status);
}

static void *resize(void *p, size_t n)
{
    p = realloc(p, n);
    if (!p) fail(3);
    return p;
}

static V *reserve(V n)
{
    V *p = mmap(NULL, 8 * n, PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) fail(3);
    return p;
}

/* The low three bits distinguish integers (odd), conses (2),
   characters (4), object headers (6), and boxes (0). NIL and T use
   two reserved box addresses. A zeroed register therefore holds NIL.
   The header contains a byte length for strings, a limb count for
   integers, and the number of fields for all other boxes. */
enum { NIL = 0, T = 8, STR = 6, POS = 14, NEG = 22,
       FRAC = 30, CPLX = 38, SYM = 46 };
SCOPE V nil_box, t_box, empty, acl2, witness_name;
static inline V boolean(int x) { return x ? T : NIL; }
static inline V imm(long x) { return (V)x * 2 + 1; }
static inline long val(V x) { return (long)x >> 1; }
static inline int pair(V x) { return (x & 7) == 2; }
static inline int character(V x) { return (x & 7) == 4; }
static inline V chr(Byte c) { return 8 * (V)c + 4; }
static inline V *ptr(V x) { return (V *)(x & ~7UL); }
static inline int type(V x)
{
    return x & 7 ? 0 : x <= T ? SYM : (Byte)*ptr(x);
}
static inline V size(V x) { return *ptr(x) >> 8; }
static inline Byte *bytes(V x) { return (Byte *)(ptr(x) + 1); }
static inline V words(V n) { return (n + 7) / 8; }

/* These reservations limit the host process. Neither is used in
   deciding when to collect or how much space a VM state occupies. */
#ifndef HEAP
#define HEAP (1UL << 30)
#endif
enum { STACK = 1UL << 27, FLOOR = 1UL << 20 };
SCOPE V *base, *other, *stack;
SCOPE V limit, peak, origin;

/* The whole machine is one translation unit. External calls preserve
   these registers under the x86-64 System V calling convention. */
register V *hp asm("r14");
register V steps asm("r15");

static inline V *take(V n)
{
    if (unlikely((V)hp + 8 * n > (V)(base + HEAP))) fail(3);
    hp += n;
    return hp - n;
}

static inline V alloc(int tag, V n)
{
    V *p = take(1 + (tag == STR ? words(n) : n));
    *p = (n << 8) | tag;
    return (V)p;
}

static inline V box(int tag, V a, V b)
{
    V x = alloc(tag, 2);
    ptr(x)[1] = a;
    ptr(x)[2] = b;
    return x;
}

PRIM op_cons(V x, V y)
{
    V *p = take(2);
    p[0] = x;
    p[1] = y;
    return (V)p + 2;
}

PRIM op_car(V x) { return pair(x) ? ptr(x)[0] : NIL; }
PRIM op_cdr(V x) { return pair(x) ? ptr(x)[1] : NIL; }

/* No datum has tag 6. This lets a linear scan identify cons cells
   by the tag of their car, without adding a word to a cons. */
static inline V width(V h)
{
    return (h & 7) != 6 ? 2 : 1 + ((Byte)h == STR ? words(h >> 8) : h >> 8);
}

#define FORWARD ((1UL << 63) | 6)
static V copy(V x)
{
    if ((x & 5) || x < (V)base || x >= (V)(base + HEAP)) return x;
    V *p = ptr(x);
    if ((*p & ((1UL << 63) | 7)) == FORWARD)
        return (*p ^ FORWARD) | (x & 2);
    V *q = hp;
    if ((*p & 7) != 6) {
        q[0] = p[0];
        q[1] = p[1];
        hp += 2;
    } else {
        V n = width(*p);
        memcpy(q, p, 8 * n);
        hp += n;
    }
    *p = FORWARD | (V)q;
    return (V)q | (x & 2);
}

/* Stack plus heap can only decrease on a return, a shrinking tail
   transfer, or a collection. Sample it just before those transitions. */
static inline void sample(V *top)
{
    V total = (V)top + (V)hp - origin;
    if (total > peak) peak = total;
}

static void collect(V *top)
{
    sample(top);
    hp = other;
    for (V *r = stack; r < top; ++r) *r = copy(*r);
    for (V *p = other; p < hp;) {
        V h = *p;
        if ((h & 7) != 6) {
            p[0] = copy(p[0]);
            p[1] = copy(p[1]);
        } else if ((Byte)h >= FRAC) {
            p[1] = copy(p[1]);
            p[2] = copy(p[2]);
        }
        p += width(h);
    }
    V *old = base;
    base = other;
    other = old;
    origin = (V)stack + (V)base;
    V n = 2 * (hp - base);
    /* A threshold may exceed the address reservation. Keep its numeric
       value so that reaching a host limit cannot trigger collection. */
    limit = (V)base + 8 * (n < FLOOR ? FLOOR : n);
}

static inline void check(V *top)
{
    if (unlikely((V)hp >= limit)) collect(top);
}

/* Only the canonical result escapes an arithmetic instruction. GMP
   scratch is shared across instructions and holds no guest pointers. */
SCOPE mpq_t a, b, c, d, e, f, g;
#define z0 mpq_numref(a)
#define z1 mpq_numref(b)

static inline int integer(V x)
{
    return (x & 1) || type(x) == POS || type(x) == NEG;
}
static inline int rational(V x) { return integer(x) || type(x) == FRAC; }
PRIM op_integerp(V x) { return boolean(integer(x)); }
PRIM op_rationalp(V x) { return boolean(rational(x)); }
PRIM op_complexp(V x) { return boolean(type(x) == CPLX); }
PRIM op_numberp(V x) { return boolean(rational(x) || type(x) == CPLX); }
PRIM op_zp(V x)
{
    return boolean(x & 1 ? (long)x <= 1 : type(x) != POS);
}
static V op_numerator(V x)
{
    return type(x) == FRAC ? ptr(x)[1] : integer(x) ? x : imm(0);
}
static V op_denominator(V x) { return type(x) == FRAC ? ptr(x)[2] : imm(1); }
static V op_realpart(V x)
{
    return type(x) == CPLX ? ptr(x)[1] : rational(x) ? x : imm(0);
}
static V op_imagpart(V x) { return type(x) == CPLX ? ptr(x)[2] : imm(0); }

static void load_z(mpz_ptr z, V x)
{
    if (x & 1) mpz_set_si(z, val(x));
    else if (!integer(x)) mpz_set_ui(z, 0);
    else {
        int n = size(x);
        __mpz_struct source = {0, type(x) == NEG ? -n : n, ptr(x) + 1};
        mpz_set(z, &source);
    }
}

static V store_z(mpz_srcptr z)
{
    if (mpz_cmp_si(z, -(1L << 62)) >= 0 && mpz_cmp_si(z, 1L << 62) < 0)
        return imm(mpz_get_si(z));
    V n = abs(z->_mp_size);
    V x = alloc(mpz_sgn(z) < 0 ? NEG : POS, n);
    memcpy(ptr(x) + 1, z->_mp_d, n * 8);
    return x;
}

static void load_q(mpq_ptr q, V x)
{
    load_z(mpq_numref(q), op_numerator(x));
    load_z(mpq_denref(q), op_denominator(x));
}

static V store_q(mpq_srcptr q)
{
    V n = store_z(mpq_numref(q));
    V den = store_z(mpq_denref(q));
    return den == imm(1) ? n : box(FRAC, n, den);
}

enum { ADD, NEGATE, MUL, INV, COMPLEX, LESS, DISTANCE };
static __attribute__((cold)) V arithmetic(int op, V x, V y)
{
    load_q(a, op == COMPLEX ? x : op_realpart(x));
    load_q(b, op == COMPLEX ? y : op_imagpart(x));
    load_q(c, op_realpart(y));
    load_q(d, op_imagpart(y));
    switch (op) {
    case COMPLEX:
        break;
    case LESS: {
        int cmp = mpq_cmp(a, c);
        return boolean(cmp < 0 || (!cmp && mpq_cmp(b, d) < 0));
    }
    case DISTANCE:
        if (mpq_cmp(b, d)) return 0;
        mpq_sub(a, a, c);
        if (mpq_sgn(a) <= 0 || mpz_cmp_ui(mpq_denref(a), 1)) return 0;
        if (mpz_cmp_ui(z0, 8UL * HEAP) > 0) fail(3);
        return mpz_get_ui(z0);
    case ADD:
        mpq_add(a, a, c);
        mpq_add(b, b, d);
        break;
    case NEGATE:
        mpq_neg(a, a);
        mpq_neg(b, b);
        break;
    case MUL:
        mpq_mul(e, a, c);
        mpq_mul(f, b, d);
        mpq_mul(g, a, d);
        mpq_mul(b, b, c);
        mpq_sub(a, e, f);
        mpq_add(b, g, b);
        break;
    case INV:
        if (!mpq_sgn(a) && !mpq_sgn(b)) return imm(0);
        mpq_mul(e, a, a);
        mpq_mul(f, b, b);
        mpq_add(e, e, f);
        mpq_div(a, a, e);
        mpq_div(b, b, e);
        mpq_neg(b, b);
        break;
    }
    V real = store_q(a);
    return mpq_sgn(b) ? box(CPLX, real, store_q(b)) : real;
}

/* An explicit low bit lets the compiler omit the collection test
   when a tagged arithmetic operation succeeds in registers. */
PRIM op_add(V x, V y)
{
    long z;
    if ((x & y & 1) && !__builtin_add_overflow((long)(x - 1), (long)y, &z))
        return z | 1;
    return arithmetic(ADD, x, y);
}

PRIM op_mul(V x, V y)
{
    long z;
    if ((x & y & 1) && !__builtin_mul_overflow((long)(x - 1), val(y), &z))
        return (V)z | 1;
    return arithmetic(MUL, x, y);
}

PRIM op_neg(V x)
{
    return (x & 1) && x != imm(-(1L << 62)) ? ((2 - x) | 1) : arithmetic(NEGATE, x, 0);
}
PRIM op_lt(V x, V y)
{
    return x & y & 1 ? boolean((long)x < (long)y) : arithmetic(LESS, x, y);
}
static V op_recip(V x) { return arithmetic(INV, x, 0); }
static V op_complex(V x, V y) { return arithmetic(COMPLEX, x, y); }

PRIM op_xor(V x, V y)
{
    if (x & y & 1) return (x ^ y) | 1;
    load_z(z0, x);
    load_z(z1, y);
    mpz_xor(z0, z0, z1);
    return store_z(z0);
}

static __attribute__((cold)) V shift(V x, V y)
{
    load_z(z0, x);
    if (!mpz_sgn(z0)) return imm(0);
    load_z(z1, y);
    if (mpz_cmp_si(z1, 64L * HEAP) > 0) fail(3);
    if (mpz_cmp_si(z1, -64L * HEAP) < 0) return imm(mpz_sgn(z0) < 0 ? -1 : 0);
    if (mpz_sgn(z1) < 0) mpz_fdiv_q_2exp(z0, z0, mpz_get_ui(z1));
    else mpz_mul_2exp(z0, z0, mpz_get_ui(z1));
    return store_z(z0);
}

PRIM op_ash(V x, V y)
{
    if (x & y & 1) {
        long k = val(y);
        if (k < 0) return imm(val(x) >> (k < -63 ? 63 : -k));
        if (k < 63) {
            V z = (x - 1) << k;
            if (((long)z >> k) == (long)(x - 1)) return z | 1;
        }
    }
    return shift(x, y);
}

PRIM op_consp(V x) { return boolean(pair(x)); }
PRIM op_characterp(V x) { return boolean(character(x)); }
PRIM op_charcode(V x) { return imm(character(x) ? x >> 3 : 0); }
PRIM op_codechar(V x) { return chr((x & 1) && x < 512 ? x >> 1 : 0); }
PRIM op_stringp(V x) { return boolean(type(x) == STR); }
PRIM op_symbolp(V x) { return boolean(type(x) == SYM); }
PRIM op_badatom(V x, V y) { (void)x; (void)y; return NIL; }

/* An explicit work list keeps equality independent of host stack depth. */
static __attribute__((noinline)) int same(V x, V y)
{
    static V *todo, capacity;
    V n = 0;
    for (;;) {
        if (x != y) {
            if ((x | y) & 5 || x <= T || y <= T || ((x ^ y) & 2)) return 0;
            V *p = ptr(x), *q = ptr(y);
            if (!pair(x)) {
                if (*p != *q) return 0;
                ++p;
                ++q;
                if (type(x) < FRAC) {
                    if (memcmp(p, q, size(x) * (type(x) == STR ? 1 : 8))) return 0;
                    goto next;
                }
            }
            if (p[0] != q[0]) {
                if (n == capacity) {
                    capacity = 2 * capacity + 64;
                    todo = resize(todo, capacity * 8);
                }
                todo[n++] = p[1];
                todo[n++] = q[1];
                x = p[0];
                y = q[0];
            } else {
                x = p[1];
                y = q[1];
            }
            continue;
        }
    next:
        if (!n) return 1;
        y = todo[--n];
        x = todo[--n];
    }
}

PRIM op_equal(V x, V y)
{
    return boolean(x == y || (!((x | y) & 5) && x > T && y > T && same(x, y)));
}

static V string(const char *s, V n)
{
    V x = alloc(STR, n);
    memcpy(bytes(x), s, n);
    return x;
}
#define literal(s) string(s, sizeof(s) - 1)

static int matches(V x, const char *s)
{
    return size(x) == strlen(s) && !memcmp(bytes(x), s, size(x));
}

static V *symbol(V x) { return ptr(x == T ? t_box : x == NIL ? nil_box : x); }
static V op_symbolname(V x) { return op_symbolp(x) ? symbol(x)[1] : empty; }

typedef struct { V name, imports, hidden; } Package;
SCOPE Package *packages;
static Package *lookup(V name)
{
    for (Package *p = packages; p->name; ++p)
        if (same(name, p->name)) return p;
    fail(1);
}

static V op_symbolpackage(V x)
{
    if (!op_symbolp(x)) return empty;
    V name = symbol(x)[2];
    if (lookup(name)->hidden) fail(1);
    return name;
}

static V op_imports(V x)
{
    if (!op_stringp(x)) return NIL;
    Package *p = lookup(x);
    if (p->hidden) fail(1);
    return p->imports;
}

static V op_witness(V x)
{
    Package *p = lookup(op_stringp(x) ? x : acl2);
    if (p->hidden) fail(1);
    return box(SYM, witness_name, p->name);
}

static V new_symbol(V name, V home)
{
    if (matches(home, "COMMON-LISP")) {
        if (matches(name, "NIL")) return NIL;
        if (matches(name, "T")) return T;
    }
    return box(SYM, name, home);
}

static V op_intern(V x, V y)
{
    if (!op_stringp(x) || !op_symbolp(y)) return NIL;
    Package *p = lookup(symbol(y)[2]);
    V home = p->name;
    for (V s = p->imports; pair(s); s = op_cdr(s)) {
        V *entry = symbol(op_car(s));
        if (same(x, entry[1])) {
            home = entry[2];
            break;
        }
    }
    return new_symbol(x, home);
}

static inline V count(V x)
{
    if (x & 1) return val(x) > 0 ? val(x) : 0;
    return type(x) == POS ? ~0UL : 0;
}

static V op_length(V x)
{
    if (op_stringp(x)) return imm(size(x));
    V n = 0;
    for (; pair(x); x = op_cdr(x)) ++n;
    return imm(n);
}

PRIM op_char(V x, V i)
{
    V n = count(i);
    return op_stringp(x) && n < size(x) ? chr(bytes(x)[n]) : NIL;
}

static V skip(V n, V x)
{
    while (n && pair(x)) {
        --n;
        x = op_cdr(x);
    }
    return x;
}
PRIM op_nth(V n, V x) { return op_car(skip(count(n), x)); }

static V op_coerce(V x, V y)
{
    if (op_symbolp(y) && matches(symbol(y)[1], "LIST")
                      && matches(symbol(y)[2], "COMMON-LISP")) {
        V z = NIL;
        if (op_stringp(x))
            for (V i = size(x); i; --i) z = op_cons(chr(bytes(x)[i-1]), z);
        return z;
    }
    V n = pair(x) ? val(op_length(x)) : 0;
    V z = alloc(STR, n);
    for (V i = 0; i < n; ++i, x = op_cdr(x))
        bytes(z)[i] = val(op_charcode(op_car(x)));
    return z;
}

static V op_subseq(V x, V start, V end)
{
    if (end == NIL) end = op_length(x);
    V first = count(start);
    V n = arithmetic(DISTANCE, end, start);
    if (op_stringp(x)) {
        V z = alloc(STR, n);
        V k = first < size(x) ? size(x) - first : 0;
        if (k > n) k = n;
        if (k) memcpy(bytes(z), bytes(x) + first, k);
        memset(bytes(z) + k, 0, n - k);
        return z;
    }
    x = skip(first, x);
    V *cells = take(2 * n);
    V z = NIL;
    while (n) {
        V *p = cells + 2 * --n;
        p[0] = op_car(x);
        p[1] = n ? (V)(p - 2) + 2 : NIL;
        if (!z) z = (V)p + 2;
        x = op_cdr(x);
    }
    return z;
}

/* A value that is no string counts as the empty one. */
static V chars(V x) { return op_stringp(x) ? x : empty; }

static V op_append(V x, V y)
{
    x = chars(x);
    y = chars(y);
    V z = alloc(STR, size(x) + size(y));
    memcpy(bytes(z), bytes(x), size(x));
    memcpy(bytes(z) + size(x), bytes(y), size(y));
    return z;
}

static V op_join(V x)
{
    V n = 0;
    for (V p = x; pair(p); p = op_cdr(p)) n += size(chars(op_car(p)));
    V z = alloc(STR, n);
    Byte *out = bytes(z);
    for (; pair(x); x = op_cdr(x)) {
        V s = chars(op_car(x));
        memcpy(out, bytes(s), size(s));
        out += size(s);
    }
    return z;
}

static V op_stringlt(V x, V y)
{
    x = chars(x);
    y = chars(y);
    V n = size(x) < size(y) ? size(x) : size(y), i = 0;
    while (i < n && bytes(x)[i] == bytes(y)[i]) ++i;
    int before = i < n ? bytes(x)[i] < bytes(y)[i] : size(x) < size(y);
    return before ? imm(i) : NIL;
}

/* The generated tables contain literal bytes and backward indices.
   Construction happens in a separate arena before measurement starts. */
typedef struct { int kind; V x, y; const char *s; } Field;
enum { VALUE, DECIMAL, CONS };
SCOPE V *K;

static void install(V nc, const Field *constants, V np, const Field *table)
{
    nil_box = box(SYM, literal("NIL"), literal("COMMON-LISP"));
    t_box = box(SYM, literal("T"), symbol(NIL)[2]);
    empty = literal("");
    acl2 = literal("ACL2");
    witness_name = literal("ACL2-PKG-WITNESS");
    K = resize(NULL, 8 * nc);
    for (V i = 0; i < nc; ++i) {
        Field k = constants[i];
        switch (k.kind) {
        case VALUE: K[i] = k.x; break;
        case DECIMAL:
            if (mpz_set_str(z0, k.s, 10)) fail(2);
            K[i] = store_z(z0);
            break;
        case STR: K[i] = string(k.s, k.x); break;
        case SYM:
            K[i] = new_symbol(string(k.s + k.x, k.y), string(k.s, k.x));
            break;
        case CONS: K[i] = op_cons(K[k.x], K[k.y]); break;
        default: K[i] = box(k.kind, K[k.x], K[k.y]);
        }
    }
    packages = resize(NULL, sizeof(Package) * (np + 1));
    for (V i = 0; i < np; ++i) {
        Field p = table[i];
        packages[i] = (Package){string(p.s, p.x), K[p.y], p.kind};
    }
    packages[np].name = 0;
}

static void report(void)
{
    fprintf(stderr, "fast instructions %lu peak-bytes %lu\n", steps, peak);
}

/* The unsigned sum is below n exactly when it wrapped. */
static inline void advance(V n)
{
    if (unlikely((steps += n) < n)) fail(3);
}

#ifndef AUX
static V input(void)
{
    V n = 0;
    for (;;) {
        if (n + 65536 > (HEAP - 1) * 8UL) fail(3);
        V k = fread((Byte *)(hp + 1) + n, 1, 65536, stdin);
        if (!k) break;
        n += k;
    }
    if (ferror(stdin)) fail(2);
    return alloc(STR, n);
}

static V run(V *);
static void load_image(void);
int main(void)
{
    mpq_init(a); mpq_init(b); mpq_init(c); mpq_init(d);
    mpq_init(e); mpq_init(f); mpq_init(g);
    base = hp = reserve(HEAP);
    load_image();
    base = hp = reserve(HEAP);
    other = reserve(HEAP);
    limit = (V)base + 8 * FLOOR;
    stack = reserve(STACK);
    origin = (V)stack + (V)base;
    stack[2] = input();
    check(stack + 2 + ENTRY_REGS);
    steps = 0;
    V result = run(stack + 2);
    if (!op_stringp(result)) fail(1);
    if (fwrite(bytes(result), 1, size(result), stdout) != size(result) ||
        fflush(stdout)) fail(2);
    report();
    exit(0);
}
#endif
