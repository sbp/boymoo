// The reference interpreter executes one record at a time. A Value is
// immediate or names an immutable object by index. These indices survive
// resizing of the host vectors. Only the VM charges enter the peak.
#include "gmp.h"
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>

using std::string;
using std::vector;
using Value = uint64_t;
using Count = uint64_t;

static void require(bool test, const char *why = "malformed module") {
    if (!test) throw std::runtime_error(why);
}

struct Integer {
    mpz_t z;
    Integer() { mpz_init(z); }
    Integer(const Integer &) = delete;
    ~Integer() { mpz_clear(z); }
};

struct Ratio {
    mpq_t q;
    Ratio() { mpq_init(q); }
    Ratio(const Ratio &) = delete;
    ~Ratio() { mpq_clear(q); }
};

enum Kind : unsigned char {
    Unused, Small, Pair = 2, Ch = 4, Text = 6, Sym = 8, Big = 10,
    Fraction = 12, Complex = 14
};

constexpr long minimum = -(1L << 62), maximum = (1L << 62) - 1;
static Kind kind(Value x) { return x & 1 ? Small : Kind(x & 15); }
static Value small(long n) { return Value(n) * 2 + 1; }
static long number(Value x) { return int64_t(x) >> 1; }
static Value character(unsigned char c) { return Value(c) * 16 + Ch; }
static unsigned char code(Value x) { return kind(x) == Ch ? x >> 4 : 0; }
static bool integer(Value x) { return (x & 1) || kind(x) == Big; }
static bool rational(Value x) { return integer(x) || kind(x) == Fraction; }

struct Cell { Value a, b; };

struct Heap {
    vector<Cell> cells;
    vector<unsigned char> flags;
    size_t permanent = 0, vacant = 0;
    Count bytes = 0;
    static constexpr Count initial = 8 * 1024 * 1024;
    Count threshold = initial;

    Cell get(Value v) const { return cells[v >> 4]; }
    const string &text(Value v) const {
        return *reinterpret_cast<string *>(get(v).a);
    }
    mpz_srcptr big(Value v) const {
        return reinterpret_cast<Integer *>(get(v).a)->z;
    }

    // Only strings and large integers have variable-size bodies. Store
    // their charges in the second field alongside the host payload.
    static Count charge(Kind k, Cell c) {
        if (k == Text || k == Big) return c.b;
        return k == Pair ? 16 : 24;
    }

    Value put(Kind k, Value a, Value b) {
        bytes += charge(k, {a, b});
        size_t i = vacant;
        if (i) {
            vacant = cells[i].a;
            cells[i] = {a, b};
            flags[i] = k;
        } else {
            i = cells.size();
            cells.push_back({a, b});
            flags.push_back(k);
        }
        return i * 16 + k;
    }

    Value make_text(string s) {
        Count size = 8 + ((s.size() + 7) / 8) * 8;
        return put(Text, reinterpret_cast<Value>(new string(std::move(s))), size);
    }

    Value make_integer(mpz_srcptr z) {
        if (mpz_cmp_si(z, minimum) >= 0 && mpz_cmp_si(z, maximum) <= 0)
            return small(mpz_get_si(z));
        Integer *p = new Integer;
        mpz_set(p->z, z);
        Count size = 8 + ((mpz_sizeinbase(z, 2) + 63) / 64) * 8;
        return put(Big, reinterpret_cast<Value>(p), size);
    }

    void freeze() {
        permanent = cells.size();
        bytes = 0;
    }

    void discard(size_t i) {
        if (flags[i] == Big) delete reinterpret_cast<Integer *>(cells[i].a);
        if (flags[i] == Text) delete reinterpret_cast<string *>(cells[i].a);
    }

    ~Heap() {
        for (size_t i = 0; i < cells.size(); ++i) discard(i);
    }

    // Collect only at instruction boundaries. Count each reachable
    // dynamic object once. No object in the module refers to the input
    // or to any later allocation.
    void collect(const vector<Value> &registers) {
        constexpr unsigned char marked = 128;
        vector<Value> todo;
        Count live = 0;
        auto visit = [&](Value v) {
            if ((v & 1) || kind(v) == Ch) return;
            size_t i = v >> 4;
            if (i < permanent || (flags[i] & marked)) return;
            flags[i] |= marked;
            live += charge(kind(v), cells[i]);
            if (kind(v) != Big && kind(v) != Text) todo.push_back(v);
        };
        for (Value v : registers) visit(v);
        while (!todo.empty()) {
            Cell c = get(todo.back());
            todo.pop_back();
            visit(c.a);
            visit(c.b);
        }
        for (size_t i = permanent; i < cells.size(); ++i) {
            if (flags[i] == Unused) continue;
            if (flags[i] & marked) {
                flags[i] &= ~marked;
            } else {
                discard(i);
                flags[i] = Unused;
                cells[i].a = vacant;
                vacant = i;
            }
        }
        bytes = live;
        threshold = std::max(initial, 2 * live);
    }
};

enum Op {
    Mov, Brnil, Jmp, Ret, Call, Tail, Trap, Numberp, Badatom, Mul, Add,
    Neg, Recip, Lt, Car, Cdr, Charcode, Characterp, Codechar, MakeComplex,
    Complexp, Coerce, Cons, Consp, Denominator, Equal, Imagpart, Integerp,
    Intern, Numerator, Imports, Witness, Rationalp, Realpart, Stringp,
    Symbolname, Symbolpackage, Symbolp, Ash, Xor, Length, Char, Subseq,
    Zp, Nth, Append, Join, Stringlt
};

struct Instruction {
    Op op;
    int dst = 0, target = 0;
    int a = -1, b = -1, c = -1;
    vector<int> args;
};

struct Function {
    int arity, width;
    vector<Instruction> code;
};

struct Package {
    Value name, imports;
    bool hidden;
};

struct Machine : Heap {
    Value common = make_text("COMMON-LISP");
    Value nil = put(Sym, common, make_text("NIL"));
    Value truth = put(Sym, common, make_text("T"));
    Value empty = make_text("");
    Value witness = make_text("ACL2-PKG-WITNESS");
    std::map<string, Package> packages;
    vector<Value> constants;
    vector<Function> functions;
    Count instructions = 0, peak = 0;

    Value boolean(bool p) const { return p ? truth : nil; }
    Value car(Value x) const { return kind(x) == Pair ? get(x).a : nil; }
    Value cdr(Value x) const { return kind(x) == Pair ? get(x).b : nil; }

    bool equal(Value x, Value y) const {
        vector<Cell> rest;
        for (;;) {
            if (x != y) {
                if (kind(x) != kind(y)) return false;
                switch (kind(x)) {
                case Ch: case Small: return false;
                case Text: if (text(x) != text(y)) return false; break;
                case Big: if (mpz_cmp(big(x), big(y))) return false; break;
                default: {
                    Cell l = get(x), r = get(y);
                    if (l.b != r.b) rest.push_back({l.b, r.b});
                    x = l.a;
                    y = r.a;
                    continue;
                }
                }
            }
            if (rest.empty()) return true;
            x = rest.back().a;
            y = rest.back().b;
            rest.pop_back();
        }
    }

    Value symbol(Value package, Value name) {
        if (text(package) == "COMMON-LISP") {
            if (text(name) == "NIL") return nil;
            if (text(name) == "T") return truth;
        }
        return put(Sym, package, name);
    }

    struct Refused {};

    Value intern(Value name, Value in) {
        if (kind(name) != Text || kind(in) != Sym) return nil;
        auto entry = packages.find(text(get(in).a));
        if (entry == packages.end()) throw Refused{};
        const auto &pkg = entry->second;
        Value home = pkg.name;
        for (Value p = pkg.imports; p != nil; p = cdr(p)) {
            Cell imported = get(car(p));
            if (text(imported.b) == text(name)) {
                home = imported.a;
                break;
            }
        }
        return symbol(home, name);
    }

    void as_integer(mpz_ptr dst, Value v) const {
        if (kind(v) == Big) mpz_set(dst, big(v));
        else mpz_set_si(dst, kind(v) == Small ? number(v) : 0);
    }

    void as_ratio(mpq_ptr dst, Value v) const {
        if (kind(v) == Fraction) {
            as_integer(mpq_numref(dst), get(v).a);
            as_integer(mpq_denref(dst), get(v).b);
        } else {
            as_integer(mpq_numref(dst), v);
            mpz_set_ui(mpq_denref(dst), 1);
        }
    }

    Value real(Value v) const {
        if (kind(v) == Complex) return get(v).a;
        return rational(v) ? v : small(0);
    }
    Value imag(Value v) const { return kind(v) == Complex ? get(v).b : small(0); }

    Value make_ratio(mpq_srcptr x) {
        Value n = make_integer(mpq_numref(x));
        if (mpz_cmp_ui(mpq_denref(x), 1) == 0) return n;
        return put(Fraction, n, make_integer(mpq_denref(x)));
    }

    // Compute in temporaries. Materialize only the canonical result.
    Value exact(Op op, Value x, Value y) {
        Ratio a, b, c, d, re, im, p, q;
        as_ratio(a.q, real(x));
        as_ratio(b.q, imag(x));
        as_ratio(c.q, real(y));
        as_ratio(d.q, imag(y));
        switch (op) {
        case Lt: {
            int order = mpq_cmp(a.q, c.q);
            return boolean(order < 0 || (!order && mpq_cmp(b.q, d.q) < 0));
        }
        case Add:
            mpq_add(re.q, a.q, c.q);
            mpq_add(im.q, b.q, d.q);
            break;
        case Mul:
            mpq_mul(p.q, a.q, c.q);
            mpq_mul(q.q, b.q, d.q);
            mpq_sub(re.q, p.q, q.q);
            mpq_mul(p.q, a.q, d.q);
            mpq_mul(q.q, b.q, c.q);
            mpq_add(im.q, p.q, q.q);
            break;
        case Neg:
            mpq_neg(re.q, a.q);
            mpq_neg(im.q, b.q);
            break;
        case Recip:
            if (!mpq_sgn(a.q) && !mpq_sgn(b.q)) return small(0);
            mpq_mul(p.q, a.q, a.q);
            mpq_mul(q.q, b.q, b.q);
            mpq_add(p.q, p.q, q.q);
            mpq_div(re.q, a.q, p.q);
            mpq_div(im.q, b.q, p.q);
            mpq_neg(im.q, im.q);
            break;
        case MakeComplex:
            as_ratio(re.q, x);
            as_ratio(im.q, y);
            break;
        default: throw std::logic_error("unknown arithmetic operation");
        }
        Value r = make_ratio(re.q);
        if (!mpq_sgn(im.q)) return r;
        return put(Complex, r, make_ratio(im.q));
    }

    Value arithmetic(Op op, Value x, Value y) {
        if (op == Recip || op == MakeComplex) return exact(op, x, y);
        if (op == Neg) y = small(0);
        if (op == Xor || op == Ash) {
            if (!integer(x)) x = small(0);
            if (!integer(y)) y = small(0);
        }
        if ((x & y & 1) != 0) {
            long a = number(x), b = number(y);
            __int128 z;
            switch (op) {
            case Lt: return boolean(a < b);
            case Add: z = a + b; break;
            case Mul: z = __int128(a) * b; break;
            case Neg: z = -a; break;
            case Xor: return small(a ^ b);
            case Ash:
                if (!a) return small(0);
                if (b < 0) return small(a >> std::min(-b, 63L));
                z = b <= 62 ? __int128(a) * (1L << b) : __int128(maximum) + 1;
                break;
            default: throw std::logic_error("unexpected integer operation");
            }
            if (z >= minimum && z <= maximum) return small(long(z));
        }
        if (!integer(x) || !integer(y)) return exact(op, x, y);
        Integer a, b, z;
        as_integer(a.z, x);
        as_integer(b.z, y);
        switch (op) {
        case Lt: return boolean(mpz_cmp(a.z, b.z) < 0);
        case Add: mpz_add(z.z, a.z, b.z); break;
        case Mul: mpz_mul(z.z, a.z, b.z); break;
        case Neg: mpz_neg(z.z, a.z); break;
        case Xor: mpz_xor(z.z, a.z, b.z); break;
        case Ash:
            if (mpz_sgn(a.z) == 0) return small(0);
            if (kind(y) == Big && mpz_sgn(b.z) < 0)
                return small(mpz_sgn(a.z) < 0 ? -1 : 0);
            require(mpz_cmp_ui(b.z, (1UL << 37) - 64) < 0, "shift exceeds host capacity");
            if (mpz_sgn(b.z) < 0) mpz_fdiv_q_2exp(z.z, a.z, mpz_get_ui(b.z));
            else mpz_mul_2exp(z.z, a.z, mpz_get_ui(b.z));
            break;
        default: throw std::logic_error("unknown integer operation");
        }
        return make_integer(z.z);
    }

    // An index too large for any host sequence can only miss.
    size_t index(Value v) const {
        if (v & 1) return std::max(0L, number(v));
        if (kind(v) == Big && mpz_sgn(big(v)) > 0) return SIZE_MAX;
        return 0;
    }

    size_t length(Value x) const {
        if (kind(x) == Text) return text(x).size();
        size_t n = 0;
        for (; kind(x) == Pair; x = cdr(x)) ++n;
        return n;
    }

    Value skip(Value list, size_t count) const {
        while (count && kind(list) == Pair) {
            list = cdr(list);
            --count;
        }
        return list;
    }

    Value subseq(Value seq, Value start, Value end) {
        if (end == nil) end = small(length(seq));
        Ratio a, b, diff;
        as_ratio(a.q, real(end));
        as_ratio(b.q, real(start));
        mpq_sub(diff.q, a.q, b.q);
        size_t n = 0;
        if (equal(imag(end), imag(start)) && mpq_sgn(diff.q) > 0 &&
            mpz_cmp_ui(mpq_denref(diff.q), 1) == 0) {
            require(mpz_cmp_ui(mpq_numref(diff.q), SIZE_MAX) <= 0, "subsequence too long");
            n = mpz_get_ui(mpq_numref(diff.q));
        }
        size_t first = index(start);
        if (kind(seq) == Text) {
            const string &s = text(seq);
            string part = s.substr(std::min(first, s.size()), n);
            part.resize(n, 0);
            return make_text(std::move(part));
        }
        vector<Value> fields;
        fields.reserve(n);
        Value p = skip(seq, first);
        for (size_t i = 0; i < n; ++i, p = cdr(p)) fields.push_back(car(p));
        Value out = nil;
        while (n != 0) out = put(Pair, fields[--n], out);
        return out;
    }

    Value coerce(Value x, Value to) {
        if (kind(to) == Sym && text(get(to).a) == "COMMON-LISP" &&
            text(get(to).b) == "LIST") {
            Value out = nil;
            if (kind(x) == Text) {
                const string &s = text(x);
                for (size_t i = s.size(); i; --i)
                    out = put(Pair, character(s[i - 1]), out);
            }
            return out;
        }
        string out;
        for (; kind(x) == Pair; x = cdr(x)) out.push_back(code(car(x)));
        return make_text(std::move(out));
    }

    // A value that is no string counts as the empty one.
    string chars(Value x) { return kind(x) == Text ? text(x) : string(); }

    Value primitive(Op op, Value x, Value y, Value z) {
        switch (op) {
        case Numberp: return boolean(rational(x) || kind(x) == Complex);
        case Badatom: return nil;
        case Mul: case Add: case Neg: case Recip: case Lt: case MakeComplex:
        case Ash: case Xor: return arithmetic(op, x, y);
        case Car: return car(x);
        case Cdr: return cdr(x);
        case Charcode: return small(code(x));
        case Characterp: return boolean(kind(x) == Ch);
        case Codechar: return character((x & 1) && uint64_t(number(x)) <= 255 ? number(x) : 0);
        case Complexp: return boolean(kind(x) == Complex);
        case Coerce: return coerce(x, y);
        case Cons: return put(Pair, x, y);
        case Consp: return boolean(kind(x) == Pair);
        case Denominator: return kind(x) == Fraction ? get(x).b : small(1);
        case Equal: return boolean(equal(x, y));
        case Imagpart: return imag(x);
        case Integerp: return boolean(integer(x));
        case Intern: return intern(x, y);
        case Numerator:
            if (kind(x) == Fraction) return get(x).a;
            return integer(x) ? x : small(0);
        case Imports: case Witness: {
            if (kind(x) != Text && op == Imports) return nil;
            auto p = packages.find(kind(x) == Text ? text(x) : "ACL2");
            if (p == packages.end() || p->second.hidden) throw Refused{};
            return op == Imports ? p->second.imports : put(Sym, p->second.name, witness);
        }
        case Rationalp: return boolean(rational(x));
        case Realpart: return real(x);
        case Stringp: return boolean(kind(x) == Text);
        case Symbolname: return kind(x) == Sym ? get(x).b : empty;
        case Symbolpackage: {
            if (kind(x) != Sym) return empty;
            Value name = get(x).a;
            auto p = packages.find(text(name));
            if (p == packages.end() || p->second.hidden) throw Refused{};
            return name;
        }
        case Symbolp: return boolean(kind(x) == Sym);
        case Length: return small(length(x));
        case Char:
            if (kind(x) != Text || index(y) >= text(x).size()) return nil;
            return character(text(x)[index(y)]);
        case Subseq: return subseq(x, y, z);
        case Append: return make_text(chars(x) + chars(y));
        case Join: {
            string out;
            for (; kind(x) == Pair; x = cdr(x)) out += chars(car(x));
            return make_text(std::move(out));
        }
        case Stringlt: {
            const string a = chars(x), b = chars(y);
            size_t i = 0;
            while (i < a.size() && i < b.size() && a[i] == b[i]) ++i;
            bool before = i < b.size() &&
                (i == a.size() || uint8_t(a[i]) < uint8_t(b[i]));
            return before ? small(i) : nil;
        }
        case Zp: return boolean(index(x) == 0);
        case Nth: return car(skip(y, index(x)));
        default: throw std::logic_error("unknown primitive");
        }
    }

    struct Frame {
        size_t base;
        int fn, pc, dest;
    };

    // The register file concatenates the frames' register vectors.
    // The only roots are the values in that file. A tail transfer
    // replaces the suffix belonging to its caller in one step.
    Value run(string input) {
        vector<Value> regs(functions[0].width, nil), actuals;
        vector<Frame> stack{{0, 0, 0, 0}};
        regs[0] = make_text(std::move(input));
        for (;;) {
            Count space = bytes + 8 * regs.size() + 16 * stack.size();
            peak = std::max(peak, space);
            if (bytes >= threshold) collect(regs);
            if (instructions == UINT64_MAX) throw std::overflow_error("instruction count");
            ++instructions;
            Frame &f = stack.back();
            const auto &i = functions[f.fn].code[f.pc++];
            auto read = [&](int source) {
                return source < 0 ? constants[-1 - source] : regs[f.base + source];
            };
            switch (i.op) {
            case Trap: throw Refused{};
            case Mov: regs[f.base + i.dst] = read(i.a); break;
            case Brnil: if (read(i.a) == nil) f.pc = i.target; break;
            case Jmp: f.pc = i.target; break;
            case Call: case Tail: {
                actuals.clear();
                for (int source : i.args) actuals.push_back(read(source));
                size_t base = regs.size();
                if (i.op == Tail) {
                    base = f.base;
                    f = {base, i.target, 0, f.dest};
                } else {
                    stack.push_back({base, i.target, 0, i.dst});
                }
                regs.resize(base);
                regs.insert(regs.end(), actuals.begin(), actuals.end());
                regs.resize(base + functions[i.target].width, nil);
                break;
            }
            case Ret: {
                Value result = read(i.a);
                int dst = f.dest;
                regs.resize(f.base);
                stack.pop_back();
                if (stack.empty()) {
                    if (kind(result) != Text) throw Refused{};
                    return result;
                }
                regs[stack.back().base + dst] = result;
                break;
            }
            default:
                regs[f.base + i.dst] = primitive(i.op, read(i.a), read(i.b), read(i.c));
            }
        }
    }

    void load(std::istream &module);
};

struct Record {
    std::istringstream row;
    explicit Record(std::istream &module) {
        string line;
        require(bool(std::getline(module, line)));
        row.str(line);
    }
    template<typename T> T read() {
        T t;
        require(bool(row >> t));
        return t;
    }
    string token() { return read<string>(); }
    int index(int limit = INT32_MAX) {
        int i = read<int>();
        require(i >= 0 && i < limit);
        return i;
    }
    void end() {
        string more;
        require(!(row >> more));
    }
    static int digit(char c) {
        if ('0' <= c && c <= '9') return c - '0';
        require('a' <= c && c <= 'f');
        return c - 'a' + 10;
    }
    string bytes() {
        string s = token(), result;
        if (s == "-") return result;
        require(s.size() % 2 == 0);
        for (size_t i = 0; i < s.size(); i += 2)
            result.push_back(16 * digit(s[i]) + digit(s[i + 1]));
        return result;
    }
};

static const std::map<string, std::pair<Op, int>> primitives = {
    {"numberp",{Numberp,1}}, {"badatom",{Badatom,2}}, {"mul",{Mul,2}},
    {"add",{Add,2}}, {"neg",{Neg,1}}, {"recip",{Recip,1}}, {"lt",{Lt,2}},
    {"car",{Car,1}}, {"cdr",{Cdr,1}}, {"charcode",{Charcode,1}},
    {"characterp",{Characterp,1}}, {"codechar",{Codechar,1}},
    {"complex",{MakeComplex,2}}, {"complexp",{Complexp,1}},
    {"coerce",{Coerce,2}}, {"cons",{Cons,2}}, {"consp",{Consp,1}},
    {"denominator",{Denominator,1}}, {"equal",{Equal,2}},
    {"imagpart",{Imagpart,1}}, {"integerp",{Integerp,1}},
    {"intern",{Intern,2}}, {"numerator",{Numerator,1}},
    {"imports",{Imports,1}}, {"witness",{Witness,1}},
    {"rationalp",{Rationalp,1}}, {"realpart",{Realpart,1}},
    {"stringp",{Stringp,1}}, {"symbolname",{Symbolname,1}},
    {"symbolpackage",{Symbolpackage,1}}, {"symbolp",{Symbolp,1}},
    {"ash",{Ash,2}}, {"xor",{Xor,2}}, {"length",{Length,1}},
    {"char",{Char,2}}, {"subseq",{Subseq,3}}, {"zp",{Zp,1}}, {"nth",{Nth,2}},
    {"append",{Append,2}}, {"join",{Join,1}}, {"stringlt",{Stringlt,2}}
};

void Machine::load(std::istream &module) {
    Record h(module);
    require(h.token() == "kestrel" && h.token() == "1");
    int nc = h.index(), np = h.index(), nf = h.index();
    h.end();
    require(nc >= 2 && nf > 0);
    for (int i = 0; i < nc; ++i) {
        Record r(module);
        string tag = r.token();
        Value v;
        if (i < 2) {
            require(tag == (i == 0 ? "nil" : "t"));
            v = i == 0 ? nil : truth;
        } else if (tag == "int") {
            Integer z;
            require(!mpz_set_str(z.z, r.token().c_str(), 10));
            v = make_integer(z.z);
        } else if (tag == "char") v = character(r.index(256));
        else if (tag == "str") v = make_text(r.bytes());
        else if (tag == "sym") {
            Value p = make_text(r.bytes());
            v = symbol(p, make_text(r.bytes()));
        } else {
            Value a = constants[r.index(i)], b = constants[r.index(i)];
            if (tag == "cons") v = put(Pair, a, b);
            else if (tag == "frac") {
                require(integer(a) && integer(b) && index(b) > 1);
                v = put(Fraction, a, b);
            } else {
                require(tag == "complex" && rational(a) && rational(b) && b != small(0));
                v = put(Complex, a, b);
            }
        }
        r.end();
        constants.push_back(v);
    }
    for (int i = 0; i < np; ++i) {
        Record r(module);
        require(r.token() == "pkg");
        string name = r.bytes();
        bool hidden = r.index(2);
        Value imports = constants[r.index(nc)];
        for (Value p = imports; p != nil; p = cdr(p)) require(kind(car(p)) == Sym);
        require(packages.emplace(name, Package{make_text(name), imports, hidden}).second);
        r.end();
    }
    for (int i = 0; i < nf; ++i) {
        Record header(module);
        require(header.token() == "fn");
        int arity = header.index(), width = header.index(), count = header.index();
        require(width >= arity && count && (i || arity == 1));
        header.end();
        Function fn{arity, width, {}};
        for (int pc = 0; pc < count; ++pc) {
            Record r(module);
            Instruction ins;
            string op = r.token();
            auto check = [&](int src) {
                require(src >= -nc && src < width);
                return src;
            };
            auto src = [&] { return check(r.read<int>()); };
            if (op == "mov") {
                ins.op = Mov; ins.dst = r.index(width); ins.a = src();
            } else if (op == "brnil") {
                ins.op = Brnil; ins.a = src(); ins.target = r.index(count);
            } else if (op == "jmp") {
                ins.op = Jmp; ins.target = r.index(count);
            } else if (op == "ret") {
                ins.op = Ret; ins.a = src();
            } else if (op == "trap") ins.op = Trap;
            else if (op == "call" || op == "tail") {
                ins.op = op == "call" ? Call : Tail;
                if (ins.op == Call) ins.dst = r.index(width);
                ins.target = r.index(nf);
                int operand;
                while (r.row >> operand) ins.args.push_back(check(operand));
                require(r.row.eof());
            } else {
                auto p = primitives.find(op);
                require(p != primitives.end(), "unknown opcode");
                ins.op = p->second.first;
                ins.dst = r.index(width);
                ins.a = src();
                if (p->second.second > 1) ins.b = src();
                if (p->second.second > 2) ins.c = src();
            }
            r.end();
            if (pc + 1 == count)
                require(ins.op == Ret || ins.op == Tail || ins.op == Jmp || ins.op == Trap);
            fn.code.push_back(std::move(ins));
        }
        functions.push_back(std::move(fn));
    }
    for (const auto &fn : functions)
        for (const auto &ins : fn.code)
            if (ins.op == Call || ins.op == Tail)
                require(ins.args.size() == size_t(functions[ins.target].arity));
    freeze();
}

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    try {
        require(argc == 2, "usage: reference MODULE");
        std::ifstream file(argv[1]);
        require(file.good(), "cannot open module");
        Machine m;
        m.load(file);
        int status = 0;
        try {
            string input(std::istreambuf_iterator<char>(std::cin), {});
            require(!std::cin.bad(), "cannot read input");
            Value result = m.run(std::move(input));
            std::cout << m.text(result) << std::flush;
            require(std::cout.good(), "cannot write result");
        } catch (Machine::Refused &) {
            status = 1;
        }
        std::cerr << "reference instructions " << m.instructions
                  << " peak-bytes " << m.peak << '\n';
        return status;
    } catch (const std::exception &error) {
        std::cerr << "reference: " << error.what() << '\n';
        return 2;
    }
}
