/* The ACL2 events and native binding forms read by the two runners. */

#include <string.h>
#include "run.h"

#define SPACE(c) ((c) == ' ' || (c) == '\n' || (c) == ';')

static int binding_declarations(V declaration, V names)
{
    V clauses;
    CoreScope formals = {names, 0, NULL};
    if (!IS_CONS(declaration) || CAR(declaration) != S_DECLARE)
        return 0;
    for (clauses = CDR(declaration); IS_CONS(clauses); clauses = CDR(clauses)) {
        V clause = CAR(clauses), vars;
        if (!IS_CONS(clause) || (CAR(clause) != S_IGNORE && CAR(clause) != S_IGNORABLE))
            return 0;
        for (vars = CDR(clause); IS_CONS(vars); vars = CDR(vars))
            if (core_scope_index(CAR(vars), &formals) < 0)
                return 0;
        if (vars != NIL)
            return 0;
    }
    return clauses == NIL;
}

int core_read_binding(V term, long arity, CoreBinding *binding)
{
    V args = CDR(term), names, rest;
    if (CAR(term) == S_LET) {
        V pair;
        if (arity != 2 || !IS_CONS(CAR(args)) || CDR(CAR(args)) != NIL)
            return 0;
        pair = CAR(CAR(args));
        if (!IS_CONS(pair) || CAR(pair) != S_STATE || !IS_CONS(CDR(pair)) ||
            CDR(CDR(pair)) != NIL)
            return 0;
        binding->names = S_STATE;
        binding->value = CAR(CDR(pair));
        binding->body = CAR(CDR(args));
        return 1;
    }
    if (arity != 3 && arity != 4)
        return 0;
    names = CAR(args);
    rest = CDR(CDR(args));
    if (arity == 4) {
        if (!binding_declarations(CAR(rest), names))
            return 0;
        rest = CDR(rest);
    }
    binding->names = names;
    binding->value = CAR(CDR(args));
    binding->body = CAR(rest);
    return 1;
}

long core_scope_index(V name, const CoreScope *scope)
{
    for (; scope; scope = scope->outer) {
        V names = scope->names;
        long slot = scope->first;
        for (; IS_CONS(names); names = CDR(names), slot++)
            if (CAR(names) == name)
                return slot;
        if (names != NIL && names == name)
            return slot;
    }
    return -1;
}

static void bad_event(void)
{
    stop(S_INPUT, "not in the format: an ACL2 event", NOV);
}

static const unsigned char *token(const unsigned char *p, const unsigned char *e, const char *name)
{
    size_t n = strlen(name);
    if ((size_t)(e - p) <= n || memcmp(p, name, n) != 0 ||
        (!SPACE(p[n]) && p[n] != ')'))
        return NULL;
    return p + n;
}

static const unsigned char *symbol_token(const unsigned char *p, const unsigned char *e,
                                         const char *qualified)
{
    const unsigned char *q = token(p, e, qualified);
    const char *separator, *name;
    if (q != NULL)
        return q;
    separator = strstr(qualified, "::");
    name = separator + 2;
    q = token(p, e, name);
    return q != NULL && current_package_has_symbol((const unsigned char *)name, strlen(name),
                                                    qualified, (size_t)(separator - qualified))
         ? q : NULL;
}

/* An event symbol can use an ACL2 qualification. The Common Lisp event
   symbols can also name their home package. Bare heads start in ACL2. */
static const unsigned char *event_head(const unsigned char *p, const unsigned char *e,
                                      const char *name, int common_lisp)
{
    unsigned char upper[32];
    size_t i, n = strlen(name);
    int qualified = 0;
    if (p >= e || *p++ != '(')
        return NULL;
    if (e - p > 6 && memcmp(p, "ACL2::", 6) == 0) {
        p += 6;
        qualified = 1;
    } else if (common_lisp && e - p > 13 && memcmp(p, "COMMON-LISP::", 13) == 0) {
        p += 13;
        qualified = 1;
    }
    if ((size_t)(e - p) <= n || n > sizeof upper || (!SPACE(p[n]) && p[n] != ')'))
        return NULL;
    for (i = 0; i < n; i++) {
        upper[i] = (unsigned char)(name[i] >= 'a' && name[i] <= 'z' ? name[i] - 'a' + 'A' : name[i]);
        if (p[i] != (unsigned char)name[i] && p[i] != upper[i])
            return NULL;
    }
    if (!qualified && current_package() >= 0 &&
        !current_package_has_symbol(upper, n, common_lisp ? "COMMON-LISP" : "ACL2",
                                    common_lisp ? 11 : 4))
        return NULL;
    return p + n;
}

static const unsigned char *argument(const unsigned char *p, const unsigned char *e)
{
    if (p == NULL || p >= e || !SPACE(*p))
        return NULL;
    p = skip_space(p, e, NULL);
    return p == e || *p == ')' ? NULL : p;
}

static const unsigned char *after_datum(const unsigned char *p, const unsigned char *e)
{
    const unsigned char *q = p == NULL ? NULL : skip_datum(p, e);
    return q == p || q == e ? NULL : q;
}

static const unsigned char *required_argument(const unsigned char *p, const unsigned char *e)
{
    const unsigned char *q = argument(p, e);
    if (q == NULL)
        bad_event();
    return q;
}

/* Reads COUNT arguments beginning at P and consumes the closing ')'. */
static void read_arguments(const unsigned char *p, const unsigned char *e, int count)
{
    while (count-- > 0) {
        if (p == NULL || p >= e || *p == ')' || SPACE(*p))
            bad_event();
        p = read_datum(p, e);
        if (count != 0)
            p = required_argument(p, e);
    }
    if (p != e - 1 || *p != ')')
        bad_event();
}

/* Exposes the one datum in a quote without interning the event syntax. */
static const unsigned char *quoted(const unsigned char *p, const unsigned char *e,
                                   const unsigned char **after)
{
    const unsigned char *datum, *close;
    if (p >= e || *p != '(')
        bad_event();
    datum = required_argument(symbol_token(p + 1, e, "COMMON-LISP::QUOTE"), e);
    close = after_datum(datum, e);
    if (close == NULL || *close != ')')
        bad_event();
    *after = close + 1;
    return datum;
}

static const unsigned char *definition_head(const unsigned char *p, const unsigned char *e)
{
    const unsigned char *head = event_head(p, e, "defun", 1);
    return head == NULL ? event_head(p, e, "defund", 0) : head;
}

CoreDefinitions core_definitions(const unsigned char *p, const unsigned char *e)
{
    CoreDefinitions group;
    group.end = e;
    group.next = definition_head(p, e);
    group.single = group.next != NULL;
    if (!group.single)
        group.next = event_head(p, e, "mutual-recursion", 0);
    return group;
}

int core_next_definition(CoreDefinitions *group, CoreDefinition *definition)
{
    const unsigned char *name, *body, *close;
    const unsigned char *e = group->end;
    if (group->next == NULL || group->next == e - 1)
        return 0;
    name = required_argument(group->next, e);
    if (!group->single) {
        if (*name != '(')
            bad_event();
        close = after_datum(name, e);
        if (close == NULL)
            bad_event();
        e = close;
        name = required_argument(definition_head(name, e), e);
    }
    definition->name = name;
    definition->formals = required_argument(after_datum(name, e), e);
    body = required_argument(after_datum(definition->formals, e), e);
    while (event_head(body, e, "declare", 1) != NULL)
        body = required_argument(after_datum(body, e), e);
    if (after_datum(body, e) != e - 1)
        bad_event();
    definition->body = body;
    definition->end = e;
    group->next = group->single ? e - 1 : e;
    return 1;
}

long core_definition_arity(CoreDefinition definition)
{
    const unsigned char *p = definition.formals, *e = definition.end;
    long n = 0;
    if (*p != '(') {
        read_datum(p, e);
        if (stk[--sp] != NIL)
            bad_event();
        return 0;
    }
    p++;
    do {
        p = after_datum(p, e);
        if (p == NULL)
            bad_event();
        n++;
        if (*p != ')')
            p = required_argument(p, e);
    } while (*p != ')');
    return n;
}

/* A native DEFPKG supplies its imports in symbol-name order. */
static void check_import_order(V name, V imports)
{
    const Sym *previous = NULL;
    for (; IS_CONS(imports); imports = CDR(imports)) {
        V value = CAR(imports);
        const Sym *symbol;
        if (!IS_SYM(value))
            stop(S_INPUT, "a package's imports must be symbols:", name);
        symbol = &syms[SYMIDX(value)];
        if (previous != NULL) {
            size_t common = previous->len < symbol->len ? previous->len : symbol->len;
            int order = memcmp(previous->name, symbol->name, common);
            if (order > 0 || (order == 0 && previous->len >= symbol->len))
                stop(S_INPUT, "a package's imports are not in symbol-name order:", name);
        }
        previous = symbol;
    }
}

static int package_starts_with(V name, const char *prefix)
{
    size_t i, length = strlen(prefix);
    if (STRLEN(name) < length)
        return 0;
    for (i = 0; i < length; i++)
        if (STRBYTE(name, i) != (unsigned char)prefix[i])
            return 0;
    return 1;
}

static void check_package_name(V name)
{
    size_t i;
    if (!IS_STRING(name))
        return;
    if ((STRLEN(name) == 4 && package_starts_with(name, "LISP")) ||
        package_starts_with(name, "ACL2_*1*_"))
        stop(S_INPUT, "a package's name is reserved by ACL2:", name);
    for (i = 0; i < STRLEN(name); i++) {
        unsigned c = STRBYTE(name, i);
        if ((c >= 97 && c <= 122) || (c >= 224 && c <= 246) || c >= 248)
            stop(S_INPUT, "a package's name must be in upper case:", name);
    }
}

static void native_package(const unsigned char *head, const unsigned char *e, int startup)
{
    const unsigned char *p = required_argument(head, e), *after, *imports, *options;
    V name;
    int hidden = 0;
    p = read_datum(p, e);
    imports = quoted(required_argument(p, e), e, &after);
    read_datum(imports, after - 1);
    if (after != e - 1) {
        options = required_argument(after, e);
        read_arguments(options, e, 3);
        if (stk[sp - 3] != NIL || stk[sp - 2] != NIL || stk[sp - 1] != T)
            bad_event();
        hidden = 1;
        sp -= 3;
    }
    name = stk[sp - 2];
    check_package_name(name);
    if (!startup)
        check_import_order(name, stk[sp - 1]);
    declare_package(hidden, startup);
}

int core_in_package(const unsigned char *p, const unsigned char *e)
{
    const unsigned char *head = event_head(p, e, "in-package", 1);
    if (head == NULL)
        return 0;
    read_arguments(required_argument(head, e), e, 1);
    in_package();
    return 1;
}

static int context_event(const unsigned char *p, const unsigned char *e)
{
    return event_head(p, e, "set-ignore-ok", 0) != NULL ||
           event_head(p, e, "set-irrelevant-formals-ok", 0) != NULL ||
           event_head(p, e, "encapsulate", 0) != NULL || event_head(p, e, "defchoose", 0) != NULL ||
           event_head(p, e, "defthm", 0) != NULL || event_head(p, e, "defaxiom", 0) != NULL ||
           event_head(p, e, "defmacro", 1) != NULL || event_head(p, e, "local", 0) != NULL ||
           event_head(p, e, "in-theory", 0) != NULL;
}

static int read_bogus_mutual_setting(const unsigned char *head, const unsigned char *end)
{
    const unsigned char *value = required_argument(head, end);
    V flag;
    read_arguments(value, end, 1);
    flag = stk[--sp];
    if (flag != NIL && flag != T && symbol_token(value, end, "KEYWORD::WARN") == NULL)
        bad_event();
    return flag != NIL;
}

static int calls_clique(V body, size_t first, size_t last)
{
    push(body);
    while (sp > last) {
        V term = stk[--sp], head, args;
        size_t i;
        if (!IS_CONS(term))
            continue;
        head = CAR(term);
        if (head == S_QUOTE)
            continue;
        for (i = first; i < last; i++)
            if (stk[i] == head) {
                sp = last;
                return 1;
            }
        if (IS_CONS(head) && CAR(head) == S_LAMBDA &&
            IS_CONS(CDR(head)) && IS_CONS(CDR(CDR(head))))
            push(CAR(CDR(CDR(head))));
        for (args = CDR(term); IS_CONS(args); args = CDR(args))
            push(CAR(args));
    }
    return 0;
}

static void check_mutual_recursion(const unsigned char *form, const unsigned char *end)
{
    CoreDefinitions group = core_definitions(form, end);
    CoreDefinition def;
    size_t first = sp, last;
    while (core_next_definition(&group, &def))
        read_datum(def.name, def.end);
    last = sp;
    if (last > first + 1) {
        group = core_definitions(form, end);
        while (core_next_definition(&group, &def)) {
            read_datum(def.body, def.end);
            if (!calls_clique(stk[--sp], first, last))
                stop(S_INPUT, "a member of MUTUAL-RECURSION calls none of its functions", NOV);
        }
    }
    sp = first;
}

static int symbol_is(V value, const char *package, const char *name)
{
    const Sym *s;
    const Pkg *p;
    if (!IS_SYM(value))
        return 0;
    s = &syms[SYMIDX(value)];
    p = &pkgs[s->pkg];
    return p->len == strlen(package) && memcmp(p->name, package, p->len) == 0 &&
           s->len == strlen(name) && memcmp(s->name, name, s->len) == 0;
}

static int no_verify_guards(V declare)
{
    V xargs, args;
    if (!IS_CONS(declare) || CAR(declare) != S_DECLARE ||
        !IS_CONS(CDR(declare)) || CDR(CDR(declare)) != NIL)
        return 0;
    xargs = CAR(CDR(declare));
    if (!IS_CONS(xargs) || !symbol_is(CAR(xargs), "ACL2", "XARGS"))
        return 0;
    args = CDR(xargs);
    return IS_CONS(args) && symbol_is(CAR(args), "KEYWORD", "VERIFY-GUARDS") &&
           IS_CONS(CDR(args)) && CAR(CDR(args)) == NIL && CDR(CDR(args)) == NIL;
}

static void read_upgrade(const unsigned char *head, const unsigned char *end)
{
    const unsigned char *p = read_datum(required_argument(head, end), end);
    V name = stk[--sp];
    int count = IS_SYM(name) ? syms[SYMIDX(name)].upgrade : 0;
    if (count == 2) {
        p = read_datum(required_argument(p, end), end);
        if (!no_verify_guards(stk[--sp]))
            bad_event();
    }
    if (count == 0 || p != end - 1)
        bad_event();
}

static void read_attachment(const unsigned char *head, const unsigned char *end)
{
    const unsigned char *first = required_argument(head, end);
    const unsigned char *option = argument(after_datum(first, end), end);
    V pair;
    if (option == NULL || symbol_token(option, end, "KEYWORD::SYSTEM-OK") == NULL) {
        read_arguments(first, end, 2);
        set_attach();
        return;
    }
    read_arguments(first, end, 3);
    pair = stk[sp - 3];
    if (stk[sp - 1] != T || !IS_CONS(pair) ||
        !IS_CONS(CDR(pair)) || CDR(CDR(pair)) != NIL)
        bad_event();
    sp--;
    stk[sp - 2] = CAR(pair);
    stk[sp - 1] = CAR(CDR(pair));
    set_attach();
}

static V stobj_name(V root, const char *prefix, const char *suffix)
{
    const Sym *s = &syms[SYMIDX(root)];
    size_t before = strlen(prefix), after = strlen(suffix);
    size_t n = before + s->len + after;
    unsigned char *name = xalloc(NULL, 0, n);
    V result;
    memcpy(name, prefix, before);
    memcpy(name + before, s->name, s->len);
    memcpy(name + before + s->len, suffix, after);
    result = intern_in(s->pkg, name, n);
    xalloc(name, n, 0);
    return result;
}

static int stobj_name_occupied(V name)
{
    const Sym *s = &syms[SYMIDX(name)];
    return s->startup || s->stobj || s->fn >= 0;
}

/* A fieldless object's logical value is NIL. Retain the executable
   recognizer and creator as ordinary definitions. */
static void read_fieldless_stobj(const unsigned char *head, const unsigned char *end,
                                 int file, long line, int startup)
{
    const char *equality = ") (COMMON-LISP::EQUAL ";
    const char *quoted_nil = " (COMMON-LISP::QUOTE COMMON-LISP::NIL)";
    size_t start = out_len, middle, length;
    unsigned char *text;
    V name, predicate, creator, live;
    const Sym *s;
    read_arguments(required_argument(head, end), end, 1);
    name = stk[--sp];
    if (!IS_SYM(name) || name == NIL || name == T || name == S_STATE)
        bad_event();
    s = &syms[SYMIDX(name)];
    if (s->stobj == 1)
        return;
    if (s->pkg == 0 || s->pkg == 2 || stobj_name_occupied(name) ||
        (s->len && (s->name[0] == '&' || (s->name[0] == '*' && s->name[s->len - 1] == '*'))) ||
        (s->len >= 5 && memcmp(s->name, "{WGS}", 5) == 0))
        bad_event();
    predicate = stobj_name(name, "", "P");
    creator = stobj_name(name, "CREATE-", "");
    live = stobj_name(name, "*THE-LIVE-", "*");
    if (stobj_name_occupied(predicate) || stobj_name_occupied(creator) ||
        stobj_name_occupied(live) || predicate == creator || predicate == name ||
        creator == name || live == name || live == predicate || live == creator)
        bad_event();
    syms[SYMIDX(name)].stobj = 1;
    syms[SYMIDX(live)].stobj = 2;
    out_put("(COMMON-LISP::defun ", 20);
    print_datum(predicate);
    out_put(" (", 2);
    print_datum(name);
    out_put(equality, strlen(equality));
    print_datum(name);
    out_put(quoted_nil, strlen(quoted_nil));
    out_put("))", 2);
    middle = out_len - start;
    out_put("(COMMON-LISP::defun ", 20);
    print_datum(creator);
    out_put(" COMMON-LISP::NIL", 17);
    out_put(quoted_nil, strlen(quoted_nil));
    out_put(")", 1);
    length = out_len - start;
    text = xalloc(NULL, 0, length);
    memcpy(text, out + start, length);
    out_len = start;
    index_definitions(text, text + middle, file, line, startup);
    index_definitions(text + middle, text + length, file, line, startup);
}

static void startup_upgrades(V entries)
{
    for (; IS_CONS(entries); entries = CDR(entries)) {
        V record = CAR(entries), call, name;
        if (!IS_CONS(record) || !IS_CONS(CAR(record)))
            bad_event();
        call = CAR(record);
        name = CAR(call);
        if (!IS_SYM(name) || !syms[SYMIDX(name)].startup)
            bad_event();
        if (CDR(call) == NIL)
            syms[SYMIDX(name)].upgrade = 1;
        else if (IS_CONS(CDR(call)) && CDR(CDR(call)) == NIL && no_verify_guards(CAR(CDR(call))))
            syms[SYMIDX(name)].upgrade = 2;
        else
            bad_event();
    }
    if (entries != NIL)
        bad_event();
}

static void startup_const(const unsigned char *head, const unsigned char *e)
{
    const unsigned char *name = required_argument(head, e);
    const unsigned char *p = symbol_token(name, e, "ACL2::*BOYMOO-INITIAL-NAMES*");
    const unsigned char *names, *after;
    int upgrades = 0;
    V list;
    if (p == NULL) {
        p = symbol_token(name, e, "ACL2::*BOYMOO-INITIAL-UPGRADES*");
        upgrades = p != NULL;
    }
    if (p == NULL)
        return;
    names = quoted(required_argument(p, e), e, &after);
    if (after != e - 1)
        bad_event();
    read_datum(names, after - 1);
    list = stk[--sp];
    if (upgrades) {
        startup_upgrades(list);
        return;
    }
    for (; IS_CONS(list); list = CDR(list)) {
        V name = CAR(list);
        if (!IS_SYM(name))
            bad_event();
        syms[SYMIDX(name)].startup = 1;
    }
    if (list != NIL)
        bad_event();
}

static void load_core_event(const unsigned char *p, const unsigned char *e,
                            CoreTextKind kind, int file, long line, int *permissive)
{
    const unsigned char *head;
    int startup = kind == CORE_STARTUP;
    if (core_in_package(p, e) || context_event(p, e))
        return;
    head = event_head(p, e, "set-bogus-mutual-recursion-ok", 0);
    if (head != NULL) {
        *permissive = read_bogus_mutual_setting(head, e);
        return;
    }
    head = event_head(p, e, "verify-termination", 0);
    if (head != NULL) {
        read_upgrade(head, e);
        return;
    }
    head = event_head(p, e, "defpkg", 0);
    if (head != NULL) {
        native_package(head, e, startup);
        return;
    }
    head = event_head(p, e, "defconst", 0);
    if (startup && head != NULL) {
        startup_const(head, e);
        return;
    }
    head = event_head(p, e, "table", 0);
    if (head != NULL) {
        const unsigned char *name = required_argument(head, e);
        if (symbol_token(name, e, "ACL2::BOYMOO-PROGRAM") != NULL)
            return;
        if (symbol_token(name, e, "ACL2::BADGE-TABLE") != NULL) {
            read_arguments(name, e, 4);
            if (!symbol_is(stk[sp - 3], "KEYWORD", "BADGE-USERFN-STRUCTURE") ||
                !IS_CONS(stk[sp - 2]) ||
                !symbol_is(CAR(stk[sp - 2]), "ACL2", "PUT-BADGE-USERFN-STRUCTURE-TUPLE-IN-ALIST") ||
                !symbol_is(stk[sp - 1], "KEYWORD", "PUT"))
                bad_event();
            sp -= 4;
            return;
        }
    }
    head = event_head(p, e, "defattach", 0);
    if (head != NULL) {
        if (kind != CORE_PACKAGES)
            read_attachment(head, e);
        return;
    }
    head = event_head(p, e, "defstobj", 0);
    if (head != NULL) {
        if (kind != CORE_PACKAGES)
            read_fieldless_stobj(head, e, file, line, startup);
        return;
    }
    if (definition_head(p, e) != NULL || event_head(p, e, "mutual-recursion", 0) != NULL) {
        if (kind != CORE_PACKAGES) {
            if (!startup && !*permissive && definition_head(p, e) == NULL)
                check_mutual_recursion(p, e);
            index_definitions(p, e, file, line, startup);
        }
        return;
    }
    stop(S_INPUT, "an ACL2 event that may not stand in this file", NOV);
}

void load_core_text(const unsigned char *text, size_t size, CoreTextKind kind, int file)
{
    const unsigned char *p, *start, *end = text + size;
    long line = 1;
    int permissive = 0;
    set_current_package(-1);
    for (p = text; ; ) {
        long event_line;
        start = skip_space(p, end, &line);
        event_line = line;
        set_place(file, line);
        if (start == end)
            break;
        if (*start != '\n' && (*start < 32 || *start > 126))
            stop(S_INPUT, "not in the format: a byte that is neither a line feed nor from 32 to 126", NOV);
        if (start == p && p != text)
            stop(S_INPUT, "not in the format: two forms with no whitespace between them", NOV);
        if (*start != '(')
            stop(S_INPUT, "not in the format: a form must begin with '('", NOV);
        p = form_end(start, end, &line);
        if (p == NULL)
            stop(S_INPUT, "not in the format: a form that the text ends before it is finished", NOV);
        load_core_event(start, p, kind, file, event_line, &permissive);
    }
    set_place(-1, 0);
}

void load_ground(void)
{
    static const unsigned char text[] = {
#include "ground-data.h"
    };
    load_core_text(text, sizeof text - 1, CORE_STARTUP, -1);
}
