// Exercise deep terms, long lists, independent API calls and file inputs.
"use strict";

const assert = require("assert");
const fs = require("fs");
const vm = require("vm");
const {execFileSync} = require("child_process");

const engine = process.argv[2] || "node";
const depth = 14000;
const width = 80000;
const nil = "COMMON-LISP::NIL";
const truth = "COMMON-LISP::T";
const x = "ACL2::X";
const y = "ACL2::Y";
const a = "ACL2::";
const form = (...items) => "(" + items.join(" ") + ")";
const quote = value => form("COMMON-LISP::QUOTE", value);
const ruleClasses = "KEYWORD::RULE-CLASSES";
const reserve = name => form("defmacro", name, nil, nil);
const equal = (left, right) => form("COMMON-LISP::EQUAL", left, right);
const car = value => form("COMMON-LISP::CAR", value);
const nest = term => "(COMMON-LISP::CAR ".repeat(depth) + term + ")".repeat(depth);
const source = fs.readFileSync("checker-js/check.js", "ascii");
const ground = fs.readFileSync("spec/ground.txt", "latin1");
const statements = [], proofs = [];

function axiom(name, term) {
    statements.push(form("defaxiom", a + name, term, ruleClasses, nil));
}

function prove(name, term, ...steps) {
    statements.push(form("defthm", a + name, term, ruleClasses, nil));
    proofs.push(form("theorem", a + name), ...steps, "(qed)");
}

function computed(name, term, result) {
    prove(name, equal(term, quote(result)), form("compute", term));
}

const deepDatum = "(1 ".repeat(depth) + "2" + ")".repeat(depth);
const longList = "(" + "0 ".repeat(width - 1) + "0)";
computed("STRESS-DATA", equal(quote(deepDatum), quote(deepDatum)), truth);
computed("STRESS-LIST", equal(quote(longList), quote(longList)), truth);

const nestedTerm = nest(x);
const nestedAfter = nest(y);
const lambda = form(form("COMMON-LISP::LAMBDA", form(x), nestedTerm), y);
prove("STRESS-BETA", equal(lambda, nestedAfter), form("beta", lambda));
axiom("STRESS-EQUALITY", equal(x, y));
axiom("STRESS-BEFORE", nestedTerm);
prove("STRESS-SUBSTITUTE", nestedAfter, "(fact ACL2::STRESS-EQUALITY)", "(fact ACL2::STRESS-BEFORE)",
    "(substitute 1 2 1" + " 1".repeat(depth) + ")");

axiom("STRESS-ORDINAL", form(a + "O-P", x));
axiom("STRESS-DECREASES", form(a + "O<", car(x), x));
const selfCall = form(a + "STRESS-FUNCTION", car(x));
statements.push(form("defun", a + "STRESS-FUNCTION", form(x),
    form("COMMON-LISP::DECLARE", form("ACL2::XARGS", "KEYWORD::RULER-EXTENDERS", "KEYWORD::ALL")),
    nest(selfCall)));
proofs.push("(measure ACL2::STRESS-FUNCTION ACL2::X)", "(fact ACL2::STRESS-ORDINAL)", "(qed)",
    "(fact ACL2::STRESS-DECREASES)", "(qed)");

// The same statements and proofs are checked twice: as canonical text, and
// with a line feed, a comment, a line feed and indentation in place of every
// space inside a form and between two forms.
const laidOut = text => text.split(" ").join("\n  ; a comment\n  ");
const layouts = [
    ["", statements.join("\n") + "\n", proofs.join("\n") + "\n"],
    ["; An empty library.\n", laidOut(statements.join(" ")), laidOut(proofs.join(" "))]
];
// Temporary files go under build/, or under BOYMOO_SCRATCH, which the commit
// suite (suite/README.md) sets.
const base = (process.env.BOYMOO_SCRATCH || "build").replace(/\/$/, "");
fs.mkdirSync(base, {recursive: true});
const scratch = fs.mkdtempSync(base + "/checker-js-stress-");
try {
    const files = ["library", "statements", "proofs"].map(name => scratch + "/" + name);
    for (const texts of layouts) {
        texts.forEach((text, index) => {
            fs.writeFileSync(files[index], text, "ascii");
        });
        const verdict = execFileSync("sh", ["checker-js/check.sh", ...files, engine], {encoding: "utf8"});
        assert.strictEqual(verdict, "provisional skipped 0 assumed 4 given-definitions 0 given-facts 0\n");
    }
} finally {
    fs.rmSync(scratch, {recursive: true, force: true});
}

const context = vm.createContext({});
vm.runInContext(source, context);
const check = context.checkBoymoo;
assert.strictEqual(check(ground, "", form("defpkg", '"DYNAMIC"', quote(nil)) + "\n", ""), "accepted\n");
assert.match(check(ground, "", form("defpkg", '"P\xE9"', quote(nil)), ""), /^rejected statements 1\n/);
assert.match(check(ground, "", reserve("COMMON-LISP::STRESS-MACRO"), ""), /^rejected statements 1\n/);
assert.match(check(ground, "", form("defun", a + "STRESS-DECLARATION", form(x),
    form("COMMON-LISP::DECLARE", form(a + "XARGS", "KEYWORD::VERIFY-GUARDS", '"never"')), x), ""),
    /^rejected statements 1\n/);
const undeclaredWitness = "(encapsulate (((ACL2::STRESS-WITNESS COMMON-LISP::*) ACL2::=> COMMON-LISP::*)) " +
    "(ACL2::LOCAL (COMMON-LISP::DEFUN ACL2::STRESS-WITNESS (ACL2::X) (ACL2::UNKNOWN-WITNESS-FUNCTION ACL2::X))))";
assert.match(check(ground, "", undeclaredWitness, ""), /^rejected statements 1\n/);
const guardedSignature = "(encapsulate (((ACL2::STRESS-GUARDED COMMON-LISP::*) ACL2::=> COMMON-LISP::* " +
    "KEYWORD::FORMALS (ACL2::X) KEYWORD::GUARD (COMMON-LISP::STRINGP ACL2::X))) " +
    "(ACL2::LOCAL (COMMON-LISP::DEFUN ACL2::STRESS-GUARDED (ACL2::X) ACL2::X)))";
assert.strictEqual(check(ground, "", guardedSignature, ""), "accepted\n");
assert.match(check(ground, "", guardedSignature.replace("KEYWORD::GUARD", "KEYWORD::FORMALS"), ""),
    /^rejected statements 1\n/);
assert.match(check(ground, "", reserve("DYNAMIC::X") + "\n", ""), /^rejected statements 1\n/);
assert.strictEqual(check(ground, "", "", ""), "accepted\n");
assert.strictEqual(check(ground, "", reserve("ACL2::X"), ""), "accepted\n");
assert.match(check(ground, "", reserve("ACL2::X") + "\n" + reserve("X") + "\n", ""), /^rejected statements 2\n/);
assert.strictEqual(check(ground, "", "", "", ""), "accepted\n");
assert.match(check(ground, "", "", "", "(skip ACL2::X)\n"), /^rejected library-proofs 1\n/);
assert.throws(() => check("", "", "", ""), /Invalid ground theory/);
assert.match(check(ground, "", form("defun", a + "BINARY-APPEND", nil, quote(nil)), ""),
    /^rejected statements 1\n/);

const countFormal = a + "INPUT-ARITY";
const mvListGround = ground + "\n" + form("defun", a + "MV-LIST", form(countFormal, x),
    form("COMMON-LISP::DECLARE", form("COMMON-LISP::IGNORABLE", countFormal)), x) + "\n";
const producerName = a + "STRESS-RESULTS";
const producer = form("defun", producerName, form(x), form(a + "MV", x, x));
const resultCall = form(producerName, x);
const sourceList = form(a + "MV-LIST", quote("2"), resultCall);
const marker = a + "BOYMOO-MV-LIST-DATA";
const markedList = form(form("COMMON-LISP::LAMBDA", form(marker), marker), sourceList);
for (const [body, translated] of [[sourceList, sourceList], [markedList, resultCall]]) {
    const name = a + "STRESS-RESULT-LIST", theorem = a + "STRESS-RESULT-LIST-EQUATION";
    const definition = form("defun", name, form(x), body);
    const formula = form("defthm", theorem, equal(form(name, x), body), ruleClasses, nil);
    const certificate = [form("theorem", theorem), form("fact", name),
        form("subsume", "1", equal(form(name, x), translated)), "(qed)"].join("\n");
    assert.strictEqual(check(mvListGround, "", [producer, definition, formula].join("\n"), certificate), "accepted\n");
}

const commuteName = a + "COMMUTATIVITY-2-OF-+";
const plus = (left, right) => form(a + "BINARY-+", left, right);
const z = a + "Z";
const commute = form("defthm", commuteName, equal(plus(x, plus(y, z)), plus(y, plus(x, z))), ruleClasses, nil);
const header = form("theorem", commuteName);
const commuteProof = [header, "(fact ACL2::COMMUTATIVITY-OF-+)",
    "(instantiate 1 ((ACL2::X ACL2::Y) (ACL2::Y ACL2::X)))", "(fact ACL2::ASSOCIATIVITY-OF-+)",
    "(instantiate 3 ((ACL2::X ACL2::Y) (ACL2::Y ACL2::X)))", "(substitute 2 4 1 1 1)",
    "(substitute 3 5 1 1)", "(qed)"].join("\n");
assert.strictEqual(check(ground, commute, "", "", commuteProof, true), "accepted\n");
assert.match(check(ground, commute, "", "", [header, form("fact", commuteName), "(qed)"].join("\n"), true),
    /^rejected library-proofs 2\n/);
assert.match(check(ground, commute, "", "", commuteProof), /^rejected library 1\n/);

// Give the internal witness and call checks exact arities beyond the range
// of a written ACL2 signature. These records are synthetic test data.
const synthetic = source.replace('        case "encapsulate":',
    '        case "constrain": return form;\n        case "encapsulate":');
assert.notStrictEqual(synthetic, source);
const checkSynthetic = vm.runInNewContext(synthetic + "\ncheckBoymoo;", {});
const largeArity = "9007199254740992", nextArity = "9007199254740993";
const witnessLibrary = form("constrain", form(form(a + "C-LARGE-WITNESS", largeArity),
    form(a + "C-OTHER-WITNESS", nextArity)), nil);
const witnessStatements = [form("defaxiom", a + "C-A", quote(truth), ruleClasses, nil),
    form("constrain", form(form(a + "C-FN", largeArity)), form(form(a + "C-CLAUSE", quote(truth))))].join("\n");
for (const [witness, expected] of [
    ["C-LARGE-WITNESS", "provisional skipped 0 assumed 1 given-definitions 0 given-facts 0"],
    ["C-OTHER-WITNESS", "rejected proofs 1"]
]) {
    const certificate = [form("witness", a + "C-FN", a + witness), form("fact", a + "C-A"), "(qed)"].join("\n");
    assert.strictEqual(checkSynthetic(ground, witnessLibrary, witnessStatements, certificate).split("\n")[0], expected);
}
const badLargeCall = form("constrain", form(form(a + "C-FN", nextArity)),
    form(form(a + "C-CONSTRAINT", form(a + "C-FN", x))));
assert.match(checkSynthetic(ground, "", badLargeCall, ""), /^rejected statements 1\n/);

async function browserAdapter() {
    const elements = {
        inputs: {addEventListener(name, handler) { this[name] = handler; }},
        check: {},
        verdict: {textContent: ""},
        ground: {files: [fs.readFileSync("spec/ground.txt")]},
        library: {files: []},
        statements: {files: [fs.readFileSync("spec/example/statements.txt")]},
        proofs: {files: [fs.readFileSync("spec/example/proofs.txt")]},
        "library-proofs": {files: []}
    };
    class FileReader {
        readAsArrayBuffer(bytes) {
            this.result = bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.byteLength);
            setImmediate(() => this.onload());
        }
    }
    context.document = {getElementById: id => elements[id]};
    context.FileReader = FileReader;
    vm.runInContext(fs.readFileSync("checker-js/check-page.js", "utf8"), context);
    elements.inputs.submit({preventDefault() {}});
    await new Promise(resolve => setImmediate(resolve));
    assert.strictEqual(elements.verdict.textContent, "accepted\n");
    assert.strictEqual(elements.check.disabled, false);
    elements.statements.files = [Buffer.from([0, 10])];
    elements.inputs.submit({preventDefault() {}});
    await new Promise(resolve => setImmediate(resolve));
    assert.match(elements.verdict.textContent, /^rejected statements 1\n/);
    // Bytes from 128 to 255 between bars reach the checker one byte to one
    // character, as no decoding of UTF-8 would give them.
    elements.statements.files = [Buffer.from(reserve("ACL2::|\xC8\xFF|") + "\n", "latin1")];
    elements.proofs.files = [];
    elements.inputs.submit({preventDefault() {}});
    await new Promise(resolve => setImmediate(resolve));
    assert.strictEqual(elements.verdict.textContent, "accepted\n");
}

browserAdapter().then(() => {
    process.stdout.write("all stress tests passed (" + depth + " levels, " + width + " elements)\n");
}).catch(error => {
    process.stderr.write(error.stack + "\n");
    process.exitCode = 1;
});
