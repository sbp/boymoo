// This tool takes exported statements and writes the skips for a book.
"use strict";

const fs = require("fs");

// The text of one part of a symbol: as itself if it is not empty and every
// character is plain, and otherwise between bars, with a bar or a backslash
// after a backslash (spec/formats.md, section 2).
function partText(part) {
    return /^[A-Z0-9\-+*/<=>!?$%&_^~.@]+$/.test(part) ? part : "|" + part.replace(/[|\\]/g, "\\$&") + "|";
}

// The characters of a part or a string as written, without its delimiters
// and escapes.
function decode(written) {
    return /^["|]/.test(written) ? written.slice(1, -1).replace(/\\(.)/g, "$1") : written;
}

// The package name and the name of a symbol written with its package.
function symbolParts(written) {
    let end = 0;
    if (written[0] === "|") {
        end = 1;
        while (written[end] !== "|") {
            end += written[end] === "\\" ? 2 : 1;
        }
        end += 1;
    } else {
        end = written.indexOf("::");
    }
    return [decode(written.slice(0, end)), decode(written.slice(end + 2))];
}

// Splits a text of ACL2 Core into its forms and returns the canonical text
// of each (spec/formats.md, sections 1 and 2): every run of whitespace, which
// is spaces, line feeds and comments, becomes one space, none is kept before
// or after a form, an in-package statement sets the current package and is
// dropped, and a symbol written without its package is written with it.
// PACKAGES maps the name of each package declared so far to whether it is
// hidden and to the canonical texts of its imports by name; the package and
// hidden-package statements of the text are added to it as they are read.
// A run of plain characters with no package that is like a number is an
// error, as it is for a checker. The atoms are otherwise taken as written: a
// checker reads the same text and rejects any atom that is not in the format.
function canonicalForms(text, packages = new Map()) {
    const forms = [];
    let position = 0, current = null;

    function whitespace() {
        const begin = position;
        while (position < text.length) {
            const byte = text[position];
            if (byte === " " || byte === "\n") {
                position += 1;
            } else if (byte === ";") {
                const end = text.indexOf("\n", position);
                position = end < 0 ? text.length : end;
            } else {
                break;
            }
        }
        return position > begin;
    }

    // Passes over a string or a part between bars, in which a backslash
    // stands before the delimiter or a backslash and every other byte is a
    // character.
    function delimited(delimiter) {
        position += 1;
        while (position < text.length && text[position] !== delimiter) {
            position += text[position] === "\\" ? 2 : 1;
        }
        if (position >= text.length) {
            throw new Error("Unterminated string or symbol part in a form");
        }
        position += 1;
    }

    function isNumber(atom) {
        const match = /^(-?)(0|[1-9][0-9]*)(?:\/([1-9][0-9]*))?$/.exec(atom);
        if (!match || (match[1] && match[2] === "0")) {
            return false;
        }
        if (match[3] === undefined) {
            return true;
        }
        let a = BigInt(match[2]), b = BigInt(match[3]);
        while (b) {
            [a, b] = [b, a % b];
        }
        return match[2] !== "0" && match[3] !== "1" && a === 1n;
    }

    // Passes over an atom, and returns the canonical text of a symbol written
    // without its package, or null for any other atom; inList says that the
    // atom is inside a list.
    function atom(inList) {
        const start = position;
        let qualified = false;
        if (text[position] === '"') {
            delimited('"');
            return null;
        }
        if (text.startsWith("#C(", position)) {
            position = text.indexOf(")", position) + 1;
            if (position === 0) {
                throw new Error("Unterminated complex rational in a form");
            }
            return null;
        }
        if (text[position] === "#") {
            position += 3;
            return null;
        }
        while (position < text.length && !" \n();".includes(text[position])) {
            if (text[position] === "|") {
                delimited("|");
            } else if (text.startsWith("::", position)) {
                qualified = true;
                position += 2;
            } else {
                position += 1;
            }
        }
        const written = text.slice(start, position);
        if (position === start) {
            throw new Error("Expected a datum in a form");
        }
        if (qualified) {
            const pkg = packages.get(symbolParts(written)[0]);
            if (pkg && pkg.hidden) {
                throw new Error("A symbol in a hidden package: " + written);
            }
            return null;
        }
        if (isNumber(written) || (inList && written === ".")) {
            return null;
        }
        if (written[0] !== "|" && ((/[0-9]/.test(written) && /^[0-9+\-.^_]/.test(written)) ||
                /^\.+$/.test(written))) {
            throw new Error("A run of plain characters that is like a number: " + written);
        }
        if (current === null) {
            throw new Error("A symbol without its package, and no current package: " + written);
        }
        const name = decode(written);
        return packages.get(current).imports.get(name) || partText(current) + "::" + partText(name);
    }

    // Records the package of a package or hidden-package statement, or sets
    // the current package for an in-package statement, which is dropped.
    function statement(form) {
        if (form.startsWith("(defpkg ")) {
            const data = readCanonicalForm(form);
            const symbols = data[2][1];
            const imports = new Map();
            for (const item of Array.isArray(symbols) ? symbols : []) {
                imports.set(symbolParts(item)[1], item);
            }
            packages.set(decode(data[1]), {hidden: data.length === 6, imports});
        } else if (form.startsWith("(in-package ")) {
            const name = decode(readCanonicalForm(form)[1]);
            if (!packages.has(name) || packages.get(name).hidden) {
                throw new Error("An in-package statement names a package that does not exist or is hidden");
            }
            current = name;
            return false;
        }
        return true;
    }

    whitespace();
    while (position < text.length) {
        if (text[position] !== "(") {
            throw new Error("Expected a form at byte " + position);
        }
        const pieces = [];
        let segment = position, depth = 0;
        do {
            const byte = text[position];
            if (byte === "(") {
                depth += 1;
                position += 1;
                if (" \n;".includes(text[position])) {
                    throw new Error("Whitespace after an opening parenthesis at byte " + position);
                }
                if (depth === 1) {
                    if (text.startsWith("ACL2::", position)) {
                        pieces.push(text.slice(segment, position));
                        position += 6;
                        segment = position;
                    }
                    while (position < text.length && /[a-z-]/.test(text[position])) {
                        position += 1;
                    }
                }
            } else if (byte === ")") {
                depth -= 1;
                position += 1;
            } else if (byte === " " || byte === "\n" || byte === ";") {
                const begin = position;
                whitespace();
                if (text[position] === ")") {
                    throw new Error("Whitespace before a closing parenthesis at byte " + position);
                }
                if (position !== begin + 1 || byte !== " ") {
                    pieces.push(text.slice(segment, begin), " ");
                    segment = position;
                }
            } else if (position >= text.length) {
                throw new Error("A form is unfinished at the end of the text");
            } else {
                const begin = position, symbol = atom(depth > 1);
                if (symbol !== null) {
                    pieces.push(text.slice(segment, begin), symbol);
                    segment = position;
                }
            }
        } while (depth > 0);
        pieces.push(text.slice(segment, position));
        const form = pieces.length === 1 ? pieces[0] : pieces.join("");
        if (statement(form)) {
            forms.push(form);
        }
        if (!whitespace() && position < text.length) {
            throw new Error("Expected whitespace between two forms at byte " + position);
        }
    }
    return forms;
}

// Reads the canonical text of a form into nested arrays of atom texts.
function readCanonicalForm(text) {
    const lists = [];
    let position = 0;
    while (position < text.length) {
        const byte = text[position];
        if (byte === " ") {
            position += 1;
        } else if (byte === "(") {
            lists.push([]);
            position += 1;
        } else if (byte === ")") {
            const form = lists.pop();
            position += 1;
            if (!lists.length) {
                return form;
            }
            lists[lists.length - 1].push(form);
        } else {
            const start = position;
            if (text.startsWith("#C(", position)) {
                const end = text.indexOf(")", position);
                if (end < 0) {
                    throw new Error("Unterminated complex rational in a form");
                }
                position = end + 1;
            } else if (text.startsWith("#\\", position)) {
                position += 3;
            } else {
                let delimiter = "";
                while (position < text.length) {
                    const current = text[position];
                    if (delimiter) {
                        position += current === "\\" ? 2 : 1;
                        if (current === delimiter) {
                            delimiter = "";
                        }
                    } else if (current === " " || current === "(" || current === ")") {
                        break;
                    } else {
                        if (current === '"' || current === "|") {
                            delimiter = current;
                        }
                        position += 1;
                    }
                }
            }
            lists[lists.length - 1].push(text.slice(start, position));
        }
    }
    throw new Error("Expected a form");
}

function definition(form) {
    return [form[1], form[2], form[form.length - 1]];
}

function callsDefinedFunction(definitions) {
    const names = new Set(definitions.map(definition => definition[0]));
    const pending = definitions.map(definition => definition[2]);
    while (pending.length) {
        const term = pending.pop();
        if (!Array.isArray(term) || term[0] === "COMMON-LISP::QUOTE") {
            continue;
        }
        const operator = term[0];
        if (names.has(operator)) {
            return true;
        }
        if (operator === "ACL2::RETURN-LAST" && Array.isArray(term[1]) &&
                term[1][0] === "COMMON-LISP::QUOTE" && term[1][1] === "ACL2::MBE1-RAW") {
            pending.push(term[3]);
            continue;
        }
        if (operator === "COMMON-LISP::LET" && Array.isArray(term[1]) && Array.isArray(term[1][0])) {
            pending.push(term[1][0][1], term[2]);
            continue;
        }
        if (operator === "ACL2::MV-LET") {
            pending.push(term[2], term[term.length - 1]);
            continue;
        }
        if (Array.isArray(operator)) {
            pending.push(operator[2]);
        }
        for (let argument = 1; argument < term.length; argument += 1) {
            pending.push(term[argument]);
        }
    }
    return false;
}

// The records of ACL2::*BOYMOO-INITIAL-UPGRADES* among the canonical texts
// of the ground theory's forms: each the event arguments, the ruler
// extenders and the definitions of the group, each [name, formals, body].
function upgradesOf(groundForms) {
    for (const text of groundForms) {
        const form = readCanonicalForm(text);
        if (form[0] === "defconst" && form[1] === "ACL2::*BOYMOO-INITIAL-UPGRADES*" &&
                Array.isArray(form[2]) && form[2][0] === "COMMON-LISP::QUOTE") {
            return Array.isArray(form[2][1]) ? form[2][1] : [];
        }
    }
    return [];
}

// The skips for a book, given the canonical texts of the forms of its
// library, the packages that the ground theory and the library declare, the
// text of its statements, and the reclassification records of the ground
// theory. A statement that is the same as an earlier one, the same canonical
// text, takes no entry. A verify-termination statement is judged as the
// definitions of the record whose arguments are its own.
function skips(libraryForms, packages, book, upgrades = []) {
    const seen = new Set(libraryForms);
    const entries = [];
    for (const text of canonicalForms(book, new Map(packages))) {
        if (seen.has(text)) {
            continue;
        }
        seen.add(text);
        const form = readCanonicalForm(text);
        let definitions;
        if (form[0] === "defthm") {
            entries.push(form[1]);
        } else if (form[0] === "defun") {
            definitions = [definition(form)];
        } else if (form[0] === "mutual-recursion") {
            definitions = form.slice(1).map(definition);
        } else if (form[0] === "encapsulate" && form.some(event =>
                Array.isArray(event) && event[0] === "ACL2::DEFTHM")) {
            entries.push(form[1][0][0][0]);
        } else if (form[0] === "verify-termination") {
            const args = JSON.stringify(form.slice(1));
            const record = upgrades.find(entry => JSON.stringify(entry[0]) === args);
            if (record) {
                definitions = record.slice(2);
            }
        }
        if (definitions) {
            if (callsDefinedFunction(definitions)) {
                entries.push(definitions[0][0]);
            }
        }
    }
    return entries.map(name => "(skip " + name + ")\n").join("");
}

module.exports = skips;
skips.canonicalForms = canonicalForms;
skips.upgradesOf = upgradesOf;

if (require.main === module) {
    if (process.argv.length !== 4) {
        process.stderr.write("Usage: node checker-js/skips.js LIBRARY STATEMENTS\n");
        process.exitCode = 2;
    } else {
        const packages = new Map();
        const ground = canonicalForms(fs.readFileSync("spec/ground.txt", "latin1"), packages);
        const library = canonicalForms(fs.readFileSync(process.argv[2], "latin1"), packages);
        const book = fs.readFileSync(process.argv[3], "latin1");
        process.stdout.write(skips(library, packages, book, upgradesOf(ground)));
    }
}
