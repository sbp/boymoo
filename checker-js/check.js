"use strict";

function checkBoymoo(ground, library, statements, proofs, libraryProofs, startupAudit) {
    var PAIR = 1, SYMBOL = 2, STRING = 3, RATIONAL = 4, COMPLEX = 5, CHARACTER = 6;
    var limit = 67108864, over = limit + 1;
    var maxExact = 9007199254740991;
    var base = 10000000, digitsPerLimb = 7, one = [1];
    var zero = rational(0, [], one);
    var serial = 0, place;
    var packages = table(), symbols = table(), names = table(), functions = table();
    var primitives = table(), specials = table(), facts = table(), stringFacts = table();
    var upgrades = table(), groundClauses = [];
    var seen = table();
    var bogusMutualRecursion = false;
    var skipped = 0, assumed = 0, givenDefinitions = 0, givenFacts = 0;
    var cl = "COMMON-LISP", acl2 = "ACL2", keyword = "KEYWORD";
    var nil = symbol(cl, "NIL"), truth = symbol(cl, "T");
    var quote = symbol(cl, "QUOTE"), lambda = symbol(cl, "LAMBDA");
    var consSymbol = symbol(cl, "CONS"), mv = symbol(acl2, "MV");
    var mvList = symbol(acl2, "MV-LIST"), mvListData = symbol(acl2, "BOYMOO-MV-LIST-DATA");
    var synp = symbol(acl2, "SYNP"), synpData = symbol(acl2, "BOYMOO-SYNP-DATA");
    var letSymbol = symbol(cl, "LET"), mvLet = symbol(acl2, "MV-LET");
    var stateSymbol = symbol(acl2, "STATE"), hide = symbol(acl2, "HIDE");
    var ignore = symbol(cl, "IGNORE"), ignorable = symbol(cl, "IGNORABLE");
    var equal = symbol(cl, "EQUAL"), not = symbol(cl, "NOT"), ifSymbol = symbol(cl, "IF");
    var listSymbol = symbol(cl, "LIST"), implies = symbol(acl2, "IMPLIES");
    var ord = symbol(acl2, "O-P"), lessOrd = symbol(acl2, "O<");
    var countFunction = symbol(acl2, "ACL2-COUNT"), countVariable = symbol(acl2, "X");
    var returnLast = symbol(acl2, "RETURN-LAST"), mbeRaw = symbol(acl2, "MBE1-RAW");
    var all = symbol(keyword, "ALL"), lambdas = symbol(keyword, "LAMBDAS");
    var pkgImports = symbol(acl2, "PKG-IMPORTS"), witnessName = "ACL2-PKG-WITNESS";
    var star = symbol(cl, "*"), orSymbol = symbol(cl, "OR");
    var primitiveArities = symbol(acl2, "*BOYMOO-PRIMITIVE-ARITIES*");
    var commonLispSpecials = symbol(acl2, "*COMMON-LISP-SPECIALS-AND-CONSTANTS*");
    var initialNames = symbol(acl2, "*BOYMOO-INITIAL-NAMES*");
    var initialUpgrades = symbol(acl2, "*BOYMOO-INITIAL-UPGRADES*");
    var initialNameOnly = {};
    var declaration = symbol(cl, "DECLARE"), xargs = symbol(acl2, "XARGS");
    var nativeDefun = symbol(cl, "DEFUN"), nativeDefthm = symbol(acl2, "DEFTHM");
    var rulerExtenders = symbol(keyword, "RULER-EXTENDERS");
    var ruleClasses = symbol(keyword, "RULE-CLASSES"), strengthen = symbol(keyword, "STRENGTHEN");
    var wellFoundedRelation = symbol(keyword, "WELL-FOUNDED-RELATION");
    var signatureFormals = symbol(keyword, "FORMALS"), signatureGuard = symbol(keyword, "GUARD");
    var quotedNil, quotedTrue, oneIndex = integer(1);
    var plain = [];
    var plainAlphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-+*/<=>!?$%&_^~.@";
    var i;

    nil.length = 0;
    names[nil.id] = names[truth.id] = true;
    quotedNil = quoted(nil);
    quotedTrue = quoted(truth);
    for (i = 0; i < plainAlphabet.length; i += 1) {
        plain[plainAlphabet.charCodeAt(i)] = true;
    }

    function table() {
        return Object.create(null);
    }

    function need(condition, message) {
        if (!condition) {
            reject(message);
        }
    }

    // The diagnostic names the number of the form that fails and the line on
    // which the text that fails begins: the form, or the whitespace or the
    // in-package statement before it.
    function reject(message) {
        var lineNumber = 1, index = place.text.indexOf("\n");
        while (index >= 0 && index < place.start) {
            lineNumber += 1;
            index = place.text.indexOf("\n", index + 1);
        }
        message += " (form " + place.number + ", line " + lineNumber + ")";
        if (place.input === "ground") {
            throw {rejection: reject, text: "the ground theory could not be read\n" + message + "\n"};
        }
        throw {
            rejection: reject,
            text: "rejected " + place.input + " " + place.number + "\n" + message + "\n"
        };
    }

    function freshId() {
        if (serial === maxExact) {
            throw new RangeError("Too many data nodes");
        }
        serial += 1;
        return serial;
    }

    function symbol(pkg, name) {
        var entries = symbols[pkg];
        if (!entries) {
            entries = table();
            symbols[pkg] = entries;
        }
        if (!entries[name]) {
            entries[name] = {kind: SYMBOL, pkg: pkg, name: name, id: freshId(), size: 1};
        }
        return entries[name];
    }

    function string(value) {
        return {kind: STRING, value: value, size: 1};
    }

    function character(code) {
        return {kind: CHARACTER, value: code, size: 1};
    }

    // Sizes above the format limit share the value 'over'.
    function cons(car, cdr) {
        return {
            kind: PAIR, car: car, cdr: cdr, id: freshId(),
            size: Math.min(over, 1 + car.size + cdr.size),
            length: cdr.length >= 0 ? cdr.length + 1 : -1
        };
    }

    function list(items, tail) {
        var index;
        for (index = items.length - 1; index >= 0; index -= 1) {
            tail = cons(items[index], tail);
        }
        return tail;
    }

    function call(head, args) {
        return cons(head, list(args, nil));
    }

    function quoted(datum) {
        return call(quote, [datum]);
    }

    function items(datum) {
        need(datum && datum.length >= 0, "Expected a true list");
        var result = [];
        while (datum !== nil) {
            result.push(datum.car);
            datum = datum.cdr;
        }
        return result;
    }

    function isCall(datum, head, arity) {
        return datum.kind === PAIR && datum.car === head && datum.length === arity + 1;
    }

    function isQuote(datum, value) {
        return isCall(datum, quote, 1) && datum.cdr.car === value;
    }

    function isMbe(term) {
        return isCall(term, returnLast, 3) && isQuote(term.cdr.car, mbeRaw);
    }

    function clauseSize(clause) {
        var index, size = 0;
        for (index = 0; index < clause.length && size < over; index += 1) {
            size += clause[index].size;
        }
        return Math.min(over, size);
    }

    function sameDatum(left, right) {
        var stack = [left, right], compared;
        var key;
        while (stack.length) {
            right = stack.pop();
            left = stack.pop();
            if (left === right) {
                continue;
            }
            if (left.kind !== right.kind || left.size !== right.size) {
                return false;
            }
            switch (left.kind) {
            case PAIR:
                if (!compared) {
                    compared = table();
                }
                key = left.id + "," + right.id;
                if (!compared[key]) {
                    compared[key] = true;
                    stack.push(left.cdr, right.cdr, left.car, right.car);
                }
                break;
            case STRING:
            case CHARACTER:
                if (left.value !== right.value) {
                    return false;
                }
                break;
            case RATIONAL:
                if (!sameRational(left, right)) {
                    return false;
                }
                break;
            case COMPLEX:
                if (!sameRational(left.real, right.real) || !sameRational(left.imag, right.imag)) {
                    return false;
                }
                break;
            default:
                return false; // Distinct interned symbols.
            }
        }
        return true;
    }

    function sameClause(left, right) {
        var index;
        if (left.length !== right.length) {
            return false;
        }
        for (index = 0; index < left.length; index += 1) {
            if (!sameDatum(left[index], right[index])) {
                return false;
            }
        }
        return true;
    }

    // Magnitudes are little-endian limbs in base 10^7, with no high zero.
    // Each limb product together with its carries is below 2^53.
    function trim(magnitude) {
        while (magnitude.length && magnitude[magnitude.length - 1] === 0) {
            magnitude.pop();
        }
        return magnitude;
    }

    function compareMagnitude(left, right) {
        var index;
        if (left.length !== right.length) {
            return left.length - right.length;
        }
        for (index = left.length - 1; index >= 0; index -= 1) {
            if (left[index] !== right[index]) {
                return left[index] - right[index];
            }
        }
        return 0;
    }

    function addMagnitude(left, right) {
        var result = [], carry = 0, index, sum;
        var length = Math.max(left.length, right.length);
        for (index = 0; index < length; index += 1) {
            sum = (left[index] || 0) + (right[index] || 0) + carry;
            carry = Math.floor(sum / base);
            result.push(sum - carry * base);
        }
        if (carry) {
            result.push(carry);
        }
        return result;
    }

    function subtractMagnitude(left, right) {
        var result = [], borrow = 0, index, difference;
        for (index = 0; index < left.length; index += 1) {
            difference = left[index] - (right[index] || 0) - borrow;
            borrow = difference < 0 ? 1 : 0;
            result.push(difference + borrow * base);
        }
        return trim(result);
    }

    function multiplyMagnitude(left, right) {
        var result = [], index, j, carry, product;
        if (!left.length || !right.length) {
            return result;
        }
        for (index = 0; index < left.length; index += 1) {
            carry = 0;
            for (j = 0; j < right.length; j += 1) {
                product = left[index] * right[j] + (result[index + j] || 0) + carry;
                carry = Math.floor(product / base);
                result[index + j] = product - carry * base;
            }
            result[index + right.length] = carry;
        }
        return trim(result);
    }

    function divideByLimb(numerator, denominator) {
        var quotient = [], remainder = 0, index, part;
        for (index = numerator.length - 1; index >= 0; index -= 1) {
            part = remainder * base + numerator[index];
            quotient[index] = Math.floor(part / denominator);
            remainder = part - quotient[index] * denominator;
        }
        return {quotient: trim(quotient), remainder: remainder ? [remainder] : []};
    }

    function divideMagnitude(numerator, denominator) {
        var width = denominator.length, quotient = [];
        var factor, dividend, divisor, column, top, digit, remainder;
        var index, product, borrow, difference, carry, sum;
        if (compareMagnitude(numerator, denominator) < 0) {
            return {quotient: [], remainder: numerator};
        }
        if (width === 1) {
            return divideByLimb(numerator, denominator[0]);
        }

        // Normalize the leading divisor limb to at least half the base.
        // The leading two limbs estimate one quotient digit at a time.
        factor = Math.floor(base / (denominator[width - 1] + 1));
        dividend = multiplyMagnitude(numerator, [factor]);
        divisor = multiplyMagnitude(denominator, [factor]);
        dividend[numerator.length] = dividend[numerator.length] || 0;
        for (column = numerator.length - width; column >= 0; column -= 1) {
            top = dividend[column + width] * base + dividend[column + width - 1];
            digit = Math.min(base - 1, Math.floor(top / divisor[width - 1]));
            remainder = top - digit * divisor[width - 1];
            while (remainder < base &&
                    digit * divisor[width - 2] > remainder * base + dividend[column + width - 2]) {
                digit -= 1;
                remainder += divisor[width - 1];
            }
            borrow = 0;
            for (index = 0; index < width; index += 1) {
                product = digit * divisor[index] + borrow;
                borrow = Math.floor(product / base);
                difference = dividend[column + index] - (product - borrow * base);
                if (difference < 0) {
                    difference += base;
                    borrow += 1;
                }
                dividend[column + index] = difference;
            }
            top = dividend[column + width] - borrow;
            if (top < 0) {
                digit -= 1;
                carry = 0;
                for (index = 0; index < width; index += 1) {
                    sum = dividend[column + index] + divisor[index] + carry;
                    carry = Math.floor(sum / base);
                    dividend[column + index] = sum - carry * base;
                }
                top += carry;
            }
            dividend[column + width] = top;
            quotient[column] = digit;
        }
        return {
            quotient: trim(quotient),
            remainder: divideByLimb(dividend.slice(0, width), factor).quotient
        };
    }

    function gcd(left, right) {
        var remainder;
        while (right.length) {
            remainder = divideMagnitude(left, right).remainder;
            left = right;
            right = remainder;
        }
        return left;
    }

    function rational(sign, numerator, denominator) {
        return {kind: RATIONAL, sign: sign, n: numerator, d: denominator, size: 1};
    }

    function integer(value) {
        var magnitude = [], rest = Math.abs(value), next;
        while (rest) {
            next = Math.floor(rest / base);
            magnitude.push(rest - next * base);
            rest = next;
        }
        return value ? rational(value < 0 ? -1 : 1, magnitude, one) : zero;
    }

    function isInteger(value) {
        return value.kind === RATIONAL && compareMagnitude(value.d, one) === 0;
    }

    function natural(value) {
        var index, limb, result = 0;
        if (!isInteger(value) || value.sign < 0) {
            return -1;
        }
        for (index = value.n.length - 1; index >= 0; index -= 1) {
            limb = value.n[index];
            if (result > Math.floor((maxExact - limb) / base)) {
                return -1;
            }
            result = result * base + limb;
        }
        return result;
    }

    function sameRational(left, right) {
        return left.sign === right.sign && compareMagnitude(left.n, right.n) === 0 &&
            compareMagnitude(left.d, right.d) === 0;
    }

    function reduced(sign, numerator, denominator) {
        var common;
        if (!numerator.length) {
            return zero;
        }
        if (compareMagnitude(denominator, one) !== 0) {
            common = gcd(numerator, denominator);
            if (compareMagnitude(common, one) !== 0) {
                numerator = divideMagnitude(numerator, common).quotient;
                denominator = divideMagnitude(denominator, common).quotient;
            }
        }
        return rational(sign, numerator, denominator);
    }

    function negative(value) {
        return value.sign ? rational(-value.sign, value.n, value.d) : value;
    }

    function addRational(left, right) {
        if (!left.sign || !right.sign) {
            return left.sign ? left : right;
        }
        var a = multiplyMagnitude(left.n, right.d);
        var b = multiplyMagnitude(right.n, left.d);
        var denominator = multiplyMagnitude(left.d, right.d);
        if (left.sign === right.sign) {
            return reduced(left.sign, addMagnitude(a, b), denominator);
        }
        if (compareMagnitude(a, b) < 0) {
            return reduced(right.sign, subtractMagnitude(b, a), denominator);
        }
        return reduced(left.sign, subtractMagnitude(a, b), denominator);
    }

    function multiplyRational(left, right) {
        return reduced(left.sign * right.sign, multiplyMagnitude(left.n, right.n),
            multiplyMagnitude(left.d, right.d));
    }

    function divideRational(left, right) {
        return reduced(left.sign * right.sign, multiplyMagnitude(left.n, right.d),
            multiplyMagnitude(left.d, right.n));
    }

    function compareRational(left, right) {
        if (left.sign !== right.sign) {
            return left.sign - right.sign;
        }
        return left.sign * compareMagnitude(multiplyMagnitude(left.n, right.d),
            multiplyMagnitude(right.n, left.d));
    }

    function numberp(value) {
        return value.kind === RATIONAL || value.kind === COMPLEX;
    }

    function real(value) {
        return value.kind === COMPLEX ? value.real : fixedRational(value);
    }

    function imag(value) {
        return value.kind === COMPLEX ? value.imag : zero;
    }

    function fixedRational(value) {
        return value.kind === RATIONAL ? value : zero;
    }

    function complex(r, j) {
        return j.sign ? {kind: COMPLEX, real: r, imag: j, size: 1} : r;
    }

    function magnitude(text) {
        var result = [], end, start;
        if (text !== "0") {
            for (end = text.length; end > 0; end = start) {
                start = Math.max(0, end - digitsPerLimb);
                result.push(Number(text.slice(start, end)));
            }
        }
        return result;
    }

    // The number that a run of plain characters is the text of, or null when
    // it is the text of no integer and no fraction.
    function readRational(token) {
        var slash = token.indexOf("/");
        var numerator = slash < 0 ? token : token.slice(0, slash);
        var sign = 1, n, d = one, denominator;
        if (numerator.charAt(0) === "-") {
            sign = -1;
            numerator = numerator.slice(1);
        }
        if (!/^(0|[1-9][0-9]*)$/.test(numerator) || (sign < 0 && numerator === "0")) {
            return null;
        }
        n = magnitude(numerator);
        if (slash >= 0) {
            denominator = token.slice(slash + 1);
            if (!n.length || !/^[1-9][0-9]*$/.test(denominator) || denominator === "1") {
                return null;
            }
            d = magnitude(denominator);
            if (compareMagnitude(gcd(n, d), one) !== 0) {
                return null;
            }
        }
        return n.length ? rational(sign, n, d) : zero;
    }

    function exists(datum) {
        var pkg = packages[datum.pkg];
        return pkg && !pkg.hidden && !pkg.imported[datum.name];
    }

    // The text of one part of a symbol, as spec/formats.md, section 2, writes
    // it: as itself if it is not empty and every character is plain, and
    // otherwise between bars, with a bar or a backslash after a backslash.
    function partText(part) {
        var index, plainOnly = part.length > 0;
        for (index = 0; index < part.length && plainOnly; index += 1) {
            plainOnly = plain[part.charCodeAt(index)] === true;
        }
        return plainOnly ? part : "|" + part.replace(/[|\\]/g, "\\$&") + "|";
    }

    // An input is a text read one form at a time. Its fields are its name,
    // its text, the position where reading resumes, the number of forms read,
    // the position just after the last form or in-package statement, and the
    // current package, against which a symbol written without its package is
    // read. Each input starts with no current package.
    function input(name, text) {
        return {input: name, text: text, pos: 0, number: 0, end: -1, currentPackage: null,
            native: name !== "proofs" && name !== "library-proofs"};
    }

    // The place of a rejection: the input, the number of the form, and the
    // position in the text where what fails begins.
    function locate(source, number, start) {
        place = {input: source.input, number: number, text: source.text, start: start};
    }

    // The state of the reader while it reads one form: the text, the position
    // in it, the input, and the pieces of the form's canonical text, which is
    // collected only for the library and the statements. The canonical text
    // is the strings in pieces followed by the text of the form from pieceStart.
    var text = "", pos = 0, reading = null, pieces = null, pieceStart = 0;

    // Outside strings, parts between bars and characters, every byte is 10 or
    // from 32 to 126.
    function isByte(c) {
        return c === 10 || (c >= 32 && c <= 126);
    }

    function startsWhitespace(c) {
        return c === 32 || c === 10 || c === 59;
    }

    // Whitespace is a run of spaces, line feeds and comments. A comment runs
    // from a semicolon to the next line feed or to the end of the text. This
    // stops at the first byte that is not whitespace, which may be a byte of
    // a comment that no text may hold.
    function skipWhitespace() {
        var length = text.length, c;
        while (pos < length) {
            c = text.charCodeAt(pos);
            if (c === 32 || c === 10) {
                pos += 1;
            } else if (c === 59) {
                pos += 1;
                c = text.charCodeAt(pos);
                while (c >= 32 && c <= 126) {
                    pos += 1;
                    c = text.charCodeAt(pos);
                }
            } else {
                return;
            }
        }
    }

    function needByte() {
        need(pos < text.length, "The form is unfinished at the end of the input");
        need(isByte(text.charCodeAt(pos)), "A byte other than 10 or 32 to 126 outside a string, bars or a character");
    }

    // The whitespace that stands between two parts of a form. Its canonical
    // text is one space.
    function separator() {
        var begin = pos;
        needByte();
        need(startsWhitespace(text.charCodeAt(pos)), "Expected whitespace or a closing parenthesis");
        skipWhitespace();
        needByte();
        need(text.charCodeAt(pos) !== 41, "Whitespace before a closing parenthesis");
        if (pieces && (pos !== begin + 1 || text.charCodeAt(begin) !== 32)) {
            pieces.push(text.slice(pieceStart, begin), " ");
            pieceStart = pos;
        }
    }

    function plainRun() {
        var begin = pos;
        while (plain[text.charCodeAt(pos)]) {
            pos += 1;
        }
        needByte();
        need(pos > begin, "Expected a datum");
        return text.slice(begin, pos);
    }

    // The characters of a string or of a part between bars, from the opening
    // delimiter to the closing one. Each character is its own byte, any from
    // 0 to 255, except the delimiter and the backslash, which are written
    // after a backslash.
    function delimited(delimiter) {
        var chunks = [], begin, c, length = text.length;
        pos += 1;
        begin = pos;
        while (pos < length) {
            c = text.charCodeAt(pos);
            if (c === delimiter) {
                chunks.push(text.slice(begin, pos));
                pos += 1;
                return chunks.join("");
            }
            need(c <= 255, "A character that is not a byte");
            if (c === 92) {
                chunks.push(text.slice(begin, pos));
                c = text.charCodeAt(pos + 1);
                need(c === delimiter || c === 92, "A backslash before a character other than " +
                    String.fromCharCode(delimiter) + " or a backslash");
                begin = pos + 1;
                pos += 2;
            } else {
                pos += 1;
            }
        }
        reject("Unterminated string or symbol part");
    }

    function symbolPart() {
        var part, index;
        if (text.charCodeAt(pos) !== 124) {
            return plainRun();
        }
        part = delimited(124);
        for (index = 0; index < part.length; index += 1) {
            if (!plain[part.charCodeAt(index)]) {
                return part;
            }
        }
        need(!part.length, "Bars around a plain symbol part");
        return part;
    }

    // A symbol written without its package: the symbol of that name that
    // the current package imports, or else the one in the current package.
    function bareSymbol(name, begin) {
        var pkg = reading.currentPackage, item;
        need(pkg !== null, "A symbol without its package, and no current package: " + text.slice(begin, pos));
        item = intern(pkg, name);
        if (pieces) {
            pieces.push(text.slice(pieceStart, begin), partText(item.pkg) + "::" + partText(item.name));
            pieceStart = pos;
        }
        return item;
    }

    // Whether a run of plain characters that is not the text of a number is
    // one that no text may hold: one that holds a digit and begins with a
    // digit, +, -, ., ^ or _, or one made only of dots. ACL2 would read some
    // of these as numbers and refuses others, so none is a bare symbol.
    function numberLike(run) {
        return (/[0-9]/.test(run) && /^[0-9+\-.\^_]/.test(run)) || /^\.+$/.test(run);
    }

    function atom() {
        var c = text.charCodeAt(pos), begin = pos, part, item, r, j;
        if (c === 34) {
            return string(delimited(34));
        }
        if (c === 35) {
            if (text.charCodeAt(pos + 1) === 92) {
                c = text.charCodeAt(pos + 2);
                need(pos + 2 < text.length && c <= 255, "Expected a byte after #\\");
                j = text.charCodeAt(pos + 3);
                need(j === 32 || j === 10 || j === 59 || j === 41,
                    "A character must be followed by a space, a line feed, a semicolon or a closing parenthesis");
                pos += 3;
                return character(c);
            }
            need(text.substr(pos, 3) === "#C(", "Expected a character or complex rational");
            pos += 3;
            r = readRational(plainRun());
            need(r !== null && text.charCodeAt(pos) === 32, "Expected a rational and one space in a complex rational");
            pos += 1;
            j = readRational(plainRun());
            need(j !== null && j.sign && text.charCodeAt(pos) === 41, "Invalid complex rational");
            pos += 1;
            return complex(r, j);
        }
        part = symbolPart();
        if (text.charCodeAt(pos) === 58 && text.charCodeAt(pos + 1) === 58) {
            pos += 2;
            item = symbol(part, symbolPart());
            if (reading.input !== "ground" && !exists(item)) {
                reject("Symbol does not exist: " + text.slice(begin, pos));
            }
            return item;
        }
        if (c !== 124) {
            r = readRational(part);
            if (r !== null) {
                return r;
            }
            need(!numberLike(part), "A run of plain characters that is like a number or made only of dots: " + part);
        }
        return bareSymbol(part, begin);
    }

    // A datum, read with an explicit stack of the lists it is inside. Inside
    // a list, a dot between whitespace after an element is the dot of a dotted
    // list, and one datum, an atom, and the closing parenthesis follow it. A
    // dot anywhere else is an error, as every run made only of dots is.
    function datum() {
        var nesting = [], value, elements, tail;
        while (true) {
            while (text.charCodeAt(pos) === 40) {
                pos += 1;
                nesting.push([]);
            }
            value = atom();
            while (nesting.length) {
                elements = nesting[nesting.length - 1];
                elements.push(value);
                tail = nil;
                if (text.charCodeAt(pos) !== 41) {
                    separator();
                    if (text.charCodeAt(pos) !== 46 || !startsWhitespace(text.charCodeAt(pos + 1))) {
                        break;
                    }
                    pos += 1;
                    separator();
                    tail = atom();
                    need(tail !== nil && text.charCodeAt(pos) === 41,
                        "Expected an atom other than NIL as the final cdr, then a closing parenthesis");
                }
                pos += 1;
                value = list(elements, tail);
                nesting.pop();
            }
            if (!nesting.length) {
                return value;
            }
        }
    }

    // Reads the form that begins at pos, after the whitespace before it, and
    // returns its word and data.
    function readForm(source) {
        var wordStart, word, home, qualified = false, data = [], c = text.charCodeAt(pos);
        need(isByte(c), "A byte other than 10 or 32 to 126 between forms");
        need(c === 40, "Expected a form, which begins with an opening parenthesis");
        need(pos > source.end, "Expected whitespace between two forms");
        pos += 1;
        if (source.native && text.substr(pos, 6) === "ACL2::") {
            if (pieces) {
                pieces.push(text.slice(pieceStart, pos));
                pieceStart = pos + 6;
            }
            pos += 6;
            qualified = true;
        }
        wordStart = pos;
        c = text.charCodeAt(pos);
        while (isWordByte(c)) {
            pos += 1;
            c = text.charCodeAt(pos);
        }
        need(pos > wordStart, "Expected a format word");
        word = text.slice(wordStart, pos);
        if (source.native && !qualified && source.currentPackage !== null) {
            home = word === "defun" || word === "defmacro" || word === "in-package" ? cl : acl2;
            need(intern(source.currentPackage, word.toUpperCase()).pkg === home,
                "The form head does not name an ACL2 event in the current package");
        }
        while (text.charCodeAt(pos) !== 41) {
            separator();
            data.push(datum());
        }
        pos += 1;
        source.pos = source.end = pos;
        return {word: word, data: data};
    }

    function isWordByte(c) {
        return (c >= 97 && c <= 122) || c === 45;
    }

    // Passes over whitespace and in-package statements up to the next form
    // that is numbered, and says whether one remains. An in-package statement
    // sets the current package of its input to a package that exists and is
    // not hidden. It is not numbered: it belongs, like whitespace, to the
    // form after it, so an error in it is an error of that form, or of one
    // more form after the last.
    function skipToForm(source) {
        var form, pkg, head, end;
        text = source.text;
        reading = source;
        pos = source.pos;
        while (true) {
            skipWhitespace();
            source.pos = pos;
            if (pos === text.length) {
                return false;
            }
            if (text.charAt(pos) !== "(") {
                return true;
            }
            head = pos + 1;
            if (source.native && text.substr(head, 6) === "ACL2::") {
                head += 6;
            }
            end = head;
            while (isWordByte(text.charCodeAt(end))) {
                end += 1;
            }
            head = text.slice(head, end);
            if (head !== "in-package" && !(source.native &&
                    (head === "set-ignore-ok" || head === "set-irrelevant-formals-ok"))) {
                return true;
            }
            locate(source, source.number + 1, pos);
            pieces = null;
            form = readForm(source);
            if (head !== "in-package") {
                need(form.data.length === 1 && (form.data[0] === nil || form.data[0] === truth ||
                    form.data[0] === symbol(keyword, "WARN")), "Expected an ACL2 setting value");
                continue;
            }
            need(form.data.length === 1 && form.data[0].kind === STRING,
                "An in-package statement takes one datum, a string");
            pkg = packages[form.data[0].value];
            need(pkg !== undefined && !pkg.hidden, "An in-package statement names a package that does not exist or is hidden");
            source.currentPackage = form.data[0].value;
        }
    }

    // Reads the next numbered form of an input and returns its word and data,
    // or null when none remains. Each form owns the whitespace and the
    // in-package statements before it, so an error there is an error of that
    // form. With a table of admitted forms, a form that is the same as one
    // already in the table, the same word and equal data, is passed over.
    function nextForm(source, admitted) {
        var form, canonical;
        while (skipToForm(source)) {
            source.number += 1;
            locate(source, source.number, pos);
            pieces = admitted ? [] : null;
            pieceStart = pos;
            form = readForm(source);
            if (!admitted) {
                return form;
            }
            pieces.push(text.slice(pieceStart, pos));
            canonical = pieces.length === 1 ? pieces[0] : pieces.join("");
            pieces = null;
            if (form.word === "set-bogus-mutual-recursion-ok") {
                return form;
            }
            if (!admitted[canonical]) {
                admitted[canonical] = true;
                return form;
            }
        }
        return null;
    }

    // Whether a numbered form remains in an input.
    function remains(source) {
        return skipToForm(source);
    }

    function variable(datum) {
        if (datum.kind !== SYMBOL || datum === nil || datum === truth || datum.pkg === keyword) {
            return false;
        }
        var name = datum.name;
        return name.charAt(0) !== "&" && !(name.charAt(0) === "*" &&
            name.charAt(name.length - 1) === "*") &&
            (datum.pkg !== cl || (packages[acl2].imported[name] === datum && !specials[datum.id]));
    }

    function variableList(datum) {
        var allVariables = items(datum), scope = table(), index, v;
        for (index = 0; index < allVariables.length; index += 1) {
            v = allVariables[index];
            need(variable(v) && !scope[v.id], "Expected distinct variables");
            scope[v.id] = true;
        }
        return {items: allVariables, scope: scope};
    }

    function arity(value) {
        need(isInteger(value) && value.sign >= 0, "Expected a nonnegative integer arity");
        var count = natural(value);
        return count >= 0 ? count : value;
    }

    function sameArity(left, right) {
        return left === right || (typeof left === "object" && typeof right === "object" &&
            sameRational(left, right));
    }

    function checkTerm(root, scope, pending, findRecursiveCalls, requireCliqueCall, checked) {
        var stack = [root, scope, findRecursiveCalls], recursive = false, cliqueCall = false;
        var term, detect, operator, actuals, count, formals, executable;
        while (stack.length) {
            detect = stack.pop();
            scope = stack.pop();
            term = stack.pop();
            if (checked && !scope && term.id !== undefined) {
                if (checked[term.id]) {
                    continue;
                }
                checked[term.id] = true;
            }
            if (term.kind === SYMBOL) {
                need(variable(term) && (!scope || scope[term.id]), "Illegal or out-of-scope variable");
                continue;
            }
            need(term.kind === PAIR && term.length >= 0, "Expected a term that is a true list");
            operator = term.car;
            if (operator === quote) {
                need(term.length === 2, "QUOTE takes one datum");
                continue;
            }
            if (operator.kind === PAIR) {
                need(isCall(operator, lambda, 2), "Invalid lambda operator");
                formals = variableList(operator.cdr.car);
                count = formals.items.length;
                stack.push(operator.cdr.cdr.car, formals.scope, detect);
            } else {
                need(operator.kind === SYMBOL, "Expected a function name");
                count = pending ? pending[operator.id] : undefined;
                if (count === undefined) {
                    count = functions[operator.id];
                } else {
                    cliqueCall = true;
                    if (detect) {
                        recursive = true;
                    }
                }
            }
            need(term.length - 1 === count, "Unknown function or wrong number of arguments");
            executable = detect && isMbe(term) ? term.cdr.cdr : null;
            for (actuals = term.cdr; actuals !== nil; actuals = actuals.cdr) {
                stack.push(actuals.car, scope, detect && actuals !== executable);
            }
        }
        need(!requireCliqueCall || cliqueCall, "A member of MUTUAL-RECURSION calls none of its functions");
        return recursive;
    }

    function properSymbols(datum) {
        var result = items(datum), index;
        for (index = 0; index < result.length; index += 1) {
            need(result[index].kind === SYMBOL, "Expected a list of symbols");
        }
        return result;
    }

    function fields(datum, length) {
        need(datum && datum.length === length, "Wrong number of elements in a list");
        return items(datum);
    }

    function freshName(datum, isFunction, allowLisp, audit) {
        need(datum.kind === SYMBOL && datum.pkg !== keyword, "Name must be a symbol other than a keyword");
        if (audit) {
            need(names[datum.id] === initialNameOnly, "Name is outside the initial world or already installed");
        } else {
            need(!names[datum.id], "Name is already in use");
        }
        if (isFunction) {
            need(datum !== quote && (allowLisp || datum.pkg !== cl), "Illegal function name");
        }
        names[datum.id] = true;
    }

    function intern(pkg, name) {
        return packages[pkg].imported[name] || symbol(pkg, name);
    }

    function declarePackage(data, hidden, isGround, audit) {
        need(data.length === 2 && data[0].kind === STRING, "Expected a package name and imports");
        var name = data[0].value, earlier = packages[name], imports = properSymbols(data[1]);
        var index, previous, imported = table(), item;
        need(name.length && !/[a-z\xE0-\xF6\xF8-\xFF]/.test(name) &&
            name !== "LISP" && name.indexOf("ACL2_*1*_") !== 0,
            "Illegal package name");
        if ((isGround || audit) && earlier && !earlier.initial &&
                earlier.hidden === hidden && sameDatum(earlier.list, data[1])) {
            return;
        }
        need(!audit, "Package is outside the initial world");
        need(!earlier || (isGround && earlier.initial) ||
            (!hidden && earlier.hidden && sameDatum(earlier.list, data[1])),
            "Package is already declared with this visibility or with different imports");
        for (index = 0; index < imports.length; index += 1) {
            item = imports[index];
            need(exists(item), "Imported symbol does not exist");
            need(item.name !== witnessName && !imported[item.name], "Duplicate import or witness import");
            need(isGround || previous === undefined || previous < item.name,
                "Imports are out of order by name");
            imported[item.name] = item;
            previous = item.name;
        }
        packages[name] = {hidden: hidden, imported: imported, list: data[1]};
        if (!hidden && !isGround) {
            packageFact(name);
        }
    }

    function packageFact(name) {
        var rule = intern(acl2, name + "-PACKAGE");
        freshName(rule, false, false);
        facts[rule.id] = [call(equal, [call(pkgImports, [quoted(string(name))]),
            quoted(packages[name].list)])];
    }

    function prepareDefine(data, allowLisp, audit, mutual) {
        need(data.length >= 2, "Expected ruler-extenders and one or more definitions");
        var rulers = data[0], extenders = table(), pending = table();
        var definitions = [], known = [], definitionsFacts = [], recursive = false;
        var index, def, formals, fn;
        if (rulers !== all) {
            rulers = properSymbols(rulers);
            for (index = 0; index < rulers.length; index += 1) {
                extenders[rulers[index].id] = true;
            }
        }
        for (index = 1; index < data.length; index += 1) {
            def = fields(data[index], 3);
            fn = def[0];
            freshName(fn, true, allowLisp, audit);
            formals = variableList(def[1]);
            known.push(fn);
            pending[fn.id] = formals.items.length;
            definitions.push({fn: fn, formals: formals, body: def[2]});
        }
        for (index = 0; index < definitions.length; index += 1) {
            def = definitions[index];
            if (checkTerm(def.body, def.formals.scope, pending, true,
                    mutual && definitions.length > 1 && !bogusMutualRecursion)) {
                recursive = true;
            }
            definitionsFacts.push([def.fn, [call(equal, [call(def.fn, def.formals.items), def.body])]]);
        }
        return {
            entry: recursive ? "measure" : null, known: known,
            pending: pending, facts: definitionsFacts, definitions: definitions,
            allRulers: rulers === all, extenders: extenders
        };
    }

    function prepareConstrain(data, allowLisp, audit) {
        need(data.length === 2, "Expected function signatures and constraint formulas");
        var signatures = items(data[0]), formulas = items(data[1]);
        var known = [], pending = table(), newFacts = [], index, entry;
        need(signatures.length, "Expected at least one constrained function");
        for (index = 0; index < signatures.length; index += 1) {
            entry = fields(signatures[index], 2);
            freshName(entry[0], true, allowLisp, audit);
            known.push(entry[0]);
            pending[entry[0].id] = arity(entry[1]);
        }
        for (index = 0; index < formulas.length; index += 1) {
            entry = fields(formulas[index], 2);
            // ACL2's unnamed constraints have fresh certificate labels.
            freshName(entry[0], false, false, audit && names[entry[0].id] === initialNameOnly);
            checkTerm(entry[1], null, pending, false);
            newFacts.push([entry[0], [entry[1]]]);
        }
        return {
            entry: formulas.length ? "witness" : null,
            known: known, pending: pending, facts: newFacts
        };
    }

    function bind(formals, actuals) {
        var bindings = table(), index;
        for (index = 0; index < formals.length; index += 1) {
            bindings[formals[index].id] = actuals[index];
        }
        return bindings;
    }

    function logicalCall(head, count, values, start) {
        var result, index, subject, identity, formals;
        if (head === mv && count >= 2) {
            result = quotedNil;
            for (index = count - 1; index >= 0; index -= 1) {
                result = call(consSymbol, [values[start + index], result]);
            }
            return result;
        }
        if (head === synp && count === 3) {
            subject = values[start + 2];
            identity = subject.car;
            if (subject.length === 2 && isCall(identity, lambda, 2)) {
                formals = identity.cdr.car;
                if (formals.length === 1 && formals.car === synpData && identity.cdr.cdr.car === synpData &&
                        isCall(subject.cdr.car, quote, 1)) {
                    values[start + 2] = subject.cdr.car;
                }
            }
        }
        return null;
    }

    function bindingIgnores(decl, formals) {
        var clauses = items(decl), ignored = table(), clause, i, j;
        need(clauses[0] === declaration, "Expected a binding declaration");
        for (i = 1; i < clauses.length; i += 1) {
            clause = items(clauses[i]);
            need(clause[0] === ignore || clause[0] === ignorable, "Unexpected binding declaration");
            for (j = 1; j < clause.length; j += 1) {
                need(formals.indexOf(clause[j]) >= 0, "Expected a declared binding");
                if (clause[0] === ignore) {
                    ignored[clause[j].id] = true;
                }
            }
        }
        return ignored;
    }

    function nativeBinding(term) {
        var args, bindings, binding, formals, body, ignored;
        if (isCall(term, letSymbol, 2)) {
            args = term.cdr;
            bindings = args.car;
            if (bindings.length === 1 && bindings.car.length === 2 && bindings.car.car === stateSymbol) {
                binding = bindings.car;
                return {formals: [stateSymbol], terms: [binding.cdr.car, args.cdr.car]};
            }
        } else if (isCall(term, mvLet, 3) || isCall(term, mvLet, 4)) {
            args = term.cdr;
            formals = properSymbols(args.car);
            need(formals.length >= 2, "MV-LET binds at least two variables");
            body = args.cdr.cdr.car;
            if (term.length === 5) {
                ignored = bindingIgnores(body, formals);
                body = args.cdr.cdr.cdr.car;
            }
            return {formals: formals, terms: [args.cdr.car, body], ignored: ignored};
        }
        return null;
    }

    function logicalVariables(term, bound) {
        var seen = table(), variables = [], stack = [term], args, i;
        for (i = 0; i < bound.length; i += 1) {
            seen[bound[i].id] = true;
        }
        while (stack.length) {
            term = stack.pop();
            if (term.kind === SYMBOL && term !== nil && term !== truth && !seen[term.id]) {
                seen[term.id] = true;
                variables.push(term);
            } else if (term.kind === PAIR && term.length > 0 && term.car !== quote) {
                args = items(term.cdr);
                for (i = args.length - 1; i >= 0; i -= 1) {
                    stack.push(args[i]);
                }
            }
        }
        return variables.reverse();
    }

    function logicalBinding(binding, value, body) {
        var formals = binding.formals, ignored = binding.ignored;
        var free = logicalVariables(body, formals), actuals = [value];
        var mvVar = mv, avoid, i, projections, mvNth, projection;
        if (formals.length > 1) {
            avoid = logicalVariables(value, []).concat(free);
            for (i = 0; avoid.indexOf(mvVar) >= 0; i += 1) {
                mvVar = symbol(acl2, "MV" + i);
            }
            mvNth = symbol(acl2, "MV-NTH");
            projections = [];
            for (i = 0; i < formals.length; i += 1) {
                projection = call(mvNth, [quoted(integer(i)), mvVar]);
                projections.push(ignored && ignored[formals[i].id] ? call(hide, [projection]) : projection);
            }
            body = call(call(lambda, [list(formals.concat(free), nil), body]), projections.concat(free));
            formals = [mvVar];
        }
        return call(call(lambda, [list(formals.concat(free), nil), body]), actuals.concat(free));
    }

    function projectedMvList(term) {
        var head = term.car, formals, wrapped, count;
        if (term.length !== 2 || !isCall(head, lambda, 2)) {
            return false;
        }
        formals = head.cdr.car;
        wrapped = term.cdr.car;
        if (formals.length !== 1 || formals.car !== mvListData || head.cdr.cdr.car !== mvListData ||
                !isCall(wrapped, mvList, 2) || !isCall(wrapped.cdr.car, quote, 1)) {
            return false;
        }
        count = wrapped.cdr.car.cdr.car;
        return isInteger(count) && compareRational(count, integer(2)) >= 0;
    }

    // Traverse the term positions in postorder. Reuse a result for every
    // shared subterm. Substituting variables leaves a closed lambda body alone.
    function rewrite(root, bindings, renames, sizeOnly, native) {
        var tasks = [root], values = [], memo = table(), task, term, result;
        var actuals, body, index, start, head, rebuilt, used, binding;
        while (tasks.length) {
            task = tasks.pop();
            if (task.term) {
                term = task.term;
                actuals = task.actuals;
                start = task.start;
                if (sizeOnly) {
                    result = term.car.size + actuals.length + 2;
                    for (index = 0; index < actuals.length && result < over; index += 1) {
                        result += values[start + index];
                    }
                    result = Math.min(over, result);
                } else {
                    head = term.car;
                    if (task.body) {
                        body = values[start + actuals.length];
                        if (body !== task.body) {
                            head = call(lambda, [head.cdr.car, body]);
                        }
                    } else if (renames && head.kind === SYMBOL && renames[head.id]) {
                        head = renames[head.id];
                    }
                    if (task.binding) {
                        result = logicalBinding(task.binding, values[start], values[start + 1]);
                    } else if (native && projectedMvList(term)) {
                        result = values[start].cdr.cdr.car;
                    } else {
                        result = native && logicalCall(head, actuals.length, values, start);
                    }
                    if (!result) {
                        used = changedPrefixLength(actuals, values, start);
                        if (head === term.car && used === 0) {
                            result = term;
                        } else {
                            rebuilt = term.cdr;
                            for (index = 0; index < used; index += 1) {
                                rebuilt = rebuilt.cdr;
                            }
                            for (index = used - 1; index >= 0; index -= 1) {
                                rebuilt = cons(values[start + index], rebuilt);
                            }
                            result = cons(head, rebuilt);
                        }
                    }
                }
                memo[term.id] = result;
                values.length = start;
            } else if (task.kind === SYMBOL) {
                result = (bindings && bindings[task.id]) || task;
                if (sizeOnly) {
                    result = result.size;
                }
            } else if (task.car === quote || (native && (task.kind !== PAIR || task.length < 1))) {
                result = sizeOnly ? task.size : task;
            } else if (memo[task.id] !== undefined) {
                result = memo[task.id];
            } else {
                binding = native && nativeBinding(task);
                actuals = binding ? binding.terms : items(task.cdr);
                body = ((renames && task.car.kind === PAIR) || (native && isCall(task.car, lambda, 2))) ?
                    task.car.cdr.cdr.car : null;
                tasks.push({term: task, actuals: actuals, body: body, start: values.length, binding: binding});
                if (body) {
                    tasks.push(body);
                }
                for (index = actuals.length - 1; index >= 0; index -= 1) {
                    tasks.push(actuals[index]);
                }
                continue;
            }
            values.push(result);
        }
        return values[0];
    }

    function logicalTerm(term) {
        return rewrite(term, null, null, false, true);
    }

    function changedPrefixLength(before, after, start) {
        var end = before.length;
        while (end > 0 && before[end - 1] === after[start + end - 1]) {
            end -= 1;
        }
        return end;
    }

    function applyBindings(term, bindings) {
        return bindings ? rewrite(term, bindings, null, false) : term;
    }

    function instantiatedSize(term, bindings) {
        return bindings ? rewrite(term, bindings, null, true) : term.size;
    }

    // A value too large for any obligation can still be passed through a
    // lambda formal that no obligation uses.
    var oversized = {size: over};

    function boundedInstance(term, bindings) {
        return instantiatedSize(term, bindings) <= limit ? applyBindings(term, bindings) : oversized;
    }

    function chooseArguments(bound, invocation) {
        if (bound.length === 1) {
            return bind(bound, [invocation]);
        }
        var actuals = [], index, mvNth = symbol(acl2, "MV-NTH");
        for (index = 0; index < bound.length; index += 1) {
            actuals.push(call(mvNth, [quoted(integer(index)), invocation]));
        }
        return bind(bound, actuals);
    }

    function admitChoose(data, allowLisp, strengthened, audit) {
        need(data.length === 5, "Expected a choice name, bound variables, free variables, body and FREE2");
        var fn = data[0], bound = variableList(data[1]), free = variableList(data[2]);
        var body = data[3], free2 = variableList(data[4]).items;
        var index, v, invocation, substitution, basic, body1, invocation2;
        var substitution2, body2, d1, d2, d3;
        freshName(fn, true, allowLisp, audit);
        need(bound.items.length && (data[4] === nil || free2.length === free.items.length),
            "Expected bound variables and a matching FREE2 list");
        for (index = 0; index < free.items.length; index += 1) {
            v = free.items[index];
            need(!bound.scope[v.id], "A variable is both bound and free");
            bound.scope[v.id] = true;
        }
        for (index = 0; index < free2.length; index += 1) {
            need(!bound.scope[free2[index].id], "A FREE2 variable occurs in BOUND or FREE");
        }
        checkTerm(body, bound.scope, null, false);
        invocation = call(fn, free.items);
        substitution = chooseArguments(bound.items, invocation);
        body1 = applyBindings(body, substitution);
        basic = call(implies, [body, body1]);
        if (bound.items.length > 1) {
            basic = call(ifSymbol, [call(symbol(acl2, "TRUE-LISTP"), [invocation]), basic, quotedNil]);
        }
        if (strengthened || free2.length) {
            invocation2 = call(fn, free2);
            substitution2 = chooseArguments(bound.items, invocation2);
            body2 = applyBindings(body, bind(free.items, free2));
            d1 = call(equal, [invocation, invocation2]);
            d2 = call(ifSymbol, [body1, call(not, [applyBindings(body2, substitution)]), quotedNil]);
            d3 = call(ifSymbol, [applyBindings(body2, substitution2),
                call(not, [applyBindings(body, substitution2)]), quotedNil]);
            basic = call(ifSymbol, [basic, call(ifSymbol, [d1, d1, call(ifSymbol, [d2, d2, d3])]),
                quotedNil]);
        }
        functions[fn.id] = free.items.length;
        facts[fn.id] = [basic];
    }

    function activate(definition) {
        var known = definition.known || [], index, fn;
        for (index = 0; index < known.length; index += 1) {
            fn = known[index];
            functions[fn.id] = definition.pending[fn.id];
        }
    }

    function establish(statement) {
        var index, fact;
        activate(statement);
        for (index = 0; index < statement.facts.length; index += 1) {
            fact = statement.facts[index];
            facts[fact[0].id] = fact[1];
        }
    }

    function exactData(form, count) {
        need(form.data.length === count, "Wrong number of data on a " + form.word + " form");
    }

    function quotedValue(datum) {
        need(datum && isCall(datum, quote, 1), "Expected quoted event data");
        return datum.cdr.car;
    }

    function definitionData(data) {
        var rulers = nil, rulersFound = false, i, j, k, clauses, clause, key;
        need(data.length >= 3, "Expected a function name, formals and body");
        for (i = 2; i < data.length - 1; i += 1) {
            clauses = items(data[i]);
            need(clauses[0] === declaration, "Expected a definition declaration");
            for (j = 1; j < clauses.length; j += 1) {
                clause = items(clauses[j]);
                if (clause[0] === xargs) {
                    need(clause.length % 2 === 1, "Expected keyword-value pairs in XARGS");
                    for (k = 1; k < clause.length; k += 2) {
                        key = clause[k];
                        need(key.kind === SYMBOL && key.pkg === keyword, "Expected an XARGS keyword");
                        need(["RULER-EXTENDERS", "GUARD", "MEASURE", "WELL-FOUNDED-RELATION",
                            "VERIFY-GUARDS", "NON-EXECUTABLE", "MODE", "STOBJS"].indexOf(key.name) >= 0,
                            "Unexpected XARGS keyword");
                        if (key === rulerExtenders) {
                            need(!rulersFound, "Repeated ruler-extenders declaration");
                            rulers = clause[k + 1];
                            rulersFound = true;
                        }
                        need(key.name !== "MODE" || clause[k + 1] === symbol(keyword, "LOGIC"),
                            "A statement definition must be in logic mode");
                        need(key.name !== "VERIFY-GUARDS" || clause[k + 1].kind === SYMBOL,
                            "VERIFY-GUARDS takes a symbol");
                        need(key.name !== "NON-EXECUTABLE" || clause[k + 1] === nil || clause[k + 1] === truth,
                            "NON-EXECUTABLE takes a Boolean value");
                    }
                } else {
                    need(clause[0] === symbol(cl, "IGNORE") || clause[0] === symbol(cl, "IGNORABLE"),
                        "Unexpected definition declaration");
                    for (k = 1; k < clause.length; k += 1) {
                        need(clause[k].kind === SYMBOL, "Expected a declared symbol");
                    }
                }
            }
        }
        return [rulers, list([data[0], data[1], logicalTerm(data[data.length - 1])], nil)];
    }

    function theoremData(data, allowWellFoundedRelation) {
        need(data.length === 4 && data[2] === ruleClasses && (data[3] === nil ||
            (allowWellFoundedRelation && data[3] === wellFoundedRelation)),
            "Expected a name, formula and supported rule class");
        return [data[0], logicalTerm(data[1])];
    }

    function signatureMarker(value) {
        return value === star || value === stateSymbol;
    }

    function signatureResult(value) {
        return signatureMarker(value) || (value.kind === PAIR && value.length >= 3 && value.car === mv &&
            items(value.cdr).every(signatureMarker));
    }

    function signatureOptions(signature) {
        var first = signature[3], second = signature[5];
        return signature.length === 3 || ((first === signatureFormals || first === signatureGuard) &&
            (signature.length === 5 || (signature.length === 7 && first !== second &&
             (second === signatureFormals || second === signatureGuard))));
    }

    // Native witness macros can have operands that are not term positions.
    function checkWitnessBody(root, available) {
        var pending = [root], term, head, count, args, index;
        while (pending.length) {
            term = pending.pop();
            if (term.kind !== PAIR) {
                continue;
            }
            head = term.car;
            if (head === quote) {
                need(term.length === 2, "Witness quotation takes one argument");
                continue;
            }
            if (isCall(head, lambda, 2)) {
                count = properSymbols(head.cdr.car).length;
                pending.push(head.cdr.cdr.car);
            } else {
                need(head.kind === SYMBOL && head !== nil && head !== truth && head.pkg !== keyword,
                    "Expected a function or macro in the witness body");
                count = available[head.id];
                if (count === undefined) {
                    need(names[head.id], "A function or macro in the witness body is not known");
                    count = functions[head.id];
                    if (count === undefined) {
                        continue;
                    }
                }
            }
            args = items(term.cdr);
            need(sameArity(count, args.length), "Wrong number of arguments in the witness body");
            for (index = 0; index < args.length; index += 1) {
                pending.push(args[index]);
            }
        }
    }

    function constraintData(data) {
        need(data.length > 0, "Expected an encapsulate signature list");
        var signatures = items(data[0]), functions = [], formulas = [];
        var known = table(), available = table(), i, j, sig, designator, fn, event, witness, def, arity, formals;
        need(signatures.length > 0, "Expected at least one function signature");
        for (i = 0; i < signatures.length; i += 1) {
            sig = items(signatures[i]);
            need(signatureOptions(sig), "Invalid encapsulate signature options");
            designator = items(sig[0]);
            need(sig[1] === symbol(acl2, "=>") && signatureResult(sig[2]) && designator.length > 0,
                "Invalid encapsulate signature");
            fn = designator[0];
            need(fn.kind === SYMBOL && known[fn.id] === undefined, "Invalid or repeated signature name");
            for (j = 1; j < designator.length; j += 1) {
                need(signatureMarker(designator[j]), "Expected a signature argument marker");
            }
            arity = designator.length - 1;
            known[fn.id] = arity;
            functions.push(list([fn, integer(arity)], nil));
        }
        for (i = 1; i <= signatures.length; i += 1) {
            event = fields(data[i], 2);
            witness = items(event[1]);
            need(event[0] === symbol(acl2, "LOCAL") && witness[0] === nativeDefun,
                "Expected a local definition for each signature");
            def = fields(definitionData(witness.slice(1))[1], 3);
            fn = def[0];
            formals = variableList(def[1]);
            need(fn.kind === SYMBOL && available[fn.id] === undefined && known[fn.id] === formals.items.length,
                "Local witness must match its function signature");
            available[fn.id] = known[fn.id];
            checkWitnessBody(def[2], available);
        }
        for (; i < data.length; i += 1) {
            event = items(data[i]);
            need(event[0] === nativeDefthm, "Expected an encapsulate formula");
            formulas.push(list(theoremData(event.slice(1)), nil));
        }
        return [list(functions, nil), list(formulas, nil)];
    }

    function magnitudeText(limbs) {
        var index = limbs.length - 1, text = index < 0 ? "0" : String(limbs[index]);
        for (index -= 1; index >= 0; index -= 1) {
            text += ("0000000" + limbs[index]).slice(-digitsPerLimb);
        }
        return text;
    }

    function choiceVariables(data) {
        var bound = variableList(data[1]), free = variableList(data[2]);
        var used = bound.scope, index, formal, root, number, name, pkg, generated = [];
        for (index = 0; index < free.items.length; index += 1) {
            used[free.items[index].id] = true;
        }
        for (index = 0; index < free.items.length; index += 1) {
            formal = free.items[index];
            root = formal.name.replace(/[0-9]+$/, "");
            number = magnitude(formal.name.slice(root.length).replace(/^0+/, "") || "0");
            if (!root || /^[*&]/.test(root)) {
                root = "V" + root;
            }
            pkg = formal.pkg === cl ? acl2 : formal.pkg;
            do {
                number = addMagnitude(number, one);
                name = intern(pkg, root + magnitudeText(number));
            } while (used[name.id] || !variable(name));
            used[name.id] = true;
            generated.push(name);
        }
        return list(generated, nil);
    }

    // The checker keeps the signature, equations and formulas of an event
    // in the form used by the admission and proof rules.
    function eventData(form) {
        var data = form.data, hidden, defs, index, member, decoded, rulers, strong;
        switch (form.word) {
        case "defpkg":
            hidden = data.length === 5 && data[2] === nil && data[3] === nil && data[4] === truth;
            need(data.length === 2 || hidden, "Invalid DEFPKG operands");
            return {word: hidden ? "hidden-package" : "package", data: [data[0], quotedValue(data[1])]};
        case "defun":
            return {word: "define", data: definitionData(data)};
        case "mutual-recursion":
            need(data.length > 0, "Expected at least one definition");
            defs = [];
            for (index = 0; index < data.length; index += 1) {
                member = items(data[index]);
                need(member[0] === nativeDefun, "Expected a DEFUN in MUTUAL-RECURSION");
                decoded = definitionData(member.slice(1));
                if (index === 0) {
                    rulers = decoded[0];
                } else {
                    need(sameDatum(rulers, decoded[0]), "Definitions must have the same ruler-extenders");
                }
                defs.push(decoded[1]);
            }
            return {word: "define", data: [rulers].concat(defs), mutual: true};
        case "set-bogus-mutual-recursion-ok":
            need(data.length === 1 && (data[0] === truth || data[0] === nil ||
                data[0] === symbol(keyword, "WARN")), "Expected T, NIL or :WARN");
            return form;
        case "verify-termination":
            need(data.length > 0 && data[0].kind === SYMBOL, "Expected a function to reclassify");
            return form;
        case "defstobj":
            need(data.length === 1 && data[0].kind === SYMBOL,
                "Expected the name of a fieldless single-threaded object");
            return form;
        case "defthm":
            return {word: "theorem", data: theoremData(data, true)};
        case "defaxiom":
            return {word: "axiom", data: theoremData(data)};
        case "defmacro":
            need(data.length === 3 && data[1] === nil && data[2] === nil, "Invalid reserved-name macro");
            return {word: "reserve", data: data.slice(0, 1)};
        case "defchoose":
            strong = data.length === 6 && data[4] === strengthen && data[5] === truth;
            need(data.length === 4 || strong, "Invalid DEFCHOOSE operands");
            return {word: "choose", data: data.slice(0, 3).concat([logicalTerm(data[3]),
                strong ? choiceVariables(data) : nil]),
                strengthened: strong};
        case "encapsulate":
            return {word: "constrain", data: constraintData(data)};
        default:
            reject("Word is not an ACL2 statement event");
        }
    }

    function groundData(form) {
        if (form.word !== "defconst") {
            return eventData(form);
        }
        exactData(form, 2);
        var name = form.data[0], value = quotedValue(form.data[1]);
        if (name === primitiveArities) {
            return {word: "primitives", data: [value]};
        }
        if (name === commonLispSpecials) {
            return {word: "specials", data: [value]};
        }
        if (name === initialUpgrades) {
            return {word: "initial-upgrades", data: [value]};
        }
        need(name === initialNames, "Unexpected startup constant");
        return {word: "occupied", data: [value]};
    }

    function groundFact(form) {
        var name = form.data[0], formula = form.data[1], index, clauseName;
        var literals = formula.kind === PAIR && formula.car === orSymbol ? items(formula.cdr) : [formula];
        groundClauses.push(literals);
        if (form.word === "theorem" && name.kind === SYMBOL && name.pkg === acl2 &&
                name.name.slice(0, 10) === "BM-CLAUSE-") {
            clauseName = name.name.slice(10).toLowerCase();
            need(!stringFacts[clauseName], "Ground fact is already in use");
            stringFacts[clauseName] = literals;
        } else {
            freshName(name, false, true);
            facts[name.id] = literals;
        }
        for (index = 0; index < literals.length; index += 1) {
            checkTerm(literals[index], null, null, false);
        }
    }

    function loadGround(source) {
        var form, data, values, index, pkg, primitive, record, args, id, occupied = table();
        for (index = 0; index < 3; index += 1) {
            pkg = [cl, acl2, keyword][index];
            packages[pkg] = {initial: true, imported: table()};
        }
        locate(source, 1, 0);
        while ((form = nextForm(source))) {
            form = groundData(form);
            data = form.data;
            switch (form.word) {
            case "package":
            case "hidden-package":
                declarePackage(data, form.word === "hidden-package", true);
                break;
            case "specials":
                exactData(form, 1);
                values = properSymbols(data[0]);
                for (index = 0; index < values.length; index += 1) {
                    need(values[index].pkg === cl, "A special name must belong to COMMON-LISP");
                    specials[values[index].id] = true;
                }
                break;
            case "primitives":
                values = items(data[0]);
                for (index = 0; index < values.length; index += 1) {
                    primitive = fields(values[index], 2);
                    freshName(primitive[0], true, true);
                    functions[primitive[0].id] = arity(primitive[1]);
                    primitives[primitive[0].id] = true;
                }
                break;
            case "occupied":
                values = properSymbols(data[0]);
                for (index = 0; index < values.length; index += 1) {
                    occupied[values[index].id] = true;
                }
                break;
            case "initial-upgrades":
                values = items(data[0]);
                for (index = 0; index < values.length; index += 1) {
                    record = items(values[index]);
                    args = items(record[0]);
                    need(args.length > 0 && args[0].kind === SYMBOL && record.length >= 3 &&
                        fields(record[2], 3)[0] === args[0] && occupied[args[0].id] &&
                        !upgrades[args[0].id], "Invalid initial-world reclassification");
                    upgrades[args[0].id] = record;
                }
                break;
            case "define":
                establish(prepareDefine(data, true));
                break;
            case "constrain":
                establish(prepareConstrain(data, true));
                break;
            case "choose":
                admitChoose(data, true, form.strengthened);
                break;
            case "reserve":
                freshName(data[0], false, true);
                break;
            case "axiom":
            case "theorem":
                groundFact(form);
                break;
            default:
                reject("Unexpected ground word");
            }
        }
        need(!packages[cl].initial && !packages[acl2].initial && !packages[keyword].initial &&
            packages["ACL2-INPUT-CHANNEL"] && packages["ACL2-OUTPUT-CHANNEL"], "Missing ground package");
        for (pkg in packages) {
            if (pkg !== cl && !packages[pkg].hidden) {
                packageFact(pkg);
            }
        }
        for (id in occupied) {
            if (!names[id]) {
                names[id] = initialNameOnly;
            }
        }
    }

    function admitFieldlessStobj(name) {
        need(variable(name) && name !== stateSymbol && name.name.indexOf("{WGS}") !== 0,
            "Illegal single-threaded object name");
        var recognizer = intern(name.pkg, name.name + "P");
        var creator = intern(name.pkg, "CREATE-" + name.name);
        var live = intern(name.pkg, "*THE-LIVE-" + name.name + "*");
        var body = call(ifSymbol, [call(symbol(acl2, "TRUE-LISTP"), [name]),
            call(ifSymbol, [call(symbol(cl, "="), [call(symbol(cl, "LENGTH"), [name]), quoted(zero)]),
                quotedTrue, quotedNil]), quotedNil]);
        freshName(name, false, false, false);
        freshName(live, false, false, false);
        establish(prepareDefine([nil, list([recognizer, list([name], nil), body], nil),
            list([creator, nil, quotedNil], nil)], false));
    }

    // A statement of the library takes its entry from the library's proofs.
    function admit(form, proofInput, inLibrary, audit) {
        form = eventData(form);
        var data = form.data, statement, upgrade;
        switch (form.word) {
        case "set-bogus-mutual-recursion-ok":
            bogusMutualRecursion = data[0] !== nil;
            return;
        case "verify-termination":
            upgrade = upgrades[data[0].id];
            need(upgrade && sameDatum(upgrade[0], list(data, nil)),
                "The reclassification does not match an initial-world program definition");
            statement = prepareDefine(upgrade.slice(1), false, true);
            break;
        case "defstobj":
            admitFieldlessStobj(data[0]);
            return;
        case "package":
        case "hidden-package":
            declarePackage(data, form.word === "hidden-package", false, audit);
            return;
        case "reserve":
            exactData(form, 1);
            freshName(data[0], true, audit, audit);
            return;
        case "define":
            statement = prepareDefine(data, audit, audit, form.mutual);
            break;
        case "constrain":
            statement = prepareConstrain(data, audit, audit);
            break;
        case "choose":
            admitChoose(data, audit, form.strengthened, audit);
            return;
        case "theorem":
        case "axiom":
            exactData(form, 2);
            freshName(data[0], false, false, audit);
            checkTerm(data[1], null, null, false);
            if (form.word === "axiom" && inLibrary) {
                givenFacts += 1;
            } else if (form.word === "axiom") {
                assumed += 1;
            }
            statement = {entry: form.word === "theorem" ? "theorem" : null,
                facts: [[data[0], [data[1]]]]};
            break;
        default:
            reject("Word is not a statement");
        }
        if (statement.entry && !checkStatementEntry(statement, proofInput, inLibrary)) {
            if (statement.entry === "theorem") {
                givenFacts += 1;
            } else {
                givenDefinitions += 1;
            }
        }
        establish(statement);
    }

    function bindInstances(formals, actuals, bindings) {
        var index, mapped = table();
        for (index = 0; index < formals.length; index += 1) {
            mapped[formals[index].id] = boundedInstance(actuals[index], bindings);
        }
        return mapped;
    }

    function callObligations(definition, measures, record) {
        var tasks, index, owner, term, walk, rulers, bindings;
        var actuals, fn, formals, test, next, size, literal, cursor;
        var byFunction = table();
        for (index = 0; index < definition.known.length; index += 1) {
            byFunction[definition.known[index].id] = index;
        }
        for (owner = 0; owner < definition.definitions.length; owner += 1) {
            tasks = [definition.definitions[owner].body, null, null, true];
            while (tasks.length) {
                walk = tasks.pop();
                bindings = tasks.pop();
                rulers = tasks.pop();
                term = tasks.pop();
                if (term.kind === SYMBOL || term.car === quote) {
                    continue;
                }
                fn = term.car;
                actuals = items(term.cdr);
                if (fn.kind === PAIR) {
                    formals = items(fn.cdr.car);
                    next = bindInstances(formals, actuals, bindings);
                    tasks.push(fn.cdr.cdr.car, rulers, next, walk);
                    walk = walk && (definition.allRulers || definition.extenders[lambdas.id]);
                } else if (isMbe(term)) {
                    tasks.push(actuals[2], rulers, bindings, walk);
                    continue;
                } else if (walk && fn === ifSymbol) {
                    test = boundedInstance(actuals[0], bindings);
                    size = rulers ? rulers.size : 0;
                    next = {term: test, prior: rulers, positive: false, size: Math.min(over, size + test.size)};
                    tasks.push(actuals[2], next, bindings, true);
                    next = {term: test, prior: rulers, positive: true, size: Math.min(over, size + test.size + 4)};
                    tasks.push(actuals[1], next, bindings, true);
                    tasks.push(actuals[0], rulers, bindings, definition.allRulers || definition.extenders[fn.id]);
                    continue;
                } else {
                    index = byFunction[fn.id];
                    if (index !== undefined) {
                        formals = definition.definitions[index].formals.items;
                        next = bindInstances(formals, actuals, bindings);
                        var smaller = boundedInstance(measures[index], next);
                        size = (rulers ? rulers.size : 0) + 5 + smaller.size + measures[owner].size;
                        need(size <= limit, "Termination obligation budget exceeded");
                        var clause = [];
                        for (cursor = rulers; cursor; cursor = cursor.prior) {
                            literal = cursor.positive ? call(not, [cursor.term]) : cursor.term;
                            clause.push(literal);
                        }
                        clause.reverse();
                        clause.push(call(lessOrd, [smaller, measures[owner]]));
                        record(clause, size);
                    }
                    walk = walk && (definition.allRulers || definition.extenders[fn.id]);
                }
                for (index = actuals.length - 1; index >= 0; index -= 1) {
                    tasks.push(actuals[index], rulers, bindings, walk);
                }
            }
        }
    }

    function terminationGoals(definition, terms) {
        var clauses = [], bySize = table(), total = 0, index;
        for (index = 0; index < terms.length; index += 1) {
            checkTerm(terms[index], definition.definitions[index].formals.scope, null, false);
            need(terms[index].size + 4 <= limit, "Termination obligation budget exceeded");
            record([call(ord, [terms[index]])], terms[index].size + 4);
        }
        callObligations(definition, terms, record);
        activate(definition);
        return clauses;

        function record(clause, size) {
            var key = size + "," + clause.length, bucket = bySize[key], j;
            if (bucket) {
                for (j = 0; j < bucket.length; j += 1) {
                    if (sameClause(clause, bucket[j])) {
                        return;
                    }
                }
            } else {
                bucket = [];
                bySize[key] = bucket;
            }
            total += size;
            need(total <= limit, "Termination obligation budget exceeded");
            clauses.push(clause);
            bucket.push(clause);
        }
    }

    function witnessGoals(definition, witnesses) {
        var renames = table(), goals = [], index, fn, target, fact;
        for (index = 0; index < witnesses.length; index += 1) {
            fn = witnesses[index];
            target = definition.known[index];
            need(fn.kind === SYMBOL && sameArity(functions[fn.id], definition.pending[target.id]),
                "Witness must be a function in use with the same arity");
            renames[target.id] = fn;
        }
        for (index = 0; index < definition.facts.length; index += 1) {
            fact = definition.facts[index][1][0];
            goals.push([rewrite(fact, null, renames, false)]);
        }
        return goals;
    }

    // The clauses of ACL2's primitive computations use the values specified
    // in spec/language.md, sections 3 and 4.
    function truthValue(condition) {
        return condition ? truth : nil;
    }

    function openPackage(name) {
        var pkg = packages[name];
        need(pkg && !pkg.hidden, "Computation needs an open package");
        return pkg;
    }

    function computePrimitive(fn, argumentsData, valueRoom) {
        var x = argumentsData[0], y = argumentsData[1];
        var leftReal, leftImaginary, rightReal, rightImaginary;
        var denominator, comparison, result, offset;
        switch (fn.pkg + "::" + fn.name) {
        case "ACL2::ACL2-NUMBERP":
            return truthValue(numberp(x));
        case "ACL2::BAD-ATOM<=":
            return nil;
        case "ACL2::BINARY-*":
            leftReal = real(x);
            leftImaginary = imag(x);
            rightReal = real(y);
            rightImaginary = imag(y);
            return complex(
                addRational(multiplyRational(leftReal, rightReal),
                    negative(multiplyRational(leftImaginary, rightImaginary))),
                addRational(multiplyRational(leftReal, rightImaginary), multiplyRational(leftImaginary, rightReal)));
        case "ACL2::BINARY-+":
            return complex(addRational(real(x), real(y)), addRational(imag(x), imag(y)));
        case "ACL2::UNARY--":
            return complex(negative(real(x)), negative(imag(x)));
        case "ACL2::UNARY-/":
            if (x.kind === RATIONAL && x.sign !== 0) {
                return rational(x.sign, x.d, x.n);
            }
            if (x.kind === COMPLEX) {
                leftReal = x.real;
                leftImaginary = x.imag;
                denominator = addRational(multiplyRational(leftReal, leftReal),
                    multiplyRational(leftImaginary, leftImaginary));
                return complex(divideRational(leftReal, denominator),
                    divideRational(negative(leftImaginary), denominator));
            }
            return zero;
        case "COMMON-LISP::<":
            comparison = compareRational(real(x), real(y));
            return truthValue(comparison < 0 || (comparison === 0 && compareRational(imag(x), imag(y)) < 0));
        case "COMMON-LISP::CAR":
            return x.kind === PAIR ? x.car : nil;
        case "COMMON-LISP::CDR":
            return x.kind === PAIR ? x.cdr : nil;
        case "COMMON-LISP::CHAR-CODE":
            return integer(x.kind === CHARACTER ? x.value : 0);
        case "COMMON-LISP::CHARACTERP":
            return truthValue(x.kind === CHARACTER);
        case "COMMON-LISP::CODE-CHAR":
            offset = natural(x);
            return character(offset >= 0 && offset < 256 ? offset : 0);
        case "COMMON-LISP::COMPLEX":
            return complex(fixedRational(x), fixedRational(y));
        case "ACL2::COMPLEX-RATIONALP":
            return truthValue(x.kind === COMPLEX);
        case "COMMON-LISP::COERCE":
            if (y === listSymbol) {
                if (x.kind !== STRING) {
                    return nil;
                }
                need(2 * x.value.length + 1 <= valueRoom, "Computed value exceeds the proof budget");
                result = nil;
                for (offset = x.value.length - 1; offset >= 0; offset -= 1) {
                    result = cons(character(x.value.charCodeAt(offset)), result);
                }
                return result;
            }
            result = [];
            for (; x.kind === PAIR; x = x.cdr) {
                result.push(String.fromCharCode(x.car.kind === CHARACTER ? x.car.value : 0));
            }
            return string(result.join(""));
        case "COMMON-LISP::CONS":
            return cons(x, y);
        case "COMMON-LISP::CONSP":
            return truthValue(x.kind === PAIR);
        case "COMMON-LISP::DENOMINATOR":
            return rational(1, x.kind === RATIONAL ? x.d : one, one);
        case "COMMON-LISP::EQUAL":
            return truthValue(sameDatum(x, y));
        case "COMMON-LISP::IF":
            return x === nil ? argumentsData[2] : y;
        case "COMMON-LISP::IMAGPART":
            return imag(x);
        case "COMMON-LISP::INTEGERP":
            return truthValue(isInteger(x));
        case "ACL2::INTERN-IN-PACKAGE-OF-SYMBOL":
            return x.kind === STRING && y.kind === SYMBOL ? intern(y.pkg, x.value) : nil;
        case "COMMON-LISP::NUMERATOR":
            return x.kind === RATIONAL ? rational(x.sign, x.n, one) : zero;
        case "ACL2::PKG-IMPORTS":
            return x.kind === STRING ? openPackage(x.value).list : nil;
        case "ACL2::PKG-WITNESS":
            if (x.kind !== STRING) {
                return symbol(acl2, witnessName);
            }
            openPackage(x.value);
            return symbol(x.value, witnessName);
        case "COMMON-LISP::RATIONALP":
            return truthValue(x.kind === RATIONAL);
        case "COMMON-LISP::REALPART":
            return real(x);
        case "COMMON-LISP::STRINGP":
            return truthValue(x.kind === STRING);
        case "COMMON-LISP::SYMBOL-NAME":
            return string(x.kind === SYMBOL ? x.name : "");
        case "ACL2::SYMBOL-PACKAGE-NAME":
            if (x.kind !== SYMBOL) {
                return string("");
            }
            openPackage(x.pkg);
            return string(x.pkg);
        case "COMMON-LISP::SYMBOLP":
            return truthValue(x.kind === SYMBOL);
        default:
            reject("No computation rule for this primitive");
        }
    }

    // Integers used as indices may have more digits than a JavaScript
    // number can represent. They are converted only after their sign is
    // known. An unrepresentable index lies outside every available list.
    function integerSign(datum, sign) {
        return isInteger(datum) && datum.sign === sign;
    }

    function negativeMagnitude(datum) {
        return natural(rational(1, datum.n, one));
    }

    function earlierClause(history, number) {
        var index = natural(number);
        need(index > 0 && index <= history.length, "Earlier deduction index out of range");
        return history[history.length - index];
    }

    function groundClause(number) {
        var index = negativeMagnitude(number);
        need(index > 0 && index <= groundClauses.length, "Ground clause index out of range");
        return groundClauses[index - 1];
    }

    function literalIndex(clause, writtenIndex) {
        var index = natural(writtenIndex);
        need(index > 0 && index <= clause.length, "Literal index out of range");
        return index - 1;
    }

    function termAtPath(clause, path, ancestors) {
        need(path.length > 0, "A path must select a literal");
        var term = clause[literalIndex(clause, path[0])], index, argument, argumentsList;
        for (index = 1; index < path.length; index += 1) {
            argument = natural(path[index]);
            need(term.kind === PAIR && term.car !== quote && argument > 0 && argument < term.length,
                "Argument index out of range");
            if (ancestors) {
                ancestors.push({head: term.car, actuals: term.cdr, index: argument});
            }
            argumentsList = term.cdr;
            while (argument > 1) {
                argument -= 1;
                argumentsList = argumentsList.cdr;
            }
            term = argumentsList.car;
        }
        return term;
    }

    function replaceAtPath(ancestors, replacement) {
        var frame, rest, prefix;
        while (ancestors.length) {
            frame = ancestors.pop();
            prefix = [frame.head];
            rest = frame.actuals;
            while (prefix.length < frame.index) {
                prefix.push(rest.car);
                rest = rest.cdr;
            }
            prefix.push(replacement);
            replacement = list(prefix, rest.cdr);
        }
        return replacement;
    }

    function expandAlias(datum, aliases) {
        if (!integerSign(datum, -1)) {
            return datum;
        }
        var index = negativeMagnitude(datum);
        need(index > 0 && index <= aliases.length, "Symbol alias out of range");
        return aliases[index - 1];
    }

    function resolveTerm(root, proof) {
        var pending = [root], results = [], datum, head, actuals, start, index, tail, used;
        while (pending.length) {
            datum = pending.pop();
            if (datum.term) {
                head = datum.head;
                actuals = datum.actuals;
                start = datum.start;
                used = changedPrefixLength(actuals, results, start);
                if (used === 0 && head === datum.term.car) {
                    datum = datum.term;
                } else {
                    tail = datum.term.cdr;
                    for (index = 0; index < used; index += 1) {
                        tail = tail.cdr;
                    }
                    datum = cons(head, list(results.slice(start, start + used), tail));
                }
                results.length = start;
            } else if (datum.kind === PAIR) {
                need(datum.length > 0, "A term operand must be a proper list or a variable");
                head = datum.car;
                if (isInteger(head) && head.sign >= 0) {
                    datum = termAtPath(head.sign === 0 ? proof.goal : earlierClause(proof.history, head),
                        items(datum.cdr));
                } else {
                    head = expandAlias(head, proof.aliases);
                    if (head === quote) {
                        need(datum.length === 2, "QUOTE takes one datum");
                        datum = head === datum.car ? datum : cons(head, datum.cdr);
                    } else {
                        actuals = items(datum.cdr);
                        pending.push({term: datum, head: head, actuals: actuals, start: results.length});
                        for (index = actuals.length - 1; index >= 0; index -= 1) {
                            pending.push(actuals[index]);
                        }
                        continue;
                    }
                }
            } else {
                datum = expandAlias(datum, proof.aliases);
            }
            results.push(datum);
        }
        return results[0];
    }

    // The tree size counts each appearance, including shared subterms.
    // Only the representation can share nodes.
    function spendOperands(budget, size) {
        budget.left -= size;
        need(budget.left >= 0, "Resolved operands exceed the operand budget");
    }

    function termOperand(datum, proof, budget) {
        var resolved = resolveTerm(datum, proof);
        spendOperands(budget, resolved.size);
        checkTerm(resolved, null, null, false, false, proof.checked);
        return resolved;
    }

    function addBinding(bindings, variableDatum, termDatum, proof, budget, overhead) {
        var variableName = expandAlias(variableDatum, proof.aliases);
        need(variable(variableName) && !bindings[variableName.id], "Expected a distinct substitution variable");
        spendOperands(budget, overhead);
        bindings[variableName.id] = termOperand(termDatum, proof, budget);
    }

    function matchTerms(pattern, subject, bindings) {
        var pending = [pattern, subject], visited = table(), previous, key;
        var patternArgs, subjectArgs, index;
        while (pending.length) {
            subject = pending.pop();
            pattern = pending.pop();
            if (pattern.kind === SYMBOL) {
                previous = bindings[pattern.id];
                need(!previous || sameDatum(previous, subject), "Conflicting bindings in a pattern match");
                bindings[pattern.id] = subject;
            } else if (pattern.car === quote) {
                need(sameDatum(pattern, subject), "Quoted pattern has a different value");
            } else {
                need(subject.kind === PAIR && pattern.length === subject.length &&
                    sameDatum(pattern.car, subject.car), "Pattern application does not match");
                key = pattern.id + "," + subject.id;
                if (visited[key]) {
                    continue;
                }
                patternArgs = items(pattern.cdr);
                subjectArgs = items(subject.cdr);
                for (index = patternArgs.length - 1; index >= 0; index -= 1) {
                    pending.push(patternArgs[index], subjectArgs[index]);
                }
                visited[key] = true;
            }
        }
    }

    function closeClause(premise, goal, positions) {
        var bindings = table(), matched = 0, index, literal, target;
        for (index = 0; index < premise.length; index += 1) {
            literal = premise[index];
            if (!isQuote(literal, nil)) {
                need(matched < positions.length, "Literal map omits a non-false premise literal");
                target = literalIndex(goal, positions[matched]);
                matchTerms(literal, goal[target], bindings);
                matched += 1;
            }
        }
        need(matched === positions.length, "Literal map has surplus positions");
        return goal;
    }

    // Hash buckets accelerate literal lookup. Equality is structural even
    // when unrelated literals have the same hash.
    function mixHash(first, second) {
        return (first * 65599 + second) | 0;
    }

    function hashSequence(hash, sequence) {
        var index;
        for (index = 0; index < sequence.length; index += 1) {
            hash = mixHash(hash, typeof sequence === "string" ? sequence.charCodeAt(index) : sequence[index]);
        }
        return hash;
    }

    function literalHash(literal) {
        var pending = [literal], node;
        while (pending.length) {
            node = pending[pending.length - 1];
            if (node.hash === undefined) {
                switch (node.kind) {
                case PAIR:
                    if (node.cdr.hash === undefined || node.car.hash === undefined) {
                        pending.push(node.cdr, node.car);
                        continue;
                    }
                    node.hash = mixHash(mixHash(PAIR, node.car.hash), node.cdr.hash);
                    break;
                case SYMBOL:
                    node.hash = mixHash(SYMBOL, node.id | 0);
                    break;
                case STRING:
                    node.hash = hashSequence(STRING, node.value);
                    break;
                case RATIONAL:
                    node.hash = hashSequence(mixHash(hashSequence(RATIONAL, node.n), node.sign), node.d);
                    break;
                case COMPLEX:
                    if (node.real.hash === undefined || node.imag.hash === undefined) {
                        pending.push(node.imag, node.real);
                        continue;
                    }
                    node.hash = mixHash(mixHash(COMPLEX, node.real.hash), node.imag.hash);
                    break;
                case CHARACTER:
                    node.hash = mixHash(CHARACTER, node.value);
                    break;
                }
            }
            pending.pop();
        }
        return literal.hash;
    }

    function literalBucket(buckets, literal) {
        var key = literal.size + "," + literalHash(literal);
        if (!buckets[key]) {
            buckets[key] = [];
        }
        return buckets[key];
    }

    function containsLiteral(clause, literal) {
        var index;
        for (index = 0; index < clause.length; index += 1) {
            if (sameDatum(clause[index], literal)) {
                return true;
            }
        }
        return false;
    }

    function includesClause(clause, premise) {
        var buckets, index, literal;
        if (clause.length > 8 && premise.length > 1) {
            buckets = table();
            for (index = 0; index < clause.length; index += 1) {
                literalBucket(buckets, clause[index]).push(clause[index]);
            }
        }
        for (index = 0; index < premise.length; index += 1) {
            literal = premise[index];
            if (!isQuote(literal, nil) &&
                    !containsLiteral(buckets ? literalBucket(buckets, literal) : clause, literal)) {
                return false;
            }
        }
        return true;
    }

    function contract(clause) {
        var result = [], buckets = table(), index, bucket, literal;
        for (index = 0; index < clause.length; index += 1) {
            literal = clause[index];
            bucket = clause.length > 8 ? literalBucket(buckets, literal) : result;
            if (!containsLiteral(bucket, literal)) {
                if (bucket !== result) {
                    bucket.push(literal);
                }
                result.push(literal);
            }
        }
        return result;
    }

    function instantiateLiterals(clause, bindings) {
        var size = 0, index;
        for (index = 0; index < clause.length; index += 1) {
            size += instantiatedSize(clause[index], bindings);
            need(size <= limit, "Instantiated clause exceeds the temporary budget");
        }
        return clause.map(function (literal) {
            return applyBindings(literal, bindings);
        });
    }

    function variablesIn(clause) {
        var variables = [], seenTerms = table(), index, argument, term, pending;
        for (index = 0; index < clause.length; index += 1) {
            pending = [clause[index]];
            while (pending.length) {
                term = pending.pop();
                if (seenTerms[term.id]) {
                    continue;
                }
                seenTerms[term.id] = true;
                if (term.kind === SYMBOL) {
                    variables.push(term);
                } else if (term.car !== quote) {
                    argument = items(term.cdr);
                    while (argument.length) {
                        pending.push(argument.pop());
                    }
                }
            }
        }
        return variables;
    }

    function withoutLiteral(clause, index) {
        return clause.slice(0, index).concat(clause.slice(index + 1));
    }

    function cutClauses(first, second, firstIndex, secondIndex, negativePattern) {
        var pattern = first[firstIndex], subject = second[secondIndex], bindings = table();
        if (negativePattern) {
            need(isCall(pattern, not, 1), "The first selected literal must be a negation");
            pattern = pattern.cdr.car;
        } else {
            need(isCall(subject, not, 1), "The second selected literal must be a negation");
            subject = subject.cdr.car;
        }
        matchTerms(pattern, subject, bindings);
        return contract(instantiateLiterals(withoutLiteral(first, firstIndex), bindings)
            .concat(withoutLiteral(second, secondIndex)));
    }

    function rewriteClause(first, second, path, equalityIndex, reverse) {
        var pivot = first[equalityIndex], bindings = table(), ancestors = [];
        need(isCall(pivot, equal, 2), "The selected literal must be an equality");
        var left = pivot.cdr.car, right = pivot.cdr.cdr.car;
        var oldTerm = termAtPath(second, path, ancestors);
        var position = literalIndex(second, path[0]), replacement, remainder, changed;
        matchTerms(reverse ? right : left, oldTerm, bindings);
        replacement = reverse ? left : right;
        need(instantiatedSize(replacement, bindings) <= limit, "Replacement exceeds the temporary budget");
        replacement = applyBindings(replacement, bindings);
        need(second[position].size - oldTerm.size + replacement.size <= limit, "Rewritten literal exceeds the proof budget");
        remainder = instantiateLiterals(withoutLiteral(first, equalityIndex), bindings);
        changed = second.slice();
        changed[position] = replaceAtPath(ancestors, replacement);
        return contract(changed.concat(remainder));
    }

    function betaConclusion(term, room) {
        need(term.kind === PAIR && isCall(term.car, lambda, 2), "Beta needs a lambda application");
        var formals = items(term.car.cdr.car);
        var body = term.car.cdr.cdr.car;
        var bindings = bind(formals, items(term.cdr));
        need(5 + term.size + instantiatedSize(body, bindings) <= room, "Beta conclusion exceeds the proof budget");
        return [call(equal, [term, applyBindings(body, bindings)])];
    }

    function computeConclusion(term, room) {
        need(term.kind === PAIR && term.car.kind === SYMBOL && primitives[term.car.id],
            "Computation needs a primitive application");
        var args = items(term.cdr), index;
        for (index = 0; index < args.length; index += 1) {
            need(isCall(args[index], quote, 1), "Computation needs quoted arguments");
            args[index] = args[index].cdr.car;
        }
        // Two arguments to EQUAL contribute five nodes besides the
        // arguments, and the quotation contributes four besides its datum.
        var valueRoom = room - term.size - 9;
        need(valueRoom >= 1, "Computation conclusion exceeds the proof budget");
        var value = computePrimitive(term.car, args, valueRoom);
        need(value.size <= valueRoom, "Computed value exceeds the proof budget");
        return [call(equal, [term, quoted(value)])];
    }

    function inductionBindings(data, proof, budget) {
        var substitutions = items(data), index, pairIndex, pairs, pair, bindings;
        spendOperands(budget, 1); // The final NIL of the outer list.
        for (index = 0; index < substitutions.length; index += 1) {
            pairs = items(substitutions[index]);
            bindings = table();
            spendOperands(budget, 2); // The outer cons and the inner list's final NIL.
            for (pairIndex = 0; pairIndex < pairs.length; pairIndex += 1) {
                pair = fields(pairs[pairIndex], 2);
                // The inner cons, the pair's two conses and NIL, and its variable.
                addBinding(bindings, pair[0], pair[1], proof, budget, 5);
            }
            substitutions[index] = bindings;
        }
        return substitutions;
    }

    function inductionConclusion(first, second, formula, measure, substitutions) {
        var cases = [], size = 0, index, bindings, descent;
        need(includesClause([call(ord, [measure])], first), "First premise does not establish an ordinal measure");
        for (index = 0; index < substitutions.length; index += 1) {
            bindings = substitutions[index];
            // NOT, IF, O< and the quoted true value contribute twenty nodes.
            size += 20 + measure.size + instantiatedSize(measure, bindings) + instantiatedSize(formula, bindings);
            need(size <= limit, "Induction cases exceed the temporary budget");
        }
        for (index = 0; index < substitutions.length; index += 1) {
            bindings = substitutions[index];
            descent = call(lessOrd, [applyBindings(measure, bindings), measure]);
            cases.push(call(not, [call(ifSymbol, [descent, applyBindings(formula, bindings), quotedTrue])]));
        }
        cases.push(formula);
        need(includesClause(cases, second), "Second premise does not establish the induction case");
        return [formula];
    }

    function premiseCount(rule, count) {
        switch (rule) {
        case 0:
        case 3:
        case 12:
            need(count >= 1, "Deduction needs a premise");
            return 1;
        case 1:
        case 6:
        case 7:
            need(count === 1, "Deduction takes one term operand");
            return 0;
        case 2:
            need(count % 2 === 1, "Instantiation needs a premise and variable-term pairs");
            return 1;
        case 4:
        case 10:
            need(count === 2 || count === 4, "Cut takes two premises and can select two literals");
            return 2;
        case 5:
        case 9:
            need(count >= 3, "Rewrite needs two premises and a path");
            return 2;
        case 8:
            need(count === 5, "Induction needs two premises, a formula, a measure and substitutions");
            return 2;
        default:
            reject("Unknown deduction rule");
        }
    }

    function applyRule(tag, args, premises, proof) {
        var first = premises[0], second = premises[1], budget = {left: limit};
        var bindings, clause, path, firstIndex, secondIndex, formula, measure, index;
        switch (tag) {
        case 0:
            return closeClause(first, proof.goal, args.slice(1));
        case 1:
            formula = termOperand(args[0], proof, budget);
            return [call(equal, [formula, formula])];
        case 2:
            bindings = table();
            for (index = 1; index < args.length; index += 2) {
                addBinding(bindings, args[index], args[index + 1], proof, budget, 1);
            }
            return contract(instantiateLiterals(first, bindings));
        case 3:
            clause = [];
            for (index = 1; index < args.length; index += 1) {
                clause.push(termOperand(args[index], proof, budget));
            }
            need(includesClause(clause, first), "Weakening omits a non-false premise literal");
            return clause;
        case 4:
        case 10:
            firstIndex = args.length === 2 ? literalIndex(first, oneIndex) : literalIndex(first, args[2]);
            secondIndex = args.length === 2 ? literalIndex(second, oneIndex) : literalIndex(second, args[3]);
            return cutClauses(first, second, firstIndex, secondIndex, tag === 10);
        case 5:
        case 9:
            firstIndex = 0;
            if (isInteger(args[2])) {
                path = args.slice(2);
            } else {
                need(args.length === 3 || args.length === 4, "List path can be followed by one equality index");
                path = items(args[2]);
                if (args.length === 4) {
                    firstIndex = literalIndex(first, args[3]);
                }
            }
            need(firstIndex < first.length, "Equality index out of range");
            return rewriteClause(first, second, path, firstIndex, tag === 9);
        case 6:
            return betaConclusion(termOperand(args[0], proof, budget), proof.room);
        case 7:
            return computeConclusion(termOperand(args[0], proof, budget), proof.room);
        case 8:
            formula = termOperand(args[2], proof, budget);
            measure = termOperand(args[3], proof, budget);
            return inductionConclusion(first, second, formula, measure, inductionBindings(args[4], proof, budget));
        case 12:
            bindings = table();
            clause = variablesIn(first);
            need(args.length - 1 <= clause.length, "Too many positional instantiation operands");
            for (index = 1; index < args.length; index += 1) {
                if (integerSign(args[index], 0)) {
                    spendOperands(budget, 1);
                } else {
                    bindings[clause[index - 1].id] = termOperand(args[index], proof, budget);
                }
            }
            return contract(instantiateLiterals(first, bindings));
        }
    }

    function charge(proof, clause) {
        proof.room -= clauseSize(clause);
        need(proof.room >= 0, "Deduction exceeds the proof budget");
        return clause;
    }

    function citeFact(datum) {
        var clause;
        if (datum.kind === SYMBOL) {
            clause = facts[datum.id];
        } else if (datum.kind === STRING) {
            clause = stringFacts[datum.value];
        } else if (integerSign(datum, -1)) {
            clause = groundClause(datum);
        }
        need(clause, "No fact for this citation");
        return clause;
    }

    // Nested deductions share the history of the outer deduction. A
    // continuation collects its premises in written order.
    function deduction(root, proof) {
        var pending = [{datum: root}], results = [];
        var task, datum, rule, args, count, index, premises;
        while (pending.length) {
            task = pending.pop();
            if (task.datum) {
                datum = task.datum;
                if (datum.kind === PAIR) {
                    args = items(datum);
                    rule = natural(args.shift());
                    count = premiseCount(rule, args.length);
                    pending.push({tag: rule, args: args, count: count, start: results.length});
                    for (index = count - 1; index >= 0; index -= 1) {
                        pending.push({datum: args[index]});
                    }
                } else if (integerSign(datum, 1)) {
                    results.push(earlierClause(proof.history, datum));
                } else {
                    results.push(charge(proof, citeFact(datum)));
                }
            } else {
                premises = results.splice(task.start, task.count);
                results.push(charge(proof, applyRule(task.tag, task.args, premises, proof)));
            }
        }
        return results[0];
    }

    function prove(datum, goal) {
        var proof = {goal: goal, aliases: [], history: [], room: limit, checked: table()};
        var steps, tag, index, conclusion;
        if (datum.kind !== PAIR) {
            steps = [datum];
        } else {
            tag = natural(datum.car);
            if (tag === 11) {
                steps = items(datum.cdr);
                need(steps.length >= 2, "Symbol table needs its list and at least one deduction");
                proof.aliases = properSymbols(steps.shift());
                need(proof.aliases.length, "Symbol table must be nonempty");
            } else if (isInteger(datum.car) && datum.car.sign >= 0) {
                steps = [datum];
            } else {
                steps = items(datum);
            }
        }
        for (index = 0; index < steps.length; index += 1) {
            conclusion = deduction(steps[index], proof);
            proof.history.push(conclusion);
        }
        need(conclusion && includesClause(goal, conclusion), "Last clause does not prove this goal");
    }

    function selectedMeasure(definition, member, selector) {
        var formals = definition.definitions[member].formals.items;
        var index = natural(selector);
        need(index > 0 && index <= formals.length, "Measure selector does not name a formal");
        return call(countFunction, [formals[index - 1]]);
    }

    function countGroups(form) {
        var data = form.data, groups = [], index = 0, grounds, selectors, selector, repetitions;
        while (index < data.length) {
            grounds = [];
            selectors = [];
            while (index < data.length && integerSign(data[index], -1)) {
                grounds.push(data[index]);
                index += 1;
            }
            need(grounds.length, "Count group needs one or more ground indices");
            while (index < data.length && !integerSign(data[index], -1)) {
                selector = data[index];
                repetitions = one;
                if (selector.kind === PAIR) {
                    selector = fields(selector, 2);
                    need(integerSign(selector[1], 1), "Count repetition must be positive");
                    repetitions = selector[1].n;
                    selector = selector[0];
                }
                need(integerSign(selector, 1), "Count selector must be positive");
                selectors.push({formal: selector, repetitions: repetitions});
                index += 1;
            }
            need(selectors.length, "Count group needs one or more selectors");
            groups.push({grounds: grounds, selectors: selectors});
        }
        need(groups.length, "Count form must have at least one group");
        return {groups: groups, group: 0, selector: 0, left: groups[0].selectors[0].repetitions, place: place};
    }

    function takeSelector(source) {
        var count = source.count;
        var group = count.groups[count.group], selector = group.selectors[count.selector];
        var certificate = {word: "c", grounds: group.grounds, formal: selector.formal};
        place = count.place;
        if (compareMagnitude(count.left, one) > 0) {
            count.left = subtractMagnitude(count.left, one);
        } else {
            count.selector += 1;
            if (count.selector === group.selectors.length) {
                count.selector = 0;
                count.group += 1;
                group = count.groups[count.group];
            }
            if (group) {
                count.left = group.selectors[count.selector].repetitions;
            } else {
                source.count = null;
            }
        }
        return certificate;
    }

    function proveCount(definition, certificate) {
        need(definition.entry === "measure" && definition.known.length === 1,
            "Count certificate needs a recursive single-function definition");
        var measure = selectedMeasure(definition, 0, certificate.formal);
        var bindings = table(), index;
        bindings[countVariable.id] = measure.cdr.car;
        var ground = certificate.grounds.map(function (number) {
            return groundClause(number).map(function (literal) {
                return applyBindings(literal, bindings);
            });
        });
        var goals = terminationGoals(definition, [measure]);
        need(ground.length <= goals.length, "Count certificate has unused ground indices");
        for (index = 0; index < goals.length; index += 1) {
            need(includesClause(goals[index], ground[Math.min(index, ground.length - 1)]),
                "Count ground clause does not prove this termination obligation");
        }
    }

    // Returns true when a skip supplies the entry. The caller counts it
    // according to the statement and the field that contains it.
    function finishEntry(definition, form) {
        if (form.word === "skip") {
            exactData(form, 0);
            return true;
        }
        if (form.word === "c") {
            proveCount(definition, form);
            return false;
        }
        need(form.word === "by", "Expected by, c or skip for the pending statement");
        var data = form.data, index, goals, terms, operands = 0;
        if (definition.entry === "theorem") {
            goals = [definition.facts[0][1]];
        } else {
            operands = definition.known.length;
            need(data.length >= operands, "Entry does not supply all measures or witnesses");
            terms = data.slice(0, operands);
            if (definition.entry === "measure") {
                for (index = 0; index < terms.length; index += 1) {
                    if (isInteger(terms[index])) {
                        terms[index] = selectedMeasure(definition, index, terms[index]);
                    }
                }
                goals = terminationGoals(definition, terms);
            } else {
                goals = witnessGoals(definition, terms);
            }
        }
        exactData(form, operands + goals.length);
        for (index = 0; index < goals.length; index += 1) {
            prove(data[operands + index], goals[index]);
        }
        return false;
    }

    function admitLemma(form) {
        need(form.data.length >= 3, "Lemma needs a name, proof and one or more literals");
        var name = form.data[0], literals = form.data.slice(2), index;
        freshName(name, false, false);
        for (index = 0; index < literals.length; index += 1) {
            checkTerm(literals[index], null, null, false);
        }
        prove(form.data[1], literals);
        facts[name.id] = literals;
    }

    function checkStatementEntry(statement, proofInput, inLibrary) {
        var statementPlace = place, form, definition;
        if (inLibrary && !proofInput.count && !remains(proofInput)) {
            return false;
        }
        while (true) {
            form = nextEntry();
            if (form.word === "define") {
                definition = prepareDefine(form.data, false);
                if (definition.entry && finishEntry(definition, nextEntry())) {
                    skipped += 1;
                }
                establish(definition);
            } else if (form.word === "lemma") {
                admitLemma(form);
            } else if (form.word === "choose") {
                admitChoose(form.data, false);
            } else {
                if (finishEntry(statement, form)) {
                    if (inLibrary) {
                        return false;
                    }
                    skipped += 1;
                }
                return true;
            }
        }

        function nextEntry() {
            if (proofInput.count) {
                return takeSelector(proofInput);
            }
            var next = nextForm(proofInput);
            if (!next) {
                place = statementPlace;
                reject("Missing entry for a statement with obligations");
            }
            if (next.word === "end") {
                exactData(next, 0);
                place = statementPlace;
                reject("Proof entries end before the pending statement is proved");
            }
            if (next.word === "c") {
                proofInput.count = countGroups(next);
                return takeSelector(proofInput);
            }
            return next;
        }
    }

    function finished(source) {
        if (source.count) {
            place = source.count.place;
            reject("Count form has unused selectors");
        }
        if (remains(source)) {
            locate(source, source.number + 1, source.pos);
            reject("Proof input remains after the last statement");
        }
    }

    try {
        loadGround(input("ground", ground));
        var libraryInput = input("library", library);
        var statementInput = input("statements", statements);
        var proofInput = input("proofs", proofs);
        var libraryProofInput = input("library-proofs", libraryProofs || "");
        var form;
        while ((form = nextForm(libraryInput, seen))) {
            admit(form, libraryProofInput, true, startupAudit);
        }
        finished(libraryProofInput);
        while ((form = nextForm(statementInput, seen))) {
            admit(form, proofInput, false);
        }
        finished(proofInput);
        if (skipped || assumed || givenDefinitions || givenFacts) {
            return "provisional skipped " + skipped + " assumed " + assumed +
                " given-definitions " + givenDefinitions + " given-facts " + givenFacts + "\n";
        }
        return "accepted\n";
    } catch (error) {
        if (error && error.rejection === reject) {
            return error.text;
        }
        throw error;
    }
}

if (typeof module === "object" && module.exports) {
    module.exports = checkBoymoo;
}
