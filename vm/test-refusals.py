"""Check which texts the compiler refuses, with which message, and which it takes.

Run from the repository root. Each text follows (in-package "ACL2"). The
last ones go to the compiler without ACL2's library in front. ACL2 refuses
most of the texts in BAD. It takes some: those that Core writes in one way
only, such as +5 for 5, and those that Kestrel does not support, such as a
local attachment. vm/COMPILER.md describes both kinds.
"""

from pathlib import Path
import re
import subprocess

# A constrained function F of one argument, with a local witness.
F = '(encapsulate (((F *) => *)) (LOCAL (DEFUN F (X) X))) '
G = '(defun G (X) (DECLARE (XARGS KEYWORD::GUARD T)) X) '
# The inspection takes these. The programs of the first two refuse when they run.
GOOD = [
    '(defmacro ID (X) X) (defun MAIN (X) (ID X))',
    '(defun MAIN (X) (STRING-UPCASE X))',
    '(defun MAIN (X) X)',
    '(defun MAIN (X) (CONS X (QUOTE -3/4)))',
    '(defun MAIN (X) (CONS X (QUOTE #C(1/2 -3))))',
    '(defun MAIN (X) (CONS X (QUOTE #\\S)))',
    '(defun MAIN (X) X) (defun MAIN (X) X)',
    '(defun MAIN (X) (CONS X (QUOTE (A . B))))',
    '(defun MAIN (X) (CONS X (QUOTE "a \\"b\\" \\\\ c")))',
    '(defun MAIN (X) (DECLARE (XARGS KEYWORD::NON-EXECUTABLE T)) (RETURN-LAST (QUOTE PROGN) (THROW-NONEXEC-ERROR (QUOTE MAIN) (CONS X (QUOTE NIL))) X))',
    F + '(defattach F ATOM) (defun MAIN (X) (F X))',
    '(encapsulate (((F *) => * KEYWORD::FORMALS (X) KEYWORD::GUARD (STRINGP X))) (LOCAL (DEFUN F (X) X))) (defattach F LENGTH) (defun MAIN (X) (F X))',
    F + G + '(defattach F G) (defattach F NOT) (defun MAIN (X) (F X))',
    F + '(encapsulate (((H *) => *)) (LOCAL (DEFUN H (X) X))) ' + G + '(defattach F H) (defattach H G) (defun MAIN (X) (F X))',
    F + '(defun *BM* (X) (DECLARE (XARGS KEYWORD::GUARD T)) X) (defattach F *BM*) (defun MAIN (X) (F X))',
    '(encapsulate (((&BM *) => *)) (LOCAL (DEFUN &BM (X) X))) (defattach &BM NOT) (defun MAIN (X) (&BM X))',
    '(encapsulate (((F *) => *)) (LOCAL (DEFUN F (X) X)) (DEFTHM F-SAME (EQUAL (F X) (F X)) KEYWORD::RULE-CLASSES NIL)) (defattach F NOT) (defun MAIN (X) (F X))',
    '(defun MAIN (X) (RETURN-LAST (QUOTE MBE1-RAW) X X))',
    '(defun MAIN (X) (DECLARE (XARGS KEYWORD::MODE KEYWORD::PROGRAM)) (CONS X (QUOTE (RETURN-LAST (QUOTE MBE1-RAW) A B))))',
    '(defun MAIN (X) (DECLARE (XARGS KEYWORD::MODE KEYWORD::PROGRAM)) (LET ((RETURN-LAST (QUOTE MBE1-RAW))) (CONS RETURN-LAST X)))',
    '(defstobj BOX) (defun MAIN (X) (IF (BOXP X) X X))',
    '(defstobj BOX) (defstobj BOX) (defun MAIN (X) X)',
    '(defpkg "P" (QUOTE NIL)) (in-package "P") (ACL2::defstobj |box|) (ACL2::defun ACL2::MAIN (X) (COMMON-LISP::IF (|boxP| X) X X))',
    '(defpkg "P" (QUOTE (DEFUN NIL T TABLE))) (in-package "P") (defun ACL2::MAIN (X) X) (table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))',
    '(defpkg "P" (QUOTE NIL)) (in-package "P") (ACL2::defun ACL2::MAIN (X) X)',
    '(in-package "COMMON-LISP") (defun ACL2::MAIN (ACL2::X) ACL2::X) (in-package "ACL2")',
    '(defpkg "P" (QUOTE (KEYWORD::APPLE CAR ZEBRA))) (defun MAIN (X) (CONS X (PKG-IMPORTS (QUOTE "P"))))',
    '(defun MAIN (X) X) (table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE MAIN)) (table BOYMOO-PROGRAM KEYWORD::HEAP-LIMIT 1024)',
    '(defun MAIN (X) X) (table SOME-TABLE (QUOTE A) 1)',
    '(set-bogus-mutual-recursion-ok T) (mutual-recursion (DEFUN G (X) X) (DEFUN MAIN (X) X))',
    '(local (DEFTHM L (EQUAL X X) KEYWORD::RULE-CLASSES NIL)) (local (DEFTHMD M (EQUAL (CAR (CONS X Y)) X))) (local (IN-THEORY (DISABLE CAR-CONS))) (defun MAIN (X) X)',
    '(local (INCLUDE-BOOK "arithmetic/top" KEYWORD::DIR KEYWORD::SYSTEM)) (defun MAIN (X) X)',
]
# Conditionals, each in the one before, and a chain of functions, each with
# the number of functions that the module must have.
DEEP = [('(defun MAIN (X) ' + '(IF (QUOTE T) ' * n + 'X' + ' X)' * n + ')', 1) for n in (2047, 2048)] + [
    ('(defun F0 (X) X) ' + ' '.join(f'(defun F{i} (X) (F{i - 1} X))' for i in range(1, n - 1)) +
     f' (defun MAIN (X) (F{n - 2} X))', n) for n in (512, 513)]
# ACL2 refuses these. The inspection takes them, as vm/COMPILER.md says: their
# definitions, taken as they stand, mean what the module does.
TAKEN = [
    '(defun MAIN (X) (NOWHERE X))',
    '(defun MAIN (X) (IF X (NOWHERE X) (NOWHERE X X)))',
    '(defun MAIN (X) (DECLARE (XARGS KEYWORD::GUARD T KEYWORD::GUARD T)) X)',
    '(defattach F CAR) (defun MAIN (X) (F X))',
    '(defchoose F (Y) (X Z) (EQUAL Y (CONS X Z))) (defattach F CONS) (defun MAIN (X) (F X X))',
    '(encapsulate (((H * *) => *) ((F *) => *)) (LOCAL (DEFUN H (X Y) X)) (LOCAL (DEFUN F (X) X))) (defattach F H) (defattach H NOWHERE) (defun MAIN (X) (F X))',
    '(verify-termination BODY) ' + F + '(defattach F BODY) (defun MAIN (X) (F X))',
    '(encapsulate (((F *))) (LOCAL (DEFUN F (X) X))) (defattach F NOT) (defun MAIN (X) (F X))',
    '(encapsulate GARBAGE) (defun MAIN (X) X)',
    '(defstobj BOX) (defun BOX (X) X) (defun MAIN (X) (BOX X))',
    '(defthm G (EQUAL X X)) (defun G (X) X) (defun MAIN (X) (G X))',
    '(mutual-recursion (DEFUN G (X) X) (DEFUN MAIN (X) X))',
    '(defun MAIN (X) (G X)) (defun G (X) X)',
    '(defun MAIN (COMMON-LISP::PI) COMMON-LISP::PI)',
    '(defmacro)',
    '(defpkg "LISP" (QUOTE NIL))',
    '(defun MAIN (X) (DECLARE (XARGS KEYWORD::GUARD Y)) X)',
]
# Each text with its message.
BAD = [
    ('(defpkg "PP" (QUOTE NIL)) (defmacro PP::TABLE (A B C) (DECLARE (IGNORE A B C)) (QUOTE NIL)) (in-package "PP") (table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))',
     'the current package has another symbol of this name, in (table ACL2::BOYMOO-PROGRAM ...)'),
    ('(defpkg "PP" (QUOTE NIL)) (in-package "PP") (defun ACL2::MAIN (X) X)',
     'the current package has another symbol of this name, in (defun ACL2::MAIN ...)'),
    (F + '(defattach F CONS) (defun MAIN (X) (F X X))',
     'ACL2::F is declared with another number of arguments'),
    ('(defchoose F (Y) (X) (EQUAL X Y)) (defattach F CONS) (defun MAIN (X) (CAR (F X X)))',
     'ACL2::F is declared with another number of arguments'),
    ('(encapsulate ((F (X) T)) (LOCAL (DEFUN F (X) X))) (defattach F CONS) (defun MAIN (X) (F X X))',
     'a signature begins with a function and its arguments in one list, in (encapsulate ...)'),
    ('(encapsulate (((F *) => *) GARBAGE) (LOCAL (DEFUN F (X) X)))',
     'a signature begins with a function and its arguments in one list, in (encapsulate ...)'),
    ('(encapsulate (((H * *) => *) ((F *) => *)) (LOCAL (DEFUN H (X Y) X)) (LOCAL (DEFUN F (X) X))) (defattach F H)',
     'ACL2::F is declared with another number of arguments'),
    ('(encapsulate (((H * *) => *) ((F *) => *)) (LOCAL (DEFUN H (X Y) X)) (LOCAL (DEFUN F (X) X))) (defattach F H) (defattach H CONS)',
     'ACL2::F is declared with another number of arguments'),
    ('(defpkg "P" (QUOTE (COMMON-LISP::TABLE))) (in-package "P") (table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))',
     'the current package has another symbol of this name, in (table ACL2::BOYMOO-PROGRAM ...)'),
    ('(in-package "COMMON-LISP") (table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE ACL2::MAIN))',
     'the current package has another symbol of this name, in (table ACL2::BOYMOO-PROGRAM ...)'),
    ('(defpkg "BM-ORDER" (QUOTE (ZEBRA KEYWORD::APPLE CAR)))',
     'the imports of the package "BM-ORDER" are not in the order of their names, in (defpkg "BM-ORDER" ...)'),
    ('(defpkg "P" (QUOTE (CAR CAR)))',
     'a package imports two symbols with the name of COMMON-LISP::CAR, in (defpkg "P" ...)'),
    ('(defun CONSTANTLY (X) X) (defun MAIN (X) (CONSTANTLY X))',
     'COMMON-LISP::CONSTANTLY cannot be defined, in (defun COMMON-LISP::CONSTANTLY ...)'),
    ('(defun G (X) X) (defattach CONSTANTLY G)',
     'nothing can be attached to COMMON-LISP::CONSTANTLY'),
    ('(defstobj COMMON-LISP::ARRAY)',
     'COMMON-LISP::ARRAYP cannot be defined, in (defstobj COMMON-LISP::ARRAY ...)'),
    ('(defun G (FN ARGS) (QUOTE "mine")) (defattach (APPLY$-USERFN G) KEYWORD::SYSTEM-OK T)',
     'nothing can be attached to ACL2::APPLY$-USERFN'),
    ('(defpkg "" (QUOTE NIL))',
     'a package has a name and a quoted list of symbols, in (defpkg "" ...)'),
    ('(defpkg "P" (QUOTE (ACL2-PKG-WITNESS)))',
     'a package does not import the symbol that stands for it, in (defpkg "P" ...)'),
    ('(defun GETPROPC (X) (QUOTE "mine"))',
     'ACL2::GETPROPC is a name of ACL2 and cannot be defined'),
    ('(defattach (GETPROPC G) KEYWORD::SYSTEM-OK T)',
     'nothing can be attached to ACL2::GETPROPC'),
    ('(defattach (ILLEGAL G) KEYWORD::SYSTEM-OK T)',
     'nothing can be attached to ACL2::ILLEGAL'),
    ('(defstobj COMMON-LISP::PLUS)',
     'COMMON-LISP::PLUSP cannot be defined, in (defstobj COMMON-LISP::PLUS ...)'),
    ('(defstobj RATIONAL-LIST)',
     'ACL2::RATIONAL-LISTP is a name of ACL2 and cannot be defined'),
    ('(encapsulate NIL (TABLE BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE MAIN)))',
     'it holds an event that is neither local nor a theorem, in (encapsulate COMMON-LISP::NIL ...)'),
    ('(defun G (X) X) ' + F + '(encapsulate NIL (LOCAL (DEFTHM L T)) (DEFATTACH F G))',
     'it holds an event that is neither local nor a theorem, in (encapsulate COMMON-LISP::NIL ...)'),
    ('(encapsulate (((F *) => *)) (LOCAL (DEFUN F (X) X)) (DEFUN G (X) X))',
     'it holds an event that is neither local nor a theorem, in (encapsulate ...)'),
    ('(defun MAIN (X) (DECLARE (XARGS KEYWORD::MODE KEYWORD::PROGRAM)) (CAR (RETURN-LAST (QUOTE MBE1-RAW) X (CONS X X))))',
     'ACL2::MAIN is in program mode, and its body has an MBE, in (defun ACL2::MAIN ...)'),
    ('(mutual-recursion (DEFUN F (X) (DECLARE (XARGS KEYWORD::MODE KEYWORD::PROGRAM)) (G X)) (DEFUN G (X) (RETURN-LAST (QUOTE MBE1-RAW) X (F X))))',
     'ACL2::G is in program mode, and its body has an MBE, in (mutual-recursion ...)'),
    ('(defun MAIN (X) (DECLARE (XARGS KEYWORD::MODE KEYWORD::PROGRAM)) (LET ((QUOTE (RETURN-LAST (QUOTE MBE1-RAW) X (CONS X X)))) QUOTE))',
     'ACL2::MAIN is in program mode, and its body has an MBE, in (defun ACL2::MAIN ...)'),
    ('(mutual-recursion (DEFUN F (X) (DECLARE (XARGS KEYWORD::NON-EXECUTABLE T)) (RETURN-LAST (QUOTE PROGN) (THROW-NONEXEC-ERROR (QUOTE F) (CONS X (QUOTE NIL))) X)) (DEFUN MAIN (X) X))',
     'ACL2::MAIN is not executable, and its body does not stop, in (mutual-recursion ...)'),
    (F + '(defun G (X) X) (local (DEFATTACH F G))',
     'a local event is a theorem, a theory or a book, in (local ...)'),
    (F + '(defattach F NOT) (local (INCLUDE-BOOK "arithmetic/top" KEYWORD::DIR KEYWORD::SYSTEM))',
     'a local book stands after an attachment, in (local ...)'),
    ('(defaxiom CAR-CONS (EQUAL X Y) KEYWORD::RULE-CLASSES NIL)',
     'a program has no axiom of its own, in (defaxiom ACL2::CAR-CONS ...)'),
    ('(defaxiom SAME (EQUAL X Y))',
     'a program has no axiom of its own, in (defaxiom ACL2::SAME ...)'),
    ('(local (DEFUN MAIN (X) X))',
     'a local event is a theorem, a theory or a book, in (local ...)'),
    ('(table ACL2-DEFAULTS-TABLE KEYWORD::DEFUN-MODE KEYWORD::PROGRAM)',
     'a definition in Core states its own mode, in (table ACL2::ACL2-DEFAULTS-TABLE ...)'),
    ('(defun MAIN (X) (DECLARE (XARGS KEYWORD::NON-EXECUTABLE T)) (RETURN-LAST (QUOTE PROGN) (THROW-NONEXEC-ERROR) X))',
     'ACL2::MAIN is not executable, and its body does not stop, in (defun ACL2::MAIN ...)'),
    ('(defun MAIN (X) (DECLARE (XARGS KEYWORD::NON-EXECUTABLE NIL KEYWORD::NON-EXECUTABLE T)) X)',
     'ACL2::MAIN is not executable, and its body does not stop, in (defun ACL2::MAIN ...)'),
    ('(defun BOXP (X) (QUOTE "mine")) (defstobj BOX)',
     'ACL2::BOXP has another definition, in (defstobj ACL2::BOX ...)'),
    ('(defstobj BOX) (defun BOXP (X) (QUOTE "mine"))',
     'ACL2::BOXP has another definition, in (defun ACL2::BOXP ...)'),
    ('(defun CREATE-BOX NIL (QUOTE "mine")) (defstobj BOX)',
     'ACL2::CREATE-BOX has another definition, in (defstobj ACL2::BOX ...)'),
    ('(defpkg "P" (QUOTE (BOXP))) (in-package "P") (ACL2::defstobj BOX)',
     'P::BOXP is not a symbol, since its package imports one of that name, in (defstobj P::BOX ...)'),
    ('(defpkg "P" (QUOTE (CREATE-BOX))) (in-package "P") (ACL2::defstobj BOX)',
     'P::CREATE-BOX is not a symbol, since its package imports one of that name, in (defstobj P::BOX ...)'),
    ('(defstobj ACL2-NUMBER)',
     'ACL2::ACL2-NUMBERP cannot be defined, in (defstobj ACL2::ACL2-NUMBER ...)'),
    ('(defstobj COMPLEX-RATIONAL)',
     'ACL2::COMPLEX-RATIONALP cannot be defined, in (defstobj ACL2::COMPLEX-RATIONAL ...)'),
    ('(defun G (X) X) (defun F (X) X) (defattach F G)',
     'nothing can be attached to ACL2::F'),
    ('(defun G (X) X) (defattach F G) (defun F (X) X)',
     'nothing can be attached to ACL2::F'),
    ('(defun G (X) X) (defstobj BOX) (defattach BOXP G)',
     'nothing can be attached to ACL2::BOXP'),
    ('(defun G (X) X) (defattach BOXP G) (defstobj BOX)',
     'nothing can be attached to ACL2::BOXP'),
    ('(defun G (X) X) (defattach ZP G)',
     'nothing can be attached to ACL2::ZP'),
    ('(defun G (X Y) X) (defattach (MV-NTH G) KEYWORD::SYSTEM-OK T)',
     'nothing can be attached to ACL2::MV-NTH'),
    ('(defun G (X) X) (defattach IDENTITY G)',
     'nothing can be attached to COMMON-LISP::IDENTITY'),
    ('(defun G (X) X) (defattach LENGTH G)',
     'nothing can be attached to COMMON-LISP::LENGTH'),
    ('(defun G (X Y) Y) (defattach THROW-NONEXEC-ERROR G)',
     'an attachment names two functions, in (defattach ACL2::THROW-NONEXEC-ERROR ...)'),
    ('(defun IDENTITY (X) (QUOTE "mine"))',
     'COMMON-LISP::IDENTITY cannot be defined, in (defun COMMON-LISP::IDENTITY ...)'),
    ('(defun HARD-ERROR (X Y Z) X)',
     'ACL2::HARD-ERROR cannot be defined, in (defun ACL2::HARD-ERROR ...)'),
    ('(defun NOT (X) (QUOTE "mine"))',
     'COMMON-LISP::NOT has another definition, in (defun COMMON-LISP::NOT ...)'),
    ('(defun RETURN-LAST (Y) Y) (defun MAIN (X) (RETURN-LAST X X X))',
     'ACL2::RETURN-LAST has another definition, in (defun ACL2::RETURN-LAST ...)'),
    ('(defun MAIN (X) (LENGTH X X))',
     'COMMON-LISP::LENGTH is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (RETURN-LAST (QUOTE MBE1-RAW)))',
     'ACL2::RETURN-LAST is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defattach F ENDP) (defattach G F) (defun MAIN (X) (G X X))',
     'ACL2::G is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (DECLARE (XARGS KEYWORD::NON-EXECUTABLE T)) (RETURN-LAST (QUOTE MBE1-RAW) (THROW-NONEXEC-ERROR (QUOTE MAIN) (CONS X (QUOTE NIL))) X))',
     'ACL2::MAIN is not executable, and its body does not stop, in (defun ACL2::MAIN ...)'),
    ('(table BOYMOO-PROGRAM KEYWORD::ENTRY (PICK MAIN))',
     'an entry is a quoted name, in (table ACL2::BOYMOO-PROGRAM ...)'),
    ('(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE MAIN) KEYWORD::PUT)',
     'a setting of the program is a keyword and a value, in (table ACL2::BOYMOO-PROGRAM ...)'),
    ('(table BOYMOO-PROGRAM (QUOTE KEYWORD::ENTRY) (QUOTE MAIN))',
     'a setting of the program is a keyword and a value, in (table ACL2::BOYMOO-PROGRAM ...)'),
    ('(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE QUOTE))',
     'the entry COMMON-LISP::QUOTE is not a function'),
    ('(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE LAMBDA))',
     'the entry COMMON-LISP::LAMBDA is not a function'),
    ('(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE LET))',
     'the entry COMMON-LISP::LET is not a function'),
    ('(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE MV-LET))',
     'the entry ACL2::MV-LET is not a function'),
    ('(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE MV))',
     'the entry ACL2::MV is not a function'),
    ('(defun MAIN (X) X',
     'an event is not finished: (defun MAIN (X) X'),
    ('(defun MAIN (X) X))',
     'not an event: )'),
    ('FOO (defun MAIN (X) X)',
     'not an event: FOO (defun MAIN (X) X)'),
    ('(defun MAIN (X) (QUOTE "abc))',
     'not the text of a datum: "abc))'),
    ('(defun MAIN (X) (QUOTE "a\\bc"))',
     'not the text of a datum: "a\\bc"))'),
    ('(defpkg "P" (QUOTE NIL)) (defpkg "\\P" (QUOTE (CAR)))',
     'not the text of a datum: "\\P" (QUOTE (CAR)))'),
    ('(defun MAIN (X) (QUOTE |abc))',
     'not the text of a datum: |abc))'),
    ('(defun MAIN (X) (|CAR| X))',
     'not the text of a datum: |CAR| X))'),
    ('(defun MAIN (X) (car X))',
     'not the text of a datum: car X))'),
    ('(defun MAIN (X)\tX)',
     'not the text of a datum: \tX)'),
    ('(defun MAIN (X) (QUOTE +5))',
     'not the text of a datum: +5))'),
    ('(defun MAIN (X) (QUOTE -0))',
     'not the text of a datum: -0))'),
    ('(defun MAIN (X) (QUOTE 007))',
     'not the text of a datum: 007))'),
    ('(defun MAIN (X) (QUOTE 2/4))',
     'not the text of a datum: 2/4))'),
    ('(defun MAIN (X) (QUOTE 3/1))',
     'not the text of a datum: 3/1))'),
    ('(defun MAIN (X) (QUOTE 1.5))',
     'not the text of a datum: 1.5))'),
    ('(defun MAIN (X) (QUOTE #C(1 0)))',
     'not the text of a datum: #C(1 0)))'),
    ('(defun MAIN (X) (QUOTE #\\Space))',
     'not the text of a datum: #\\Space))'),
    ("(defun MAIN (X) (QUOTE #'CAR))",
     "not the text of a datum: #'CAR))"),
    ("(defun MAIN (X) 'X)",
     "not the text of a datum: 'X)"),
    ('(defun MAIN (X) Y)',
     'ACL2::Y is not a variable that is bound here, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) ((LAMBDA (Y) X) X))',
     'ACL2::X is not a variable that is bound here, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) 5)',
     '5 is not a variable that is bound here, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) "abc")',
     '"abc" is not a variable that is bound here, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) NIL)',
     'COMMON-LISP::NIL is not a variable that is bound here, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (QUOTE))',
     'QUOTE takes one datum, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (QUOTE A B))',
     'QUOTE takes one datum, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (IF X X))',
     'COMMON-LISP::IF is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (IF X X X X))',
     'COMMON-LISP::IF is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (CAR X X))',
     'COMMON-LISP::CAR is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun F (X Y) X) (defun MAIN (X) (F X))',
     'ACL2::F is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (F X)) (defun F (X Y) X)',
     'ACL2::F is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) ((LAMBDA (Y) Y) X X))',
     'a lambda is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) ((LAMBDA (Y Y) Y) X X))',
     'the variable ACL2::Y is bound twice, in the definition of ACL2::MAIN'),
    ('(defun F (X X) X) (defun MAIN (X) X)',
     'the variable ACL2::X is bound twice, in (defun ACL2::F ...)'),
    ('(defun F (*X*) *X*) (defun MAIN (X) X)',
     'ACL2::*X* cannot be a variable, in (defun ACL2::F ...)'),
    ('(defun F (KEYWORD::X) KEYWORD::X) (defun MAIN (X) X)',
     'KEYWORD::X cannot be a variable, in (defun ACL2::F ...)'),
    ('(defun MAIN (X) (CAR X) X)',
     'only declarations stand between the variables and the body, in (defun ACL2::MAIN ...)'),
    ('(defun MAIN (X Y) X)',
     'the entry ACL2::MAIN does not take one argument'),
    ('(defun MAIN NIL (QUOTE "a"))',
     'the entry ACL2::MAIN does not take one argument'),
    ('(defun CAR (X) X) (defun MAIN (X) X)',
     'COMMON-LISP::CAR cannot be defined, in (defun COMMON-LISP::CAR ...)'),
    ('(defun LENGTH (X) X) (defun MAIN (X) (LENGTH X))',
     'COMMON-LISP::LENGTH has another definition, in (defun COMMON-LISP::LENGTH ...)'),
    ('(defun STRING< (X Y) (LENGTH X)) (defun MAIN (X) (STRING< X X))',
     'COMMON-LISP::STRING< has another definition, in (defun COMMON-LISP::STRING< ...)'),
    ('(defun STRING<-L (X Y I) I) (defun MAIN (X) (STRING< X X))',
     'ACL2::STRING<-L has another definition, in (defun ACL2::STRING<-L ...)'),
    ('(defun MAIN (X) X) (defun MAIN (X) (CAR X))',
     'ACL2::MAIN has another definition, in (defun ACL2::MAIN ...)'),
    ('(defun MAIN (X) (SYMBOL-NAME (QUOTE MISSING::ABSENT)))',
     'no package is declared for MISSING::ABSENT, in (defun ACL2::MAIN ...)'),
    ('(defun MAIN (X) (SYMBOL-PACKAGE-NAME (QUOTE ACL2::CAR)))',
     'ACL2::CAR is not a symbol, since its package imports one of that name, in (defun ACL2::MAIN ...)'),
    ('(defattach F F) (defun MAIN (X) (F X))',
     'the attachment of ACL2::F leads into a circle'),
    ('(defattach F G) (defattach G F) (defun MAIN (X) (F X))',
     'the attachment of ACL2::G leads into a circle'),
    ('(defun G (X Y) X) (defattach F G) (defun MAIN (X) (F X))',
     'ACL2::F is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defstobj BOX (V KEYWORD::INITIALLY 0)) (defun MAIN (X) (IF (BOXP X) X X))',
     'a single-threaded object has no fields in Core, in (defstobj ACL2::BOX ...)'),
    ('(defunn MAIN (X) X)',
     'Core has no event defunn, in (defunn ACL2::MAIN ...)'),
    ('(DEFUN MAIN (X) X)',
     'Core has no event DEFUN, in (DEFUN ACL2::MAIN ...)'),
    ('(in-package "NOWHERE") (defun MAIN (X) X)',
     'no such package is open, in (in-package "NOWHERE" ...)'),
    ('(defun MAIN (X) (DECLARE (XARGS KEYWORD::NON-EXECUTABLE T)) X)',
     'ACL2::MAIN is not executable, and its body does not stop, in (defun ACL2::MAIN ...)'),
    ('(defun MAIN (X) (QUOTE (A . (B))))',
     'a dot is out of place, in (defun ACL2::MAIN ...)'),
    ('(defun MAIN (X) (QUOTE (A . NIL)))',
     'a dot is out of place, in (defun ACL2::MAIN ...)'),
    ('(defun MAIN (X) (CAR . X))',
     'COMMON-LISP::CAR is called with a different number of arguments, in the definition of ACL2::MAIN'),
    ('(defun MAIN (X) (MV-LET (A) X A))',
     'MV-LET takes two variables or more, a value, a declaration and a body, in the definition of ACL2::MAIN'),
    ('(defpkg "P" NIL) (defpkg "P" (QUOTE (CAR))) (defun MAIN (X) X)',
     'the package "P" is declared twice, in (defpkg "P" ...)'),
    ('(defpkg "P" NIL "a string") (defun MAIN (X) (QUOTE P::A))',
     'a package has no other argument in Core, in (defpkg "P" ...)'),
    ('(defun MAIN (X) (LET ((A X) (B X)) A))',
     'LET binds one variable in Core, in the definition of ACL2::MAIN'),
    ('(defattach F IF) (defun MAIN (X) (F X X X))',
     'an attachment names two functions, in (defattach ACL2::F ...)'),
]


# The functions with an instruction or a reading of their own, and their
# numbers of arguments. Without the library too they are ACL2's.
KNOWN = {'NOT': 1, 'NULL': 1, 'ATOM': 1, 'ENDP': 1, 'EQ': 2, 'EQL': 2, '=': 2, 'NTH': 2,
         'LENGTH': 1, 'CHAR': 2, 'SUBSEQ': 3, 'ASH': 2, 'ZP': 1, 'MV-NTH': 2,
         'BINARY-LOGXOR': 2, 'RETURN-LAST': 3, 'STRING-APPEND': 2, 'STRING-APPEND-LST': 1,
         'STRING<': 2}
IMPORTS = ' '.join('COMMON-LISP::' + name for name in
                   ('DEFUN DEFMACRO IN-PACKAGE IF QUOTE LAMBDA LET NOT NULL ATOM ENDP EQ EQL = NTH LENGTH CHAR SUBSEQ ASH STRING<').split())
BASIS = ''.join(f'(defpkg "{name}" (COMMON-LISP::QUOTE COMMON-LISP::NIL))\n' for name in ('COMMON-LISP', 'KEYWORD'))
BARE_GOOD = ['(defun MAIN (X) (MV-LET (A B) (MV X X) A))']
BARE_BAD = ['(defattach MV-NTH ATOM)', '(defun LEN (X) (QUOTE "mine"))', '(defun G (X) X) (defattach LEN G)',
            '(defpkg "COMMON-LISP" (QUOTE (KEYWORD::NIL)))',
            '(defpkg "KEYWORD" (QUOTE (CAR)))']
for name, count in KNOWN.items():
    BARE_GOOD.append(f'(defun MAIN (X) ({name}{" X" * count}))')
    BARE_BAD += [f'(defun MAIN (X) ({name}{" X" * (count - 1)}))',
                 f'(defun MAIN (X) ({name}{" X" * (count + 1)}))',
                 f'(defun {name} (Y) (QUOTE "mine"))',
                 f'(defun G (X) X) (defattach {name} G)',
                 f'(defattach F {name}) (defun MAIN (X) (F{" X" * (count + 1)}))']
for name in ('QUOTE', 'LAMBDA', 'LET', 'MV-LET', 'MV'):
    BARE_BAD.append(f'(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE {name}))')


# With these imports the package ACL2 has no event of the names, or another
# one: not those of Common Lisp.
BARE_OTHER = [(text, imports) for imports in ('COMMON-LISP::IF', 'P::DEFUN P::DEFMACRO P::IN-PACKAGE')
              for text in ('(defun MAIN (X) X)', '(defmacro M (X) X)', '(in-package "P")')]
# The check takes a constant of this name for the one that the library gives,
# and an axiom without the library in front for one of ACL2's.
BARE_GOOD += ['(defconst *BOYMOO-INITIAL-NAMES* (QUOTE (F))) (defun LEN (X) (QUOTE "mine")) (defun MAIN (X) (LENGTH X))',
              '(defconst *BOYMOO-INITIAL-NAMES* (QUOTE (F))) (defun STRING<-L (X Y I) X) (defun MAIN (X) (STRING< X X))',
              '(defaxiom SAME (EQUAL X X) KEYWORD::RULE-CLASSES COMMON-LISP::NIL) (defun MAIN (X) X)']


def compile_core(text):
    return subprocess.run(["sh", "vm/compile.sh", "--core"], capture_output=True, timeout=60,
                          input=f'(in-package "ACL2")\n{text}\n'.encode("latin1"))


def compile_bare(text, imports=IMPORTS):
    """What the compiler gives for TEXT without the library, in a package ACL2 with these imports."""
    text = (f'{BASIS}(defpkg "P" (COMMON-LISP::QUOTE COMMON-LISP::NIL))\n'
            f'(ACL2::defpkg "ACL2" (COMMON-LISP::QUOTE ({imports})))\n(ACL2::in-package "ACL2")\n{text}\n')
    return subprocess.run(["sh", "-c", '. vm/native/tools.sh; run "$tools/compiler"'],
                          input=text.encode("latin1"), capture_output=True, timeout=60).stdout


def check(test, cases):
    """Run TEST on each case. It returns a complaint or None."""
    for case in cases:
        complaint = test(case)
        if complaint:
            raise SystemExit(complaint)


def accepted(text):
    result = compile_core(text)
    if result.returncode or not result.stdout.startswith(b"kestrel 1 "):
        return f"refused {text}: {result.stderr.decode()}"


def deep(case):
    text, functions = case
    result = compile_core(text)
    header = result.stdout.split(b"\n")[0].split()
    if result.returncode or header[:2] != [b"kestrel", b"1"] or header[4:] != [str(functions).encode()]:
        return f"{text[:60]}... gave status {result.returncode} and {result.stdout[:40]!r}, not {functions} functions"


def refused(case):
    text, message = case
    result = compile_core(text)
    if (result.returncode, result.stdout, result.stderr.decode()) != (1, b"", f"vm/compile.sh: {message}\n"):
        return f"{text} gave status {result.returncode}, {result.stdout[:80]!r} and {result.stderr!r}"


def bare(case):
    text, imports, start = case
    result = compile_bare(text, imports)
    if not result.startswith(start):
        return f"without the library {text} gave {result[:120]!r}"


def library_names():
    """The inspection's list of the functions that the library defines must be exact. A name
    too many in it could be defined by a program, and without one that is missing every
    program would be refused."""
    source = Path("vm/compiler/check.lisp").read_text()
    listed = re.search(r"\(defconst \*kc-library\*\n  '\(([^)]*)\)\)", source)[1]
    defined = [name for path in ("spec/ground.txt", "bootstrap/startup-library.lisp")
               for name in re.findall(r"^ *\((?:COMMON-LISP::)?defund? (\S+)",
                                      Path(path).read_text("latin1"), re.M | re.I)]
    if sorted(re.findall(r'"([^"]*)"', listed)) != sorted(set(defined)):
        raise SystemExit("*kc-library* in vm/compiler/check.lisp does not name what the library defines.")


library_names()
def theory(name):
    """The simulator of a machine in isa/ is a program with local events and many packages."""
    result = subprocess.run(
        ["sh", "-c", f"sh vm/compile.sh BOYMOO-ISA::{name.upper()}-MAIN $(sh isa/{name}/build.sh --files)"],
        capture_output=True, timeout=120)
    if result.returncode or not result.stdout.startswith(b"kestrel 1 "):
        return f"refused the theory of {name}: {result.stderr.decode()}"


accepted(GOOD[0])  # The first makes the tools, if they are not there.
check(accepted, GOOD + TAKEN)
check(deep, DEEP)
check(refused, BAD)
check(theory, ["x64", "wasm"])
check(bare, [(text, IMPORTS, b"kestrel 1 ") for text in BARE_GOOD] + [(text, IMPORTS, b"!") for text in BARE_BAD]
      + [(text, imports, b"!the current package has another symbol") for text, imports in BARE_OTHER])
print(len(GOOD), "texts and", len(TAKEN), "with faults left to ACL2 accepted,", len(DEEP), "deep programs compiled,", len(BAD), "refused with their messages. Without the library,",
      len(BARE_GOOD), "accepted and", len(BARE_BAD + BARE_OTHER), "refused")
