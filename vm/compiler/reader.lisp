; Read well-formed executable Core events. Atoms retain their canonical
; spellings. Lists of tokens also preserve a dotted tail's separator.
(in-package "ACL2")
(program)

; The low bits of a string hash select a bucket of an immutable binary
; tree. The bucket compares full keys, including any unexamined prefix.
(defun kc-hash (s n stop h)
  (if (or (zp n) (<= n stop)) h
    (kc-hash s (1- n) stop (+ (* 33 h) (char-code (char s (1- n)))))))

(defun kc-path (s)
  (let ((n (length s)))
    (kc-hash s n (- n 10) 0)))

; A NIL value requests a lookup. All entries carry non-NIL values.
(defun kc-index (key val h depth tree)
  (if (zp depth)
      (if val (acons key val tree) (cdr (assoc-equal key tree)))
    (let* ((q (ash h -1)) (left (equal (* 2 q) h))
           (child (if left (car tree) (cdr tree)))
           (x (kc-index key val q (1- depth) child)))
      (cond ((not val) x)
            (left (cons x (cdr tree)))
            (t (cons (car tree) x))))))

(defun kc-get (key tree)
  (kc-index key nil (kc-path key) 11 tree))

(defun kc-put (key value tree)
  (kc-index key value (kc-path key) 11 tree))

(defun kc-elements (x)
  (if (consp x) x nil))

; Each recursive descent of a reader worker consumes at least
; one source byte on its active path. One extra step inspects the
; end of the string. Nested and subsequent lists share this bound.
(defun kc-budget (s)
  (1+ (length s)))

(defun kc-unquote (fuel s i acc)
  (if (or (zp fuel) (>= i (1- (length s)))) (coerce (reverse acc) 'string)
    (let ((j (if (equal (char s i) #\\) (1+ i) i)))
      (kc-unquote (1- fuel) s (1+ j) (cons (char s j) acc)))))

(defun kc-unescape (s i acc)
  (kc-unquote (kc-budget s) s i acc))

(defun kc-decode (s)
  (if (member (char-code (char s 0)) '(34 124))
      (kc-unescape s 1 nil)
    s))

(defun kc-bars (xs)
  (if (endp xs) (list #\|)
    (let* ((c (car xs)) (tail (cons c (kc-bars (cdr xs)))))
      (if (member c '(#\| #\\)) (cons #\\ tail) tail))))

(defun kc-spell (s)
  (let ((xs (coerce s 'list))
        (plain (coerce "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-+*/<=>!?$%&_^~.@" 'list)))
    (if (and xs (subsetp-equal xs plain)) s
      (coerce (cons #\| (kc-bars xs)) 'string))))

; With a delimiter, stop just beyond it. With NIL, stop at the
; first separator after a plain name. Quoted parts permit escapes.
; A plain part ends at whitespace, colon, semicolon or a parenthesis.
; These are the only separators in Core, all with codes below 60.
; CHAR-CODE of NIL is zero. Quoted parts can include byte zero.
(defun kc-span (fuel s i stop)
  (if (zp fuel) i
    (let* ((c (char s i)) (n (char-code c)))
      (if stop
          (if (or (not c) (equal c stop)) (1+ i)
            (kc-span (1- fuel) s
                     (+ i (if (and (equal c #\\) (member stop '(#\| #\"))) 2 1))
                     stop))
        (if (and (< n 60) (or (< n 33) (< 57 n) (equal n 40) (equal n 41))) i
          (kc-span (1- fuel) s (1+ i) nil))))))

(defun kc-through (s i stop)
  (kc-span (kc-budget s) s i stop))

(defun kc-space (fuel s i)
  (if (zp fuel) i
    (let ((c (char s i)))
      (cond ((equal c #\;) (kc-space (1- fuel) s (kc-through s (1+ i) #\Newline)))
            ((or (equal c #\Space) (equal c #\Newline)) (kc-space (1- fuel) s (1+ i)))
            (t i)))))

(defun kc-skip (s i)
  (kc-space (kc-budget s) s i))

(defun kc-part (s i)
  (let ((c (char s i)))
    (if (or (equal c #\|) (equal c #\")) (kc-through s (1+ i) c)
      (kc-through s i nil))))

; A package record contains its quoted name, prefix, hidden flag,
; imports in declaration order and an index for reading bare names.
(defun kc-atom (s i pkg)
  (let* ((c (char s i))
         (j (cond ((equal c #\#)
                   (if (equal (char s (1+ i)) #\\)
                       (+ i 3) (kc-through s (+ 3 i) #\))))
                  (t (kc-part s i))))
         (x (subseq s i j)))
    (cond ((equal (char s j) #\:)
           (let ((k (kc-part s (+ j 2)))) (mv (subseq s i k) k)))
          ((or (not pkg) (equal x ".") (member c '(#\# #\"))
               (member (char x (if (equal c #\-) 1 0)) (coerce "0123456789" 'list)))
           (mv x j))
          (t (mv (or (kc-get x (fifth pkg)) (string-append (second pkg) x)) j)))))

(defun kc-items (fuel s pos pkg event acc)
  (if (zp fuel) (mv (reverse acc) pos)
    (let* ((i (kc-skip s pos)) (c (char s i)))
      (if (or (not c) (equal c #\))) (mv (reverse acc) (1+ i))
        (mv-let (x j) (if (equal c #\() (kc-items (1- fuel) s (1+ i) pkg nil nil)
                        (kc-atom s i (and (not event) pkg)))
          (kc-items (1- fuel) s (max (1+ i) j) pkg nil (cons x acc)))))))

(defun kc-list (s pos pkg event acc)
  (kc-items (kc-budget s) s pos pkg event acc))

(defun kc-name (s)
  (subseq s (+ 2 (kc-part s 0)) nil))

(defun kc-imports (xs tree)
  (if (endp xs) tree
    (kc-imports (cdr xs) (kc-put (kc-name (car xs)) (car xs) tree))))

; Replace an existing declaration in place. Opening a hidden package
; makes it visible for every subsequent occurrence of its name.
(defun kc-package (x ps)
  (if (and (consp ps) (not (equal (second x) (caar ps))))
      (cons (car ps) (kc-package x (cdr ps)))
    (let* ((name (second x)) (xs (kc-elements (cadr (third x))))
           (hidden (and (cdddr x) (not (equal (third (car ps)) 0))))
           (prefix (string-append (kc-spell (kc-decode name)) "::")))
      (cons (list name prefix (if hidden 1 0) xs (kc-imports xs nil)) (cdr ps)))))

(defun kc-defs (xs defs)
  (if (endp xs) defs
    (let* ((f (car xs)) (def (cons (kc-elements (third f)) (car (last f)))))
      (kc-defs (cdr xs) (kc-put (second f) def defs)))))

(defun kc-stobj (s defs)
  (let* ((prefix (subseq s 0 (+ 2 (kc-part s 0))))
         (name (kc-decode (kc-name s)))
         (test (kc-spell (string-append name "P")))
         (make (kc-spell (string-append "CREATE-" name)))
         (empty '("COMMON-LISP::QUOTE" "COMMON-LISP::NIL")))
    (kc-put (string-append prefix test)
            (cons (list s) (list "COMMON-LISP::EQUAL" s empty))
            (kc-put (string-append prefix make) (cons nil empty) defs))))

(defun kc-keyword (x)
  (let ((raw (car x)))
    (if (equal (subseq raw 0 6) "ACL2::") (subseq raw 6 nil) raw)))

(defun kc-bodies (op x defs)
  (cond ((member-equal op '("defun" "defund")) (kc-defs (list x) defs))
        ((equal op "mutual-recursion") (kc-defs (cdr x) defs))
        ((equal op "defstobj") (kc-stobj (second x) defs))
        (t defs)))

(defun kc-aliases (op x links)
  (if (equal op "defattach")
      (let ((pair (if (consp (second x)) (second x) (cdr x))))
        (acons (car pair) (cadr pair) links))
    links))

(defun kc-entry (op x entry)
  (if (and (equal op "table") (equal (second x) "ACL2::BOYMOO-PROGRAM")
           (equal (third x) "KEYWORD::ENTRY"))
      (cadr (fourth x))
    entry))

(defun kc-scan (fuel s pos pkg ps defs links entry)
  (if (zp fuel) (mv (cons defs links) ps entry)
    (let ((i (kc-skip s pos)))
      (if (>= i (length s)) (mv (cons defs links) ps entry)
        (mv-let (x j) (kc-list s (1+ i) pkg t nil)
          (let ((op (kc-keyword x)))
            (kc-scan
             (1- fuel) s j
             (if (equal op "in-package") (assoc-equal (second x) ps) pkg)
             (if (equal op "defpkg") (kc-package x ps) ps)
             (kc-bodies op x defs)
             (kc-aliases op x links)
             (kc-entry op x entry))))))))

(defun kc-events (s pos pkg ps defs links entry)
  (kc-scan (kc-budget s) s pos pkg ps defs links entry))
