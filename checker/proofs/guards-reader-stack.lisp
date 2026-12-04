(in-package "BOYMOO")

(include-book "guards-invariants")

; Each frame is a list of data in reverse order. The bottom frame holds
; the word and the data of the form read so far.
(defthm cg-reader-stack-is-list
  (implies (guard-reader-stack-p stack)
           (true-listp stack))
  :hints (("Goal" :induct (guard-reader-frames-p stack))))

(local
 (defthm cg-reader-stack-shape
   (implies (guard-reader-stack-p stack)
            (and (true-listp stack) (consp stack)))
   :rule-classes :forward-chaining))

(defthm cg-reader-stack-start
  (guard-reader-stack-p (list (list word))))

(defthm cg-reader-stack-after-open
  (implies (guard-reader-stack-p stack)
           (guard-reader-stack-p (cons nil stack))))

(defthm cg-reader-stack-after-element
  (implies (guard-reader-stack-p stack)
           (guard-reader-stack-p (cons (cons datum (car stack)) (cdr stack)))))

(defthm cg-reader-stack-after-close
  (implies (and (guard-reader-stack-p stack)
                (consp (cdr stack)))
           (guard-reader-stack-p
            (cons (cons datum (cadr stack)) (cddr stack)))))

(defthm cg-reader-package-lookup
  (implies (guard-trie-p pkgs :package)
           (let ((p (lex-part cs)))
             (or (not p) (true-listp (trie-get (car p) pkgs)))))
  :hints (("Goal" :use ((:instance cg-package-record-of-lookup
                                   (key (car (lex-part cs))) (node pkgs)))
           :in-theory (disable lex-part trie-get))))

; The current package, if any, names a package record of a well-formed
; table.
(defthm cg-reader-current-package-lookup
  (implies (and (guard-trie-p pkgs :package)
                (guard-current-package-p cur))
           (or (equal cur nil)
               (and (consp cur)
                    (character-listp (cdr cur))
                    (true-listp (trie-get (car cur) pkgs)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cg-package-record-of-lookup
                                   (key (car cur)) (node pkgs)))
           :in-theory (disable trie-get))))

(defthm cg-lone-dot-is-cons
  (implies (lone-dot-p cs) (consp cs))
  :rule-classes :forward-chaining)

(verify-guards parse-loop
  :hints (("Goal" :use cg-reader-current-package-lookup
           :in-theory (disable lex-atom lex-part trie-get guard-reader-stack-p
                               skip-space space-char-p lone-dot-p))))

(verify-guards parse-form
  :hints (("Goal" :in-theory (disable parse-loop pair-of lex-word))))

(local
 (defthm cg-rev-onto-is-list
   (implies (true-listp acc)
            (true-listp (rev-onto xs acc)))))

(defthm cg-parse-loop-result-is-list
  (true-listp (car (parse-loop cs stack elem pkgs cur)))
  :hints (("Goal" :induct (parse-loop cs stack elem pkgs cur)
           :in-theory (disable lex-atom skip-space space-char-p lone-dot-p))))

(defthm cg-parse-form-result-is-list
  (true-listp (parse-form cs words pkgs cur))
  :hints (("Goal" :in-theory (disable parse-loop lex-word pair-of))))

; The reader of the inputs as strings (check.lisp).
(local
 (defthm cg-characterp-nth
   (implies (and (character-listp x) (natp n) (< n (len x)))
            (characterp (nth n x)))))

(defthm cg-string-chars-character-list
  (implies (and (stringp s) (character-listp acc) (natp j) (<= k j) (<= j (length s)))
           (character-listp (string-chars s j k acc))))

(verify-guards string-chars)

(verify-guards string-forms)

(verify-guards form-chars)

(verify-guards text-forms)

; The current package and the in-package forms (check.lisp).
(verify-guards chars-at-p)

(verify-guards form-head-p
  :hints (("Goal" :in-theory (disable chars-at-p nth))))

(verify-guards in-package-form-p
  :hints (("Goal" :in-theory (disable form-head-p))))

(verify-guards core-control-form-p
  :hints (("Goal" :in-theory (disable form-head-p))))

(verify-guards core-uppercase)

(local
 (defthm cg-lex-word-characters
   (implies (character-listp acc)
            (character-listp (car (lex-word chars acc))))))

(local
 (defthm cg-core-uppercase-characters
   (character-listp (core-uppercase chars))))

(local
 (defthm cg-package-record-found-is-cons
   (implies (and (guard-trie-p pkgs :package) (trie-get key pkgs))
            (consp (trie-get key pkgs)))
   :hints (("Goal" :use ((:instance cg-package-record-of-lookup (node pkgs)))
            :in-theory (disable cg-package-record-of-lookup trie-get)))))

(verify-guards core-parse-form
  :hints (("Goal" :in-theory (disable parse-loop pair-of lex-word sym-parts
                                     core-uppercase trie-get))))

(defthm cg-core-parse-form-result-is-list
  (true-listp (core-parse-form chars words pkgs cur))
  :hints (("Goal" :in-theory (disable parse-loop pair-of lex-word sym-parts
                                     core-uppercase trie-get))))

(verify-guards in-package-current
  :hints (("Goal" :use ((:instance cg-package-record-of-lookup
                                   (key (coerce (cadr form) 'list)) (node pkgs)))
           :in-theory (disable cg-package-record-of-lookup trie-get part-text))))

(defthm cg-in-package-current-is-current-package
  (guard-current-package-p (in-package-current form pkgs))
  :hints (("Goal" :in-theory (disable trie-get part-text))))

(verify-guards core-control
  :hints (("Goal" :in-theory (disable core-parse-form form-chars in-package-current))))

(defthm cg-core-control-current-package
  (implies (and (guard-current-package-p cur) (core-control x pkgs cur))
           (guard-current-package-p (cdr (core-control x pkgs cur))))
  :hints (("Goal" :in-theory (disable core-parse-form form-chars in-package-current
                                     guard-current-package-p))))

(verify-guards core-forms-remain-p
  :hints (("Goal" :in-theory (disable core-control core-control-form-p))))

(verify-guards forms-remain-p
  :hints (("Goal" :in-theory (disable parse-form form-chars in-package-form-p
                                     in-package-current))))

(verify-guards next-form
  :hints (("Goal" :in-theory (disable parse-form form-chars in-package-form-p
                                     in-package-current))))

(defthm cg-next-form-current-package
  (implies (guard-current-package-p cur)
           (guard-current-package-p (cdr (cdr (next-form forms words pkgs cur)))))
  :hints (("Goal" :in-theory (disable parse-form form-chars in-package-form-p
                                     in-package-current guard-current-package-p))))

(defthm cg-next-form-result-is-list
  (true-listp (car (next-form forms words pkgs cur)))
  :hints (("Goal" :in-theory (disable parse-form form-chars in-package-form-p
                                     in-package-current))))

(defthm cg-next-form-shape
  (and (consp (next-form forms words pkgs cur))
       (consp (cdr (next-form forms words pkgs cur))))
  :hints (("Goal" :in-theory (disable parse-form form-chars in-package-form-p
                                     in-package-current))))

(local
 (defthm cg-core-definitions-result-is-list
   (true-listp (core-definitions events rulers defs))
   :hints (("Goal" :induct (core-definitions events rulers defs)
            :in-theory (disable core-definition)))))

(defthm cg-core-event-data-result-is-list
  (true-listp (core-event-data form w))
  :hints (("Goal" :in-theory (disable choice-generated-variables core-definitions
                                     core-signatures core-witnesses))))

(defthm cg-next-core-form-current-package
  (implies (guard-current-package-p cur)
           (guard-current-package-p (cdr (cdr (next-core-form forms words cur w)))))
  :hints (("Goal" :in-theory (disable core-control core-control-form-p
                                     core-parse-form form-chars guard-current-package-p))))

(defthm cg-next-core-form-result-is-list
  (true-listp (car (next-core-form forms words cur w)))
  :hints (("Goal" :in-theory (disable core-control core-control-form-p
                                     core-parse-form form-chars))))

(defthm cg-next-core-form-shape
  (and (consp (next-core-form forms words cur w))
       (consp (cdr (next-core-form forms words cur w))))
  :hints (("Goal" :in-theory (disable core-control core-control-form-p
                                     core-parse-form form-chars))))
