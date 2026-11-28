; What a form that is read successfully holds: a format word and data in
; the reader's representation, each symbol of which passed the package
; lookup.  With free layout and comments, an accepted form need not be the
; printer's text; round-trip-native.lisp shows that the printer's text of
; its data reads back as the same form.

(in-package "ACL2")

(include-book "round-trip")
(include-book "round-trip-lexical")

; The tag can be shared by two words in an arbitrary word table.
; Recover the spelling from the input before the parser replaces it.
(defun rt-form-word (cs)
  (coerce (revappend (car (boymoo::lex-word (cdr cs) nil)) nil) 'string))

(defthm rt-word-scan-keeps-text
  (let ((r (boymoo::lex-word cs acc)))
    (and (equal (revappend (car r) (cdr r)) (revappend acc cs))
         (implies (character-listp acc) (character-listp (car r)))))
  :hints (("Goal" :induct (boymoo::lex-word cs acc))))

; The word scan consumes format characters. A word table with no empty
; key ensures that a successful scan names a nonempty word.
(local
 (defthm rt-word-scan-records-word-characters
   (implies (rt-word-chars-p acc)
            (rt-word-chars-p (car (boymoo::lex-word cs acc))))
   :hints (("Goal" :induct (boymoo::lex-word cs acc)))))

(local
 (defthm rt-reversing-word-characters
   (implies (rt-word-chars-p cs)
            (equal (rt-word-chars-p (revappend cs acc)) (rt-word-chars-p acc)))
   :hints (("Goal" :induct (revappend cs acc)))))

(local
 (defthm rt-word-characters-are-characters
   (implies (rt-word-chars-p cs) (character-listp cs))))

(defthm rt-accepted-form-has-format-word
  (implies (and (boymoo::parse-form cs words pkgs cur)
                (not (boymoo::pair-of nil words)))
           (rt-word-p (rt-form-word cs)))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable boymoo::lex-word boymoo::parse-loop
                                     boymoo::pair-of))))

; A datum from the reader contains format atoms and admitted symbols.
; A NIL that ends a list is implicit and requires no package lookup.
(defun rt-reader-datum-in-table-p (x pkgs)
  (if (consp x)
      (and (rt-reader-datum-in-table-p (car x) pkgs)
           (or (null (cdr x)) (rt-reader-datum-in-table-p (cdr x) pkgs)))
    (rt-reader-atom-in-table-p x pkgs)))

(defun rt-reader-list-in-table-p (xs pkgs)
  (and (true-listp xs)
       (or (null xs) (rt-reader-datum-in-table-p xs pkgs))))

(local
 (defthm rt-cdr-of-extended-frame
   (implies (consp frame)
            (equal (cdr (revappend frame (list value)))
                   (append (cdr (revappend frame nil)) (list value))))
   :hints (("Goal" :use ((:instance rt-append-of-revappend
                                     (x frame) (y nil) (z (list value))))
            :in-theory (disable rt-append-of-revappend)))))

(local
 (defthm rt-reader-datum-of-scanned-atom
   (let ((r (boymoo::lex-atom cs pkgs nil)))
     (implies r
              (rt-reader-datum-in-table-p (car r) pkgs)))
   :hints (("Goal" :use rt-read-atom-is-canonical))))

(local
 (defthm rt-push-onto-reader-list
   (equal (rt-reader-list-in-table-p (cons x xs) pkgs)
          (and (rt-reader-datum-in-table-p x pkgs)
               (rt-reader-list-in-table-p xs pkgs)))))

(local
 (defthm rt-empty-arguments-are-in-table
   (rt-reader-list-in-table-p nil pkgs)))

(local
 (defthm rt-reader-list-of-append
   (implies (true-listp xs)
            (equal (rt-reader-list-in-table-p (append xs ys) pkgs)
                   (and (rt-reader-list-in-table-p xs pkgs)
                        (rt-reader-list-in-table-p ys pkgs))))
   :hints (("Goal" :induct (append xs ys)
            :in-theory (disable rt-reader-list-in-table-p
                                rt-reader-datum-in-table-p)))))

(local
 (defthm rt-reader-data-of-reversed-frame
   (implies (and (rt-reader-list-in-table-p xs pkgs)
                 (or (null tail) (rt-reader-datum-in-table-p tail pkgs)))
            (or (null (revappend xs tail))
                (rt-reader-datum-in-table-p (revappend xs tail) pkgs)))
   :hints (("Goal" :induct (revappend xs tail)
            :in-theory (disable rt-reader-list-in-table-p)))))

(local
 (defthm rt-reader-datum-of-nonempty-reversed-frame
   (implies (and (consp xs) (rt-reader-list-in-table-p xs pkgs)
                 (or (null tail) (rt-reader-datum-in-table-p tail pkgs)))
            (rt-reader-datum-in-table-p (revappend xs tail) pkgs))
   :hints (("Goal" :use (rt-reader-data-of-reversed-frame
                         (:instance rt-consp-of-revappend (x xs) (y tail)))
            :in-theory (disable rt-consp-of-revappend
                                rt-reader-data-of-reversed-frame)))))

; Inner frames contain reversed data. The last element of the outer
; frame is the tag of the word, which is outside the datum domain.
(local
 (defun rt-frame-data-p (stack elem pkgs)
   (and (consp stack)
        (if (consp (cdr stack))
            (and (or elem (consp (car stack)))
                 (rt-reader-list-in-table-p (car stack) pkgs)
                 (rt-frame-data-p (cdr stack) t pkgs))
          (and (consp (car stack))
               (rt-reader-list-in-table-p (cdr (revappend (car stack) nil)) pkgs))))))

(local
 (defthm rt-data-frames-are-nonempty
   (implies (rt-frame-data-p stack elem pkgs) (consp stack))
   :rule-classes :forward-chaining))

(local
 (defthm rt-frame-data-opening-a-list
   (implies (rt-frame-data-p stack t pkgs)
            (rt-frame-data-p (cons nil stack) t pkgs))
   :hints (("Goal" :expand ((rt-frame-data-p (cons nil stack) t pkgs))))))

(local
 (defthm rt-frame-data-after-a-space
   (implies (rt-frame-data-p stack nil pkgs)
            (rt-frame-data-p stack t pkgs))
   :hints (("Goal" :expand ((rt-frame-data-p stack nil pkgs)
                            (rt-frame-data-p stack t pkgs))))))

(local
 (defthm rt-frame-data-after-an-element
   (implies (and (rt-frame-data-p stack t pkgs)
                 (rt-reader-datum-in-table-p x pkgs))
            (rt-frame-data-p (cons (cons x (car stack)) (cdr stack)) nil pkgs))
   :hints (("Goal" :expand ((rt-frame-data-p stack t pkgs)
                            (rt-frame-data-p (cons (cons x (car stack)) (cdr stack))
                                             nil pkgs))
            :in-theory (disable rt-reader-list-in-table-p
                                rt-reader-datum-in-table-p)))))

(local
 (defthm rt-frame-data-after-a-list
   (implies (and (rt-frame-data-p stack nil pkgs) (consp (cdr stack))
                 (or (null tail) (rt-reader-datum-in-table-p tail pkgs)))
            (rt-frame-data-p
             (cons (cons (revappend (car stack) tail) (cadr stack)) (cddr stack))
             nil pkgs))
   :hints (("Goal" :use ((:instance rt-frame-data-after-an-element
                                     (stack (cdr stack))
                                     (x (revappend (car stack) tail)))
                         (:instance rt-reader-datum-of-nonempty-reversed-frame (xs (car stack))))
            :expand ((rt-frame-data-p stack nil pkgs))
            :in-theory (disable rt-frame-data-after-an-element
                                rt-reader-datum-of-nonempty-reversed-frame
                                rt-reader-list-in-table-p
                                rt-reader-datum-in-table-p)))))

(local
 (defthm rt-outer-frame-has-arguments
   (implies (and (rt-frame-data-p stack elem pkgs) (not (consp (cdr stack))))
            (rt-reader-list-in-table-p (cdr (revappend (car stack) nil)) pkgs))
   :hints (("Goal" :expand ((rt-frame-data-p stack elem pkgs))))))

(local
 (defthm rt-parse-loop-reads-arguments-in-table
   (let ((r (boymoo::parse-loop cs stack elem pkgs nil)))
     (implies (and (booleanp elem) (rt-frame-data-p stack elem pkgs) r)
              (rt-reader-list-in-table-p (cdar r) pkgs)))
   :rule-classes nil
   :hints (("Goal" :induct (boymoo::parse-loop cs stack elem pkgs nil)
            :expand ((:free (elem) (boymoo::parse-loop cs stack elem pkgs nil)))
            :in-theory (disable (:definition boymoo::parse-loop)
                                rt-frame-data-p rt-reader-datum-in-table-p
                                rt-reader-list-in-table-p)
            :do-not '(generalize fertilize) :do-not-induct t))))

; With no current package, so that no symbol is bare.
(defthm rt-accepted-arguments-are-in-table
  (let ((r (boymoo::parse-form cs words pkgs nil)))
    (implies r (rt-reader-list-in-table-p (cdr r) pkgs)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-parse-loop-reads-arguments-in-table
                            (cs (cdr (boymoo::lex-word (cdr cs) nil)))
                            (stack (list (list (cdr
                                      (boymoo::pair-of
                                       (revappend (car (boymoo::lex-word (cdr cs) nil)) nil)
                                       words)))))
                            (elem nil)))
           :in-theory (disable boymoo::lex-word boymoo::parse-loop
                               boymoo::pair-of)
           :do-not-induct t)))

; The reader's form of a native cons is the cons of the forms of its parts.
(defthm rt-datum-form-of-cons
  (implies (consp x)
           (equal (rt-datum-form x)
                  (cons (rt-datum-form (car x)) (rt-datum-form (cdr x)))))
  :hints (("Goal" :expand ((rt-datum-form x)))))

(local
 (defthm rt-datum-form-keeps-cons-status
   (equal (consp (rt-datum-form x)) (consp x))
   :hints (("Goal" :expand ((rt-datum-form x))))))

(local
 (defthm rt-datum-form-keeps-nil-status
   (implies (rt-format-datum-p x)
            (iff (rt-datum-form x) x))
   :hints (("Goal" :use ((:instance rt-datum-form-injective (y nil)))
            :in-theory (disable rt-datum-form rt-datum-form-injective)))))

