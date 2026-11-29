; A text starts with the ACL2 package header and then holds printed forms.

(in-package "ACL2")

(include-book "round-trip-bare-text-print")

(defconst *rt-acl2-header-chars* (coerce "(in-package \"ACL2\")" 'list))

; Each input is a two-element list of a word and its argument list.
(defun rt-acl2-text-inputs-p (forms words pkgs)
  (if (consp forms)
      (let* ((form (car forms))
             (word (car form))
             (args (cadr form)))
        (and (consp form) (consp (cdr form)) (null (cddr form))
             (rt-word-p word)
             (not (equal word "in-package"))
             (rt-word-admitted-p word words)
             (true-listp args)
             (rt-format-datum-p args)
             (or (null args) (rt-declarations-cover-written-symbols-p args pkgs))
             (rt-acl2-text-inputs-p (cdr forms) words pkgs)))
    (null forms)))

(defun rt-printed-acl2-body (forms)
  (if (consp forms)
      (append (coerce (bm-form-in "ACL2" (caar forms) (cadar forms)) 'list)
              (cons #\Newline (rt-printed-acl2-body (cdr forms))))
    nil))

(defund rt-printed-acl2-text (forms)
  (coerce (append *rt-acl2-header-chars*
                  (cons #\Newline (rt-printed-acl2-body forms)))
          'string))

(defun rt-printed-acl2-spans (s prefix forms)
  (if (consp forms)
      (let ((chars (coerce (bm-form-in "ACL2" (caar forms) (cadar forms)) 'list)))
        (cons (rt-text-span s prefix chars)
              (rt-printed-acl2-spans
               s (append prefix (append chars '(#\Newline))) (cdr forms))))
    nil))

(local (in-theory (disable bm-form-in rt-bm-form-in-characters)))

(local
 (defthm rt-forms-at-printed-form-with-newline
   (let ((chars (coerce (bm-form-in "ACL2" word args) 'list)))
     (implies (and (rt-word-p word) (rt-format-datum-p args) (true-listp prefix)
                   (equal (coerce s 'list)
                          (append prefix (append chars (cons #\Newline rest)))))
              (equal (rt-forms-at s start prefix (append chars (cons #\Newline rest))
                                  0 :space acc)
                     (rt-forms-at
                      s (len prefix) (append prefix (append chars '(#\Newline)))
                      rest 0 :space (cons (rt-text-span s prefix chars) acc)))))
   :hints (("Goal"
            :use ((:instance rt-forms-at-printed-form (pkg "ACL2")
                             (rest (cons #\Newline rest))))
            :in-theory (disable rt-word-p rt-format-datum-p)))))

(local
 (defun rt-acl2-spans-induction (s start prefix forms acc)
   (if (consp forms)
       (let ((chars (coerce (bm-form-in "ACL2" (caar forms) (cadar forms)) 'list)))
         (rt-acl2-spans-induction
          s (len prefix) (append prefix (append chars '(#\Newline)))
          (cdr forms) (cons (rt-text-span s prefix chars) acc)))
     (list start prefix acc))))

(local
 (defthm rt-forms-at-printed-acl2-body
   (implies (and (rt-acl2-text-inputs-p forms words pkgs) (true-listp prefix)
                 (equal (coerce s 'list) (append prefix (rt-printed-acl2-body forms))))
            (equal (rt-forms-at s start prefix (rt-printed-acl2-body forms) 0 :space acc)
                   (revappend acc (rt-printed-acl2-spans s prefix forms))))
   :hints (("Goal" :induct (rt-acl2-spans-induction s start prefix forms acc)
            :in-theory (disable rt-word-p rt-word-admitted-p rt-format-datum-p
                                rt-declarations-cover-written-symbols-p)))))

(local
 (defthm rt-printed-acl2-body-is-characters
   (character-listp (rt-printed-acl2-body forms))))

(local
 (defthm rt-acl2-text-characters
   (equal (coerce (rt-printed-acl2-text forms) 'list)
          (append *rt-acl2-header-chars* (cons #\Newline (rt-printed-acl2-body forms))))
   :hints (("Goal" :in-theory (e/d (rt-printed-acl2-text) (rt-printed-acl2-body))))))

(local
 (defthm rt-text-forms-start-at-first-character
   (implies (stringp s)
            (equal (boymoo::text-forms s)
                   (rt-forms-at s 0 nil (coerce s 'list) 0 :space nil)))
   :hints (("Goal" :in-theory (enable rt-forms-at length)))))

(local
 (defthm rt-forms-at-acl2-header
   (implies (equal (coerce s 'list)
                   (append *rt-acl2-header-chars* (cons #\Newline rest)))
            (equal (rt-forms-at s 0 nil (coerce s 'list) 0 :space nil)
                   (rt-forms-at s 0 (append *rt-acl2-header-chars* '(#\Newline))
                                rest 0 :space
                                (list (rt-text-span s nil *rt-acl2-header-chars*)))))
   :hints (("Goal"
            :use ((:instance rt-forms-at-printed-form-with-newline
                             (prefix nil) (start 0) (acc nil)
                             (word "in-package") (args '("ACL2"))))))))

(defthm rt-text-forms-of-printed-acl2-text
  (implies (rt-acl2-text-inputs-p forms words pkgs)
           (let ((s (rt-printed-acl2-text forms)))
             (equal (boymoo::text-forms s)
                    (cons (rt-text-span s nil *rt-acl2-header-chars*)
                          (rt-printed-acl2-spans
                           s (append *rt-acl2-header-chars* '(#\Newline)) forms)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-forms-at-acl2-header
                            (s (rt-printed-acl2-text forms))
                            (rest (rt-printed-acl2-body forms)))
                 (:instance rt-forms-at-printed-acl2-body
                            (s (rt-printed-acl2-text forms)) (start 0)
                            (prefix (append *rt-acl2-header-chars* '(#\Newline)))
                            (acc (list (rt-text-span (rt-printed-acl2-text forms)
                                                     nil *rt-acl2-header-chars*)))))
           :in-theory (disable boymoo::text-forms rt-printed-acl2-body
                               rt-forms-at-acl2-header rt-forms-at-printed-acl2-body))))

; Recognise the package directive using the characters of the recorded span.
(local
 (defun rt-chars-at-induction (prefix suffix pattern count)
   (if (and (consp pattern) (consp suffix) (posp count))
       (rt-chars-at-induction (append prefix (list (car suffix))) (cdr suffix)
                              (cdr pattern) (1- count))
     prefix)))

(local
 (defthm rt-chars-at-uses-suffix
   (implies (and (natp count) (<= count (len suffix))
                 (equal (coerce s 'list) (append prefix suffix)))
            (equal (boymoo::chars-at-p s (len prefix) pattern (+ (len prefix) count))
                   (and (<= (len pattern) count) (boymoo::prefix-p pattern suffix))))
   :hints (("Goal" :induct (rt-chars-at-induction prefix suffix pattern count)
            :expand ((:free (end) (boymoo::chars-at-p s (len prefix) pattern end)))
            :in-theory (disable boymoo::chars-at-p char)))))

(local
 (defthm rt-prefix-test-within-span
   (implies (<= (len pattern) (len body))
            (equal (boymoo::prefix-p pattern (append body rest))
                   (boymoo::prefix-p pattern body)))
   :hints (("Goal" :induct (boymoo::prefix-p pattern body)))))

(local
 (defthm rt-nth-within-span
   (implies (and (natp i) (< i (len body)))
            (equal (nth i (append body rest)) (nth i body)))
   :hints (("Goal" :induct (nth i body)))))

(local
 (defthm rt-in-package-test-reads-span
   (implies (and (stringp s)
                 (equal (coerce s 'list) (append prefix (cons #\( (append body rest)))))
            (equal (boymoo::in-package-form-p (rt-text-span s prefix (cons #\( body)))
                   (and (< 10 (len body))
                        (boymoo::prefix-p boymoo::*in-package-chars* body)
                        (let ((code (char-code (nth 10 body))))
                          (not (or (equal code 45) (and (< 96 code) (< code 123))))))))
   :hints (("Goal"
            :use ((:instance rt-chars-at-uses-suffix
                             (prefix (append prefix '(#\()))
                             (suffix (append body rest))
                             (pattern boymoo::*in-package-chars*) (count (len body)))
                  (:instance rt-char-in-text-suffix
                             (prefix (append prefix '(#\()))
                             (suffix (append body rest)) (offset 10)))
            :in-theory (e/d (rt-text-span length)
                            (char boymoo::chars-at-p boymoo::prefix-p
                             rt-chars-at-uses-suffix))
            :do-not-induct t))))

(local
 (defthm rt-verified-prefix-reconstructs-text
   (implies (and (true-listp prefix) (boymoo::prefix-p prefix bytes))
            (equal (append prefix (nthcdr (len prefix) bytes)) bytes))
   :hints (("Goal" :induct (boymoo::prefix-p prefix bytes)))))

(local
 (defthm rt-nth-is-head-of-nthcdr
   (implies (natp n)
            (equal (car (nthcdr n bytes)) (nth n bytes)))
   :hints (("Goal" :induct (nthcdr n bytes)))))

(local
 (defthm rt-scan-complete-word
   (implies (and (rt-word-chars-p cs) (not (rt-word-char-p (car rest))))
            (equal (boymoo::lex-word (append cs rest) acc)
                   (cons (revappend cs acc) rest)))
   :hints (("Goal" :induct (revappend cs acc)
            :in-theory (disable rt-equal-char-codes)))))

(local
 (defthm rt-reversed-text-is-injective
   (implies (and (true-listp x) (true-listp y)
                 (equal (revappend x nil) (revappend y nil)))
            (equal x y))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-revappend-of-revappend (y nil) (z nil))
                         (:instance rt-revappend-of-revappend (x y) (y nil) (z nil)))
            :in-theory (disable rt-revappend-of-revappend)))))

(local
 (defthm rt-header-prefix-and-boundary-fix-word
   (let* ((chars (coerce word 'list))
          (bytes (append chars rest))
          (header boymoo::*in-package-chars*))
     (implies (and (rt-word-p word) (not (rt-word-char-p (car rest)))
                   (boymoo::prefix-p header bytes)
                   (not (rt-word-char-p (nth 10 bytes))))
              (equal word "in-package")))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance coerce-inverse-2 (x word))
                  (:instance rt-verified-prefix-reconstructs-text
                             (prefix boymoo::*in-package-chars*)
                             (bytes (append (coerce word 'list) rest)))
                  (:instance rt-scan-complete-word
                             (cs (coerce word 'list)) (acc nil))
                  (:instance rt-scan-complete-word
                             (cs boymoo::*in-package-chars*) (acc nil)
                             (rest (nthcdr 10 (append (coerce word 'list) rest))))
                  (:instance rt-reversed-text-is-injective
                             (x (coerce word 'list)) (y boymoo::*in-package-chars*)))
            :in-theory (disable boymoo::prefix-p boymoo::lex-word nth nthcdr coerce-inverse-2
                                rt-scan-complete-word rt-verified-prefix-reconstructs-text)
            :do-not-induct t))))

(local
 (defthm rt-printed-arguments-separate-word
   (not (rt-word-char-p (car (rt-arguments-text-in witness args '(#\))))))
   :hints (("Goal" :expand ((rt-arguments-text-in witness args '(#\))))))))

(local
 (defthm rt-printed-span-is-ordinary-form
   (let ((chars (coerce (bm-form-in "ACL2" word args) 'list)))
     (implies (and (stringp s) (rt-word-p word) (not (equal word "in-package"))
                   (rt-format-datum-p args)
                   (equal (coerce s 'list) (append prefix (append chars rest))))
              (not (boymoo::in-package-form-p (rt-text-span s prefix chars)))))
   :hints (("Goal"
            :use ((:instance rt-in-package-test-reads-span
                             (body (append (coerce word 'list)
                                           (rt-arguments-text-in
                                            (pkg-witness "ACL2") args '(#\))))))
                  (:instance rt-header-prefix-and-boundary-fix-word
                             (rest (rt-arguments-text-in (pkg-witness "ACL2") args '(#\))))))
            :in-theory (e/d (rt-bm-form-in-characters)
                            (boymoo::in-package-form-p boymoo::prefix-p
                             rt-format-datum-p rt-arguments-text-in
                             rt-in-package-test-reads-span))
            :do-not-induct t))))

(local
 (defthm rt-acl2-header-span-is-in-package
   (implies (and (stringp s)
                 (equal (coerce s 'list) (append *rt-acl2-header-chars* rest)))
            (boymoo::in-package-form-p (rt-text-span s nil *rt-acl2-header-chars*)))
   :hints (("Goal"
            :use ((:instance rt-in-package-test-reads-span
                             (prefix nil) (body (cdr *rt-acl2-header-chars*))))
            :in-theory (disable boymoo::in-package-form-p rt-in-package-test-reads-span)))))

(local
 (defthm rt-acl2-header-sets-current-package
   (implies (rt-visible-current-package-p "ACL2" pkgs)
            (equal (boymoo::in-package-current
                    (boymoo::parse-form *rt-acl2-header-chars* boymoo::*in-package-words*
                                        pkgs nil)
                    pkgs)
                   (rt-current-package "ACL2")))
   :hints (("Goal"
            :use ((:instance rt-parse-printed-form-with-package-index
                             (word "in-package") (args '("ACL2"))
                             (words boymoo::*in-package-words*) (cur nil)))
            :in-theory (e/d (rt-current-package rt-visible-current-package-p)
                            (boymoo::parse-form boymoo::trie-get))))))

; Read the non-directive forms, carrying the current package from one
; call to the next. A failure contributes a NIL result.
(local
 (defthm rt-next-form-leaves-fewer-spans
   (implies (consp spans)
            (< (len (cadr (boymoo::next-form spans words pkgs cur)))
               (len spans)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (disable boymoo::parse-form boymoo::form-chars
                                       boymoo::in-package-form-p boymoo::in-package-current)))))

(local
 (defthm rt-text-has-spans-if-forms-remain
   (implies (boymoo::forms-remain-p spans pkgs) (consp spans))
   :rule-classes :forward-chaining))

(defun rt-read-split-text (spans words pkgs cur)
  (declare (xargs :measure (len spans)
                  :hints (("Goal" :in-theory (disable boymoo::next-form
                                                      boymoo::forms-remain-p)))))
  (if (boymoo::forms-remain-p spans pkgs)
      (let ((step (boymoo::next-form spans words pkgs cur)))
        (cons (car step) (rt-read-split-text (cadr step) words pkgs (cddr step))))
    nil))

(defun rt-printed-text-results (forms words)
  (if (consp forms)
      (cons (cons (cdr (boymoo::pair-of (coerce (caar forms) 'list) words))
                  (rt-datum-form (cadar forms)))
            (rt-printed-text-results (cdr forms) words))
    nil))

(local
 (in-theory (disable rt-read-split-text boymoo::next-form boymoo::forms-remain-p
                     boymoo::parse-form boymoo::in-package-form-p boymoo::form-chars)))

(local
 (defthm rt-read-split-text-step
   (equal (rt-read-split-text spans words pkgs cur)
          (if (boymoo::forms-remain-p spans pkgs)
              (let ((step (boymoo::next-form spans words pkgs cur)))
                (cons (car step)
                      (rt-read-split-text (cadr step) words pkgs (cddr step))))
            nil))
   :rule-classes nil
   :hints (("Goal" :expand ((rt-read-split-text spans words pkgs cur))))))

(local
 (defthm rt-read-split-text-empty
   (equal (rt-read-split-text nil words pkgs cur) nil)
   :hints (("Goal" :use ((:instance rt-read-split-text-step (spans nil)))
            :in-theory (enable boymoo::forms-remain-p)))))

(local
 (defthm rt-read-ordinary-printed-span
   (let* ((chars (coerce (bm-form-in "ACL2" word args) 'list))
          (spans (cons (rt-text-span s prefix chars) remaining))
          (cur (rt-current-package "ACL2")))
     (implies (and (stringp s) (rt-word-p word) (not (equal word "in-package"))
                   (rt-word-admitted-p word words) (true-listp args) (rt-format-datum-p args)
                   (rt-visible-current-package-p "ACL2" pkgs)
                   (rt-current-package-imports-agree-p "ACL2" pkgs)
                   (or (null args) (rt-declarations-cover-written-symbols-p args pkgs))
                   (equal (coerce s 'list) (append prefix (append chars rest))))
              (equal (rt-read-split-text spans words pkgs cur)
                     (cons (cons (cdr (boymoo::pair-of (coerce word 'list) words))
                                 (rt-datum-form args))
                           (rt-read-split-text remaining words pkgs cur)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-parse-printed-form-in (pkg "ACL2"))
                  (:instance rt-form-chars-of-span (form (coerce (bm-form-in "ACL2" word args) 'list)))
                  rt-printed-span-is-ordinary-form
                  (:instance rt-read-split-text-step
                             (spans (cons (rt-text-span
                                           s prefix (coerce (bm-form-in "ACL2" word args) 'list))
                                          remaining))
                             (cur (rt-current-package "ACL2"))))
            :in-theory (enable boymoo::next-form boymoo::forms-remain-p)
            :do-not-induct t))))

(local
 (defthm rt-read-printed-acl2-spans
   (implies (and (stringp s) (rt-acl2-text-inputs-p forms words pkgs)
                 (rt-visible-current-package-p "ACL2" pkgs)
                 (rt-current-package-imports-agree-p "ACL2" pkgs)
                 (equal (coerce s 'list) (append prefix (rt-printed-acl2-body forms))))
            (equal (rt-read-split-text (rt-printed-acl2-spans s prefix forms)
                                       words pkgs (rt-current-package "ACL2"))
                   (rt-printed-text-results forms words)))
   :hints (("Goal" :induct (rt-printed-acl2-spans s prefix forms)
            :in-theory (disable rt-word-p rt-word-admitted-p
                                rt-format-datum-p rt-declarations-cover-written-symbols-p)
            :do-not-induct t)
           ("Subgoal *1/1"
            :use ((:instance rt-read-ordinary-printed-span
                             (word (caar forms)) (args (cadar forms))
                             (rest (cons #\Newline (rt-printed-acl2-body (cdr forms))))
                             (remaining
                              (rt-printed-acl2-spans
                               s (append prefix
                                         (append (coerce (bm-form-in "ACL2" (caar forms)
                                                                     (cadar forms)) 'list)
                                                 '(#\Newline)))
                               (cdr forms)))))))))

(local
 (defthm rt-read-past-acl2-header
   (implies (and (stringp s) (rt-visible-current-package-p "ACL2" pkgs)
                 (equal (coerce s 'list) (append *rt-acl2-header-chars* rest)))
            (equal (rt-read-split-text (cons (rt-text-span s nil *rt-acl2-header-chars*)
                                             remaining)
                                       words pkgs nil)
                   (rt-read-split-text remaining words pkgs (rt-current-package "ACL2"))))
   :hints (("Goal"
            :use (rt-acl2-header-span-is-in-package
                  (:instance rt-form-chars-of-span (prefix nil) (form *rt-acl2-header-chars*))
                  (:instance rt-read-split-text-step
                             (spans (cons (rt-text-span s nil *rt-acl2-header-chars*) remaining))
                             (cur nil))
                  (:instance rt-read-split-text-step
                             (spans remaining) (cur (rt-current-package "ACL2"))))
            :in-theory (enable boymoo::forms-remain-p boymoo::next-form)
            :do-not-induct t))))

(defthm rt-read-printed-acl2-text
  (implies (and (rt-acl2-text-inputs-p forms words pkgs)
                (rt-visible-current-package-p "ACL2" pkgs)
                (rt-current-package-imports-agree-p "ACL2" pkgs))
           (equal (rt-read-split-text (boymoo::text-forms (rt-printed-acl2-text forms))
                                      words pkgs nil)
                  (rt-printed-text-results forms words)))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-text-forms-of-printed-acl2-text
                 (:instance rt-read-past-acl2-header
                            (s (rt-printed-acl2-text forms))
                            (rest (cons #\Newline (rt-printed-acl2-body forms)))
                            (remaining (rt-printed-acl2-spans
                                        (rt-printed-acl2-text forms)
                                        (append *rt-acl2-header-chars* '(#\Newline)) forms)))
                 (:instance rt-read-printed-acl2-spans
                            (s (rt-printed-acl2-text forms))
                            (prefix (append *rt-acl2-header-chars* '(#\Newline)))))
           :in-theory (disable boymoo::text-forms rt-text-forms-start-at-first-character
                               rt-printed-acl2-body rt-printed-text-results rt-acl2-text-inputs-p
                               rt-read-printed-acl2-spans rt-read-past-acl2-header)
           :do-not-induct t)))
