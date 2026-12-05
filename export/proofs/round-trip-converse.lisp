; Recover the native data of a form read with no current package.

(in-package "ACL2")

(include-book "round-trip-native")

; A visible record uses a native witness exactly for the ground packages.
; The import lookup of a dynamic package covers its native imports.
(defun rt-import-lookups-cover (imports record)
  (if (consp imports)
      (and (boymoo-checker::package-import (symbol-name (car imports)) record)
           (rt-import-lookups-cover (cdr imports) record))
    t))

(defund rt-compatible-record-p (home record)
  (or (not record)
      (boymoo-checker::package-hidden-p record)
      (and (stringp home) (not (equal home ""))
           (< (length home) 4294967296)
           (equal (boymoo-checker::package-native-witness record)
                  (boymoo-checker::native-input-package-anchor home))
           (or (boymoo-checker::native-input-package-anchor home)
               (rt-import-lookups-cover (pkg-imports home) record)))))

(defun rt-compatible-packages-p (packages)
  (if (consp packages)
      (and (rt-compatible-record-p (caar packages) (cdar packages))
           (rt-compatible-packages-p (cdr packages)))
    t))

(local
 (defthm rt-absent-record-is-compatible
   (rt-compatible-record-p home nil)
   :hints (("Goal" :in-theory (enable rt-compatible-record-p)))))

(local
 (defthm rt-found-record-is-compatible
   (implies (rt-compatible-packages-p packages)
            (rt-compatible-record-p home (boymoo-checker::find-package home packages)))
   :hints (("Goal" :induct (rt-compatible-packages-p packages)
            :in-theory (enable boymoo-checker::find-package boymoo-checker::find-binding)))))

(local
 (defthm rt-unimported-name-is-not-native-import
   (implies (and (rt-import-lookups-cover imports record)
                 (not (boymoo-checker::package-import name record)))
            (not (member-symbol-name name imports)))
   :hints (("Goal" :induct (member-symbol-name name imports)
            :in-theory (e/d (member-symbol-name) (boymoo-checker::package-import))))))

(local
 (defthm rt-unimported-name-is-native
   (implies (and (stringp home) (not (equal home "")) (stringp name)
                 (rt-import-lookups-cover (pkg-imports home) record)
                 (not (boymoo-checker::package-import name record)))
            (equal (symbol-package-name (rt-native-symbol home name)) home))
   :hints (("Goal"
            :use ((:instance symbol-package-name-intern-in-package-of-symbol
                             (x name) (y (pkg-witness home)))
                  (:instance rt-unimported-name-is-not-native-import
                             (imports (pkg-imports home))))
            :in-theory (e/d (rt-native-symbol)
                            (symbol-package-name-intern-in-package-of-symbol
                             boymoo-checker::package-import))))))

; The atom has a native preimage and its canonical spelling resolves in
; this table. In a cons, the terminal NIL can be implicit in the text.
(defund rt-reader-atom-p (x packages)
  (let ((native (rt-native-datum x)))
    (and (not (consp native)) (rt-format-datum-p native)
         (equal (rt-datum-form native) x)
         (rt-atom-readable-p nil native packages nil))))

(local
 (defthm rt-reading-nil-needs-a-package-table
   (implies (rt-reader-atom-p nil packages) packages)
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable rt-reader-atom-p rt-atom-readable-p
                                     rt-qualified-symbol-readable-p rt-print-bare-p)))))

(defun rt-reader-datum-p (x packages)
  (if (consp x)
      (and (rt-reader-datum-p (car x) packages)
           (or (not (cdr x)) (rt-reader-datum-p (cdr x) packages)))
    (rt-reader-atom-p x packages)))

(local
 (defthm rt-reader-atom-is-represented
   (implies (and (rt-encodable-datum-p native) (not (consp native))
                 (rt-format-datum-p native) (rt-atom-readable-p nil native packages nil))
            (rt-reader-atom-p (rt-datum-form native) packages))
   :hints (("Goal" :use ((:instance rt-native-datum-inverts-datum-form (x native)))
            :in-theory (e/d (rt-reader-atom-p) (rt-native-datum rt-datum-form))
            :do-not-induct t))))

(local
 (defthm rt-native-anchor-names-its-package
   (implies (boymoo-checker::native-input-package-anchor home)
            (equal (symbol-package-name (boymoo-checker::native-input-package-anchor home)) home))))

(local
 (defthm rt-qualified-read-has-native-data
   (let* ((parsed (boymoo-checker::read-qualified-symbol home (cons name stop) packages))
          (record (boymoo-checker::find-package home packages))
          (anchor (boymoo-checker::native-input-package-anchor home))
          (native (if anchor (car parsed) (rt-native-symbol home name))))
     (implies (and (stringp name) (rt-compatible-record-p home record) parsed)
              (and (rt-encodable-datum-p native) (rt-format-datum-p native)
                   (symbolp native)
                   (rt-qualified-symbol-readable-p native packages)
                   (equal (car parsed) (rt-datum-form native)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-unimported-name-is-native
                             (record (boymoo-checker::find-package home packages))))
            :in-theory (e/d (boymoo-checker::read-qualified-symbol
                             rt-compatible-record-p rt-symbol-form
                             rt-qualified-symbol-readable-p rt-native-symbol)
                            (boymoo-checker::native-input-package-anchor
                             boymoo-checker::package-import boymoo-checker::find-package
                             boymoo-checker::intern-dynamic-input-symbol
                             rt-unimported-name-is-native))
            :do-not-induct t))))

(local
 (defthm rt-qualified-reader-atom-p
   (let ((parsed (boymoo-checker::read-qualified-symbol home part packages)))
     (implies (and (consp part) (stringp (car part))
                   (rt-compatible-packages-p packages) parsed)
              (rt-reader-atom-p (car parsed) packages)))
   :hints (("Goal"
            :use (rt-found-record-is-compatible
                  (:instance rt-qualified-read-has-native-data (name (car part)) (stop (cdr part)))
                  (:instance rt-reader-atom-is-represented
                             (native (if (boymoo-checker::native-input-package-anchor home)
                                         (car (boymoo-checker::read-qualified-symbol home part packages))
                                       (rt-native-symbol home (car part))))))
            :in-theory (e/d (rt-atom-readable-p rt-print-bare-p)
                            (rt-reader-atom-is-represented rt-datum-form rt-encodable-datum-p
                             rt-compatible-packages-p boymoo-checker::find-package
                             boymoo-checker::native-input-package-anchor))
            :do-not-induct t))))

(local
 (defthm rt-decimal-run-keeps-integer-value
   (implies (integerp value)
            (integerp (car (boymoo-checker::read-decimal-run text position end value))))
   :hints (("Goal" :induct (boymoo-checker::read-decimal-run text position end value)
            :in-theory (enable boymoo-checker::read-decimal-run boymoo-checker::text-byte)))))

(local
 (defthm rt-unsigned-reader-value-is-integer
   (let ((parsed (boymoo-checker::read-unsigned-integer text start end)))
     (implies parsed (integerp (car parsed))))
   :hints (("Goal" :in-theory (e/d (boymoo-checker::read-unsigned-integer boymoo-checker::text-byte)
                                  (boymoo-checker::read-decimal-run))))))

(local
 (defthm rt-integer-reader-value-is-integer
   (let ((parsed (boymoo-checker::read-integer text start end)))
     (implies parsed (integerp (car parsed))))
   :hints (("Goal"
            :use ((:instance rt-unsigned-reader-value-is-integer (start (1+ start))))
            :in-theory (e/d (boymoo-checker::read-integer boymoo-checker::negative-integer-read)
                            (boymoo-checker::read-unsigned-integer))))))

(defthm rt-rational-reader-value-is-rational
  (let ((parsed (boymoo-checker::read-rational-span text start end)))
    (implies parsed (rationalp (car parsed))))
  :hints (("Goal"
           :use (rt-integer-reader-value-is-integer
                 (:instance rt-unsigned-reader-value-is-integer
                            (start (1+ (cdr (boymoo-checker::read-integer text start end))))))
           :in-theory (e/d (boymoo-checker::read-rational-span
                            boymoo-checker::read-fraction boymoo-checker::reduced-fraction)
                           (boymoo-checker::read-integer boymoo-checker::read-unsigned-integer)))))

(local
 (defthm rt-complex-reader-value-is-numeric
   (let ((parsed (boymoo-checker::read-complex-parts text start end)))
     (implies parsed (or (rationalp (car parsed)) (complex-rationalp (car parsed)))))
   :hints (("Goal"
            :use ((:instance rt-rational-reader-value-is-rational
                             (end (boymoo-checker::end-of-plain-part text start end)))
                  (:instance rt-rational-reader-value-is-rational
                             (start (1+ (boymoo-checker::end-of-plain-part text start end)))
                             (end (boymoo-checker::end-of-plain-part
                                   text (1+ (boymoo-checker::end-of-plain-part text start end)) end))))
            :in-theory (e/d (boymoo-checker::read-complex-parts boymoo-checker::read-imaginary-part)
                            (boymoo-checker::end-of-plain-part boymoo-checker::read-rational-span))))))

(defthm rt-escaped-reader-value-is-string
  (let ((parsed (boymoo-checker::read-escaped-text text start end delimiter reversed)))
    (implies parsed (stringp (car parsed))))
  :hints (("Goal" :induct (boymoo-checker::read-escaped-text text start end delimiter reversed)
           :in-theory (enable boymoo-checker::read-escaped-text))))

(defthm rt-delimited-reader-value-is-string
  (let ((parsed (boymoo-checker::read-delimited-text text start end delimiter)))
    (implies (and (stringp text) parsed) (stringp (car parsed))))
  :hints (("Goal" :in-theory (e/d (boymoo-checker::read-delimited-text)
                                 (boymoo-checker::read-escaped-text subseq)))))

(defthm rt-symbol-part-has-string
  (let ((parsed (boymoo-checker::read-symbol-part text start end)))
    (implies (and (stringp text) parsed)
             (and (consp parsed) (stringp (car parsed)))))
  :hints (("Goal" :in-theory (e/d (boymoo-checker::read-symbol-part)
                                 (boymoo-checker::read-delimited-text subseq)))))

(local
 (defthm rt-car-of-character-list-is-character-or-nil
   (implies (character-listp chars)
            (or (characterp (car chars)) (equal (car chars) nil)))
   :rule-classes nil
   :hints (("Goal" :expand ((character-listp chars))))))

(local
 (defthm rt-character-at-is-character-or-nil
   (implies (stringp text)
            (or (characterp (char text start)) (equal (char text start) nil)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-car-of-character-list-is-character-or-nil
                                    (chars (rt-suffix text start))))))))

(local
 (defthm rt-reader-atom-p-of-literal
   (implies (or (rationalp x) (complex-rationalp x) (stringp x) (characterp x))
            (rt-reader-atom-p x packages))
   :hints (("Goal" :in-theory (enable rt-reader-atom-p rt-atom-readable-p)))))

(defthm rt-qualified-symbol-requires-a-name
  (implies (boymoo-checker::read-qualified-symbol home part packages) part)
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable boymoo-checker::read-qualified-symbol))))

(local
 (defthm rt-read-plain-atom-is-represented
   (let ((parsed (boymoo-checker::read-plain-atom text start stop end packages nil)))
     (implies (and (stringp text) (rt-compatible-packages-p packages) parsed)
              (rt-reader-atom-p (car parsed) packages)))
   :hints (("Goal"
            :use ((:instance rt-qualified-reader-atom-p
                             (home (subseq text start stop))
                             (part (boymoo-checker::read-symbol-part text (+ 2 stop) end))))
            :in-theory (e/d (boymoo-checker::read-plain-atom
                             boymoo-checker::read-unqualified-plain boymoo-checker::read-bare-symbol)
                            (boymoo-checker::read-symbol-part boymoo-checker::read-rational-span
                             boymoo-checker::read-qualified-symbol boymoo-checker::symbol-separator-p
                             rt-compatible-packages-p subseq))
            :do-not-induct t))))

(local
 (defthm rt-read-barred-atom-is-represented
   (let ((parsed (boymoo-checker::read-barred-atom part text end packages nil)))
     (implies (and (stringp text) (consp part) (stringp (car part))
                   (rt-compatible-packages-p packages) parsed)
              (rt-reader-atom-p (car parsed) packages)))
   :hints (("Goal"
            :use ((:instance rt-qualified-reader-atom-p
                             (home (car part))
                             (part (boymoo-checker::read-symbol-part text (+ 2 (cdr part)) end))))
            :in-theory (e/d (boymoo-checker::read-barred-atom boymoo-checker::read-bare-symbol)
                            (boymoo-checker::read-symbol-part boymoo-checker::read-qualified-symbol
                             boymoo-checker::symbol-separator-p rt-compatible-packages-p))
            :do-not-induct t))))

(local
 (defthm rt-read-hash-atom-is-represented
   (let ((parsed (boymoo-checker::read-hash-atom text start end)))
     (implies (and (stringp text) (rt-reader-atom-p nil packages) parsed)
              (rt-reader-atom-p (car parsed) packages)))
   :hints (("Goal"
            :use ((:instance rt-character-at-is-character-or-nil (start (+ 2 start)))
                  (:instance rt-complex-reader-value-is-numeric (start (+ 3 start))))
            :in-theory (e/d (boymoo-checker::read-hash-atom boymoo-checker::read-character-byte)
                            (boymoo-checker::read-complex-parts boymoo-checker::text-byte
                             boymoo-checker::layout-byte-p rt-byte-at char))
            :do-not-induct t))))

(local
 (defthm rt-barred-atom-requires-a-part
   (implies (boymoo-checker::read-barred-atom part text end packages current) part)
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable boymoo-checker::read-barred-atom)))))

(local
 (defthm rt-read-atom-is-represented
   (let ((parsed (boymoo-checker::read-input-atom text start end packages nil)))
     (implies (and (stringp text) (rt-compatible-packages-p packages)
                   (rt-reader-atom-p nil packages) parsed)
              (rt-reader-atom-p (car parsed) packages)))
   :hints (("Goal"
            :use ((:instance rt-read-barred-atom-is-represented
                             (part (boymoo-checker::read-symbol-part text start end))))
            :in-theory (e/d (boymoo-checker::read-input-atom)
                            (boymoo-checker::read-delimited-text boymoo-checker::read-plain-atom
                             boymoo-checker::read-barred-atom boymoo-checker::read-hash-atom
                             boymoo-checker::read-symbol-part boymoo-checker::plain-symbol-byte-p
                             boymoo-checker::end-of-plain-part rt-compatible-packages-p))
            :do-not-induct t))))

(local
 (defthm rt-reader-datum-form-preserves-conses
   (equal (consp (rt-datum-form x)) (consp x))
   :hints (("Goal" :in-theory (disable rt-symbol-form)))))

(local
 (defthm rt-represented-atom-is-not-a-cons
   (implies (rt-reader-atom-p x packages) (not (consp x)))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (e/d (rt-reader-atom-p)
                                  (rt-native-datum rt-datum-form rt-format-datum-p
                                   rt-atom-readable-p))))))

(local
 (defthm rt-reader-atom-is-a-reader-datum
   (implies (rt-reader-atom-p x packages) (rt-reader-datum-p x packages))
   :hints (("Goal" :do-not-induct t))))

(local
 (defun rt-reader-elements-p (xs packages)
   (if (consp xs)
       (and (or (not packages) (rt-reader-datum-p (car xs) packages))
            (rt-reader-elements-p (cdr xs) packages))
     (equal xs nil))))

(local
 (defun rt-root-reversed-p (xs tag packages)
   (and (consp xs)
        (if (cdr xs)
            (and (or (not packages) (rt-reader-datum-p (car xs) packages))
                 (rt-root-reversed-p (cdr xs) tag packages))
          (equal (car xs) tag)))))

(local
 (defun rt-reader-stack-p (reversed parents tag packages)
   (if (consp parents)
       (and (rt-reader-elements-p reversed packages)
            (rt-reader-stack-p (car parents) (cdr parents) tag packages))
     (rt-root-reversed-p reversed tag packages))))

(local
 (defun rt-reader-form-p (form tag packages)
   (and (consp form) (equal (car form) tag)
        (rt-reader-elements-p (cdr form) packages))))

(local
 (defund rt-reader-result-p (result tag packages)
   (or (not result)
       (and (consp result) (rt-reader-form-p (car result) tag packages)))))

(local
 (defthm rt-stack-with-a-read-element
   (implies (and (rt-reader-stack-p reversed parents tag packages)
                 (or (not packages) (rt-reader-datum-p value packages)))
            (rt-reader-stack-p (cons value reversed) parents tag packages))
   :hints (("Goal" :in-theory (disable rt-reader-datum-p)))))

(local
 (defthm rt-reader-datum-of-reversal
   (implies (and packages (rt-reader-elements-p reversed packages)
                 (rt-reader-datum-p tail packages))
            (rt-reader-datum-p (revappend reversed tail) packages))
   :hints (("Goal" :induct (revappend reversed tail)
            :in-theory (disable rt-reader-atom-p)))))

(local
 (defthm rt-reader-form-of-root-reversal
   (implies (and (rt-root-reversed-p reversed tag packages)
                 (rt-reader-elements-p tail packages))
            (rt-reader-form-p (revappend reversed tail) tag packages))
   :hints (("Goal" :induct (revappend reversed tail)
            :in-theory (disable rt-reader-datum-p)))))

(local
 (defthm rt-read-dotted-tail-is-represented
   (let ((parsed (boymoo-checker::read-dotted-tail text start end packages nil)))
     (implies (and (stringp text) (rt-compatible-packages-p packages)
                   (rt-reader-atom-p nil packages) parsed)
              (rt-reader-datum-p (car parsed) packages)))
   :hints (("Goal" :in-theory (e/d (boymoo-checker::read-dotted-tail)
                                  (boymoo-checker::read-input-atom boymoo-checker::text-byte
                                   rt-compatible-packages-p rt-reader-datum-p))))))

(local (include-book "tools/flag" :dir :system))

(local
 (flag::make-flag rt-reader-list-induction boymoo-checker::read-list-item
                  :flag-mapping ((boymoo-checker::read-list-item item)
                                 (boymoo-checker::read-list-separator separator)
                                 (boymoo-checker::read-list-after-layout layout)
                                 (boymoo-checker::read-list-after-dot dot)
                                 (boymoo-checker::close-input-list close))
                  :formals-subst ((boymoo-checker::text text)
                                  (boymoo-checker::position position)
                                  (boymoo-checker::end end)
                                  (boymoo-checker::packages packages)
                                  (boymoo-checker::current current)
                                  (boymoo-checker::reversed reversed)
                                  (boymoo-checker::parents parents)
                                  (boymoo-checker::fuel fuel)
                                  (boymoo-checker::value value))))

; The reader stack proves the argument-list shape on every call. When
; CHECK-DATA holds, it also tracks the representability of each datum.
(local
 (defund rt-reader-context-p (check-data packages)
   (or (not check-data)
       (and (rt-compatible-packages-p packages)
            (rt-reader-atom-p nil packages)))))

(local
 (defthm-rt-reader-list-induction
   (defthm rt-list-item-result
     (implies (and (not current) (stringp text) (rt-reader-context-p check-data packages)
                   (rt-reader-stack-p reversed parents tag (and check-data packages)))
              (rt-reader-result-p
               (boymoo-checker::read-list-item text position end packages current reversed parents fuel)
               tag (and check-data packages)))
     :flag item)
   (defthm rt-list-separator-result
     (implies (and (not current) (stringp text) (rt-reader-context-p check-data packages)
                   (rt-reader-stack-p reversed parents tag (and check-data packages)))
              (rt-reader-result-p
               (boymoo-checker::read-list-separator text position end packages current reversed parents fuel)
               tag (and check-data packages)))
     :flag separator)
   (defthm rt-list-after-layout-result
     (implies (and (not current) (stringp text) (rt-reader-context-p check-data packages)
                   (rt-reader-stack-p reversed parents tag (and check-data packages)))
              (rt-reader-result-p
               (boymoo-checker::read-list-after-layout position text end packages current reversed parents fuel)
               tag (and check-data packages)))
     :flag layout)
   (defthm rt-list-after-dot-result
     (implies (and (not current) (stringp text) (rt-reader-context-p check-data packages) (consp parents)
                   (rt-reader-stack-p reversed parents tag (and check-data packages)))
              (rt-reader-result-p
               (boymoo-checker::read-list-after-dot position text end packages current reversed parents fuel)
               tag (and check-data packages)))
     :flag dot)
   (defthm rt-close-list-result
     (implies (and (not current) (stringp text) (rt-reader-context-p check-data packages)
                   (if (consp parents)
                       (and (or (not check-data) (rt-reader-datum-p value packages))
                            (rt-reader-stack-p (car parents) (cdr parents) tag (and check-data packages)))
                     (rt-reader-form-p value tag (and check-data packages))))
              (rt-reader-result-p
               (boymoo-checker::close-input-list value text position end packages current parents fuel)
               tag (and check-data packages)))
     :flag close)
   :hints (("Goal"
            :expand ((:free (current packages)
                       (boymoo-checker::read-list-item
                        text position end packages current reversed parents fuel))
                     (:free (current packages)
                       (boymoo-checker::read-list-separator
                        text position end packages current reversed parents fuel))
                     (:free (position current packages)
                       (boymoo-checker::read-list-after-layout
                        position text end packages current reversed parents fuel))
                     (:free (position current packages)
                       (boymoo-checker::read-list-after-dot
                        position text end packages current reversed parents fuel))
                     (:free (current packages)
                       (boymoo-checker::close-input-list
                        value text position end packages current parents fuel)))
            :in-theory (e/d (rt-reader-result-p rt-reader-context-p boymoo-checker::dotted-tail-p)
                            (boymoo-checker::read-input-atom boymoo-checker::read-dotted-tail
                             boymoo-checker::skip-layout boymoo-checker::text-byte
                             rt-byte-at rt-compatible-packages-p rt-reader-datum-p))
            :do-not-induct t))))

(local
 (defthm rt-event-word-is-a-format-word
   (implies (boymoo-checker::event-word word) (rt-form-word-p word))
   :hints (("Goal" :in-theory (enable boymoo-checker::event-word
                                     boymoo-checker::find-form-word)))))

(local
 (defthm rt-proof-word-is-a-format-word
   (implies (boymoo-checker::proof-word-tag word) (rt-form-word-p word))
   :hints (("Goal" :in-theory (enable boymoo-checker::proof-word-tag
                                     boymoo-checker::find-form-word)))))

(defund rt-open-form-word (text start end mode)
  (let ((at (or (boymoo-checker::event-head-start text start end mode) start)))
    (subseq text at (boymoo-checker::end-of-form-word text at end))))

(local
 (defthm rt-head-without-current-package
   (let* ((head (boymoo-checker::read-head-word text start end nil qualifier mode))
          (stop (boymoo-checker::end-of-form-word text start end))
          (word (subseq text start stop)))
     (implies head
              (and (rt-form-word-p word)
                   (rt-form-tag mode word nil)
                   (equal head (cons (rt-form-tag mode word nil) stop)))))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (e/d (boymoo-checker::read-head-word rt-form-tag
                             boymoo-checker::event-head-tag)
                            (boymoo-checker::event-word boymoo-checker::proof-word-tag
                             boymoo-checker::end-of-form-word subseq))
            :do-not-induct t))))

(local
 (defthm rt-list-reader-after-the-head
   (let* ((tag (car head))
          (stop (cdr head))
          (fuel (* 4 (+ 1 end (- stop))))
          (parsed (boymoo-checker::read-list-separator
                   text stop end packages nil (list tag) nil fuel)))
     (implies (and (stringp text) (rt-reader-context-p check-data packages) parsed)
              (and (consp parsed) (rt-reader-form-p (car parsed) tag (and check-data packages)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-list-separator-result
                                    (position (cdr head)) (current nil)
                                    (reversed (list (car head))) (parents nil)
                                    (fuel (* 4 (+ 1 end (- (cdr head))))) (tag (car head))))
            :in-theory (e/d (rt-reader-result-p)
                            (rt-reader-form-p rt-list-separator-result
                             rt-compatible-packages-p boymoo-checker::read-list-separator))
            :do-not-induct t))))

(local
 (defthm rt-open-form-result
   (let* ((word (rt-open-form-word text start end mode))
          (tag (rt-form-tag mode word nil))
          (parsed (boymoo-checker::read-form-after-open text start end packages nil mode)))
     (implies (and (stringp text) (rt-reader-context-p check-data packages) parsed)
              (and (rt-form-word-p word) tag (consp parsed)
                   (rt-reader-form-p (car parsed) tag (and check-data packages)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-head-without-current-package
                             (qualifier (boymoo-checker::event-head-start text start end mode))
                             (start (or (boymoo-checker::event-head-start text start end mode) start)))
                  (:instance rt-list-reader-after-the-head
                             (head (boymoo-checker::read-head-word
                                    text (or (boymoo-checker::event-head-start text start end mode) start)
                                    end nil (boymoo-checker::event-head-start text start end mode) mode))))
            :in-theory (e/d (rt-open-form-word boymoo-checker::read-form-after-open rt-reader-result-p)
                            (boymoo-checker::read-head-word boymoo-checker::event-head-start
                             boymoo-checker::read-list-separator boymoo-checker::end-of-form-word
                             rt-compatible-packages-p rt-reader-form-p subseq))
            :do-not-induct t))))

(defund rt-accepted-form-word (field position mode)
  (let* ((text (car field))
         (end (boymoo-checker::field-end field))
         (start (boymoo-checker::skip-layout text position end)))
    (rt-open-form-word text (1+ start) end mode)))

(local
 (defthm rt-accepted-raw-form-is-represented
   (let* ((parsed (boymoo-checker::read-raw-form field position nil packages mode))
          (word (rt-accepted-form-word field position mode))
          (tag (rt-form-tag mode word nil)))
     (implies (and (stringp (car field)) (rt-reader-context-p check-data packages) (consp parsed))
              (and (rt-form-word-p word) tag (rt-reader-form-p (car parsed) tag (and check-data packages)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-open-form-result (text (car field))
                             (start (1+ (boymoo-checker::skip-layout
                                         (car field) position (boymoo-checker::field-end field))))
                             (end (boymoo-checker::field-end field))))
            :in-theory (e/d (rt-accepted-form-word boymoo-checker::read-raw-form)
                            (boymoo-checker::read-form-after-open boymoo-checker::skip-layout
                             boymoo-checker::field-end boymoo-checker::text-byte rt-byte-at
                             rt-compatible-packages-p rt-reader-form-p))
            :do-not-induct t))))

(local
 (defthm rt-reconstructed-native-datum-properties
   (let ((native (rt-native-datum x)))
     (implies (rt-reader-datum-p x packages)
              (and (rt-format-datum-p native)
                   (equal (rt-datum-form native) x)
                   (rt-datum-readable-p nil native packages nil))))
   :hints (("Goal" :induct (rt-reader-datum-p x packages)
            :in-theory (e/d (rt-reader-atom-p)
                            (rt-native-symbol rt-datum-form rt-atom-readable-p)))
           ("Subgoal *1/3" :expand ((rt-datum-form (rt-native-datum x)))))))

(local
 (defthm rt-reader-elements-reconstruct-native-arguments
   (let ((args (rt-native-datum xs)))
     (implies (and packages (rt-reader-elements-p xs packages))
              (and (true-listp args) (rt-format-datum-p args)
                   (equal (rt-datum-form args) xs)
                   (or (not args) (rt-datum-readable-p nil args packages nil)))))
   :hints (("Goal" :induct (rt-reader-elements-p xs packages)
            :in-theory (disable rt-datum-form rt-reader-datum-p rt-atom-readable-p)))))

; The parser has already resolved every written symbol. With compatible
; package records, canonical printing recovers the form's tag and data.
(defthm rt-accepted-form-reads-back
  (let* ((parsed (boymoo-checker::read-raw-form field position nil packages mode))
         (word (rt-accepted-form-word field position mode))
         (args (rt-native-datum (cdar parsed)))
         (text (bm-form word args))
         (stop (length text)))
    (implies (and (stringp (car field)) (rt-compatible-packages-p packages)
                  (rt-reader-atom-p nil packages) (consp parsed))
             (and (rt-form-word-p word) (true-listp args) (rt-format-datum-p args)
                  (equal (rt-datum-form args) (cdar parsed))
                  (equal (boymoo-checker::read-raw-form
                          (cons text (cons 0 stop)) 0 nil packages mode)
                         (cons (car parsed) stop)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-accepted-raw-form-is-represented (check-data t))
                 (:instance rt-reader-elements-reconstruct-native-arguments
                            (xs (cdar (boymoo-checker::read-raw-form field position nil packages mode))))
                 (:instance rt-read-printer-form (package nil) (current nil)
                            (word (rt-accepted-form-word field position mode))
                            (args (rt-native-datum
                                   (cdar (boymoo-checker::read-raw-form field position nil packages mode))))))
           :in-theory (e/d (rt-reader-context-p)
                           (boymoo-checker::read-raw-form rt-compatible-packages-p
                               rt-datum-form rt-native-datum rt-datum-readable-p
                               rt-format-datum-p rt-reader-elements-reconstruct-native-arguments
                               bm-form length))
           :do-not-induct t)))

; Check the native name and the package lookup of a represented symbol.
; A native symbol belongs to a package with an anchor. The representation
; of a symbol of any other package includes both spelling components.
(defund rt-symbol-has-available-native-name-p (x packages)
  (let* ((home (boymoo-checker::input-symbol-package x))
         (name (boymoo-checker::input-symbol-name x))
         (native (rt-native-symbol home name)))
    (and (symbolp x) (stringp home) (not (equal home "")) (stringp name)
         (equal (symbol-package-name native) home)
         (rt-qualified-symbol-readable-p native packages)
         (if (boymoo-checker::native-input-package-anchor home)
             (equal (symbol-package-name x) home)
           (equal (boymoo-checker::intern-dynamic-input-symbol home name) x)))))

(defun rt-native-names-available-p (x packages)
  (cond ((consp x)
         (and (rt-native-names-available-p (car x) packages)
              (or (not (cdr x)) (rt-native-names-available-p (cdr x) packages))))
        ((symbolp x) (rt-symbol-has-available-native-name-p x packages))
        (t (rt-format-datum-p x))))

(local
 (defthm rt-available-native-symbol-is-represented
   (implies (rt-symbol-has-available-native-name-p x packages)
            (rt-reader-atom-p x packages))
   :hints (("Goal"
            :use ((:instance intern-in-package-of-symbol-symbol-name
                             (y (pkg-witness (boymoo-checker::input-symbol-package x)))))
            :in-theory (e/d (rt-symbol-has-available-native-name-p rt-reader-atom-p
                             rt-symbol-form rt-native-symbol rt-atom-readable-p rt-print-bare-p)
                            (boymoo-checker::intern-dynamic-input-symbol
                             boymoo-checker::native-input-package-anchor
                             boymoo-checker::read-length-prefix
                             rt-qualified-symbol-readable-p
                             intern-in-package-of-symbol-symbol-name))
            :do-not-induct t))))

(local
 (defthm rt-available-native-names-give-represented-datum
   (implies (rt-native-names-available-p x packages) (rt-reader-datum-p x packages))
   :hints (("Goal" :induct (rt-native-names-available-p x packages)
            :in-theory (disable rt-symbol-has-available-native-name-p rt-reader-atom-p)))))

(local
 (defthm rt-reader-elements-are-a-true-list
   (implies (rt-reader-elements-p xs packages) (true-listp xs))))

(local
 (defthm rt-native-datum-of-a-true-list
   (implies (true-listp xs) (true-listp (rt-native-datum xs)))))

; Only the symbol names and package records of this form are needed.
(defthm rt-accepted-form-with-native-names-reads-back
  (let* ((parsed (boymoo-checker::read-raw-form field position nil packages mode))
         (word (rt-accepted-form-word field position mode))
         (data (cdar parsed))
         (args (rt-native-datum data))
         (text (bm-form word args))
         (stop (length text)))
    (implies (and (stringp (car field)) (consp parsed)
                  (or (not data) (rt-native-names-available-p data packages)))
             (and (rt-form-word-p word) (true-listp args) (rt-format-datum-p args)
                  (equal (rt-datum-form args) data)
                  (equal (boymoo-checker::read-raw-form
                          (cons text (cons 0 stop)) 0 nil packages mode)
                         (cons (car parsed) stop)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-accepted-raw-form-is-represented (check-data nil))
                 (:instance rt-reconstructed-native-datum-properties
                            (x (cdar (boymoo-checker::read-raw-form field position nil packages mode))))
                 (:instance rt-read-printer-form (package nil) (current nil)
                            (word (rt-accepted-form-word field position mode))
                            (args (rt-native-datum
                                   (cdar (boymoo-checker::read-raw-form field position nil packages mode))))))
           :in-theory (e/d (rt-reader-context-p)
                           (boymoo-checker::read-raw-form rt-datum-form rt-native-datum
                            rt-datum-readable-p rt-format-datum-p rt-reconstructed-native-datum-properties
                            bm-form length))
           :do-not-induct t)))
