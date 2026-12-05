; Accepted atoms recover their spelling and stopping position.

(in-package "ACL2")

(include-book "round-trip-converse")

(local
 (defthm rt-character-of-a-nonempty-text-window
   (implies (and (stringp text) (natp start) (integerp end)
                 (< start end) (<= end (length text)))
            (and (consp (rt-suffix text start))
                 (characterp (car (rt-suffix text start)))))
   :hints (("Goal" :use (rt-length-of-suffix rt-character-list-of-suffix)
            :expand ((character-listp (rt-suffix text start)))
            :in-theory (disable rt-character-list-of-suffix)
            :do-not-induct t))))

(local
 (defthm rt-len-of-revappend
   (equal (len (revappend xs ys)) (+ (len xs) (len ys)))
   :hints (("Goal" :induct (revappend xs ys)))))

(local
 (defthm rt-nthcdr-removes-reversed-prefix
   (equal (nthcdr (len reversed) (revappend reversed tail)) tail)
   :hints (("Goal" :use ((:instance rt-nthcdr-of-prefix
                                    (prefix (revappend reversed nil)) (suffix tail)))
            :in-theory (disable rt-nthcdr-of-prefix)))))

(local
 (defthm rt-decoded-prefix-after-cons
   (implies (and (character-listp reversed) (characterp c)
                 (equal chars (append (revappend (cons c reversed) nil) tail)))
            (equal (nthcdr (len reversed) chars) (cons c tail)))
   :hints (("Goal" :use ((:instance rt-nthcdr-of-prefix
                                    (prefix (revappend reversed nil)) (suffix (cons c tail))))
            :in-theory (disable rt-nthcdr-of-prefix)
            :do-not-induct t))))

(local
 (defthm rt-escaped-first-character
   (equal (rt-escaped-text (cons c chars) close)
          (if (or (equal c close) (equal c #\\))
              (list* #\\ c (rt-escaped-text chars close))
            (cons c (rt-escaped-text chars close))))
   :hints (("Goal" :in-theory (enable rt-escaped-text rt-escaped-char)))))

(local
 (defthm rt-decoded-prefix-extension
   (let ((tail (nthcdr (+ 1 (len reversed)) chars)))
     (implies (equal chars (revappend reversed (cons c tail)))
              (equal (nthcdr (len reversed) chars) (cons c tail))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-nthcdr-removes-reversed-prefix
                             (tail (cons c (nthcdr (+ 1 (len reversed)) chars)))))
            :in-theory (disable rt-nthcdr-removes-reversed-prefix)
            :do-not-induct t))))

(local
 (defmacro rt-escaped-result-chars (offset c)
   `(coerce (car (boymoo-checker::read-escaped-text
                  text (+ ,offset start) end (char-code close) (cons ,c reversed))) 'list)))

(local
 (defthm rt-two-known-leading-characters-give-prefix
   (implies (and (consp chars) (consp (cdr chars))
                 (equal (car chars) a) (equal (cadr chars) b))
            (equal chars (list* a b (cddr chars))))
   :rule-classes nil))

(local
 (defthm rt-read-escaped-text-spelling
   (let* ((parsed (boymoo-checker::read-escaped-text text start end (char-code close) reversed))
          (stop (cdr parsed))
          (chars (coerce (car parsed) 'list))
          (remaining (nthcdr (len reversed) chars)))
     (implies (and (stringp text) (natp start) (natp end) (<= end (length text))
                   (character-listp reversed) (characterp close) (not (equal close #\\))
                   parsed)
              (and (consp parsed) (stringp (car parsed)) (natp stop) (< start stop) (<= stop end)
                   (equal chars (append (revappend reversed nil) remaining))
                   (equal (rt-suffix text start)
                          (append (rt-escaped-text remaining close)
                                  (cons close (rt-suffix text stop)))))))
   :rule-classes nil
   :hints (("Goal"
            :induct (boymoo-checker::read-escaped-text text start end (char-code close) reversed)
            :expand ((:free (delimiter)
                       (boymoo-checker::read-escaped-text text start end delimiter reversed)))
            :in-theory (e/d ((:induction boymoo-checker::read-escaped-text))
                            ((:definition boymoo-checker::read-escaped-text)
                             rt-suffix rt-escaped-text rt-escaped-char))
            :do-not-induct t)
           ("Subgoal *1/5"
            :use ((:instance rt-decoded-prefix-extension
                             (chars (rt-escaped-result-chars 1 (car (rt-suffix text start))))
                             (c (car (rt-suffix text start))))
                  rt-character-of-a-nonempty-text-window))
           ("Subgoal *1/3"
            :use ((:instance rt-decoded-prefix-extension
                             (chars (rt-escaped-result-chars 2 (car (rt-suffix text (1+ start)))))
                             (c (car (rt-suffix text (1+ start)))))
                  rt-character-of-a-nonempty-text-window
                  (:instance rt-character-of-a-nonempty-text-window (start (1+ start)))
                  (:instance rt-two-known-leading-characters-give-prefix
                             (chars (rt-suffix text start)) (a #\\)
                             (b (car (rt-suffix text (1+ start))))))))))

(local
 (defun rt-unescaped-run-induction (text position end close reversed)
   (declare (xargs :measure (boymoo-checker::text-span-length position end)))
   (if (boymoo-checker::text-before-end-p position end)
       (let ((byte (char-code (char text position))))
         (if (or (equal byte (char-code close)) (equal byte (char-code #\\)))
             reversed
           (rt-unescaped-run-induction text (1+ position) end close
                                       (cons (char text position) reversed))))
     reversed)))

(local
 (defthm rt-read-escaped-text-at-bound
   (implies (and (natp end) (characterp close))
            (equal (boymoo-checker::read-escaped-text text end end (char-code close) reversed)
                   nil))
   :hints (("Goal"
            :expand ((boymoo-checker::read-escaped-text text end end (char-code close) reversed))
            :in-theory (disable boymoo-checker::read-escaped-text)))))

(local
 (defthm rt-read-escaped-text-after-plain-prefix
   (let* ((delimiter (char-code close))
          (stop (boymoo-checker::end-of-unescaped-text text start end delimiter))
          (prefix (rt-text-span text start stop)))
     (implies (and (stringp text) (natp start) (natp end) (<= start end) (<= end (length text))
                   (characterp close) (not (equal close #\\)))
              (and (integerp stop) (<= start stop) (<= stop end) (character-listp prefix)
                   (equal (boymoo-checker::read-escaped-text text start end delimiter reversed)
                          (boymoo-checker::read-escaped-text
                           text stop end delimiter (revappend prefix reversed))))))
   :rule-classes nil
   :hints (("Goal"
            :induct (rt-unescaped-run-induction text start end close reversed)
            :expand ((boymoo-checker::end-of-unescaped-text text start end (char-code close))
                     (boymoo-checker::read-escaped-text text start end (char-code close) reversed))
            :in-theory (disable boymoo-checker::end-of-unescaped-text
                                boymoo-checker::read-escaped-text rt-text-span)
            :do-not-induct t))))

(local
 (defthm rt-escaped-reader-at-terminator
   (let ((byte (boymoo-checker::text-byte text position end)))
     (implies (and (natp position) (integerp end) (characterp close)
                   (or (equal byte (char-code close)) (<= end position)))
              (equal (boymoo-checker::read-escaped-text text position end (char-code close) reversed)
                     (if (< position end)
                         (cons (coerce (revappend reversed nil) 'string) (1+ position))
                       nil))))
   :rule-classes nil
   :hints (("Goal"
            :expand ((boymoo-checker::read-escaped-text text position end (char-code close) reversed))
            :in-theory (disable boymoo-checker::read-escaped-text)
            :do-not-induct t))))

(local
 (defthm rt-delimited-reader-starts-with-empty-accumulator
   (implies (and (stringp text) (natp start) (natp end) (<= end (length text))
                 (<= start end) (characterp close) (not (equal close #\\)))
            (equal (boymoo-checker::read-delimited-text text start end (char-code close))
                   (boymoo-checker::read-escaped-text text start end (char-code close) nil)))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-escaped-text-after-plain-prefix (reversed nil))
                  (:instance rt-escaped-reader-at-terminator
                             (position (boymoo-checker::end-of-unescaped-text text start end (char-code close)))
                             (reversed (revappend
                                        (rt-text-span text start
                                         (boymoo-checker::end-of-unescaped-text text start end (char-code close)))
                                        nil)))
                  (:instance rt-escaped-reader-at-terminator (position start) (reversed nil)))
            :in-theory (e/d (boymoo-checker::read-delimited-text rt-native-subseq-is-the-text-span)
                            (boymoo-checker::end-of-unescaped-text boymoo-checker::read-escaped-text
                             rt-text-span subseq char))
            :do-not-induct t))))

(defthm rt-read-delimited-text-recovers-spelling
  (let* ((parsed (boymoo-checker::read-delimited-text text start end (char-code close)))
         (stop (cdr parsed)))
    (implies (and (stringp text) (natp start) (natp end) (<= end (length text))
                  (<= start end) (characterp close) (not (equal close #\\)) parsed)
             (and (consp parsed) (stringp (car parsed)) (natp stop) (< start stop) (<= stop end)
                  (equal (rt-suffix text start)
                         (append (rt-escaped-text (coerce (car parsed) 'list) close)
                                 (cons close (rt-suffix text stop)))))))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-delimited-reader-starts-with-empty-accumulator
                 (:instance rt-read-escaped-text-spelling (reversed nil)))
           :in-theory (disable boymoo-checker::read-delimited-text boymoo-checker::read-escaped-text)
           :do-not-induct t)))

(local
 (defthm rt-plain-reader-return-span
   (let* ((stop (boymoo-checker::end-of-plain-part text start end))
          (chars (rt-text-span text start stop)))
     (implies (and (stringp text) (natp start) (integerp end) (<= start end) (<= end (length text)))
              (and (integerp stop) (<= start stop) (<= stop end)
                   (character-listp chars) (rt-all-plain-p chars)
                   (equal (rt-suffix text start) (append chars (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal" :induct (boymoo-checker::end-of-plain-part text start end)
            :in-theory (e/d ((:induction boymoo-checker::end-of-plain-part))
                            ((:definition boymoo-checker::end-of-plain-part)
                             rt-text-span rt-plain-char-p)))
           ("Subgoal *1/1" :expand ((boymoo-checker::end-of-plain-part text start end)))
           ("Subgoal *1/2" :expand ((boymoo-checker::end-of-plain-part text start end))))))

(local
 (defthm rt-nonempty-plain-part-spells-the-span
   (let* ((stop (boymoo-checker::end-of-plain-part text start end))
          (value (subseq text start stop)))
     (implies (and (stringp text) (natp start) (integerp end) (<= end (length text))
                   (< start stop) (<= start end))
              (and (stringp value) (integerp stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-part-text (coerce value 'list))
                                  (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal" :use (rt-plain-reader-return-span
                         (:instance rt-text-span-over-next-character
                                    (stop (boymoo-checker::end-of-plain-part text start end))))
            :in-theory (e/d (rt-part-text rt-native-subseq-is-the-text-span)
                            (boymoo-checker::end-of-plain-part subseq
                             rt-text-span-over-next-character))
            :do-not-induct t))))

; A native witness belongs to its ground package. Other packages use
; the length-prefixed symbol representation.
(defund rt-reader-record-has-correct-witness-p (home record)
  (or (not record)
      (boymoo-checker::package-hidden-p record)
      (and (stringp home) (< (length home) 4294967296)
           (let ((witness (boymoo-checker::package-native-witness record)))
             (or (not witness)
                 (equal witness (boymoo-checker::native-input-package-anchor home)))))))

(defun rt-reader-package-witnesses-p (packages)
  (if (consp packages)
      (and (rt-reader-record-has-correct-witness-p (caar packages) (cdar packages))
           (rt-reader-package-witnesses-p (cdr packages)))
    t))

(local
 (defthm rt-present-reader-record-has-correct-witness
   (implies (rt-reader-package-witnesses-p packages)
            (rt-reader-record-has-correct-witness-p home (boymoo-checker::find-package home packages)))
   :hints (("Goal" :induct (rt-reader-package-witnesses-p packages)
            :in-theory (enable boymoo-checker::find-package boymoo-checker::find-binding
                               rt-reader-record-has-correct-witness-p)))))

(local
 (defthm rt-ordinary-input-symbol-keeps-native-parts
   (implies (not (equal (symbol-package-name x) "BOYMOO-CHECKER"))
            (and (equal (boymoo-checker::input-symbol-package x) (symbol-package-name x))
                 (equal (boymoo-checker::input-symbol-name x) (symbol-name x))))
   :hints (("Goal"
            :in-theory (enable boymoo-checker::input-symbol-package boymoo-checker::input-symbol-name)))))

(local
 (defthm rt-qualified-input-symbol-keeps-its-spelling
   (let* ((record (boymoo-checker::find-package home packages))
          (parsed (boymoo-checker::read-qualified-symbol home (cons name stop) packages)))
     (implies (and (stringp name) (rt-reader-record-has-correct-witness-p home record) parsed)
              (and (consp parsed) (symbolp (car parsed)) (equal (cdr parsed) stop)
                   (equal (boymoo-checker::input-symbol-package (car parsed)) home)
                   (equal (boymoo-checker::input-symbol-name (car parsed)) name))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-dynamic-symbol-parts (package home)))
            :in-theory (e/d (rt-reader-record-has-correct-witness-p boymoo-checker::read-qualified-symbol)
                            (boymoo-checker::native-input-package-anchor
                             boymoo-checker::intern-dynamic-input-symbol
                             boymoo-checker::input-symbol-package boymoo-checker::input-symbol-name
                             boymoo-checker::find-package
                             boymoo-checker::package-import))
            :do-not-induct t))))

(local
 (defthm rt-text-suffix-with-known-first-byte
   (implies (and (stringp text) (natp start) (integerp end)
                 (<= end (length text)) (characterp c)
                 (equal (boymoo-checker::text-byte text start end) (char-code c)))
            (and (< start end)
                 (equal (rt-suffix text start) (cons c (rt-suffix text (1+ start))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-character-of-a-nonempty-text-window
                  (:instance rt-equal-char-codes (x (car (rt-suffix text start))) (y c)))
            :in-theory (disable rt-character-of-a-nonempty-text-window rt-equal-char-codes)
            :do-not-induct t))))

(local
 (defthm rt-read-symbol-part-recovers-spelling
   (let* ((parsed (boymoo-checker::read-symbol-part text start end))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (natp end) (<= start end) (<= end (length text)) parsed)
              (and (consp parsed) (stringp (car parsed)) (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-part-text (coerce (car parsed) 'list))
                                  (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-nonempty-plain-part-spells-the-span
                  (:instance rt-read-delimited-text-recovers-spelling (close #\|) (start (1+ start)))
                  (:instance rt-text-suffix-with-known-first-byte (c #\|)))
            :in-theory (e/d (boymoo-checker::read-symbol-part rt-part-text)
                            (boymoo-checker::read-delimited-text boymoo-checker::end-of-plain-part
                             rt-escaped-text subseq))
            :do-not-induct t))))

(local
 (defthm rt-plain-run-begins-at-first-byte
   (implies (boymoo-checker::plain-symbol-byte-p (boymoo-checker::text-byte text start end))
            (equal (boymoo-checker::end-of-plain-part text (1+ start) end)
                   (boymoo-checker::end-of-plain-part text start end)))
   :rule-classes nil
   :hints (("Goal" :expand ((boymoo-checker::end-of-plain-part text start end))
            :in-theory (e/d (boymoo-checker::text-byte)
                            (boymoo-checker::end-of-plain-part boymoo-checker::plain-symbol-byte-p
                             rt-byte-at))
            :do-not-induct t))))

(local
 (defthm rt-symbol-separator-is-two-colons
   (implies (and (stringp text) (natp position) (integerp end) (<= end (length text))
                 (boymoo-checker::symbol-separator-p text position end))
            (and (< (1+ position) end)
                 (equal (rt-suffix text position)
                        (list* #\: #\: (rt-suffix text (+ 2 position))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-text-suffix-with-known-first-byte (start position) (c #\:))
                  (:instance rt-text-suffix-with-known-first-byte (start (1+ position)) (c #\:)))
            :in-theory (enable boymoo-checker::symbol-separator-p)
            :do-not-induct t))))

(local
 (defthm rt-character-reader-keeps-the-byte
   (let ((parsed (boymoo-checker::read-character-byte text start end)))
     (implies (and (stringp text) (natp start) (natp end) (<= end (length text)) parsed)
              (and (consp parsed) (characterp (car parsed)) (equal (cdr parsed) (1+ start))
                   (<= (cdr parsed) end)
                   (equal (append (rt-atom-text nil (car parsed)) (rt-suffix text (cdr parsed)))
                          (list* #\# #\\ (rt-suffix text start))))))
   :rule-classes nil
   :hints (("Goal"
            :use rt-character-of-a-nonempty-text-window
            :in-theory (e/d (boymoo-checker::read-character-byte rt-atom-text)
                            (boymoo-checker::layout-byte-p boymoo-checker::text-byte rt-byte-at
                             rt-character-of-a-nonempty-text-window))
            :do-not-induct t))))

(local
 (defthm rt-complex-with-nonzero-imaginary-part
   (implies (and (rationalp real) (rationalp imaginary) (not (equal imaginary 0)))
            (complex-rationalp (complex real imaginary)))
   :hints (("Goal"
            :use ((:instance complex-definition (x real) (y imaginary))
                  (:instance imagpart-complex (x real) (y imaginary)))
            :do-not-induct t))))

(local
 (defthm rt-imaginary-reader-recovers-spelling
   (let* ((parsed (boymoo-checker::read-imaginary-part real text start end))
          (value (car parsed))
          (stop (cdr parsed)))
     (implies (and (rationalp real) (stringp text) (natp start) (natp end)
                   (<= start end) (<= end (length text)) parsed)
              (and (complex-rationalp value) (equal (realpart value) real)
                   (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-rational-text (imagpart value))
                                  (cons #\) (rt-suffix text stop)))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-plain-reader-return-span
                  (:instance rt-read-rational-span-recovers-spelling
                             (end (boymoo-checker::end-of-plain-part text start end)))
                  (:instance rt-text-suffix-with-known-first-byte
                             (start (boymoo-checker::end-of-plain-part text start end)) (c #\))))
            :in-theory (e/d (boymoo-checker::read-imaginary-part)
                            (boymoo-checker::read-rational-span boymoo-checker::end-of-plain-part))
            :do-not-induct t))))

(local
 (defthm rt-printed-complex-text
   (implies (complex-rationalp value)
            (equal (rt-atom-text nil value)
                   (list* #\# #\C #\(
                          (append (rt-rational-text (realpart value))
                                  (cons #\Space (append (rt-rational-text (imagpart value))
                                                       '(#\))))))))
   :hints (("Goal" :in-theory (enable rt-atom-text)))))

(local
 (defthm rt-complex-reader-recovers-spelling
   (let* ((parsed (boymoo-checker::read-complex-parts text start end))
          (value (car parsed))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (natp end)
                   (<= start end) (<= end (length text)) parsed)
              (and (consp parsed) (complex-rationalp value) (natp stop) (< start stop) (<= stop end)
                   (equal (append (rt-atom-text nil value) (rt-suffix text stop))
                          (list* #\# #\C #\( (rt-suffix text start))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-plain-reader-return-span
                  (:instance rt-read-rational-span-recovers-spelling
                             (end (boymoo-checker::end-of-plain-part text start end)))
                  (:instance rt-text-suffix-with-known-first-byte
                             (start (boymoo-checker::end-of-plain-part text start end)) (c #\Space))
                  (:instance rt-imaginary-reader-recovers-spelling
                             (start (1+ (boymoo-checker::end-of-plain-part text start end)))
                             (real (car (boymoo-checker::read-rational-span
                                         text start (boymoo-checker::end-of-plain-part text start end))))))
            :in-theory (e/d (boymoo-checker::read-complex-parts)
                            (boymoo-checker::read-imaginary-part boymoo-checker::read-rational-span
                             boymoo-checker::end-of-plain-part))
            :do-not-induct t))))

(local
 (defthm rt-read-hash-atom-recovers-spelling
   (let* ((parsed (boymoo-checker::read-hash-atom text start end))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (natp end) (< start end) (<= end (length text))
                   (equal (boymoo-checker::text-byte text start end) (char-code #\#)) parsed)
              (and (consp parsed) (or (characterp (car parsed)) (complex-rationalp (car parsed)))
                   (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-atom-text nil (car parsed)) (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-character-reader-keeps-the-byte (start (+ 2 start)))
                  (:instance rt-complex-reader-recovers-spelling (start (+ 3 start)))
                  (:instance rt-text-suffix-with-known-first-byte (c #\#))
                  (:instance rt-text-suffix-with-known-first-byte (c #\\) (start (1+ start)))
                  (:instance rt-text-suffix-with-known-first-byte (c #\C) (start (1+ start)))
                  (:instance rt-text-suffix-with-known-first-byte (c #\() (start (+ 2 start))))
            :in-theory (e/d (boymoo-checker::read-hash-atom)
                            (rt-printed-complex-text boymoo-checker::read-character-byte
                             boymoo-checker::read-complex-parts
                             rt-byte-at rt-suffix-at-next-position
                             rt-suffix-at-two-positions rt-suffix-at-three-positions))
            :do-not-induct t))))

(defund rt-reader-atom-text (x)
  (if (symbolp x)
      (rt-symbol-text (boymoo-checker::input-symbol-package x)
                      (boymoo-checker::input-symbol-name x))
    (rt-atom-text nil x)))

(local
 (defthm rt-reader-text-of-rational
   (implies (rationalp x)
            (equal (rt-reader-atom-text x) (rt-rational-text x)))
   :hints (("Goal" :in-theory (enable rt-reader-atom-text rt-atom-text)))))

(local
 (defthm rt-reader-text-of-string
   (implies (stringp x)
            (equal (rt-reader-atom-text x)
                   (cons #\" (append (rt-escaped-text (coerce x 'list) #\") '(#\")))))
   :hints (("Goal" :in-theory (enable rt-reader-atom-text rt-atom-text)))))

(local
 (defthm rt-reader-text-of-hash-literal
   (implies (or (characterp x) (complex-rationalp x))
            (equal (rt-reader-atom-text x) (rt-atom-text nil x)))
   :hints (("Goal" :in-theory (enable rt-reader-atom-text)))))

(local
 (defthm rt-joined-symbol-parts-recover-spelling
   (let* ((part (boymoo-checker::read-symbol-part text (+ 2 position) end))
          (parsed (boymoo-checker::read-qualified-symbol home part packages))
          (stop (cdr parsed)))
     (implies (and (stringp text) (stringp home) (natp start) (natp position) (natp end)
                   (< start position) (<= end (length text))
                   (rt-reader-package-witnesses-p packages)
                   (boymoo-checker::symbol-separator-p text position end)
                   (equal (rt-suffix text start)
                          (append (rt-part-text (coerce home 'list)) (rt-suffix text position)))
                   parsed)
              (and (consp parsed) (symbolp (car parsed))
                   (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-reader-atom-text (car parsed)) (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-symbol-separator-is-two-colons
                  (:instance rt-read-symbol-part-recovers-spelling (start (+ 2 position)))
                  (:instance rt-qualified-input-symbol-keeps-its-spelling
                             (name (car (boymoo-checker::read-symbol-part text (+ 2 position) end)))
                             (stop (cdr (boymoo-checker::read-symbol-part text (+ 2 position) end)))))
            :in-theory (e/d (rt-reader-atom-text rt-symbol-text)
                            (boymoo-checker::read-symbol-part boymoo-checker::read-qualified-symbol
                             boymoo-checker::input-symbol-package boymoo-checker::input-symbol-name
                             boymoo-checker::find-package rt-reader-package-witnesses-p
                             boymoo-checker::symbol-separator-p))
            :do-not-induct t))))

(local
 (defthm rt-barred-reader-recovers-spelling
   (let* ((part (boymoo-checker::read-symbol-part text start end))
          (parsed (boymoo-checker::read-barred-atom part text end packages nil))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (natp end) (<= start end) (<= end (length text))
                   (rt-reader-package-witnesses-p packages) parsed)
              (and (consp parsed) (symbolp (car parsed)) (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-reader-atom-text (car parsed)) (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-read-symbol-part-recovers-spelling
                  (:instance rt-joined-symbol-parts-recover-spelling
                             (position (cdr (boymoo-checker::read-symbol-part text start end)))
                             (home (car (boymoo-checker::read-symbol-part text start end)))))
            :in-theory (e/d (boymoo-checker::read-barred-atom boymoo-checker::read-bare-symbol)
                            (boymoo-checker::read-symbol-part boymoo-checker::read-qualified-symbol
                             boymoo-checker::symbol-separator-p rt-reader-package-witnesses-p))
            :do-not-induct t))))

(local
 (defthm rt-plain-reader-recovers-spelling
   (let* ((position (boymoo-checker::end-of-plain-part text start end))
          (parsed (boymoo-checker::read-plain-atom text start position end packages nil))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (natp end) (<= start end) (<= end (length text))
                   (< start position) (rt-reader-package-witnesses-p packages) parsed)
              (and (consp parsed) (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-reader-atom-text (car parsed)) (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-plain-reader-return-span rt-nonempty-plain-part-spells-the-span
                  (:instance rt-joined-symbol-parts-recover-spelling
                             (position (boymoo-checker::end-of-plain-part text start end))
                             (home (subseq text start (boymoo-checker::end-of-plain-part text start end))))
                  (:instance rt-read-rational-span-recovers-spelling
                             (end (boymoo-checker::end-of-plain-part text start end))))
            :in-theory (e/d (boymoo-checker::read-plain-atom boymoo-checker::read-unqualified-plain
                             boymoo-checker::read-bare-symbol)
                            (boymoo-checker::end-of-plain-part boymoo-checker::symbol-separator-p
                             boymoo-checker::read-rational-span boymoo-checker::read-qualified-symbol
                             boymoo-checker::read-symbol-part boymoo-checker::part-requires-qualification-p
                             rt-reader-package-witnesses-p subseq))
            :do-not-induct t))))

(local
 (defthm rt-string-reader-recovers-spelling
   (let* ((parsed (boymoo-checker::read-delimited-text text (1+ start) end (char-code #\")))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (natp end) (<= end (length text))
                   (< start end)
                   (equal (boymoo-checker::text-byte text start end) (char-code #\")) parsed)
              (and (consp parsed) (stringp (car parsed)) (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-reader-atom-text (car parsed)) (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-delimited-text-recovers-spelling (start (1+ start)) (close #\"))
                  (:instance rt-text-suffix-with-known-first-byte (c #\")))
            :in-theory (disable boymoo-checker::read-delimited-text rt-escaped-text)
            :do-not-induct t))))

(local
 (defthm rt-first-plain-byte-implies-nonempty-part
   (implies (and (stringp text) (natp start) (natp end) (<= start end) (<= end (length text))
                 (boymoo-checker::plain-symbol-byte-p (boymoo-checker::text-byte text start end)))
            (< start (boymoo-checker::end-of-plain-part text start end)))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-plain-run-begins-at-first-byte
                  (:instance rt-plain-reader-return-span (start (1+ start))))
            :in-theory (enable boymoo-checker::plain-symbol-byte-p)
            :do-not-induct t))))

(local
 (defthm rt-input-atom-prefix-and-remainder
   (let* ((parsed (boymoo-checker::read-input-atom text start end packages nil))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (natp end) (<= start end) (<= end (length text))
                   (rt-reader-package-witnesses-p packages) parsed)
              (and (consp parsed) (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-reader-atom-text (car parsed)) (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-string-reader-recovers-spelling rt-read-hash-atom-recovers-spelling
                  rt-barred-reader-recovers-spelling rt-plain-reader-recovers-spelling
                  rt-plain-run-begins-at-first-byte rt-first-plain-byte-implies-nonempty-part
                  (:instance rt-text-suffix-with-known-first-byte (c #\"))
                  (:instance rt-text-suffix-with-known-first-byte (c #\#)))
            :in-theory (e/d (boymoo-checker::read-input-atom)
                            (boymoo-checker::read-delimited-text boymoo-checker::read-hash-atom
                             boymoo-checker::read-barred-atom boymoo-checker::read-plain-atom
                             boymoo-checker::read-symbol-part boymoo-checker::end-of-plain-part
                             boymoo-checker::text-byte rt-byte-at boymoo-checker::plain-symbol-byte-p))
            :do-not-induct t))))

(local
 (defthm rt-reader-atom-text-is-a-character-list
   (character-listp (rt-reader-atom-text x))
   :hints (("Goal" :in-theory (e/d (rt-reader-atom-text rt-atom-text rt-symbol-text)
                                  (boymoo-checker::dynamic-symbol-name-start subseq))))))

(local
 (defthm rt-prefix-bytes-and-position-match
   (implies (and (stringp text) (natp start) (natp stop) (<= start stop) (<= stop (length text))
                 (character-listp prefix)
                 (equal (rt-suffix text start) (append prefix (rt-suffix text stop))))
            (and (equal (+ start (len prefix)) stop)
                 (equal (rt-text-span text start stop) prefix)))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-length-of-suffix (:instance rt-length-of-suffix (start stop)))
            :in-theory (enable rt-text-span length)
            :do-not-induct t))))

; With no current package, an accepted atom consumes exactly the bytes
; that spell its literal value or its two qualified name parts.
(defthm rt-read-atom-is-canonical
  (let* ((parsed (boymoo-checker::read-input-atom text start end packages nil))
         (stop (cdr parsed))
         (spelling (rt-reader-atom-text (car parsed))))
    (implies (and (stringp text) (natp start) (natp end) (<= start end) (<= end (length text))
                  (rt-reader-package-witnesses-p packages) parsed)
             (and (consp parsed) (natp stop) (< start stop) (<= stop end)
                  (equal (+ start (len spelling)) stop)
                  (equal (rt-text-span text start stop) spelling))))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-input-atom-prefix-and-remainder
                 (:instance rt-prefix-bytes-and-position-match
                            (stop (cdr (boymoo-checker::read-input-atom text start end packages nil)))
                            (prefix (rt-reader-atom-text
                                     (car (boymoo-checker::read-input-atom text start end packages nil))))))
           :in-theory (disable boymoo-checker::read-input-atom rt-reader-package-witnesses-p)
           :do-not-induct t)))
