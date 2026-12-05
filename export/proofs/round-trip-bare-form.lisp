; A raw form returns the word's tag, the represented data and its ending
; position. The same result holds for canonical and bare-symbol spelling.

(in-package "ACL2")

(include-book "round-trip")

(defund rt-form-text (package word args)
  (cons #\( (append (coerce word 'list) (rt-tail-text package args))))

(defun rt-form-word-chars-p (chars)
  (if (consp chars)
      (and (characterp (car chars))
           (boymoo-checker::form-word-byte-p (char-code (car chars)))
           (rt-form-word-chars-p (cdr chars)))
    (equal chars nil)))

(defund rt-form-word-p (word)
  (and (stringp word)
       (not (equal word ""))
       (rt-form-word-chars-p (coerce word 'list))))

(defund rt-form-tag (mode word current)
  (if (equal mode :proof)
      (boymoo-checker::proof-word-tag word)
    (boymoo-checker::event-head-tag (boymoo-checker::event-word word)
                                   current nil mode)))

(local
 (defthm rt-print-object-in-order
   (implies (and (rt-format-datum-p x) (stringp package))
            (equal (bm-obj-in (pkg-witness package) x acc)
                   (revappend (rt-object-text package x) acc)))
   :hints (("Goal" :use ((:instance rt-print-datum-characters (itemp t)))))))

(local
 (defthm rt-print-object-canonical-order
   (implies (rt-format-datum-p x)
            (equal (bm-obj x acc)
                   (revappend (rt-object-text nil x) acc)))
   :hints (("Goal" :use ((:instance rt-print-datum-characters (itemp t) (package nil)))))))

(local
 (defun rt-arguments-print-induction (package args acc)
   (if (consp args)
       (rt-arguments-print-induction
        package (cdr args)
        (if (stringp package)
            (bm-obj-in (pkg-witness package) (car args) (cons #\Space acc))
          (bm-obj (car args) (cons #\Space acc))))
     acc)))

(local
 (defthm rt-arguments-emitted-in-order
   (implies (and (or (stringp package) (equal package nil))
                 (rt-format-datum-p args) (true-listp args))
            (equal (revappend (if (stringp package)
                                  (bm-args-in (pkg-witness package) args acc)
                                (bm-args args acc))
                              '(#\)))
                   (revappend acc (rt-tail-text package args))))
   :rule-classes nil
   :hints (("Goal" :induct (rt-arguments-print-induction package args acc)
            :in-theory (disable bm-obj-in bm-obj
                                rt-object-text)))))

(defthm rt-form-text-character-list
  (implies (and (stringp word) (rt-format-datum-p args))
           (character-listp (rt-form-text package word args)))
  :hints (("Goal" :in-theory (enable rt-form-text))))

(defthm rt-form-printer-characters
  (implies (and (stringp word) (rt-format-datum-p args) (true-listp args)
                (or (stringp package) (equal package nil)))
           (equal (coerce (if (stringp package)
                              (bm-form-in package word args)
                            (bm-form word args))
                          'list)
                  (rt-form-text package word args)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-arguments-emitted-in-order
                            (acc (revappend (coerce word 'list) '(#\()))))
           :in-theory (e/d (rt-form-text) (bm-args bm-args-in rt-tail-text))
           :do-not-induct t)))

(local
 (defun rt-form-word-induction (start chars)
   (if (consp chars)
       (rt-form-word-induction (1+ start) (cdr chars))
     start)))

(local
 (defthm rt-form-word-stops-at-boundary
   (implies (and (natp start) (integerp end)
                 (rt-form-word-chars-p chars)
                 (rt-atom-boundary-p rest)
                 (equal (rt-suffix text start) (append chars rest))
                 (< (+ start (len chars)) end))
            (equal (boymoo-checker::end-of-form-word text start end)
                   (+ start (len chars))))
   :rule-classes nil
   :hints (("Goal" :induct (rt-form-word-induction start chars)
            :in-theory (e/d (rt-atom-boundary-p)
                            (boymoo-checker::end-of-form-word boymoo-checker::form-word-byte-p)))
           ("Subgoal *1/2" :expand ((boymoo-checker::end-of-form-word text start end)))
           ("Subgoal *1/1" :expand ((boymoo-checker::end-of-form-word text start end))))))

(local
 (defthm rt-form-word-has-character-list
   (implies (rt-form-word-chars-p chars)
            (character-listp chars))))

(local
 (defthm rt-form-word-does-not-start-with-upper-a
   (implies (rt-form-word-chars-p chars)
            (not (equal (car chars) #\A)))))

(local
 (defthm rt-character-list-of-nthcdr
   (implies (character-listp chars)
            (character-listp (nthcdr start chars)))
   :hints (("Goal" :induct (nthcdr start chars)))))

(defthm rt-character-list-of-suffix
  (implies (stringp text)
           (character-listp (rt-suffix text start)))
  :hints (("Goal" :in-theory (enable rt-suffix))))

(local
 (defthm rt-character-list-of-take
   (implies (and (character-listp chars) (<= n (len chars)))
            (character-listp (take n chars)))
   :hints (("Goal" :induct (take n chars)))))

(local
 (defthm rt-first-character-of-take
   (implies (posp n) (equal (car (take n chars)) (car chars)))
   :hints (("Goal" :expand ((take n chars))))))

(local
 (defthm rt-subseq-is-coerced-prefix
   (implies (and (stringp text) (natp start) (natp width))
            (equal (subseq text start (+ start width))
                   (coerce (take width (rt-suffix text start)) 'string)))
   :hints (("Goal" :in-theory (enable subseq subseq-list rt-suffix)))))

(local
 (defthm rt-event-head-qualifier-starts-with-upper-a
   (implies (and (stringp text) (natp start) (integerp end)
                 (<= end (length text))
                 (boymoo-checker::event-head-start text start end mode))
            (equal (char text start) #\A))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-length-of-suffix
                  (:instance rt-subseq-is-coerced-prefix (width 6))
                  (:instance rt-first-character-of-take (n 6) (chars (rt-suffix text start)))
                  (:instance coerce-inverse-1 (x (take 6 (rt-suffix text start)))))
            :in-theory (disable char subseq take rt-subseq-is-coerced-prefix rt-first-character-of-take)
            :do-not-induct t))))

(local
 (defthm rt-read-printed-head
   (let* ((chars (coerce word 'list))
          (stop (+ start (len chars)))
          (tag (rt-form-tag mode word current)))
     (implies (and (stringp text) (natp start) (integerp end)
                   (rt-form-word-p word) tag
                   (rt-atom-boundary-p rest) (< stop end)
                   (equal (rt-suffix text start) (append chars rest)))
              (equal (boymoo-checker::read-head-word text start end current nil mode)
                     (cons tag stop))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-form-word-stops-at-boundary (chars (coerce word 'list)))
                  (:instance rt-subseq-of-prefix (prefix (coerce word 'list))))
            :in-theory (e/d (rt-form-tag rt-form-word-p)
                            (boymoo-checker::end-of-form-word subseq
                             boymoo-checker::proof-word-tag boymoo-checker::event-word
                             boymoo-checker::event-head-tag))
            :do-not-induct t))))

(local
 (defthm rt-four-times-negated
   (implies (acl2-numberp x)
            (equal (* 4 (- x)) (- (* 4 x))))
   :hints (("Goal" :use ((:instance distributivity (x 4) (y x) (z (- x))))))))

(local
 (defthm rt-printed-word-is-nonempty
   (implies (rt-form-word-p word) (consp (coerce word 'list)))
   :hints (("Goal" :use ((:instance coerce-inverse-2 (x word)))
            :in-theory (e/d (rt-form-word-p) (coerce-inverse-2))))))

(defthm rt-read-printed-form-after-open
  (let* ((word-chars (coerce word 'list))
         (arguments (rt-tail-text package args))
         (tag (rt-form-tag mode word current))
         (stop (+ start (len word-chars) (len arguments))))
    (implies (and (stringp text) (natp start) (integerp end)
                  (<= end (length text)) (<= stop end)
                  (rt-form-word-p word) tag
                  (true-listp args) (rt-format-datum-p args)
                  (or (not args) (rt-datum-readable-p package args packages current))
                  (equal (rt-suffix text start) (append word-chars (append arguments rest))))
             (equal (boymoo-checker::read-form-after-open text start end packages current mode)
                    (cons (cons tag (rt-datum-form args)) stop))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-read-printed-head (rest (append (rt-tail-text package args) rest)))
                 rt-event-head-qualifier-starts-with-upper-a
                 rt-printed-word-is-nonempty
                 (:instance rt-car-of-known-suffix
                            (suffix (append (coerce word 'list)
                                            (append (rt-tail-text package args) rest))))
                 (:instance rt-suffix-after-prefix (prefix (coerce word 'list))
                            (rest (append (rt-tail-text package args) rest)))
                 (:instance rt-read-printed-list-components (x args) (itemp nil)
                            (reversed (list (rt-form-tag mode word current))) (parents nil)
                            (start (+ start (len (coerce word 'list))))
                            (fuel (* 4 (+ 1 end (- (+ start (len (coerce word 'list)))))))))
           :in-theory (e/d (rt-form-word-p)
                            (boymoo-checker::read-head-word boymoo-checker::event-head-start
                             rt-tail-text rt-datum-form boymoo-checker::close-input-list))
           :do-not-induct t)))

; The form may occupy a window in a larger text. The suffix after the
; closing parenthesis is outside the returned data.
(defthm rt-read-printed-raw-form
  (let ((chars (rt-form-text package word args))
        (tag (rt-form-tag mode word current)))
    (implies (and (stringp text) (natp start) (integerp end)
                  (<= end (length text)) (<= (+ start (len chars)) end)
                  (rt-form-word-p word) tag
                  (true-listp args) (rt-format-datum-p args)
                  (or (not args) (rt-datum-readable-p package args packages current))
                  (equal (rt-suffix text start) (append chars rest)))
             (equal (boymoo-checker::read-raw-form (cons text (cons start end))
                                                 start current packages mode)
                    (cons (cons tag (rt-datum-form args))
                          (+ start (len chars))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-read-printed-form-after-open (start (1+ start))))
           :expand ((boymoo-checker::skip-layout text start end))
           :in-theory (e/d (rt-form-text boymoo-checker::read-raw-form)
                           (rt-tail-text boymoo-checker::read-form-after-open
                            boymoo-checker::skip-layout)))))

(in-theory (disable boymoo-checker::read-raw-form boymoo-checker::read-form-after-open))

(defthm rt-read-printer-form
  (let* ((text (if (stringp package)
                   (bm-form-in package word args)
                 (bm-form word args)))
         (end (length text))
         (tag (rt-form-tag mode word current)))
    (implies (and (or (stringp package) (equal package nil))
                  (rt-form-word-p word) tag
                  (true-listp args) (rt-format-datum-p args)
                  (or (not args) (rt-datum-readable-p package args packages current)))
             (equal (boymoo-checker::read-raw-form (cons text (cons 0 end))
                                                 0 current packages mode)
                    (cons (cons tag (rt-datum-form args)) end))))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-form-printer-characters
                 (:instance rt-read-printed-raw-form
                            (text (if (stringp package)
                                      (bm-form-in package word args)
                                    (bm-form word args)))
                            (start 0) (end (length (if (stringp package)
                                                       (bm-form-in package word args)
                                                     (bm-form word args))))
                            (rest nil)))
           :in-theory (enable rt-form-word-p)
           :do-not-induct t)))
