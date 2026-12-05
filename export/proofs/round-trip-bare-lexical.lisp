; A bare name uses the same byte classification in the printer and reader.

(in-package "ACL2")

(include-book "round-trip-symbols")
(include-book "round-trip-numbers")

(defund rt-atom-boundary-p (rest)
  (and (consp rest) (or (equal (car rest) #\Space) (equal (car rest) #\)))))

(defthm rt-atom-boundary-character
  (implies (rt-atom-boundary-p rest)
           (and (consp rest) (characterp (car rest))
                (not (rt-plain-char-p (car rest)))))
  :hints (("Goal" :in-theory (enable rt-atom-boundary-p))))

(defthm rt-atom-boundary-is-not-colon
  (implies (and (natp start) (integerp end)
                (equal (rt-suffix text start) rest)
                (rt-atom-boundary-p rest))
           (not (boymoo-checker::symbol-separator-p text start end)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance rt-car-of-known-suffix (suffix rest)))
           :in-theory (enable rt-atom-boundary-p))))

(local
 (defun rt-name-induction (start chars)
   (if (consp chars)
       (rt-name-induction (1+ start) (cdr chars))
     start)))

(local
 (defthm rt-reader-decimal-byte
   (equal (boymoo-checker::decimal-byte-p (char-code c))
          (and (<= 48 (char-code c)) (< (char-code c) 58)))))

(local
 (defthm rt-dot-code
   (implies (characterp c)
            (equal (equal (char-code c) 46) (equal c #\.)))
   :hints (("Goal" :use ((:instance rt-equal-char-codes (x c) (y #\.)))
            :in-theory (disable rt-equal-char-codes)))))

(local
 (defthm rt-span-has-digit-at-end
   (implies (natp end)
            (not (boymoo-checker::span-has-digit-p text end end)))
   :hints (("Goal" :expand ((boymoo-checker::span-has-digit-p text end end))))))

(local
 (defthm rt-span-all-dots-at-end
   (implies (natp end)
            (boymoo-checker::span-all-dots-p text end end))
   :hints (("Goal" :expand ((boymoo-checker::span-all-dots-p text end end))))))

(local
 (defthm rt-span-has-digit
   (implies (and (natp start) (character-listp chars)
                 (equal (rt-suffix text start) (append chars rest)))
            (equal (boymoo-checker::span-has-digit-p text start
                                                    (+ start (len chars)))
                   (bm-has-digit-p chars)))
   :rule-classes nil
   :hints (("Goal" :induct (rt-name-induction start chars)
            :in-theory (disable boymoo-checker::span-has-digit-p char))
           ("Subgoal *1/1" :expand ((:free (end)
                                     (boymoo-checker::span-has-digit-p text start end)))))))

(local
 (defthm rt-span-all-dots
   (implies (and (natp start) (character-listp chars)
                 (equal (rt-suffix text start) (append chars rest)))
            (equal (boymoo-checker::span-all-dots-p text start
                                                   (+ start (len chars)))
                   (bm-only-dots-p chars)))
   :rule-classes nil
   :hints (("Goal" :induct (rt-name-induction start chars)
            :in-theory (disable boymoo-checker::span-all-dots-p char))
           ("Subgoal *1/1" :expand ((:free (end)
                                     (boymoo-checker::span-all-dots-p text start end)))))))

(local
 (defthm rt-first-name-character-code
   (implies (characterp c)
            (equal (boymoo-checker::list-contains-p (char-code c) '(43 45 46 94 95))
                   (if (member-equal c '(#\+ #\- #\. #\^ #\_)) t nil)))
   :hints (("Goal" :use ((:instance rt-equal-char-codes (x c) (y #\+))
                        (:instance rt-equal-char-codes (x c) (y #\-))
                        (:instance rt-equal-char-codes (x c) (y #\.))
                        (:instance rt-equal-char-codes (x c) (y #\^))
                        (:instance rt-equal-char-codes (x c) (y #\_)))
            :in-theory (disable rt-equal-char-codes)))))

(local
 (defthm rt-qualification-of-plain-name
   (implies (and (natp start) (character-listp chars)
                 (consp chars) (rt-all-plain-p chars)
                 (bm-bare-name-p chars)
                 (equal (rt-suffix text start) (append chars rest)))
            (not (boymoo-checker::part-requires-qualification-p
                  text start (+ start (len chars)))))
   :rule-classes nil
   :hints (("Goal" :use (rt-span-all-dots
                         (:instance rt-span-has-digit (start (1+ start)) (chars (cdr chars))))
            :in-theory (disable boymoo-checker::span-has-digit-p boymoo-checker::span-all-dots-p
                                boymoo-checker::list-contains-p bm-only-dots-p)
            :expand ((bm-only-dots-p chars) (bm-has-digit-p chars))
            :do-not-induct t))))

(defthm rt-read-rational-needs-leading-digit
  (implies (and (not (boymoo-checker::decimal-byte-p
                      (boymoo-checker::text-byte text start end)))
                (or (not (equal (boymoo-checker::text-byte text start end) 45))
                    (not (boymoo-checker::decimal-byte-p
                          (boymoo-checker::text-byte text (+ 1 start) end)))))
           (not (boymoo-checker::read-rational-span text start end)))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (boymoo-checker::read-rational-span
                                   boymoo-checker::read-integer
                                   boymoo-checker::read-unsigned-integer)
                                 (rt-byte-at boymoo-checker::read-decimal-run)))))

(local
 (defthm rt-bare-plain-has-no-rational-value
   (implies (and (natp start) (character-listp chars)
                 (consp chars) (rt-all-plain-p chars)
                 (bm-bare-name-p chars)
                 (equal (rt-suffix text start) (append chars rest)))
            (not (boymoo-checker::read-rational-span text start (+ start (len chars)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-rational-needs-leading-digit
                             (end (+ start (len chars)))))
            :in-theory (disable boymoo-checker::read-rational-span)
            :expand ((bm-has-digit-p chars) (bm-has-digit-p (cdr chars)))
            :do-not-induct t))))

(local
 (defthm rt-bare-atom-path
   (implies (and (natp start) (integerp end) (< start end)
                 (or (equal (car (rt-suffix text start)) #\|)
                     (rt-plain-char-p (car (rt-suffix text start))))
                 (equal (boymoo-checker::read-symbol-part text start end)
                        (cons name stop))
                 (not (boymoo-checker::symbol-separator-p text stop end))
                 (implies (rt-plain-char-p (car (rt-suffix text start)))
                          (and (not (boymoo-checker::read-rational-span text start stop))
                               (not (boymoo-checker::part-requires-qualification-p text start stop)))))
            (equal (boymoo-checker::read-input-atom text start end packages current)
                   (boymoo-checker::read-bare-symbol name stop current)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-part-stop-of-plain-start (part name)))
            :in-theory (e/d (boymoo-checker::read-input-atom)
                            (boymoo-checker::symbol-separator-p
                             boymoo-checker::read-rational-span
                             boymoo-checker::part-requires-qualification-p
                             boymoo-checker::read-hash-atom subseq))))))

(local
 (defthm rt-empty-string-has-no-characters
   (implies (stringp name)
            (equal (not (consp (coerce name 'list))) (equal name "")))
   :hints (("Goal" :use ((:instance coerce-inverse-2 (x name)))
            :in-theory (disable coerce-inverse-2)))))

(defthm rt-read-printed-bare-symbol
  (let* ((name (symbol-name symbol))
         (chars (coerce name 'list))
         (printed (rt-part-text chars))
         (stop (+ start (len printed))))
    (implies (and (symbolp symbol) (stringp text) (natp start) (integerp end)
                  (bm-bare-name-p chars) (rt-bare-symbol-readable-p symbol current)
                  (equal (rt-suffix text start) (append printed rest))
                  (rt-atom-boundary-p rest) (<= stop end))
             (equal (boymoo-checker::read-input-atom text start end packages current)
                    (cons (rt-symbol-form symbol) stop))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-empty-string-has-no-characters (name (symbol-name symbol)))
                 (:instance rt-read-printed-symbol-part
                            (chars (coerce (symbol-name symbol) 'list)))
                 (:instance rt-suffix-after-prefix
                            (prefix (rt-part-text (coerce (symbol-name symbol) 'list))))
                 (:instance rt-car-of-known-suffix
                            (suffix (append (rt-part-text
                                             (coerce (symbol-name symbol) 'list)) rest)))
                 (:instance rt-atom-boundary-is-not-colon
                            (start (+ start (len (rt-part-text (coerce (symbol-name symbol) 'list))))))
                 (:instance rt-qualification-of-plain-name
                            (chars (coerce (symbol-name symbol) 'list)))
                 (:instance rt-bare-plain-has-no-rational-value
                            (chars (coerce (symbol-name symbol) 'list)))
                 (:instance rt-bare-atom-path (name (symbol-name symbol))
                            (stop (+ start (len (rt-part-text (coerce (symbol-name symbol) 'list))))))
                 (:instance rt-read-bare-symbol
                            (stop (+ start (len (rt-part-text (coerce (symbol-name symbol) 'list)))))))
           :in-theory (e/d (rt-part-text)
                           (boymoo-checker::read-rational-span
                            boymoo-checker::part-requires-qualification-p
                            boymoo-checker::symbol-separator-p
                            bm-bare-name-p rt-all-plain-p rt-escaped-text
                            rt-empty-string-has-no-characters rt-read-bare-symbol))
           :do-not-induct t)))
