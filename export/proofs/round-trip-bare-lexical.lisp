; A symbol name that the printer omits the package from is scanned as a
; bare symbol, with the spelling of its name and the suffix intact.

(in-package "ACL2")

(include-book "round-trip-atoms")

(local
 (defthm rt-bare-digit-test-agrees
   (implies (characterp c)
            (equal (bm-digit-charp c)
                   (boymoo::digit-char-in-p (list c))))))

(local
 (defthm rt-bare-digit-in-run-agrees
   (implies (character-listp cs)
            (equal (bm-has-digit-p cs) (boymoo::digit-char-in-p cs)))
   :hints (("Goal" :induct (bm-has-digit-p cs)
            :in-theory (disable bm-digit-charp)))))

(local
 (defthm rt-bare-dots-test-agrees
   (equal (bm-only-dots-p cs) (boymoo::dots-p cs))))

(defthm rt-bare-name-selects-readable-text
  (implies (character-listp cs)
           (equal (bm-bare-name-p cs)
                  (not (and (consp cs)
                            (rt-all-plain-p cs)
                            (boymoo::number-like-p cs)))))
  :hints (("Goal" :in-theory (disable bm-digit-charp bm-has-digit-p bm-only-dots-p
                                     rt-all-plain-p))))

; An accepted integer starts with a digit or a minus sign and has a
; digit somewhere. A fraction starts with its integer numerator.
(local
 (defthm rt-accepted-positive-starts-with-digit
   (implies (boymoo::positive-value cs)
            (and (consp cs) (boymoo::digit-char-in-p (list (car cs)))))
   :hints (("Goal" :expand ((boymoo::digits-value cs 0))))))

(local
 (defthm rt-digit-in-run-of-append
   (equal (boymoo::digit-char-in-p (append x y))
          (or (boymoo::digit-char-in-p x) (boymoo::digit-char-in-p y)))
   :hints (("Goal" :induct (append x y)))))

(local
 (defthm rt-accepted-integer-has-number-start
   (implies (boymoo::integer-value cs)
            (and (consp cs)
                 (boymoo::digit-char-in-p cs)
                 (or (boymoo::digit-char-in-p (list (car cs)))
                     (equal (car cs) #\-))))
   :hints (("Goal"
            :use ((:instance rt-accepted-positive-starts-with-digit
                             (cs (cdr cs)))
                  rt-accepted-positive-starts-with-digit)
            :expand ((boymoo::digit-char-in-p cs)
                     (boymoo::digit-char-in-p (cdr cs)))
            :in-theory (disable boymoo::digits-value boymoo::positive-value
                                rt-accepted-positive-starts-with-digit)))))

(local
 (defthm rt-integer-prefix-makes-run-number-like
   (implies (boymoo::integer-value cs)
            (boymoo::number-like-p (append cs rest)))
   :hints (("Goal" :use rt-accepted-integer-has-number-start
            :in-theory (disable boymoo::integer-value boymoo::digit-char-in-p
                                boymoo::dots-p rt-accepted-integer-has-number-start)))))

(local
 (defthm rt-split-slash-recovers-run
   (let ((split (boymoo::split-slash run acc)))
     (implies (not (equal (cdr split) :none))
              (equal (append (car split) (cons #\/ (cdr split)))
                     (revappend acc run))))
   :hints (("Goal" :induct (boymoo::split-slash run acc)))))

(defthm rt-number-value-needs-number-like-run
  (implies (and (true-listp run) (boymoo::number-value run))
           (boymoo::number-like-p run))
  :hints (("Goal"
           :use ((:instance rt-integer-prefix-makes-run-number-like
                            (cs run) (rest nil))
                 (:instance rt-integer-prefix-makes-run-number-like
                            (cs (car (boymoo::split-slash run nil)))
                            (rest (cons #\/ (cdr (boymoo::split-slash run nil)))))
                 (:instance rt-split-slash-recovers-run (acc nil)))
           :in-theory (e/d (boymoo::number-value)
                           (boymoo::number-like-p boymoo::digits-value
                            boymoo::positive-value boymoo::integer-value
                            boymoo::split-slash rt-split-slash-recovers-run
                            rt-integer-prefix-makes-run-number-like))
           :do-not-induct t)))

(local
 (defthm rt-first-of-quoted-part
   (implies (not (and (consp name) (rt-all-plain-p name)))
            (equal (car (rt-part-text name)) #\|))
   :hints (("Goal" :in-theory (enable rt-part-text)))))

(local
 (defthm rt-plain-part-is-name
   (implies (and (consp name) (rt-all-plain-p name))
            (equal (rt-part-text name) name))
   :hints (("Goal" :in-theory (enable rt-part-text)))))

(local
 (defthm rt-plain-character-is-unquoted
   (implies (rt-plain-char-p c)
            (and (not (equal c #\|)) (not (equal c #\#))
                 (not (equal c #\"))))
   :hints (("Goal" :in-theory (enable rt-plain-char-p)))))

(local
 (defthm rt-lex-part-of-empty-name
   (equal (boymoo::lex-part (list* #\| #\| rest))
          (list* nil '(#\| #\|) rest))
   :hints (("Goal" :in-theory (enable boymoo::lex-part boymoo::lex-quoted)))))

(defthm rt-lex-atom-of-bare-part
  (implies (and (character-listp name)
                (bm-bare-name-p name)
                (not (rt-plain-char-p (car rest)))
                (not (equal (car rest) #\:)))
           (equal (boymoo::lex-atom
                   (append (rt-part-text name) rest) pkgs cur)
                  (boymoo::lex-bare (list* name (rt-part-text name) rest) pkgs cur)))
  :hints (("Goal" :cases ((and (consp name) (rt-all-plain-p name)))
           :in-theory (e/d (boymoo::lex-atom)
                           (bm-bare-name-p boymoo::lex-bare
                            boymoo::lex-symbol-rest boymoo::number-like-p
                            rt-all-plain-p rt-plain-char-p))
           :do-not-induct t)))
