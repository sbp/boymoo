; A single atom, with the rest of the form left for the caller.

(in-package "ACL2")

(include-book "round-trip-numbers")
(include-book "round-trip-symbols")

; The text of each kind of atom, in the order in which it is read.
(defund rt-atom-text (x)
  (cond ((rationalp x) (rt-rational-text x))
        ((complex-rationalp x)
         (list* #\# #\C #\(
                (append (rt-rational-text (realpart x))
                        (cons #\Space (append (rt-rational-text (imagpart x))
                                               '(#\)))))))
        ((characterp x)
         (list #\# #\\ x))
        ((stringp x)
         (cons #\" (append (rt-escaped-text (coerce x 'list) #\") '(#\"))))
        (t (rt-symbol-text (symbol-package-name x) (symbol-name x)))))

(defthm rt-print-atom
  (implies (and (rt-format-datum-p x) (not (consp x)))
           (equal (bm-obj x acc) (revappend (rt-atom-text x) acc)))
  :hints (("Goal" :in-theory (e/d (rt-atom-text) (rt-escaped-text))
           :expand ((bm-obj x acc)))))

(defthm rt-atom-text-characters
  (character-listp (rt-atom-text x))
  :hints (("Goal" :in-theory (e/d (rt-atom-text) (rt-escaped-text)))))

; In canonical text an atom is followed by a space or by the closing
; parenthesis of a list or a form. Either ends a run of plain characters,
; and either may follow a character.
(defund rt-atom-boundary-p (rest)
  (and (consp rest)
       (or (equal (car rest) #\Space) (equal (car rest) #\)))))

(local
 (defthm rt-lex-atom-of-rational-text
   (implies (and (rationalp x) (rt-atom-boundary-p rest))
            (equal (boymoo::lex-atom (append (rt-atom-text x) rest) pkgs cur)
                   (cons x rest)))
   :hints (("Goal"
            :use ((:instance rt-rational-text-first-plain (r x)))
            :in-theory (e/d (rt-atom-boundary-p rt-atom-text)
                             (rt-rational-text-first-plain rt-plain-char-p))))))

(local
 (defthm rt-lex-atom-of-complex-text
   (implies (complex-rationalp x)
            (equal (boymoo::lex-atom (append (rt-atom-text x) rest) pkgs cur)
                   (cons x rest)))
   :hints (("Goal" :in-theory (e/d (rt-atom-text)
                                    (rt-plain-char-p))))))

; The opening character fixes the scan for quoted strings and characters.
(local
 (defthm rt-lex-atom-of-character-text
   (implies (and (characterp x) (rt-atom-boundary-p rest))
            (equal (boymoo::lex-atom (append (rt-atom-text x) rest) pkgs cur)
                   (cons x rest)))
   :hints (("Goal" :in-theory (enable rt-atom-text rt-atom-boundary-p)))))

(local
 (defthm rt-lex-atom-of-string-text
   (implies (stringp x)
            (equal (boymoo::lex-atom (append (rt-atom-text x) rest) pkgs cur)
                   (cons x rest)))
   :hints (("Goal" :in-theory (e/d (rt-atom-text) (rt-escaped-text))))))

(local (in-theory (disable boymoo::lex-atom boymoo::lex-sharp)))

(local
 (defthm rt-lex-atom-of-native-symbol-text
   (implies (and (symbolp x) (rt-atom-boundary-p rest)
                 (rt-written-symbols-pass-index-p x pkgs))
            (equal (boymoo::lex-atom (append (rt-atom-text x) rest) pkgs cur)
                   (cons (rt-reader-symbol (symbol-package-name x) (symbol-name x))
                         rest)))
   :hints (("Goal" :in-theory (e/d (rt-atom-text rt-atom-boundary-p)
                                    (rt-plain-char-p))))))

(defthm rt-lex-atom-of-text
  (implies (and (rt-format-datum-p x) (not (consp x))
                (rt-written-symbols-pass-index-p x pkgs)
                (rt-atom-boundary-p rest))
           (equal (boymoo::lex-atom (append (rt-atom-text x) rest) pkgs cur)
                  (cons (rt-datum-form x) rest)))
  :hints (("Goal" :in-theory (disable rt-written-symbols-pass-index-p)
           :expand ((rt-datum-form x) (rt-format-datum-p x)))))

; A dot alone cannot begin any atom: it is a run made only of dots. It is
; the punctuation for the final cdr of a list.
(defthm rt-lone-dot-is-not-an-atom
  (implies (boymoo::lone-dot-p cs)
           (equal (boymoo::lex-atom cs pkgs cur) nil))
  :hints (("Goal" :expand ((boymoo::lex-atom cs pkgs cur)
                            (boymoo::lex-plain cs nil)
                            (boymoo::lex-plain (cdr cs) '(#\.)))
           :in-theory (e/d (boymoo::lone-dot-p)
                           (boymoo::lex-plain boymoo::lex-symbol-rest
                            boymoo::lex-bare boymoo::lex-part boymoo::lex-sharp
                            boymoo::lex-quoted rt-plain-char-p))
           :do-not-induct t)))

(defthm rt-lex-atom-refuses-open-parenthesis
  (implies (or (not (consp cs)) (equal (car cs) #\())
           (equal (boymoo::lex-atom cs pkgs cur) nil))
  :hints (("Goal" :in-theory (enable boymoo::lex-atom rt-plain-char-p))))

(in-theory (disable boymoo::lex-atom boymoo::lex-sharp))
