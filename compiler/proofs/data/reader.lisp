(in-package "BOYMOO-PROOFS")

(include-book "arithmetic")

(logic)
(set-verify-guards-eagerness 0)

(defun data-decimal-digits-p (text start count)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      t
    (let ((code (char-code (char text start))))
      (and (<= 48 code) (<= code 57)
           (data-decimal-digits-p text (1+ start) (1- count))))))

; The first digit contributes its place value independently of the
; accumulator maintained by the compiler's scanner.
(defun data-decimal-place-value (text start count)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      0
    (+ (* (- (char-code (char text start)) 48) (expt 10 (1- count)))
       (data-decimal-place-value text (1+ start) (1- count)))))

(local
 (defthm decimal-expt-step
   (implies (posp n) (equal (expt 10 n) (* 10 (expt 10 (1- n)))))
   :rule-classes nil
   :hints (("Goal" :expand ((expt 10 n))))))

(local
 (defthm decimal-negative-constant-product
   (equal (- (* -48 x)) (* 48 x))
   :hints (("Goal" :use ((:instance data-product-of-minus (a x) (b 48)))
                   :in-theory (disable data-product-of-minus)))))

(defthmd data-decimal-value-by-place
  (implies (and (integerp accumulator) (data-decimal-digits-p text start count))
           (equal (boymoo-compiler::decimal-value text start count accumulator)
                  (- (* (expt 10 (nfix count)) accumulator)
                     (data-decimal-place-value text start count))))
  :hints (("Goal" :induct (boymoo-compiler::decimal-value text start count accumulator)
                  :in-theory (disable char expt))
          ("Subgoal *1/3" :use ((:instance decimal-expt-step (n count))
                                (:instance data-swap-front-factors
                                           (a accumulator) (b 10) (c (expt 10 (1- count))))))))

(defun data-integer-text-p (text start end)
  (let* ((negative (and (< start end) (equal (char text start) #\-)))
         (digit-start (if negative (1+ start) start))
         (count (- end digit-start)))
    (and (stringp text) (natp start) (natp end) (<= end (length text))
         (posp count)
         (or (not (equal (char text digit-start) #\0))
             (and (not negative) (equal count 1)))
         (data-decimal-digits-p text digit-start count))))

(defun data-text-integer (text start end)
  (if (equal (char text start) #\-)
      (- (data-decimal-place-value text (1+ start) (- end (1+ start))))
    (data-decimal-place-value text start (- end start))))

(defthmd data-read-canonical-integer
  (implies (data-integer-text-p text start end)
           (equal (boymoo-compiler::data-integer-value text start end)
                  (data-text-integer text start end)))
  :hints (("Goal" :in-theory (e/d (data-decimal-value-by-place)
                                 (boymoo-compiler::decimal-value data-decimal-place-value
                                  data-decimal-digits-p char)))))

(defthmd data-serialized-immediate-integer
  (implies (proof-immediate-integer-p integer)
           (and (equal (proof-constant-word
                        (mv-nth 0 (boymoo-compiler::data-write-integer integer text-length block)))
                       (proof-integer-word integer))
                (equal (mv-nth 1 (boymoo-compiler::data-write-integer integer text-length block))
                       block)))
  :hints (("Goal" :in-theory (disable proof-integer-word))))

; A character is written #\ and its one byte, whatever that byte is.
(defun data-character-text-p (text byte)
  (and (characterp byte) (stringp text) (equal (length text) 3)
       (equal (char text 0) #\#) (equal (char text 1) #\\)
       (equal (char text 2) byte)))

(defthmd data-read-canonical-character
  (implies (data-character-text-p text byte)
           (equal (char-code (char text 2)) (char-code byte))))

; Between delimiters, the delimiter and the backslash are written after a
; backslash, and every other character as its own byte.
(defun data-character-printed-literally-p (byte delimiter)
  (and (not (equal byte delimiter))
       (not (equal byte #\\))))

(defun data-escaped-spelling-p (characters text start count delimiter)
  (if (atom characters)
      (and (null characters) (equal count 0))
    (let ((byte (car characters)))
      (and (characterp byte)
           (if (data-character-printed-literally-p byte delimiter)
               (and (posp count) (equal (char text start) byte)
                    (data-escaped-spelling-p (cdr characters) text (1+ start) (1- count) delimiter))
             (and (integerp count) (<= 2 count)
                  (equal (char text start) #\\)
                  (equal (char text (1+ start)) byte)
                  (data-escaped-spelling-p (cdr characters) text (+ 2 start) (- count 2)
                                          delimiter)))))))

(local
 (defun data-decode-spelling-induction (characters start count delimiter acc)
   (if (atom characters)
       (list start count delimiter acc)
     (let ((size (if (data-character-printed-literally-p (car characters) delimiter) 1 2)))
       (data-decode-spelling-induction (cdr characters) (+ size start) (- count size)
                                       delimiter (cons (car characters) acc))))))

(defthmd data-decode-canonical-escaped-characters
  (implies (and (member-equal delimiter '(#\" #\|))
                (data-escaped-spelling-p characters text start count delimiter))
           (equal (boymoo-compiler::decode-characters text start count delimiter acc)
                  (coerce (boymoo-compiler::reverse-onto acc characters) 'string)))
  :hints (("Goal" :induct (data-decode-spelling-induction characters start count delimiter acc)
                  :in-theory (disable char))))
