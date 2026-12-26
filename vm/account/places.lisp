; Run the definitions of the books on one collection of the real collector.
; The input has one line of numbers for each of these: the bottom of the
; heap, FREE, THRESHOLD and QUOTA; the roots; the packed pairs; the wide pairs;
; the number of objects and of slots; each object, newest first, by its
; identity, charge and references; and each slot, last visit first, by its
; address and target. Any number of collections can follow one another. The
; output has a line for each: T or F for the registers before the collection
; and for the distinctness of the slots, then FREE and the charge after it,
; and the word that each slot holds.
(in-package "ACL2")
(program)

(defun kp-lines (s i n acc)
  (if (zp n) (cons (reverse acc) i)
    (let ((line (km-line s i i nil)))
      (kp-lines s (cdr line) (- n 1) (cons (km-numbers (car line)) acc)))))

(defun kp-slots (lines)
  (if (endp lines) nil
    (cons (cons (caar lines) (cadar lines)) (kp-slots (cdr lines)))))

(defun kp-words (words acc)
  (if (endp words) acc
    (kp-words (cdr words) (cons " " (cons (km-decimal (car words)) acc)))))

; The diagnostic gives the address of each slot once.
(defun kp-distinct (a seen)
  (if (endp a) t
    (and (not (kh-in (caar a) seen))
         (kp-distinct (cdr a) (cons (caar a) seen)))))

; This is KAK-RISE with the result for the older objects computed once.
; Every object here lies below 2^32. The wide pairs have an immediate
; integer that cannot fit a half, so every survivor keeps its width.
(defun kp-rise (ps h ms)
  (if (endp h) (cons 0 nil)
    (let ((rest (kp-rise ps (cdr h) ms))
          (s (kak-size ps (cdr h))))
      (if (kh-in s ms)
          (cons (+ (car rest) (kal-units ps (car h)))
                (kak-enter (kah-times s 64) (car rest) (cdr rest)))
        rest))))

; Apply KAK-SETTLE with the same marks and goals for all the slots.
(defun kp-views (a ps h base ms goals acc)
  (if (endp a) (reverse acc)
    (let* ((key (cdar a))
           (new (kak-new (kak-place key ps h) goals ms))
           (value (kad-native ps key (+ base (* 8 new)))))
      (kp-views (cdr a) ps h base ms goals (cons value acc)))))

(defun kp-flag (x) (if x "T " "F "))

(defun kp-one (base z r ps h a)
  (let* ((after (kaq-collect base ps h r))
         (ms (kak-pass ps ps h (kak-mark r ps h nil)))
         (goals (cdr (kp-rise ps h ms))))
    (list* (kp-flag (equal z (kaq-start base ps (cons h (kaq-quota z)))))
           (kp-flag (kp-distinct a nil))
           (reverse (kp-words (cons (kaq-free after)
                                    (cons (kaq-used after)
                                          (kp-views a ps h base ms goals nil)))
                              nil)))))

(defun kp-all (s i acc)
  (if (>= i (length s)) (reverse acc)
    (let* ((head (kp-lines s i 5 nil))
           (registers (first (car head)))
           (sizes (fifth (car head)))
           (heap (kp-lines s (cdr head) (first sizes) nil))
           (slots (kp-lines s (cdr heap) (second sizes) nil))
           (h (car heap)))
      (kp-all s (cdr slots)
              (cons (kp-one (first registers)
                            (kaq-state (second registers) (third registers) (fourth registers) h)
                            (second (car head))
                            (cons (third (car head)) (fourth (car head)))
                            h (kp-slots (car slots)))
                    acc)))))

(defun kp-join (lines acc)
  (if (endp lines) (reverse acc)
    (kp-join (cdr lines) (cons (coerce '(#\Newline) 'string) (append (reverse (car lines)) acc)))))

(defun kp-main (s)
  (string-append-lst (kp-join (kp-all s 0 nil) nil)))
