; Each block contains four 11-byte keys and eleven independent
; branch decisions. A zero byte selects the left child.
(in-package "ACL2")
(program)

(defun ki-levels (s i n keys)
  (if (zp n) nil
    (cons (if (equal (char-code (char s i)) 0) keys nil)
          (ki-levels s (1+ i) (1- n) keys))))

(defun ki-path (s i a b c d)
  (ki-levels s (+ i 44) 11 (list (cons a t) (cons b t) (cons c t) (cons d t))))

; Read back every entry after all insertions. The first key shadows an
; earlier value. The fourth key is absent but takes the same path.
(defun ki-verify (s i tree model)
  (if (>= i (length s)) "ok"
    (let* ((a (subseq s i (+ i 11))) (b (subseq s (+ i 11) (+ i 22)))
           (c (subseq s (+ i 22) (+ i 33))) (d (subseq s (+ i 33) (+ i 44)))
           (path (ki-path s i a b c d)))
      (if (and (equal (kc-get a tree) i) (equal (ki-get path a model) i)
               (equal (kc-get b tree) (cons a b)) (equal (ki-get path b model) (cons a b))
               (equal (kc-get c tree) -1) (equal (ki-get path c model) -1)
               (not (kc-get d tree)) (not (ki-get path d model)))
          (ki-verify s (+ i 55) tree model)
        "lookup failed"))))

(defun ki-fill (s i tree model)
  (if (>= i (length s))
      (if (equal tree model) (ki-verify s 0 tree model) "trees differ")
    (let* ((a (subseq s i (+ i 11))) (b (subseq s (+ i 11) (+ i 22)))
           (c (subseq s (+ i 22) (+ i 33))) (d (subseq s (+ i 33) (+ i 44)))
           (path (ki-path s i a b c d))
           (x (kc-put a t tree))
           (y (kc-put b (cons a b) x))
           (z (kc-put c -1 y))
           (u (ki-put path a t model))
           (v (ki-put path b (cons a b) u))
           (w (ki-put path c -1 v)))
      (ki-fill s (+ i 55) (kc-put a i z) (ki-put path a i w)))))

(defun ki-main (s)
  (ki-fill s 0 nil nil))
