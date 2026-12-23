; One input byte per object selects the frames retaining that object.
; The low bit denotes the active frame. The next three bits denote
; suspended frames. Two final bytes give the predicted live charge.
(in-package "ACL2")
(program)

(defun kz-select (s i shift xs)
  (if (endp xs) nil
    (let ((tail (kz-select s (1+ i) shift (cdr xs)))
          (mask (ash (char-code (char s i)) shift)))
      (if (equal mask (ash (ash mask -1) 1)) tail (cons (car xs) tail)))))

(defun kz-test-row (s i n xs heap)
  (let* ((regs (kz-select s i 0 xs))
         (stack (list (list (kz-select s i -1 xs))
                      (list (kz-select s i -2 xs))
                      (list (kz-select s i -3 xs))))
         (expected (+ (char-code (char s (+ i n))) (ash (char-code (char s (+ 1 i n))) 8)))
         (q (kz-stack-roots stack (kz-roots regs nil)))
         (r (kz-stack-keys stack (kz-keys regs nil))))
    (and (kz-valid-frame heap regs) (kz-valid-stack heap stack)
         (equal q (kd-stack-roots stack (kd-roots regs nil)))
         (equal expected (kh-charge heap (kh-mark heap r)))
         (equal (cons expected nil) (kz-travel (kz-units heap nil) heap q 0))
         (equal expected (kd-collect regs stack)))))

(defun kz-test-rows (s i n xs heap)
  (if (equal i (length s)) "ok"
    (if (kz-test-row s i n xs heap)
        (kz-test-rows s (+ 2 i n) n xs heap)
      (km-decimal i))))

(defun kz-addresses (xs)
  (if (endp xs) nil
    (cons (kd-id (car xs)) (kz-addresses (cdr xs)))))

(defun kz-check (s xs addresses heap)
  (cond ((not (and (kh-ordered heap) (kz-links heap))) "Invalid reference graph")
        ((not (equal (kz-addresses xs) addresses)) "Incorrect object identities")
        (t (kz-test-rows s 0 (length xs) xs heap))))
