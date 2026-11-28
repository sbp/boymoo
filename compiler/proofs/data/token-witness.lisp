(in-package "BOYMOO-PROOFS")

(include-book "token-spans")

(logic)
(set-verify-guards-eagerness 0)

; A missing delimiter has no candidate endpoint.
(defun data-ordinary-token-end-candidate (text start left closing)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (if closing nil start)
    (let ((byte (char text start)))
      (cond (closing
             (if (equal byte #\\)
                 (data-ordinary-token-end-candidate text (+ 2 start) (- left 2) closing)
               (data-ordinary-token-end-candidate text (1+ start) (1- left)
                                                  (if (equal byte closing) nil closing))))
            ((boymoo-compiler::delimiter byte) start)
            (t (data-ordinary-token-end-candidate text (1+ start) (1- left)
                                                  (if (member-equal byte '(#\| #\")) byte nil)))))))

(defun data-token-end-candidate (text start limit)
  (cond ((data-character-prefix-p text start limit)
         (and (< (+ start 2) limit) (+ start 3)))
        ((data-complex-prefix-p text start limit)
         (let ((end (boymoo-compiler::find-char text (+ start 3) (- limit (+ start 3)) #\))))
           (and end (1+ end))))
        (t (data-ordinary-token-end-candidate text start (- limit start) nil))))

(local
 (defthm reader-error-has-nil-as-its-logical-result
   (equal (boymoo-compiler::compiler-error message value) nil)))

(local
 (defthm ordinary-token-candidate-agrees-with-logical-scanner
   (equal (data-ordinary-token-end-candidate text start left closing)
          (boymoo-compiler::atom-end text start left closing))
   :hints (("Goal" :induct (data-ordinary-token-end-candidate text start left closing)
                   :in-theory (disable char)))))

(defthmd data-token-candidate-agrees-with-logical-scanner
  (equal (data-token-end-candidate text start limit) (boymoo-compiler::token-end text start limit))
  :hints (("Goal" :in-theory (disable char boymoo-compiler::find-char boymoo-compiler::atom-end))))
