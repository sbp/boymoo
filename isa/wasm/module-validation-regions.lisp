(in-package "BOYMOO-ISA")

(include-book "module-validate")

; This validates a single instruction region from its initial stack to
; its required result types. A structured instruction validates each inner
; region from its parameters and resumes the outer region with its results.
(defun wasm-validation-region-p (code stack labels context locals results region-results)
  (declare (xargs :measure (acl2-count code)
                  :hints (("Goal"
                           :in-theory (disable wasm-validation-instruction
                                               wasm-validation-effect
                                               wasm-validation-results-p
                                               wasm-block-signature
                                               wasm-validation-pop)))))
  (if (endp code)
      (wasm-validation-results-p region-results stack)
    (let* ((instruction (car code))
           (mnemonic (car instruction))
           (rest (cdr code)))
      (if (member-eq mnemonic '(:block :loop :if))
          (let* ((ifp (eq mnemonic :if))
                 (signature (wasm-block-signature (cadr instruction) (car context)))
                 (parameters (car signature))
                 (block-results (cadr signature))
                 (after-condition (if ifp (wasm-validation-pop :i32 stack) stack))
                 (outer-stack (wasm-validation-effect parameters nil after-condition))
                 (inner-stack (revappend parameters nil))
                 (branch-types (if (eq mnemonic :loop) parameters block-results))
                 (inner-labels (cons (list branch-types) labels)))
            (and signature
                 (consp (cddr instruction))
                 (or (not ifp) (consp (cdddr instruction)))
                 (not (eq outer-stack :invalid))
                 (wasm-validation-region-p (caddr instruction) inner-stack inner-labels
                                           context locals results block-results)
                 (or (not ifp)
                     (wasm-validation-region-p (cadddr instruction) inner-stack inner-labels
                                               context locals results block-results))
                 (wasm-validation-region-p rest (revappend block-results outer-stack) labels
                                           context locals results region-results)))
        (let ((next-stack
               (wasm-validation-instruction instruction stack labels context locals results)))
          (and (not (eq next-stack :invalid))
               (wasm-validation-region-p rest next-stack labels context locals results
                                         region-results)))))))

; This gives the expected result types at the end of the current region.
(defun wasm-validation-region-results (frames results)
  (if (consp frames) (caddar frames) results))

; This validates every saved continuation and pending else arm of the
; explicit validation stack. The earlier inner region supplies the result
; types saved with each continuation.
(defun wasm-validation-suspended-p (frames labels context locals results)
  (if (endp frames)
      t
    (let* ((frame (car frames))
           (region-results (caddr frame))
           (pending-else (cadddr frame))
           (outer-labels (cdr labels))
           (outer-results (wasm-validation-region-results (cdr frames) results)))
      (and (or (not pending-else)
               (wasm-validation-region-p (car pending-else) (cdr pending-else) labels
                                         context locals results region-results))
           (wasm-validation-region-p (car frame) (revappend region-results (cadr frame))
                                     outer-labels context locals results outer-results)
           (wasm-validation-suspended-p (cdr frames) outer-labels context locals results)))))

; The explicit validation stack checks the same regions as the separate
; instruction region and continuation predicates.
(defthmd wasm-validation-body-by-regions
  (equal (wasm-validation-body-p code stack labels frames context locals results)
         (and (wasm-validation-region-p code stack labels context locals results
                                        (wasm-validation-region-results frames results))
              (wasm-validation-suspended-p frames labels context locals results)))
  :hints (("Goal"
           :induct (wasm-validation-body-p code stack labels frames context locals results)
           :in-theory (disable wasm-validation-instruction wasm-validation-effect
                               wasm-validation-results-p wasm-block-signature
                               wasm-validation-pop))))
