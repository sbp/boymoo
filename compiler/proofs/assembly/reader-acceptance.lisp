(in-package "BOYMOO-PROOFS")

(include-book "../foundations/interfaces")

(logic)
(set-verify-guards-eagerness 0)

; The scanners return a success flag and the next input position.
; Rejection is an ordinary result of these functions.
(defun assembly-scan-whitespace (text at left comment)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (mv t at)
    (let ((byte (char text at)))
      (cond ((equal byte #\Newline) (assembly-scan-whitespace text (+ at 1) (1- left) nil))
            (comment
             (if (boymoo-compiler::printable-byte-p byte)
                 (assembly-scan-whitespace text (+ at 1) (1- left) t)
               (mv nil 0)))
            ((equal byte #\Space) (assembly-scan-whitespace text (+ at 1) (1- left) nil))
            ((equal byte #\;) (assembly-scan-whitespace text (+ at 1) (1- left) t))
            (t (mv t at))))))

(defun assembly-scan-atom (text at left closing)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (if closing (mv nil 0) (mv t at))
    (let ((byte (char text at)))
      (cond (closing
             (if (equal byte #\\)
                 (assembly-scan-atom text (+ at 2) (- left 2) closing)
               (assembly-scan-atom text (+ at 1) (1- left)
                                   (if (equal byte closing) nil closing))))
            ((boymoo-compiler::delimiter byte) (mv t at))
            ((member-equal byte '(#\| #\"))
             (assembly-scan-atom text (+ at 1) (1- left) byte))
            (t (assembly-scan-atom text (+ at 1) (1- left) nil))))))

(defun assembly-scan-token (text at end)
  (cond ((and (< (+ at 1) end)
              (equal (char text at) #\#)
              (equal (char text (+ at 1)) #\\))
         (if (< (+ at 2) end) (mv t (+ at 3)) (mv nil 0)))
        ((and (< (+ at 2) end)
              (equal (char text at) #\#)
              (equal (char text (+ at 1)) #\C)
              (equal (char text (+ at 2)) #\())
         (let ((close (boymoo-compiler::find-char text (+ at 3) (- end (+ at 3)) #\))))
           (if close (mv t (+ close 1)) (mv nil 0))))
        (t (assembly-scan-atom text at (- end at) nil))))

(defun assembly-checked-decode-characters (text at left delimiter chars)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (mv t (coerce (boymoo-compiler::reverse-onto chars nil) 'string))
    (let ((byte (char text at)))
      (cond ((equal byte delimiter) (mv nil nil))
            ((not (equal byte #\\))
             (assembly-checked-decode-characters text (+ at 1) (1- left) delimiter (cons byte chars)))
            ((< left 2) (mv nil nil))
            (t (let ((next (char text (+ at 1))))
                 (if (or (equal next delimiter) (equal next #\\))
                     (assembly-checked-decode-characters text (+ at 2) (- left 2) delimiter
                                                         (cons next chars))
                   (mv nil nil))))))))

(defun assembly-checked-decode-part (text at end)
  (let ((delimiter (char text at)))
    (if (member-equal delimiter '(#\| #\"))
        (let* ((start (+ at 1))
               (last (- end 1))
               (count (- last start)))
          (cond ((or (< count 0) (not (equal (char text last) delimiter))) (mv nil nil))
                ((boymoo-compiler::find-char text start count #\\)
                 (assembly-checked-decode-characters text start count delimiter nil))
                ((boymoo-compiler::find-char text start count delimiter) (mv nil nil))
                (t (mv t (subseq text start last)))))
      (mv t (subseq text at end)))))

; An in-package statement names a visible package declared before it.
(defun assembly-checked-read-in-package (form forms startup-packages)
  (let* ((text (cadr form))
         (package-statement (and (stringp text) (not (cddr form)) (equal (char text 0) #\")
                                 (or (boymoo-compiler::read-visible-package text forms)
                                     (boymoo-compiler::read-visible-package text startup-packages)))))
    (if package-statement
        (mv-let (ok name)
          (assembly-checked-decode-part text 0 (length text))
          (if ok
              (mv t (list (boymoo-compiler::package-prefix name)
                          (boymoo-compiler::read-import-table (caddr package-statement) nil)))
            (mv nil nil)))
      (mv nil nil))))

(defun assembly-readable-package-switch-p (form forms terms)
  (mv-let (ok package)
    (assembly-checked-read-in-package form forms (cddddr terms))
    (declare (ignore package))
    ok))

(defun assembly-reader-separator-p (text at end in-list)
  (if (< at end)
      (let ((byte (char text at)))
        (or (boymoo-compiler::whitespace-start-p byte)
            (and in-list (equal byte #\)))))
    (not in-list)))

; A bare symbol is accepted only with a current package, and a run of
; plain characters only when it is a number or may be a bare symbol.
(defun assembly-checked-read-atom (text at next terms)
  (let ((byte (char text at))
        (atom (subseq text at next)))
    (cond ((or (equal byte #\") (equal byte #\#) (equal atom ".")
               (boymoo-compiler::symbol-separator atom))
           (mv t atom))
          ((equal byte #\|)
           (if (and (equal (boymoo-compiler::bar-end text (+ at 1) (- next (+ at 1)))
                           (- next 1))
                    (car terms))
               (mv t (boymoo-compiler::read-bare-symbol atom terms))
             (mv nil nil)))
          ((boymoo-compiler::plain-symbol-part-p text at (- next at))
           (cond ((boymoo-compiler::number-text-p text at next) (mv t atom))
                 ((and (not (boymoo-compiler::number-like-text-p text at next)) (car terms))
                  (mv t (boymoo-compiler::read-bare-symbol atom terms)))
                 (t (mv nil nil))))
          (t (mv nil nil)))))

(defun assembly-checked-read-token (text at next frames terms)
  (let ((event (boymoo-compiler::read-event-head-p frames)))
    (mv-let (ok item)
      (if event
          (mv t (boymoo-compiler::read-event-head text at next terms))
        (assembly-checked-read-atom text at next terms))
      (if (and ok
               (not (boymoo-compiler::read-hidden-symbol-p
                     (if event (subseq text at next) item) (caddr terms))))
          (mv t item)
        (mv nil nil)))))

(defun assembly-checked-read-forms (text at end frames forms terms fuel)
  (declare (xargs :measure (nfix fuel)
                  :hints (("Goal" :in-theory (disable assembly-checked-read-token assembly-scan-token
                                                      assembly-reader-separator-p
                                                      assembly-scan-whitespace
                                                      assembly-readable-package-switch-p
                                                      boymoo-compiler::read-item
                                                      boymoo-compiler::read-list-role
                                                      boymoo-compiler::read-push
                                                      boymoo-compiler::read-in-package-p
                                                      boymoo-compiler::read-next-terms
                                                      boymoo-compiler::read-passive-event-p)))))
  (cond ((<= end at) (if (consp frames) (mv nil nil) (mv t forms)))
        ((zp fuel) (mv nil nil))
        (t
         (let ((byte (char text at)))
           (cond
            ((boymoo-compiler::whitespace-start-p byte)
             (mv-let (ok next)
               (assembly-scan-whitespace text at (- end at) nil)
               (if (and ok
                        (or (not (consp frames))
                            (and (consp (cdar frames)) (< next end)
                                 (not (equal (char text next) #\))))))
                   (assembly-checked-read-forms text next end frames forms terms (1- fuel))
                 (mv nil nil))))
            ((equal byte #\()
             (assembly-checked-read-forms
              text (+ at 1) end
              (cons (list (boymoo-compiler::read-list-role frames terms)) frames)
              forms terms (1- fuel)))
            ((equal byte #\))
             (let ((in-list (consp (cdr frames)))
                   (next (+ at 1)))
               (if (and (consp (cdar frames)) (assembly-reader-separator-p text next end in-list))
                   (let ((item (boymoo-compiler::read-item (car frames))))
                     (if in-list
                         (assembly-checked-read-forms
                          text next end (boymoo-compiler::read-push item (cdr frames))
                          forms terms (1- fuel))
                       (if (and (boymoo-compiler::read-in-package-p item terms)
                                (not (assembly-readable-package-switch-p item forms terms)))
                           (mv nil nil)
                         (assembly-checked-read-forms
                          text next end nil
                          (if (boymoo-compiler::read-passive-event-p item terms)
                              forms (cons item forms))
                          (boymoo-compiler::read-next-terms item forms terms) (1- fuel)))))
                 (mv nil nil))))
            ((consp frames)
             (mv-let (ok next)
               (assembly-scan-token text at end)
               (if (and ok (assembly-reader-separator-p text next end t))
                   (mv-let (ok item)
                     (assembly-checked-read-token text at next frames terms)
                     (if ok
                         (assembly-checked-read-forms
                          text next end (boymoo-compiler::read-push item frames)
                          forms terms (1- fuel))
                       (mv nil nil)))
                 (mv nil nil))))
            (t (mv nil nil)))))))

; The pass over the forms read that keeps the executable events, as
; BOYMOO-COMPILER::READ-EXECUTABLE-EVENTS does, with rejection as an
; ordinary result: a reclassification of a function that is not an
; initial-world upgrade, or a mutual recursion with a member that calls
; none of its functions where ACL2's bogus mutual recursion is not allowed.
(defun assembly-checked-executable-events (forms permissive upgrades acc)
  (if (atom forms)
      (mv t acc)
    (let* ((form (car forms)) (head (car form)) (definitions (cddr form)))
      (cond ((equal head "set-bogus-mutual-recursion-ok")
             (assembly-checked-executable-events
              (cdr forms) (not (equal (cadr form) boymoo-compiler::*nil-name*)) upgrades acc))
            ((equal head "verify-termination")
             (if (assoc-equal (cdr form) upgrades)
                 (assembly-checked-executable-events (cdr forms) permissive upgrades acc)
               (mv nil nil)))
            ((equal head "fieldless-stobj")
             (assembly-checked-executable-events
              (cdr forms) permissive upgrades (cons (cons "define" (cdr form)) acc)))
            ((and (equal head "define") (consp (cdr definitions)) (not permissive)
                  (not (boymoo-compiler::read-clique-callers-p definitions
                                                               (strip-cars definitions))))
             (mv nil nil))
            (t (assembly-checked-executable-events (cdr forms) permissive upgrades
                                                   (cons form acc)))))))

(defun assembly-checked-read-program (text)
  (let ((size (length text)))
    (if (stringp text)
        (mv-let (ok forms)
          (assembly-checked-read-forms text 0 size nil nil t size)
          (if ok
              (assembly-checked-executable-events (boymoo-compiler::reverse-onto forms nil)
                                                  nil nil nil)
            (mv nil nil)))
      (mv nil nil))))

(local (in-theory (disable char length subseq boymoo-compiler::find-char
                           boymoo-compiler::delimiter boymoo-compiler::printable-byte-p
                           boymoo-compiler::read-push boymoo-compiler::read-list-role
                           boymoo-compiler::read-item boymoo-compiler::read-in-package-p
                           boymoo-compiler::read-visible-package boymoo-compiler::package-prefix
                           boymoo-compiler::read-import-table boymoo-compiler::bar-end
                           boymoo-compiler::read-bare-symbol boymoo-compiler::read-next-terms
                           boymoo-compiler::symbol-separator boymoo-compiler::number-text-p
                           boymoo-compiler::number-like-text-p
                           boymoo-compiler::plain-symbol-part-p
                           boymoo-compiler::reverse-onto
                           (:executable-counterpart boymoo-compiler::compiler-error))))

(defthm assembly-accepted-whitespace-scan-agrees
  (mv-let (ok next)
    (assembly-scan-whitespace text at left comment)
    (implies ok
             (equal (boymoo-compiler::whitespace-end text at left comment) next)))
  :hints (("Goal" :induct (assembly-scan-whitespace text at left comment))))

(local (in-theory (disable assembly-scan-whitespace boymoo-compiler::whitespace-end)))

(defthm assembly-accepted-decoding-agrees
  (mv-let (ok decoded)
    (assembly-checked-decode-characters text at left delimiter chars)
    (implies ok
             (equal (boymoo-compiler::decode-characters text at left delimiter chars) decoded)))
  :hints (("Goal" :induct (assembly-checked-decode-characters text at left delimiter chars))))

(local (in-theory (disable assembly-checked-decode-characters boymoo-compiler::decode-characters)))

(defthm assembly-accepted-delimited-text-agrees
  (mv-let (ok decoded)
    (assembly-checked-decode-part text at end)
    (implies ok
             (equal (boymoo-compiler::decode-part text at end) decoded))))

(local (in-theory (disable assembly-checked-decode-part boymoo-compiler::decode-part)))

(defthm assembly-accepted-in-package-agrees
  (mv-let (ok state)
    (assembly-checked-read-in-package form forms startup-packages)
    (implies ok
             (equal (boymoo-compiler::read-in-package form forms startup-packages) state))))

(local (in-theory (disable assembly-checked-read-in-package boymoo-compiler::read-in-package)))

(defthm assembly-accepted-atom-scan-agrees
  (mv-let (ok next)
    (assembly-scan-atom text at left closing)
    (implies ok
             (equal (boymoo-compiler::atom-end text at left closing) next)))
  :hints (("Goal" :induct (assembly-scan-atom text at left closing))))

(local (in-theory (disable assembly-scan-atom boymoo-compiler::atom-end)))

(defthm assembly-accepted-token-scan-agrees
  (mv-let (ok next)
    (assembly-scan-token text at end)
    (implies ok
             (equal (boymoo-compiler::token-end text at end) next))))

(local (in-theory (disable assembly-scan-token boymoo-compiler::token-end)))

(defthm assembly-accepted-reader-separator-agrees
  (implies (assembly-reader-separator-p text at end in-list)
           (equal (boymoo-compiler::read-after text at end in-list) at)))

(defthm assembly-accepted-token-text-agrees
  (mv-let (ok item)
    (assembly-checked-read-token text at next frames terms)
    (implies ok
             (equal (boymoo-compiler::read-token text at next frames terms) item)))
  :hints (("Goal" :in-theory (disable boymoo-compiler::read-event-head
                                      boymoo-compiler::read-event-head-p
                                      boymoo-compiler::read-hidden-symbol-p))))

(local (in-theory (disable assembly-reader-separator-p boymoo-compiler::read-after
                           assembly-checked-read-token boymoo-compiler::read-token)))

(defthm assembly-accepted-form-reader-agrees
  (mv-let (ok result)
    (assembly-checked-read-forms text at end frames forms terms fuel)
    (implies ok
             (equal (boymoo-compiler::read-forms text at end frames forms terms fuel) result)))
  :hints (("Goal" :induct (assembly-checked-read-forms text at end frames forms terms fuel))))

(defthm assembly-accepted-executable-events-agree
  (mv-let (ok result)
    (assembly-checked-executable-events forms permissive upgrades acc)
    (implies ok
             (equal (boymoo-compiler::read-executable-events forms permissive upgrades acc)
                    result)))
  :hints (("Goal" :induct (assembly-checked-executable-events forms permissive upgrades acc))))

(local (in-theory (disable assembly-checked-read-forms boymoo-compiler::read-forms
                           assembly-checked-executable-events
                           boymoo-compiler::read-executable-events)))

(defthm assembly-accepted-program-reader-agrees
  (mv-let (ok forms)
    (assembly-checked-read-program text)
    (implies ok
             (equal (boymoo-compiler::read-program text) forms))))
