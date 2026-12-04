(in-package "BOYMOO-PROOFS")

(include-book "token-witness")
(include-book "reader-spans")

(logic)
(set-verify-guards-eagerness 0)

; Candidates come from the current byte and lexical endpoints. The
; reader-event relation checks each candidate before it is used.
(defun data-reader-event-candidate (text position limit)
  (let ((byte (char text position)))
    (cond ((member-equal byte '(#\Space #\Newline #\;))
           (list :whitespace (boymoo-compiler::whitespace-end text position (- limit position) nil)))
          ((equal byte #\() '(:open))
          ((equal byte #\)) '(:close))
          (t (list :atom (data-token-end-candidate text position limit))))))

(defun data-infer-reader-events (text position limit frames forms terms fuel)
  (declare (xargs :measure (nfix fuel)))
  (cond ((equal position limit) (mv (not (consp frames)) nil forms))
        ((or (<= limit position) (zp fuel)) (mv nil nil forms))
        (t (let ((event (data-reader-event-candidate text position limit)))
             (mv-let (ok next new-frames new-forms new-terms)
               (data-reader-event event text position limit frames forms terms)
               (if ok
                   (mv-let (ok rest result) (data-infer-reader-events
                                             text next limit new-frames new-forms new-terms (1- fuel))
                     (mv ok (cons event rest) result))
                 (mv nil nil forms)))))))

(local
 (in-theory (disable char boymoo-compiler::read-push boymoo-compiler::read-list-role
                     boymoo-compiler::read-item boymoo-compiler::read-token
                     boymoo-compiler::read-in-package boymoo-compiler::read-in-package-p
                     boymoo-compiler::whitespace-end
                     subseq data-token-end-candidate data-token-span-p data-whitespace-span-p)))

(local
 (defthm inferred-events-pass-the-reader-relation
   (mv-let (ok events result) (data-infer-reader-events text position limit frames forms terms fuel)
     (implies ok (equal (mv-list 2 (data-reader-events events text position limit frames forms terms))
                        (list t result))))
   :hints (("Goal" :induct (data-infer-reader-events text position limit frames forms terms fuel)
                   :in-theory (disable data-reader-event-candidate data-reader-event)))))

(local
 (defthm cancel-a-position
   (equal (+ position (- position) end) (fix end))))

(local
 (defthm a-validated-event-has-the-same-step-as-the-candidate
   (implies (and (mv-nth 0 (data-reader-event event text position limit frames forms terms))
                 (natp position) (integerp limit))
            (equal (mv-list 5 (data-reader-event (data-reader-event-candidate text position limit)
                                                 text position limit frames forms terms))
                   (mv-list 5 (data-reader-event event text position limit frames forms terms))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance data-token-end-at-span-boundary (start position) (end (cadr event)))
                         (:instance data-whitespace-end-at-span-boundary
                                    (start position) (count (- (cadr event) position)) (comment nil)))
                   :in-theory (e/d (data-token-candidate-agrees-with-logical-scanner)
                                   (boymoo-compiler::token-end data-reader-separator-p))))))

(local
 (in-theory (disable data-reader-event-candidate data-reader-event data-infer-reader-events)))

(local
 (defthm fuel-after-reading-one-event
   (implies (consp events) (equal (1- (+ extra (len events))) (+ extra (len (cdr events)))))))

(local
 (defthm inferred-events-cover-each-validated-event-sequence
   (mv-let (ok result) (data-reader-events events text position limit frames forms terms)
     (implies (and ok (natp position) (integerp limit) (natp extra))
              (mv-let (ok inferred parsed) (data-infer-reader-events
                                             text position limit frames forms terms (+ (len events) extra))
                (declare (ignore inferred))
                (and ok (equal parsed result)))))
   :rule-classes nil
   :hints (("Goal" :induct (data-reader-events events text position limit frames forms terms)
                   :expand ((:free (fuel) (data-infer-reader-events text position limit frames forms terms fuel))))
           ("Subgoal *1/1" :expand ((data-infer-reader-events text limit limit frames forms terms extra)))
           ("Subgoal *1/3" :use ((:instance a-validated-event-has-the-same-step-as-the-candidate
                                            (event (car events)))
                                 (:instance data-reader-event-advances-position (event (car events))))))))

(defthmd data-inferred-events-recover-the-validated-forms
  (mv-let (ok result) (data-reader-events events text position limit frames forms terms)
    (implies (and ok (natp position) (integerp limit))
             (mv-let (ok inferred parsed) (data-infer-reader-events text position limit frames forms terms (- limit position))
               (declare (ignore inferred))
               (and ok (equal parsed result)))))
  :hints (("Goal" :use (data-reader-events-fit-in-input
                        (:instance inferred-events-cover-each-validated-event-sequence
                                   (extra (- limit (+ position (len events))))))
                  :in-theory (disable data-reader-events))))

(defun data-infer-program-spans (text)
  (let ((size (length text)))
    (if (stringp text)
        (data-infer-reader-events text 0 size nil nil t size)
      (mv nil nil nil))))

(local (in-theory (disable length data-reader-events boymoo-compiler::read-program)))

(defthmd data-inferred-program-spans-validate
  (mv-let (ok events forms) (data-infer-program-spans text)
    (implies ok (data-program-spans-p text events forms)))
  :hints (("Goal" :in-theory (enable inferred-events-pass-the-reader-relation))))

(defthmd data-inferred-program-spans-cover-validated-input
  (implies (data-program-spans-p text events forms)
           (mv-let (ok inferred parsed) (data-infer-program-spans text)
             (declare (ignore inferred))
             (and ok (equal parsed forms))))
  :hints (("Goal" :use ((:instance data-inferred-events-recover-the-validated-forms
                                   (position 0) (limit (length text)) (frames nil) (terms t) (forms nil)))
                  :in-theory (disable data-infer-reader-events))))

(defthmd data-read-program-from-inferred-spans
  (mv-let (ok events forms) (data-infer-program-spans text)
    (declare (ignore events))
    (implies ok (equal (boymoo-compiler::read-program text)
                       (boymoo-compiler::read-executable-events
                        (boymoo-compiler::reverse-onto forms nil) nil nil nil))))
  :hints (("Goal" :use (data-inferred-program-spans-validate
                        (:instance data-read-program-from-spans
                                   (events (mv-nth 1 (data-infer-program-spans text)))
                                   (forms (mv-nth 2 (data-infer-program-spans text)))))
                  :in-theory (disable data-infer-program-spans data-program-spans-p
                                      boymoo-compiler::read-executable-events
                                      boymoo-compiler::reverse-onto))))
