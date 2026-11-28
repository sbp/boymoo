(in-package "ACL2")

(include-book "core")

; The walker consumes one unit for a list entry still to visit, an edge
; still to inspect or a frame still to pop.  Pushing a statement moves
; the cost of its frame from the reserve into the stack.

(defun structure-frame-cost (stack)
  (if (endp stack)
      0
    (+ 1 (len (cdar stack)) (structure-frame-cost (cdr stack)))))

(defun structure-markedp (form done)
  (member-eq (cdr (hons-get form done)) '(t :pending)))

(defun structure-walk-reserve (forms done)
  (if (endp forms)
      0
    (+ (if (structure-markedp (car forms) done)
           0
         (+ 1 (len (bx-used (car forms)))))
       (structure-walk-reserve (cdr forms) done))))

(defthm structure-walk-reserve-is-natural
  (natp (structure-walk-reserve forms done))
  :rule-classes :type-prescription)

(defthm structure-frame-cost-is-natural
  (natp (structure-frame-cost stack))
  :rule-classes :type-prescription)

(defthm structure-mark-after-put
  (equal (structure-markedp form (hons-acons placed mark done))
         (if (equal form placed)
             (member-eq mark '(t :pending))
           (structure-markedp form done))))

(defthm structure-walk-debit
  (implies (member-eq mark '(t :pending))
           (<= (+ (if (and (member-equal placed forms)
                           (not (structure-markedp placed done)))
                      (+ 1 (len (bx-used placed)))
                    0)
                  (structure-walk-reserve forms (hons-acons placed mark done)))
               (structure-walk-reserve forms done)))
  :hints (("Goal" :induct (structure-walk-reserve forms done)
                  :in-theory (disable structure-markedp bx-used hons-acons)))
  :rule-classes :linear)

(defthm structure-index-value-in-universe
  (implies (and (hons-get function index)
                (subsetp-equal (strip-cdrs index) universe))
           (member-equal (cdr (hons-get function index)) universe))
  :hints (("Goal" :induct (hons-assoc-equal function index))))

(defthm structure-index-fns-in-universe
  (implies (and (member-equal form universe)
                (subsetp-equal (strip-cdrs index) universe))
           (subsetp-equal (strip-cdrs (bx-index-fns fns form index)) universe)))

(defthm structure-index-in-universe
  (implies (and (subsetp-equal forms universe)
                (subsetp-equal (strip-cdrs index) universe))
           (subsetp-equal (strip-cdrs (bx-index forms index)) universe))
  :hints (("Goal" :induct (bx-index forms index)
                  :in-theory (disable bx-index-fns bx-introduced))))

(defthm structure-use-cost-below-bx-steps
  (< (+ (len forms) (structure-walk-reserve forms nil))
     (bx-steps forms))
  :hints (("Goal" :in-theory (disable bx-used)))
  :rule-classes :linear)

(defconst *structure-walk-incomplete*
  '(:note "order of the library not completed" nil))

(local (in-theory (disable structure-walk-reserve structure-mark-after-put
                    bx-index-fns bx-index bx-used bx-introduced)))

(defthm structure-len-when-consp
  (implies (consp x)
           (equal (len x) (+ 1 (len (cdr x))))))

(defthm structure-walk-fuel-suffices
  (implies (and (subsetp-equal todo universe)
                (subsetp-equal (strip-cdrs index) universe)
                (integerp fuel)
                (< (+ (len todo) (structure-frame-cost stack)
                      (structure-walk-reserve universe done))
                   fuel))
           (iff (member-equal *structure-walk-incomplete*
                              (mv-nth 1 (bx-walk stack todo index done acc notes fuel)))
                (member-equal *structure-walk-incomplete* notes)))
  :hints (("Goal" :induct (bx-walk stack todo index done acc notes fuel)
                  :in-theory (disable hons-get hons-acons len))))

(defthm structure-subsetp-of-cons-right
  (implies (subsetp-equal x y)
           (subsetp-equal x (cons z y))))

(defthm structure-subsetp-reflexive
  (subsetp-equal x x))

(defthm structure-walk-library-fuel-suffices
  (not (member-equal *structure-walk-incomplete*
                     (mv-nth 1 (bx-walk nil definitions (bx-index definitions nil)
                                        nil nil nil (bx-steps definitions)))))
  :hints (("Goal"
           :use ((:instance structure-walk-fuel-suffices
                            (stack nil) (todo definitions)
                            (index (bx-index definitions nil))
                            (done nil) (acc nil) (notes nil)
                            (fuel (bx-steps definitions)) (universe definitions)))
           :in-theory (disable bx-walk bx-steps structure-walk-fuel-suffices))))

; Unless the walk runs out of fuel, a statement waiting in TODO or on the
; stack eventually reaches the result.  A mark may only move the statement
; from TODO to a frame or from a frame to the output.

(defun structure-walk-holds-form-p (form stack todo acc)
  (or (member-equal form todo)
      (member-equal form (strip-cars stack))
      (member-equal form acc)))

(defun structure-walk-mark-matches-p (form stack done acc)
  (let ((mark (cdr (hons-get form done))))
    (cond ((eq mark t) (member-equal form acc))
          ((eq mark :pending) (member-equal form (strip-cars stack)))
          (t t))))

(defthm structure-member-of-revappend
  (iff (member-equal x (revappend a b))
       (or (member-equal x a) (member-equal x b)))
  :hints (("Goal" :induct (revappend a b))))

(defthm structure-member-of-reverse
  (iff (member-equal x (reverse a)) (member-equal x a))
  :hints (("Goal" :in-theory (disable revappend))))

(defthm structure-member-of-append
  (iff (member-equal x (append a b))
       (or (member-equal x a) (member-equal x b))))

(defthm structure-walk-keeps-form-or-notes-exhaustion
  (implies (and (structure-walk-holds-form-p form stack todo acc)
                (structure-walk-mark-matches-p form stack done acc))
           (or (member-equal form
                             (mv-nth 0 (bx-walk stack todo index done acc notes fuel)))
               (member-equal *structure-walk-incomplete*
                             (mv-nth 1 (bx-walk stack todo index done acc notes fuel)))))
  :hints (("Goal" :induct (bx-walk stack todo index done acc notes fuel)
                  :in-theory (disable reverse))))

(defthm structure-walk-library-keeps-form
  (implies (member-equal form definitions)
           (member-equal form
                         (car (bx-walk nil definitions (bx-index definitions nil)
                                       nil nil nil (bx-steps definitions)))))
  :hints (("Goal"
           :use ((:instance structure-walk-keeps-form-or-notes-exhaustion
                            (stack nil) (todo definitions)
                            (index (bx-index definitions nil))
                            (done nil) (acc nil) (notes nil)
                            (fuel (bx-steps definitions))))
           :in-theory (disable bx-walk bx-steps
                               structure-walk-keeps-form-or-notes-exhaustion))))

; All eight statement kinds pass through the grouping and the walk.

(defthm structure-word-filter-keeps-form
  (implies (and (member-equal form statements)
                (member-equal (car form) words))
           (member-equal form (bx-words words statements))))

(defthm structure-library-order-keeps-form
  (implies (and (member-equal form statements)
                (member-equal (car form)
                              '("package" "hidden-package" "define" "constrain"
                                "choose" "theorem" "axiom" "reserve")))
           (member-equal form (mv-nth 0 (bx-library-order statements))))
  :hints (("Goal" :in-theory (disable bx-walk bx-steps bx-words append))))
