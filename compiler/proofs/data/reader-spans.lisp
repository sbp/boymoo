(in-package "BOYMOO-PROOFS")

(include-book "token-spans")

(logic)
(set-verify-guards-eagerness 0)

; After an element of a list come whitespace or the closing parenthesis
; of the list; after a form, whitespace or the end of the text.
(defun data-reader-separator-p (text position limit in-list)
  (if (< position limit)
      (let ((byte (char text position)))
        (or (member-equal byte '(#\Space #\Newline #\;))
            (and in-list (equal byte #\)))))
    (not in-list)))

; A witness specifies punctuation and the endpoints of atom and
; whitespace spans. It determines the list structure without reading
; ahead. The reader's state for program text, TERMS, changes when a package
; declaration or switch closes. Its result contains the decoded forms
; that affect compilation.
(defun data-reader-event (event text position limit frames forms terms)
  (let ((byte (char text position))
        (next (1+ position))
        (end (cadr event)))
    (case (car event)
      (:open
       (mv (equal byte #\()
           next (cons (list (boymoo-compiler::read-list-role frames terms)) frames) forms terms))
      (:close
       (let* ((parent (cdr frames))
              (inside (consp parent))
              (item (boymoo-compiler::read-item (car frames))))
         (mv (and (equal byte #\)) (consp (cdar frames))
                  (data-reader-separator-p text next limit inside))
             next (if inside (boymoo-compiler::read-push item parent) nil)
             (if (or inside (boymoo-compiler::read-passive-event-p item terms))
                 forms (cons item forms))
             (if inside terms (boymoo-compiler::read-next-terms item forms terms)))))
      (:whitespace
       (mv (and (member-equal byte '(#\Space #\Newline #\;))
                (natp end) (< position end) (<= end limit)
                (data-whitespace-span-p text position (- end position) limit nil)
                (or (not (consp frames))
                    (and (consp (cdar frames)) (< end limit)
                         (not (equal (char text end) #\))))))
           end frames forms terms))
      (:atom
       (mv (and (consp frames)
                (not (boymoo-compiler::delimiter byte))
                (data-token-span-p text position end limit)
                (data-reader-separator-p text end limit t))
           end
           (boymoo-compiler::read-push (boymoo-compiler::read-token text position end frames terms)
                                       frames)
           forms terms))
      (otherwise (mv nil position frames forms terms)))))

(defun data-reader-events (events text position limit frames forms terms)
  (if (atom events)
      (mv (and (null events) (equal position limit) (not (consp frames))) forms)
    (if (<= limit position)
        (mv nil forms)
      (mv-let (ok next new-frames new-forms new-terms)
        (data-reader-event (car events) text position limit frames forms terms)
        (if ok (data-reader-events (cdr events) text next limit new-frames new-forms new-terms)
          (mv nil forms))))))

(local
 (in-theory (disable char subseq boymoo-compiler::read-push boymoo-compiler::read-list-role
                     boymoo-compiler::read-item boymoo-compiler::read-token
                     boymoo-compiler::read-next-terms
                     boymoo-compiler::read-passive-event-p
                     boymoo-compiler::whitespace-end
                     boymoo-compiler::token-end data-token-span-p data-whitespace-span-p)))

(local
 (defthm token-span-advances-position
   (implies (data-token-span-p text position end limit)
            (and (integerp end) (< position end) (<= end limit)))
   :rule-classes ((:forward-chaining :trigger-terms ((data-token-span-p text position end limit))))
   :hints (("Goal" :in-theory (enable data-token-span-p)))))

(defthmd data-reader-event-advances-position
  (mv-let (ok next new-frames new-forms new-terms)
    (data-reader-event event text position limit frames forms terms)
    (declare (ignore new-frames new-forms new-terms))
    (implies (and ok (natp position) (integerp limit) (< position limit))
             (and (integerp next) (< position next) (<= next limit)))))

(local
 (defthm cancel-a-position
   (equal (+ position (- position) end) (fix end))))

(local
 (defthm reader-after-a-separator
   (implies (data-reader-separator-p text position limit in-list)
            (equal (boymoo-compiler::read-after text position limit in-list) position))))

(local
 (defthm reader-follows-a-close
   (implies (and (equal (char text position) #\)) (consp (cdar frames))
                 (data-reader-separator-p text (1+ position) limit (consp (cdr frames)))
                 (natp position) (< position limit) (posp fuel))
            (equal (boymoo-compiler::read-forms text position limit frames forms terms fuel)
                   (let* ((parent (cdr frames))
                          (inside (consp parent))
                          (item (boymoo-compiler::read-item (car frames))))
                     (boymoo-compiler::read-forms
                      text (1+ position) limit
                      (if inside (boymoo-compiler::read-push item parent) nil)
                      (if (or inside (boymoo-compiler::read-passive-event-p item terms))
                          forms (cons item forms))
                      (if inside terms (boymoo-compiler::read-next-terms item forms terms))
                      (1- fuel)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable boymoo-compiler::read-forms boymoo-compiler::compiler-error)
                   :expand ((boymoo-compiler::read-forms text position limit frames forms terms fuel))))))

(local
 (defthm reader-follows-event
   (mv-let (ok next new-frames new-forms new-terms)
     (data-reader-event event text position limit frames forms terms)
     (implies (and ok (natp position) (integerp limit) (< position limit) (posp fuel))
              (equal (boymoo-compiler::read-forms text position limit frames forms terms fuel)
                     (boymoo-compiler::read-forms text next limit new-frames new-forms new-terms
                                                  (1- fuel)))))
   :rule-classes nil
   :hints (("Goal" :cases ((equal (car event) :close)))
           ("Subgoal 2" :use ((:instance data-token-end-at-span-boundary (start position) (end (cadr event)))
                              (:instance data-whitespace-end-at-span-boundary
                                         (start position) (count (- (cadr event) position)) (comment nil)))
                        :in-theory (disable boymoo-compiler::read-forms boymoo-compiler::compiler-error)
                        :expand ((boymoo-compiler::read-forms text position limit frames forms terms fuel)))
           ("Subgoal 1" :use reader-follows-a-close
                        :in-theory (disable boymoo-compiler::read-forms boymoo-compiler::compiler-error)))))

(local
 (in-theory (disable data-reader-event)))

(defthmd data-reader-events-fit-in-input
  (implies (and (natp position) (integerp limit)
                (mv-nth 0 (data-reader-events events text position limit frames forms terms)))
           (<= (len events) (- limit position)))
  :hints (("Goal" :induct (data-reader-events events text position limit frames forms terms)
                  :in-theory (disable mv-nth))
          ("Subgoal *1/3" :use ((:instance data-reader-event-advances-position (event (car events))))
                          :in-theory (disable mv-nth))))

(local
 (defthm reader-events-with-additional-fuel
   (mv-let (ok result) (data-reader-events events text position limit frames forms terms)
     (implies (and ok (natp position) (integerp limit) (natp extra))
              (equal (boymoo-compiler::read-forms text position limit frames forms terms (+ (len events) extra))
                     result)))
   :rule-classes nil
   :hints (("Goal" :induct (data-reader-events events text position limit frames forms terms)
                   :in-theory (disable mv-nth boymoo-compiler::read-forms))
           ("Subgoal *1/1" :in-theory (enable boymoo-compiler::read-forms))
           ("Subgoal *1/3" :use ((:instance reader-follows-event (event (car events))
                                            (fuel (+ (len events) extra)))
                                 (:instance data-reader-event-advances-position (event (car events))))
                           :in-theory (disable mv-nth
                                               boymoo-compiler::read-forms)))))

(defthmd data-read-forms-from-spans
  (mv-let (ok result) (data-reader-events events text position limit frames forms terms)
    (implies (and ok (natp position) (integerp limit) (natp fuel) (<= (len events) fuel))
             (equal (boymoo-compiler::read-forms text position limit frames forms terms fuel) result)))
  :hints (("Goal" :use ((:instance reader-events-with-additional-fuel (extra (- fuel (len events)))))
                  :in-theory (disable data-reader-events boymoo-compiler::read-forms mv-nth))))

(defun data-program-spans-p (text events forms)
  (let ((size (length text)))
    (and (stringp text)
         (mv-let (ok result) (data-reader-events events text 0 size nil nil t)
           (and ok (equal result forms))))))

; READ-PROGRAM reads the forms and then keeps the executable events
; (BOYMOO-COMPILER::READ-EXECUTABLE-EVENTS).
(defthmd data-read-program-from-spans
  (implies (data-program-spans-p text events forms)
           (equal (boymoo-compiler::read-program text)
                  (boymoo-compiler::read-executable-events
                   (boymoo-compiler::reverse-onto forms nil) nil nil nil)))
  :hints (("Goal" :use ((:instance data-reader-events-fit-in-input
                                   (position 0) (limit (length text)) (frames nil) (forms nil) (terms t))
                        (:instance data-read-forms-from-spans
                                   (position 0) (limit (length text)) (frames nil) (forms nil) (terms t)
                                   (fuel (length text))))
                  :in-theory (disable data-reader-events boymoo-compiler::read-forms mv-nth length
                                      boymoo-compiler::read-executable-events
                                      boymoo-compiler::reverse-onto))))

(defthmd data-read-constant-from-spans
  (let ((size (length text)))
    (mv-let (ok result) (data-reader-events events text 0 size nil nil nil)
      (implies (and (stringp text) ok (equal result (list parsed)))
               (equal (boymoo-compiler::read-forms text 0 size nil nil nil size) (list parsed)))))
  :hints (("Goal" :use ((:instance data-reader-events-fit-in-input
                                   (position 0) (limit (length text)) (frames nil) (forms nil) (terms nil))
                        (:instance data-read-forms-from-spans
                                   (position 0) (limit (length text)) (frames nil) (forms nil) (terms nil)
                                   (fuel (length text))))
                  :in-theory (disable data-reader-events boymoo-compiler::read-forms mv-nth length))))
