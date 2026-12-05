; The text and reader transitions for lists, arguments and complete forms.

(in-package "ACL2")

(include-book "round-trip-atoms")

(mutual-recursion
 (defun rt-object-text (package x)
   (if (consp x)
       (cons #\( (append (rt-object-text package (car x))
                         (rt-tail-text package (cdr x))))
     (rt-atom-text package x)))
 (defun rt-tail-text (package x)
   (cond ((consp x)
          (cons #\Space (append (rt-object-text package (car x))
                                (rt-tail-text package (cdr x)))))
         ((null x) '(#\)))
         (t (list* #\Space #\. #\Space (append (rt-atom-text package x) '(#\))))))))

(defun rt-datum-readable-p (package x packages current)
  (if (consp x)
      (and (rt-datum-readable-p package (car x) packages current)
           (or (null (cdr x))
               (rt-datum-readable-p package (cdr x) packages current)))
    (rt-atom-readable-p package x packages current)))

(defthm rt-object-text-of-atom
  (implies (not (consp x))
           (equal (rt-object-text package x) (rt-atom-text package x)))
  :hints (("Goal" :expand ((rt-object-text package x)))))

(defthm rt-datum-readable-of-atom
  (implies (not (consp x))
           (equal (rt-datum-readable-p package x packages current)
                  (rt-atom-readable-p package x packages current))))

(defthm rt-object-text-is-nonempty
  (consp (rt-object-text package x))
  :hints (("Goal" :expand ((rt-object-text package x)))))

(defthm rt-tail-text-has-boundary
  (rt-atom-boundary-p (rt-tail-text package x))
  :hints (("Goal" :expand ((rt-tail-text package x))
           :in-theory (enable rt-atom-boundary-p))))

(defthm rt-atom-boundary-survives-append
  (implies (rt-atom-boundary-p chars)
           (rt-atom-boundary-p (append chars rest)))
  :hints (("Goal" :in-theory (enable rt-atom-boundary-p))))

(defthm rt-list-separator-is-an-atom-boundary
  (and (rt-atom-boundary-p (cons #\Space rest))
       (rt-atom-boundary-p (cons #\) rest)))
  :hints (("Goal" :in-theory (enable rt-atom-boundary-p))))

(defthm rt-tail-text-of-nil
  (equal (rt-tail-text package nil) '(#\))))

(defthm rt-tail-text-is-nonempty
  (consp (rt-tail-text package x)))

(defthm rt-object-span-length-positive
  (< 0 (len (rt-object-text package x)))
  :rule-classes :linear)

(defthm rt-tail-span-length-positive
  (< 0 (len (rt-tail-text package x)))
  :rule-classes :linear)

; Costs count reader calls that decrement fuel. The item cost ends
; before the following separator takes its next step. The tail cost
; ends at CLOSE-INPUT-LIST, which can return or continue in a parent.
(mutual-recursion
 (defun rt-object-cost (x)
   (if (consp x)
       (+ 2 (rt-object-cost (car x)) (rt-tail-cost (cdr x)))
     1))
 (defun rt-tail-cost (x)
   (cond ((consp x) (+ 2 (rt-object-cost (car x)) (rt-tail-cost (cdr x))))
         ((null x) 1)
         (t 3))))

(local
 (defun rt-printer-induction (itemp package x acc)
   (if (consp x)
       (let* ((lead (cons (if itemp #\( #\Space) acc))
              (printed (if (stringp package)
                           (bm-obj-in (pkg-witness package) (car x) lead)
                         (bm-obj (car x) lead))))
         (list (rt-printer-induction t package (car x) lead)
               (rt-printer-induction nil package (cdr x) printed)))
     (list itemp package acc))))

(defthm rt-print-datum-characters
  (implies (and (rt-format-datum-p x) (or (not package) (stringp package)))
           (equal
            (if (stringp package)
                (if itemp (bm-obj-in (pkg-witness package) x acc)
                  (bm-tail-in (pkg-witness package) x acc))
              (if itemp (bm-obj x acc) (bm-tail x acc)))
            (revappend (if itemp (rt-object-text package x) (rt-tail-text package x))
                       acc)))
  :rule-classes nil
  :hints (("Goal" :induct (rt-printer-induction itemp package x acc)
           :in-theory (disable bm-atom-in rt-atom-text rt-print-bare-p
                               bm-rat bm-part bm-escaped))))

(local
 (defun rt-cost-induction (x)
   (if (consp x)
       (list (rt-cost-induction (car x)) (rt-cost-induction (cdr x)))
     nil)))

(defthm rt-printed-data-character-lists
  (implies (rt-format-datum-p x)
           (and (character-listp (rt-object-text package x))
                (character-listp (rt-tail-text package x))))
  :hints (("Goal" :induct (rt-cost-induction x)
           :expand ((rt-object-text package x) (rt-tail-text package x)))))

(defthm rt-text-covers-reader-cost
  (and (<= (rt-object-cost x) (* 4 (len (rt-object-text package x))))
       (<= (rt-tail-cost x) (* 4 (len (rt-tail-text package x)))))
  :rule-classes :linear
  :hints (("Goal" :induct (rt-cost-induction x)
           :expand ((rt-object-cost x) (rt-tail-cost x)
                    (rt-object-text package x) (rt-tail-text package x))
           :in-theory (disable rt-object-cost rt-tail-cost rt-object-text rt-tail-text))))

(local
 (in-theory (disable boymoo-checker::read-list-item boymoo-checker::read-list-separator
                     boymoo-checker::read-list-after-layout boymoo-checker::read-list-after-dot
                     boymoo-checker::close-input-list boymoo-checker::skip-layout
                     boymoo-checker::read-dotted-tail)))

(local
 (defthm rt-reader-open-list
   (implies (and (posp fuel) (equal (boymoo-checker::text-byte text start end) 40))
            (equal (boymoo-checker::read-list-item
                    text start end packages current reversed parents fuel)
                   (boymoo-checker::read-list-item
                    text (+ 1 start) end packages current nil (cons reversed parents)
                    (+ -1 fuel))))
   :hints (("Goal" :expand ((boymoo-checker::read-list-item
                             text start end packages current reversed parents fuel))))))

(local
 (defthm rt-reader-accept-item
   (implies (and (posp fuel) (not (equal (boymoo-checker::text-byte text start end) 40))
                 (equal (boymoo-checker::read-input-atom text start end packages current)
                        (cons value stop)))
            (equal (boymoo-checker::read-list-item
                    text start end packages current reversed parents fuel)
                   (boymoo-checker::read-list-separator
                    text stop end packages current (cons value reversed) parents (+ -1 fuel))))
   :rule-classes nil
   :hints (("Goal" :expand ((boymoo-checker::read-list-item
                             text start end packages current reversed parents fuel))))))

(local
 (defthm rt-reader-close-list
   (implies (and (posp fuel) (equal (boymoo-checker::text-byte text start end) 41))
            (equal (boymoo-checker::read-list-separator
                    text start end packages current reversed parents fuel)
                   (boymoo-checker::close-input-list
                    (revappend reversed nil) text (+ 1 start) end packages current
                    parents (+ -1 fuel))))
   :hints (("Goal" :expand ((boymoo-checker::read-list-separator
                             text start end packages current reversed parents fuel))))))

(local
 (defthm rt-reader-return-to-parent
   (implies (and (posp fuel) (consp parents))
            (equal (boymoo-checker::close-input-list
                    value text start end packages current parents fuel)
                   (boymoo-checker::read-list-separator
                    text start end packages current (cons value (car parents))
                    (cdr parents) (+ -1 fuel))))
   :hints (("Goal" :expand ((boymoo-checker::close-input-list
                             value text start end packages current parents fuel))))))

(defthm rt-reader-return-form
  (implies (not (consp parents))
           (equal (boymoo-checker::close-input-list
                   value text start end packages current parents fuel)
                  (cons value start)))
  :hints (("Goal" :expand ((boymoo-checker::close-input-list
                            value text start end packages current parents fuel)))))

(local
 (defthm rt-reader-skip-one-space
   (implies (and (natp start)
                 (equal (boymoo-checker::text-byte text start end) 32)
                 (not (boymoo-checker::layout-byte-p
                       (boymoo-checker::text-byte text (+ 1 start) end))))
            (equal (boymoo-checker::skip-layout text start end) (+ 1 start)))
   :hints (("Goal" :expand ((boymoo-checker::skip-layout text start end)
                            (boymoo-checker::skip-layout text (+ 1 start) end))))))

(local
 (defthm rt-reader-separator-before-item
   (implies (and (natp start) (integerp fuel) (< 1 fuel)
                 (equal (boymoo-checker::text-byte text start end) 32)
                 (not (boymoo-checker::layout-byte-p
                       (boymoo-checker::text-byte text (+ 1 start) end)))
                 (not (boymoo-checker::dotted-tail-p text (+ 1 start) end parents)))
            (equal (boymoo-checker::read-list-separator
                    text start end packages current reversed parents fuel)
                   (boymoo-checker::read-list-item
                    text (+ 1 start) end packages current reversed parents (+ -2 fuel))))
   :hints (("Goal" :expand ((boymoo-checker::read-list-separator
                            text start end packages current reversed parents fuel)
                           (boymoo-checker::read-list-after-layout
                            (+ 1 start) text end packages current reversed parents (+ -1 fuel)))
            :in-theory (disable boymoo-checker::dotted-tail-p rt-byte-at)))))

(local
 (defthm rt-reader-dotted-tail
   (implies (and (natp start) (integerp fuel) (< 2 fuel) (consp parents) value
                 (equal (boymoo-checker::text-byte text start end) 32)
                 (equal (boymoo-checker::text-byte text (+ 1 start) end) 46)
                 (equal (boymoo-checker::text-byte text (+ 2 start) end) 32)
                 (not (boymoo-checker::layout-byte-p
                       (boymoo-checker::text-byte text (+ 3 start) end)))
                 (equal (boymoo-checker::text-byte text stop end) 41)
                 (equal (boymoo-checker::read-input-atom text (+ 3 start) end packages current)
                        (cons value stop)))
            (equal (boymoo-checker::read-list-separator
                    text start end packages current reversed parents fuel)
                   (boymoo-checker::close-input-list
                    (revappend reversed value) text (+ 1 stop) end packages current parents
                    (+ -3 fuel))))
   :rule-classes nil
   :hints (("Goal"
            :expand ((boymoo-checker::read-list-separator
                      text start end packages current reversed parents fuel)
                     (boymoo-checker::read-list-after-layout
                      (+ 1 start) text end packages current reversed parents (+ -1 fuel))
                     (boymoo-checker::read-list-after-dot
                      (+ 3 start) text end packages current reversed parents (+ -2 fuel))
                     (boymoo-checker::read-dotted-tail text (+ 3 start) end packages current))
            :in-theory (disable rt-byte-at)))))

(local
 (defthm rt-layout-byte-is-not-plain
   (implies (boymoo-checker::layout-byte-p byte)
            (not (boymoo-checker::plain-symbol-byte-p byte)))))

(local
 (defthm rt-reader-atom-requires-data-start
   (implies (boymoo-checker::read-input-atom text start end packages current)
            (and (not (equal (boymoo-checker::text-byte text start end) 40))
                 (not (boymoo-checker::layout-byte-p
                       (boymoo-checker::text-byte text start end)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (boymoo-checker::read-input-atom)
                                    (boymoo-checker::read-delimited-text
                                     boymoo-checker::read-barred-atom
                                     boymoo-checker::read-plain-atom
                                     boymoo-checker::read-hash-atom rt-byte-at))))))

(local
 (defthm rt-reader-dot-before-layout-is-not-an-atom
   (implies (and (natp start) (integerp end)
                 (equal (boymoo-checker::text-byte text start end) 46)
                 (boymoo-checker::layout-byte-p
                  (boymoo-checker::text-byte text (+ 1 start) end)))
            (not (boymoo-checker::read-input-atom text start end packages current)))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-rational-needs-leading-digit (end (+ 1 start))))
            :expand ((boymoo-checker::end-of-plain-part text (+ 1 start) end)
                     (boymoo-checker::span-all-dots-p text start (+ 1 start))
                     (boymoo-checker::span-all-dots-p text (+ 1 start) (+ 1 start)))
            :in-theory (e/d (boymoo-checker::read-input-atom boymoo-checker::span-all-dots-p)
                            (boymoo-checker::read-rational-span char
                             boymoo-checker::read-bare-symbol boymoo-checker::read-escaped-text))
            :do-not-induct t))))

(local
 (defthm rt-reader-atom-is-not-dotted-tail
   (implies (and (natp start) (integerp end)
                 (boymoo-checker::read-input-atom text start end packages current))
            (not (boymoo-checker::dotted-tail-p text start end parents)))
   :rule-classes nil
   :hints (("Goal" :use rt-reader-dot-before-layout-is-not-an-atom
            :in-theory (disable rt-byte-at)))))

(local
 (defthm rt-suffix-fold-after-object
   (implies (and (natp start)
                 (equal (rt-suffix text start)
                        (append (rt-object-text package x) rest)))
            (equal (rt-suffix text (+ start (len (rt-object-text package x)))) rest))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-suffix-after-prefix (prefix (rt-object-text package x))))))))

(local
 (defun rt-list-parser-induction (itemp package x start reversed parents fuel rest)
   (declare (xargs :measure (acl2-count x)))
   (if (consp x)
       (let* ((next-start (1+ start))
              (next-reversed (if itemp nil reversed))
              (next-parents (if itemp (cons reversed parents) parents))
              (next-fuel (- fuel (if itemp 1 2))))
         (list
          (rt-list-parser-induction t package (car x) next-start
                                   next-reversed next-parents next-fuel
                                   (append (rt-tail-text package (cdr x)) rest))
          (rt-list-parser-induction
           nil package (cdr x)
           (+ next-start (len (rt-object-text package (car x))))
           (cons (rt-datum-form (car x)) next-reversed) next-parents
           (- next-fuel (rt-object-cost (car x))) rest)))
     (list itemp package start reversed parents fuel rest))))

(local
 (defthm rt-printed-atom-item-step
   (let ((stop (+ start (len (rt-atom-text package x)))))
     (implies (and (stringp text) (natp start) (integerp end) (posp fuel)
                   (not (consp x)) (rt-format-datum-p x)
                   (rt-atom-readable-p package x packages current)
                   (rt-atom-boundary-p rest) (< stop end)
                   (equal (rt-suffix text start) (append (rt-atom-text package x) rest)))
              (equal (boymoo-checker::read-list-item
                      text start end packages current reversed parents fuel)
                     (boymoo-checker::read-list-separator
                      text stop end packages current (cons (rt-datum-form x) reversed)
                      parents (+ -1 fuel)))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-read-printed-atom rt-reader-atom-requires-data-start
                  (:instance rt-reader-accept-item
                             (stop (+ start (len (rt-atom-text package x))))
                             (value (rt-datum-form x))))
            :in-theory (disable rt-datum-form rt-format-datum-p)
            :do-not-induct t))))

(local
 (defthm rt-printed-dotted-tail-step
   (let* ((atom-start (+ 3 start))
          (stop (+ atom-start (len (rt-atom-text package x))))
          (printed (list* #\Space #\. #\Space
                          (append (rt-atom-text package x) (cons #\) rest)))))
     (implies (and (stringp text) (natp start) (integerp end)
                   (integerp fuel) (< 2 fuel)
                   (not (consp x)) x (rt-format-datum-p x)
                   (rt-atom-readable-p package x packages current)
                   (consp parents) (< stop end)
                   (equal (rt-suffix text start) printed))
              (equal (boymoo-checker::read-list-separator
                      text start end packages current reversed parents fuel)
                     (boymoo-checker::close-input-list
                      (revappend reversed (rt-datum-form x)) text (+ 1 stop)
                      end packages current parents (+ -3 fuel)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-printed-atom (start (+ 3 start)) (rest (cons #\) rest)))
                  (:instance rt-suffix-after-prefix (start (+ 3 start))
                             (prefix (rt-atom-text package x)) (rest (cons #\) rest)))
                  (:instance rt-car-of-known-suffix
                             (start (+ 3 start (len (rt-atom-text package x))))
                             (suffix (cons #\) rest)))
                  (:instance rt-reader-atom-requires-data-start (start (+ 3 start)))
                  (:instance rt-reader-dotted-tail (value (rt-datum-form x))
                             (stop (+ 3 start (len (rt-atom-text package x))))))
            :in-theory (e/d (rt-atom-boundary-p)
                            (rt-datum-form rt-format-datum-p boymoo-checker::close-input-list))
            :do-not-induct t))))

(local
 (defthm rt-printed-object-can-start-an-item
   (implies (and (stringp text) (natp start) (integerp end)
                 (rt-format-datum-p x)
                 (rt-datum-readable-p package x packages current)
                 (rt-atom-boundary-p rest)
                 (< (+ start (len (rt-object-text package x))) end)
                 (equal (rt-suffix text start) (append (rt-object-text package x) rest)))
            (and (not (boymoo-checker::layout-byte-p (boymoo-checker::text-byte text start end)))
                 (not (boymoo-checker::dotted-tail-p text start end parents))))
   :rule-classes nil
   :hints (("Goal" :use (rt-read-printed-atom
                         rt-reader-atom-requires-data-start rt-reader-atom-is-not-dotted-tail)
            :expand ((rt-object-text package x) (rt-datum-readable-p package x packages current))
            :in-theory (e/d (boymoo-checker::dotted-tail-p)
                            (rt-datum-form rt-format-datum-p rt-datum-readable-p rt-object-text))
            :do-not-induct t))))


(defthm rt-read-printed-list-components
  (let* ((chars (if itemp (rt-object-text package x) (rt-tail-text package x)))
         (stop (+ start (len chars))))
    (implies (and (stringp text) (natp start) (integerp end) (integerp fuel)
                  (rt-format-datum-p x)
                  (or (not x) (rt-datum-readable-p package x packages current))
                  (equal (rt-suffix text start) (append chars rest))
                  (<= stop end) (< (* 4 (len chars)) fuel)
                  (if itemp
                      (and (rt-atom-boundary-p rest) (< stop end)
                           (rt-datum-readable-p package x packages current))
                    (or (consp parents) (true-listp x))))
             (if itemp
                 (equal (boymoo-checker::read-list-item
                         text start end packages current reversed parents fuel)
                        (boymoo-checker::read-list-separator
                         text stop end packages current (cons (rt-datum-form x) reversed)
                         parents (- fuel (rt-object-cost x))))
               (equal (boymoo-checker::read-list-separator
                       text start end packages current reversed parents fuel)
                      (boymoo-checker::close-input-list
                       (revappend reversed (rt-datum-form x)) text stop end
                       packages current parents (- fuel (rt-tail-cost x)))))))
  :rule-classes nil
  :hints (("Goal" :induct (rt-list-parser-induction itemp package x start reversed parents fuel rest)
           :in-theory (disable rt-object-text rt-tail-text rt-object-cost rt-tail-cost
                               rt-datum-readable-p rt-format-datum-p rt-datum-form
                               boymoo-checker::dotted-tail-p))
          ("Subgoal *1/2"
           :use (rt-printed-atom-item-step rt-printed-dotted-tail-step)
           :expand ((rt-object-text package x) (rt-tail-text package x)
                    (rt-object-cost x) (rt-tail-cost x)
                    (rt-datum-readable-p package x packages current)))
          ("Subgoal *1/1"
           :use ((:instance rt-suffix-after-prefix
                            (start (1+ start)) (prefix (rt-object-text package (car x)))
                            (rest (append (rt-tail-text package (cdr x)) rest)))
                 (:instance rt-printed-object-can-start-an-item
                            (start (1+ start)) (x (car x))
                            (rest (append (rt-tail-text package (cdr x)) rest))))
           :expand ((rt-object-text package x) (rt-tail-text package x)
                    (rt-object-cost x) (rt-tail-cost x)
                    (rt-datum-readable-p package x packages current)
                    (rt-format-datum-p x) (rt-datum-form x)))))
