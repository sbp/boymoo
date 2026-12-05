; The statement reader follows the exporter layout and current package.

(in-package "ACL2")

(include-book "round-trip-bare-form")

(defun rt-acl2-form-chars (forms)
  (if (consp forms)
      (append (rt-form-text "ACL2" (caar forms) (cadar forms))
              (cons #\Newline (rt-acl2-form-chars (cdr forms))))
    nil))

(defund rt-printed-acl2-text (forms)
  (coerce (append (rt-form-text nil "in-package" '("ACL2"))
                  (cons #\Newline (rt-acl2-form-chars forms)))
          'string))

(defun rt-acl2-form-inputs-p (forms packages current)
  (if (consp forms)
      (let* ((word (caar forms))
             (args (cadar forms))
             (tag (rt-form-tag :event word current)))
        (and (rt-form-word-p word) tag
             (not (eq tag :in-package))
             (true-listp args) (rt-format-datum-p args)
             (or (not args) (rt-datum-readable-p "ACL2" args packages current))
             (or (not (eq tag :setting))
                 (boymoo-checker::declaration-setting-p (rt-datum-form args)))
             (rt-acl2-form-inputs-p (cdr forms) packages current)))
    (equal forms nil)))

(defun rt-acl2-form-results (forms current)
  (if (consp forms)
      (let ((tag (rt-form-tag :event (caar forms) current))
            (rest (rt-acl2-form-results (cdr forms) current)))
        (if (eq tag :setting)
            rest
          (cons (cons tag (rt-datum-form (cadar forms))) rest)))
    nil))

; Read until exhaustion. The caller supplies a bound on the number of
; reader calls including the exhaustion check.
(defun rt-read-acl2-forms (field position packages current fuel)
  (declare (xargs :measure (nfix fuel)))
  (if (zp fuel)
      :exhausted-fuel
    (let ((next (boymoo-checker::read-next-form field position current packages :event)))
      (cond ((eq next t) nil)
            ((consp next)
             (cons (car next) (rt-read-acl2-forms field (cadr next) packages
                                                  (cddr next) (1- fuel))))
            (t :refused)))))

(local
 (defthm rt-read-forms-with-same-first-step
   (implies (equal (boymoo-checker::read-next-form field position current packages :event)
                   (boymoo-checker::read-next-form field next-position next-current packages :event))
            (equal (rt-read-acl2-forms field position packages current fuel)
                   (rt-read-acl2-forms field next-position packages next-current fuel)))
   :rule-classes nil
   :hints (("Goal"
            :expand ((rt-read-acl2-forms field position packages current fuel)
                     (rt-read-acl2-forms field next-position packages next-current fuel))
            :in-theory (disable boymoo-checker::read-next-form rt-read-acl2-forms)
            :do-not-induct t))))

(local
 (defthm rt-form-chars-are-nonempty
   (consp (rt-form-text package word args))
   :hints (("Goal" :in-theory (enable rt-form-text)))))

(local
 (defthm rt-form-chars-first
   (equal (car (rt-form-text package word args)) #\()
   :hints (("Goal" :in-theory (enable rt-form-text)))))

(local
 (defthm rt-raw-form-across-newline
   (let* ((current-start (+ 1 position))
          (end (length text))
          (chars (rt-form-text package word args))
          (stop (+ current-start (len chars)))
          (tag (rt-form-tag :event word current)))
     (implies (and (stringp text) (natp start) (natp position)
                   (<= stop end) (rt-form-word-p word) tag
                   (true-listp args) (rt-format-datum-p args)
                   (or (not args) (rt-datum-readable-p package args packages current))
                   (equal (rt-suffix text position)
                          (cons #\Newline (append chars rest))))
              (equal (boymoo-checker::read-raw-form
                      (cons text (cons start end)) position current packages :event)
                     (cons (cons tag (rt-datum-form args)) stop))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-printed-raw-form
                             (start (1+ position)) (end (length text)) (mode :event))
                  (:instance rt-car-of-known-suffix (start position)
                             (suffix (cons #\Newline (append (rt-form-text package word args) rest))))
                  (:instance rt-car-of-known-suffix (start (1+ position))
                             (suffix (append (rt-form-text package word args) rest))))
            :expand ((boymoo-checker::read-raw-form
                      (cons text (cons start (length text))) position current packages :event)
                     (boymoo-checker::read-raw-form
                      (cons text (cons (1+ position) (length text))) (1+ position)
                      current packages :event)
                     (boymoo-checker::skip-layout text position (length text))
                     (boymoo-checker::skip-layout text (1+ position) (length text)))
            :in-theory (disable boymoo-checker::skip-layout boymoo-checker::read-form-after-open
                                boymoo-checker::read-raw-form rt-datum-form length)
            :do-not-induct t))))

(local
 (defthm rt-next-printed-acl2-form
   (let* ((end (length text))
          (chars (rt-form-text "ACL2" word args))
          (stop (+ 1 position (len chars)))
          (tag (rt-form-tag :event word current)))
     (implies (and (stringp text) (natp start) (natp position)
                   (<= stop end) (rt-form-word-p word) tag
                   (not (member-eq tag '(:in-package :setting)))
                   (true-listp args) (rt-format-datum-p args)
                   (or (not args) (rt-datum-readable-p "ACL2" args packages current))
                   (equal (rt-suffix text position)
                          (cons #\Newline (append chars rest))))
              (equal (boymoo-checker::read-next-form
                      (cons text (cons start end)) position current packages :event)
                     (list* (cons tag (rt-datum-form args)) stop current))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-raw-form-across-newline (package "ACL2")))
            :expand ((boymoo-checker::read-next-form
                      (cons text (cons start (length text))) position current packages :event))
            :in-theory (disable boymoo-checker::read-raw-form rt-datum-form length)
            :do-not-induct t))))

(local
 (defthm rt-next-printed-acl2-setting
   (let* ((end (length text))
          (field (cons text (cons start end)))
          (chars (rt-form-text "ACL2" word args))
          (stop (+ 1 position (len chars))))
     (implies (and (stringp text) (natp start) (natp position)
                   (<= stop end) (rt-form-word-p word)
                   (eq (rt-form-tag :event word current) :setting)
                   (true-listp args) (rt-format-datum-p args)
                   (or (not args) (rt-datum-readable-p "ACL2" args packages current))
                   (boymoo-checker::declaration-setting-p (rt-datum-form args))
                   (equal (rt-suffix text position)
                          (cons #\Newline (append chars rest))))
              (equal (boymoo-checker::read-next-form field position current packages :event)
                     (boymoo-checker::read-next-form field stop current packages :event))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-raw-form-across-newline (package "ACL2")))
            :expand ((boymoo-checker::read-next-form
                      (cons text (cons start (length text))) position current packages :event))
            :in-theory (disable boymoo-checker::read-next-form boymoo-checker::read-raw-form
                                boymoo-checker::declaration-setting-p rt-datum-form length)
            :do-not-induct t))))

(local
 (defthm rt-read-printed-acl2-step
   (let* ((end (length text))
          (field (cons text (cons start end)))
          (chars (rt-form-text "ACL2" word args))
          (stop (+ 1 position (len chars)))
          (tag (rt-form-tag :event word current)))
     (implies (and (stringp text) (natp start) (natp position) (posp fuel)
                   (<= stop end) (rt-form-word-p word) tag (not (eq tag :in-package))
                   (true-listp args) (rt-format-datum-p args)
                   (or (not args) (rt-datum-readable-p "ACL2" args packages current))
                   (or (not (eq tag :setting))
                       (boymoo-checker::declaration-setting-p (rt-datum-form args)))
                   (equal (rt-suffix text position)
                          (cons #\Newline (append chars rest))))
              (equal (rt-read-acl2-forms field position packages current fuel)
                     (if (eq tag :setting)
                         (rt-read-acl2-forms field stop packages current fuel)
                       (cons (cons tag (rt-datum-form args))
                             (rt-read-acl2-forms field stop packages current (1- fuel)))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-next-printed-acl2-form rt-next-printed-acl2-setting
                  (:instance rt-read-forms-with-same-first-step
                             (field (cons text (cons start (length text))))
                             (next-position (+ 1 position (len (rt-form-text "ACL2" word args))))
                             (next-current current)))
            :expand ((rt-read-acl2-forms
                      (cons text (cons start (length text))) position packages current fuel))
            :in-theory (disable rt-read-acl2-forms boymoo-checker::read-next-form
                                boymoo-checker::declaration-setting-p rt-datum-form length)
            :do-not-induct t))))

(local
 (defthm rt-end-after-final-newline
   (implies (and (stringp text) (natp position)
                 (equal (rt-suffix text position) '(#\Newline)))
            (equal (length text) (1+ position)))
   :hints (("Goal" :use ((:instance rt-length-of-suffix (start position)))
            :in-theory (enable length)
            :do-not-induct t))))

(local
 (defthm rt-layout-at-end
   (equal (boymoo-checker::skip-layout text end end) end)
   :hints (("Goal"
            :expand ((boymoo-checker::skip-layout text end end))
            :in-theory (enable boymoo-checker::text-byte)))))

(local
 (defthm rt-reader-at-final-newline
   (implies (and (stringp text) (natp position)
                 (equal (rt-suffix text position) '(#\Newline)))
            (equal (boymoo-checker::read-next-form
                    (cons text (cons start (length text))) position current packages :event)
                   t))
   :rule-classes nil
   :hints (("Goal"
            :use rt-end-after-final-newline
            :expand ((boymoo-checker::read-next-form
                      (cons text (cons start (length text))) position current packages :event)
                     (boymoo-checker::read-raw-form
                      (cons text (cons start (length text))) position current packages :event)
                     (boymoo-checker::skip-layout text position (length text))
                     (boymoo-checker::skip-layout text (1+ position) (length text)))
            :in-theory (disable boymoo-checker::skip-layout rt-end-after-final-newline length)
            :do-not-induct t))))

(local
 (defun rt-text-reader-induction (position forms current fuel)
   (if (consp forms)
       (rt-text-reader-induction
        (+ position 1 (len (rt-form-text "ACL2" (caar forms) (cadar forms))))
        (cdr forms) current
        (if (eq (rt-form-tag :event (caar forms) current) :setting) fuel (1- fuel)))
     (cons position fuel))))

(defthm rt-read-printed-acl2-forms
  (implies (and (stringp text) (natp start) (natp position) (integerp fuel)
                (< (len forms) fuel)
                (rt-acl2-form-inputs-p forms packages current)
                (equal (rt-suffix text position) (cons #\Newline (rt-acl2-form-chars forms))))
           (equal (rt-read-acl2-forms
                   (cons text (cons start (length text))) position packages current fuel)
                  (rt-acl2-form-results forms current)))
  :rule-classes nil
  :hints (("Goal" :induct (rt-text-reader-induction position forms current fuel)
           :in-theory (disable rt-read-acl2-forms boymoo-checker::read-next-form
                               rt-datum-form rt-end-after-final-newline length))
          ("Subgoal *1/2" :use rt-reader-at-final-newline
           :expand ((rt-read-acl2-forms
                     (cons text (cons start (length text))) position packages current fuel)))
          ("Subgoal *1/1"
           :use ((:instance rt-read-printed-acl2-step
                            (word (caar forms)) (args (cadar forms))
                            (rest (cons #\Newline (rt-acl2-form-chars (cdr forms)))))
                 (:instance rt-suffix-after-prefix
                            (start (1+ position))
                            (prefix (rt-form-text "ACL2" (caar forms) (cadar forms)))
                            (rest (cons #\Newline (rt-acl2-form-chars (cdr forms)))))
                 (:instance rt-length-of-suffix (start position))))))

(local
 (defthm rt-acl2-form-chars-are-characters
   (implies (rt-acl2-form-inputs-p forms packages current)
            (character-listp (rt-acl2-form-chars forms)))
   :hints (("Goal" :induct (rt-acl2-form-inputs-p forms packages current)
            :in-theory (enable rt-form-word-p)))))

(local
 (defthm rt-reader-consumes-acl2-header
   (let* ((header (rt-form-text nil "in-package" '("ACL2")))
          (stop (len header))
          (end (length text))
          (current (boymoo-checker::visible-current-package "ACL2" packages))
          (field (cons text (cons 0 end))))
     (implies (and current (stringp text) (<= stop end)
                   (equal (rt-suffix text 0) (append header rest)))
              (equal (boymoo-checker::read-next-form field 0 nil packages :event)
                     (boymoo-checker::read-next-form field stop current packages :event))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-printed-raw-form
                             (start 0) (end (length text)) (package nil) (current nil)
                             (mode :event) (word "in-package") (args '("ACL2"))))
            :expand ((boymoo-checker::read-next-form
                      (cons text (cons 0 (length text))) 0 nil packages :event))
            :in-theory (e/d (rt-atom-readable-p)
                            (boymoo-checker::read-raw-form boymoo-checker::read-next-form
                             boymoo-checker::visible-current-package length))
            :do-not-induct t))))

(local
 (defthm rt-printed-acl2-text-data
   (let* ((text (rt-printed-acl2-text forms))
          (header (rt-form-text nil "in-package" '("ACL2")))
          (body (cons #\Newline (rt-acl2-form-chars forms))))
     (implies (rt-acl2-form-inputs-p forms packages current)
              (and (stringp text)
                   (<= (len header) (length text))
                   (equal (rt-suffix text 0) (append header body)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (length rt-printed-acl2-text)
                                  (rt-acl2-form-chars rt-acl2-form-inputs-p))
            :do-not-induct t))))

; The initial package switch sets ACL2 as the context for all the forms.
(defthm rt-read-printed-acl2-text
  (let* ((text (rt-printed-acl2-text forms))
         (current (boymoo-checker::visible-current-package "ACL2" packages)))
    (implies (and current (rt-acl2-form-inputs-p forms packages current))
             (equal (rt-read-acl2-forms
                     (cons text (cons 0 (length text))) 0 packages nil (+ 1 (len forms)))
                    (rt-acl2-form-results forms current))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-printed-acl2-text-data
                            (current (boymoo-checker::visible-current-package "ACL2" packages)))
                 (:instance rt-reader-consumes-acl2-header
                            (text (rt-printed-acl2-text forms))
                            (rest (cons #\Newline (rt-acl2-form-chars forms))))
                 (:instance rt-suffix-after-prefix
                            (text (rt-printed-acl2-text forms)) (start 0)
                            (prefix (rt-form-text nil "in-package" '("ACL2")))
                            (rest (cons #\Newline (rt-acl2-form-chars forms))))
                 (:instance rt-read-printed-acl2-forms
                            (text (rt-printed-acl2-text forms)) (start 0)
                            (position (len (rt-form-text nil "in-package" '("ACL2"))))
                            (current (boymoo-checker::visible-current-package "ACL2" packages))
                            (fuel (+ 1 (len forms))))
                 (:instance rt-read-forms-with-same-first-step
                            (field (cons (rt-printed-acl2-text forms)
                                         (cons 0 (length (rt-printed-acl2-text forms)))))
                            (position 0) (current nil) (fuel (+ 1 (len forms)))
                            (next-position (len (rt-form-text nil "in-package" '("ACL2"))))
                            (next-current (boymoo-checker::visible-current-package "ACL2" packages))))
           :in-theory (disable boymoo-checker::read-next-form rt-read-acl2-forms
                               boymoo-checker::visible-current-package rt-acl2-form-inputs-p
                               rt-acl2-form-results rt-acl2-form-chars length)
           :do-not-induct t)))
