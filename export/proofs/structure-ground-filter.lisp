(in-package "ACL2")

(include-book "structure-items")

; A supplying statement survives the ground filter unless it is a ground
; declaration.  Only recognized statement kinds can supply a name.

(defthm structure-supplying-form-has-a-statement-word
  (implies (structure-form-supplies-p name form)
           (member-equal (car form)
                         '("package" "hidden-package" "define" "constrain"
                           "choose" "theorem" "axiom" "reserve"))))

(defun structure-first-supplying-form (name forms)
  (cond ((endp forms) nil)
        ((structure-form-supplies-p name (car forms)) (car forms))
        (t (structure-first-supplying-form name (cdr forms)))))

(defthm structure-first-supplying-form-is-a-member
  (implies (structure-forms-supply-p name forms)
           (and (member-equal (structure-first-supplying-form name forms) forms)
                (structure-form-supplies-p name (structure-first-supplying-form name forms))))
  :hints (("Goal" :induct (structure-first-supplying-form name forms)
                  :in-theory (disable structure-form-supplies-p))))

(defthm structure-member-form-supplies
  (implies (and (member-equal form forms) (structure-form-supplies-p name form))
           (structure-forms-supply-p name forms))
  :hints (("Goal" :induct (member-equal form forms)
                  :in-theory (disable structure-form-supplies-p)))
  :rule-classes nil)

(defthm structure-library-order-preserves-supplying-form
  (implies (structure-forms-supply-p name statements)
           (structure-forms-supply-p name (car (bx-library-order statements))))
  :hints (("Goal" :in-theory (disable bx-library-order structure-form-supplies-p
                                      structure-first-supplying-form structure-forms-supply-p
                                      structure-supplying-form-has-a-statement-word)
                  :use ((:instance structure-library-order-keeps-form
                                   (form (structure-first-supplying-form name statements)))
                        (:instance structure-member-form-supplies
                                   (form (structure-first-supplying-form name statements))
                                   (forms (car (bx-library-order statements))))
                        (:instance structure-supplying-form-has-a-statement-word
                                   (form (structure-first-supplying-form name statements)))))))

(defun structure-library-ground-supplies-p (name ground-fns)
  (if (stringp name)
      (member-equal name *structure-ground-packages*)
    (or (member-eq name '(t nil))
        (member-equal name ground-fns)
        (member-equal name *structure-ground-axioms*))))

(defthm structure-ground-filter-of-cons
  (equal (bx-not-ground (cons form rest) ground-fns)
         (append (bx-not-ground (list form) ground-fns)
                 (bx-not-ground rest ground-fns)))
  :hints (("Goal" :in-theory (e/d (bx-not-ground) (bx-introduced subsetp-equal))))
  :rule-classes nil)

(local (defthm structure-ground-member-of-subset
         (implies (and (subsetp-equal part whole) (member-equal name part))
                  (member-equal name whole))))

(defthm structure-supplied-name-of-ground-definition
  (implies (and (equal (car form) "define")
                (structure-event-form-supplies-p name form)
                (subsetp-equal (bx-introduced form) ground-fns))
           (member-equal name ground-fns))
  :hints (("Goal"
           :use ((:instance structure-ground-member-of-subset
                            (part (strip-cars (cdr (cadr form)))) (whole ground-fns)))
           :in-theory (e/d (bx-introduced)
                           (subsetp-equal structure-ground-member-of-subset))))
  :rule-classes nil)

(defthm structure-ground-filter-keeps-supplying-form
  (implies (and (structure-event-form-supplies-p name form)
                (not (structure-library-ground-supplies-p name ground-fns)))
           (equal (bx-not-ground (list form) ground-fns) (list form)))
  :hints (("Goal"
           :use ((:instance structure-supplied-name-of-ground-definition))
           :in-theory (disable bx-introduced subsetp-equal))))

(defthm structure-event-form-coverage-of-append
  (iff (structure-event-forms-supply-p name (append a b))
       (or (structure-event-forms-supply-p name a)
           (structure-event-forms-supply-p name b)))
  :hints (("Goal" :in-theory (disable structure-event-form-supplies-p))))

(defthm structure-library-filter-keeps-name
  (implies (and (structure-event-forms-supply-p name forms)
                (not (structure-library-ground-supplies-p name ground-fns)))
           (structure-event-forms-supply-p name (bx-not-ground forms ground-fns)))
  :hints (("Goal" :induct (structure-event-forms-supply-p name forms)
                  :in-theory (disable structure-event-form-supplies-p
                                      structure-library-ground-supplies-p bx-not-ground))
          ("Subgoal *1/1" :in-theory (enable bx-not-ground))
          ("Subgoal *1/2"
           :use ((:instance structure-ground-filter-of-cons (form (car forms)) (rest (cdr forms)))))))
