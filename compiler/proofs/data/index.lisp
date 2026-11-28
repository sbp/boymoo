(in-package "BOYMOO-PROOFS")

(include-book "tables")

(logic)
(set-verify-guards-eagerness 0)

(local
 (in-theory (disable boymoo-compiler::index-get boymoo-compiler::index-set
                     boymoo-compiler::symbol-separator data-table-p)))

(defun data-protected-name-p (name)
  (or (assoc-equal name boymoo-compiler::*primitives*)
      (equal name boymoo-compiler::*if-name*)))

(defun data-indexable-definition-p (definition)
  (let ((name (car definition))
        (formals (boymoo-compiler::declaration-list (cadr definition))))
    (and (stringp name) (boymoo-compiler::symbol-separator name)
         (consp (cddr definition)) (not (cdddr definition))
         (or (not formals) (consp formals))
         (not (data-protected-name-p name)))))

; These clauses require each executable check made during the index pass
; to succeed. The seen table belongs to one define form.
(defun data-indexable-definitions-p (items seen)
  (if (atom items)
      (null items)
    (let ((name (caar items)))
      (and (data-indexable-definition-p (car items))
           (if (assoc-equal name boymoo-compiler::*jets*)
               (data-indexable-definitions-p (cdr items) seen)
             (and (not (boymoo-compiler::index-get name seen))
                  (data-indexable-definitions-p
                   (cdr items)
                   (if (consp (cdr items)) (boymoo-compiler::index-set name t seen) seen))))))))

(defun data-definition-candidate (query items)
  (and (not (assoc-equal query boymoo-compiler::*jets*))
       (assoc-equal query items)))

(defun data-definition-arity (definition)
  (and definition (len (boymoo-compiler::declaration-list (cadr definition)))))

(local
 (defthm length-of-definition-formals
   (implies (data-indexable-definition-p definition)
            (equal (length (boymoo-compiler::declaration-list (cadr definition)))
                   (data-definition-arity definition)))))

(local
 (defthm length-of-nonstring
   (implies (not (stringp contents)) (equal (length contents) (len contents)))))

(defthm data-index-definition-form-table-p
  (implies (and (data-indexable-definitions-p items seen) (data-table-p arities 12))
           (data-table-p (mv-nth 1 (boymoo-compiler::index-definition-form
                                     items definitions arities seen)) 12))
  :hints (("Goal" :induct (boymoo-compiler::index-definition-form items definitions arities seen)
                  :in-theory (disable length))))

(defthmd data-index-definition-form-arity
  (implies (and (data-indexable-definitions-p items seen) (data-table-p arities 12)
                (stringp query))
           (equal (boymoo-compiler::index-get
                   query (mv-nth 1 (boymoo-compiler::index-definition-form
                                     items definitions arities seen)))
                  (or (boymoo-compiler::index-get query arities)
                      (data-definition-arity (data-definition-candidate query items)))))
  :hints (("Goal" :induct (boymoo-compiler::index-definition-form items definitions arities seen)
                  :in-theory (disable length))))

(defthmd data-index-definition-form-definition
  (implies (and (data-indexable-definitions-p items seen) (data-table-p arities 12)
                (stringp query))
           (equal (assoc-equal query (car (boymoo-compiler::index-definition-form
                                          items definitions arities seen)))
                  (if (boymoo-compiler::index-get query arities)
                      (assoc-equal query definitions)
                    (or (data-definition-candidate query items) (assoc-equal query definitions)))))
  :hints (("Goal" :induct (boymoo-compiler::index-definition-form items definitions arities seen)
                  :in-theory (disable length))))

(defun data-package-form-kind-p (form)
  (member-equal (car form) '("package" "hidden-package")))

(defun data-indexable-forms-p (forms entry target)
  (if (atom forms)
      (null forms)
    (let* ((form (car forms)) (kind (car form)) (name (cadr form)))
      (cond ((and (equal kind "define") (consp (cddr form)))
             (and (data-indexable-definitions-p (boymoo-compiler::reverse-onto (cddr form) nil) nil)
                  (data-indexable-forms-p (cdr forms) entry target)))
            ((equal kind "attach")
             (and (stringp name) (stringp (caddr form)) (not (consp (cdddr form)))
                  (not (data-protected-name-p name))
                  (not (equal (caddr form) boymoo-compiler::*if-name*))
                  (data-indexable-forms-p (cdr forms) entry target)))
            ((and (data-package-form-kind-p form) (stringp name)
                  (equal (char name 0) #\") (consp (cddr form)) (not (cdddr form))
                  (or (equal (caddr form) boymoo-compiler::*nil-name*) (consp (caddr form))))
             (data-indexable-forms-p (cdr forms) entry target))
            ((and (equal kind "entry") (not entry) (stringp name) (not (cddr form)))
             (data-indexable-forms-p (cdr forms) name target))
            ((and (not target) (equal form '("target" "linux")))
             (data-indexable-forms-p (cdr forms) entry :linux))
            (t nil)))))

; The reader supplies forms in reverse file order. The first match is
; the latest binding. An indexable form defines each of its names once.
(defun data-latest-definition (query forms)
  (if (atom forms)
      nil
    (or (and (equal (caar forms) "define")
             (data-definition-candidate query (boymoo-compiler::reverse-onto (cddar forms) nil)))
        (data-latest-definition query (cdr forms)))))

(defun data-latest-attachment (query forms)
  (if (atom forms)
      nil
    (let ((form (car forms)))
      (if (and (equal (car form) "attach") (equal query (cadr form)))
          (caddr form)
        (data-latest-attachment query (cdr forms))))))

(defun data-package-form-list (forms)
  (if (atom forms)
      nil
    (if (data-package-form-kind-p (car forms))
        (cons (car forms) (data-package-form-list (cdr forms)))
      (data-package-form-list (cdr forms)))))

(local
 (in-theory (disable boymoo-compiler::index-definition-form boymoo-compiler::reverse-onto
                     data-definition-candidate)))

(local
 (defthm data-index-definitions-arity-table
   (implies (and (data-indexable-definitions-p items nil) (data-table-p arities 12))
            (data-table-p (mv-nth 1 (boymoo-compiler::index-definitions items definitions arities)) 12))))

(defthmd data-index-forms-latest-arity
  (implies (and (data-indexable-forms-p forms entry target) (data-table-p arities 12) (stringp query))
           (equal (boymoo-compiler::index-get
                   query (mv-nth 1 (boymoo-compiler::index-forms
                                    forms definitions arities attachments sources packages entry target)))
                  (or (boymoo-compiler::index-get query arities)
                      (data-definition-arity (data-latest-definition query forms)))))
  :hints (("Goal" :induct (boymoo-compiler::index-forms
                            forms definitions arities attachments sources packages entry target)
                  :in-theory (enable data-index-definition-form-arity))))

(defthmd data-index-forms-latest-definition
  (implies (and (data-indexable-forms-p forms entry target) (data-table-p arities 12) (stringp query))
           (equal (assoc-equal query (car (boymoo-compiler::index-forms
                                          forms definitions arities attachments sources packages entry target)))
                  (if (boymoo-compiler::index-get query arities)
                      (assoc-equal query definitions)
                    (or (data-latest-definition query forms) (assoc-equal query definitions)))))
  :hints (("Goal" :induct (boymoo-compiler::index-forms
                            forms definitions arities attachments sources packages entry target)
                  :in-theory (enable data-index-definition-form-arity
                                     data-index-definition-form-definition))))

(defthmd data-index-forms-latest-attachment
  (implies (and (data-indexable-forms-p forms entry target) (data-table-p attachments 12) (stringp query))
           (equal (boymoo-compiler::index-get
                   query (mv-nth 2 (boymoo-compiler::index-forms
                                    forms definitions arities attachments sources packages entry target)))
                  (or (boymoo-compiler::index-get query attachments)
                      (data-latest-attachment query forms))))
  :hints (("Goal" :induct (boymoo-compiler::index-forms
                            forms definitions arities attachments sources packages entry target))))

(defthmd data-index-forms-attachment-sources
  (implies (and (data-indexable-forms-p forms entry target) (data-table-p attachments 12) (stringp query))
           (iff (member-equal query (mv-nth 3 (boymoo-compiler::index-forms
                                               forms definitions arities attachments sources packages entry target)))
                (or (member-equal query sources)
                    (and (not (boymoo-compiler::index-get query attachments))
                         (data-latest-attachment query forms)))))
  :hints (("Goal" :induct (boymoo-compiler::index-forms
                            forms definitions arities attachments sources packages entry target))))

(defthmd data-index-forms-attachment-table-p
  (implies (and (data-indexable-forms-p forms entry target) (data-table-p attachments 12))
           (data-table-p
            (mv-nth 2 (boymoo-compiler::index-forms
                        forms definitions arities attachments sources packages entry target)) 12))
  :hints (("Goal" :induct (boymoo-compiler::index-forms
                            forms definitions arities attachments sources packages entry target))))

(defthmd data-index-forms-package-order
  (implies (data-indexable-forms-p forms entry target)
           (equal (mv-nth 4 (boymoo-compiler::index-forms
                             forms definitions arities attachments sources packages entry target))
                  (boymoo-compiler::reverse-onto (data-package-form-list forms) packages)))
  :hints (("Goal" :induct (boymoo-compiler::index-forms
                            forms definitions arities attachments sources packages entry target)
                  :in-theory (enable boymoo-compiler::reverse-onto))))

(defun data-latest-arities (queries forms)
  (if (atom queries)
      nil
    (cons (cons (car queries) (data-definition-arity (data-latest-definition (car queries) forms)))
          (data-latest-arities (cdr queries) forms))))

(defthmd data-index-forms-arity-agreement
  (implies (and (string-listp queries) (data-indexable-forms-p forms nil nil))
           (proof-index-agrees-p
            (data-latest-arities queries forms)
            (mv-nth 1 (boymoo-compiler::index-forms forms nil nil nil nil nil nil nil))))
  :hints (("Goal" :induct (data-latest-arities queries forms)
                  :in-theory (e/d (data-index-forms-latest-arity) (boymoo-compiler::index-forms)))))
