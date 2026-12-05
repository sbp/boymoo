; Compare the exporter bytes with the native data and their printed forms.

(in-package "ACL2")

(f-put-global 'rt-startup-packages (global-val 'known-package-alist (w state)) state)
(include-book "std/strings/pretty" :dir :system :uncertified-okp nil)
(f-put-global 'rt-book-packages (global-val 'known-package-alist (w state)) state)

(ld "checker-package.lsp" :ld-error-action :error)
(include-book "round-trip-native" :uncertified-okp nil :skip-proofs-okp nil :ttags nil)
(ld (concatenate 'string (@ rt-root) "checks/acl2-read.lsp") :ld-error-action :error)
(program)
(set-guard-checking nil)

(defun rt-export-test-install (name imports hidden world)
  (boymoo-checker::install-startup-package
   name (rt-datum-form imports) hidden
   (boymoo-checker::native-input-package-anchor name) world))

(defun rt-export-test-world (entries world)
  (if (endp entries)
      world
    (let ((entry (car entries)))
      (rt-export-test-world
       (cdr entries)
       (rt-export-test-install (package-entry-name entry) (package-entry-imports entry)
                               (package-entry-hidden-p entry) world)))))

(defun rt-export-test-check (field position world current forms count)
  (let* ((packages (boymoo-checker::world-packages world))
         (parsed (boymoo-checker::read-raw-form field position current packages :event))
         (form (and (consp parsed) (car parsed))))
    (cond
     ((eq parsed t) (if (endp forms) count (cons :early-end count)))
     ((not (consp parsed)) (cons :unreadable (1+ count)))
     ((eq (car form) :in-package)
      (let ((next (boymoo-checker::read-current-package (cdr form) packages)))
        (if next
            (rt-export-test-check field (cdr parsed) world next forms count)
          (cons :current-package (1+ count)))))
     ((endp forms) (cons :extra-form (1+ count)))
     (t
      (let* ((expected (car forms))
             (word (car expected))
             (args (cdr expected))
             (tag (car (boymoo-checker::event-word word)))
             (canonical (bm-form word args))
             (bare (bm-form-in "ACL2" word args))
             (acl2-current (boymoo-checker::visible-current-package "ACL2" packages)))
        (cond
         ((not (and (equal form (cons tag (rt-datum-form args)))
                    (equal args (rt-native-datum (cdr form)))
                    (equal (boymoo-checker::read-raw-form
                            (cons canonical (cons 0 (length canonical)))
                            0 nil packages :event)
                           (cons form (length canonical)))
                    (equal (boymoo-checker::read-raw-form
                            (cons bare (cons 0 (length bare)))
                            0 acl2-current packages :event)
                           (cons form (length bare)))))
          (list :different (1+ count) word))
         ((eq tag :defpkg)
          (rt-export-test-check
           field (cdr parsed)
           (rt-export-test-install (car args) (cadr (cadr args))
                                   (and (consp (cddr args)) (car (cddddr args))) world)
           current (cdr forms) (1+ count)))
         (t
          (rt-export-test-check field (cdr parsed) world current (cdr forms) (1+ count)))))))))

(defun rt-export-test-file (file packages state)
  (declare (xargs :stobjs state))
  (let ((text (read-file-into-string file))
        (forms (bm-acl2-read-text file)))
    (cond ((not (stringp text)) :missing-bytes)
          ((not (consp forms)) (cons :native-forms forms))
          ((assoc-eq :error forms) (assoc-eq :error forms))
          (t (rt-export-test-check
              (cons text (cons 0 (length text))) 0
              (rt-export-test-world packages nil)
              nil forms 0)))))

(assert-event
 (let* ((file (@ rt-bare-library))
        (result (and file (rt-export-test-file file (@ rt-startup-packages) state))))
   (if file
       (prog2$ (cw "~%ROUND-TRIP-FORMS bare-library ~x0~%" result) (posp result))
     t)))
(value-triple (and (@ rt-bare-library) (cw "~%ROUND-TRIP-OK bare-library~%")))

(assert-event
 (let* ((file (@ rt-bare-book))
        (result (and file (rt-export-test-file file (@ rt-book-packages) state))))
   (if file
       (prog2$ (cw "~%ROUND-TRIP-FORMS bare-book ~x0~%" result) (posp result))
     t)))
(value-triple (and (@ rt-bare-book) (cw "~%ROUND-TRIP-OK bare-book~%")))
