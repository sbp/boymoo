; The checker's part of the comparison. Read and admit each statement
; with the production cursor and admission functions. Obtain goals from
; the same function that checks the measure operands of a by entry.

(in-package "ACL2")

(program)

(defun tt-field (text)
  (list* text 0 (length text)))

; GIVEN maps each function to the measure in ACL2's world. Read the
; measures in the order of the checker's pending definitions.
(defun tt-measures-for-definitions (definitions given reversed)
  (if (endp definitions)
      (list (reverse reversed))
    (let ((binding (hons-get (caar definitions) given)))
      (and binding
           (tt-measures-for-definitions (cdr definitions) given
                                        (cons (cdr binding) reversed))))))

; A definition record is (NUMBER (:DEFINE . FUNCTION) RESULT). RESULT
; is a clause list or a string explaining why the goals were unavailable.
(defun tt-definition-record (number pending world given)
  (let* ((name (boymoo-checker::statement-primary-name pending))
         (measures (tt-measures-for-definitions
                    (boymoo-checker::statement-definitions pending) given nil))
         (prepared (and measures (boymoo-checker::prepare-measure-goals pending (car measures) world))))
    (list number (cons :define name)
          (cond (prepared (cdr prepared))
                ((not measures) "ACL2 has no measure for a clique member")
                (t "the checker did not prepare the measure goals")))))

; A fixed field is either the initial library audit or a book. The
; comparison gives every pending statement to the checker by skipping its
; certificate, so subsequent statements see the checker admission world.
(defun tt-fixed-records (cursor origin world given reversed)
  (let ((read (boymoo-checker::read-cursor-form cursor world :event))
        (number (boymoo-checker::cursor-form-number cursor)))
    (cond
     ((eq read t) (cons (reverse reversed) world))
     ((and (consp read) (boymoo-checker::cursor-result-advances-p cursor read))
      (let* ((prepared (boymoo-checker::prepare-statement (car read) origin world))
             (pending (cdr prepared)))
        (if prepared
            (tt-fixed-records
             (boymoo-checker::advance-cursor cursor read) origin
             (if pending
                 (boymoo-checker::skip-statement pending (boymoo-checker::library-origin-p origin) (car prepared))
               (car prepared))
             given
             (if (eq (car pending) :define)
                 (cons (tt-definition-record number pending (car prepared) given)
                       reversed)
               reversed))
          (list (reverse (cons (list number :refused "statement admission failed")
                               reversed))))))
     (t (list (reverse (cons (list number :refused "unreadable statement")
                             reversed)))))))

; The ground theory installs definitions directly. Read their bodies in
; source order and ask for the recursive definitions' goals in the
; completed ground world.
(defun tt-ground-records (cursor world ground-world given reversed)
  (let ((read (boymoo-checker::read-cursor-form cursor world :ground)))
    (cond
     ((eq read t) (reverse reversed))
     ((and (consp read) (boymoo-checker::cursor-result-advances-p cursor read))
      (let* ((form (boymoo-checker::native-event-data (car read) world))
             (definitions (and (eq (car form) :define) (boymoo-checker::statement-definitions form)))
             (reversed (if (boymoo-checker::recursive-clique-p definitions (boymoo-checker::row-names definitions))
                           (cons (tt-definition-record (boymoo-checker::cursor-form-number cursor)
                                                       form ground-world given)
                                 reversed)
                         reversed)))
        (tt-ground-records (boymoo-checker::advance-cursor cursor read)
                           (boymoo-checker::load-ground-form (car read) world)
                           ground-world given reversed)))
     (t (reverse (cons (list (boymoo-checker::cursor-form-number cursor) :refused "unreadable ground form")
                       reversed))))))

(defun tt-installed-ground (ground)
  (boymoo-checker::check-ground-theory (boymoo-checker::start-cursor (tt-field ground)) (boymoo-checker::initial-world)))

(defun tt-library-world (ground library)
  (let ((world (tt-installed-ground ground)))
    (if world
        (boymoo-checker::check-input-pair (tt-field library) (tt-field "")
                          :initial-library world)
      "the ground theory could not be read")))

(defun tt-book-records (world book given)
  (if (consp world)
      (list nil nil
            (car (tt-fixed-records (boymoo-checker::start-cursor (tt-field book))
                                   :statements world given nil)))
    (if (stringp world) world "the checker world could not be read")))

(defun tt-all-records (ground library book given)
  (if book
      (tt-book-records (tt-library-world ground library) book given)
    (let ((world (tt-installed-ground ground)))
      (if world
          (list (tt-ground-records (boymoo-checker::start-cursor (tt-field ground))
                                   (boymoo-checker::initial-world) world given nil)
                (car (tt-fixed-records (boymoo-checker::start-cursor (tt-field library))
                                       :initial-library world given nil))
                nil)
        "the ground theory could not be read"))))
