; Collect the inputs to the rules and the clauses they conclude. The
; checker supplies term resolution, rule application and admission.

(in-package "ACL2")

(program)

(defun steps-next-id (records)
  (+ 1 (or (caar records) 0)))

(mutual-recursion
 (defun steps-deduction (form context outer world room records)
   (if (consp form)
       (steps-premises (car form) (cdr form)
                       (boymoo-checker::rule-premise-count (car form))
                       nil nil context outer world room records)
     (let* ((result (boymoo-checker::check-atomic-deduction form context world room))
            (relative (posp form))
            (record (list (steps-next-id records)
                          (if relative :relative :cite)
                          (and (not relative) (list form))
                          (and relative (list (nth (1- form) outer)))
                          (caar result))))
       (assert$ result (mv result (cons record records))))))

 (defun steps-premises (tag forms count premises ids context outer world room records)
   (if (zp count)
       (let* ((resolved (boymoo-checker::resolve-rule-operands tag forms context))
              (operands (car resolved))
              (result (and resolved
                           (boymoo-checker::charge-proof-clause
                            (boymoo-checker::apply-rule tag (reverse premises) operands
                                                        (car context) world room)
                            room)))
              (record (list (steps-next-id records) tag operands (reverse ids) (caar result))))
         (assert$ result (mv result (cons record records))))
     (mv-let (result records)
       (steps-deduction (car forms) context outer world room records)
       (steps-premises tag (cdr forms) (1- count) (cons (car result) premises)
                       (cons (caar records) ids) context outer world (cdr result) records)))))

(defun steps-sequence (forms goal history outer symbols world room records)
  (mv-let (result records)
    (steps-deduction (car forms) (list* goal history symbols) outer world room records)
    (if (consp (cdr forms))
        (steps-sequence (cdr forms) goal
                        (boymoo-checker::random-access-cons (car result) history)
                        (cons (caar records) outer) symbols world (cdr result) records)
      (assert$ (boymoo-checker::deduction-proves-goal-p result goal)
               (list goal (reverse records))))))

(defun steps-proof (proof goal world)
  (let ((room (boymoo-checker::proof-limit)))
    (cond ((and (consp proof) (eql (car proof) 11))
           (steps-sequence (cddr proof) goal nil nil (cadr proof) world room nil))
          ((and (consp proof) (not (natp (car proof))))
           (steps-sequence proof goal nil nil nil world room nil))
          (t (steps-sequence (list proof) goal nil nil nil world room nil)))))

(defun steps-obligations (proofs goals world)
  (if (endp goals)
      (assert$ (endp proofs) nil)
    (assert$ (consp proofs)
             (cons (steps-proof (car proofs) (car goals) world)
                   (steps-obligations (cdr proofs) (cdr goals) world)))))

(defun steps-count-obligations (indices variable goals world)
  (if (endp goals)
      nil
    (let* ((index (car indices))
           (fact (car (boymoo-checker::lookup-ground-clause (- index) world)))
           (bindings (list (cons 'x variable)))
           (instance (boymoo-checker::substitute-clause fact bindings)))
      (assert$
       (boymoo-checker::check-ground-certificate index variable (car goals) world)
       (cons (list (car goals) (list (list 1 :cite (list index) nil fact)
                                    (list 2 2 (list 'x variable) '(1) instance)))
             (steps-count-obligations (or (cdr indices) indices) variable (cdr goals) world))))))

(defun steps-measures (pending data world)
  (car (boymoo-checker::validated-measures
        data (boymoo-checker::statement-definitions pending) nil world)))

(defun steps-by (data pending world)
  (let* ((parts (boymoo-checker::split-entry-operands
                 data (boymoo-checker::obligation-count-inputs pending) nil))
         (prepared (boymoo-checker::prepare-obligations pending (car parts) world))
         (arguments (if (eq (car pending) :define)
                        (steps-measures pending (car parts) world)
                      (car parts))))
    (assert$ prepared
             (list arguments (steps-obligations (cdr parts) (cdr prepared) (car prepared))))))

(defun steps-count (group pending world)
  (let* ((selector (caadr group))
         (formals (boymoo-checker::definition-formals
                   (car (boymoo-checker::statement-definitions pending))))
         (variable (nth (1- selector) formals))
         (data (list selector))
         (prepared (boymoo-checker::prepare-obligations pending data world)))
    (assert$ prepared
             (list (steps-measures pending data world)
                   (steps-count-obligations (car group) variable (cdr prepared) (car prepared))))))

; Records are (SOURCE NUMBER EVENT DETAIL). A fixed event or local
; definition records its pending status. A proving entry records its
; measures or witnesses and its ordered proofs. A lemma records its proof.

(defun steps-proof-source (origin)
  (if (boymoo-checker::library-origin-p origin) :library-proofs :proofs))

(defun steps-entry (main local proof-cursor world records)
  (let* ((origin (boymoo-checker::pending-origin main))
         (source (steps-proof-source origin))
         (pending (boymoo-checker::pending-entry-form main local))
         (cursor (car proof-cursor))
         (groups (cdr proof-cursor)))
    (if groups
        (let* ((group (car groups))
               (detail (steps-count group pending world))
               (next (boymoo-checker::check-count-entry group pending world))
               (rest (cons cursor (boymoo-checker::advance-count-groups groups)))
               (record (list source (boymoo-checker::cursor-previous-number cursor) '(:c) detail)))
          (assert$ next
                   (if local
                       (steps-entry main nil rest next (cons record records))
                     (mv next rest (cons record records)))))
      (let* ((read (boymoo-checker::read-cursor-form cursor world :proof))
             (number (boymoo-checker::cursor-form-number cursor)))
        (cond
         ((consp read)
          (let* ((next-cursor (boymoo-checker::advance-cursor cursor read))
                 (rest (list next-cursor))
                 (form (car read))
                 (word (car form)))
            (case word
              (:count
               (steps-entry main local
                            (cons next-cursor (boymoo-checker::read-count-groups (cdr form) nil))
                            world records))
              ((:lemma :define :choose)
               (let* ((next (boymoo-checker::admit-local-entry form world))
                      (detail (if (eq word :lemma)
                                  (steps-proof (caddr form) (cdddr form) world)
                                (and (cdr next) t)))
                      (record (list source number form detail)))
                 (assert$ (and next (not local))
                          (steps-entry main (cdr next) rest (car next) (cons record records)))))
              ((:by :skip)
               (let* ((detail (and (eq word :by) (steps-by (cdr form) pending world)))
                      (next (boymoo-checker::check-direct-entry form main local world))
                      (record (list source number (list word) detail)))
                 (assert$ next
                          (if local
                              (steps-entry main nil rest next (cons record records))
                            (mv next rest (cons record records))))))
              (otherwise (assert$ nil (mv nil nil nil))))))
         (t
          (assert$ (and read (not local) (boymoo-checker::library-origin-p origin))
                   (mv (boymoo-checker::skip-statement pending t world)
                       (list (boymoo-checker::exhausted-cursor cursor))
                       (cons (list source 0 '(:skip) nil) records)))))))))

(defun steps-fixed (cursor proof-cursor origin world records)
  (let ((read (boymoo-checker::read-cursor-form cursor world :event)))
    (if (consp read)
        (let* ((event (car read))
               (form (boymoo-checker::native-event-data event world))
               (prepared (boymoo-checker::prepare-statement event origin world))
               (pending (cdr prepared))
               (number (boymoo-checker::cursor-form-number cursor))
               (source (if (boymoo-checker::library-origin-p origin) :library :statements))
               (next (boymoo-checker::advance-cursor cursor read))
               (record (list source number (if (eq (car form) :verify-termination)
                                              (append form (list pending))
                                            form)
                             (and pending t)))
               (records (if (boymoo-checker::repeated-statement-p form event world)
                            records
                          (cons record records))))
          (assert$ prepared
                   (if pending
                       (mv-let (world proof-cursor records)
                         (steps-entry (list* pending number origin)
                                      nil proof-cursor (car prepared) records)
                         (steps-fixed next proof-cursor origin world records))
                     (steps-fixed next proof-cursor origin (car prepared) records))))
      (assert$ (and read (consp (boymoo-checker::finish-fixed-input proof-cursor origin world)))
               (mv world records)))))

(defun steps-field (text)
  (list* text 0 (length text)))

(defun steps-records (ground library statements proofs library-proofs audit)
  (let* ((world (boymoo-checker::check-ground-theory
                 (boymoo-checker::start-cursor (steps-field ground))
                 (boymoo-checker::initial-world)))
         (origin (if audit :initial-library :library)))
    (assert$ world
             (mv-let (world records)
               (steps-fixed (boymoo-checker::start-cursor (steps-field library))
                            (list (boymoo-checker::start-cursor (steps-field library-proofs)))
                            origin world nil)
               (mv-let (world records)
                 (steps-fixed (boymoo-checker::start-cursor (steps-field statements))
                              (list (boymoo-checker::start-cursor (steps-field proofs)))
                              :statements world records)
                 (cons (boymoo-checker::format-check-result world) (reverse records)))))))

; A trace stores each cons once, after its children. A symbol record stores
; its package and name separately so the reader needs no package context.

(defun steps-symbol-part (text)
  (coerce (reverse (bm-obj text nil)) 'string))

(defun steps-atom-text (x)
  (if (symbolp x)
      (concatenate 'string "(symbol "
                   (steps-symbol-part (boymoo-checker::input-symbol-package x)) " "
                   (steps-symbol-part (boymoo-checker::input-symbol-name x)) ")")
    (concatenate 'string "(atom " (steps-symbol-part x) ")")))

(defun steps-write-object (x ids n channel state)
  (declare (xargs :stobjs state))
  (let ((hit (hons-get x ids)))
    (if hit
        (mv (cdr hit) ids n state)
      (if (atom x)
          (let* ((state (princ$ (steps-atom-text x) channel state))
                 (state (newline channel state)))
            (mv n (hons-acons x n ids) (+ n 1) state))
        (mv-let (a ids n state)
          (steps-write-object (car x) ids n channel state)
          (mv-let (d ids n state)
            (steps-write-object (cdr x) ids n channel state)
            (let* ((state (princ$ "(pair " channel state))
                   (state (princ$ a channel state))
                   (state (princ$ #\Space channel state))
                   (state (princ$ d channel state))
                   (state (princ$ #\) channel state))
                   (state (newline channel state)))
              (mv n (hons-acons x n ids) (+ n 1) state))))))))

(defun steps-read-bytes (channel acc state)
  (declare (xargs :stobjs state))
  (mv-let (byte state)
    (read-byte$ channel state)
    (if byte
        (steps-read-bytes channel (cons (code-char byte) acc) state)
      (mv (coerce (reverse acc) 'string) state))))

(defun steps-read-file (name state)
  (declare (xargs :stobjs state))
  (mv-let (channel state)
    (open-input-channel name :byte state)
    (if (not channel)
        (mv nil state)
      (mv-let (text state)
        (steps-read-bytes channel nil state)
        (let ((state (close-input-channel channel state)))
          (mv text state))))))

(defun steps-trace (ground library statements proofs library-proofs audit output state)
  (declare (xargs :stobjs state))
  (mv-let (g state) (steps-read-file ground state)
    (mv-let (l state) (steps-read-file library state)
      (mv-let (s state) (steps-read-file statements state)
        (mv-let (p state) (steps-read-file proofs state)
          (mv-let (lp state) (steps-read-file library-proofs state)
            (if (not (and g l s p lp))
                (er soft 'steps-trace "An input could not be read.")
              (let ((data (hons-copy (steps-records g l s p lp audit))))
                (mv-let (channel state)
                  (open-output-channel output :character state)
                  (if (not channel)
                      (er soft 'steps-trace "The trace could not be opened.")
                    (mv-let (root ids n state)
                      (steps-write-object data nil 0 channel state)
                      (declare (ignore n))
                      (prog2$ (fast-alist-free ids)
                              (let* ((state (princ$ "(root " channel state))
                                     (state (princ$ root channel state))
                                     (state (princ$ #\) channel state))
                                     (state (newline channel state))
                                     (state (close-output-channel channel state)))
                                (value :done))))))))))))))
