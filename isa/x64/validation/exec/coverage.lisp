(in-package "BOYMOO-ISA")

(local
 (in-theory (disable x64-step x64-decode x64-string-octets mem-map
                     mem-write mem-write-bytes
                     boymoo-compiler::x64-checked boymoo-compiler::x64-assemble
                     boymoo-compiler::x64-layout-items boymoo-compiler::x64-write)))

; This function initializes the registers to distinct small addresses.
(defun x64-audit-registers (left s)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      s
    (let* ((n (1- left))
           (value (case n
                    (4 #x302000) (5 #x302008)
                    (6 #x303020) (7 #x303100)
                    (otherwise (+ #x1000000 (ash n 12))))))
      (x64-audit-registers n (x64-set-reg n value s)))))

; This state gives stack and string instructions valid data addresses.
(defun x64-audit-base-state ()
  (let* ((mem (mem-map #x301000 #x4000 3 (mem-empty)))
         (mem (mem-write #x302000 8 #x1000 mem))
         (env (linux-env-init '(42))))
    (x64-audit-registers 16 (x64-make-state #x400000000000 mem env))))

; This function computes the address used by a decoded data operand.
(defun x64-audit-address (operand next-rip s)
  (let ((base (second operand))
        (index (third operand))
        (scale (fourth operand))
        (displacement (fifth operand)))
    (bits-u 64 (+ (if (eq base :rip) next-rip (x64-reg base s))
                  (* scale (x64-reg index s))
                  displacement))))

; This function supplies data to every explicit memory operand.
(defun x64-audit-map-operands (operands next-rip s)
  (if (consp operands)
      (let* ((operand (car operands))
             (s (if (and (consp operand) (eq (car operand) :m))
                    (let* ((addr (x64-audit-address operand next-rip s))
                           (mem (mem-map addr 8 3 (x64-mem s))))
                      (x64-set-mem (mem-write addr 8 #x40000000 mem) s))
                  s)))
        (x64-audit-map-operands (cdr operands) next-rip s))
    s))

; This function checks one decoded instruction through the fetch path.
(defun x64-audit-step (pc code instruction base)
  (let* ((op (car instruction))
         (s (x64-set-rip pc base))
         (s (case op
              (:rep-movsb (x64-set-reg 1 2 s))
              (:syscall (x64-set-reg 0 60 s))
              (otherwise s)))
         (s (x64-audit-map-operands (cdr instruction) (+ pc (len code)) s))
         (mem (mem-map pc (len code) 5 (x64-mem s)))
         (s (x64-set-mem (mem-write-bytes pc code mem) s))
         (after (x64-step s))
         (stop (x64-stop after)))
    (cond ((eq op :syscall) (and (not (eq stop :exit)) (list :syscall stop)))
          ((and (eq stop :divide-error) (member-eq op '(:div :idiv))) nil)
          (stop (list stop instruction))
          (t nil))))

; This function checks every instruction in an assembled item.
(defun x64-audit-instructions (code pc remaining base)
  (declare (xargs :measure (nfix remaining)
                  :hints (("Goal" :in-theory (disable x64-audit-step)))))
  (cond ((zp remaining) (and (consp code) (list :extra-bytes code)))
        ((atom code) (list :missing-instructions remaining))
        (t
         (mv-let (status instruction length) (x64-decode code)
           (if (and (eq status :ok) (posp length) (<= length (len code)))
               (or (x64-audit-step pc (take length code) instruction base)
                   (x64-audit-instructions (nthcdr length code) (+ pc length)
                                           (1- remaining) base))
             (list status length code))))))

; This function records one success or a complete failure record.
(defun x64-audit-record (case-name code failure stats)
  (if failure
      (list (car stats) (cons (list case-name code failure) (cadr stats)))
    (list (1+ (car stats)) (cadr stats))))

; This function checks disassembled instructions in the source fixtures.
(defun x64-audit-source-cases (cases base stats)
  (declare (xargs :measure (acl2-count cases)))
  (if (consp cases)
      (let* ((item (car cases))
             (code (cadr item))
             (failure (x64-audit-instructions code #x400000000000 1 base)))
        (x64-audit-source-cases (cdr cases) base
                                (x64-audit-record (car item) code failure stats)))
    stats))

; This function checks assembler directives against their expected layout.
(defun x64-audit-layout-cases (cases stats)
  (declare (xargs :measure (acl2-count cases)))
  (if (consp cases)
      (let* ((item (car cases))
             (expected (third item)))
        (mv-let (file end) (boymoo-compiler::x64-assemble (second item) :end)
          (let* ((actual (x64-string-octets file 0 (length file) nil))
                 (failure (and (not (and (equal actual expected)
                                         (equal end (fourth item))))
                               (list :bad-layout end expected))))
            (x64-audit-layout-cases (cdr cases)
                                    (x64-audit-record (car item) actual failure stats)))))
    stats))

; This function assembles a standalone item at a controlled distance from
; its label. It collects the exact byte slice assigned to the item.
(defun x64-audit-assemble (item pad backward)
  (let* ((relative (member-eq (car item) '(:jmp :j :call :lea-label)))
         (target (if relative (nth (1- (len item)) item) :test-target))
         (padding (list :image pad (list (coerce (make-list pad :initial-element #\Space)
                                                'string))))
         (region (list '(:label :test-start) item '(:label :test-end)))
         (target (list :label target))
         (items (if backward (list* target padding region)
                  (append region (list padding target)))))
    (mv-let (length labels reversed) (boymoo-compiler::x64-layout-items items)
      (let ((file (boymoo-compiler::image-string
                   (boymoo-compiler::x64-write reversed length labels nil)))
            (start (boymoo-compiler::a64-offset :test-start labels))
            (end (boymoo-compiler::a64-offset :test-end labels)))
        (x64-string-octets file start (- end start) nil)))))

; This function checks one layout of an instruction emitted by the writer.
(defun x64-audit-one-layout (item pad backward base stats)
  (let* ((code (x64-audit-assemble item pad backward))
         (needed (if (eq (car item) :set) 2 1))
         (failure (x64-audit-instructions code #x400000000000 needed base)))
    (x64-audit-record (list item pad backward) code failure stats)))

; This function checks the emitted instructions of an accepted item.
(defun x64-audit-writer-item (item base stats)
  (if (boymoo-compiler::x64-checked item)
      (let ((stats (x64-audit-one-layout item 0 nil base stats)))
        (if (member-eq (car item) '(:jmp :j :call :lea-label))
            (x64-audit-one-layout item 256 t base
                                  (x64-audit-one-layout item 35 t base
                                                        (x64-audit-one-layout
                                                         item 255 nil base stats)))
          stats))
    stats))

; This function chooses one value per operand kind for a template.
(defun x64-audit-default-operands (signature)
  (if (consp signature)
      (cons (cadr (assoc-eq (car signature) *x64-audit-domains*))
            (x64-audit-default-operands (cdr signature)))
    nil))

; This function varies one operand through its generated domain.
(defun x64-audit-variants (index values item base stats)
  (declare (xargs :measure (acl2-count values)))
  (if (consp values)
      (x64-audit-variants index (cdr values) item base
                           (x64-audit-writer-item (update-nth index (car values) item)
                                                  base stats))
    stats))

; This function varies each operand while the others keep representative values.
(defun x64-audit-template (index signature item base stats)
  (declare (xargs :measure (acl2-count signature)))
  (if (consp signature)
      (let ((stats (x64-audit-variants index
                                      (cdr (assoc-eq (car signature) *x64-audit-domains*))
                                      item base stats)))
        (x64-audit-template (1+ index) (cdr signature) item base stats))
    stats))

; This function varies both registers of a two-register format.
(defun x64-audit-register-pairs (registers item base stats)
  (declare (xargs :measure (acl2-count registers)))
  (if (consp registers)
      (let ((stats (x64-audit-variants 2 (cdr (assoc-eq :register *x64-audit-domains*))
                                      (update-nth 1 (car registers) item) base stats)))
        (x64-audit-register-pairs (cdr registers) item base stats))
    stats))

; This function discovers the accepted signatures and checks their bytes.
(defun x64-audit-writer-cases (specs base accepted operations stats)
  (declare (xargs :measure (acl2-count specs)))
  (if (consp specs)
      (let* ((op (caar specs))
             (signature (cadar specs))
             (item (cons op (x64-audit-default-operands signature))))
        (if (boymoo-compiler::x64-checked item)
            (let* ((stats (if (equal signature '(:register :register))
                              (x64-audit-register-pairs
                               (cdr (assoc-eq :register *x64-audit-domains*)) item base stats)
                            (x64-audit-template 1 signature item base stats)))
                   (stats (if (null signature) (x64-audit-writer-item item base stats) stats)))
              (x64-audit-writer-cases (cdr specs) base (1+ accepted)
                                      (add-to-set-eq op operations) stats))
          (x64-audit-writer-cases (cdr specs) base accepted operations stats)))
    (mv accepted operations stats)))

; Each report gives its success and failure counts and every failed case.
(defun x64-audit-report (name stats)
  (concatenate 'string name " " (x64-audit-number (car stats)) " "
               (x64-audit-number (len (cadr stats))) (string #\Newline)
               (if (cadr stats)
                   (concatenate 'string (x64-audit-show (revappend (cadr stats) nil))
                                (string #\Newline))
                 "")))

; This function forms one primary or extended opcode with a ModRM byte.
; The tail supplies a SIB byte and enough zeros for every modeled field.
(defun x64-audit-opcode-bytes (rex opcode modrm sib)
  (let* ((tail (list* (bits-u 8 opcode) modrm sib '(0 0 0 0 0 0 0 0 0 0 0 0)))
         (tail (if (< opcode 256) tail (cons #x0f tail))))
    (if (< rex 16) (cons (+ #x40 rex) tail) tail)))

; This function accepts documented decoder refusals and executes every
; successful candidate with the instruction's exact decoded byte length.
(defun x64-audit-opcode-result (bytes base)
  (mv-let (status instruction length) (x64-decode bytes)
    (if (eq status :ok)
        (if (and (posp length) (<= length 15))
            (mv (car instruction)
                (x64-audit-step #x400000000000 (take length bytes) instruction base))
          (mv nil (list :length length)))
      (mv nil (and (not (member-eq status '(:unsupported :invalid :overlong :need-more)))
                   (list :unexpected-status status))))))

; This loop varies the presence and bits of REX, opcode, and all ModRM bits.
(defun x64-audit-opcodes (left override base families stats)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (mv families stats)
    (let* ((key (1- left))
           (bytes (x64-audit-opcode-bytes (ash key -17) (bits-field 8 9 key)
                                          (bits-u 8 key) #x24))
           (bytes (if override (cons #x66 bytes) bytes)))
      (mv-let (family failure) (x64-audit-opcode-result bytes base)
        (x64-audit-opcodes key override base (if family (add-to-set-eq family families) families)
                           (if (or family failure)
                               (x64-audit-record key bytes failure stats)
                             stats))))))

; This loop varies all SIB bytes under each displacement width and REX.
(defun x64-audit-sib-cases (left base stats)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      stats
    (let* ((key (1- left))
           (mode (bits-field 8 2 key))
           (bytes (x64-audit-opcode-bytes (ash key -10) #x8b
                                          (+ 4 (* 64 mode)) (bits-u 8 key))))
      (mv-let (family failure) (x64-audit-opcode-result bytes base)
        (x64-audit-sib-cases key base
                             (if (or (equal mode 3) (and (null family) (null failure)))
                                 stats
                               (x64-audit-record key bytes failure stats)))))))

; This function checks a fetch that has fewer bytes than the instruction.
(defun x64-audit-short-prefixes (left name bytes base stats)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      stats
    (let* ((size (1- left))
           (pc (x64-rip base))
           (code (take size bytes))
           (mem (mem-map pc size 4 (x64-mem base)))
           (s (x64-set-mem (mem-write-bytes pc code mem) base))
           (stop (x64-stop (x64-step s)))
           (failure (and (not (eq stop :fetch-fault)) (list :fetch-fault stop))))
      (x64-audit-short-prefixes size name bytes base
                                 (x64-audit-record name code failure stats)))))

; This function checks every proper prefix of the seed's instructions.
(defun x64-audit-truncated-seed (cases base stats)
  (declare (xargs :measure (acl2-count cases)))
  (if (consp cases)
      (let* ((name (caar cases))
             (bytes (cadar cases)))
        (x64-audit-truncated-seed
         (cdr cases) base
         (x64-audit-short-prefixes (len bytes) name bytes base stats)))
    stats))

; This function checks how the machine reports a decoder refusal.
(defun x64-audit-refusal (name code expected base stats)
  (let* ((pc (x64-rip base))
         (mem (mem-map pc (len code) 4 (x64-mem base)))
         (s (x64-set-mem (mem-write-bytes pc code mem) base))
         (after (x64-step s))
         (stop (x64-stop after))
         (failure (and (not (equal after (x64-set-stop expected s)))
                       (list expected stop))))
    (x64-audit-record name code failure stats)))

; This loop checks invalid and unmodelled instructions in both opcode maps.
(defun x64-audit-opcode-refusals (left base stats)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      stats
    (let* ((key (1- left))
           (bytes (x64-audit-opcode-bytes (ash key -9) (bits-u 9 key) 0 #x24)))
      (mv-let (status instruction length) (x64-decode bytes)
        (declare (ignore instruction length))
        (let ((reason (case status
                        (:invalid :undefined-instruction)
                        (:unsupported :unsupported-instruction)
                        (otherwise nil))))
          (x64-audit-opcode-refusals
           key base (if reason (x64-audit-refusal key bytes reason base stats)
                      stats)))))))

; This function selects a REX byte from one seed instruction.
(defun x64-audit-seed-rex (cases)
  (declare (xargs :measure (acl2-count cases)))
  (if (consp cases)
      (let ((byte (caadar cases)))
        (if (and (<= #x40 byte) (<= byte #x4f))
            byte
          (x64-audit-seed-rex (cdr cases))))
    0))

; This entry checks the case groups derived from the three code writers.
(defun x64-audit-coverage-main (input)
  (let ((base (x64-audit-base-state))
        (initial '(0 nil)))
    (cond
      ((equal input "compiler")
       (mv-let (accepted ops stats)
         (x64-audit-writer-cases *x64-audit-writer-specs* base 0 nil initial)
         (concatenate 'string
                      "writer-operations " (x64-audit-number (len ops))
                      " writer-signatures " (x64-audit-number accepted)
                      (string #\Newline)
                      (x64-audit-report "compiler" stats)
                      (x64-audit-report "directives"
                                        (x64-audit-layout-cases *x64-audit-directives* initial)))))
      ((equal input "seed")
       (x64-audit-report "seed" (x64-audit-source-cases *x64-audit-seed* base initial)))
      ((equal input "gamma")
       (x64-audit-report "gamma" (x64-audit-source-cases *x64-audit-gamma* base initial)))
      ((equal input "raw")
       (mv-let (families stats) (x64-audit-opcodes (* 17 512 256) nil base nil initial)
         (concatenate 'string
                      (x64-audit-report "opcode-successes" stats)
                      "opcode-families " (x64-audit-number (len families)) " "
                      (x64-audit-show families) (string #\Newline)
                      (x64-audit-report "sib" (x64-audit-sib-cases (* 17 4 256) base initial))
                      (x64-audit-report "truncated-seed"
                                        (x64-audit-truncated-seed *x64-audit-seed*
                                                                 base initial))
                      (x64-audit-report "refusals"
                                        (x64-audit-opcode-refusals
                                         (* 17 512) base
                                         (x64-audit-refusal :overlong
                                                            (make-list 15 :initial-element
                                                                       (x64-audit-seed-rex
                                                                        *x64-audit-seed*))
                                                            :instruction-length base initial))))))
      ((equal input "override")
       (mv-let (families stats) (x64-audit-opcodes (* 17 512 256) t base nil initial)
         (concatenate 'string
                      (x64-audit-report "opcode-override-successes" stats)
                      "opcode-override-families " (x64-audit-number (len families))
                      (string #\Newline))))
      (t "unknown coverage group"))))
