(in-package "BOYMOO-ISA")

; Each frame contains a name, instruction bytes, comparison masks, a
; scratch address, the observed signal, and both complete snapshots.
(defconst *x64-depth-frame-size* 672)

; These probe modes agree with the low three bits of the host interpretation field.
(defconst *x64-depth-rotation* 1)
(defconst *x64-depth-read-from-zero* 2)
(defconst *x64-depth-write-to-read-only* 3)
(defconst *x64-depth-cross-source-edge* 4)

; This function reads a little-endian word at OFFSET.
(defun x64-depth-word (text offset)
  (bits-le-value (x64-string-octets text offset 8 nil)))

; This function reads the test name from its fixed-size field.
(defun x64-depth-name-length (text offset left)
  (declare (xargs :measure (nfix left)))
  (if (or (zp left) (equal (char-code (char text offset)) 0))
      0
    (1+ (x64-depth-name-length text (1+ offset) (1- left)))))

; This function reads the sixteen saved register values.
(defun x64-depth-registers (text offset left reversed)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (revappend reversed nil)
    (x64-depth-registers text (+ 8 offset) (1- left)
                         (cons (x64-depth-word text offset) reversed))))

; This function lists every differing register in the comparison mask.
(defun x64-depth-register-differences (index observed mask s)
  (declare (xargs :measure (acl2-count observed)))
  (if (consp observed)
      (let* ((actual (x64-reg index s))
             (expected (car observed))
             (rest (x64-depth-register-differences (1+ index) (cdr observed) mask s)))
        (if (and (equal (bits-bit index mask) 1) (not (equal actual expected)))
            (cons (list :register index expected actual) rest)
          rest))
    nil))

; This function gives the first mismatched byte, with its scratch offset.
(defun x64-depth-byte-difference (index observed actual)
  (declare (xargs :measure (acl2-count observed)))
  (if (consp observed)
      (if (equal (car observed) (car actual))
          (x64-depth-byte-difference (1+ index) (cdr observed) (cdr actual))
        (list :byte index (car observed) (car actual)))
    nil))

; These are signal numbers delivered by the Rosetta host.
(defun x64-depth-observed-reason (signal interpretation)
  (case signal
    (0 nil)
    (8 :divide-error)
    (4 :undefined-instruction)
    ((10 11) (cond ((or (equal interpretation *x64-depth-read-from-zero*)
                       (equal interpretation *x64-depth-cross-source-edge*))
                   :read-fault)
                  ((equal interpretation *x64-depth-write-to-read-only*) :write-fault)
                  (t :host-memory-fault)))
    (otherwise :host-signal)))

; Map the readable bytes of the guarded page involved in an access.
(defun x64-depth-map-guarded-bytes (interpretation readable s)
  (cond
   ((equal interpretation *x64-depth-write-to-read-only*)
    (x64-set-mem (mem-map (x64-reg 13 s) 8 1 (x64-mem s)) s))
   ((and (equal interpretation *x64-depth-cross-source-edge*) (posp readable))
    (let* ((src (x64-reg 6 s))
           (base (if (equal (x64-flag 10 s) 1) (- (+ src 1) readable) src)))
      (x64-set-mem (mem-map base readable 1 (x64-mem s)) s)))
   (t s)))

; Check that an observed register change lies in the instruction's write set.
(defun x64-depth-register-target-difference (index values mask instruction initial)
  (declare (xargs :measure (acl2-count values)))
  (if (consp values)
      (if (and (equal (bits-bit index mask) 1)
               (not (equal (car values) (x64-reg index initial)))
               (not (x64-instruction-register-target-p index instruction initial)))
          (list :register-write-set index)
        (x64-depth-register-target-difference (1+ index) (cdr values) mask
                                              instruction initial))
    nil))

; Check that an observed byte change lies in the instruction's write set.
(defun x64-depth-byte-target-difference (address before after instruction length initial)
  (declare (xargs :measure (acl2-count before)))
  (if (consp before)
      (if (and (not (equal (car before) (car after)))
               (not (x64-instruction-byte-target-p address instruction length initial)))
          (list :byte-write-set address)
        (x64-depth-byte-target-difference (1+ address) (cdr before) (cdr after)
                                          instruction length initial))
    nil))

; This function compares the state recorded when a probe finishes or faults.
(defun x64-depth-observation-differences (text offset instruction length initial s)
  (let* ((pc (x64-depth-word text (+ offset 408)))
         (mask (x64-depth-word text (+ offset 88)))
         (flags (bits-and 22 mask (x64-depth-word text (+ offset 400))))
         (actual-flags (bits-and 22 mask (x64-rflags s)))
         (reg-mask (x64-depth-word text (+ offset 96)))
         (registers (x64-depth-registers text (+ offset 272) 16 nil))
         (scratch (x64-depth-word text (+ offset 104)))
         (memory (x64-string-octets text (+ offset 544) 128 nil))
         (mismatch (x64-depth-byte-difference
                    0 memory (mem-read-bytes scratch 128 (x64-mem s))))
         (diff (x64-depth-register-differences 0 registers reg-mask s))
         ; A 16-bit bit scan with a zero source still preserves the bits above AX.
         (observed-upper (ash (car registers) -16))
         (actual-upper (ash (x64-reg 0 s) -16))
         (diff (if (and (equal reg-mask #xfffe)
                        (equal (cadr instruction) 16)
                        (not (equal observed-upper actual-upper)))
                   (cons (list :rax-above-ax observed-upper actual-upper) diff)
                 diff))
         (diff (if (equal pc (x64-rip s)) diff
                 (cons (list :rip pc (x64-rip s)) diff)))
         (diff (if (equal flags actual-flags) diff
                 (cons (list :flags flags actual-flags mask) diff)))
         (changed (bits-and 22 mask (logxor flags (x64-rflags initial))))
         (unwritten (bits-and 22 changed (bits-not 22 (x64-instruction-flag-mask instruction initial))))
         (diff (if (equal unwritten 0) diff (cons (list :flag-write-set unwritten) diff)))
         (reg-target (x64-depth-register-target-difference 0 registers reg-mask instruction initial))
         (byte-target (x64-depth-byte-target-difference
                       scratch (x64-string-octets text (+ offset 416) 128 nil)
                       memory instruction length initial))
         (diff (if reg-target (cons reg-target diff) diff))
         (diff (if byte-target (cons byte-target diff) diff)))
    (if mismatch (cons mismatch diff) diff)))

; This function runs the captured instruction from its saved pre-state.
(defun x64-depth-difference (text offset)
  (let* ((code (x64-string-octets text (+ offset 72) (x64-depth-word text (+ offset 64)) nil))
         (pc (x64-depth-word text (+ offset 264)))
         (registers (x64-depth-registers text (+ offset 128) 16 nil))
         (flags (x64-depth-word text (+ offset 256)))
         (scratch (x64-depth-word text (+ offset 104)))
         (memory (x64-string-octets text (+ offset 416) 128 nil))
         (mode (x64-depth-word text (+ offset 120)))
         (interpretation (bits-u 3 mode))
         (initial (x64-probe-start (list pc code registers flags scratch memory)))
         (initial (x64-depth-map-guarded-bytes interpretation (ash mode -3) initial))
         (s (x64-step initial))
         (signal (x64-depth-word text (+ offset 112)))
         (expected (if (equal interpretation *x64-depth-rotation*) :unsupported-instruction
                     (x64-depth-observed-reason signal interpretation)))
         (stop (x64-stop s)))
    (mv-let (status instruction length) (x64-decode code)
      (let ((diff
             (cond ((not (eq stop expected)) (list (list :stop expected stop signal)))
                   ((equal interpretation *x64-depth-rotation*) nil)
                   ((not (eq status :ok)) (list (list :decode status)))
                   ((not (iff (x64-instruction-safe-p instruction length initial)
                              (null expected)))
                    (list (list :safety expected)))
                   (t (x64-depth-observation-differences
                       text offset instruction length initial s)))))
        (and diff (cons code diff))))))

; This loop checks complete frames and accumulates their differences.
(defun x64-depth-check-frames (text offset left passed differences)
  (declare (xargs :measure (nfix left)))
  (cond
   ((zp left) (mv passed differences))
   ((< left *x64-depth-frame-size*) (mv passed (cons (list :truncated-frame left) differences)))
   (t
    (let* ((diff (x64-depth-difference text offset))
           (name (if diff (subseq text offset (+ offset (x64-depth-name-length text offset 64)))
                   "")))
      (x64-depth-check-frames text (+ offset *x64-depth-frame-size*)
                              (- left *x64-depth-frame-size*)
                              (if diff passed (1+ passed))
                              (if diff (cons (cons name diff) differences) differences))))))

; This function gives the difference report in probe order.
(defun x64-depth-report-lines (differences reversed)
  (if (consp differences)
      (x64-depth-report-lines (cdr differences)
                             (cons #\Newline
                                   (revappend (coerce (x64-audit-show (car differences)) 'list)
                                              reversed)))
    (coerce (revappend reversed nil) 'string)))

; This entry compares the compiled theory with the recorded observations.
(defun x64-depth-main (text)
  (mv-let (passed differences) (x64-depth-check-frames text 0 (length text) 0 nil)
    (concatenate 'string
                 "observations matched " (x64-audit-number passed)
                 " discrepancies " (x64-audit-number (len differences))
                 (string #\Newline)
                 (x64-depth-report-lines (revappend differences nil) nil))))
