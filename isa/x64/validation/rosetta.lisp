(in-package "BOYMOO-ISA")

(include-book "../../bits/bits")
(include-book "../run")

(set-verify-guards-eagerness 0)

; Put the recorded register values into the model state in encoding order.
(defun x64-probe-set-registers (n values s)
  (if (consp values)
      (x64-probe-set-registers (+ n 1) (cdr values)
                               (x64-set-reg n (car values) s))
    s))

; Collect the first N general registers followed by TAIL.
(defun x64-probe-read-registers (n s tail)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      tail
    (x64-probe-read-registers (- n 1) s
                              (cons (x64-reg (- n 1) s) tail))))

; Reproduce the recorded PC, register file, flags, instruction and scratch
; range. The program counter starts at the actual address of the instruction.
(defun x64-probe-start (input)
  (let* ((pc (nth 0 input))
         (code (nth 1 input))
         (registers (nth 2 input))
         (flags (nth 3 input))
         (scratch (nth 4 input))
         (data (nth 5 input))
         (mem (mem-map pc (len code) 5 (mem-empty)))
         (mem (mem-map scratch (len data) 3 mem))
         (mem (mem-write-bytes pc code mem))
         (mem (mem-write-bytes scratch data mem))
         (s (x64-set-rflags flags (x64-make-state pc mem nil))))
    (x64-probe-set-registers 0 registers s)))

; Give the first discrepant field, including its observed and modelled values.
; The sample mask selects the flags defined by this instance of the instruction.
(defun x64-probe-difference (sample)
  (let* ((input (nth 1 sample))
         (observed (nth 2 sample))
         (mask (nth 3 sample))
         (s (x64-step (x64-probe-start input)))
         (stop (x64-stop s))
         (expected-stop (and (atom observed) observed))
         (pc (x64-rip s))
         (registers (x64-probe-read-registers 16 s nil))
         (flags (bits-and 64 mask (x64-rflags s)))
         (expected-flags (bits-and 64 mask (nth 2 observed)))
         (data (mem-read-bytes (nth 4 input) (len (nth 5 input)) (x64-mem s))))
    (cond ((not (equal stop expected-stop)) (list :stop expected-stop stop))
          (expected-stop nil)
          ((not (equal pc (nth 0 observed)))
           (list :rip (nth 0 observed) pc))
          ((not (equal registers (nth 1 observed)))
           (list :registers (nth 1 observed) registers))
          ((not (equal flags expected-flags))
           (list :flags expected-flags flags))
          ((not (equal data (nth 3 observed)))
           (list :memory (nth 3 observed) data))
          (t nil))))

; Give the discrepant samples in the order in which the probe ran them.
(defun x64-probe-failures (samples)
  (if (consp samples)
      (let ((diff (x64-probe-difference (car samples)))
            (rest (x64-probe-failures (cdr samples))))
        (if diff
            (cons (cons (caar samples) diff) rest)
          rest))
    nil))

; Give one diagnostic line per discrepant sample.
(defun x64-probe-report-lines (failures)
  (if (consp failures)
      (let* ((failure (car failures))
             (name (car failure))
             (field (cadr failure))
             (detail (if (eq field :stop)
                         (concatenate 'string " " (symbol-name (cadddr failure)))
                       "")))
        (concatenate 'string name " " (symbol-name field) detail
                     (string #\Newline)
                     (x64-probe-report-lines (cdr failures))))
    ""))

; An empty result means every sample matches the observation.
(defun x64-probe-report (samples)
  (x64-probe-report-lines (x64-probe-failures samples)))
