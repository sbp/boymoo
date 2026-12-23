(in-package "BOYMOO-ISA")

(include-book "../bits/bits")
(include-book "loader")
(include-book "run")

(set-verify-guards-eagerness 0)

; The observation contains the stop reason, the exit status and both streams.
(defun x64-observe (s)
  (let ((stop (x64-stop s))
        (env (x64-env s)))
    (list (or stop :fuel)
          (and (eq stop :exit) (linux-env-exit-status env))
          (linux-env-stdout env)
          (linux-env-stderr env))))

; CHOICES supplies the architecturally undefined results of instructions.
(defun x64-behaviour-with-choices (file input steps choices)
  (mv-let (reason s)
    (x64-load file input)
    (if reason
        (list reason nil nil nil)
      (x64-observe (x64-run steps (x64-set-choices choices s))))))

; This executable instance supplies zero for every undefined result.
(defun x64-behaviour (file input steps)
  (x64-behaviour-with-choices file input steps 0))

; Collect N byte characters at OFFSET as octets in ascending string order.
(defun x64-string-octets (text offset n reversed)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      (revappend reversed nil)
    (x64-string-octets text (+ 1 offset) (- n 1)
                       (cons (char-code (char text offset)) reversed))))

; Prepend the byte characters for OCTETS, in reverse order, to REVERSED.
(defun x64-reverse-frame-characters (octets reversed)
  (if (consp octets)
      (x64-reverse-frame-characters (cdr octets)
                                    (cons (code-char (car octets)) reversed))
    reversed))

; A reply consists of the length and name of the reason, the status byte,
; the eight-byte stdout length, and the stdout and stderr streams in order.
(defun x64-encode-reply (observation)
  (let* ((reason (symbol-name (car observation)))
         (status (nfix (cadr observation)))
         (out (caddr observation))
         (err (cadddr observation))
         (prefix (cons (code-char (length reason)) (coerce reason 'list)))
         (reversed (cons (code-char status) (revappend prefix nil)))
         (reversed (x64-reverse-frame-characters (bits-le-bytes 8 (length out))
                                                 reversed))
         (reversed (x64-reverse-frame-characters out reversed))
         (reversed (x64-reverse-frame-characters err reversed)))
    (coerce (revappend reversed nil) 'string)))

; A request has eight-byte little-endian step count and file length fields,
; followed by the file and then the program's standard input.
(defun x64-main (request)
  (x64-encode-reply
   (if (and (stringp request) (<= 16 (length request)))
       (let* ((steps (bits-le-value (x64-string-octets request 0 8 nil)))
              (size (bits-le-value (x64-string-octets request 8 8 nil)))
              (input-start (+ 16 size))
              (end (length request)))
         (if (<= input-start end)
             (x64-behaviour (subseq request 16 input-start)
                            (x64-string-octets request input-start
                                               (- end input-start) nil)
                            steps)
           '(:bad-frame nil nil nil)))
     '(:bad-frame nil nil nil))))

; The observation of a still-running state preserves both streams.
(defthm x64-observe-on-fuel-exhaustion
  (implies (not (x64-stop s))
           (equal (x64-observe s)
                  (list :fuel nil (linux-env-stdout (x64-env s))
                        (linux-env-stderr (x64-env s))))))

; A refused file produces a reason and no process output.
(defthm x64-behaviour-on-load-refusal
  (implies (mv-nth 0 (x64-load file input))
           (equal (x64-behaviour-with-choices file input steps choices)
                  (list (mv-nth 0 (x64-load file input)) nil nil nil)))
  :hints (("Goal" :in-theory (disable x64-load x64-run x64-observe))))
