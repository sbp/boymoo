(in-package "BOYMOO-ISA")

(include-book "load")
(include-book "step")

(set-verify-guards-eagerness 0)

; Run the executable with the specified Linux startup choices. The
; values are the stop, exit status, standard output and standard error.
(defun rv64-behaviour-with-startup (file input steps startup)
  (mv-let (stop st)
    (rv64-load-with-startup file input startup)
    (if stop
        (mv stop nil nil nil)
      (mv-let (stop st)
        (rv64-run steps st)
        (let ((env (rv64-env st)))
          (mv stop (linux-env-exit-status env)
              (linux-env-stdout env) (linux-env-stderr env)))))))

; Run an RV64 Linux executable with the default initial invocation.
(defun rv64-behaviour (file input steps)
  (rv64-behaviour-with-startup file input steps (rv64-default-startup)))

; Frame the result as the stop name and a newline, one status byte,
; the eight-byte little-endian stdout length, stdout, and then stderr.
(defun rv64-result-frame (stop status stdout stderr)
  (concatenate 'string (symbol-name stop) (string #\Newline)
               (elf-file-string
                (list* (nfix status)
                       (append (bits-le-bytes 8 (length stdout))
                               stdout stderr)))))

; Interpret a frame containing an eight-byte executable length, an
; eight-byte step budget, the executable, and its standard input.
; Both frame integers are unsigned and little-endian.
(defun rv64-main (frame)
  (if (or (not (stringp frame)) (< (length frame) 16))
      (rv64-result-frame :bad-frame nil nil nil)
    (let* ((file-size (bits-le-value (elf-span-bytes frame 8 8 nil)))
           (steps (bits-le-value (elf-span-bytes frame 16 8 nil)))
           (end (+ 16 file-size))
           (length (length frame)))
      (if (< length end)
          (rv64-result-frame :bad-frame nil nil nil)
        (mv-let (stop status stdout stderr)
          (rv64-behaviour (subseq frame 16 end)
                          (elf-span-bytes frame length (- length end) nil)
                          steps)
          (rv64-result-frame stop status stdout stderr))))))

; A loader refusal gives its reason before any instruction can produce output.
(defthm rv64-behaviour-on-load-error
  (let ((stop (mv-nth 0 (rv64-load-with-startup file input startup))))
    (implies stop
             (equal (rv64-behaviour-with-startup file input steps startup)
                    (mv stop nil nil nil))))
  :hints (("Goal" :in-theory (disable rv64-load-with-startup rv64-run
                                      rv64-env linux-env-exit-status
                                      linux-env-stdout linux-env-stderr))))
