(in-package "ACL2")

; Collect the first COUNT input characters with their high bits toggled.
(defun a64-probe-characters (input count chars)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      chars
    (let* ((index (1- count))
           (byte (char-code (char input index))))
      (a64-probe-characters input index
                            (cons (code-char (logxor byte 128)) chars)))))

; Return a binary-safe string for the compiled executable test.
(defun a64-executable-probe (input)
  (concatenate 'string "A64 "
               (coerce (a64-probe-characters input (length input) nil) 'string)
               (string #\Newline)))
