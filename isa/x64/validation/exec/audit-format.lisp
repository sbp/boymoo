(in-package "BOYMOO-ISA")

; This function gives hexadecimal digits of an unsigned number.
(defun x64-audit-hex (n chars)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      (coerce chars 'string)
    (x64-audit-hex (ash n -4)
                   (cons (char "0123456789abcdef" (bits-u 4 n)) chars))))

; This function writes a number with an explicit hexadecimal prefix.
(defun x64-audit-number (n)
  (concatenate 'string (if (< n 0) "-0x" "0x")
               (if (equal n 0) "0" (x64-audit-hex (abs n) nil))))

; This function prints the data in a coverage failure.
(defun x64-audit-show (value)
  (cond ((integerp value) (x64-audit-number value))
        ((stringp value) value)
        ((null value) "nil")
        ((symbolp value) (symbol-name value))
        ((consp value)
         (concatenate 'string "(" (x64-audit-show (car value)) " . "
                      (x64-audit-show (cdr value)) ")"))
        (t "?")))
