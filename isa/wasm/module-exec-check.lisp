(in-package "BOYMOO-ISA")

(include-book "module-check")
(include-book "host")

; This records a result as a type octet followed by eight little-endian octets.
(defun wasm-module-exec-results (values reversed)
  (if (endp values)
      (coerce (revappend reversed nil) 'string)
    (let* ((value (car values))
           (type (if (eq (wasm-value-type value) :i32) 32 64))
           (bits (bits-le-bytes 8 (wasm-value-bits value))))
      (wasm-module-exec-results
       (cdr values)
       (wasm-module-check-name-octets bits (cons (code-char type) reversed))))))

; This gives a status and the terminal reason, or the completed typed values.
(defun wasm-module-exec-observation (stop machine)
  (case (car stop)
    (:returned (wasm-module-exec-results (wasm-state-results machine) '(#\R)))
    (:trap (concatenate 'string "T" (symbol-name (cadr stop))))
    (:invalid-state (concatenate 'string "I" (symbol-name (cadr stop))))
    (:unsupported (concatenate 'string "U" (symbol-name (cadr stop))))
    (:fuel "F")
    (otherwise "?")))

; This starts the first function of a decoded, validated module for comparison.
; A test module provides a defined function of zero parameters at index zero.
(defun wasm-module-exec-check-main (text)
  (mv-let (status module)
      (wasm-parse-module (wasm-module-check-input text (length text) nil))
    (case status
      (:ok
       (mv-let (stop machine) (wasm-host-initialize module nil t)
         (if stop
             (wasm-module-exec-observation stop machine)
           (mv-let (stop machine left) (wasm-invoke 0 nil 1000 machine)
             (declare (ignore left))
             (wasm-module-exec-observation stop machine)))))
      (:unsupported "U")
      (:malformed "M")
      (:invalid "V")
      (otherwise "?"))))
