(in-package "BOYMOO-ISA")

(include-book "module-validate")

; This builds the octet list of a binary input string from right to left.
(defun wasm-module-check-input (text size bytes)
  (declare (xargs :measure (nfix size)))
  (if (zp size)
      bytes
    (let ((index (1- size)))
      (wasm-module-check-input
       text index (cons (char-code (char text index)) bytes)))))

; This adds the low octet of a natural number to a reversed output.
(defun wasm-module-check-octet (value reversed)
  (cons (code-char (- value (ash (ash value -8) 8))) reversed))

; This adds a four-octet little-endian length to a reversed output.
(defun wasm-module-check-length (value reversed)
  (wasm-module-check-octet
   (ash value -24)
   (wasm-module-check-octet
    (ash value -16)
    (wasm-module-check-octet (ash value -8)
                             (wasm-module-check-octet value reversed)))))

; This adds name octets in input order to a reversed output.
(defun wasm-module-check-name-octets (name reversed)
  (if (endp name)
      reversed
    (wasm-module-check-name-octets (cdr name)
                                   (cons (code-char (car name)) reversed))))

; This adds the length and octets of a name to a reversed output.
(defun wasm-module-check-name (name reversed)
  (wasm-module-check-name-octets
   name (wasm-module-check-length (length name) reversed)))

; This numbers the import and export kinds in the same order as the binary format.
(defun wasm-module-check-kind (kind)
  (case kind
    (:func 0)
    (:table 1)
    (:memory 2)
    (:global 3)
    (otherwise 255)))

; This records the names and kinds of imports in index order.
(defun wasm-module-check-imports (imports reversed)
  (if (endp imports)
      reversed
    (let* ((import (car imports))
           (with-kind (cons (code-char (wasm-module-check-kind (caddr import)))
                            reversed))
           (with-module (wasm-module-check-name (car import) with-kind)))
      (wasm-module-check-imports (cdr imports)
                                 (wasm-module-check-name (cadr import) with-module)))))

; This records the names and kinds of exports in section order.
(defun wasm-module-check-exports (exports reversed)
  (if (endp exports)
      reversed
    (let* ((export (car exports))
           (with-kind
            (cons (code-char (wasm-module-check-kind (cadr export))) reversed)))
      (wasm-module-check-exports (cdr exports)
                                 (wasm-module-check-name (car export) with-kind)))))

; The result is a status character. Success also carries the import and
; export records, each preceded by a four-octet count.
(defun wasm-module-check-main (text)
  (mv-let (status module)
      (wasm-parse-module (wasm-module-check-input text (length text) nil))
    (case status
      (:ok
       (let* ((imports (wasm-module-imports module))
              (exports (wasm-module-exports module))
              (with-imports
               (wasm-module-check-imports
                imports (wasm-module-check-length (length imports) '(#\O))))
              (with-exports
               (wasm-module-check-exports
                exports (wasm-module-check-length (length exports) with-imports))))
         (coerce (revappend with-exports nil) 'string)))
      (:malformed "M")
      (:invalid "I")
      (:unsupported "U")
      (otherwise "?"))))
