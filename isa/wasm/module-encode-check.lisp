(in-package "BOYMOO-ISA")

(include-book "module-check")
(include-book "module-encode")

; This decodes a binary module, then records the status and the encoded
; octets of the recovered abstract syntax.
(defun wasm-module-encode-check-main (text)
  (mv-let (status module)
      (wasm-decode-module (wasm-module-check-input text (length text) nil))
    (case status
      (:ok
       (mv-let (encoded octets) (wasm-encode-module module)
         (case encoded
           (:ok (coerce (revappend (wasm-module-check-name-octets octets '(#\O)) nil)
                        'string))
           (:invalid "I")
           (:unsupported "U")
           (otherwise "?"))))
      (:invalid "V")
      (:malformed "M")
      (:unsupported "U")
      (otherwise "?"))))
