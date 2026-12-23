(in-package "BOYMOO-ISA")

(include-book "module-exec-check")
(include-book "simulator")

; A call-stack exhaustion observation gives the configured execution's live
; depth and the activation counter in global zero. Other observations use the
; ordinary integer execution check format.
(defun wasm-exec-limit-observation (stop machine)
  (if (equal stop '(:exhaustion :call-stack))
      (wasm-module-exec-results
       (list (wasm-make-value :i32 (wasm-state-call-depth machine))
             (wasm-make-value :i32
                              (wasm-value-bits (wasm-global-value (wasm-state-global 0 machine)))))
       '(#\E))
    (wasm-module-exec-observation stop machine)))

; The request begins with a little-endian frame bound followed by the module.
; The test invokes the zero-parameter function at index zero.
(defun wasm-exec-limit-check-main (text)
  (let ((size (length text)))
    (if (< size 4)
        "?"
      (let ((limit (wasm-sim-u32 text 0)))
        (mv-let (status module)
            (wasm-parse-module (wasm-sim-request-bytes text 4 (- size 4) nil))
          (if (not (eq status :ok))
              "V"
            (mv-let (stop machine) (wasm-host-initialize module nil t)
              (if stop
                  (wasm-exec-limit-observation stop machine)
                (mv-let (stop machine left)
                    (wasm-invoke 0 nil 1000000 (wasm-state-with-frame-limit limit machine))
                  (declare (ignore left))
                  (wasm-exec-limit-observation stop machine))))))))))
