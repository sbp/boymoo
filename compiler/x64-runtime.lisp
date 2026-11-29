(in-package "BOYMOO-COMPILER")

(include-book "x64-runtime-memory")
(include-book "x64-runtime-numbers")
(include-book "x64-runtime-primitives")

(set-verify-guards-eagerness 0)

; The runtime for x86-64 Linux: the routines of runtime.lisp, with the
; same labels and results, under the conventions of x64-emit.lisp, in
; three parts. The items of the
; parts, which share their labels, are joined here.
(defun x64-runtime-code ()
  (append (x64-runtime-memory-part)
          (x64-runtime-primitives-part)
          (x64-runtime-numbers-part)))
